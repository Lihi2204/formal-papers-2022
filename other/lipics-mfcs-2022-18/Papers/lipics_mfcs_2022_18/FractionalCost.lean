/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. S. Bhargav, Sagnik Dutta, Nitin Saxena,
   "Improved Lower Bound, and Proof Barrier, for Constant Depth Algebraic Circuits",
   lipics-mfcs-2022-18, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2022.18. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2022_18.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fractional-Cost Tower, Properties (C1)–(C2), Claim 13, and Lemma 14

Elementary Dirichlet approximation, exponential decline (C1) and monotonicity (C2) of the
fractional-cost tower `(fc, p_δ, n_δ, Δ')`, a concrete counterexample to the literal statement
of Claim 13 together with its sharp repaired partition theorem, and the multi-weight partition
lemma (Lemma 14).

## Main results

- `Papers.«lipics-mfcs-2022-18».dirichlet_approx`: elementary pigeonhole Dirichlet approximation.
- `Papers.«lipics-mfcs-2022-18».fracCost_exponential_decline`, `fracCost_top_le`: property (C1).
- `Papers.«lipics-mfcs-2022-18».stopDepth_lt`, `effDenom_mono`, `effNum_mono`: property (C2).
- `Papers.«lipics-mfcs-2022-18».claim13_counterexample`, `claim13_partition`: Section 5 Claim 13.
- `Papers.«lipics-mfcs-2022-18».lemma14_multiweight_partition`: Section 5 Lemma 14.
-/

public section

namespace Papers.lipics_mfcs_2022_18

open Cslib.Circuits.Arithmetic

private theorem fibGap_eq (n : ℕ) : fibGap n = fibOffset n - 1 := rfl
private theorem muExp_eq (Δ : ℕ) : muExp Δ = 1 / (fibGap Δ : ℝ) := rfl
private theorem distToInt_eq (x : ℝ) : distToInt x = |x - (round x : ℝ)| := rfl
private theorem fracRatio_eq (α : ℝ) (q : ℕ) : fracRatio α q = distToInt ((q : ℝ) * α) / (q : ℝ) :=
    rfl
private theorem bestNum_eq (α R : ℝ) (δ : ℕ) : bestNum α R δ =
    (round ((bestDenom α R δ : ℝ) * α)).toNat := rfl
private theorem effDenom_eq (α R : ℝ) (Δ pΔ δ : ℕ) :
    effDenom α R Δ pΔ δ = if δ = stopDepth α R Δ pΔ + 1 then pΔ else bestDenom α R δ := rfl
private theorem effNum_eq (α R : ℝ) (Δ pΔ nΔ δ : ℕ) :
    effNum α R Δ pΔ nΔ δ = if δ = stopDepth α R Δ pΔ + 1 then nΔ else bestNum α R δ := rfl

/-! ### Dirichlet's Approximation Theorem -/

section Dirichlet

theorem distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x := abs_nonneg _
theorem distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := abs_sub_round x
theorem distToInt_le_abs_sub_int (x : ℝ) (n : ℤ) : distToInt x ≤ |x - (n : ℝ)| := round_le x n

private theorem dirichlet_diff_sub (α : ℝ) (Q : ℕ) (hQpos : (0 : ℝ) < (Q : ℝ) + 1)
    {a c m : ℕ} (hac : a < c)
    (ha_lo : (m : ℝ) ≤ Int.fract ((a : ℝ) * α) * ((Q : ℝ) + 1))
    (ha_hi : Int.fract ((a : ℝ) * α) * ((Q : ℝ) + 1) < (m : ℝ) + 1)
    (hc_lo : (m : ℝ) ≤ Int.fract ((c : ℝ) * α) * ((Q : ℝ) + 1))
    (hc_hi : Int.fract ((c : ℝ) * α) * ((Q : ℝ) + 1) < (m : ℝ) + 1) :
    distToInt (((c - a : ℕ) : ℝ) * α) ≤ 1 / ((Q : ℝ) + 1) := by
  have hdiff : |Int.fract ((c : ℝ) * α) - Int.fract ((a : ℝ) * α)| * ((Q : ℝ) + 1) ≤ 1 := by
    rw [← abs_of_pos hQpos, ← abs_mul, sub_mul, abs_le]; constructor <;> linarith
  have h1 := distToInt_le_abs_sub_int (((c - a : ℕ) : ℝ) * α) (⌊(c : ℝ) * α⌋ - ⌊(a : ℝ) * α⌋)
  have heq2 : ((c - a : ℕ) : ℝ) * α - ((⌊(c : ℝ) * α⌋ - ⌊(a : ℝ) * α⌋ : ℤ) : ℝ) =
      Int.fract ((c : ℝ) * α) - Int.fract ((a : ℝ) * α) := by
    rw [Nat.cast_sub hac.le]
    change _ = ((c : ℝ) * α - ↑⌊(c : ℝ) * α⌋) - ((a : ℝ) * α - ↑⌊(a : ℝ) * α⌋)
    push_cast; ring
  rw [heq2] at h1; exact h1.trans ((le_div_iff₀ hQpos).mpr hdiff)

theorem dirichlet_approx (α : ℝ) {Q : ℕ} (hQ : 1 ≤ Q) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ distToInt ((q : ℝ) * α) ≤ 1 / ((Q : ℝ) + 1) := by
  classical
  let f : ℕ → ℝ := fun k => Int.fract ((k : ℝ) * α)
  let b : ℕ → ℕ := fun k => ⌊f k * ((Q : ℝ) + 1)⌋₊
  have hQpos : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  have hb_le : ∀ k : ℕ, b k ≤ Q := fun k => by
    have hlt : f k * ((Q : ℝ) + 1) < ((Q + 1 : ℕ) : ℝ) := by
      push_cast; nlinarith [Int.fract_nonneg ((k : ℝ) * α), Int.fract_lt_one ((k : ℝ) * α)]
    have hfl : b k < Q + 1 := (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) hQpos.le)).mpr hlt
    omega
  by_cases h0 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ Q ∧ b k = 0
  · obtain ⟨k, hk1, hkQ, hbk⟩ := h0; refine ⟨k, hk1, hkQ, ?_⟩
    have hlt1 : f k * ((Q : ℝ) + 1) < 1 := by
      by_contra hge; push Not at hge
      have hge1 : 1 ≤ b k := Nat.le_floor (by simpa using hge); omega
    have h1 := distToInt_le_abs_sub_int ((k : ℝ) * α) ⌊(k : ℝ) * α⌋
    rw [show (k : ℝ) * α - (⌊(k : ℝ) * α⌋ : ℝ) = f k from rfl,
      abs_of_nonneg (Int.fract_nonneg _)] at h1
    exact h1.trans ((le_div_iff₀ hQpos).mpr hlt1.le)
  · by_cases htop : ∃ k : ℕ, 1 ≤ k ∧ k ≤ Q ∧ b k = Q
    · obtain ⟨k, hk1, hkQ, hbk⟩ := htop; refine ⟨k, hk1, hkQ, ?_⟩
      have hgeQ : (Q : ℝ) ≤ f k * ((Q : ℝ) + 1) := by
        have hfl : (b k : ℝ) ≤ f k * ((Q : ℝ) + 1) :=
          Nat.floor_le (mul_nonneg (Int.fract_nonneg _) hQpos.le)
        rwa [hbk] at hfl
      have h1 := distToInt_le_abs_sub_int ((k : ℝ) * α) (⌊(k : ℝ) * α⌋ + 1)
      have heq : (k : ℝ) * α - ((⌊(k : ℝ) * α⌋ + 1 : ℤ) : ℝ) = -(1 - f k) := by
        push_cast; have hfdef : f k = (k : ℝ) * α - (⌊(k : ℝ) * α⌋ : ℝ) := rfl; linarith
      rw [heq, abs_neg, abs_of_nonneg (sub_nonneg.mpr (Int.fract_lt_one _).le)] at h1
      exact h1.trans ((le_div_iff₀ hQpos).mpr (by linarith))
    · push Not at h0 htop
      let g : Fin Q → Fin (Q - 1) := fun i => ⟨b (i.1 + 1) - 1, by
        have := h0 (i.1 + 1) (by omega) (by omega); have := htop (i.1 + 1) (by omega) (by omega)
        have := hb_le (i.1 + 1); omega⟩
      obtain ⟨i₀, j₀, hij₀, heq₀⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp; omega)
      have hbeq : b (i₀.1 + 1) = b (j₀.1 + 1) := by
        have := h0 (i₀.1 + 1) (by omega) (by omega); have := h0 (j₀.1 + 1) (by omega) (by omega)
        have hv := congrArg Fin.val heq₀; dsimp [g] at hv; omega
      have hfl : ∀ k : ℕ, (b k : ℝ) ≤ f k * ((Q : ℝ) + 1) ∧ f k * ((Q : ℝ) + 1) < (b k : ℝ) + 1 :=
        fun k => ⟨Nat.floor_le (mul_nonneg (Int.fract_nonneg _) hQpos.le), Nat.lt_floor_add_one _⟩
      rcases lt_or_gt_of_ne (fun h => hij₀ (Fin.ext h)) with hlt | hlt
      · refine ⟨j₀.1 - i₀.1, by omega, by omega, ?_⟩
        simpa [Nat.add_sub_add_right] using dirichlet_diff_sub α Q hQpos
          (a := i₀.1 + 1) (c := j₀.1 + 1) (m := b (i₀.1 + 1)) (by omega)
          (hfl _).1 (hfl _).2 (hbeq ▸ (hfl _).1) (hbeq ▸ (hfl _).2)
      · refine ⟨i₀.1 - j₀.1, by omega, by omega, ?_⟩
        simpa [Nat.add_sub_add_right] using dirichlet_diff_sub α Q hQpos
          (a := j₀.1 + 1) (c := i₀.1 + 1) (m := b (j₀.1 + 1)) (by omega)
          (hfl _).1 (hfl _).2 (hbeq ▸ (hfl _).1) (hbeq ▸ (hfl _).2)

end Dirichlet

/-! ### Basic Properties of the Fractional-Cost Tower -/

section TowerBasics

theorem fracRatio_nonneg (α : ℝ) (q : ℕ) : 0 ≤ fracRatio α q :=
  div_nonneg (distToInt_nonneg _) (Nat.cast_nonneg _)

theorem fracRatio_le_half {α : ℝ} {q : ℕ} (hq : 1 ≤ q) : fracRatio α q ≤ 1 / 2 :=
  (div_le_self (distToInt_nonneg _) (by exact_mod_cast hq)).trans (distToInt_le_half _)

theorem fracCost_nonneg (α R : ℝ) (δ : ℕ) : 0 ≤ fracCost α R δ := by
  induction δ with
  | zero => rw [fracCost_zero]; norm_num
  | succ δ _ =>
    rw [fracCost_succ]; by_cases h : fracCost α R δ ≤ 0 ∨ R / fracCost α R δ ≤ 1
    · rw [fracCostStep_of_le h]
    · push Not at h; rw [← (fracCostStep_spec (α := α) h.1 h.2).2.2.1]; exact fracRatio_nonneg _ _

theorem fracCost_le_one (α R : ℝ) (δ : ℕ) : fracCost α R δ ≤ 1 := by
  cases δ with
  | zero => rw [fracCost_zero]
  | succ δ =>
    rw [fracCost_succ]; by_cases h : fracCost α R δ ≤ 0 ∨ R / fracCost α R δ ≤ 1
    · rw [fracCostStep_of_le h]; norm_num
    · push Not at h; have hs := fracCostStep_spec (α := α) h.1 h.2
      rw [← hs.2.2.1]; exact (fracRatio_le_half hs.1).trans (by norm_num)

theorem bestDenom_pos (α R : ℝ) (δ : ℕ) : 1 ≤ bestDenom α R δ := by
  cases δ with
  | zero => rw [bestDenom_zero]
  | succ δ =>
    rw [bestDenom_succ]; by_cases h : fracCost α R δ ≤ 0 ∨ R / fracCost α R δ ≤ 1
    · rw [fracCostStep_of_le h]
    · push Not at h; exact (fracCostStep_spec (α := α) h.1 h.2).1

private theorem fracCost_tower_ind {α R : ℝ} (hR : 1 < R) (δ : ℕ) :
    (bestDenom α R δ : ℝ) * fracCost α R δ < R ∧ fracCost α R (δ + 1) ≤ fracCost α R δ := by
  induction δ with
  | zero =>
    rw [bestDenom_zero, fracCost_zero, Nat.cast_one, mul_one]; refine ⟨hR, ?_⟩
    rw [fracCost_succ, fracCost_zero]
    have h1 := (fracCostStep_spec (α :=
      α) one_pos (by simpa using hR)).2.2.2.1 1 le_rfl (by simpa using hR)
    exact h1.trans ((fracRatio_le_half le_rfl).trans (by norm_num))
  | succ δ ih =>
    have hmul : (bestDenom α R (δ + 1) : ℝ) * fracCost α R (δ + 1) < R := by
      by_cases h : fracCost α R δ ≤ 0 ∨ R / fracCost α R δ ≤ 1
      · rw [fracCost_succ, bestDenom_succ, fracCostStep_of_le h]; simpa using (zero_lt_one.trans hR)
      · push Not at h
        have hlt : (bestDenom α R (δ + 1) : ℝ) * fracCost α R δ < R := by
          rw [bestDenom_succ]; exact (lt_div_iff₀ h.1).mp (fracCostStep_spec (α := α) h.1 h.2).2.1
        exact (mul_le_mul_of_nonneg_left ih.2 (Nat.cast_nonneg _)).trans_lt hlt
    refine ⟨hmul, ?_⟩; rw [fracCost_succ]
    by_cases h : fracCost α R (δ + 1) ≤ 0 ∨ R / fracCost α R (δ + 1) ≤ 1
    · rw [fracCostStep_of_le h]; exact fracCost_nonneg α R (δ + 1)
    · push Not at h; have hpos : 0 < fracCost α R δ := h.1.trans_le ih.2
      have hR' := (one_lt_div hpos).mpr ((fracCost_le_one α R δ).trans_lt hR)
      have hle := (fracCostStep_spec (α := α) h.1 h.2).2.2.2.1 (bestDenom α R (δ + 1))
        (bestDenom_pos α R (δ + 1)) ((lt_div_iff₀ h.1).mpr hmul)
      have heq : fracRatio α (bestDenom α R (δ + 1)) = fracCost α R (δ + 1) := by
        rw [bestDenom_succ, fracCost_succ]; exact (fracCostStep_spec (α := α) hpos hR').2.2.1
      rwa [heq] at hle

theorem bestDenom_mul_fracCost_lt {α R : ℝ} (hR : 1 < R) (δ : ℕ) :
    (bestDenom α R δ : ℝ) * fracCost α R δ < R := (fracCost_tower_ind hR δ).1

theorem fracCost_succ_le {α R : ℝ} (hR : 1 < R) (δ : ℕ) :
    fracCost α R (δ + 1) ≤ fracCost α R δ := (fracCost_tower_ind hR δ).2

theorem fracCost_antitone {α R : ℝ} (hR : 1 < R) : Antitone (fracCost α R) :=
  antitone_nat_of_succ_le (fracCost_succ_le hR)

theorem bestDenom_lt_div {α R : ℝ} (hR : 1 < R) {δ : ℕ} (hfc : 0 < fracCost α R δ) :
    (bestDenom α R (δ + 1) : ℝ) < R / fracCost α R δ := by
  rw [bestDenom_succ]
  exact (fracCostStep_spec (α :=
    α) hfc ((one_lt_div hfc).mpr ((fracCost_le_one α R δ).trans_lt hR))).2.1

theorem fracRatio_bestDenom_succ {α R : ℝ} (hR : 1 < R) {δ : ℕ} (hfc : 0 < fracCost α R δ) :
    fracRatio α (bestDenom α R (δ + 1)) = fracCost α R (δ + 1) := by
  rw [bestDenom_succ, fracCost_succ]
  exact (fracCostStep_spec (α :=
    α) hfc ((one_lt_div hfc).mpr ((fracCost_le_one α R δ).trans_lt hR))).2.2.1

theorem fracCost_succ_le_fracRatio {α R : ℝ} (hR : 1 < R) {δ : ℕ} (hfc : 0 < fracCost α R δ)
    {q : ℕ} (hq1 : 1 ≤ q) (hq2 : (q : ℝ) < R / fracCost α R δ) :
    fracCost α R (δ + 1) ≤ fracRatio α q := by
  rw [fracCost_succ]
  exact (fracCostStep_spec (α := α) hfc
    ((one_lt_div hfc).mpr ((fracCost_le_one α R δ).trans_lt hR))).2.2.2.1 q hq1 hq2

theorem bestDenom_succ_le_of_eq {α R : ℝ} (hR : 1 < R) {δ : ℕ} (hfc : 0 < fracCost α R δ)
    {q : ℕ} (hq1 : 1 ≤ q) (hq2 : (q : ℝ) < R / fracCost α R δ)
    (heq : fracRatio α q = fracCost α R (δ + 1)) : bestDenom α R (δ + 1) ≤ q := by
  rw [bestDenom_succ]; rw [fracCost_succ] at heq
  exact (fracCostStep_spec (α := α) hfc
    ((one_lt_div hfc).mpr ((fracCost_le_one α R δ).trans_lt hR))).2.2.2.2 q hq1 hq2 heq

theorem bestNum_cast_eq_round {α : ℝ} (hα : 0 ≤ α) (R : ℝ) (δ : ℕ) :
    (bestNum α R δ : ℝ) = (round ((bestDenom α R δ : ℝ) * α) : ℝ) := by
  rw [bestNum_eq]
  have hmul : 0 ≤ (bestDenom α R δ : ℝ) * α := mul_nonneg (Nat.cast_nonneg _) hα
  exact_mod_cast Int.toNat_of_nonneg (by rw [round_eq]; exact Int.floor_nonneg.mpr (by linarith))

theorem abs_bestDenom_mul_sub_bestNum_le_half {α : ℝ} (hα : 0 ≤ α) (R : ℝ) (δ : ℕ) :
    |(bestDenom α R δ : ℝ) * α - (bestNum α R δ : ℝ)| ≤ 1 / 2 := by
  rw [bestNum_cast_eq_round hα]; exact abs_sub_round _

end TowerBasics

/-! ### Property (C1): Exponential Decline -/

section PropertyC1

private theorem one_le_ceil_sub_one {x : ℝ} (hx : 1 < x) :
    1 ≤ ⌈x⌉₊ - 1 ∧ ((⌈x⌉₊ - 1 : ℕ) : ℝ) < x ∧ x ≤ ((⌈x⌉₊ - 1 : ℕ) : ℝ) + 1 := by
  have hceil_gt : 1 < ⌈x⌉₊ := Nat.one_lt_cast.mp (hx.trans_le (Nat.le_ceil _))
  have hcast : ((⌈x⌉₊ - 1 : ℕ) : ℝ) = (⌈x⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  exact ⟨by omega, by rw [hcast]; linarith [Nat.ceil_lt_add_one (zero_lt_one.trans hx).le],
    by rw [hcast]; linarith [Nat.le_ceil x]⟩

theorem fracCost_exponential_decline {α R : ℝ} (hR : 1 < R) (δ : ℕ) :
    fracCost α R δ ≤ R ^ (-(fibOffset (δ + 1) - 2 : ℤ)) := by
  have hRpos : 0 < R := zero_lt_one.trans hR
  induction δ using Nat.strong_induction_on with
  | ind δ ih =>
    match δ with
    | 0 => rw [fracCost_zero, fibOffset_one]; norm_num
    | 1 =>
      rw [fibOffset_two]
      obtain ⟨hQ1, hQlt, hQle⟩ := one_le_ceil_sub_one hR
      obtain ⟨q, hq1, hqQ, hdist⟩ := dirichlet_approx α hQ1
      have hqR : (q : ℝ) < R / fracCost α R 0 := by
        rw [fracCost_zero, div_one]; exact (Nat.cast_le.mpr hqQ).trans_lt hQlt
      have hfc := fracCost_succ_le_fracRatio hR (by rw [fracCost_zero]; exact one_pos) hq1 hqR
      have hratio := div_le_self (distToInt_nonneg ((q : ℝ) * α))
        (by exact_mod_cast hq1 : (1 : ℝ) ≤ (q : ℝ))
      rw [show (-(↑(3 : ℕ) - 2 : ℤ)) = -1 by norm_num, zpow_neg_one, ← one_div]
      exact hfc.trans (hratio.trans (hdist.trans (one_div_le_one_div_of_le hRpos hQle)))
    | δ + 2 =>
      by_cases hzero : fracCost α R (δ + 1) = 0
      · rw [fracCost_succ, hzero, fracCostStep_of_le (Or.inl le_rfl)]; exact (zpow_pos hRpos _).le
      · have hpos1 : 0 < fracCost α R (δ + 1) :=
          lt_of_le_of_ne (fracCost_nonneg α R (δ + 1)) (Ne.symm hzero)
        have hpos0 : 0 < fracCost α R δ := hpos1.trans_le (fracCost_succ_le hR δ)
        have hdiv_gt : 1 < R / fracCost α R (δ + 1) :=
          (one_lt_div hpos1).mpr ((fracCost_le_one α R (δ + 1)).trans_lt hR)
        obtain ⟨hQ1, hQlt, hQle⟩ := one_le_ceil_sub_one hdiv_gt
        obtain ⟨q, hq1, hqQ, hdist⟩ := dirichlet_approx α hQ1
        have hdist_le : distToInt ((q : ℝ) * α) ≤ fracCost α R (δ + 1) / R := by
          have h1 := one_div_le_one_div_of_le (zero_lt_one.trans hdiv_gt) hQle
          rw [one_div_div] at h1; exact hdist.trans h1
        have hq_ge : R / fracCost α R δ ≤ (q : ℝ) := by
          by_contra hlt; push Not at hlt
          have hle1 := fracCost_succ_le_fracRatio hR hpos0 hq1 hlt; rw [fracRatio_eq] at hle1
          have hratio := div_le_self (distToInt_nonneg ((q : ℝ) * α))
            (by exact_mod_cast hq1 : (1 : ℝ) ≤ (q : ℝ))
          have hlt2 : fracCost α R (δ + 1) / R < fracCost α R (δ + 1) :=
            (div_lt_iff₀ hRpos).mpr (lt_mul_of_one_lt_right hpos1 hR)
          linarith
        have hfc2 := fracCost_succ_le_fracRatio hR hpos1 hq1 ((Nat.cast_le.mpr hqQ).trans_lt hQlt)
        have hratio_le : fracRatio α q ≤ (fracCost α R (δ + 1) / R) / (R / fracCost α R δ) :=
          div_le_div₀ (div_nonneg hpos1.le hRpos.le) hdist_le (div_pos hRpos hpos0) hq_ge
        have hsimp : (fracCost α R (δ + 1) / R) / (R / fracCost α R δ) =
            fracCost α R (δ + 1) * fracCost α R δ * R ^ (-2 : ℤ) := by
          rw [show R ^ (-2 : ℤ) = 1 / (R * R) by norm_num; ring]; field_simp
        have hmul_le : fracCost α R (δ + 1) * fracCost α R δ * R ^ (-2 : ℤ) ≤
            R ^ (-(fibOffset (δ + 2) - 2 : ℤ)) *
              R ^ (-(fibOffset (δ + 1) - 2 : ℤ)) * R ^ (-2 : ℤ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (ih (δ + 1) (by omega)) (ih δ (by omega))
            (fracCost_nonneg α R δ) (zpow_nonneg hRpos.le _)) (zpow_nonneg hRpos.le _)
        have hfib1 : 2 ≤ fibOffset (δ + 1) := by
          simpa [fibOffset_one] using fibOffset_mono (show 1 ≤ δ + 1 by omega)
        have hfib2 : 2 ≤ fibOffset (δ + 2) := by
          simpa [fibOffset_one] using fibOffset_mono (show 1 ≤ δ + 2 by omega)
        have hfib3 : 2 ≤ fibOffset (δ + 3) := by
          simpa [fibOffset_one] using fibOffset_mono (show 1 ≤ δ + 3 by omega)
        have hexp_eq : (-(fibOffset (δ + 2) - 2 : ℤ)) +
            (-(fibOffset (δ + 1) - 2 : ℤ)) + (-2 : ℤ) = -(fibOffset (δ + 3) - 2 : ℤ) := by
          have hrec : fibOffset (δ + 3) = fibOffset (δ + 1) + fibOffset (δ + 2) :=
            fibOffset_add_two (δ + 1)
          omega
        have hzpow : R ^ (-(fibOffset (δ + 2) - 2 : ℤ)) *
            R ^ (-(fibOffset (δ + 1) - 2 : ℤ)) * R ^ (-2 : ℤ) =
            R ^ (-(fibOffset (δ + 3) - 2 : ℤ)) := by
          rw [← zpow_add₀ hRpos.ne', ← zpow_add₀ hRpos.ne', hexp_eq]
        exact hfc2.trans (hratio_le.trans (hsimp ▸ hmul_le.trans_eq hzpow))

theorem fracCost_top_le {α R : ℝ} {d Δ pΔ : ℕ} (hd : 1 ≤ d) (hΔ : 2 ≤ Δ)
    (hRdef : R = (d : ℝ) ^ muExp Δ) (hR : 1 < R) (hpΔ : pΔ ≤ d) :
    fracCost α R (Δ - 1) * (pΔ : ℝ) ≤ R ∧ stopDepth α R Δ pΔ ≤ Δ - 1 ∧
      fracCost α R (stopDepth α R Δ pΔ) * (pΔ : ℝ) ≤ 2 * R := by
  have hRpos : 0 < R := zero_lt_one.trans hR
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd)
  have hd_eq : (d : ℝ) = R ^ (fibGap Δ : ℤ) := by
    rw [hRdef, ← Real.rpow_intCast, ← Real.rpow_mul hd_pos.le]
    have hne : (fibGap Δ : ℝ) ≠ 0 := by exact_mod_cast (fibGap_pos (by omega)).ne'
    rw [muExp_eq, Int.cast_natCast, one_div_mul_cancel hne, Real.rpow_one]
  have hdec := fracCost_exponential_decline (α := α) hR (Δ - 1)
  rw [show Δ - 1 + 1 = Δ by omega] at hdec
  have hfib_le : 2 ≤ fibOffset Δ := by
    simpa [fibOffset_one] using fibOffset_mono (show 1 ≤ Δ by omega)
  have hgap_eq : (fibOffset Δ : ℤ) - 2 = (fibGap Δ : ℤ) - 1 := by
    rw [fibGap_eq]; have := one_le_fibOffset Δ; omega
  have htop : fracCost α R (Δ - 1) * (pΔ : ℝ) ≤ R := by
    calc fracCost α R (Δ - 1) * (pΔ : ℝ) ≤ R ^ (-(fibOffset Δ - 2 : ℤ)) * (d : ℝ) :=
          mul_le_mul hdec (by exact_mod_cast hpΔ) (Nat.cast_nonneg _) (zpow_nonneg hRpos.le _)
      _ = R ^ (-(fibOffset Δ - 2 : ℤ)) * R ^ (fibGap Δ : ℤ) := by rw [hd_eq]
      _ = R ^ (1 : ℤ) := by rw [← zpow_add₀ hRpos.ne']; congr 1; omega
      _ = R := zpow_one R
  have hex : ∃ δ < Δ, fracCost α R δ * (pΔ : ℝ) ≤ 2 * R :=
    ⟨Δ - 1, by omega, htop.trans (by linarith)⟩
  have hstop := stopDepth_spec hex; exact ⟨htop, by omega, hstop.2.1⟩

end PropertyC1

/-! ### Property (C2): Monotonicity -/

section PropertyC2

theorem stopDepth_lt {α R : ℝ} {d Δ pΔ : ℕ} (hd : 1 ≤ d) (hΔ : 2 ≤ Δ)
    (hRdef : R = (d : ℝ) ^ muExp Δ) (hR : 1 < R) (hpΔ : pΔ ≤ d) :
    stopDepth α R Δ pΔ ≤ Δ - 1 ∧
      ∀ δ < stopDepth α R Δ pΔ, 2 * R < fracCost α R δ * (pΔ : ℝ) := by
  have htop := (fracCost_top_le (α := α) hd hΔ hRdef hR hpΔ).1
  have hex : ∃ δ < Δ, fracCost α R δ * (pΔ : ℝ) ≤ 2 * R :=
    ⟨Δ - 1, by omega, htop.trans (by linarith [zero_lt_one.trans hR])⟩
  have hspec := stopDepth_spec hex; exact ⟨by omega, hspec.2.2⟩

theorem bestDenom_mono_of_pos {α R : ℝ} (hR : 1 < R) {δ : ℕ} (hfc : 0 < fracCost α R δ) :
    bestDenom α R δ ≤ bestDenom α R (δ + 1) := by
  cases δ with
  | zero => rw [bestDenom_zero]; exact bestDenom_pos α R 1
  | succ δ =>
    have hfc_prev : 0 < fracCost α R δ := hfc.trans_le (fracCost_succ_le hR δ)
    by_contra hnot; push Not at hnot
    have hlt : (bestDenom α R (δ + 2) : ℝ) < R / fracCost α R δ :=
      (Nat.cast_lt.mpr hnot).trans (bestDenom_lt_div hR hfc_prev)
    have hpos2 := bestDenom_pos α R (δ + 2)
    have hle1 := fracCost_succ_le_fracRatio hR hfc_prev hpos2 hlt
    have heq2 := fracRatio_bestDenom_succ hR hfc
    have hle2 := fracCost_succ_le (α := α) hR (δ + 1)
    have hle_den := bestDenom_succ_le_of_eq hR hfc_prev hpos2 hlt (by linarith)
    change bestDenom α R (δ + 2) < bestDenom α R (δ + 1) at hnot; omega

theorem effDenom_pos {α R : ℝ} {pΔ : ℕ} (hpΔ : 1 ≤ pΔ) (Δ δ : ℕ) : 1 ≤ effDenom α R Δ pΔ δ := by
  rw [effDenom_eq]; split_ifs <;> [exact hpΔ; exact bestDenom_pos α R δ]

private theorem fracCost_pos_of_twoR_lt {R : ℝ} (hR : 1 < R) {fc : ℝ} {pΔ : ℕ}
    (h : 2 * R < fc * (pΔ : ℝ)) : 0 < fc := by
  by_contra hle; push Not at hle
  have : fc * (pΔ : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (Nat.cast_nonneg _)
  linarith [zero_lt_one.trans hR]

private theorem bestDenom_lt_half_pΔ {α R : ℝ} (hR : 1 < R) {δ pΔ : ℕ} (hδ : 2 ≤ δ)
    (h2R : 2 * R < fracCost α R (δ - 2) * (pΔ : ℝ)) :
    (bestDenom α R (δ - 1) : ℝ) < (pΔ : ℝ) / 2 := by
  have hfc_pos := fracCost_pos_of_twoR_lt hR h2R
  have hden_lt : (bestDenom α R (δ - 1) : ℝ) < R / fracCost α R (δ - 2) := by
    rw [show δ - 1 = δ - 2 + 1 by omega]; exact bestDenom_lt_div hR hfc_pos
  have hdiv_lt : R / fracCost α R (δ - 2) < (pΔ : ℝ) / 2 := by
    rw [div_lt_div_iff₀ hfc_pos two_pos]; linarith
  exact hden_lt.trans hdiv_lt

theorem effDenom_mono {α R : ℝ} {d Δ pΔ : ℕ} (hd : 1 ≤ d) (hΔ : 2 ≤ Δ)
    (hRdef : R = (d : ℝ) ^ muExp Δ) (hR : 1 < R) (hpΔ : pΔ ≤ d)
    {δ : ℕ} (hδ1 : 2 ≤ δ) (hδ2 : δ ≤ stopDepth α R Δ pΔ + 1) :
    effDenom α R Δ pΔ (δ - 1) ≤ effDenom α R Δ pΔ δ := by
  have hstop := (stopDepth_lt (α := α) hd hΔ hRdef hR hpΔ).2
  rw [effDenom_eq, effDenom_eq]; split_ifs with h1 h2 h2
  · omega
  · omega
  · have hlt := bestDenom_lt_half_pΔ (α := α) hR hδ1 (hstop (δ - 2) (by omega))
    exact_mod_cast (show (bestDenom α R (δ - 1) : ℝ) ≤ (pΔ : ℝ) by
      have : (0 : ℝ) ≤ (pΔ : ℝ) := Nat.cast_nonneg _; linarith)
  · have hfc_pos := fracCost_pos_of_twoR_lt hR (hstop (δ - 1) (by omega))
    rw [show δ = δ - 1 + 1 by omega]; exact bestDenom_mono_of_pos hR hfc_pos

private theorem round_le_of_lt_add_half {x : ℝ} {n : ℕ} (hx : x < (n : ℝ) + 1 / 2) :
    (round x).toNat ≤ n := by
  have h1 : (round x : ℝ) ≤ x + 1 / 2 := by linarith [(abs_le.mp (abs_sub_round x)).1]
  have h2 : (round x : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h3 : round x < (n + 1 : ℤ) := by exact_mod_cast h2
  omega

theorem effNum_mono {α R : ℝ} {d Δ pΔ nΔ : ℕ} (hα : 0 ≤ α) (hd : 1 ≤ d) (hΔ : 2 ≤ Δ)
    (hRdef : R = (d : ℝ) ^ muExp Δ) (hR : 1 < R) (hpΔ : pΔ ≤ d)
    (happrox : |(pΔ : ℝ) * α - (nΔ : ℝ)| ≤ 1)
    {δ : ℕ} (hδ1 : 2 ≤ δ) (hδ2 : δ ≤ stopDepth α R Δ pΔ + 1) :
    effNum α R Δ pΔ nΔ (δ - 1) ≤ effNum α R Δ pΔ nΔ δ := by
  have hstop := (stopDepth_lt (α := α) hd hΔ hRdef hR hpΔ).2
  rw [effNum_eq, effNum_eq]; split_ifs with h1 h2 h2
  · omega
  · omega
  · by_cases hα0 : α = 0
    · simp [bestNum_eq, hα0]
    · have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
      have hlt_half := bestDenom_lt_half_pΔ (α := α) hR hδ1 (hstop (δ - 2) (by omega))
      have hpα_le : (pΔ : ℝ) * α ≤ (nΔ : ℝ) + 1 := by linarith [(abs_le.mp happrox).2]
      have h1' : (bestDenom α R (δ - 1) : ℝ) * α < ((pΔ : ℝ) / 2) * α :=
        mul_lt_mul_of_pos_right hlt_half hα_pos
      have h2' : ((pΔ : ℝ) / 2) * α ≤ (nΔ : ℝ) + 1 / 2 := by
        have : (0 : ℝ) ≤ (nΔ : ℝ) := Nat.cast_nonneg _; linarith
      exact round_le_of_lt_add_half (h1'.trans_le h2')
  · have hden_mono := effDenom_mono (α := α) hd hΔ hRdef hR hpΔ hδ1 hδ2
    rw [effDenom_eq, effDenom_eq, ite_eq_right_iff.mpr (fun h => absurd h h2),
        ite_eq_right_iff.mpr (fun h => absurd h h1)] at hden_mono
    rw [bestNum_eq, bestNum_eq]
    have hle_real : (bestDenom α R (δ - 1) : ℝ) * α ≤ (bestDenom α R δ : ℝ) * α :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hden_mono) hα
    rw [round_eq, round_eq]; exact Int.toNat_le_toNat (Int.floor_mono (by linarith))

end PropertyC2

/-! ### Section 5: Claim 13 Counterexample and Sharp Repaired Partition Theorem -/

section Claim13

private theorem wordPos_disjoint_wordNeg {d : ℕ} (w : Fin d → ℤ) (T : Finset (Fin d)) :
    Disjoint (wordPos w ∩ T) (wordNeg w ∩ T) := by
  rw [Finset.disjoint_left]; intro i hi1 hi2
  have h1 : 0 ≤ w i := by simpa [wordPos] using (Finset.mem_inter.mp hi1).1
  have h2 : w i < 0 := by simpa [wordNeg] using (Finset.mem_inter.mp hi2).1
  omega

private theorem wordPos_union_wordNeg {d : ℕ} (w : Fin d → ℤ) (T : Finset (Fin d)) :
    wordPos w ∩ T ∪ wordNeg w ∩ T = T := by
  ext i; simp only [Finset.mem_union, Finset.mem_inter, wordPos, wordNeg, mem_wordBlocks]
  constructor
  · rintro (⟨_, hi⟩ | ⟨_, hi⟩) <;> exact hi
  · intro hi; by_cases h : 0 ≤ w i <;> [exact Or.inl ⟨h, hi⟩; exact Or.inr ⟨by omega, hi⟩]

private theorem card_eq_wordPos_add_wordNeg {d : ℕ} (w : Fin d → ℤ) (T : Finset (Fin d)) :
    T.card = (wordPos w ∩ T).card + (wordNeg w ∩ T).card := by
  rw [← Finset.card_union_of_disjoint (wordPos_disjoint_wordNeg w T), wordPos_union_wordNeg]

private theorem sum_twoWeight_word {d a k : ℕ} {w : Fin d → ℤ} (hk : 1 ≤ k)
    (hw : ∀ i, w i = (a : ℤ) ∨ w i = -(k : ℤ)) (T : Finset (Fin d)) :
    ∑ i ∈ T, w i = ((wordPos w ∩ T).card : ℤ) * a - ((wordNeg w ∩ T).card : ℤ) * k := by
  conv_lhs => rw [← wordPos_union_wordNeg w T]
  rw [Finset.sum_union (wordPos_disjoint_wordNeg w T)]
  have h1 : ∑ i ∈ wordPos w ∩ T, w i = ((wordPos w ∩ T).card : ℤ) * a := by
    rw [Finset.sum_congr rfl fun i hi => by
      have h0 : 0 ≤ w i := by simpa [wordPos] using (Finset.mem_inter.mp hi).1
      rcases hw i with h | h <;> [exact h; omega]]
    simp [Finset.sum_const]
  have h2 : ∑ i ∈ wordNeg w ∩ T, w i = -(((wordNeg w ∩ T).card : ℤ) * k) := by
    trans ∑ _i ∈ wordNeg w ∩ T, -(k : ℤ)
    · exact Finset.sum_congr rfl fun i hi => by
        have h0 : w i < 0 := by simpa [wordNeg] using (Finset.mem_inter.mp hi).1
        rcases hw i with h | h <;> [omega; exact h]
    · simp only [Finset.sum_const]; ring
  rw [h1, h2]; ring

private theorem counterexample_R_bounds :
    2 < (66 : ℝ) ^ muExp 3 ∧ (66 : ℝ) ^ muExp 3 < 3 := by
  rw [show muExp 3 = (1 : ℝ) / 4 by rw [muExp_eq, fibGap_three]; norm_num]
  have hRpos : 0 < (66 : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (by norm_num) _
  have hpow : ((66 : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = 66 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  constructor
  · by_contra hle; push Not at hle
    have h1 := pow_le_pow_left₀ hRpos.le hle 4; norm_num [hpow] at h1
  · by_contra hge; push Not at hge
    have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hge 4; norm_num [hpow] at h1

private theorem round_eq_zero_of_lt_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1 / 2) : round x = 0 := by
  rw [round_eq, Int.floor_eq_zero_iff]; constructor <;> linarith

private theorem round_one_eq_one : round (1 : ℝ) = 1 := by
  rw [round_eq]; exact Int.floor_eq_iff.mpr (by constructor <;> norm_num)

theorem claim13_counterexample :
    ∃ (d Δ k : ℕ) (w : Fin d → ℤ) (R α : ℝ) (pΔ nΔ δ : ℕ) (S : Finset (Fin d)),
      1 ≤ k ∧ 2 ≤ Δ ∧ 1 ≤ d ∧ R = (d : ℝ) ^ muExp Δ ∧ 1 < R ∧
      (∀ i, w i = 1 ∨ w i = -(k : ℤ)) ∧ α = (1 : ℝ) / k ∧
      pΔ = (wordPos w).card ∧ nΔ = (wordNeg w).card ∧ (∑ i, w i).natAbs ≤ k ∧
      2 ≤ δ ∧ δ ≤ stopDepth α R Δ pΔ + 1 ∧ (∑ i ∈ S, w i).natAbs ≤ k ∧
      (wordPos w ∩ S).card ≤ effDenom α R Δ pΔ δ ∧ (wordNeg w ∩ S).card ≤ effNum α R Δ pΔ nΔ δ ∧
      ¬ ∃ (r : ℕ) (P : Fin r → Finset (Fin d)),
          Pairwise (fun i j => Disjoint (P i) (P j)) ∧ Finset.univ.biUnion P = S ∧
          (∀ i, (P i).Nonempty) ∧
          (∀ i, (wordPos w ∩ P i).card ≤ effDenom α R Δ pΔ (δ - 1) ∧
            (wordNeg w ∩ P i).card ≤ effNum α R Δ pΔ nΔ (δ - 1)) ∧
          (∀ i, (∑ j ∈ P i, w j).natAbs ≤ k) := by
  classical
  let w : Fin 66 → ℤ := fun i => if i.1 < 60 then 1 else -10
  let R : ℝ := (66 : ℝ) ^ muExp 3; let α : ℝ := (1 : ℝ) / 10
  let S : Finset (Fin 66) := Finset.univ.filter (fun i : Fin 66 => i.1 < 10 ∨ i.1 = 60)
  have ⟨hR2, hR3⟩ := counterexample_R_bounds; have hR1 : 1 < R := by linarith
  have hw_vals : ∀ i, w i = 1 ∨ w i = -((10 : ℕ) : ℤ) := fun i => by dsimp [w]; split_ifs <;> simp
  have hpos_eq : wordPos w = Finset.univ.filter (fun i : Fin 66 => i.1 < 60) := by
    ext i; simp only [wordPos, mem_wordBlocks, Finset.mem_filter, Finset.mem_univ, true_and, w]
    split_ifs <;> omega
  have hneg_eq : wordNeg w = Finset.univ.filter (fun i : Fin 66 => 60 ≤ i.1) := by
    ext i; simp only [wordNeg, mem_wordBlocks, Finset.mem_filter, Finset.mem_univ, true_and, w]
    split_ifs <;> omega
  have hpΔ : 60 = (wordPos w).card := by rw [hpos_eq]; decide
  have hnΔ : 6 = (wordNeg w).card := by rw [hneg_eq]; decide
  have hwsum : (∑ i, w i).natAbs ≤ 10 := by
    rw [sum_twoWeight_word (a := 1) (k := 10) (by omega) hw_vals]
    simp only [Finset.inter_univ, ← hpΔ, ← hnΔ]; decide
  have hr1 : fracRatio α 1 = 1 / 10 := by
    rw [fracRatio_eq, distToInt_eq]; simp only [Nat.cast_one, one_mul]
    rw [round_eq_zero_of_lt_half (by norm_num [α]) (by norm_num [α])]; norm_num [α]
  have hr2 : fracRatio α 2 = 1 / 10 := by
    rw [fracRatio_eq, distToInt_eq]; simp only [Nat.cast_ofNat]
    rw [round_eq_zero_of_lt_half (by norm_num [α]) (by norm_num [α])]; norm_num [α]
  have hr10 : fracRatio α 10 = 0 := by
    rw [fracRatio_eq, distToInt_eq, show ((10 : ℕ) : ℝ) * α = 1 by norm_num [α], round_one_eq_one]
    norm_num
  have h0 : 0 < fracCost α R 0 := by rw [fracCost_zero]; exact one_pos
  have hfc1 : fracCost α R 1 = 1 / 10 := by
    have h1 := bestDenom_pos α R 1
    have h2 : (bestDenom α R 1 : ℝ) < R := by
      simpa [fracCost_zero] using bestDenom_lt_div (α := α) hR1 h0
    have hlt3 : bestDenom α R 1 < 3 := by exact_mod_cast (h2.trans hR3)
    have hratio := fracRatio_bestDenom_succ hR1 h0
    rcases (show bestDenom α R 1 = 1 ∨ bestDenom α R 1 = 2 by omega) with hq | hq <;>
      [rw [← hratio, hq, hr1]; rw [← hratio, hq, hr2]]
  have hp1 : bestDenom α R 1 = 1 := by
    have hle := bestDenom_succ_le_of_eq hR1 h0 le_rfl
      (by rw [fracCost_zero, div_one]; simpa using hR1) (by rw [hr1, hfc1])
    change bestDenom α R 1 ≤ 1 at hle; have := bestDenom_pos α R 1; omega
  have hn1 : bestNum α R 1 = 0 := by
    rw [bestNum_eq, hp1, Nat.cast_one, one_mul,
      round_eq_zero_of_lt_half (by norm_num [α]) (by norm_num [α])]; rfl
  have h1 : 0 < fracCost α R 1 := by rw [hfc1]; norm_num
  have hfc2 : fracCost α R 2 = 0 := by
    have hle := fracCost_succ_le_fracRatio hR1 h1 (q := 10) (by omega) (by rw [hfc1]; linarith)
    rw [hr10] at hle; exact le_antisymm hle (fracCost_nonneg α R 2)
  have hstop : stopDepth α R 3 60 = 2 := by
    have hex : ∃ δ < 3, fracCost α R δ * ((60 : ℕ) : ℝ) ≤ 2 * R :=
      ⟨2, by omega, by rw [hfc2, zero_mul]; linarith⟩
    have hspec := stopDepth_spec hex
    have hne0 : stopDepth α R 3 60 ≠ 0 := fun h => by
      have h' := hspec.2.1; rw [h, fracCost_zero, one_mul] at h'; norm_num at h'; linarith
    have hne1 : stopDepth α R 3 60 ≠ 1 := fun h => by
      have h' := hspec.2.1; rw [h, hfc1] at h'; norm_num at h'; linarith
    have hlt3 := hspec.1; omega
  have hp2 : bestDenom α R 2 = 10 := by
    have hle10 := bestDenom_succ_le_of_eq hR1 h1 (q := 10) (by omega)
      (by rw [hfc1]; linarith) (by rw [hr10, hfc2])
    change bestDenom α R 2 ≤ 10 at hle10
    have hrat := fracRatio_bestDenom_succ hR1 h1; rw [hfc2] at hrat
    have hp2_pos := bestDenom_pos α R 2
    have hdist0 : distToInt ((bestDenom α R 2 : ℝ) * α) = 0 := by
      rw [fracRatio_eq] at hrat
      exact (div_eq_zero_iff.mp hrat).resolve_right (by exact_mod_cast (by omega : bestDenom α R 2 ≠
        0))
    have heq : (bestDenom α R 2 : ℝ) * α = (round ((bestDenom α R 2 : ℝ) * α) : ℝ) :=
      sub_eq_zero.mp (abs_eq_zero.mp hdist0)
    have hmulZ : (bestDenom α R 2 : ℤ) = 10 * round ((bestDenom α R 2 : ℝ) * α) := by
      exact_mod_cast (show (bestDenom α R 2 : ℝ) = 10 * (round ((bestDenom α R 2 : ℝ) * α) : ℝ) by
        have : (bestDenom α R 2 : ℝ) = ((bestDenom α R 2 : ℝ) * α) * 10 := by dsimp [α]; ring
        linarith)
    omega
  have hn2 : bestNum α R 2 = 1 := by
    rw [bestNum_eq, hp2, show ((10 : ℕ) : ℝ) * α = 1 by norm_num [α], round_one_eq_one]; rfl
  have hSpos_eq : wordPos w ∩ S = Finset.univ.filter (fun i : Fin 66 => i.1 < 10) := by
    ext i; simp only [Finset.mem_inter, hpos_eq, Finset.mem_filter, Finset.mem_univ, true_and, S]
    omega
  have hSneg_eq : wordNeg w ∩ S = Finset.univ.filter (fun i : Fin 66 => i.1 = 60) := by
    ext i; simp only [Finset.mem_inter, hneg_eq, Finset.mem_filter, Finset.mem_univ, true_and, S]
    omega
  have hSpos_card : (wordPos w ∩ S).card = 10 := by rw [hSpos_eq]; decide
  have hSneg_card : (wordNeg w ∩ S).card = 1 := by rw [hSneg_eq]; decide
  have hSsum : (∑ i ∈ S, w i).natAbs ≤ 10 := by
    rw [sum_twoWeight_word (a := 1) (k := 10) (by omega) hw_vals, hSpos_card, hSneg_card]; decide
  refine ⟨66, 3, 10, w, R, α, 60, 6, 2, S, by omega, by omega, by omega, rfl, hR1,
    hw_vals, rfl, hpΔ, hnΔ, hwsum, by omega, by rw [hstop]; omega, hSsum, ?_, ?_, ?_⟩
  · rw [effDenom_eq, ite_eq_right_iff.mpr (by rw [hstop]; omega), hp2, hSpos_card]
  · rw [effNum_eq, ite_eq_right_iff.mpr (by rw [hstop]; omega), hn2, hSneg_card]
  · rintro ⟨r, P, _, hunion, _, hbound, _⟩
    have h60 : (⟨60, by omega⟩ : Fin 66) ∈ S := by simp [S]
    rw [← hunion, Finset.mem_biUnion] at h60; obtain ⟨i, _, hi⟩ := h60
    have hpos_card : 1 ≤ (wordNeg w ∩ P i).card := Finset.card_pos.mpr
      ⟨_, Finset.mem_inter.mpr ⟨by rw [hneg_eq, Finset.mem_filter]; exact ⟨Finset.mem_univ _,
        by decide⟩, hi⟩⟩
    have hle0 := (hbound i).2
    rw [effNum_eq, show (2 : ℕ) - 1 = 1 from rfl, ite_eq_right_iff.mpr (by rw [hstop]; omega),
      hn1] at hle0
    omega

private theorem natAbs_cast_eq_abs (x : ℤ) : ((x.natAbs : ℕ) : ℝ) = |(x : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

private theorem sum_fin_list_map {α : Type*} (L : List α) (f : α → ℕ) :
    (∑ i : Fin L.length, f (L.get i)) = (L.map f).sum := by
  have h : List.ofFn (fun i : Fin L.length => f (L.get i)) = L.map f :=
    List.ext_getElem (by simp) (fun i hi1 hi2 => by simp)
  rw [← h, List.sum_ofFn]

private def prependPart {d η' : ℕ} (P₀ : Finset (Fin d)) (P' : Fin η' → Finset (Fin d)) :
    Fin (η' + 1) → Finset (Fin d) :=
  Fin.cases P₀ P'

private theorem prepend_part_props {d η' : ℕ} {U : Finset (Fin d)}
    (P₀ : Finset (Fin d)) (P' : Fin η' → Finset (Fin d))
    (hP₀_sub : P₀ ⊆ U) (hP'_disj : Pairwise (fun i j => Disjoint (P' i) (P' j)))
    (hP'_union : Finset.univ.biUnion P' = U \ P₀) :
    Pairwise (fun i j => Disjoint (prependPart P₀ P' i) (prependPart P₀ P' j)) ∧
      Finset.univ.biUnion (prependPart P₀ P') = U := by
  have hdisj_P0 : ∀ j : Fin η', Disjoint P₀ (P' j) := fun j =>
    Finset.disjoint_left.mpr fun i hi0 hij =>
      (Finset.mem_sdiff.mp (hP'_union ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hij⟩)).2 hi0
  refine ⟨?_, ?_⟩
  · intro t₁ t₂ ht
    rcases Fin.eq_zero_or_eq_succ t₁ with rfl | ⟨i, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ t₂ with rfl | ⟨j, rfl⟩
    · exact absurd rfl ht
    · exact hdisj_P0 j
    · exact (hdisj_P0 i).symm
    · exact hP'_disj (fun h => ht (congrArg Fin.succ h))
  · ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, hit⟩; rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨j, rfl⟩
      · exact hP₀_sub hit
      · exact (Finset.mem_sdiff.mp
          (hP'_union ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hit⟩)).1
    · intro hiU; by_cases hi0 : i ∈ P₀
      · exact ⟨0, hi0⟩
      · obtain ⟨j, _, hij⟩ :=
          Finset.mem_biUnion.mp (hP'_union.symm ▸ Finset.mem_sdiff.mpr ⟨hiU, hi0⟩)
        exact ⟨j.succ, hij⟩

private theorem partition_two_sets {d : ℕ} (Spos Sneg : Finset (Fin d)) (hdisj : Disjoint Spos Sneg)
    (L : List (ℕ × ℕ)) (hLpos : (L.map Prod.fst).sum = Spos.card)
    (hLneg : (L.map Prod.snd).sum = Sneg.card) (hne : ∀ p ∈ L, 0 < p.1 + p.2) :
    ∃ P : Fin L.length → Finset (Fin d),
      Pairwise (fun i j => Disjoint (P i) (P j)) ∧ Finset.univ.biUnion P = Spos ∪ Sneg ∧
      (∀ i : Fin L.length, (P i).Nonempty) ∧
      (∀ i : Fin L.length, (Spos ∩ P i).card = (L.get i).1) ∧
      (∀ i : Fin L.length, (Sneg ∩ P i).card = (L.get i).2) := by
  induction L generalizing Spos Sneg with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.length_nil] at hLpos hLneg ⊢
    refine ⟨Fin.elim0, fun i => i.elim0, ?_, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩
    simp [Finset.card_eq_zero.mp hLpos.symm, Finset.card_eq_zero.mp hLneg.symm]
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons] at hLpos hLneg
    obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq (show p.1 ≤ Spos.card by omega)
    obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq (show p.2 ≤ Sneg.card by omega)
    have hdisj' : Disjoint (Spos \ A) (Sneg \ B) :=
      hdisj.mono Finset.sdiff_subset Finset.sdiff_subset
    have hpos' : (rest.map Prod.fst).sum = (Spos \ A).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA_sub, hA_card]; omega
    have hneg' : (rest.map Prod.snd).sum = (Sneg \ B).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB_sub, hB_card]; omega
    obtain ⟨P', hP'_disj, hP'_union, hP'_ne, hP'_pos, hP'_neg⟩ :=
      ih (Spos \ A) (Sneg \ B) hdisj' hpos' hneg' (fun q hq => hne q (List.mem_cons_of_mem p hq))
    let P₀ := A ∪ B
    have hsdiff_eq : (Spos \ A) ∪ (Sneg \ B) = (Spos ∪ Sneg) \ P₀ := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff, P₀]
      have hAB := Finset.disjoint_left.mp hdisj
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨Or.inl h1, fun hm => hm.elim h2 (fun hB => hAB h1 (hB_sub hB))⟩
        · exact ⟨Or.inr h1, fun hm => hm.elim (fun hA => hAB (hA_sub hA) h1) h2⟩
      · rintro ⟨h1 | h1, h2⟩ <;> [exact Or.inl ⟨h1, fun h => h2 (Or.inl h)⟩;
          exact Or.inr ⟨h1, fun h => h2 (Or.inr h)⟩]
    have hP₀_sub : P₀ ⊆ Spos ∪ Sneg := Finset.union_subset
      (hA_sub.trans Finset.subset_union_left) (hB_sub.trans Finset.subset_union_right)
    obtain ⟨hP_disj, hP_union⟩ :=
      prepend_part_props P₀ P' hP₀_sub hP'_disj (hP'_union.trans hsdiff_eq)
    have hP'_sdiff : ∀ j x, x ∈ P' j → x ∉ P₀ := fun j x hx hx0 =>
      (Finset.mem_sdiff.mp (hsdiff_eq ▸ hP'_union ▸
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx⟩)).2 hx0
    refine ⟨prependPart P₀ P', hP_disj, hP_union, ?_, ?_, ?_⟩
    · intro i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · have := hne p List.mem_cons_self
        by_cases ha0 : 0 < A.card
        · obtain ⟨x, hx⟩ := Finset.card_pos.mp ha0; exact ⟨x, Finset.mem_union_left _ hx⟩
        · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
          exact ⟨x, Finset.mem_union_right _ hx⟩
      · exact hP'_ne j
    · intro i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · have heq : Spos ∩ (A ∪ B) = A := by
          ext x; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨hS, hAB⟩ => hAB.elim id (fun hB => absurd (hB_sub hB)
            (Finset.disjoint_left.mp hdisj hS)), fun hA => ⟨hA_sub hA, Or.inl hA⟩⟩
        simpa [prependPart, Fin.cases_zero, P₀, heq] using hA_card
      · have heq : Spos ∩ P' j = (Spos \ A) ∩ P' j := by
          ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]
          exact ⟨fun ⟨hS, hP⟩ => ⟨⟨hS, fun hA => hP'_sdiff j x hP (Finset.mem_union_left _ hA)⟩,
            hP⟩, fun ⟨⟨hS, _⟩, hP⟩ => ⟨hS, hP⟩⟩
        simpa [prependPart, Fin.cases_succ, heq] using hP'_pos j
    · intro i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · have heq : Sneg ∩ (A ∪ B) = B := by
          ext x; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨hS, hAB⟩ => hAB.elim (fun hA => absurd (hA_sub hA)
            (Finset.disjoint_right.mp hdisj hS)) id, fun hB => ⟨hB_sub hB, Or.inr hB⟩⟩
        simpa [prependPart, Fin.cases_zero, P₀, heq] using hB_card
      · have heq : Sneg ∩ P' j = (Sneg \ B) ∩ P' j := by
          ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]
          exact ⟨fun ⟨hS, hP⟩ => ⟨⟨hS, fun hB => hP'_sdiff j x hP (Finset.mem_union_right _ hB)⟩,
            hP⟩, fun ⟨⟨hS, _⟩, hP⟩ => ⟨hS, hP⟩⟩
        simpa [prependPart, Fin.cases_succ, heq] using hP'_neg j

private theorem twoWeight_natAbs_cast {k a : ℕ} {α : ℝ} (hk_pos : (0 : ℝ) < (k : ℝ))
    (hα : α = (a : ℝ) / k) (u v : ℕ) :
    (((u : ℤ) * a - (v : ℤ) * k).natAbs : ℝ) = (k : ℝ) * |(u : ℝ) * α - (v : ℝ)| := by
  rw [natAbs_cast_eq_abs]
  have h1 : (((u : ℤ) * a - (v : ℤ) * k : ℤ) : ℝ) = (k : ℝ) * ((u : ℝ) * α - (v : ℝ)) := by
    push_cast; rw [hα]; field_simp
  rw [h1, abs_mul, abs_of_pos hk_pos]

private theorem claim13_build_pos {k a p n Arem A₀ B₀ : ℕ} {α E : ℝ}
    (hk_pos : (0 : ℝ) < (k : ℝ)) (ha : a ≤ k) (hα : α = (a : ℝ) / k) (hα_pos : 0 < α)
    (hrem_bound : |(Arem : ℝ) * α - (B₀ : ℝ)| ≤ 1 + E)
    (hA₀p : A₀ ≤ p) (hB₀n : B₀ ≤ n) (hA₀A : A₀ ≤ Arem)
    (hlo : (B₀ : ℝ) ≤ (A₀ : ℝ) * α) (hhi : (A₀ : ℝ) * α < (B₀ : ℝ) + 1) :
    ∃ L : List (ℕ × ℕ),
      (L.map Prod.fst).sum = Arem ∧ (L.map Prod.snd).sum = B₀ ∧
      (∀ ab ∈ L, 0 < ab.1 + ab.2) ∧
      (∀ ab ∈ L, (ab.1 ≤ p ∧ ab.2 ≤ n) ∨ ab.1 + ab.2 = 1) ∧
      (∀ ab ∈ L, ((ab.1 : ℤ) * a - (ab.2 : ℤ) * k).natAbs ≤ k) ∧
      ((L.map (fun ab => ((ab.1 : ℤ) * a - (ab.2 : ℤ) * k).natAbs)).sum : ℝ) ≤
        (2 + E) * (k : ℝ) := by
  have hwt := twoWeight_natAbs_cast hk_pos hα
  let mid : List (ℕ × ℕ) := if 0 < A₀ + B₀ then [(A₀, B₀)] else []
  let sings : List (ℕ × ℕ) := List.replicate (Arem - A₀) (1, 0)
  have hmem : ∀ ab ∈ mid ++ sings, ab = (A₀, B₀) ∧ 0 < A₀ + B₀ ∨ ab = (1, 0) := fun ab hab => by
    simp only [mid, sings, List.mem_append, List.mem_replicate] at hab
    rcases hab with hm | ⟨_, rfl⟩
    · split_ifs at hm with hpos <;> [exact Or.inl ⟨List.mem_singleton.mp hm, hpos⟩; simp at hm]
    · exact Or.inr rfl
  refine ⟨mid ++ sings, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [mid, sings, List.map_append, List.sum_append, List.map_replicate,
      List.sum_replicate, smul_eq_mul, mul_one]; split_ifs <;> simp <;> omega
  · simp only [mid, sings, List.map_append, List.sum_append, List.map_replicate,
      List.sum_replicate, smul_eq_mul, mul_zero]; split_ifs <;> simp; omega
  · intro ab hab; rcases hmem ab hab with ⟨rfl, h⟩ | rfl <;> omega
  · intro ab hab; rcases hmem ab hab with ⟨rfl, _⟩ | rfl <;> [exact Or.inl ⟨hA₀p,
    hB₀n⟩; exact Or.inr rfl]
  · intro ab hab; rcases hmem ab hab with ⟨rfl, _⟩ | rfl
    · exact_mod_cast (show (((A₀ : ℤ) * a - (B₀ : ℤ) * k).natAbs : ℝ) ≤ (k : ℝ) by
        rw [hwt, abs_of_nonneg (sub_nonneg.mpr hlo)]; nlinarith)
    · simpa [Int.natAbs_natCast] using ha
  · have hmid_sum : ((mid.map (fun ab => ((ab.1 : ℤ) * a - (ab.2 : ℤ) * k).natAbs)).sum : ℝ) =
        (k : ℝ) * ((A₀ : ℝ) * α - (B₀ : ℝ)) := by
      dsimp [mid]; split_ifs
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [hwt, abs_of_nonneg (sub_nonneg.mpr hlo)]
      · have hA0 : A₀ = 0 := by omega
        have hB0 : B₀ = 0 := by omega
        simp [hA0, hB0]
    have hsings_sum : ((sings.map (fun ab => ((ab.1 : ℤ) * a - (ab.2 : ℤ) * k).natAbs)).sum : ℝ) =
        ((Arem - A₀ : ℕ) : ℝ) * (k : ℝ) * α := by
      simp only [sings, List.map_replicate, List.sum_replicate, smul_eq_mul, Nat.cast_mul]
      have h1R : (((1 : ℕ) : ℤ) * a - ((0 : ℕ) : ℤ) * k |>.natAbs : ℝ) = (k : ℝ) * α := by
        rw [hwt 1 0]; simp [abs_of_pos hα_pos]
      rw [h1R]; ring
    simp only [List.map_append, List.sum_append, Nat.cast_add, hmid_sum, hsings_sum,
      Nat.cast_sub hA₀A]
    have hcomb : (k : ℝ) * ((A₀ : ℝ) * α - (B₀ : ℝ)) + ((Arem : ℝ) - (A₀ : ℝ)) * (k : ℝ) * α =
        (k : ℝ) * ((Arem : ℝ) * α - (B₀ : ℝ)) := by ring
    rw [hcomb]; have hAB := (abs_le.mp hrem_bound).2; nlinarith

private theorem ceil_div_real_bounds {Brem : ℕ} {α : ℝ} (hα_pos : 0 < α) (hα1 : α ≤ 1) :
    (Brem : ℝ) ≤ (⌈(Brem : ℝ) / α⌉₊ : ℝ) * α ∧ (⌈(Brem : ℝ) / α⌉₊ : ℝ) * α < (Brem : ℝ) + 1 := by
  refine ⟨(div_le_iff₀ hα_pos).mp (Nat.le_ceil _), ?_⟩
  have hceil := Nat.ceil_lt_add_one (a :=
    (Brem : ℝ) / α) (div_nonneg (Nat.cast_nonneg Brem) hα_pos.le)
  have hmul := mul_lt_mul_of_pos_right hceil hα_pos
  rw [add_mul, div_mul_cancel₀ _ hα_pos.ne', one_mul] at hmul; linarith

private theorem claim13_rem_list {k a p n Arem Brem : ℕ} {α E : ℝ}
    (hk : 1 ≤ k) (ha1 : 1 ≤ a) (ha : a ≤ k) (hα : α = (a : ℝ) / k)
    (hpn : |(p : ℝ) * α - (n : ℝ)| ≤ 1 / 2)
    (hrem_bound : |(Arem : ℝ) * α - (Brem : ℝ)| ≤ 1 + E)
    (hrem_case : Arem < p ∨ (1 ≤ n ∧ Brem < n)) :
    ∃ L : List (ℕ × ℕ),
      (L.map Prod.fst).sum = Arem ∧ (L.map Prod.snd).sum = Brem ∧
      (∀ ab ∈ L, 0 < ab.1 + ab.2) ∧
      (∀ ab ∈ L, (ab.1 ≤ p ∧ ab.2 ≤ n) ∨ ab.1 + ab.2 = 1) ∧
      (∀ ab ∈ L, ((ab.1 : ℤ) * a - (ab.2 : ℤ) * k).natAbs ≤ k) ∧
      ((L.map (fun ab => ((ab.1 : ℤ) * a - (ab.2 : ℤ) * k).natAbs)).sum : ℝ) ≤
        (2 + E) * (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ha1)
  have hα_pos : 0 < α := by rw [hα]; exact div_pos ha_pos hk_pos
  have hα1 : α ≤ 1 := by rw [hα, div_le_one hk_pos]; exact_mod_cast ha
  have hwt := twoWeight_natAbs_cast hk_pos hα
  by_cases hAp : Arem < p
  · let B₀ : ℕ := (round ((Arem : ℝ) * α)).toNat
    have hB₀_le_n : B₀ ≤ n := round_le_of_lt_add_half
      ((mul_lt_mul_of_pos_right (by exact_mod_cast hAp : (Arem : ℝ) < (p : ℝ)) hα_pos).trans_le
        (by linarith [(abs_le.mp hpn).2]))
    by_cases hB0 : B₀ ≤ Brem
    · have hB0_cast : (B₀ : ℝ) = (round ((Arem : ℝ) * α) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg
          (by rw [round_eq]; exact Int.floor_nonneg.mpr (by positivity))
      have hhalf : |(Arem : ℝ) * α - (B₀ : ℝ)| ≤ 1 / 2 := by rw [hB0_cast]; exact abs_sub_round _
      let mid : List (ℕ × ℕ) := if 0 < Arem + B₀ then [(Arem, B₀)] else []
      let sings : List (ℕ × ℕ) := List.replicate (Brem - B₀) (0, 1)
      have hmem : ∀ ab ∈ mid ++ sings, ab = (Arem, B₀) ∧ 0 < Arem + B₀ ∨ ab = (0, 1) := by
        intro ab hab; simp only [mid, sings, List.mem_append, List.mem_replicate] at hab
        rcases hab with hm | ⟨_, rfl⟩
        · split_ifs at hm with hpos <;> [exact Or.inl ⟨List.mem_singleton.mp hm, hpos⟩; simp at hm]
        · exact Or.inr rfl
      refine ⟨mid ++ sings, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [mid, sings, List.map_append, List.sum_append, List.map_replicate,
          List.sum_replicate, smul_eq_mul, mul_zero, add_zero]; split_ifs <;> simp; omega
      · simp only [mid, sings, List.map_append, List.sum_append, List.map_replicate,
          List.sum_replicate, smul_eq_mul, mul_one]; split_ifs <;> simp <;> omega
      · intro ab hab; rcases hmem ab hab with ⟨rfl, h⟩ | rfl <;> omega
      · intro ab hab; rcases hmem ab hab with ⟨rfl, _⟩ | rfl
        · exact Or.inl ⟨hAp.le, hB₀_le_n⟩
        · exact Or.inr rfl
      · intro ab hab; rcases hmem ab hab with ⟨rfl, _⟩ | rfl
        · exact_mod_cast (show (((Arem : ℤ) * a - (B₀ : ℤ) * k).natAbs : ℝ) ≤ (k : ℝ) by
            rw [hwt]; nlinarith)
        · simp [Int.natAbs_neg]
      · have hmid_le :
            ((mid.map (fun ab => ((ab.1 : ℤ) * a - (ab.2 : ℤ) * k).natAbs)).sum : ℝ) ≤
              (k : ℝ) / 2 := by
          dsimp [mid]; split_ifs
          · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            rw [hwt]; nlinarith
          · simp only [List.map_nil, List.sum_nil, Nat.cast_zero]; linarith
        have hsings_eq :
            ((sings.map (fun ab => ((ab.1 : ℤ) * a - (ab.2 : ℤ) * k).natAbs)).sum : ℝ) =
              ((Brem - B₀ : ℕ) : ℝ) * (k : ℝ) := by
          simp only [sings, List.map_replicate, List.sum_replicate, smul_eq_mul, Nat.cast_mul]
          simp [Int.natAbs_neg]
        have hsings_le : ((Brem - B₀ : ℕ) : ℝ) * (k : ℝ) ≤ (3 / 2 + E) * (k : ℝ) := by
          rw [Nat.cast_sub hB0]; have h1 := (abs_le.mp hrem_bound).1; have h2 := (abs_le.mp hhalf).2
          nlinarith
        simp only [List.map_append, List.sum_append, Nat.cast_add]; linarith
    · push Not at hB0
      have hBrem_lt_mul : (Brem : ℝ) + 1 / 2 ≤ (Arem : ℝ) * α := by
        have hlt : (Brem : ℤ) + 1 ≤ round ((Arem : ℝ) * α) := by omega
        have h1 := (abs_le.mp (abs_sub_round ((Arem : ℝ) * α))).1
        have h2 : ((Brem : ℤ) + 1 : ℝ) ≤ (round ((Arem : ℝ) * α) : ℝ) := by exact_mod_cast hlt
        push_cast at h2; linarith
      let A₀ : ℕ := ⌈(Brem : ℝ) / α⌉₊
      have hA0_le : A₀ ≤ Arem := Nat.ceil_le.mpr ((div_le_iff₀ hα_pos).mpr (by linarith))
      have ⟨hlo, hhi⟩ := ceil_div_real_bounds (Brem := Brem) hα_pos hα1
      exact claim13_build_pos hk_pos ha hα hα_pos hrem_bound
        (hA0_le.trans hAp.le) (by omega) hA0_le hlo hhi
  · have hn_pos : 1 ≤ n := by omega
    have hBrem_lt : Brem < n := by omega
    have hBrem_le : (Brem : ℝ) ≤ (n : ℝ) - 1 := by
      have : (Brem : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : Brem + 1 ≤ n)
      linarith
    have hdiv_lt : (Brem : ℝ) / α ≤ (p : ℝ) := by
      rw [div_le_iff₀ hα_pos]; linarith [(abs_le.mp hpn).1]
    let A₁ : ℕ := ⌈(Brem : ℝ) / α⌉₊
    have hA1_le_p : A₁ ≤ p := Nat.ceil_le.mpr hdiv_lt
    have ⟨hlo, hhi⟩ := ceil_div_real_bounds (Brem := Brem) hα_pos hα1
    exact claim13_build_pos hk_pos ha hα hα_pos hrem_bound
      hA1_le_p hBrem_lt.le (hA1_le_p.trans (by omega)) hlo hhi

theorem claim13_partition {d Δ k a : ℕ} {w : Fin d → ℤ}
    (hk : 1 ≤ k) (ha : a ≤ k) (hw : ∀ i, w i = (a : ℤ) ∨ w i = -(k : ℤ))
    (hΔ : 2 ≤ Δ) (hd : 1 ≤ d)
    {R α : ℝ} (hRdef : R = (d : ℝ) ^ muExp Δ) (hR : 1 < R) (hα : α = (a : ℝ) / k)
    {pΔ nΔ : ℕ} (hpΔ : pΔ = (wordPos w).card)
    {δ : ℕ} (hδ1 : 2 ≤ δ) (hδ2 : δ ≤ stopDepth α R Δ pΔ + 1)
    {S : Finset (Fin d)} (hSsum : (∑ i ∈ S, w i).natAbs ≤ k)
    (hSpos : (wordPos w ∩ S).card ≤ effDenom α R Δ pΔ δ) :
    ∃ (r : ℕ) (P : Fin r → Finset (Fin d)),
      Pairwise (fun i j => Disjoint (P i) (P j)) ∧ Finset.univ.biUnion P = S ∧
      (∀ i, (P i).Nonempty) ∧
      (∀ i, ((wordPos w ∩ P i).card ≤ effDenom α R Δ pΔ (δ - 1) ∧
          (wordNeg w ∩ P i).card ≤ effNum α R Δ pΔ nΔ (δ - 1)) ∨ (P i).card = 1) ∧
      (∀ i, (∑ j ∈ P i, w j).natAbs ≤ k) ∧
      (∑ i : Fin r, ((∑ j ∈ P i, w j).natAbs : ℝ)) ≤ 7 * (k : ℝ) * R ∧
      ((3 ≤ R ∨ δ ≤ stopDepth α R Δ pΔ) →
        (∑ i : Fin r, ((∑ j ∈ P i, w j).natAbs : ℝ)) ≤ 5 * (k : ℝ) * R) := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hα_nonneg : 0 ≤ α := by rw [hα]; positivity
  have hdisj := wordPos_disjoint_wordNeg w S; have hunion := wordPos_union_wordNeg w S
  have hpΔ_le : pΔ ≤ d := hpΔ ▸ (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
  have htop := fracCost_top_le (α := α) hd hΔ hRdef hR hpΔ_le
  have hstop_lt := (stopDepth_lt (α := α) hd hΔ hRdef hR hpΔ_le).2
  let A := (wordPos w ∩ S).card; let B := (wordNeg w ∩ S).card
  have hSsum' : (((A : ℤ) * a - (B : ℤ) * k).natAbs : ℝ) ≤ (k : ℝ) := by
    rw [← sum_twoWeight_word hk hw S]; exact_mod_cast hSsum
  have hmk_part : ∀ (L : List (ℕ × ℕ)), (L.map Prod.fst).sum = A → (L.map Prod.snd).sum = B →
      (∀ ab ∈ L, 0 < ab.1 + ab.2) → ∃ P : Fin L.length → Finset (Fin d),
        Pairwise (fun i j => Disjoint (P i) (P j)) ∧ Finset.univ.biUnion P = S ∧
        (∀ i, (P i).Nonempty) ∧ (∀ i, (wordPos w ∩ P i).card = (L.get i).1) ∧
        (∀ i, (wordNeg w ∩ P i).card = (L.get i).2) := by
    intro L hLp hLn hne
    obtain ⟨P, hdP, huP, hnP, hpP, hnegP⟩ :=
      partition_two_sets (wordPos w ∩ S) (wordNeg w ∩ S) hdisj L hLp hLn hne
    have hPsub : ∀ i, P i ⊆ S := fun i x hx =>
      hunion ▸ huP ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
    refine ⟨P, hdP, huP.trans hunion, hnP, ?_, ?_⟩
    · intro i; rw [show wordPos w ∩ P i = (wordPos w ∩ S) ∩ P i by
        ext x; simp only [Finset.mem_inter]; exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, hPsub i h2⟩, h2⟩,
          fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩, hpP i]
    · intro i; rw [show wordNeg w ∩ P i = (wordNeg w ∩ S) ∩ P i by
        ext x; simp only [Finset.mem_inter]; exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, hPsub i h2⟩, h2⟩,
          fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩, hnegP i]
  by_cases ha0 : a = 0
  · let L := List.replicate A (1, 0) ++ List.replicate B (0, 1)
    have hLpos : (L.map Prod.fst).sum = A := by simp [L, List.map_replicate, List.sum_replicate]
    have hLneg : (L.map Prod.snd).sum = B := by simp [L, List.map_replicate, List.sum_replicate]
    obtain ⟨P, hdP, huP, hnP, hpP, hnegP⟩ := hmk_part L hLpos hLneg (fun ab hab => by
      simp only [L, List.mem_append, List.mem_replicate] at hab
      rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega)
    have hsum_le_k : (∑ i : Fin L.length, ((∑ j ∈ P i, w j).natAbs : ℝ)) ≤ (k : ℝ) := by
      have hB_le1 : B ≤ 1 := by
        have h1 : (((A : ℤ) * 0 - (B : ℤ) * k).natAbs : ℝ) ≤ (k : ℝ) := by simpa [ha0] using hSsum'
        have h2 : (B : ℝ) * (k : ℝ) ≤ (k : ℝ) := by
          simpa [natAbs_cast_eq_abs, abs_mul, abs_of_pos hk_pos] using h1
        exact_mod_cast (show (B : ℝ) ≤ 1 by nlinarith)
      have h1 : ∀ i : Fin L.length, ((∑ j ∈ P i, w j).natAbs : ℝ) =
        ((L.get i).2 : ℝ) * (k : ℝ) := by
        intro i; rw [sum_twoWeight_word hk hw (P i), hpP, hnegP, ha0]; simp [Int.natAbs_neg]
      simp_rw [h1, ← Finset.sum_mul]
      rw [show (∑ i : Fin L.length, ((L.get i).2 : ℝ)) = (B : ℝ) by
        exact_mod_cast (sum_fin_list_map L Prod.snd).trans hLneg]
      exact mul_le_of_le_one_left hk_pos.le (by exact_mod_cast hB_le1)
    refine ⟨L.length, P, hdP, huP, hnP, ?_, ?_, ?_, ?_⟩
    · intro i; right; rw [card_eq_wordPos_add_wordNeg, hpP, hnegP]
      have hm := List.get_mem L i; simp only [L, List.mem_append, List.mem_replicate] at hm
      rcases hm with ⟨_, h⟩ | ⟨_, h⟩ <;> [rw [h]; rw [h]] <;> norm_num
    · intro i; rw [sum_twoWeight_word hk hw (P i), hpP, hnegP, ha0]
      have hm := List.get_mem L i; simp only [L, List.mem_append, List.mem_replicate] at hm
      rcases hm with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> simp [Int.natAbs_neg]
    · nlinarith [zero_lt_one.trans hR]
    · intro _; nlinarith [zero_lt_one.trans hR]
  · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
    have hwt := twoWeight_natAbs_cast hk_pos hα
    let p := effDenom α R Δ pΔ (δ - 1); let n := effNum α R Δ pΔ nΔ (δ - 1)
    have hne_stop : δ - 1 ≠ stopDepth α R Δ pΔ + 1 := by omega
    have hp_eq : p = bestDenom α R (δ - 1) := ite_eq_right_iff.mpr (fun h => absurd h hne_stop)
    have hn_eq : n = bestNum α R (δ - 1) := ite_eq_right_iff.mpr (fun h => absurd h hne_stop)
    have hp_pos : 1 ≤ p := hp_eq ▸ bestDenom_pos α R (δ - 1)
    have hpn : |(p : ℝ) * α - (n : ℝ)| ≤ 1 / 2 :=
      hp_eq ▸ hn_eq ▸ abs_bestDenom_mul_sub_bestNum_le_half hα_nonneg R (δ - 1)
    have hfc_pos_of : ∀ {δ' : ℕ}, δ' < stopDepth α R Δ pΔ → 0 < fracCost α R δ' := fun hlt =>
      fracCost_pos_of_twoR_lt hR (hstop_lt _ hlt)
    have hpn_fc : |(p : ℝ) * α - (n : ℝ)| = (p : ℝ) * fracCost α R (δ - 1) := by
      rw [hp_eq, hn_eq, bestNum_cast_eq_round hα_nonneg]
      have hrat : fracRatio α (bestDenom α R (δ - 1)) = fracCost α R (δ - 1) := by
        rw [show δ - 1 =
          δ - 2 + 1 by omega]; exact fracRatio_bestDenom_succ hR (hfc_pos_of (by omega))
      rw [fracRatio_eq, distToInt_eq] at hrat
      have hp_ne : (bestDenom α R (δ - 1) : ℝ) ≠ 0 := by
        have := bestDenom_pos α R (δ - 1); exact_mod_cast (by omega : bestDenom α R (δ - 1) ≠ 0)
      rw [← hrat, mul_div_cancel₀ _ hp_ne]
    let q : ℕ := if n = 0 then A / p else min (A / p) (B / n)
    have hqp_le : q * p ≤ A := by
      dsimp [q]; split_ifs
      · exact Nat.div_mul_le_self A p
      · exact (Nat.mul_le_mul_right p (min_le_left _ _)).trans (Nat.div_mul_le_self A p)
    have hqn_le : q * n ≤ B := by
      dsimp [q]; split_ifs with hn0
      · simp [hn0]
      · exact (Nat.mul_le_mul_right n (min_le_right _ _)).trans (Nat.div_mul_le_self B n)
    have hrem_case : A - q * p < p ∨ (1 ≤ n ∧ B - q * n < n) := by
      have hAp := Nat.lt_mul_div_succ A hp_pos
      rw [mul_add, mul_one, mul_comm p (A / p)] at hAp
      dsimp [q]; split_ifs with hn0
      · left; omega
      · rcases le_total (A / p) (B / n) with hmin | hmin
        · left; rw [min_eq_left hmin]; omega
        · right; refine ⟨Nat.pos_of_ne_zero hn0, ?_⟩; rw [min_eq_right hmin]
          have hBn := Nat.lt_mul_div_succ B (Nat.pos_of_ne_zero hn0)
          rw [mul_add, mul_one, mul_comm n (B / n)] at hBn; omega
    let E : ℝ := (q : ℝ) * (p : ℝ) * fracCost α R (δ - 1)
    have hAB_sum : |(A : ℝ) * α - (B : ℝ)| ≤ 1 := by
      have h1 := hwt A B; exact le_of_mul_le_mul_left (by linarith) hk_pos
    have hrem_bound : |((A - q * p : ℕ) : ℝ) * α - ((B - q * n : ℕ) : ℝ)| ≤ 1 + E := by
      rw [Nat.cast_sub hqp_le, Nat.cast_sub hqn_le, Nat.cast_mul, Nat.cast_mul]
      have heq : ((A : ℝ) - (q : ℝ) * (p : ℝ)) * α - ((B : ℝ) - (q : ℝ) * (n : ℝ)) =
          ((A : ℝ) * α - (B : ℝ)) - (q : ℝ) * ((p : ℝ) * α - (n : ℝ)) := by ring
      have hq_abs : |(q : ℝ) * ((p : ℝ) * α - (n : ℝ))| = (q : ℝ) * |(p : ℝ) * α - (n : ℝ)| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
      rw [heq]; calc |((A : ℝ) * α - (B : ℝ)) - (q : ℝ) * ((p : ℝ) * α - (n : ℝ))|
          ≤ |(A : ℝ) * α - (B : ℝ)| + |(q : ℝ) * ((p : ℝ) * α - (n : ℝ))| := abs_sub _ _
        _ ≤ 1 + (q : ℝ) * |(p : ℝ) * α - (n : ℝ)| := by linarith
        _ = 1 + E := by rw [hpn_fc]; dsimp [E]; ring
    obtain ⟨Lrem, hLrem_fst, hLrem_snd, hLrem_ne, hLrem_bd, hLrem_wt, hLrem_sum⟩ :=
      claim13_rem_list hk ha1 ha hα hpn hrem_bound hrem_case
    let L := List.replicate q (p, n) ++ Lrem
    have hLpos : (L.map Prod.fst).sum = A := by
      simp [L, List.map_replicate, List.sum_replicate, smul_eq_mul, hLrem_fst]; omega
    have hLneg : (L.map Prod.snd).sum = B := by
      simp [L, List.map_replicate, List.sum_replicate, smul_eq_mul, hLrem_snd]; omega
    obtain ⟨P, hdP, huP, hnP, hpP, hnegP⟩ := hmk_part L hLpos hLneg (fun ab hab => by
      simp only [L, List.mem_append, List.mem_replicate] at hab
      rcases hab with ⟨_, rfl⟩ | h <;> [omega; exact hLrem_ne ab h])
    have hA_fc_stop : δ ≤ stopDepth α R Δ pΔ → (A : ℝ) * fracCost α R (δ - 1) ≤ R := by
      intro hδstop
      have hA_le_p' : (A : ℝ) ≤ (bestDenom α R δ : ℝ) := by
        have h := hSpos; rw [effDenom_eq, ite_eq_right_iff.mpr (by omega)] at h; exact_mod_cast h
      have hfc_pos := hfc_pos_of (by omega : δ - 1 < stopDepth α R Δ pΔ)
      have hlt := bestDenom_lt_div hR hfc_pos; rw [show δ - 1 + 1 = δ by omega] at hlt
      have hmul := (lt_div_iff₀ hfc_pos).mp hlt
      have h1 := mul_le_mul_of_nonneg_right hA_le_p' hfc_pos.le; linarith
    have hE_le_2R : E ≤ 2 * R := by
      have hE_le_A : E ≤ (A : ℝ) * fracCost α R (δ - 1) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hqp_le) (fracCost_nonneg _ _ _)
      by_cases hδstop : δ ≤ stopDepth α R Δ pΔ
      · linarith [hA_fc_stop hδstop, zero_lt_one.trans hR]
      · have hδeq : δ = stopDepth α R Δ pΔ + 1 := by omega
        have hA_le_pΔ : (A : ℝ) ≤ (pΔ : ℝ) := by
          have h := hSpos; rw [effDenom_eq] at h; simp only [hδeq,
            ↓reduceIte] at h; exact_mod_cast h
        have h1 := mul_le_mul_of_nonneg_right hA_le_pΔ (fracCost_nonneg α R (δ - 1))
        rw [show δ - 1 = stopDepth α R Δ pΔ by omega] at h1 hE_le_A; linarith [htop.2.2]
    have htotal_sum : (∑ i : Fin L.length, ((∑ j ∈ P i, w j).natAbs : ℝ)) ≤
      (2 + 2 * E) * (k : ℝ) := by
      have h1 : ∀ i : Fin L.length, ((∑ j ∈ P i, w j).natAbs : ℝ) =
          ((((L.get i).1 : ℤ) * a - ((L.get i).2 : ℤ) * k).natAbs : ℝ) := fun i => by
        rw [sum_twoWeight_word hk hw (P i), hpP, hnegP]
      simp_rw [h1]
      have hmap : (∑ i : Fin L.length, ((((L.get i).1 : ℤ) * a -
        ((L.get i).2 : ℤ) * k).natAbs : ℝ)) =
          ((L.map (fun ab => ((ab.1 : ℤ) * a - (ab.2 : ℤ) * k).natAbs)).sum : ℝ) := by
        exact_mod_cast sum_fin_list_map L (fun ab => ((ab.1 : ℤ) * a - (ab.2 : ℤ) * k).natAbs)
      rw [hmap]; simp only [L, List.map_append, List.sum_append, Nat.cast_add, List.map_replicate,
        List.sum_replicate, smul_eq_mul]
      have hblk : (((q * ((p : ℤ) * a - (n : ℤ) * k).natAbs : ℕ)) : ℝ) = E * (k : ℝ) := by
        push_cast; rw [hwt p n, hpn_fc]; dsimp [E]; ring
      rw [hblk]; linarith
    refine ⟨L.length, P, hdP, huP, hnP, ?_, ?_, ?_, ?_⟩
    · intro i; rw [hpP, hnegP]; have hm := List.get_mem L i
      simp only [L, List.mem_append, List.mem_replicate] at hm
      rcases hm with ⟨_, h⟩ | h
      · rw [h]; exact Or.inl ⟨le_rfl, le_rfl⟩
      · rcases hLrem_bd (L.get i) h with ⟨hp1, hn1⟩ | h1
        · exact Or.inl ⟨hp1, hn1⟩
        · right; rw [card_eq_wordPos_add_wordNeg, hpP, hnegP]; exact h1
    · intro i; rw [sum_twoWeight_word hk hw (P i), hpP, hnegP]
      have hm := List.get_mem L i; simp only [L, List.mem_append, List.mem_replicate] at hm
      rcases hm with ⟨_, h⟩ | h
      · rw [h]; exact_mod_cast (show (((p : ℤ) * a - (n : ℤ) * k).natAbs : ℝ) ≤ (k : ℝ) by
          rw [hwt]; nlinarith [hpn])
      · exact hLrem_wt _ h
    · exact htotal_sum.trans (by
        calc (2 + 2 * E) * (k : ℝ) ≤ (2 + 4 * R) * (k : ℝ) := by nlinarith only [hE_le_2R, hk_pos]
          _ ≤ 7 * (k : ℝ) * R := by nlinarith only [hR, hk_pos])
    · rintro (hR3 | hδstop)
      · exact htotal_sum.trans (by
          calc (2 + 2 * E) * (k : ℝ) ≤ (2 + 4 * R) * (k : ℝ) := by nlinarith only [hE_le_2R, hk_pos]
            _ ≤ 5 * (k : ℝ) * R := by nlinarith only [hR3, hk_pos])
      · have hE_le_R : E ≤ R := (mul_le_mul_of_nonneg_right (by exact_mod_cast hqp_le)
          (fracCost_nonneg _ _ _)).trans (hA_fc_stop hδstop)
        exact htotal_sum.trans (by
          calc (2 + 2 * E) * (k : ℝ) ≤ (2 + 2 * R) * (k : ℝ) := by nlinarith only [hE_le_R, hk_pos]
            _ ≤ 5 * (k : ℝ) * R := by nlinarith only [hR, hk_pos])

end Claim13


/-! ### Section 6: Lemma 14 — Multi-Weight Partition -/

section Lemma14

private theorem floor_div_mul_bounds (x y : ℕ) (hy : 1 ≤ y) :
    (x / y) * y ≤ x ∧ x < (x / y) * y + y := by
  have h1 := Nat.div_add_mod x y; have h2 := Nat.mod_lt x hy; rw [Nat.mul_comm] at h1
  exact ⟨Nat.div_mul_le_self x y, by omega⟩

private theorem ceil_div_mul_bounds (x y : ℕ) (hy : 1 ≤ y) (hx : 1 ≤ x) :
    x ≤ ((x + y - 1) / y) * y ∧ ((x + y - 1) / y) * y < x + y := by
  have h1 := Nat.div_add_mod (x + y - 1) y; have h2 := Nat.mod_lt (x + y - 1) hy
  have h3 := Nat.div_mul_le_self (x + y - 1) y; rw [Nat.mul_comm] at h1
  exact ⟨by omega, by omega⟩

private theorem lemma14_step_nonneg {k a c b d_cnt : ℕ} {remSum : ℤ}
    (ha1 : 1 ≤ a) (ha : a ≤ k) (hc : 1 ≤ c) (hb1 : 1 ≤ b) (hb : b ≤ k) (hd1 : 1 ≤ d_cnt)
    (hrem0 : 0 ≤ remSum) (hrem1 : remSum ≤ k) :
    ∃ m n : ℕ, m ≤ c ∧ n ≤ d_cnt ∧ 0 < m + n ∧ (m = c ∨ n = d_cnt) ∧
      ((m : ℤ) * a - (n : ℤ) * b).natAbs ≤ k ∧
      (remSum - ((m : ℤ) * a - (n : ℤ) * b)).natAbs ≤ k ∧
      (0 < m → 0 < n → ((m : ℤ) * a - (n : ℤ) * b).natAbs ≤ max a b) := by
  by_cases hcmp : d_cnt * b ≤ c * a
  · let m := (d_cnt * b + a - 1) / a
    have hlt : d_cnt * b + a - 1 < (c + 1) * a := by
      have h1 : d_cnt * b + a - 1 < d_cnt * b + a := by omega
      have h2 : d_cnt * b + a ≤ (c + 1) * a := by nlinarith
      omega
    have hm_c : m ≤ c := Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul ha1).mpr hlt)
    have hbd := ceil_div_mul_bounds (d_cnt * b) a ha1 (Nat.mul_pos hd1 hb1)
    have hlo : (d_cnt : ℤ) * b ≤ (m : ℤ) * a := by dsimp [m]; exact_mod_cast hbd.1
    have hhi : (m : ℤ) * a < (d_cnt : ℤ) * b + a := by dsimp [m]; exact_mod_cast hbd.2
    exact ⟨m, d_cnt, hm_c, le_rfl, Nat.add_pos_right m hd1, Or.inr rfl,
      by omega, by omega, fun _ _ => by omega⟩
  · let n := (c * a) / b
    have hn_d : n ≤ d_cnt := (Nat.div_le_iff_le_mul hb1).mpr (by omega)
    have hbd := floor_div_mul_bounds (c * a) b hb1
    have hlo : (n : ℤ) * b ≤ (c : ℤ) * a := by dsimp [n]; exact_mod_cast hbd.1
    have hhi : (c : ℤ) * a < (n : ℤ) * b + b := by dsimp [n]; exact_mod_cast hbd.2
    exact ⟨c, n, le_rfl, hn_d, Nat.add_pos_left hc n, Or.inl rfl,
      by omega, by omega, fun _ _ => by omega⟩

private theorem lemma14_step_counts {k a c b d_cnt : ℕ} {remSum : ℤ}
    (ha1 : 1 ≤ a) (ha : a ≤ k) (hc : 1 ≤ c) (hb1 : 1 ≤ b) (hb : b ≤ k) (hd1 : 1 ≤ d_cnt)
    (hrem : |remSum| ≤ k) :
    ∃ m n : ℕ, m ≤ c ∧ n ≤ d_cnt ∧ 0 < m + n ∧ (m = c ∨ n = d_cnt) ∧
      ((m : ℤ) * a - (n : ℤ) * b).natAbs ≤ k ∧
      (remSum - ((m : ℤ) * a - (n : ℤ) * b)).natAbs ≤ k ∧
      (0 < m → 0 < n → ((m : ℤ) * a - (n : ℤ) * b).natAbs ≤ max a b) := by
  have hrem_le : -(k : ℤ) ≤ remSum ∧ remSum ≤ k := abs_le.mp hrem
  by_cases hsign : 0 ≤ remSum
  · exact lemma14_step_nonneg ha1 ha hc hb1 hb hd1 hsign hrem_le.2
  · obtain ⟨n, m, hn_d, hm_c, hnm, hmn, hwt, hrem', hmix⟩ :=
      lemma14_step_nonneg (c := d_cnt) (d_cnt := c) (remSum := -remSum)
        hb1 hb hd1 ha1 ha hc (by omega) (by omega)
    refine ⟨m, n, hm_c, hn_d, by omega, hmn.symm, ?_, ?_, fun hm0 hn0 => ?_⟩
    · rw [← Int.natAbs_neg, neg_sub]; exact hwt
    · rw [← Int.natAbs_neg]; convert hrem' using 2; ring
    · rw [← Int.natAbs_neg, neg_sub, max_comm]; exact hmix hn0 hm0

private theorem filter_sdiff_disj_eq {d : ℕ} {w : Fin d → ℤ} {U A B : Finset (Fin d)}
    {va vb v : ℤ} (hva : ∀ i ∈ A, w i = va) (hvb : ∀ i ∈ B, w i = vb)
    (hneA : v ≠ va) (hneB : v ≠ vb) :
    (U \ (A ∪ B)).filter (fun i => w i = v) = U.filter (fun i => w i = v) := by
  ext i; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union]
  refine ⟨fun ⟨⟨hi, _⟩, hw⟩ => ⟨hi, hw⟩, fun ⟨hi, hw⟩ => ⟨⟨hi, fun hm => ?_⟩, hw⟩⟩
  rcases hm with hA | hB
  · exact hneA (hw ▸ hva i hA)
  · exact hneB (hw ▸ hvb i hB)

private theorem filter_sdiff_self_eq {d : ℕ} {w : Fin d → ℤ} {U A B : Finset (Fin d)}
    {va vb : ℤ} (hvb : ∀ i ∈ B, w i = vb) (hne : va ≠ vb) :
    (U \ (A ∪ B)).filter (fun i => w i = va) = U.filter (fun i => w i = va) \ A := by
  ext i; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union]
  refine ⟨fun ⟨⟨hi, hn⟩, hw⟩ => ⟨⟨hi, hw⟩, fun hA => hn (Or.inl hA)⟩,
    fun ⟨⟨hi, hw⟩, hn⟩ => ⟨⟨hi, fun hm => hm.elim hn (fun hB => hne (hw ▸ hvb i hB))⟩, hw⟩⟩

private theorem step_list_props {d k : ℕ} {w : Fin d → ℤ} {s : ℤ} (hs : s = 1 ∨ s = -1)
    {p : ℕ × ℕ} {tail : List (ℕ × ℕ)} {U A B : Finset (Fin d)} {m : ℕ} {vb : ℤ}
    (hsp : ∀ r ∈ p :: tail, 1 ≤ r.1 ∧ r.1 ≤ k ∧ 1 ≤ r.2)
    (hnd : ((p :: tail).map Prod.fst).Nodup)
    (hU : ∀ r ∈ p :: tail, (U.filter (fun i => w i = s * (r.1 : ℤ))).card = r.2)
    (hm : m ≤ p.2) (hA_sub : A ⊆ U.filter (fun i => w i = s * (p.1 : ℤ))) (hA_card : A.card = m)
    (hB_val : ∀ i ∈ B, w i = vb) (hne_vb : ∀ r : ℕ, 1 ≤ r → s * (r : ℤ) ≠ vb) :
    let xs' := if m = p.2 then tail else (p.1, p.2 - m) :: tail
    (∀ r ∈ xs', 1 ≤ r.1 ∧ r.1 ≤ k ∧ 1 ≤ r.2) ∧ (xs'.map Prod.fst).Nodup ∧
      (∀ r ∈ xs', ((U \ (A ∪ B)).filter (fun i => w i = s * (r.1 : ℤ))).card = r.2) ∧
      (∀ i ∈ U \ (A ∪ B), ∀ r ∈ p :: tail,
        w i = s * (r.1 : ℤ) → ∃ r' ∈ xs', w i = s * (r'.1 : ℤ)) := by
  intro xs'
  have hp_sp := hsp p List.mem_cons_self
  have hA_val : ∀ i ∈ A, w i = s * (p.1 : ℤ) := fun i hi => (Finset.mem_filter.mp (hA_sub hi)).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hrm; dsimp [xs'] at hrm; split_ifs at hrm
    · exact hsp r (List.mem_cons_of_mem p hrm)
    · rcases List.mem_cons.mp hrm with rfl | ht
      · exact ⟨hp_sp.1, hp_sp.2.1, by omega⟩
      · exact hsp r (List.mem_cons_of_mem p ht)
  · dsimp [xs']; split_ifs <;> [exact (List.nodup_cons.mp hnd).2; exact hnd]
  · intro r hrm
    have hr_sp : 1 ≤ r.1 := by
      dsimp [xs'] at hrm; split_ifs at hrm
      · exact (hsp r (List.mem_cons_of_mem p hrm)).1
      · rcases List.mem_cons.mp hrm with rfl | ht
        · exact hp_sp.1
        · exact (hsp r (List.mem_cons_of_mem p ht)).1
    dsimp [xs'] at hrm; split_ifs at hrm
    · have hne : s * (r.1 : ℤ) ≠ s * (p.1 : ℤ) := fun h => (List.nodup_cons.mp hnd).1
        ((by rcases hs with rfl | rfl <;> omega : r.1 = p.1) ▸ List.mem_map_of_mem hrm)
      rw [filter_sdiff_disj_eq hA_val hB_val hne (hne_vb r.1 hr_sp)]
      exact hU r (List.mem_cons_of_mem p hrm)
    · rcases List.mem_cons.mp hrm with hre | ht
      · subst hre
        rw [filter_sdiff_self_eq hB_val (hne_vb p.1 hp_sp.1), Finset.card_sdiff,
          Finset.inter_eq_left.mpr hA_sub, hU p List.mem_cons_self, hA_card]
      · have hne : s * (r.1 : ℤ) ≠ s * (p.1 : ℤ) := fun h => (List.nodup_cons.mp hnd).1
          ((by rcases hs with rfl | rfl <;> omega : r.1 = p.1) ▸ List.mem_map_of_mem ht)
        rw [filter_sdiff_disj_eq hA_val hB_val hne (hne_vb r.1 hr_sp)]
        exact hU r (List.mem_cons_of_mem p ht)
  · intro i hiU' r hrm hwi
    have hiU := (Finset.mem_sdiff.mp hiU').1; have hin := (Finset.mem_sdiff.mp hiU').2
    rcases List.mem_cons.mp hrm with hre | ht
    · rw [hre] at hwi; dsimp [xs']; split_ifs with hmp
      · exfalso; have hAeq : A = U.filter (fun j => w j = s * (p.1 : ℤ)) :=
          Finset.eq_of_subset_of_card_le hA_sub (by rw [hA_card, hU p List.mem_cons_self, hmp])
        exact hin (Finset.mem_union_left _ (hAeq ▸ Finset.mem_filter.mpr ⟨hiU, hwi⟩))
      · exact ⟨(p.1, p.2 - m), List.mem_cons_self, hwi⟩
    · dsimp [xs']; split_ifs <;> [exact ⟨r, ht, hwi⟩; exact ⟨r, List.mem_cons_of_mem _ ht, hwi⟩]

private theorem greedy_single_sign {d k : ℕ} (w : Fin d → ℤ) (s : ℤ) (hs_sign : s = 1 ∨ s = -1)
    (xs : List (ℕ × ℕ)) (U : Finset (Fin d))
    (hsp : ∀ p ∈ xs, 1 ≤ p.1 ∧ p.1 ≤ k ∧ 1 ≤ p.2) (hnd : (xs.map Prod.fst).Nodup)
    (hU : ∀ p ∈ xs, (U.filter (fun i => w i = s * (p.1 : ℤ))).card = p.2)
    (hUs : ∀ i ∈ U, ∃ p ∈ xs, w i = s * (p.1 : ℤ)) (hr : (∑ i ∈ U, w i).natAbs ≤ k) :
    ∃ (η : ℕ) (P : Fin η → Finset (Fin d)),
      η ≤ xs.length ∧ Pairwise (fun i j => Disjoint (P i) (P j)) ∧
      Finset.univ.biUnion P = U ∧ (∀ t, (P t).Nonempty) ∧
      (∀ t, ((P t).image w).card ≤ 2) ∧ (∀ t, (∑ i ∈ P t, w i).natAbs ≤ k) ∧
      (∀ t, (∃ i ∈ P t, 0 < w i) → (∃ j ∈ P t, w j < 0) →
        (∑ i ∈ P t, w i).natAbs ≤ (P t).sup (fun i => (w i).natAbs)) := by
  let P : Fin xs.length → Finset (Fin d) :=
    fun t => U.filter (fun i => w i = s * ((xs.get t).1 : ℤ))
  have hsw : ∀ i ∈ U, 0 ≤ s * w i := fun i hi => by
    obtain ⟨r, _, hwi⟩ := hUs i hi; rcases hs_sign with rfl | rfl <;> nlinarith
  refine ⟨xs.length, P, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t₁ t₂ ht; rw [Finset.disjoint_filter]; intro i _ h1 h2; apply ht
    have hidx : (xs.map Prod.fst)[t₁.1]'(by simp) = (xs.map Prod.fst)[t₂.1]'(by simp) := by
      simp only [List.getElem_map]; rw [List.get_eq_getElem] at h1 h2
      rcases hs_sign with rfl | rfl <;> omega
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hidx)
  · ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, P, Finset.mem_filter]
    exact ⟨fun ⟨_, hi, _⟩ => hi, fun hi => by
      obtain ⟨r, hrm, hwi⟩ := hUs i hi; obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hrm
      exact ⟨idx, hi, by rw [hidx]; exact hwi⟩⟩
  · intro t
    have h1 : (P t).card = (xs.get t).2 := hU (xs.get t) (List.get_mem _ _)
    have h2 := (hsp (xs.get t) (List.get_mem _ _)).2.2; exact Finset.card_pos.mp (by omega)
  · intro t
    have hsub : (P t).image w ⊆ {s * ((xs.get t).1 : ℤ)} := fun z hz => by
      rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩; simp [(Finset.mem_filter.mp hi).2]
    exact (Finset.card_le_card hsub).trans (by simp)
  · intro t
    have hPsub : P t ⊆ U := Finset.filter_subset _ _
    have hs := Finset.sum_le_sum_of_subset_of_nonneg hPsub (fun i hi _ => hsw i hi)
    simp only [← Finset.mul_sum] at hs
    have hP0 := Finset.sum_nonneg (fun i hi => hsw i (hPsub hi))
    have hU0 := Finset.sum_nonneg hsw
    simp only [← Finset.mul_sum] at hP0 hU0
    rcases hs_sign with rfl | rfl <;> omega
  · intro t ⟨i, hi, hwi⟩ ⟨j, hj, hwj⟩; exfalso
    have hi' := hsw i (Finset.filter_subset _ _ hi); have hj' := hsw j (Finset.filter_subset _ _ hj)
    rcases hs_sign with rfl | rfl <;> nlinarith

private theorem greedy_pair_partition {d k : ℕ} (w : Fin d → ℤ)
    (posList negList : List (ℕ × ℕ)) (U : Finset (Fin d))
    (hpos_sp : ∀ p ∈ posList, 1 ≤ p.1 ∧ p.1 ≤ k ∧ 1 ≤ p.2)
    (hneg_sp : ∀ q ∈ negList, 1 ≤ q.1 ∧ q.1 ≤ k ∧ 1 ≤ q.2)
    (hpos_nd : (posList.map Prod.fst).Nodup) (hneg_nd : (negList.map Prod.fst).Nodup)
    (hUp : ∀ p ∈ posList, (U.filter (fun i => w i = (p.1 : ℤ))).card = p.2)
    (hUn : ∀ q ∈ negList, (U.filter (fun i => w i = -(q.1 : ℤ))).card = q.2)
    (hUs : ∀ i ∈ U, (∃ p ∈ posList, w i = (p.1 : ℤ)) ∨ (∃ q ∈ negList, w i = -(q.1 : ℤ)))
    (hrem : (∑ i ∈ U, w i).natAbs ≤ k) :
    ∃ (η : ℕ) (P : Fin η → Finset (Fin d)),
      η ≤ posList.length + negList.length ∧
      Pairwise (fun i j => Disjoint (P i) (P j)) ∧ Finset.univ.biUnion P = U ∧
      (∀ t, (P t).Nonempty) ∧ (∀ t, ((P t).image w).card ≤ 2) ∧
      (∀ t, (∑ i ∈ P t, w i).natAbs ≤ k) ∧
      (∀ t, (∃ i ∈ P t, 0 < w i) → (∃ j ∈ P t, w j < 0) →
        (∑ i ∈ P t, w i).natAbs ≤ (P t).sup (fun i => (w i).natAbs)) := by
  classical
  induction hN : posList.length + negList.length using Nat.strong_induction_on
    generalizing posList negList U with
  | ind N ih =>
    match posList, negList with
    | [], [] =>
      have hU0 : U = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => by
        rcases hUs i hi with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> simp at h
      exact ⟨0, Fin.elim0, Nat.zero_le N, fun i => i.elim0, by simp [hU0], fun i => i.elim0,
        fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | [], q :: negTail =>
      obtain ⟨η, P, hη, hdP, huP, hnP, hiP, hsP, hmP⟩ := greedy_single_sign w (-1) (Or.inr rfl)
        (q :: negTail) U hneg_sp hneg_nd (by simpa using hUn)
        (fun i hi => by rcases hUs i hi with ⟨_, hp, _⟩ | hq <;> [simp at hp; simpa using hq]) hrem
      exact ⟨η, P, by simp only [List.length_nil, List.length_cons, zero_add] at hN hη; omega,
        hdP, huP, hnP, hiP, hsP, hmP⟩
    | p :: posTail, [] =>
      obtain ⟨η, P, hη, hdP, huP, hnP, hiP, hsP, hmP⟩ := greedy_single_sign w 1 (Or.inl rfl)
        (p :: posTail) U hpos_sp hpos_nd (by simpa using hUp)
        (fun i hi => by rcases hUs i hi with hp | ⟨_, hq, _⟩ <;> [simpa using hp; simp at hq]) hrem
      exact ⟨η, P, by simp only [List.length_nil, List.length_cons, add_zero] at hN hη; omega,
        hdP, huP, hnP, hiP, hsP, hmP⟩
    | p :: posTail, q :: negTail =>
      have ha_sp := hpos_sp p List.mem_cons_self; have hb_sp := hneg_sp q List.mem_cons_self
      have hr_abs : |∑ i ∈ U, w i| ≤ (k : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hrem
      obtain ⟨m, n, hm_c, hn_d, _, hm_or_n, hs_wt, hrem_wt, hs_mixed⟩ :=
        lemma14_step_counts ha_sp.1 ha_sp.2.1 ha_sp.2.2 hb_sp.1 hb_sp.2.1 hb_sp.2.2 hr_abs
      have hUa := hUp p List.mem_cons_self; have hUb := hUn q List.mem_cons_self
      obtain ⟨A, hA_sub, hA_card⟩ :=
        Finset.exists_subset_card_eq (show m ≤ _ by rw [hUa]; exact hm_c)
      obtain ⟨B, hB_sub, hB_card⟩ :=
        Finset.exists_subset_card_eq (show n ≤ _ by rw [hUb]; exact hn_d)
      let P₀ := A ∪ B; let U' := U \ P₀
      let posList' := if m = p.2 then posTail else (p.1, p.2 - m) :: posTail
      let negList' := if n = q.2 then negTail else (q.1, q.2 - n) :: negTail
      have hA_val : ∀ i ∈ A, w i = (p.1 : ℤ) := fun i hi => (Finset.mem_filter.mp (hA_sub hi)).2
      have hB_val : ∀ i ∈ B, w i = -(q.1 : ℤ) := fun i hi => (Finset.mem_filter.mp (hB_sub hi)).2
      have hdisj_AB : Disjoint A B := Finset.disjoint_left.mpr fun i hiA hiB => by
        have := hA_val i hiA; have := hB_val i hiB; omega
      have hP₀_sum : ∑ i ∈ P₀, w i = (m : ℤ) * p.1 - (n : ℤ) * q.1 := by
        rw [Finset.sum_union hdisj_AB]
        have h1 : ∑ i ∈ A, w i = (m : ℤ) * p.1 := by
          rw [Finset.sum_congr rfl hA_val, Finset.sum_const, hA_card, nsmul_eq_mul]
        have h2 : ∑ i ∈ B, w i = -((n : ℤ) * q.1) := by
          trans ∑ _i ∈ B, -(q.1 : ℤ)
          · exact Finset.sum_congr rfl hB_val
          · rw [Finset.sum_const, hB_card, nsmul_eq_mul]; ring
        rw [h1, h2]; ring
      have hP₀_sub : P₀ ⊆ U := fun i hi => (Finset.mem_union.mp hi).elim
        (fun h => (Finset.mem_filter.mp (hA_sub h)).1)
        (fun h => (Finset.mem_filter.mp (hB_sub h)).1)
      have hU'_sum : ∑ i ∈ U', w i = (∑ i ∈ U, w i) - ((m : ℤ) * p.1 - (n : ℤ) * q.1) := by
        have := Finset.sum_sdiff hP₀_sub (f := w); linarith
      have hN' : posList'.length + negList'.length < N := by
        rw [← hN]; dsimp [posList', negList']
        rcases hm_or_n with hm | hn
        · simp only [hm, ↓reduceIte]; by_cases hnq : n = q.2 <;> simp [hnq]; omega
        · simp only [hn, ↓reduceIte]; by_cases hmp : m = p.2 <;> simp [hmp]; omega
      have hP1 := step_list_props (s := 1) (Or.inl rfl) hpos_sp hpos_nd (by simpa using hUp)
        hm_c (by simpa using hA_sub) hA_card hB_val (fun r hr => by omega)
      have hP2 := step_list_props (s := -1) (Or.inr rfl) hneg_sp hneg_nd (by simpa using hUn)
        hn_d (by simpa using hB_sub) hB_card hA_val (fun r hr => by omega)
      have hU'_eq : U' = U \ (B ∪ A) := by simp [U', P₀, Finset.union_comm]
      have hU'_supp : ∀ i ∈ U',
          (∃ r ∈ posList', w i = (r.1 : ℤ)) ∨ (∃ r ∈ negList', w i = -(r.1 : ℤ)) := fun i hi => by
        rcases hUs i (Finset.mem_sdiff.mp hi).1 with ⟨r, hrm, hwi⟩ | ⟨r, hrm, hwi⟩
        · exact Or.inl (by simpa using hP1.2.2.2 i hi r hrm (by simpa using hwi))
        · exact Or.inr (by simpa using hP2.2.2.2 i (hU'_eq ▸ hi) r hrm (by simpa using hwi))
      obtain ⟨η', P', hη', hP'_disj, hP'_union, hP'_ne, hP'_img, hP'_sum, hP'_mix⟩ :=
        ih (posList'.length + negList'.length) hN' posList' negList' U' hP1.1 hP2.1 hP1.2.1
          hP2.2.1 (by simpa using hP1.2.2.1) (by simpa [← hU'_eq] using hP2.2.2.1)
          hU'_supp (by rwa [hU'_sum]) rfl
      obtain ⟨hP_disj, hP_union⟩ := prepend_part_props P₀ P' hP₀_sub hP'_disj hP'_union
      refine ⟨η' + 1, prependPart P₀ P', by omega, hP_disj, hP_union, ?_, ?_, ?_, ?_⟩
      · intro t; rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨j, rfl⟩
        · by_cases hm0 : 0 < m
          · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
            exact ⟨x, Finset.mem_union_left _ hx⟩
          · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
            exact ⟨x, Finset.mem_union_right _ hx⟩
        · exact hP'_ne j
      · intro t; rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨j, rfl⟩
        · have hsub : P₀.image w ⊆ {(p.1 : ℤ), -(q.1 : ℤ)} := fun z hz => by
            rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
            rcases Finset.mem_union.mp hi with hiA | hiB
            · simp [hA_val i hiA]
            · simp [hB_val i hiB]
          exact (Finset.card_le_card hsub).trans Finset.card_le_two
        · exact hP'_img j
      · intro t; rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨j, rfl⟩
        · simp only [prependPart, Fin.cases_zero, hP₀_sum]; exact hs_wt
        · exact hP'_sum j
      · intro t ⟨i, hi, hwi⟩ ⟨j, hj, hwj⟩; rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨j', rfl⟩
        · simp only [prependPart, Fin.cases_zero] at hi hj ⊢
          have hm_pos : 0 < m := by
            rcases Finset.mem_union.mp hi with hiA | hiB
            · have := Finset.card_pos.mpr ⟨i, hiA⟩; omega
            · have := hB_val i hiB; omega
          have hn_pos : 0 < n := by
            rcases Finset.mem_union.mp hj with hjA | hjB
            · have := hA_val j hjA; omega
            · have := Finset.card_pos.mpr ⟨j, hjB⟩; omega
          rw [hP₀_sum]
          have ha_sup : p.1 ≤ P₀.sup (fun x => (w x).natAbs) := by
            have := Finset.le_sup (f := fun x => (w x).natAbs) hi
            rcases Finset.mem_union.mp hi with hiA | hiB
            · rw [hA_val i hiA] at this; simpa using this
            · have := hB_val i hiB; omega
          have hb_sup : q.1 ≤ P₀.sup (fun x => (w x).natAbs) := by
            have := Finset.le_sup (f := fun x => (w x).natAbs) hj
            rcases Finset.mem_union.mp hj with hjA | hjB
            · have := hA_val j hjA; omega
            · rw [hB_val j hjB, Int.natAbs_neg] at this; simpa using this
          exact (hs_mixed hm_pos hn_pos).trans (max_le ha_sup hb_sup)
        · exact hP'_mix j' ⟨i, hi, hwi⟩ ⟨j, hj, hwj⟩

theorem lemma14_multiweight_partition {d k : ℕ} (w : Fin d → ℤ)
    (hwi : ∀ i, (w i).natAbs ≤ k) (hsum : (∑ i, w i).natAbs ≤ k) :
    ∃ (η : ℕ) (P : Fin η → Finset (Fin d)),
      η ≤ 6 * (Finset.univ.image w).card ∧
      Pairwise (fun i j => Disjoint (P i) (P j)) ∧
      Finset.univ.biUnion P = Finset.univ ∧ (∀ t, (P t).Nonempty) ∧
      (∀ t, ((P t).image w).card ≤ 2) ∧ (∀ t, (∑ i ∈ P t, w i).natAbs ≤ k) ∧
      (∀ t, (∃ i ∈ P t, 0 < w i) → (∃ j ∈ P t, w j < 0) →
        (∑ i ∈ P t, w i).natAbs ≤ (P t).sup (fun i => (w i).natAbs)) := by
  classical
  let W₀ := Finset.univ.filter (fun i : Fin d => w i = 0)
  let U := Finset.univ \ W₀
  let posSet := (Finset.univ.image w).filter (fun v : ℤ => 0 < v)
  let negSet := (Finset.univ.image w).filter (fun v : ℤ => v < 0)
  let mkList (S : Finset ℤ) (s : ℤ) :=
    S.toList.map (fun v => ((s * v).toNat, (U.filter (fun i => w i = v)).card))
  let posList := mkList posSet 1
  let negList := mkList negSet (-1)
  have hsp_mk : ∀ (S : Finset ℤ) (s : ℤ), (s = 1 ∨ s = -1) → S ⊆ Finset.univ.image w →
      (∀ v ∈ S, 0 < s * v) → ∀ p ∈ mkList S s, 1 ≤ p.1 ∧ p.1 ≤ k ∧ 1 ≤ p.2 := by
    intro S s hs hS hpos p hp; rcases List.mem_map.mp hp with ⟨v, hv, rfl⟩
    have hvS := Finset.mem_toList.mp hv; have hsv := hpos v hvS
    rcases Finset.mem_image.mp (hS hvS) with ⟨i, _, hwi_eq⟩
    have hi_le : v.natAbs ≤ k := hwi_eq ▸ hwi i
    have hiW : i ∉ W₀ := by
      simp only [W₀, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hs with rfl | rfl <;> omega
    have hc : 1 ≤ (U.filter (fun j => w j = v)).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiW⟩,
        hwi_eq⟩⟩
    rcases hs with rfl | rfl <;> exact ⟨by omega, by omega, hc⟩
  have hnd_mk : ∀ (S : Finset ℤ) (s : ℤ), (s = 1 ∨ s = -1) → (∀ v ∈ S, 0 < s * v) →
      ((mkList S s).map Prod.fst).Nodup := fun S s hs hpos => by
    dsimp [mkList]; rw [List.map_map]; refine S.nodup_toList.map_on fun x hx y hy hxy => ?_
    dsimp at hxy; have := hpos x (Finset.mem_toList.mp hx); have := hpos y (Finset.mem_toList.mp hy)
    rcases hs with rfl | rfl <;> omega
  have hU_mk : ∀ (S : Finset ℤ) (s : ℤ), (s = 1 ∨ s = -1) → (∀ v ∈ S, 0 < s * v) →
      ∀ p ∈ mkList S s, (U.filter (fun i => w i = s * (p.1 : ℤ))).card = p.2 := by
    intro S s hs hpos p hp; rcases List.mem_map.mp hp with ⟨v, hv, rfl⟩
    have hsv := hpos v (Finset.mem_toList.mp hv)
    have heq : s * ((s * v).toNat : ℤ) = v := by rcases hs with rfl | rfl <;> omega
    dsimp only; rw [heq]
  have hpos_p : ∀ v ∈ posSet, 0 < (1 : ℤ) * v :=
    fun v hv => by simpa using (Finset.mem_filter.mp hv).2
  have hneg_p : ∀ v ∈ negSet, 0 < (-1 : ℤ) * v := fun v hv => by
    have := (Finset.mem_filter.mp hv).2; omega
  have hUs : ∀ i ∈ U, (∃ p ∈ posList, w i = (p.1 : ℤ)) ∨ (∃ q ∈ negList, w i = -(q.1 : ℤ)) :=
    fun i hiU => by
      have hne0 : w i ≠ 0 := by simpa [U, W₀] using hiU
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · right; exact ⟨((-1 * w i).toNat, _), List.mem_map_of_mem (Finset.mem_toList.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem w (Finset.mem_univ i), hlt⟩)), by omega⟩
      · left; exact ⟨((1 * w i).toNat, _), List.mem_map_of_mem (Finset.mem_toList.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem w (Finset.mem_univ i), hgt⟩)), by omega⟩
  have hU_sum : (∑ i ∈ U, w i).natAbs ≤ k := by
    have heq : ∑ i ∈ U, w i = ∑ i : Fin d, w i := by
      have hW0 : ∑ i ∈ W₀, w i = 0 := Finset.sum_eq_zero (fun i hi => (Finset.mem_filter.mp hi).2)
      have := Finset.sum_sdiff (Finset.subset_univ W₀) (f := w); linarith
    rwa [heq]
  obtain ⟨η', P', hη', hP'_disj, hP'_union, hP'_ne, hP'_img, hP'_sum, hP'_mix⟩ :=
    greedy_pair_partition w posList negList U
      (hsp_mk posSet 1 (Or.inl rfl) (Finset.filter_subset _ _) hpos_p)
      (hsp_mk negSet (-1) (Or.inr rfl) (Finset.filter_subset _ _) hneg_p)
      (hnd_mk posSet 1 (Or.inl rfl) hpos_p) (hnd_mk negSet (-1) (Or.inr rfl) hneg_p)
      (fun p hp => by simpa using hU_mk posSet 1 (Or.inl rfl) hpos_p p hp)
      (fun q hq => by simpa using hU_mk negSet (-1) (Or.inr rfl) hneg_p q hq) hUs hU_sum
  have hlen : posList.length + negList.length ≤ (Finset.univ.image w).card := by
    rw [show posList.length = posSet.card by simp [posList, mkList],
      show negList.length = negSet.card by simp [negList, mkList],
      ← Finset.card_union_of_disjoint (by rw [Finset.disjoint_filter]; intro x _ hx1 hx2; omega)]
    exact Finset.card_le_card
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  by_cases hW0 : W₀.Nonempty
  · obtain ⟨hP_disj, hP_union⟩ := prepend_part_props W₀ P' (Finset.subset_univ W₀) hP'_disj
      (by simpa [U] using hP'_union)
    refine ⟨η' + 1, prependPart W₀ P', ?_, hP_disj, hP_union, ?_, ?_, ?_, ?_⟩
    · obtain ⟨i, _⟩ := hW0
      have himg : 1 ≤ (Finset.univ.image w).card :=
        Finset.card_pos.mpr ⟨w i, Finset.mem_image_of_mem w (Finset.mem_univ i)⟩
      omega
    · intro t; rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨j, rfl⟩ <;> [exact hW0; exact hP'_ne j]
    · intro t; rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨j, rfl⟩
      · have hsub : W₀.image w ⊆ {0} := fun z hz => by
          rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩; simp [(Finset.mem_filter.mp hi).2]
        exact (Finset.card_le_card hsub).trans (by simp)
      · exact hP'_img j
    · intro t; rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨j, rfl⟩
      · simp only [prependPart, Fin.cases_zero]
        rw [Finset.sum_eq_zero (fun i hi => (Finset.mem_filter.mp hi).2)]; omega
      · exact hP'_sum j
    · intro t ⟨i, hi, hwi⟩ ⟨j, hj, hwj⟩; rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨j', rfl⟩
      · simp only [prependPart, Fin.cases_zero] at hi; have := (Finset.mem_filter.mp hi).2; omega
      · exact hP'_mix j' ⟨i, hi, hwi⟩ ⟨j, hj, hwj⟩
  · have hU_univ : U = Finset.univ := by simp [U, Finset.not_nonempty_iff_eq_empty.mp hW0]
    exact ⟨η', P', by omega, hP'_disj, hU_univ ▸ hP'_union, hP'_ne, hP'_img, hP'_sum, hP'_mix⟩

end Lemma14

end Papers.lipics_mfcs_2022_18
