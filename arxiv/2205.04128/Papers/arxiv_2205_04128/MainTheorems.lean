module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fang-Yu Ma, "A Note on Additive
   Complements", arXiv:2205.04128, https://arxiv.org/abs/2205.04128. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04128.BlockRadix
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Main Theorems (Theorems 1.1–1.3 of `arxiv-2205.04128`)

This module proves Theorems 1.1, 1.2, and 1.3 (together with `2 ∈ \mathcal{L}'`) from Fang-Yu Ma's
*A Note on Additive Complements* (`arXiv:2205.04128`):

1. **Theorem 1.1** (`main.tex:89-93`, proof `130-134`): existence of additive complements `A, B`
   with `limsup_{x → +∞} A(x)B(x)/x = 2` and `A(x)B(x) - x = 1` infinitely often, derived from any
   admissible radix sequence satisfying `liminf 1/b_j = 0`.
2. **Theorem 1.2** (`main.tex:94-98`, proof `136-200`): uncountability argument on the block-radix
   family `BlockRadix.deltaLimit`, yielding additive complements with irrational limit superior in
   `(16/9, 2)`.
3. **Theorem 1.3 and `2 ∈ \mathcal{L}'`** (`main.tex:107-110`, proof `225-228`): for integers
   `b ≥ a + 2` with `a ≥ 2`, `2 / (1 + a / (b (a + 1))) ∈ \mathcal{L}'`, and `2 ∈ \mathcal{L}'`.

## Main declarations

- `Papers.arxiv_2205_04128.IsAdmissibleRadix.limsup_erealRatioAB_eq_two_of_liminf_inv_eq_zero`:
  general criterion giving `limsup A(x)B(x)/x = 2` when `liminf 1/b_j = 0`.
- `Papers.arxiv_2205_04128.theorem_1_1`,
  `Papers.arxiv_2205_04128.two_mem_scriptL`: Theorem 1.1 (`main.tex:89-93`).
- `Papers.arxiv_2205_04128.exists_irrational_mem_scriptL`,
  `Papers.arxiv_2205_04128.theorem_1_2`: Theorem 1.2 (`main.tex:94-98`).
- `Papers.arxiv_2205_04128.lemma_2_2_mem_scriptL`: `\mathcal{L}` membership from Lemma 2.2.
- `Papers.arxiv_2205_04128.theorem_1_3`: Theorem 1.3 (`main.tex:108-110`).
- `Papers.arxiv_2205_04128.two_mem_derivedSet_scriptL`: `2 ∈ \mathcal{L}'` (`main.tex:107`).

## Source correspondence

Corresponds to Theorems 1.1–1.3 and Section 2 proofs (`main.tex:89-228`) in
`main.tex` (`arXiv:2205.04128`).

## Formalization Notes

None in this module (the proofs here use `lemma_2_1`, `lemma_2_2`, and `BlockRadix`).
-/

public section

namespace Papers.arxiv_2205_04128

open Filter

/-! ### 1. Existence of additive complements with limit superior `2` -/

section Theorem11

/-- For any admissible radix sequence `b` satisfying `liminf (1 / b_j) = 0`, the associated
Cantor complements `(compA b, compB b)` satisfy `limsup_{x → +∞} A(x)B(x)/x = 2`. -/
theorem IsAdmissibleRadix.limsup_erealRatioAB_eq_two_of_liminf_inv_eq_zero {b : ℕ → ℕ}
    (hb : IsAdmissibleRadix b)
    (hlim : liminf (fun j ↦ (1 : ℝ) / (b j : ℝ)) atTop = 0) :
    limsup (erealRatioAB (compA b) (compB b)) atTop = (2 : EReal) := by
  let g : ℕ → ℝ := fun k ↦ 2 / (1 + termD b k)
  have hg_bd : ∀ k : ℕ, 0 ≤ g k ∧ g k ≤ 2 := fun k ↦ by
    dsimp only [g]
    rcases Nat.eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · rw [termD_zero]; norm_num
    · have hpos := (hb.termD_bounds hk).1
      exact ⟨by positivity, div_le_of_le_mul₀ (by linarith) (by norm_num) (by linarith)⟩
  have hbdd_le_g : atTop.IsBoundedUnder (· ≤ ·) g :=
    ⟨2, eventually_atTop.mpr ⟨0, fun k _ ↦ (hg_bd k).2⟩⟩
  have hbdd_ge_g : atTop.IsBoundedUnder (· ≥ ·) g :=
    ⟨0, eventually_atTop.mpr ⟨0, fun k _ ↦ (hg_bd k).1⟩⟩
  have hbdd_le_inv : atTop.IsBoundedUnder (· ≤ ·) (fun j ↦ (1 : ℝ) / (b j : ℝ)) :=
    ⟨1, eventually_atTop.mpr ⟨0, fun j _ ↦ by
      have h1 : (1 : ℝ) ≤ (b j : ℝ) := by exact_mod_cast hb.pos j
      exact div_le_one_of_le₀ h1 (by positivity)⟩⟩
  have hreal_le : limsup g atTop ≤ 2 :=
    limsup_le_of_le hbdd_ge_g.isCobounded_flip (eventually_atTop.mpr ⟨0, fun k _ ↦ (hg_bd k).2⟩)
  have hreal_ge : 2 ≤ limsup g atTop := by
    rw [Filter.le_limsup_iff hbdd_ge_g.isCobounded_flip hbdd_le_g]
    intro y hy
    by_cases hy0 : y ≤ 0
    · exact Frequently.of_forall fun k ↦ lt_of_le_of_lt hy0 (by
        dsimp only [g]
        rcases Nat.eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
        · rw [termD_zero]; norm_num
        · exact div_pos (by norm_num) (by linarith [(hb.termD_bounds hk).1]))
    · have hy_pos : 0 < y := not_le.mp hy0
      let ε : ℝ := (2 - y) / y
      have hε_pos : 0 < ε := div_pos (by linarith) hy_pos
      have hlt_liminf : liminf (fun j ↦ (1 : ℝ) / (b j : ℝ)) atTop < ε := by
        rw [hlim]; exact hε_pos
      have hfreq :=
        (frequently_lt_of_liminf_lt hbdd_le_inv.isCobounded_flip hlt_liminf).and_eventually
          (eventually_ge_atTop 1)
      refine hfreq.mono fun j ⟨hj_lt, hj1⟩ ↦ ?_
      have hD_bd := hb.termD_bounds hj1
      have hD_lt : termD b j < ε := lt_of_le_of_lt hD_bd.2 hj_lt
      have h1ε : 1 + ε = 2 / y := by dsimp only [ε]; field_simp [hy_pos.ne']; ring
      have hdiv : y = 2 / (1 + ε) := by rw [h1ε, div_div_cancel₀ (by norm_num)]
      rw [hdiv]
      exact div_lt_div_of_pos_left (by norm_num) (by linarith [hD_bd.1]) (by linarith)
  have hreal : limsup g atTop = 2 := le_antisymm hreal_le hreal_ge
  exact hb.limsup_erealRatioAB_compA_compB.trans (limsup_coe_ereal_eq hbdd_le_g hbdd_ge_g hreal)

/-- Existence of infinite additive complements `A, B ⊆ ℕ` with `limsup_{x → +∞} A(x)B(x)/x = 2`
and `A(x)B(x) - x = 1` for infinitely many positive integers `x`. -/
theorem theorem_1_1 :
    ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧ A.IsAdditiveComplement B ∧
      limsup (erealRatioAB A B) atTop = (2 : EReal) ∧
      {n : ℕ | 0 < n ∧ (A.natCount n : ℤ) * (B.natCount n : ℤ) - (n : ℤ) = 1}.Infinite := by
  let b : ℕ → ℕ := fun j ↦ j + 1
  have hb : IsAdmissibleRadix b :=
    isAdmissibleRadix_iff.mpr ⟨rfl, fun j hj ↦ by dsimp only [b]; omega⟩
  have htend : Tendsto (fun j ↦ (1 : ℝ) / (b j : ℝ)) atTop (nhds 0) := by
    simpa [b] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlim := hb.limsup_erealRatioAB_eq_two_of_liminf_inv_eq_zero htend.liminf_eq
  obtain ⟨A, B, hA, hB, hAB, hlimAB, hinf⟩ := lemma_2_1 hb
  refine ⟨A, B, hA, hB, hAB, ?_, hinf⟩
  have hcoincide : limsup (fun k ↦ ((2 / (1 + termD b k) : ℝ) : EReal)) atTop = (2 : EReal) := by
    rw [← hb.limsup_erealRatioAB_compA_compB, hlim]
  exact hlimAB.trans hcoincide

/-- Membership `2 ∈ \mathcal{L}`. -/
theorem two_mem_scriptL : (2 : ℝ) ∈ scriptL := by
  obtain ⟨A, B, hA, hB, hAB, hlim, hinf⟩ := theorem_1_1
  rw [mem_scriptL_iff]
  exact ⟨A, B, hA, hB, hAB, hlim, (infinite_real_excess_eq_one_iff_nat A B).mpr hinf⟩

end Theorem11

/-! ### 2. Irrational limit superiors in `(16/9, 2)` -/

section Theorem12

private lemma not_countable_nat_bool : ¬ Countable (ℕ → Bool) := by
  intro hc
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  let σ : ℕ → Bool := fun n ↦ !(g n n)
  obtain ⟨k, hk⟩ := hg σ
  have heq := congrFun hk k
  dsimp only [σ] at heq
  cases h : g k k <;> simp [h] at heq

/-- Existence of an irrational number `r ∈ (16/9, 2) ∩ \mathcal{L}`. -/
theorem exists_irrational_mem_scriptL :
    ∃ r : ℝ, r ∈ Set.Ioo ((16 : ℝ) / 9) 2 ∧ Irrational r ∧ r ∈ scriptL := by
  let f : (ℕ → Bool) → ℝ := fun σ ↦ 2 / (1 + deltaLimit 2 4 le_rfl (by decide) σ / 9)
  have hf_inj : Function.Injective f := by
    intro σ₁ σ₂ heq
    have h1 := (deltaLimit_bounds 2 4 le_rfl (by decide) σ₁).1
    have h2 := (deltaLimit_bounds 2 4 le_rfl (by decide) σ₂).1
    have hden1 : 0 < 1 + deltaLimit 2 4 le_rfl (by decide) σ₁ / 9 := by linarith
    have hden2 : 0 < 1 + deltaLimit 2 4 le_rfl (by decide) σ₂ / 9 := by linarith
    dsimp only [f] at heq
    rw [div_eq_div_iff hden1.ne' hden2.ne'] at heq
    have hdel_eq :
        deltaLimit 2 4 le_rfl (by decide) σ₁ = deltaLimit 2 4 le_rfl (by decide) σ₂ := by
      linarith
    exact deltaLimit_injective 2 4 le_rfl (by decide) hdel_eq
  have hex_irr : ∃ σ : ℕ → Bool, Irrational (f σ) := by
    by_contra hnot
    push Not at hnot
    choose q hq using fun σ ↦ exists_rat_of_not_irrational (hnot σ)
    have hq_inj : Function.Injective q := fun σ₁ σ₂ heq ↦ by
      apply hf_inj
      rw [hq σ₁, hq σ₂, heq]
    exact not_countable_nat_bool hq_inj.countable
  obtain ⟨σ, hσ_irr⟩ := hex_irr
  have hmem := blockRadix_ratio_mem_scriptL 2 4 9 le_rfl (by decide) (by decide) σ
  exact ⟨f σ, hmem.2, hσ_irr, hmem.1⟩

/-- Existence of infinite additive complements `A, B ⊆ ℕ` with
`limsup_{x → +∞} A(x)B(x)/x ∈ (16/9, 2) \ ℚ` and `A(x)B(x) - x = 1` for infinitely many
positive integers `x`. -/
theorem theorem_1_2 :
    ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧ A.IsAdditiveComplement B ∧
      (∃ r : ℝ, r ∈ Set.Ioo ((16 : ℝ) / 9) 2 ∧ Irrational r ∧
        limsup (erealRatioAB A B) atTop = (r : EReal)) ∧
      {n : ℕ | 0 < n ∧ (A.natCount n : ℤ) * (B.natCount n : ℤ) - (n : ℤ) = 1}.Infinite := by
  obtain ⟨r, hr_ioo, hr_irr, hr_mem⟩ := exists_irrational_mem_scriptL
  rw [mem_scriptL_iff] at hr_mem
  obtain ⟨A, B, hA, hB, hAB, hlim, hinf⟩ := hr_mem
  exact ⟨A, B, hA, hB, hAB, ⟨r, hr_ioo, hr_irr, hlim⟩,
    (infinite_real_excess_eq_one_iff_nat A B).mp hinf⟩

end Theorem12

/-! ### 3. Cluster points of `\mathcal{L}` (`Theorem 1.3` and `2 ∈ \mathcal{L}'`) -/

section Theorem13

/-- Membership in `\mathcal{L}` for periodic-block complements parameterized by integers
`a ≥ 2`, `b ≥ a + 2`, and positive odd `l`. -/
theorem lemma_2_2_mem_scriptL {a b l : ℤ} (ha : 2 ≤ a) (hab : a + 2 ≤ b) (hl_pos : 0 < l)
    (hl_odd : Odd l) :
    2 / (1 + (1 - 1 / (a : ℝ) ^ (l + 1)) /
        ((b : ℝ) * (1 + 1 / (a : ℝ)) * (1 - 1 / ((a : ℝ) ^ l * (b : ℝ))))) ∈ scriptL := by
  obtain ⟨A, B, hA, hB, hAB, hlim, hinf⟩ := lemma_2_2 ha hab hl_pos hl_odd
  rw [mem_scriptL_iff]
  exact ⟨A, B, hA, hB, hAB, hlim, (infinite_real_excess_eq_one_iff_nat A B).mpr hinf⟩

private lemma mem_derivedSet_of_tendsto {S : Set ℝ} {u : ℕ → ℝ} {L : ℝ}
    (hu_mem : ∀ k, u k ∈ S) (hu_ne : ∀ k, u k ≠ L) (hu_tend : Tendsto u atTop (nhds L)) :
    L ∈ derivedSet S := by
  rw [mem_derivedSet, AccPt]
  have hmap : Filter.map u atTop ≤ nhdsWithin L {L}ᶜ ⊓ 𝓟 S := by
    refine le_inf ?_ ?_
    · exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tend
        (Eventually.of_forall fun k ↦ hu_ne k)
    · rw [Filter.le_principal_iff, Filter.mem_map]
      exact Eventually.of_forall hu_mem
  exact neBot_of_le hmap

/-- For any integers `a, b` with `2 ≤ a` and `a + 2 ≤ b`, the limit value
`2 / (1 + a / (b * (a + 1)))` belongs to the derived set `\mathcal{L}'`. -/
theorem theorem_1_3 {a b : ℤ} (ha : 2 ≤ a) (hab : a + 2 ≤ b) :
    2 / (1 + (a : ℝ) / ((b : ℝ) * ((a : ℝ) + 1))) ∈ derivedSet scriptL := by
  have ha_r : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hab_r : (a : ℝ) + 2 ≤ (b : ℝ) := by exact_mod_cast hab
  have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  let lSeq : ℕ → ℤ := fun k ↦ 2 * (k : ℤ) + 1
  let u : ℕ → ℝ := fun k ↦
    2 / (1 + (1 - 1 / (a : ℝ) ^ (lSeq k + 1)) /
      ((b : ℝ) * (1 + 1 / (a : ℝ)) * (1 - 1 / ((a : ℝ) ^ (lSeq k) * (b : ℝ)))))
  have hu_mem : ∀ k, u k ∈ scriptL := fun k ↦
    lemma_2_2_mem_scriptL ha hab (by dsimp only [lSeq]; omega) ⟨(k : ℤ), rfl⟩
  have hu_ne : ∀ k, u k ≠ 2 / (1 + (a : ℝ) / ((b : ℝ) * ((a : ℝ) + 1))) := fun k ↦ by
    apply ne_of_gt
    have hp_l : (a : ℝ) ^ lSeq k = (a : ℝ) ^ (2 * k + 1) := by
      have h_l_eq : lSeq k = ((2 * k + 1 : ℕ) : ℤ) := by dsimp only [lSeq]; push_cast; ring
      rw [h_l_eq, zpow_natCast]
    have hp_l1 : (a : ℝ) ^ (lSeq k + 1) = (a : ℝ) ^ (2 * k + 2) := by
      have h_l1_eq : lSeq k + 1 = ((2 * k + 2 : ℕ) : ℤ) := by dsimp only [lSeq]; push_cast; ring
      rw [h_l1_eq, zpow_natCast]
    have hap1 : (1 : ℝ) < (a : ℝ) ^ (2 * k + 1) := by
      have h1 : (2 : ℝ) ^ (2 * k + 1) ≤ (a : ℝ) ^ (2 * k + 1) :=
        pow_le_pow_left₀ (by norm_num) ha_r _
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * k + 1) := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (2 : ℝ) ^ (2 * k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hpow_lt : (a : ℝ) ^ (2 * k + 2) < (a : ℝ) ^ (2 * k + 1) * (b : ℝ) := by
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ]
      exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have hinv_lt : 1 / ((a : ℝ) ^ (2 * k + 1) * (b : ℝ)) < 1 / (a : ℝ) ^ (2 * k + 2) :=
      one_div_lt_one_div_of_lt (by positivity) hpow_lt
    have hnum_lt : 1 - 1 / (a : ℝ) ^ (2 * k + 2) <
        1 - 1 / ((a : ℝ) ^ (2 * k + 1) * (b : ℝ)) := by linarith
    have hden_pos : 0 < 1 - 1 / ((a : ℝ) ^ (2 * k + 1) * (b : ℝ)) := by
      have : 1 / ((a : ℝ) ^ (2 * k + 1) * (b : ℝ)) < 1 := by
        rw [div_lt_one (by positivity)]
        nlinarith
      linarith
    have ha1_pos : (0 : ℝ) < 1 + 1 / (a : ℝ) := by positivity
    have hfrac_lt : (1 - 1 / (a : ℝ) ^ (lSeq k + 1)) /
          ((b : ℝ) * (1 + 1 / (a : ℝ)) * (1 - 1 / ((a : ℝ) ^ (lSeq k) * (b : ℝ)))) <
        (a : ℝ) / ((b : ℝ) * ((a : ℝ) + 1)) := by
      rw [hp_l, hp_l1]
      have hrew : (a : ℝ) / ((b : ℝ) * ((a : ℝ) + 1)) = 1 / ((b : ℝ) * (1 + 1 / (a : ℝ))) := by
        field_simp [ha_pos.ne', hb_pos.ne']
      rw [hrew, div_mul_eq_div_div, div_lt_iff₀ hden_pos]
      have hpos_b : 0 < 1 / ((b : ℝ) * (1 + 1 / (a : ℝ))) := by positivity
      calc (1 - 1 / (a : ℝ) ^ (2 * k + 2)) / ((b : ℝ) * (1 + 1 / (a : ℝ)))
          = (1 - 1 / (a : ℝ) ^ (2 * k + 2)) * (1 / ((b : ℝ) * (1 + 1 / (a : ℝ)))) := by
              rw [div_eq_mul_inv, ← one_div ((b : ℝ) * _)]
        _ < (1 - 1 / ((a : ℝ) ^ (2 * k + 1) * (b : ℝ))) *
              (1 / ((b : ℝ) * (1 + 1 / (a : ℝ)))) :=
            mul_lt_mul_of_pos_right hnum_lt hpos_b
        _ = 1 / ((b : ℝ) * (1 + 1 / (a : ℝ))) *
              (1 - 1 / ((a : ℝ) ^ (2 * k + 1) * (b : ℝ))) := mul_comm _ _
    have h1_pos : 0 < 1 + (1 - 1 / (a : ℝ) ^ (lSeq k + 1)) /
        ((b : ℝ) * (1 + 1 / (a : ℝ)) * (1 - 1 / ((a : ℝ) ^ (lSeq k) * (b : ℝ)))) := by
      have h0 : 0 ≤ 1 - 1 / (a : ℝ) ^ (2 * k + 2) := by
        have : 1 ≤ (a : ℝ) ^ (2 * k + 2) := one_le_pow₀ (by linarith)
        have : 1 / (a : ℝ) ^ (2 * k + 2) ≤ 1 := div_le_one_of_le₀ this (by positivity)
        linarith
      rw [hp_l, hp_l1]
      have : 0 ≤ (1 - 1 / (a : ℝ) ^ (2 * k + 2)) /
          ((b : ℝ) * (1 + 1 / (a : ℝ)) * (1 - 1 / ((a : ℝ) ^ (2 * k + 1) * (b : ℝ)))) := by
        positivity
      linarith
    exact div_lt_div_of_pos_left (by norm_num) h1_pos (by linarith)
  have hu_tend : Tendsto u atTop (nhds (2 / (1 + (a : ℝ) / ((b : ℝ) * ((a : ℝ) + 1))))) := by
    have h_inv_a : Tendsto (fun k : ℕ ↦ (1 / (a : ℝ)) ^ (2 * k + 2)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        ((div_lt_one ha_pos).mpr (by linarith))).comp
        (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩)
    have h_inv_b : Tendsto (fun k : ℕ ↦ (1 / (a : ℝ)) ^ (2 * k + 1)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        ((div_lt_one ha_pos).mpr (by linarith))).comp
        (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩)
    have hnum_tend : Tendsto (fun k : ℕ ↦ 1 - 1 / (a : ℝ) ^ (lSeq k + 1)) atTop (nhds 1) := by
      have h1 : Tendsto (fun k : ℕ ↦ 1 - (1 / (a : ℝ)) ^ (2 * k + 2)) atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub h_inv_a
      rw [sub_zero] at h1
      refine h1.congr fun k ↦ ?_
      have h_l1_eq : lSeq k + 1 = ((2 * k + 2 : ℕ) : ℤ) := by dsimp only [lSeq]; push_cast; ring
      rw [h_l1_eq, zpow_natCast, one_div_pow]
    have hden_tend : Tendsto (fun k : ℕ ↦
          (b : ℝ) * (1 + 1 / (a : ℝ)) * (1 - 1 / ((a : ℝ) ^ (lSeq k) * (b : ℝ)))) atTop
        (nhds ((b : ℝ) * (1 + 1 / (a : ℝ)))) := by
      have hterm : Tendsto (fun k : ℕ ↦ (1 / (a : ℝ)) ^ (2 * k + 1) * (1 / (b : ℝ))) atTop
          (nhds (0 * (1 / (b : ℝ)))) := h_inv_b.mul tendsto_const_nhds
      rw [zero_mul] at hterm
      have h1 : Tendsto (fun k : ℕ ↦
            (b : ℝ) * (1 + 1 / (a : ℝ)) * (1 - (1 / (a : ℝ)) ^ (2 * k + 1) * (1 / (b : ℝ))))
          atTop (nhds ((b : ℝ) * (1 + 1 / (a : ℝ)) * (1 - 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub hterm)
      rw [sub_zero, mul_one] at h1
      refine h1.congr fun k ↦ ?_
      have h_l_eq : lSeq k = ((2 * k + 1 : ℕ) : ℤ) := by dsimp only [lSeq]; push_cast; ring
      rw [h_l_eq, zpow_natCast, one_div_pow]
      simp only [one_div, mul_inv]
    have hfrac_tend := hnum_tend.div hden_tend (by positivity)
    have hadd_tend := (tendsto_const_nhds (x := (1 : ℝ))).add hfrac_tend
    have hlim_eq : 1 + 1 / ((b : ℝ) * (1 + 1 / (a : ℝ))) =
        1 + (a : ℝ) / ((b : ℝ) * ((a : ℝ) + 1)) := by
      field_simp [ha_pos.ne', hb_pos.ne']
    have hpos_lim : 1 + 1 / ((b : ℝ) * (1 + 1 / (a : ℝ))) ≠ 0 := by positivity
    have hdiv_tend := (tendsto_const_nhds (x := (2 : ℝ))).div hadd_tend hpos_lim
    rwa [hlim_eq] at hdiv_tend
  exact mem_derivedSet_of_tendsto hu_mem hu_ne hu_tend

/-- Membership `2 ∈ \mathcal{L}'` (`2` is a cluster point of `\mathcal{L}`). -/
theorem two_mem_derivedSet_scriptL : (2 : ℝ) ∈ derivedSet scriptL := by
  let u : ℕ → ℝ := fun k ↦
    2 / (1 + (1 - 1 / (2 : ℝ) ^ (2 : ℤ)) /
      (((k + 4 : ℤ) : ℝ) * (1 + 1 / (2 : ℝ)) * (1 - 1 / ((2 : ℝ) ^ (1 : ℤ) * ((k + 4 : ℤ) : ℝ)))))
  have hu_mem : ∀ k, u k ∈ scriptL := fun k ↦
    lemma_2_2_mem_scriptL (a := 2) (b := (k : ℤ) + 4) (l := 1) le_rfl (by omega)
      (by omega) ⟨0, by norm_num⟩
  have hu_ne : ∀ k, u k ≠ 2 := fun k ↦ by
    apply ne_of_lt
    have hk_pos : (0 : ℝ) < ((k + 4 : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 < (k : ℤ) + 4)
    have hnum_pos : 0 < 1 - 1 / (2 : ℝ) ^ (2 : ℤ) := by norm_num
    have hsub_pos : 0 < 1 - 1 / ((2 : ℝ) ^ (1 : ℤ) * ((k + 4 : ℤ) : ℝ)) := by
      have hk1 : (1 : ℝ) < (2 : ℝ) ^ (1 : ℤ) * ((k + 4 : ℤ) : ℝ) := by
        have : (4 : ℝ) ≤ ((k + 4 : ℤ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ (k : ℤ) + 4)
        norm_num; linarith
      have : 1 / ((2 : ℝ) ^ (1 : ℤ) * ((k + 4 : ℤ) : ℝ)) < 1 := (div_lt_one (by positivity)).mpr hk1
      linarith
    have hfrac_pos : 0 < (1 - 1 / (2 : ℝ) ^ (2 : ℤ)) /
        (((k + 4 : ℤ) : ℝ) * (1 + 1 / (2 : ℝ)) *
          (1 - 1 / ((2 : ℝ) ^ (1 : ℤ) * ((k + 4 : ℤ) : ℝ)))) := by
      positivity
    change u k < 2
    dsimp only [u]
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hu_tend : Tendsto u atTop (nhds 2) := by
    have hden_ge : ∀ k : ℕ, ((k + 4 : ℕ) : ℝ) / 2 ≤
        ((k + 4 : ℤ) : ℝ) * (1 + 1 / (2 : ℝ)) *
          (1 - 1 / ((2 : ℝ) ^ (1 : ℤ) * ((k + 4 : ℤ) : ℝ))) := fun k ↦ by
      have hk4 : (4 : ℝ) ≤ ((k + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ k + 4)
      have hcast : ((k + 4 : ℤ) : ℝ) = ((k + 4 : ℕ) : ℝ) := by push_cast; ring
      have hinv : 1 / ((2 : ℝ) ^ (1 : ℤ) * ((k + 4 : ℕ) : ℝ)) ≤ 1 / 2 := by
        rw [zpow_one, one_div_le_one_div (by positivity) (by norm_num)]
        linarith
      rw [hcast]
      calc ((k + 4 : ℕ) : ℝ) / 2 = ((k + 4 : ℕ) : ℝ) * 1 * (1 / 2) := by ring
        _ ≤ ((k + 4 : ℕ) : ℝ) * (1 + 1 / (2 : ℝ)) *
              (1 - 1 / ((2 : ℝ) ^ (1 : ℤ) * ((k + 4 : ℕ) : ℝ))) := by
            have h1 : ((k + 4 : ℕ) : ℝ) * 1 ≤ ((k + 4 : ℕ) : ℝ) * (1 + 1 / (2 : ℝ)) := by
              nlinarith
            exact mul_le_mul h1 (by linarith) (by norm_num) (by positivity)
    have hlin : Tendsto (fun k : ℕ ↦ ((k + 4 : ℕ) : ℝ) / 2) atTop atTop :=
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 4)).atTop_div_const
        (by norm_num : (0 : ℝ) < 2)
    have hden_tend : Tendsto (fun k : ℕ ↦
          ((k + 4 : ℤ) : ℝ) * (1 + 1 / (2 : ℝ)) *
            (1 - 1 / ((2 : ℝ) ^ (1 : ℤ) * ((k + 4 : ℤ) : ℝ)))) atTop atTop :=
      tendsto_atTop_mono hden_ge hlin
    have hfrac_tend : Tendsto (fun k : ℕ ↦ (1 - 1 / (2 : ℝ) ^ (2 : ℤ)) /
          (((k + 4 : ℤ) : ℝ) * (1 + 1 / (2 : ℝ)) *
            (1 - 1 / ((2 : ℝ) ^ (1 : ℤ) * ((k + 4 : ℤ) : ℝ))))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hden_tend
    have hadd_tend : Tendsto (fun k : ℕ ↦ 1 + (1 - 1 / (2 : ℝ) ^ (2 : ℤ)) /
          (((k + 4 : ℤ) : ℝ) * (1 + 1 / (2 : ℝ)) *
            (1 - 1 / ((2 : ℝ) ^ (1 : ℤ) * ((k + 4 : ℤ) : ℝ))))) atTop (nhds 1) := by
      simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.add hfrac_tend
    have h := (tendsto_const_nhds (x := (2 : ℝ))).div hadd_tend one_ne_zero
    rwa [div_one] at h
  exact mem_derivedSet_of_tendsto hu_mem hu_ne hu_tend

end Theorem13

end Papers.arxiv_2205_04128
