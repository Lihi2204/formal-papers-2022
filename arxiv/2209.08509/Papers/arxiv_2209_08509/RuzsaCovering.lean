module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jin-Hui Fang and Csaba Sándor,
"Additive completition of thin sets", arXiv:2209.08509 (v1), https://arxiv.org/abs/2209.08509.
Original paper copyright (c) 2022 Jin-Hui Fang, Csaba Sándor, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2209_08509.Defs
public import Papers.arxiv_2209_08509.LacunaryExcess

import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Order.Basic

/-!
# Positive-Integer Complement Normalization, Theorem A, and Modular Covering Preparation

This module formalizes Ruzsa's positive-integer complement normalization, Theorem A on exact
additive complements of super-lacunary sets, and the modular-covering and adapted-block-sequence
preparations for Theorem B from Section 1 of Jin-Hui Fang and Csaba Sándor,
*"Additive completition of thin sets"* (`arXiv:2209.08509v1`), under standard Lean axioms:

1. **Positive-integer complement normalization and Theorem A**:
   shifting any exact additive complement by `+ 1` shows that admitting an exact additive complement
   in `Set.Ici 1` is equivalent to admitting one in `ℕ`
   (`exists_subset_Ici_one_isExactAdditiveComplement_iff`); every super-lacunary subset
   `A ⊆ Set.Ici 1` admits an exact additive complement `B ⊆ Set.Ici 1` (`ruzsa_theoremA`,
   `ruzsa_theoremA_posEnum`).
2. **Doubling regularity and modular covering preparation for Theorem B**:
   dyadic and positive-constant rescaling of `A.realCount` under `A(2x) / A(x) → 1`
   (`tendsto_realCount_two_pow_mul`, `tendsto_realCount_const_mul`), forward implication
   `ruzsa_theoremB_a_imp_b`, dyadic subsequence extraction `ruzsa_theoremB_b_imp_c`, and the
   rapidly growing adapted block-scale sequence `exists_adapted_block_seq`.

## Main declarations

- `exists_subset_Ici_one_isExactAdditiveComplement_iff`: equivalence between admitting an exact
  additive complement in `Set.Ici 1` and admitting an exact additive complement in `ℕ`.
- `ruzsa_theoremA`, `ruzsa_theoremA_posEnum`: existence of a positive-integer exact additive
  complement for super-lacunary sets.
- `tendsto_realCount_two_pow_mul`, `tendsto_realCount_const_mul`: multiplicative rescaling limits
  for `A.realCount` under `A(2x) / A(x) → 1`.
- `ruzsa_theoremB_a_imp_b`, `ruzsa_theoremB_b_imp_c`, `exists_adapted_block_seq`: modular covering
  and adapted-block-sequence components for Ruzsa's equivalence theorem.
-/

public section

open scoped Finset

namespace Papers.arxiv_2209_08509

/-! ### 1. Positive-integer complement normalization and Theorem A -/

section TheoremA

private lemma tendsto_natCount_succ_div_of_nonempty {A : Set ℕ} (hA : A.Nonempty) :
    Filter.Tendsto (fun n : ℕ ↦ (A.natCount (n + 1) : ℝ) / (A.natCount n : ℝ))
      Filter.atTop (nhds 1) := by
  classical
  obtain ⟨a₀, ha₀⟩ := hA
  by_cases hinf : A.Infinite
  · have htop := Set.tendsto_natCount_atTop_iff_infinite.mpr hinf
    rw [tendsto_order]
    refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
    · filter_upwards [Filter.eventually_ge_atTop a₀] with n hn
      have hpos : (0 : ℝ) < (A.natCount n : ℝ) := by
        exact_mod_cast Set.natCount_pos_of_mem_le ha₀ hn
      have hmono : (A.natCount n : ℝ) ≤ (A.natCount (n + 1) : ℝ) :=
        Nat.cast_le.mpr (A.natCount_mono (Nat.le_succ n))
      exact hc.trans_le ((le_div_iff₀ hpos).mpr (by linarith))
    · filter_upwards [htop (Filter.Ici_mem_atTop (⌈1 / (c - 1)⌉₊ + 1))] with n hn
      have hpos : (0 : ℝ) < (A.natCount n : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le (Nat.zero_lt_succ _) hn)
      have hsucc : A.natCount (n + 1) ≤ A.natCount n + 1 := by
        rw [A.natCount_succ n]
        split_ifs <;> omega
      have hle : (A.natCount (n + 1) : ℝ) ≤ (A.natCount n : ℝ) + 1 := by exact_mod_cast hsucc
      have hgt : 1 / (c - 1) < (A.natCount n : ℝ) :=
        (Nat.le_ceil _).trans_lt (by exact_mod_cast (Nat.lt_succ_self _).trans_le hn)
      have hmul := (div_lt_iff₀ (sub_pos.mpr hc)).mp hgt
      exact (div_lt_iff₀ hpos).mpr (by linarith)
  · have hfin : A.Finite := Set.not_infinite.mp hinf
    let M : ℕ := hfin.toFinset.sup id
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (max a₀ M)] with n hn
    have hnot : n + 1 ∉ A := fun hmem ↦ by
      have hle : n + 1 ≤ M := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hmem)
      have hM : M ≤ n := (le_max_right a₀ M).trans hn
      omega
    have heq : A.natCount (n + 1) = A.natCount n := by
      rw [A.natCount_succ n]
      simp [hnot]
    have hpos : 0 < A.natCount n :=
      Set.natCount_pos_of_mem_le ha₀ ((le_max_left a₀ M).trans hn)
    have hne : (A.natCount n : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [heq, div_self hne]

private lemma tendsto_nat_div_succ :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 1) := by
  rw [tendsto_order]
  refine ⟨fun c hc ↦ Filter.eventually_atTop.mpr ?_, fun c hc ↦ Filter.eventually_atTop.mpr
    ⟨0, fun n _ ↦ ((div_le_one (by positivity)).mpr (by push_cast; linarith)).trans_lt hc⟩⟩
  by_cases hc0 : c ≤ 0
  · exact ⟨1, fun n hn ↦ hc0.trans_lt (div_pos (by exact_mod_cast hn) (by positivity))⟩
  · push Not at hc0
    refine ⟨⌈1 / (1 - c)⌉₊ + 1, fun n hn ↦ ?_⟩
    have hgt : 1 / (1 - c) < (n : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast (Nat.lt_succ_self _).trans_le hn)
    have hmul := (div_lt_iff₀ (by linarith : 0 < 1 - c)).mp hgt
    exact (lt_div_iff₀ (by positivity)).mpr (by push_cast; linarith)

/-- Any subset `A : Set ℕ` admits an exact additive complement consisting of positive integers
(`B ⊆ Set.Ici 1`) if and only if it admits an exact additive complement in `ℕ`. -/
theorem exists_subset_Ici_one_isExactAdditiveComplement_iff (A : Set ℕ) :
    (∃ B : Set ℕ, B ⊆ Set.Ici 1 ∧ A.IsExactAdditiveComplement B) ↔
      ∃ B : Set ℕ, A.IsExactAdditiveComplement B := by
  refine ⟨fun ⟨B, _, hAB⟩ ↦ ⟨B, hAB⟩, ?_⟩
  rintro ⟨B, hAB⟩
  have hAne : A.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp] at hAB
    exact Set.not_isAdditiveComplement_empty_left B hAB.1
  let B' : Set ℕ := (· + 1) '' B
  have hB'_pos : B' ⊆ Set.Ici 1 := by
    rintro _ ⟨b, _, rfl⟩
    exact Set.mem_Ici.mpr (Nat.le_add_left 1 b)
  obtain ⟨N₀, hN₀⟩ := Set.isAdditiveComplement_iff.mp hAB.1
  have hAB'_comp : A.IsAdditiveComplement B' := by
    refine Set.isAdditiveComplement_iff.mpr ⟨N₀ + 1, fun m hm ↦ ?_⟩
    obtain ⟨a, ha, b, hb, hab⟩ := hN₀ (m - 1) (by omega)
    exact ⟨a, ha, b + 1, ⟨b, hb, rfl⟩, by omega⟩
  have hB'_cnt : ∀ n : ℕ, B'.natCount (n + 1) = B.natCount n := fun n ↦ by
    rw [B'.natCount_def, B.natCount_def]
    have hset : B' ∩ Set.Iic (n + 1) = (· + 1) '' (B ∩ Set.Iic n) := by
      ext y
      simp only [B', Set.mem_inter_iff, Set.mem_image, Set.mem_Iic]
      constructor
      · rintro ⟨⟨b, hb, rfl⟩, hle⟩
        exact ⟨b, ⟨hb, by omega⟩, rfl⟩
      · rintro ⟨b, ⟨hb, hle⟩, rfl⟩
        exact ⟨⟨b, hb, rfl⟩, by omega⟩
    rw [hset, Set.ncard_image_of_injective _ (add_left_injective 1)]
  refine ⟨B', hB'_pos, Set.isExactAdditiveComplement_iff_nat.mpr ⟨hAB'_comp, ?_⟩⟩
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have hAB_nat := (Set.isExactAdditiveComplement_iff_nat.mp hAB).2
  have hstep := tendsto_natCount_succ_div_of_nonempty hAne
  have hprod := (hstep.mul hAB_nat).mul tendsto_nat_div_succ
  rw [mul_one, mul_one] at hprod
  obtain ⟨a₀, ha₀⟩ := hAne
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (max a₀ 1)] with n hn
  have hAn : (A.natCount n : ℝ) ≠ 0 := by
    exact_mod_cast (Set.natCount_pos_of_mem_le ha₀ ((le_max_left a₀ 1).trans hn)).ne'
  have hn_ge1 : 1 ≤ n := (le_max_right a₀ 1).trans hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hB'_cnt n]
  field_simp

/-- Ruzsa's existence theorem for super-lacunary sets: every super-lacunary subset
`A ⊆ Set.Ici 1` of positive integers admits an exact additive complement `B ⊆ Set.Ici 1`. -/
theorem ruzsa_theoremA {A : Set ℕ} (hA_pos : A ⊆ Set.Ici 1) (hlac : IsSuperLacunary A) :
    ∃ B : Set ℕ, B ⊆ Set.Ici 1 ∧ A.IsExactAdditiveComplement B :=
  hlac.exists_isExactAdditiveComplement hA_pos

/-- One-indexed enumeration form of Ruzsa's super-lacunary existence theorem: if `A ⊆ Set.Ici 1`
is infinite and `(posEnum A (n + 1) : ℝ) / (n * posEnum A n) → +∞` as `n → ∞`, then `A` admits an
exact additive complement `B ⊆ Set.Ici 1`. -/
theorem ruzsa_theoremA_posEnum {A : Set ℕ} (hA_pos : A ⊆ Set.Ici 1) (hA_inf : A.Infinite)
    (hlac : Filter.Tendsto
      (fun n : ℕ ↦ (posEnum A (n + 1) : ℝ) / ((n : ℝ) * posEnum A n))
      Filter.atTop Filter.atTop) :
    ∃ B : Set ℕ, B ⊆ Set.Ici 1 ∧ A.IsExactAdditiveComplement B :=
  ruzsa_theoremA hA_pos (isSuperLacunary_iff_posEnum.mpr ⟨hA_inf, hlac⟩)

end TheoremA

/-! ### 2. Doubling regularity and modular covering preparation for Theorem B -/

section TheoremB

/-- Dyadic-power rescaling limit `A(2^r * x) / A(x) → 1` under `A(2 * x) / A(x) → 1`. -/
theorem tendsto_realCount_two_pow_mul {A : Set ℕ} (hA_inf : A.Infinite)
    (hdoub : Filter.Tendsto (fun x : ℝ ↦ (A.realCount (2 * x) : ℝ) / (A.realCount x : ℝ))
      Filter.atTop (nhds 1))
    (r : ℕ) :
    Filter.Tendsto (fun x : ℝ ↦ (A.realCount ((2 : ℝ) ^ r * x) : ℝ) / (A.realCount x : ℝ))
      Filter.atTop (nhds 1) := by
  have hrc_top := Set.tendsto_realCount_atTop_iff_infinite.mpr hA_inf
  induction r with
  | zero =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hrc_top.eventually_ge_atTop 1] with x hx
    have hne : (A.realCount x : ℝ) ≠ 0 := by exact_mod_cast (by omega : A.realCount x ≠ 0)
    simp [hne]
  | succ r ih =>
    have h2top : Filter.Tendsto (fun x : ℝ ↦ 2 * x) Filter.atTop Filter.atTop :=
      (Filter.tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).mpr Filter.tendsto_id
    have hprod := (ih.comp h2top).mul hdoub
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ),
      hrc_top.eventually_ge_atTop 1] with x hx0 hx1
    have h2_ge : 1 ≤ A.realCount (2 * x) := hx1.trans (A.realCount_mono (by linarith))
    have hne : (A.realCount (2 * x) : ℝ) ≠ 0 := by
      exact_mod_cast (by omega : A.realCount (2 * x) ≠ 0)
    dsimp only [Function.comp_def]
    rw [show (2 : ℝ) ^ (r + 1) * x = (2 : ℝ) ^ r * (2 * x) by rw [pow_succ]; ring]
    field_simp

/-- Arbitrary positive-constant rescaling limit `A(c * x) / A(x) → 1` under
`A(2 * x) / A(x) → 1`. -/
theorem tendsto_realCount_const_mul {A : Set ℕ} (hA_inf : A.Infinite)
    (hdoub : Filter.Tendsto (fun x : ℝ ↦ (A.realCount (2 * x) : ℝ) / (A.realCount x : ℝ))
      Filter.atTop (nhds 1))
    {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun x : ℝ ↦ (A.realCount (c * x) : ℝ) / (A.realCount x : ℝ))
      Filter.atTop (nhds 1) := by
  have hge1 : ∀ C : ℝ, 1 ≤ C →
      Filter.Tendsto (fun x : ℝ ↦ (A.realCount (C * x) : ℝ) / (A.realCount x : ℝ))
        Filter.atTop (nhds 1) := fun C hC ↦ by
    set r : ℕ := ⌈C⌉₊
    have hr_le : C ≤ (2 : ℝ) ^ r := by
      have h1 : C ≤ (r : ℝ) := Nat.le_ceil C
      have h2 : (r : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast Nat.lt_two_pow_self.le
      linarith
    have hpow := tendsto_realCount_two_pow_mul hA_inf hdoub r
    have hrc_top := Set.tendsto_realCount_atTop_iff_infinite.mpr hA_inf
    rw [tendsto_order] at hpow ⊢
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ),
        hrc_top.eventually_ge_atTop 1] with x hx0 hx1
      have hpos : (0 : ℝ) < (A.realCount x : ℝ) := by exact_mod_cast hx1
      have hmono : (A.realCount x : ℝ) ≤ (A.realCount (C * x) : ℝ) :=
        Nat.cast_le.mpr (A.realCount_mono (by nlinarith))
      exact ha.trans_le ((le_div_iff₀ hpos).mpr (by linarith))
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ), hpow.2 b hb] with x hx0 hxb
      have hmono : (A.realCount (C * x) : ℝ) ≤ (A.realCount ((2 : ℝ) ^ r * x) : ℝ) :=
        Nat.cast_le.mpr (A.realCount_mono (mul_le_mul_of_nonneg_right hr_le hx0))
      exact (div_le_div_of_nonneg_right hmono (Nat.cast_nonneg _)).trans_lt hxb
  by_cases hc1 : 1 ≤ c
  · exact hge1 c hc1
  · push Not at hc1
    have hcinv : 1 ≤ c⁻¹ := (one_le_inv₀ hc).mpr hc1.le
    have hctop : Filter.Tendsto (fun x : ℝ ↦ c * x) Filter.atTop Filter.atTop :=
      (Filter.tendsto_const_mul_atTop_of_pos hc).mpr Filter.tendsto_id
    have hcomp := ((hge1 c⁻¹ hcinv).comp hctop).inv₀ one_ne_zero
    rw [inv_one] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [Function.comp_def]
    rw [inv_mul_cancel_left₀ hc.ne', inv_div]

/-- Forward implication in Ruzsa's Theorem B: if `A` is infinite, satisfies
`(A.realCount (2 * x) : ℝ) / (A.realCount x : ℝ) → 1`, and admits an exact additive complement `B`,
then `(A.natCount m * A.modCoverNum m : ℝ) / m → 1` as `m → ∞`. -/
theorem ruzsa_theoremB_a_imp_b {A : Set ℕ} (hA_inf : A.Infinite)
    (hdoub : Filter.Tendsto (fun x : ℝ ↦ (A.realCount (2 * x) : ℝ) / (A.realCount x : ℝ))
      Filter.atTop (nhds 1))
    {B : Set ℕ} (hAB : A.IsExactAdditiveComplement B) :
    Filter.Tendsto (fun m : ℕ ↦ (A.natCount m * A.modCoverNum m : ℝ) / (m : ℝ))
      Filter.atTop (nhds 1) := by
  classical
  obtain ⟨N₀, hN₀⟩ := Set.isAdditiveComplement_iff.mp hAB.1
  obtain ⟨a₀, ha₀⟩ := hA_inf.nonempty
  have hAB_nat := (Set.isExactAdditiveComplement_iff_nat.mp hAB).2
  have hdens := Set.tendsto_natCount_div_zero_of_tendsto_realCount_two_mul hdoub
  have hupper : Filter.Tendsto
      (fun m : ℕ ↦ (A.natCount m * B.natCount m : ℝ) / (m : ℝ) +
        (N₀ : ℝ) * ((A.natCount m : ℝ) / (m : ℝ)))
      Filter.atTop (nhds 1) := by
    simpa using hAB_nat.add (hdens.const_mul (N₀ : ℝ))
  rw [tendsto_order] at hupper ⊢
  refine ⟨fun c hc ↦ Filter.eventually_atTop.mpr ⟨max a₀ 1, fun m hm ↦ ?_⟩, fun c hc ↦ ?_⟩
  · have hm1 : 1 ≤ m := (le_max_right a₀ 1).trans hm
    have hle : (m : ℝ) ≤ (A.natCount m * A.modCoverNum m : ℝ) := by
      exact_mod_cast
        Set.le_natCount_mul_modCoverNum hm1 ⟨a₀, ha₀, (le_max_left a₀ 1).trans hm⟩
    exact hc.trans_le ((le_div_iff₀ (by exact_mod_cast hm1)).mpr (by linarith))
  · filter_upwards [Filter.eventually_ge_atTop (max (max a₀ N₀) 1), hupper.2 c hc] with
      m hm hmc
    have hm1 : 1 ≤ m := (le_max_right _ 1).trans hm
    have ha₀_le : a₀ ≤ m := (le_max_left a₀ N₀).trans ((le_max_left _ 1).trans hm)
    let FB : Finset ℤ := ((Finset.Iic m).filter (· ∈ B)).image (Nat.cast : ℕ → ℤ)
    let FE : Finset ℤ := (Finset.range N₀).image (fun r : ℕ ↦ (r : ℤ) - (a₀ : ℤ))
    have hcov : A.IsModCover m (FB ∪ FE) := by
      have : NeZero m := ⟨by omega⟩
      rw [Set.isModCover_def]
      intro res
      set n : ℕ := res.val
      have hn_lt : n < m := ZMod.val_lt res
      have hn_cast : ((n : ℤ) : ZMod m) = res := by simp [n]
      by_cases hn : n < N₀
      · refine ⟨a₀, ⟨ha₀, Set.mem_Iic.mpr ha₀_le⟩, (n : ℤ) - (a₀ : ℤ),
          Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn)), ?_⟩
        push_cast
        rw [add_sub_cancel, ZMod.natCast_zmod_val]
      · push Not at hn
        obtain ⟨a, ha, b, hb, hab⟩ := hN₀ n hn
        have ha_le_m : a ≤ m := by omega
        have hb_le_m : b ≤ m := by omega
        refine ⟨a, ⟨ha, Set.mem_Iic.mpr ha_le_m⟩, (b : ℤ), Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hb_le_m, hb⟩)),
          ?_⟩
        have hsum : ((a : ℤ) + (b : ℤ) : ZMod m) = (((a + b : ℕ) : ℤ) : ZMod m) := by
          push_cast; rfl
        rw [hsum, hab, hn_cast]
    have hL_le : A.modCoverNum m ≤ B.natCount m + N₀ := by
      calc A.modCoverNum m ≤ #(FB ∪ FE) := Set.modCoverNum_le_of_isModCover hcov
        _ ≤ #FB + #FE := Finset.card_union_le FB FE
        _ ≤ B.natCount m + N₀ := by
          refine Nat.add_le_add ?_ (Finset.card_image_le.trans (by simp))
          exact Finset.card_image_le.trans_eq (B.natCount_eq_card_filter m).symm
    have hL_real : (A.modCoverNum m : ℝ) ≤ (B.natCount m : ℝ) + (N₀ : ℝ) := by
      exact_mod_cast hL_le
    have hdiv_le : (A.natCount m * A.modCoverNum m : ℝ) / (m : ℝ) ≤
        (A.natCount m * B.natCount m : ℝ) / (m : ℝ) +
          (N₀ : ℝ) * ((A.natCount m : ℝ) / (m : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hL_real (Nat.cast_nonneg (A.natCount m))
      have hdiv := div_le_div_of_nonneg_right hmul (Nat.cast_nonneg m)
      exact hdiv.trans_eq (by ring)
    exact hdiv_le.trans_lt hmc

/-- Subsequence extraction `(b) → (c)` in Ruzsa's Theorem B along powers of two. -/
theorem ruzsa_theoremB_b_imp_c {A : Set ℕ}
    (hdoub : Filter.Tendsto (fun x : ℝ ↦ (A.realCount (2 * x) : ℝ) / (A.realCount x : ℝ))
      Filter.atTop (nhds 1))
    (hb : Filter.Tendsto (fun m : ℕ ↦ (A.natCount m * A.modCoverNum m : ℝ) / (m : ℝ))
      Filter.atTop (nhds 1)) :
    ∃ m : ℕ → ℕ, (∀ i, 1 ≤ m i) ∧ StrictMono m ∧
      Filter.Tendsto (fun i : ℕ ↦ (A.natCount (m (i + 1)) : ℝ) / (A.natCount (m i) : ℝ))
        Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun i : ℕ ↦ (A.natCount (m i) * A.modCoverNum (m i) : ℝ) / (m i : ℝ))
        Filter.atTop (nhds 1) := by
  let m : ℕ → ℕ := fun i ↦ 2 ^ (i + 1)
  have hm_pos : ∀ i, 1 ≤ m i := fun _ ↦ Nat.one_le_two_pow
  have hm_mono : StrictMono m := strictMono_nat_of_lt_succ fun i ↦
    Nat.pow_lt_pow_right (by omega : 1 < 2) (Nat.lt_succ_self (i + 1))
  have hm_real_top : Filter.Tendsto (fun i : ℕ ↦ (m i : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hm_mono.tendsto_atTop
  have hstep : Filter.Tendsto (fun i : ℕ ↦ (A.natCount (m (i + 1)) : ℝ) / (A.natCount (m i) : ℝ))
      Filter.atTop (nhds 1) := by
    refine (hdoub.comp hm_real_top).congr fun i ↦ ?_
    dsimp only [Function.comp_def, m]
    rw [← A.realCount_natCast (2 ^ (i + 1 + 1)), ← A.realCount_natCast (2 ^ (i + 1))]
    congr 2
    push_cast [pow_succ']
    ring
  exact ⟨m, hm_pos, hm_mono, hstep, hb.comp hm_mono.tendsto_atTop⟩

private lemma exists_goodIdx_seq {A : Set ℕ} {m : ℕ → ℕ} (hA_inf : A.Infinite)
    (hdoub : Filter.Tendsto (fun x : ℝ ↦ (A.realCount (2 * x) : ℝ) / (A.realCount x : ℝ))
      Filter.atTop (nhds 1))
    (hm_mono : StrictMono m)
    (hA_step : Filter.Tendsto (fun i : ℕ ↦ (A.natCount (m (i + 1)) : ℝ) / (A.natCount (m i) : ℝ))
      Filter.atTop (nhds 1))
    (hL_lim : Filter.Tendsto
      (fun i : ℕ ↦ (A.natCount (m i) * A.modCoverNum (m i) : ℝ) / (m i : ℝ))
      Filter.atTop (nhds 1)) :
    ∃ I : ℕ → ℕ, StrictMono I ∧ ∀ r : ℕ, ∀ i ≥ I r,
      1 ≤ A.natCount (m i) ∧
      (A.natCount (2 ^ (max r 3) * m i) : ℝ) ≤
        (1 + 1 / ((max r 3 : ℕ) : ℝ)) * (A.natCount (m i) : ℝ) ∧
      (A.natCount (m (i + 1)) : ℝ) ≤ (1 + 1 / ((max r 3 : ℕ) : ℝ)) * (A.natCount (m i) : ℝ) ∧
      (A.natCount (m i) * A.modCoverNum (m i) : ℝ) / (m i : ℝ) ≤ 2 := by
  have hm_top := hm_mono.tendsto_atTop
  have hcnt_top := (Set.tendsto_natCount_atTop_iff_infinite.mpr hA_inf).comp hm_top
  have hm_real_top := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hm_top
  have hex : ∀ r : ℕ, ∃ T : ℕ, ∀ i ≥ T,
      1 ≤ A.natCount (m i) ∧
      (A.natCount (2 ^ (max r 3) * m i) : ℝ) ≤
        (1 + 1 / ((max r 3 : ℕ) : ℝ)) * (A.natCount (m i) : ℝ) ∧
      (A.natCount (m (i + 1)) : ℝ) ≤ (1 + 1 / ((max r 3 : ℕ) : ℝ)) * (A.natCount (m i) : ℝ) ∧
      (A.natCount (m i) * A.modCoverNum (m i) : ℝ) / (m i : ℝ) ≤ 2 := fun r ↦ by
    set r' : ℕ := max r 3
    have hr'_pos : (0 : ℝ) < (r' : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 3) (le_max_right r 3))
    have hc_gt1 : (1 : ℝ) < 1 + 1 / (r' : ℝ) := by linarith [one_div_pos.mpr hr'_pos]
    have hpow_m : Filter.Tendsto
        (fun i : ℕ ↦ (A.natCount (2 ^ r' * m i) : ℝ) / (A.natCount (m i) : ℝ))
        Filter.atTop (nhds 1) := by
      refine ((tendsto_realCount_two_pow_mul hA_inf hdoub r').comp hm_real_top).congr fun i ↦ ?_
      dsimp only [Function.comp_def]
      rw [← A.realCount_natCast (2 ^ r' * m i), ← A.realCount_natCast (m i)]
      congr 2
      push_cast
      rfl
    have hev := (hcnt_top.eventually_ge_atTop 1).and <|
      ((tendsto_order.mp hpow_m).2 _ hc_gt1).and <|
        ((tendsto_order.mp hA_step).2 _ hc_gt1).and
          ((tendsto_order.mp hL_lim).2 2 (by norm_num))
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hev
    refine ⟨T, fun i hi ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hT i hi
    have hpos : (0 : ℝ) < (A.natCount (m i) : ℝ) := by exact_mod_cast h1
    exact ⟨h1, ((div_lt_iff₀ hpos).mp h2).le, ((div_lt_iff₀ hpos).mp h3).le, h4.le⟩
  choose T hT using hex
  let I : ℕ → ℕ := Nat.rec (T 0) (fun r prev ↦ max (prev + 1) (T (r + 1)))
  have hI_mono : StrictMono I := strictMono_nat_of_lt_succ fun r ↦
    (Nat.lt_succ_self (I r)).trans_le (le_max_left _ _)
  have hI_ge_T : ∀ r, T r ≤ I r := fun r ↦ by
    cases r with
    | zero => exact le_rfl
    | succ r => exact le_max_right _ _
  exact ⟨I, hI_mono, fun r i hi ↦ hT r i ((hI_ge_T r).trans hi)⟩

private noncomputable def levelOfIdx (I : ℕ → ℕ) (j : ℕ) : ℕ :=
  let F := (Finset.Iic j).filter (fun r ↦ I r ≤ j)
  if h : F.Nonempty then max 3 (F.max' h) else 3

private lemma levelOfIdx_props {I : ℕ → ℕ} (hI : StrictMono I) {j : ℕ} (hj : I 3 ≤ j) :
    3 ≤ levelOfIdx I j ∧ I (levelOfIdx I j) ≤ j ∧
      ∀ r : ℕ, 3 ≤ r → I r ≤ j → r ≤ levelOfIdx I j := by
  let F := (Finset.Iic j).filter (fun r ↦ I r ≤ j)
  have h3_mem : 3 ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr ((hI.id_le 3).trans hj), hj⟩
  have hne : F.Nonempty := ⟨3, h3_mem⟩
  have h3_le : 3 ≤ F.max' hne := Finset.le_max' F 3 h3_mem
  have heq : levelOfIdx I j = F.max' hne := by
    simp only [levelOfIdx, F, hne, ↓reduceDIte, max_eq_right h3_le]
  rw [heq]
  refine ⟨h3_le, (Finset.mem_filter.mp (Finset.max'_mem F hne)).2, fun r _ hrj ↦ ?_⟩
  exact Finset.le_max' F r
    (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr ((hI.id_le r).trans hrj), hrj⟩)

/-- Adapted block-scale subsequence `(M, q)` extracted from a subsequential modular-covering
sequence `m` for Ruzsa's block-union exact complement construction. -/
theorem exists_adapted_block_seq {A : Set ℕ} {m : ℕ → ℕ} (hA_inf : A.Infinite)
    (hdoub : Filter.Tendsto (fun x : ℝ ↦ (A.realCount (2 * x) : ℝ) / (A.realCount x : ℝ))
      Filter.atTop (nhds 1))
    (hm_pos : ∀ i, 1 ≤ m i) (hm_mono : StrictMono m)
    (hA_step : Filter.Tendsto (fun i : ℕ ↦ (A.natCount (m (i + 1)) : ℝ) / (A.natCount (m i) : ℝ))
      Filter.atTop (nhds 1))
    (hL_lim : Filter.Tendsto
      (fun i : ℕ ↦ (A.natCount (m i) * A.modCoverNum (m i) : ℝ) / (m i : ℝ))
      Filter.atTop (nhds 1)) :
    ∃ (M q : ℕ → ℕ),
      (∀ k, 1 ≤ M k) ∧ (∀ k, 8 ≤ q k) ∧ (∀ k, q k * M k ≤ M (k + 1)) ∧
      (∀ k, 1 ≤ A.natCount (M k)) ∧
      (∀ k, (A.natCount (M (k + 1)) : ℝ) ≤ 2 * (A.natCount (M k) : ℝ)) ∧
      (∀ k, (A.natCount (M k) * A.modCoverNum (M k) : ℝ) / (M k : ℝ) ≤ 2) ∧
      Filter.Tendsto q Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun k ↦ (A.natCount (M (k + 1)) : ℝ) / (A.natCount (M k) : ℝ))
        Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun k ↦ (A.natCount (M k) * A.modCoverNum (M k) : ℝ) / (M k : ℝ))
        Filter.atTop (nhds 1) := by
  classical
  obtain ⟨I, hI_mono, hI_good⟩ := exists_goodIdx_seq hA_inf hdoub hm_mono hA_step hL_lim
  let P : ℕ → ℕ → Prop := fun j j' ↦ j < j' ∧ 2 ^ (levelOfIdx I j) * m j ≤ m j'
  have hdec : ∀ j, DecidablePred (P j) := fun j ↦ Classical.decPred (P j)
  have hex_next : ∀ j : ℕ, ∃ j' : ℕ, P j j' := fun j ↦ by
    obtain ⟨j', hj'⟩ := Filter.eventually_atTop.mp
      (hm_mono.tendsto_atTop (Filter.Ici_mem_atTop (2 ^ (levelOfIdx I j) * m j)))
    exact ⟨max (j + 1) j', lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_left _ _),
      hj' _ (le_max_right _ _)⟩
  let idx : ℕ → ℕ := Nat.rec (I 3) (fun _ prev ↦ @Nat.find _ (hdec prev) (hex_next prev))
  have hidx_step : ∀ k, idx k < idx (k + 1) ∧
      2 ^ (levelOfIdx I (idx k)) * m (idx k) ≤ m (idx (k + 1)) :=
    fun k ↦ @Nat.find_spec _ (hdec (idx k)) (hex_next (idx k))
  have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun k ↦ (hidx_step k).1
  have hidx_ge : ∀ k, I 3 ≤ idx k := fun k ↦ hidx_mono.monotone (Nat.zero_le k)
  let r : ℕ → ℕ := fun k ↦ levelOfIdx I (idx k)
  let q : ℕ → ℕ := fun k ↦ 2 ^ (r k)
  let M : ℕ → ℕ := fun k ↦ m (idx k)
  have hr_props : ∀ k, 3 ≤ r k ∧ I (r k) ≤ idx k ∧
      (∀ R, 3 ≤ R → I R ≤ idx k → R ≤ r k) := fun k ↦ levelOfIdx_props hI_mono (hidx_ge k)
  have hq8 : ∀ k, 8 ≤ q k := fun k ↦ by
    change 2 ^ 3 ≤ 2 ^ (r k)
    exact Nat.pow_le_pow_right (by omega) (hr_props k).1
  have hr_top : Filter.Tendsto r Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro R
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
      (hidx_mono.tendsto_atTop (Filter.Ici_mem_atTop (I (max R 3))))
    exact ⟨K, fun k hk ↦ (le_max_left R 3).trans
      ((hr_props k).2.2 (max R 3) (le_max_right R 3) (hK k hk))⟩
  have hq_top : Filter.Tendsto q Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hr_top (Filter.Ici_mem_atTop B))
    exact ⟨K, fun k hk ↦ (hK k hk).trans (Nat.lt_two_pow_self.le)⟩
  have hAk_pos : ∀ k, 1 ≤ A.natCount (M k) := fun k ↦ (hI_good (r k) (idx k) (hr_props k).2.1).1
  have hLk_le2 : ∀ k, (A.natCount (M k) * A.modCoverNum (M k) : ℝ) / (M k : ℝ) ≤ 2 := fun k ↦
    (hI_good (r k) (idx k) (hr_props k).2.1).2.2.2
  have hM_ratio_bound : ∀ k,
      (A.natCount (M (k + 1)) : ℝ) ≤
        (1 + 1 / (r k : ℝ)) ^ 2 * (A.natCount (M k) : ℝ) := fun k ↦ by
    have hr3 : max (r k) 3 = r k := max_eq_left (hr_props k).1
    have hgood_k := hI_good (r k) (idx k) (hr_props k).2.1
    rw [hr3] at hgood_k
    have hlt : idx k < idx (k + 1) := (hidx_step k).1
    set j' : ℕ := idx (k + 1) - 1
    have hj'_succ : j' + 1 = idx (k + 1) := Nat.sub_add_cancel (by omega : 1 ≤ idx (k + 1))
    have hc_ge1 : (1 : ℝ) ≤ 1 + 1 / (r k : ℝ) := le_add_of_nonneg_right (by positivity)
    by_cases heq : j' = idx k
    · have h1 : (A.natCount (M (k + 1)) : ℝ) ≤
          (1 + 1 / (r k : ℝ)) * (A.natCount (M k) : ℝ) := by
        dsimp only [M]
        rw [← hj'_succ, heq]
        exact hgood_k.2.2.1
      calc (A.natCount (M (k + 1)) : ℝ)
          ≤ 1 * ((1 + 1 / (r k : ℝ)) * (A.natCount (M k) : ℝ)) := by linarith
        _ ≤ (1 + 1 / (r k : ℝ)) * ((1 + 1 / (r k : ℝ)) * (A.natCount (M k) : ℝ)) :=
            mul_le_mul_of_nonneg_right hc_ge1 (by positivity)
        _ = (1 + 1 / (r k : ℝ)) ^ 2 * (A.natCount (M k) : ℝ) := by ring
    · have hgt : idx k < j' := by omega
      have hmin :=
        @Nat.find_min _ (hdec (idx k)) (hex_next (idx k)) j' (by omega : j' < idx (k + 1))
      have hnot_le : m j' < 2 ^ (r k) * M k := by
        by_contra hge
        exact hmin ⟨hgt, Nat.not_lt.mp hge⟩
      have hgood_j' := hI_good (r k) j' ((hr_props k).2.1.trans hgt.le)
      rw [hr3] at hgood_j'
      have hmj'_cnt : (A.natCount (m j') : ℝ) ≤ (A.natCount (2 ^ (r k) * M k) : ℝ) :=
        Nat.cast_le.mpr (A.natCount_mono hnot_le.le)
      calc (A.natCount (M (k + 1)) : ℝ)
          = (A.natCount (m (j' + 1)) : ℝ) := by dsimp only [M]; rw [hj'_succ]
        _ ≤ (1 + 1 / (r k : ℝ)) * (A.natCount (m j') : ℝ) := hgood_j'.2.2.1
        _ ≤ (1 + 1 / (r k : ℝ)) * (A.natCount (2 ^ (r k) * M k) : ℝ) :=
            mul_le_mul_of_nonneg_left hmj'_cnt (by positivity)
        _ ≤ (1 + 1 / (r k : ℝ)) * ((1 + 1 / (r k : ℝ)) * (A.natCount (M k) : ℝ)) :=
            mul_le_mul_of_nonneg_left hgood_k.2.1 (by positivity)
        _ = (1 + 1 / (r k : ℝ)) ^ 2 * (A.natCount (M k) : ℝ) := by ring
  have hM_le2 : ∀ k, (A.natCount (M (k + 1)) : ℝ) ≤ 2 * (A.natCount (M k) : ℝ) := fun k ↦ by
    have hr3_r : (3 : ℝ) ≤ (r k : ℝ) := by exact_mod_cast (hr_props k).1
    have h1 : 1 / (r k : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hr3_r
    have hsq : (1 + 1 / (r k : ℝ)) ^ 2 ≤ 2 := by
      nlinarith [show (0 : ℝ) ≤ 1 / (r k : ℝ) by positivity]
    exact (hM_ratio_bound k).trans (mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _))
  have hM_ratio_lim : Filter.Tendsto
      (fun k ↦ (A.natCount (M (k + 1)) : ℝ) / (A.natCount (M k) : ℝ))
      Filter.atTop (nhds 1) := by
    have hinv_r : Filter.Tendsto (fun k ↦ 1 / (r k : ℝ)) Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, one_div] using
        tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hr_top)
    have hsq_lim : Filter.Tendsto (fun k ↦ (1 + 1 / (r k : ℝ)) ^ 2) Filter.atTop (nhds 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hinv_r).pow 2
    rw [tendsto_order] at hsq_lim ⊢
    refine ⟨fun c hc ↦ Filter.Eventually.of_forall fun k ↦ ?_, fun c hc ↦ ?_⟩
    · have hpos : (0 : ℝ) < (A.natCount (M k) : ℝ) := by exact_mod_cast hAk_pos k
      have hmono : (A.natCount (M k) : ℝ) ≤ (A.natCount (M (k + 1)) : ℝ) :=
        Nat.cast_le.mpr (A.natCount_mono (hm_mono.monotone (hidx_step k).1.le))
      exact hc.trans_le ((le_div_iff₀ hpos).mpr (by linarith))
    · filter_upwards [hsq_lim.2 c hc] with k hk
      have hpos : (0 : ℝ) < (A.natCount (M k) : ℝ) := by exact_mod_cast hAk_pos k
      exact ((div_le_iff₀ hpos).mpr (hM_ratio_bound k)).trans_lt hk
  exact ⟨M, q, fun k ↦ hm_pos (idx k), hq8, fun k ↦ (hidx_step k).2, hAk_pos, hM_le2, hLk_le2,
    hq_top, hM_ratio_lim, hL_lim.comp hidx_mono.tendsto_atTop⟩

end TheoremB

end Papers.arxiv_2209_08509
