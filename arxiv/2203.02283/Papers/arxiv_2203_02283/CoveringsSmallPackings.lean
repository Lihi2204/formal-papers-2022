module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Tan, "An attack on Zarankiewicz's
   problem through SAT solving", arXiv:2203.02283, https://arxiv.org/abs/2203.02283. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02283.Bounds
public import Papers.arxiv_2203_02283.CoveringsBase

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Papers.arxiv_2203_02283.CoveringsSmallPackingsBase

/-!
# Upper Bound `T_{4,4}(9) ≤ 72` (`arXiv:2203.02283`)

This module proves `packingNumber_4_4_9_le_72`: `T_{4,4}(9) ≤ 72` via slack parity on `4`-subsets
and vertex/pair divisibility under standard Lean axioms.
-/

public section

open Finset

namespace Papers.arxiv_2203_02283

/-! ### 1. Total-Slack `13` Case Split -/

private lemma slack_sum_13_B4 (u : Finset (Fin 9) → ℕ) (a : Fin 9 → ℕ)
    (W : Fin 9 → Finset (Fin 9)) (A₁ B : Finset (Fin 9))
    (h13 : ∑ S ∈ (Finset.univ : Finset (Fin 9)).powersetCard 4, u S = 13)
    (hdeg1_eq : ∀ v : Fin 9,
      ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ v ∈ S), u S =
        4 * a v)
    (ha1_A1 : ∀ x ∈ A₁, a x = 1)
    (hsum_AB : ∑ x ∈ B, a x + A₁.card = 13)
    (hW_card : ∀ x ∈ A₁, (W x).card = 4)
    (hW_mem : ∀ x ∈ A₁, ∀ w ∈ W x,
      ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ x ∈ S ∧ w ∈ S),
        u S = 3)
    (hWsubB : ∀ x ∈ A₁, W x ⊆ B)
    (huW0 : ∀ x ∈ A₁, u (W x) = 0)
    (hsupp : ∀ S ∈ (Finset.univ : Finset (Fin 9)).powersetCard 4, 0 < u S → S ⊆ A₁ ∪ B)
    (hA1_deg2_le : ∀ w : Fin 9,
      ∑ x ∈ A₁,
          ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ x ∈ S ∧ w ∈ S),
            u S ≤
        ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ w ∈ S), u S)
    {v₀ : Fin 9} (hv₀ : v₀ ∈ A₁) (hB4 : B.card = 4) : False := by
  let S4 : Finset (Finset (Fin 9)) := Finset.univ.powersetCard 4
  have hW_eqB : ∀ x ∈ A₁, W x = B := fun x hx ↦
    Finset.eq_of_subset_of_card_le (hWsubB x hx) (by rw [hB4, hW_card x hx])
  have hw_ge3A : ∀ w ∈ B, 3 * A₁.card ≤ 4 * a w := fun w hwB ↦ by
    have hsum3 : ∑ x ∈ A₁,
        ∑ S ∈ S4.filter (fun S ↦ x ∈ S ∧ w ∈ S), u S = 3 * A₁.card := by
      have hc : ∑ x ∈ A₁, ∑ S ∈ S4.filter (fun S ↦ x ∈ S ∧ w ∈ S), u S = ∑ _x ∈ A₁, 3 :=
        Finset.sum_congr rfl fun x hx ↦ hW_mem x hx w ((hW_eqB x hx).symm ▸ hwB)
      rw [hc, Finset.sum_const, smul_eq_mul, mul_comm]
    dsimp only [S4] at hsum3
    have hle := hA1_deg2_le w
    rw [hdeg1_eq w] at hle
    omega
  have hA1_le3 : A₁.card ≤ 3 := by
    have hsum_le : ∑ _w ∈ B, (3 * A₁.card) ≤ ∑ w ∈ B, 4 * a w :=
      Finset.sum_le_sum fun w hw ↦ hw_ge3A w hw
    rw [Finset.sum_const, smul_eq_mul, hB4, ← Finset.mul_sum] at hsum_le
    omega
  have hhit_le12 : ∑ S ∈ S4.filter (fun S ↦ ∃ x ∈ A₁, x ∈ S), u S ≤ 4 * A₁.card := by
    calc ∑ S ∈ S4.filter (fun S ↦ ∃ x ∈ A₁, x ∈ S), u S
        ≤ ∑ S ∈ S4.filter (fun S ↦ ∃ x ∈ A₁, x ∈ S),
            ∑ x ∈ A₁, (if x ∈ S then u S else 0) := by
          refine Finset.sum_le_sum fun S hS ↦ ?_
          rcases (Finset.mem_filter.mp hS).2 with ⟨x, hxA, hxS⟩
          have h1 := Finset.single_le_sum (f := fun y ↦ if y ∈ S then u S else 0)
            (fun _ _ ↦ Nat.zero_le _) hxA
          simpa [hxS] using h1
      _ ≤ ∑ S ∈ S4, ∑ x ∈ A₁, (if x ∈ S then u S else 0) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = ∑ x ∈ A₁, ∑ S ∈ S4, (if x ∈ S then u S else 0) := Finset.sum_comm
      _ = ∑ x ∈ A₁, ∑ S ∈ S4.filter (fun S ↦ x ∈ S), u S := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.sum_filter]
      _ = 4 * A₁.card := by
          have hc : ∑ x ∈ A₁, ∑ S ∈ S4.filter (fun S ↦ x ∈ S), u S = ∑ _x ∈ A₁, 4 :=
            Finset.sum_congr rfl fun x hx ↦ by rw [hdeg1_eq x, ha1_A1 x hx]
          rw [hc, Finset.sum_const, smul_eq_mul, mul_comm]
  have hmiss_pos : 1 ≤ ∑ S ∈ S4.filter (fun S ↦ ¬ ∃ x ∈ A₁, x ∈ S), u S := by
    have hsp := Finset.sum_filter_add_sum_filter_not S4 (fun S ↦ ∃ x ∈ A₁, x ∈ S) (f := u)
    have h13' : ∑ S ∈ S4, u S = 13 := h13
    omega
  have hex_miss : ∃ S₀ ∈ S4.filter (fun S ↦ ¬ ∃ x ∈ A₁, x ∈ S), 0 < u S₀ := by
    by_contra hz
    have h0 : ∑ S ∈ S4.filter (fun S ↦ ¬ ∃ x ∈ A₁, x ∈ S), u S = 0 :=
      Finset.sum_eq_zero fun S hS ↦
        Nat.eq_zero_of_le_zero (Nat.le_of_not_lt fun hpos ↦ hz ⟨S, hS, hpos⟩)
    omega
  rcases hex_miss with ⟨S₀, hS₀, huS₀⟩
  have hS₀S4 := (Finset.mem_filter.mp hS₀).1
  have hS₀miss := (Finset.mem_filter.mp hS₀).2
  have hS₀subB : S₀ ⊆ B := fun z hz ↦ by
    rcases Finset.mem_union.mp (hsupp S₀ hS₀S4 huS₀ hz) with hzA | hzB
    · exact False.elim (hS₀miss ⟨z, hzA, hz⟩)
    · exact hzB
  have hS₀eqB : S₀ = B := Finset.eq_of_subset_of_card_le hS₀subB
    (by rw [hB4, (Finset.mem_powersetCard.mp hS₀S4).2])
  have huB0 : u B = 0 := (hW_eqB v₀ hv₀) ▸ huW0 v₀ hv₀
  rw [hS₀eqB, huB0] at huS₀
  omega

private lemma slack_sum_13_B5 (u : Finset (Fin 9) → ℕ) (a : Fin 9 → ℕ)
    (W : Fin 9 → Finset (Fin 9)) (A₁ B : Finset (Fin 9))
    (h13 : ∑ S ∈ (Finset.univ : Finset (Fin 9)).powersetCard 4, u S = 13)
    (hsum_div4 : ∀ v : Fin 9,
      4 ∣ ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ v ∈ S), u S)
    (hsum_div3 : ∀ v w : Fin 9, v ≠ w →
      3 ∣ ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ v ∈ S ∧ w ∈ S),
        u S)
    (hdeg1_eq : ∀ v : Fin 9,
      ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ v ∈ S), u S =
        4 * a v)
    (ha_le3 : ∀ v : Fin 9, a v ≤ 3)
    (hdeg2_le : ∀ v w : Fin 9,
      ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ v ∈ S ∧ w ∈ S), u S ≤
        ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ v ∈ S), u S)
    (hdeg2_symm : ∀ v w : Fin 9,
      ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ v ∈ S ∧ w ∈ S), u S =
        ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ w ∈ S ∧ v ∈ S),
          u S)
    (ha1_A1 : ∀ x ∈ A₁, a x = 1) (ha2_B : ∀ x ∈ B, 2 ≤ a x)
    (hdisj_AB : Disjoint A₁ B) (hsum_AB : ∑ x ∈ B, a x + A₁.card = 13)
    (hA1_pos : 1 ≤ A₁.card)
    (hW_card : ∀ x ∈ A₁, (W x).card = 4)
    (hW_mem_iff : ∀ x ∈ A₁, ∀ w ∈ Finset.univ.erase x,
      w ∈ W x ↔
        ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ x ∈ S ∧ w ∈ S),
          u S = 3)
    (hWsubB : ∀ x ∈ A₁, W x ⊆ B) (huW0 : ∀ x ∈ A₁, u (W x) = 0)
    (hsupp : ∀ S ∈ (Finset.univ : Finset (Fin 9)).powersetCard 4, 0 < u S → S ⊆ A₁ ∪ B)
    (hdisj_A1_star : ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₁, x₁ ≠ x₂ →
      ∀ S ∈ (Finset.univ : Finset (Fin 9)).powersetCard 4, x₁ ∈ S → x₂ ∈ S → u S = 0)
    (hA1_deg2_le : ∀ w : Fin 9,
      ∑ x ∈ A₁,
          ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ x ∈ S ∧ w ∈ S),
            u S ≤
        ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ w ∈ S), u S)
    (hB5 : B.card = 5) : False := by
  let S4 : Finset (Finset (Fin 9)) := Finset.univ.powersetCard 4
  let deg1 : Fin 9 → ℕ := fun v ↦ ∑ S ∈ S4.filter (fun S ↦ v ∈ S), u S
  let deg2 : Fin 9 → Fin 9 → ℕ := fun v w ↦ ∑ S ∈ S4.filter (fun S ↦ v ∈ S ∧ w ∈ S), u S
  have hB_sum_ge : 10 ≤ ∑ x ∈ B, a x := by
    calc 10 = ∑ _x ∈ B, 2 := by rw [Finset.sum_const, smul_eq_mul, hB5]
      _ ≤ ∑ x ∈ B, a x := Finset.sum_le_sum ha2_B
  have hA1_le3 : A₁.card ≤ 3 := by omega
  rcases (by omega : A₁.card = 1 ∨ A₁.card = 2 ∨ A₁.card = 3) with hA1 | hA2 | hA3
  · rcases Finset.card_eq_one.mp hA1 with ⟨v₁, hv₁eq⟩
    have hv₁A : v₁ ∈ A₁ := hv₁eq ▸ Finset.mem_singleton_self v₁
    have hv₁_4 : deg1 v₁ = 4 := by dsimp only [deg1, S4]; rw [hdeg1_eq v₁, ha1_A1 v₁ hv₁A]
    have hW1_sub : W v₁ ⊆ B := hWsubB v₁ hv₁A
    have hBW_card : (B \ W v₁).card = 1 := by
      rw [Finset.card_sdiff_of_subset hW1_sub, hB5, hW_card v₁ hv₁A]
    rcases Finset.card_eq_one.mp hBW_card with ⟨x, hx_eq⟩
    have hxBW : x ∈ B \ W v₁ := hx_eq ▸ Finset.mem_singleton_self x
    have hxB : x ∈ B := (Finset.mem_sdiff.mp hxBW).1
    have hxnW : x ∉ W v₁ := (Finset.mem_sdiff.mp hxBW).2
    have hxv₁ : x ≠ v₁ := fun h ↦ Finset.disjoint_left.mp hdisj_AB hv₁A (h ▸ hxB)
    have hdeg2_0 : deg2 v₁ x = 0 := by
      have hle4 : deg2 v₁ x ≤ 4 := by
        dsimp only [deg2, S4]
        exact (hdeg2_le v₁ x).trans_eq (by simpa [deg1, S4] using hv₁_4)
      rcases hsum_div3 v₁ x hxv₁.symm with ⟨k, hk⟩
      change deg2 v₁ x = 3 * k at hk
      by_contra hne0
      have hk3 : deg2 v₁ x = 3 := by omega
      dsimp only [deg2, S4] at hk3
      exact hxnW ((hW_mem_iff v₁ hv₁A x (Finset.mem_erase.mpr ⟨hxv₁, Finset.mem_univ x⟩)).mpr hk3)
    have hW_eq_erase : W v₁ = B.erase x :=
      Finset.eq_of_subset_of_card_le (fun z hz ↦ Finset.mem_erase.mpr
        ⟨fun hzx ↦ hxnW (hzx ▸ hz), hW1_sub hz⟩)
        (by rw [Finset.card_erase_of_mem hxB, hB5, hW_card v₁ hv₁A])
    have hsum_out9 : ∑ S ∈ S4.filter (fun S ↦ v₁ ∉ S), u S = 9 := by
      have hsp := Finset.sum_filter_add_sum_filter_not S4 (fun S ↦ v₁ ∈ S) (f := u)
      have h13' : ∑ S ∈ S4, u S = 13 := h13
      have hv₁_4' : ∑ S ∈ S4.filter (fun S ↦ v₁ ∈ S), u S = 4 := hv₁_4
      omega
    have hall_x : ∀ S ∈ S4.filter (fun S ↦ v₁ ∉ S), 0 < u S → x ∈ S := by
      intro S hS huS
      have hSS4 := (Finset.mem_filter.mp hS).1
      have hv₁nS := (Finset.mem_filter.mp hS).2
      have hSsubB : S ⊆ B := fun z hz ↦ by
        rcases Finset.mem_union.mp (hsupp S hSS4 huS hz) with hzA | hzB
        · have hzv₁ : z = v₁ := Finset.mem_singleton.mp (hv₁eq ▸ hzA)
          exact False.elim (hv₁nS (hzv₁ ▸ hz))
        · exact hzB
      by_contra hxnS
      have hSsubW : S ⊆ W v₁ := by
        rw [hW_eq_erase]
        exact fun z hz ↦ Finset.mem_erase.mpr ⟨fun hzx ↦ hxnS (hzx ▸ hz), hSsubB hz⟩
      have hSeqW : S = W v₁ := Finset.eq_of_subset_of_card_le hSsubW
        (by rw [hW_card v₁ hv₁A, (Finset.mem_powersetCard.mp hSS4).2])
      have := huW0 v₁ hv₁A
      rw [← hSeqW] at this
      omega
    have hdeg1x_eq9 : deg1 x = 9 := by
      have hsp1 : ∑ S ∈ S4.filter (fun S ↦ v₁ ∉ S), u S =
          ∑ S ∈ S4.filter (fun S ↦ v₁ ∉ S ∧ x ∈ S), u S := by
        rw [← Finset.sum_filter_add_sum_filter_not (S4.filter (fun S ↦ v₁ ∉ S))
          (fun S ↦ x ∈ S)]
        have hz : ∑ S ∈ (S4.filter (fun S ↦ v₁ ∉ S)).filter (fun S ↦ x ∉ S), u S = 0 :=
          Finset.sum_eq_zero fun S hS ↦ by
            by_contra hne
            exact (Finset.mem_filter.mp hS).2
              (hall_x S (Finset.mem_filter.mp hS).1 (Nat.pos_of_ne_zero hne))
        have hf : (S4.filter (fun S ↦ v₁ ∉ S)).filter (fun S ↦ x ∈ S) =
            S4.filter (fun S ↦ v₁ ∉ S ∧ x ∈ S) := by rw [Finset.filter_filter]
        rw [hz, add_zero, hf]
      have hsp2 : deg1 x = ∑ S ∈ S4.filter (fun S ↦ v₁ ∉ S ∧ x ∈ S), u S := by
        dsimp [deg1]
        rw [← Finset.sum_filter_add_sum_filter_not (S4.filter (fun S ↦ x ∈ S))
          (fun S ↦ v₁ ∈ S)]
        have hf1 : (S4.filter (fun S ↦ x ∈ S)).filter (fun S ↦ v₁ ∈ S) =
            S4.filter (fun S ↦ v₁ ∈ S ∧ x ∈ S) := by
          rw [Finset.filter_filter]; exact Finset.filter_congr fun S _ ↦ and_comm
        have hf2 : (S4.filter (fun S ↦ x ∈ S)).filter (fun S ↦ v₁ ∉ S) =
            S4.filter (fun S ↦ v₁ ∉ S ∧ x ∈ S) := by
          rw [Finset.filter_filter]; exact Finset.filter_congr fun S _ ↦ and_comm
        rw [hf1, hf2]
        change deg2 v₁ x + ∑ S ∈ S4.filter (fun S ↦ v₁ ∉ S ∧ x ∈ S), u S = _
        rw [hdeg2_0, zero_add]
      omega
    rcases hsum_div4 x with ⟨k, hk⟩
    change deg1 x = 4 * k at hk
    omega
  · rcases Finset.card_eq_two.mp hA2 with ⟨v₁, v₂, hv₁₂, hA_eq⟩
    have hv₁A : v₁ ∈ A₁ := hA_eq ▸ Finset.mem_insert_self v₁ {v₂}
    have hv₂A : v₂ ∈ A₁ := hA_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂)
    have hv₁_4 : deg1 v₁ = 4 := by dsimp only [deg1, S4]; rw [hdeg1_eq v₁, ha1_A1 v₁ hv₁A]
    have hv₂_4 : deg1 v₂ = 4 := by dsimp only [deg1, S4]; rw [hdeg1_eq v₂, ha1_A1 v₂ hv₂A]
    have hex_v0 : ∃ v₀ ∈ B, 3 ≤ a v₀ := by
      by_contra hle2; push Not at hle2
      have hsum_le : ∑ x ∈ B, a x ≤ 10 := by
        calc ∑ x ∈ B, a x ≤ ∑ _x ∈ B, 2 := Finset.sum_le_sum fun x hx ↦ by
              have := hle2 x hx; omega
          _ = 10 := by rw [Finset.sum_const, smul_eq_mul, hB5]
      omega
    rcases hex_v0 with ⟨v₀, hv₀B, hav₀⟩
    have hv₀_eq3 : a v₀ = 3 := by have := ha_le3 v₀; omega
    have hv₀_12 : deg1 v₀ = 12 := by dsimp only [deg1, S4]; rw [hdeg1_eq v₀, hv₀_eq3]
    have hv₀₁ : v₀ ≠ v₁ := fun h ↦ Finset.disjoint_left.mp hdisj_AB hv₁A (h ▸ hv₀B)
    have hv₀₂ : v₀ ≠ v₂ := fun h ↦ Finset.disjoint_left.mp hdisj_AB hv₂A (h ▸ hv₀B)
    have hdeg2_01_le : deg2 v₀ v₁ ≤ 3 := by
      have hle4 : deg2 v₀ v₁ ≤ 4 := by
        dsimp only [deg2, S4]
        rw [hdeg2_symm v₀ v₁]
        exact (hdeg2_le v₁ v₀).trans_eq (by simpa [deg1, S4] using hv₁_4)
      rcases hsum_div3 v₀ v₁ hv₀₁ with ⟨k, hk⟩
      change deg2 v₀ v₁ = 3 * k at hk
      omega
    have hdeg2_02_le : deg2 v₀ v₂ ≤ 3 := by
      have hle4 : deg2 v₀ v₂ ≤ 4 := by
        dsimp only [deg2, S4]
        rw [hdeg2_symm v₀ v₂]
        exact (hdeg2_le v₂ v₀).trans_eq (by simpa [deg1, S4] using hv₂_4)
      rcases hsum_div3 v₀ v₂ hv₀₂ with ⟨k, hk⟩
      change deg2 v₀ v₂ = 3 * k at hk
      omega
    have hdeg2_12_0 : deg2 v₁ v₂ = 0 :=
      Finset.sum_eq_zero fun S hS ↦
        hdisj_A1_star v₁ hv₁A v₂ hv₂A hv₁₂ S (Finset.mem_filter.mp hS).1
          (Finset.mem_filter.mp hS).2.1 (Finset.mem_filter.mp hS).2.2
    have hrem_5 : ∑ S ∈ S4.filter (fun S ↦ v₁ ∉ S ∧ v₂ ∉ S), u S = 5 := by
      have hsp1 := Finset.sum_filter_add_sum_filter_not S4 (fun S ↦ v₁ ∈ S) (f := u)
      have hsp2 := Finset.sum_filter_add_sum_filter_not (S4.filter (fun S ↦ v₁ ∉ S))
        (fun S ↦ v₂ ∈ S) (f := u)
      have hf1 : (S4.filter (fun S ↦ v₁ ∉ S)).filter (fun S ↦ v₂ ∈ S) =
          S4.filter (fun S ↦ v₁ ∉ S ∧ v₂ ∈ S) := by rw [Finset.filter_filter]
      have hf2 : (S4.filter (fun S ↦ v₁ ∉ S)).filter (fun S ↦ v₂ ∉ S) =
          S4.filter (fun S ↦ v₁ ∉ S ∧ v₂ ∉ S) := by rw [Finset.filter_filter]
      rw [hf1, hf2] at hsp2
      have hv₂_eq : deg1 v₂ = ∑ S ∈ S4.filter (fun S ↦ v₁ ∉ S ∧ v₂ ∈ S), u S := by
        dsimp [deg1]
        rw [← Finset.sum_filter_add_sum_filter_not (S4.filter (fun S ↦ v₂ ∈ S))
          (fun S ↦ v₁ ∈ S)]
        have hfa : (S4.filter (fun S ↦ v₂ ∈ S)).filter (fun S ↦ v₁ ∈ S) =
            S4.filter (fun S ↦ v₁ ∈ S ∧ v₂ ∈ S) := by
          rw [Finset.filter_filter]; exact Finset.filter_congr fun S _ ↦ and_comm
        have hfb : (S4.filter (fun S ↦ v₂ ∈ S)).filter (fun S ↦ v₁ ∉ S) =
            S4.filter (fun S ↦ v₁ ∉ S ∧ v₂ ∈ S) := by
          rw [Finset.filter_filter]; exact Finset.filter_congr fun S _ ↦ and_comm
        rw [hfa, hfb]
        change deg2 v₁ v₂ + ∑ S ∈ S4.filter (fun S ↦ v₁ ∉ S ∧ v₂ ∈ S), u S = _
        rw [hdeg2_12_0, zero_add]
      have h13' : ∑ S ∈ S4, u S = 13 := h13
      have hv₁_4' : ∑ S ∈ S4.filter (fun S ↦ v₁ ∈ S), u S = 4 := hv₁_4
      have hv₂_eq' : ∑ S ∈ S4.filter (fun S ↦ v₁ ∉ S ∧ v₂ ∈ S), u S = 4 :=
        hv₂_eq.symm.trans hv₂_4
      omega
    have hv₀_le11 : deg1 v₀ ≤
        deg2 v₀ v₁ + deg2 v₀ v₂ + ∑ S ∈ S4.filter (fun S ↦ v₁ ∉ S ∧ v₂ ∉ S), u S := by
      have hsp1 := Finset.sum_filter_add_sum_filter_not (S4.filter (fun S ↦ v₀ ∈ S))
        (fun S ↦ v₁ ∈ S) (f := u)
      have hsp2 := Finset.sum_filter_add_sum_filter_not
        ((S4.filter (fun S ↦ v₀ ∈ S)).filter (fun S ↦ v₁ ∉ S)) (fun S ↦ v₂ ∈ S) (f := u)
      have hf1 : (S4.filter (fun S ↦ v₀ ∈ S)).filter (fun S ↦ v₁ ∈ S) =
          S4.filter (fun S ↦ v₀ ∈ S ∧ v₁ ∈ S) := by rw [Finset.filter_filter]
      have hle_2 : ∑ S ∈ ((S4.filter (fun S ↦ v₀ ∈ S)).filter (fun S ↦ v₁ ∉ S)).filter
          (fun S ↦ v₂ ∈ S), u S ≤ deg2 v₀ v₂ := by
        refine Finset.sum_le_sum_of_subset fun S hS ↦ ?_
        have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
        exact Finset.mem_filter.mpr ⟨h1.1, h1.2, (Finset.mem_filter.mp hS).2⟩
      have hle_rem : ∑ S ∈ ((S4.filter (fun S ↦ v₀ ∈ S)).filter (fun S ↦ v₁ ∉ S)).filter
          (fun S ↦ v₂ ∉ S), u S ≤ ∑ S ∈ S4.filter (fun S ↦ v₁ ∉ S ∧ v₂ ∉ S), u S := by
        refine Finset.sum_le_sum_of_subset fun S hS ↦ ?_
        have h1 := Finset.mem_filter.mp hS
        have h2 := Finset.mem_filter.mp h1.1
        have h3 := Finset.mem_filter.mp h2.1
        exact Finset.mem_filter.mpr ⟨h3.1, h2.2, h1.2⟩
      rw [hf1] at hsp1
      change deg2 v₀ v₁ + _ = deg1 v₀ at hsp1
      omega
    omega
  · have hB_all2 : ∀ w ∈ B, a w = 2 := fun w hwB ↦ by
      by_contra hne2
      have hw3 : 3 ≤ a w := by have := ha2_B w hwB; omega
      have hsum_ge : 11 ≤ ∑ x ∈ B, a x := by
        rw [← Finset.add_sum_erase B a hwB]
        have hrest : 2 * (B.erase w).card ≤ ∑ x ∈ B.erase w, a x := by
          calc 2 * (B.erase w).card = ∑ _x ∈ B.erase w, 2 := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ x ∈ B.erase w, a x :=
                Finset.sum_le_sum fun x hx ↦ ha2_B x (Finset.mem_of_mem_erase hx)
        rw [Finset.card_erase_of_mem hwB, hB5] at hrest
        omega
      omega
    have hsum_A1_B_eq36 : ∑ x ∈ A₁, ∑ w ∈ B, deg2 x w = 36 := by
      have hx12 : ∀ x ∈ A₁, ∑ w ∈ B, deg2 x w = 12 := fun x hxA ↦ by
        have hx4 : deg1 x = 4 := by dsimp only [deg1, S4]; rw [hdeg1_eq x, ha1_A1 x hxA]
        have hsp := slack13_sum_deg2 u x
        change ∑ w ∈ Finset.univ.erase x, deg2 x w = 3 * deg1 x at hsp
        rw [hx4] at hsp
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase x) (fun w ↦ w ∈ B)] at hsp
        have hfB : (Finset.univ.erase x).filter (fun w ↦ w ∈ B) = B := by
          ext w; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦
            ⟨fun h ↦ Finset.disjoint_left.mp hdisj_AB hxA (h ▸ hw), hw⟩⟩
        have h0_out : ∑ w ∈ (Finset.univ.erase x).filter (fun w ↦ w ∉ B), deg2 x w = 0 :=
          Finset.sum_eq_zero fun w hw ↦ by
            have hw' := Finset.mem_filter.mp hw
            have hw_ev := hw'.1
            have hwnB := hw'.2
            have hxw : x ≠ w := (Finset.mem_erase.mp hw_ev).1.symm
            have hle4 : deg2 x w ≤ 4 := by
              dsimp only [deg2, S4]
              exact (hdeg2_le x w).trans_eq (by simpa [deg1, S4] using hx4)
            rcases hsum_div3 x w hxw with ⟨k, hk⟩
            change deg2 x w = 3 * k at hk
            by_contra hne0
            have hk3 : deg2 x w = 3 := by omega
            dsimp only [deg2, S4] at hk3
            have hwW : w ∈ W x := (hW_mem_iff x hxA w hw_ev).mpr hk3
            exact hwnB (hWsubB x hxA hwW)
        rw [hfB, h0_out, add_zero] at hsp
        exact hsp
      calc ∑ x ∈ A₁, ∑ w ∈ B, deg2 x w
          = ∑ _x ∈ A₁, 12 := Finset.sum_congr rfl hx12
        _ = 36 := by rw [Finset.sum_const, smul_eq_mul, hA3]
    have hB_le6_each : ∀ w ∈ B, ∑ x ∈ A₁, deg2 x w ≤ 6 := fun w hwB ↦ by
      have hw8 : deg1 w = 8 := by dsimp only [deg1, S4]; rw [hdeg1_eq w, hB_all2 w hwB]
      have hle8 : ∑ x ∈ A₁, deg2 x w ≤ 8 := by
        dsimp only [deg1, deg2, S4] at hw8 ⊢
        exact (hA1_deg2_le w).trans_eq hw8
      have hdiv3 : 3 ∣ ∑ x ∈ A₁, deg2 x w := by
        refine Finset.dvd_sum fun x hxA ↦ ?_
        have hxw : x ≠ w := fun h ↦ Finset.disjoint_left.mp hdisj_AB hxA (h ▸ hwB)
        exact hsum_div3 x w hxw
      rcases hdiv3 with ⟨k, hk⟩
      omega
    have hsum_le30 : ∑ w ∈ B, ∑ x ∈ A₁, deg2 x w ≤ 30 := by
      calc ∑ w ∈ B, ∑ x ∈ A₁, deg2 x w
          ≤ ∑ _w ∈ B, 6 := Finset.sum_le_sum hB_le6_each
        _ = 30 := by rw [Finset.sum_const, smul_eq_mul, hB5]
    rw [Finset.sum_comm] at hsum_A1_B_eq36
    omega

private lemma slack_sum_13_B6 (u : Finset (Fin 9) → ℕ) (a : Fin 9 → ℕ)
    (W : Fin 9 → Finset (Fin 9)) (A₁ B : Finset (Fin 9))
    (h13 : ∑ S ∈ (Finset.univ : Finset (Fin 9)).powersetCard 4, u S = 13)
    (hsum_div3 : ∀ v w : Fin 9, v ≠ w →
      3 ∣ ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ v ∈ S ∧ w ∈ S),
        u S)
    (hdeg1_eq : ∀ v : Fin 9,
      ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ v ∈ S), u S =
        4 * a v)
    (hdeg2_le : ∀ v w : Fin 9,
      ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ v ∈ S ∧ w ∈ S), u S ≤
        ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ v ∈ S), u S)
    (ha2_B : ∀ x ∈ B, 2 ≤ a x) (hdisj_AB : Disjoint A₁ B)
    (hsum_AB : ∑ x ∈ B, a x + A₁.card = 13) (hA1_pos : 1 ≤ A₁.card)
    (hW_card : ∀ x ∈ A₁, (W x).card = 4)
    (hW_mem_iff : ∀ x ∈ A₁, ∀ w ∈ Finset.univ.erase x,
      w ∈ W x ↔
        ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ x ∈ S ∧ w ∈ S),
          u S = 3)
    (hWsubB : ∀ x ∈ A₁, W x ⊆ B)
    {v₀ : Fin 9} (hv₀A : v₀ ∈ A₁) (hv₀ : a v₀ = 1) (hB6 : B.card = 6) : False := by
  let S4 : Finset (Finset (Fin 9)) := Finset.univ.powersetCard 4
  let deg1 : Fin 9 → ℕ := fun v ↦ ∑ S ∈ S4.filter (fun S ↦ v ∈ S), u S
  let deg2 : Fin 9 → Fin 9 → ℕ := fun v w ↦ ∑ S ∈ S4.filter (fun S ↦ v ∈ S ∧ w ∈ S), u S
  have hB_all2 : ∀ w ∈ B, a w = 2 := fun w hwB ↦ by
    by_contra hne2
    have hw3 : 3 ≤ a w := by have := ha2_B w hwB; omega
    have hsum_ge : 13 ≤ ∑ x ∈ B, a x := by
      rw [← Finset.add_sum_erase B a hwB]
      have hrest : 2 * (B.erase w).card ≤ ∑ x ∈ B.erase w, a x := by
        calc 2 * (B.erase w).card = ∑ _x ∈ B.erase w, 2 := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ x ∈ B.erase w, a x :=
              Finset.sum_le_sum fun x hx ↦ ha2_B x (Finset.mem_of_mem_erase hx)
      rw [Finset.card_erase_of_mem hwB, hB6] at hrest
      omega
    omega
  have hBW_card : (B \ W v₀).card = 2 := by
    rw [Finset.card_sdiff_of_subset (hWsubB v₀ hv₀A), hB6, hW_card v₀ hv₀A]
  rcases Finset.one_lt_card.mp (by rw [hBW_card]; omega) with ⟨x, hx, y, hy, hxy⟩
  have hxB : x ∈ B := (Finset.mem_sdiff.mp hx).1
  have hxnW : x ∉ W v₀ := (Finset.mem_sdiff.mp hx).2
  have hyB : y ∈ B := (Finset.mem_sdiff.mp hy).1
  have hynW : y ∉ W v₀ := (Finset.mem_sdiff.mp hy).2
  have hxv₀ : x ≠ v₀ := fun h ↦ Finset.disjoint_left.mp hdisj_AB hv₀A (h ▸ hxB)
  have hyv₀ : y ≠ v₀ := fun h ↦ Finset.disjoint_left.mp hdisj_AB hv₀A (h ▸ hyB)
  have hv₀_4 : deg1 v₀ = 4 := by dsimp only [deg1, S4]; rw [hdeg1_eq v₀, hv₀]
  have hx8 : deg1 x = 8 := by dsimp only [deg1, S4]; rw [hdeg1_eq x, hB_all2 x hxB]
  have hy8 : deg1 y = 8 := by dsimp only [deg1, S4]; rw [hdeg1_eq y, hB_all2 y hyB]
  have hdeg2_v0x : deg2 v₀ x = 0 := by
    have hle4 : deg2 v₀ x ≤ 4 := by
      dsimp only [deg2, S4]
      exact (hdeg2_le v₀ x).trans_eq (by simpa [deg1, S4] using hv₀_4)
    rcases hsum_div3 v₀ x hxv₀.symm with ⟨k, hk⟩
    change deg2 v₀ x = 3 * k at hk
    by_contra hne0
    have hk3 : deg2 v₀ x = 3 := by omega
    dsimp only [deg2, S4] at hk3
    exact hxnW ((hW_mem_iff v₀ hv₀A x (Finset.mem_erase.mpr ⟨hxv₀, Finset.mem_univ x⟩)).mpr hk3)
  have hdeg2_v0y : deg2 v₀ y = 0 := by
    have hle4 : deg2 v₀ y ≤ 4 := by
      dsimp only [deg2, S4]
      exact (hdeg2_le v₀ y).trans_eq (by simpa [deg1, S4] using hv₀_4)
    rcases hsum_div3 v₀ y hyv₀.symm with ⟨k, hk⟩
    change deg2 v₀ y = 3 * k at hk
    by_contra hne0
    have hk3 : deg2 v₀ y = 3 := by omega
    dsimp only [deg2, S4] at hk3
    exact hynW ((hW_mem_iff v₀ hv₀A y (Finset.mem_erase.mpr ⟨hyv₀, Finset.mem_univ y⟩)).mpr hk3)
  have hsplit_x : deg1 x = ∑ S ∈ S4.filter (fun S ↦ v₀ ∉ S ∧ x ∈ S), u S := by
    dsimp [deg1]
    rw [← Finset.sum_filter_add_sum_filter_not (S4.filter (fun S ↦ x ∈ S)) (fun S ↦ v₀ ∈ S)]
    have hf1 : (S4.filter (fun S ↦ x ∈ S)).filter (fun S ↦ v₀ ∈ S) =
        S4.filter (fun S ↦ v₀ ∈ S ∧ x ∈ S) := by
      rw [Finset.filter_filter]; exact Finset.filter_congr fun S _ ↦ and_comm
    have hf2 : (S4.filter (fun S ↦ x ∈ S)).filter (fun S ↦ v₀ ∉ S) =
        S4.filter (fun S ↦ v₀ ∉ S ∧ x ∈ S) := by
      rw [Finset.filter_filter]; exact Finset.filter_congr fun S _ ↦ and_comm
    rw [hf1, hf2]
    change deg2 v₀ x + ∑ S ∈ S4.filter (fun S ↦ v₀ ∉ S ∧ x ∈ S), u S = _
    rw [hdeg2_v0x, zero_add]
  have hsplit_y : deg1 y = ∑ S ∈ S4.filter (fun S ↦ v₀ ∉ S ∧ y ∈ S), u S := by
    dsimp [deg1]
    rw [← Finset.sum_filter_add_sum_filter_not (S4.filter (fun S ↦ y ∈ S)) (fun S ↦ v₀ ∈ S)]
    have hf1 : (S4.filter (fun S ↦ y ∈ S)).filter (fun S ↦ v₀ ∈ S) =
        S4.filter (fun S ↦ v₀ ∈ S ∧ y ∈ S) := by
      rw [Finset.filter_filter]; exact Finset.filter_congr fun S _ ↦ and_comm
    have hf2 : (S4.filter (fun S ↦ y ∈ S)).filter (fun S ↦ v₀ ∉ S) =
        S4.filter (fun S ↦ v₀ ∉ S ∧ y ∈ S) := by
      rw [Finset.filter_filter]; exact Finset.filter_congr fun S _ ↦ and_comm
    rw [hf1, hf2]
    change deg2 v₀ y + ∑ S ∈ S4.filter (fun S ↦ v₀ ∉ S ∧ y ∈ S), u S = _
    rw [hdeg2_v0y, zero_add]
  have hsum_out9 : ∑ S ∈ S4.filter (fun S ↦ v₀ ∉ S), u S = 9 := by
    have hsp := Finset.sum_filter_add_sum_filter_not S4 (fun S ↦ v₀ ∈ S) (f := u)
    have h13' : ∑ S ∈ S4, u S = 13 := h13
    have hv₀_4' : ∑ S ∈ S4.filter (fun S ↦ v₀ ∈ S), u S = 4 := hv₀_4
    omega
  have hsp_x' : ∑ S ∈ S4.filter (fun S ↦ v₀ ∉ S ∧ x ∈ S), u S =
      ∑ S ∈ S4.filter (fun S ↦ v₀ ∉ S ∧ x ∈ S ∧ y ∈ S), u S +
        ∑ S ∈ S4.filter (fun S ↦ v₀ ∉ S ∧ x ∈ S ∧ y ∉ S), u S := by
    rw [← Finset.sum_filter_add_sum_filter_not (S4.filter (fun S ↦ v₀ ∉ S ∧ x ∈ S))
      (fun S ↦ y ∈ S)]
    have hf1 : (S4.filter (fun S ↦ v₀ ∉ S ∧ x ∈ S)).filter (fun S ↦ y ∈ S) =
        S4.filter (fun S ↦ v₀ ∉ S ∧ x ∈ S ∧ y ∈ S) := by
      rw [Finset.filter_filter]
      exact Finset.filter_congr fun S _ ↦ ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
    have hf2 : (S4.filter (fun S ↦ v₀ ∉ S ∧ x ∈ S)).filter (fun S ↦ y ∉ S) =
        S4.filter (fun S ↦ v₀ ∉ S ∧ x ∈ S ∧ y ∉ S) := by
      rw [Finset.filter_filter]
      exact Finset.filter_congr fun S _ ↦ ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
    rw [hf1, hf2]
  have hdisj_xy : Disjoint (S4.filter (fun S ↦ v₀ ∉ S ∧ x ∈ S ∧ y ∉ S))
      (S4.filter (fun S ↦ v₀ ∉ S ∧ y ∈ S)) := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    exact (Finset.mem_filter.mp h1).2.2.2 (Finset.mem_filter.mp h2).2.2
  have hsub_out : S4.filter (fun S ↦ v₀ ∉ S ∧ x ∈ S ∧ y ∉ S) ∪
      S4.filter (fun S ↦ v₀ ∉ S ∧ y ∈ S) ⊆ S4.filter (fun S ↦ v₀ ∉ S) :=
    Finset.union_subset
      (fun S hS ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).1,
        (Finset.mem_filter.mp hS).2.1⟩)
      (fun S hS ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).1,
        (Finset.mem_filter.mp hS).2.1⟩)
  have hle_out9 : ∑ S ∈ S4.filter (fun S ↦ v₀ ∉ S ∧ x ∈ S ∧ y ∉ S), u S +
      ∑ S ∈ S4.filter (fun S ↦ v₀ ∉ S ∧ y ∈ S), u S ≤ 9 := by
    rw [← Finset.sum_union hdisj_xy]
    exact (Finset.sum_le_sum_of_subset hsub_out).trans_eq hsum_out9
  have hle_deg2 : ∑ S ∈ S4.filter (fun S ↦ v₀ ∉ S ∧ x ∈ S ∧ y ∈ S), u S ≤ deg2 x y :=
    Finset.sum_le_sum_of_subset fun S hS ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2.2⟩
  have hdeg2_le8 : deg2 x y ≤ 8 := by
    dsimp only [deg2, S4]
    exact (hdeg2_le x y).trans_eq (by simpa [deg1, S4] using hx8)
  rcases hsum_div3 x y hxy with ⟨k, hk⟩
  change deg2 x y = 3 * k at hk
  omega

private lemma slack_sum_13_no_a1 (u : Finset (Fin 9) → ℕ) (a : Fin 9 → ℕ)
    (hu_le3 : ∀ S ∈ (Finset.univ : Finset (Fin 9)).powersetCard 4, u S ≤ 3)
    (h13 : ∑ S ∈ (Finset.univ : Finset (Fin 9)).powersetCard 4, u S = 13)
    (hsum_div3 : ∀ v w : Fin 9, v ≠ w →
      3 ∣ ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ v ∈ S ∧ w ∈ S),
        u S)
    (hdeg1_eq : ∀ v : Fin 9,
      ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ v ∈ S), u S =
        4 * a v)
    (hsum_a : ∑ v : Fin 9, a v = 13) (ha_le3 : ∀ v : Fin 9, a v ≤ 3)
    (hdeg2_le : ∀ v w : Fin 9,
      ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ v ∈ S ∧ w ∈ S), u S ≤
        ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ v ∈ S), u S)
    (hdeg2_symm : ∀ v w : Fin 9,
      ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ v ∈ S ∧ w ∈ S), u S =
        ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ w ∈ S ∧ v ∈ S),
          u S)
    (hpair_inc : ∀ v w : Fin 9,
      ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ v ∈ S), u S +
          ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ w ∈ S), u S ≤
        ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ v ∈ S ∧ w ∈ S), u S +
          13)
    (hno1 : ∀ v : Fin 9, a v ≠ 1) : False := by
  let S4 : Finset (Finset (Fin 9)) := Finset.univ.powersetCard 4
  let deg1 : Fin 9 → ℕ := fun v ↦ ∑ S ∈ S4.filter (fun S ↦ v ∈ S), u S
  let deg2 : Fin 9 → Fin 9 → ℕ := fun v w ↦ ∑ S ∈ S4.filter (fun S ↦ v ∈ S ∧ w ∈ S), u S
  let P : Finset (Fin 9) := Finset.univ.filter fun v ↦ 0 < a v
  have hP_ge2 : ∀ v ∈ P, 2 ≤ a v := fun v hvP ↦ by
    have hpos := (Finset.mem_filter.mp hvP).2
    have hne1 := hno1 v
    omega
  have hsum_P : ∑ v ∈ P, a v = 13 := by
    have hsp := Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : Fin 9 ↦ 0 < a v) (f := a)
    have h0 : ∑ v ∈ Finset.univ.filter (fun v : Fin 9 ↦ ¬ 0 < a v), a v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by
        have := (Finset.mem_filter.mp hv).2; omega
    change ∑ v ∈ P, a v + ∑ v ∈ Finset.univ.filter (fun v : Fin 9 ↦ ¬ 0 < a v), a v =
      ∑ v : Fin 9, a v at hsp
    omega
  have hP_lo : 2 * P.card ≤ 13 := by
    calc 2 * P.card = ∑ _v ∈ P, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ P, a v := Finset.sum_le_sum hP_ge2
      _ = 13 := hsum_P
  have hP_hi : 13 ≤ 3 * P.card := by
    calc 13 = ∑ v ∈ P, a v := hsum_P.symm
      _ ≤ ∑ _v ∈ P, 3 := Finset.sum_le_sum fun v _ ↦ ha_le3 v
      _ = 3 * P.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rcases (by omega : P.card = 5 ∨ P.card = 6) with hP5 | hP6
  · have hsuppP : ∀ S ∈ S4, 0 < u S → S ⊆ P := fun S hSS4 huS x hxS ↦ by
      have hge1 : 1 ≤ deg1 x := (Nat.succ_le_of_lt huS).trans
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨hSS4, hxS⟩))
      dsimp only [deg1, S4] at hge1
      have hax : 0 < a x := by have := hdeg1_eq x; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hax⟩
    have hall3 : ∀ x ∈ P, a x = 3 := fun x hxP ↦ by
      let E := P.erase x
      have hES4 : E ∈ S4 := Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem hxP, hP5]⟩
      have hEout : ∑ S ∈ S4.filter (fun S ↦ x ∉ S), u S = u E := by
        have hE_mem : E ∈ S4.filter (fun S ↦ x ∉ S) :=
          Finset.mem_filter.mpr ⟨hES4, Finset.notMem_erase x P⟩
        rw [← Finset.add_sum_erase (S4.filter (fun S ↦ x ∉ S)) u hE_mem]
        have hrest0 : ∑ S ∈ (S4.filter (fun S ↦ x ∉ S)).erase E, u S = 0 :=
          Finset.sum_eq_zero fun S hS ↦ by
            by_contra huS
            have hne : S ≠ E := (Finset.mem_erase.mp hS).1
            have hSf := Finset.mem_of_mem_erase hS
            have hSS4 := (Finset.mem_filter.mp hSf).1
            have hxnS := (Finset.mem_filter.mp hSf).2
            have hSsubE : S ⊆ E := fun z hz ↦ Finset.mem_erase.mpr
              ⟨fun hzx ↦ hxnS (hzx ▸ hz), hsuppP S hSS4 (Nat.pos_of_ne_zero huS) hz⟩
            exact hne (Finset.eq_of_subset_of_card_le hSsubE
              (by rw [(Finset.mem_powersetCard.mp hSS4).2, Finset.card_erase_of_mem hxP, hP5]))
        omega
      have hsp := Finset.sum_filter_add_sum_filter_not S4 (fun S ↦ x ∈ S) (f := u)
      change deg1 x + ∑ S ∈ S4.filter (fun S ↦ x ∉ S), u S = ∑ S ∈ S4, u S at hsp
      dsimp only [deg1, S4] at hsp
      have hEout' : ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ x ∉ S),
          u S = u E := hEout
      have hx13 : 4 * a x + u E = 13 := by
        rw [hdeg1_eq x, hEout', h13] at hsp
        exact hsp
      have huE3 := hu_le3 E hES4
      omega
    have hsum15 : ∑ x ∈ P, a x = 15 := by
      rw [Finset.sum_congr rfl hall3, Finset.sum_const, smul_eq_mul, hP5]
    omega
  · have hex_v0 : ∃ v₀ ∈ P, a v₀ = 3 := by
      by_contra hlt3; push Not at hlt3
      have hsum_le : ∑ v ∈ P, a v ≤ 2 * P.card := by
        calc ∑ v ∈ P, a v ≤ ∑ _v ∈ P, 2 := Finset.sum_le_sum fun v hv ↦ by
              have := ha_le3 v; have := hlt3 v hv; omega
          _ = 2 * P.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      omega
    rcases hex_v0 with ⟨v₀, hv₀P, hav₀⟩
    have hP_all2 : ∀ w ∈ P.erase v₀, a w = 2 := fun w hw ↦ by
      by_contra hne2
      have hw3 : 3 ≤ a w := by have := hP_ge2 w (Finset.mem_of_mem_erase hw); omega
      have hv₀_rem : ∑ v ∈ (P.erase v₀).erase w, a v ≥ 8 := by
        calc 8 = ∑ _v ∈ (P.erase v₀).erase w, 2 := by
              rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hw,
                Finset.card_erase_of_mem hv₀P, hP6]
          _ ≤ ∑ v ∈ (P.erase v₀).erase w, a v := Finset.sum_le_sum fun v hv ↦
              hP_ge2 v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv))
      have hsum14 : 14 ≤ ∑ v ∈ P, a v := by
        rw [← Finset.add_sum_erase P a hv₀P, ← Finset.add_sum_erase (P.erase v₀) a hw]
        omega
      omega
    rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv₀P, hP6]; omega) with ⟨w, hw⟩
    have hwv₀ : w ≠ v₀ := (Finset.mem_erase.mp hw).1
    have haw : a w = 2 := hP_all2 w hw
    have hinc := hpair_inc v₀ w
    change deg1 v₀ + deg1 w ≤ deg2 v₀ w + 13 at hinc
    dsimp only [deg1, deg2, S4] at hinc
    rw [hdeg1_eq v₀, hav₀, hdeg1_eq w, haw] at hinc
    have hle8 : deg2 v₀ w ≤ 8 := by
      dsimp only [deg2, S4]
      rw [hdeg2_symm v₀ w]
      exact (hdeg2_le w v₀).trans_eq (by rw [hdeg1_eq w, haw])
    rcases hsum_div3 v₀ w hwv₀.symm with ⟨k, hk⟩
    change deg2 v₀ w = 3 * k at hk
    dsimp only [deg2, S4] at hle8 hk
    omega

private lemma slack_sum_13_false (u : Finset (Fin 9) → ℕ)
    (hu_le3 : ∀ S ∈ (Finset.univ : Finset (Fin 9)).powersetCard 4, u S ≤ 3)
    (h13 : ∑ S ∈ (Finset.univ : Finset (Fin 9)).powersetCard 4, u S = 13)
    (hsum_div4 : ∀ v : Fin 9,
      4 ∣ ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ v ∈ S), u S)
    (hsum_div3 : ∀ v w : Fin 9, v ≠ w →
      3 ∣ ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ v ∈ S ∧ w ∈ S),
        u S) :
    False := by
  let S4 : Finset (Finset (Fin 9)) := Finset.univ.powersetCard 4
  let deg1 : Fin 9 → ℕ := fun v ↦ ∑ S ∈ S4.filter (fun S ↦ v ∈ S), u S
  let deg2 : Fin 9 → Fin 9 → ℕ := fun v w ↦ ∑ S ∈ S4.filter (fun S ↦ v ∈ S ∧ w ∈ S), u S
  let a : Fin 9 → ℕ := fun v ↦ deg1 v / 4
  have hdeg1_eq : ∀ v : Fin 9, deg1 v = 4 * a v := fun v ↦ by
    rcases hsum_div4 v with ⟨k, hk⟩
    change deg1 v = 4 * k at hk
    dsimp [a]; omega
  have hsum_deg1 : ∑ v : Fin 9, deg1 v = 52 := by
    have hrew : ∀ v : Fin 9, deg1 v = ∑ S ∈ S4, if v ∈ S then u S else 0 := fun v ↦ by
      dsimp [deg1]; rw [← Finset.sum_filter]
    calc ∑ v : Fin 9, deg1 v
        = ∑ v : Fin 9, ∑ S ∈ S4, if v ∈ S then u S else 0 :=
            Finset.sum_congr rfl fun v _ ↦ hrew v
      _ = ∑ S ∈ S4, ∑ v : Fin 9, if v ∈ S then u S else 0 := Finset.sum_comm
      _ = ∑ S ∈ S4, 4 * u S := by
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          have hfe : Finset.univ.filter (fun v : Fin 9 ↦ v ∈ S) = S := by ext v; simp
          rw [← Finset.sum_filter, Finset.sum_const, hfe, (Finset.mem_powersetCard.mp hS).2,
            smul_eq_mul]
      _ = 4 * ∑ S ∈ S4, u S := by rw [← Finset.mul_sum]
      _ = 52 := by dsimp only [S4]; rw [h13]
  have hsum_a : ∑ v : Fin 9, a v = 13 := by
    have h4 : 4 * ∑ v : Fin 9, a v = 52 := by
      calc 4 * ∑ v : Fin 9, a v = ∑ v : Fin 9, 4 * a v := Finset.mul_sum _ _ _
        _ = ∑ v : Fin 9, deg1 v := Finset.sum_congr rfl fun v _ ↦ (hdeg1_eq v).symm
        _ = 52 := hsum_deg1
    omega
  have ha_le3 : ∀ v : Fin 9, a v ≤ 3 := fun v ↦ by
    have hle13 : deg1 v ≤ 13 := by
      dsimp only [deg1, S4]
      exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans_eq h13
    have := hdeg1_eq v
    omega
  have hdeg2_le : ∀ v w : Fin 9, deg2 v w ≤ deg1 v := fun v w ↦
    Finset.sum_le_sum_of_subset fun S hS ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2.1⟩
  have hdeg2_symm : ∀ v w : Fin 9, deg2 v w = deg2 w v := fun v w ↦
    Finset.sum_congr (Finset.filter_congr fun _ _ ↦ and_comm) fun _ _ ↦ rfl
  have hpair_inc : ∀ v w : Fin 9, deg1 v + deg1 w ≤ deg2 v w + 13 := fun v w ↦ by
    have hsplit : deg1 v = deg2 v w + ∑ S ∈ S4.filter (fun S ↦ v ∈ S ∧ w ∉ S), u S := by
      dsimp [deg1, deg2]
      rw [← Finset.sum_filter_add_sum_filter_not (S4.filter (fun S ↦ v ∈ S)) (fun S ↦ w ∈ S)]
      have hf1 : (S4.filter (fun S ↦ v ∈ S)).filter (fun S ↦ w ∈ S) =
          S4.filter (fun S ↦ v ∈ S ∧ w ∈ S) := by rw [Finset.filter_filter]
      have hf2 : (S4.filter (fun S ↦ v ∈ S)).filter (fun S ↦ w ∉ S) =
          S4.filter (fun S ↦ v ∈ S ∧ w ∉ S) := by rw [Finset.filter_filter]
      rw [hf1, hf2]
    have hdisj : Disjoint (S4.filter (fun S ↦ v ∈ S ∧ w ∉ S)) (S4.filter (fun S ↦ w ∈ S)) := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2
    have hsub : S4.filter (fun S ↦ v ∈ S ∧ w ∉ S) ∪ S4.filter (fun S ↦ w ∈ S) ⊆ S4 :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hle13 : ∑ S ∈ S4.filter (fun S ↦ v ∈ S ∧ w ∉ S), u S + deg1 w ≤ 13 := by
      rw [← Finset.sum_union hdisj]
      dsimp only [S4]
      exact (Finset.sum_le_sum_of_subset hsub).trans_eq h13
    omega
  by_cases ha1_ex : ∃ v : Fin 9, a v = 1
  · let W : Fin 9 → Finset (Fin 9) := fun v ↦ (Finset.univ.erase v).filter fun w ↦ deg2 v w = 3
    let B : Finset (Fin 9) := Finset.univ.filter fun x ↦ 2 ≤ a x
    let A₁ : Finset (Fin 9) := Finset.univ.filter fun x ↦ a x = 1
    have ha1_A1 : ∀ x ∈ A₁, a x = 1 := fun x hx ↦ (Finset.mem_filter.mp hx).2
    have ha2_B : ∀ x ∈ B, 2 ≤ a x := fun x hx ↦ (Finset.mem_filter.mp hx).2
    have hdisj_AB : Disjoint A₁ B := by
      rw [Finset.disjoint_left]
      intro x hx1 hxB
      have h1 := ha1_A1 x hx1
      have h2 := ha2_B x hxB
      omega
    have hsum_AB : ∑ x ∈ B, a x + A₁.card = 13 := by
      have hsp := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun x : Fin 9 ↦ 2 ≤ a x) (f := a)
      have hf1 : Finset.univ.filter (fun x : Fin 9 ↦ ¬ 2 ≤ a x) =
          A₁ ∪ Finset.univ.filter (fun x : Fin 9 ↦ a x = 0) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, A₁]
        omega
      have hdisj01 : Disjoint A₁ (Finset.univ.filter fun x : Fin 9 ↦ a x = 0) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx0
        have h1 := ha1_A1 x hx1
        have h2 := (Finset.mem_filter.mp hx0).2
        omega
      have hA1sum : ∑ x ∈ A₁, a x = A₁.card := by
        rw [Finset.sum_congr rfl ha1_A1]; simp
      have h0sum : ∑ x ∈ Finset.univ.filter (fun x : Fin 9 ↦ a x = 0), a x = 0 :=
        Finset.sum_eq_zero fun x hx ↦ (Finset.mem_filter.mp hx).2
      rw [hf1, Finset.sum_union hdisj01, hA1sum, h0sum, add_zero] at hsp
      change ∑ x ∈ B, a x + A₁.card = ∑ x : Fin 9, a x at hsp
      omega
    have hW_card : ∀ x ∈ A₁, (W x).card = 4 := fun x hx ↦
      (slack13_W_props u hsum_div3 (by change deg1 x = 4; rw [hdeg1_eq x, ha1_A1 x hx])).1
    have hW_star : ∀ x ∈ A₁, ∀ S ∈ S4, x ∈ S → 0 < u S → S ⊆ insert x (W x) := fun x hx ↦
      (slack13_W_props u hsum_div3 (by change deg1 x = 4; rw [hdeg1_eq x, ha1_A1 x hx])).2.2.1
    have huW0 : ∀ x ∈ A₁, u (W x) = 0 := fun x hx ↦
      slack13_huW_zero u hu_le3 h13 hsum_div4 hsum_div3
        (by change deg1 x = 4; rw [hdeg1_eq x, ha1_A1 x hx])
    have hWsubB : ∀ x ∈ A₁, W x ⊆ B := fun x hx w hw ↦ by
      have hge8 := slack13_hW_ge2 u hu_le3 h13 hsum_div4 hsum_div3
        (by change deg1 x = 4; rw [hdeg1_eq x, ha1_A1 x hx]) w hw
      change 8 ≤ deg1 w at hge8
      have h4a : 8 ≤ 4 * a w := by rw [← hdeg1_eq w]; exact hge8
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩
    have hW_mem : ∀ x ∈ A₁, ∀ w ∈ W x, deg2 x w = 3 := fun _ _ w hw ↦ (Finset.mem_filter.mp hw).2
    have hW_mem_iff : ∀ x ∈ A₁, ∀ w ∈ Finset.univ.erase x, w ∈ W x ↔ deg2 x w = 3 :=
      fun x _ w hw ↦ ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨hw, h⟩⟩
    have hsupp : ∀ S ∈ S4, 0 < u S → S ⊆ A₁ ∪ B := fun S hSS4 huS x hxS ↦ by
      have hge1 : 1 ≤ deg1 x := (Nat.succ_le_of_lt huS).trans
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨hSS4, hxS⟩))
      have hax : 1 ≤ a x := by have := hdeg1_eq x; omega
      by_cases h1 : a x = 1
      · exact Finset.mem_union_left B (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h1⟩)
      · exact Finset.mem_union_right A₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega⟩)
    have hdisj_A1_star : ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₁, x₁ ≠ x₂ →
        ∀ S ∈ S4, x₁ ∈ S → x₂ ∈ S → u S = 0 := by
      intro x₁ hx₁ x₂ hx₂ hne S hSS4 hx₁S hx₂S
      by_contra huS
      have hSsub := hW_star x₁ hx₁ S hSS4 hx₁S (Nat.pos_of_ne_zero huS)
      rcases Finset.mem_insert.mp (hSsub hx₂S) with h | h
      · exact hne h.symm
      · exact Finset.disjoint_left.mp hdisj_AB hx₂ (hWsubB x₁ hx₁ h)
    have hA1_deg2_le : ∀ w : Fin 9, ∑ x ∈ A₁, deg2 x w ≤ deg1 w := fun w ↦ by
      have hrew : ∀ x ∈ A₁, deg2 x w =
          ∑ S ∈ S4.filter (fun S ↦ w ∈ S), if x ∈ S then u S else 0 := fun x _ ↦ by
        dsimp [deg2]
        have hf : (S4.filter (fun S ↦ w ∈ S)).filter (fun S ↦ x ∈ S) =
            S4.filter (fun S ↦ x ∈ S ∧ w ∈ S) := by
          rw [Finset.filter_filter]; exact Finset.filter_congr fun S _ ↦ and_comm
        rw [← Finset.sum_filter, hf]
      calc ∑ x ∈ A₁, deg2 x w
          = ∑ x ∈ A₁, ∑ S ∈ S4.filter (fun S ↦ w ∈ S), if x ∈ S then u S else 0 :=
              Finset.sum_congr rfl hrew
        _ = ∑ S ∈ S4.filter (fun S ↦ w ∈ S), ∑ x ∈ A₁, if x ∈ S then u S else 0 := Finset.sum_comm
        _ ≤ ∑ S ∈ S4.filter (fun S ↦ w ∈ S), u S := by
            refine Finset.sum_le_sum fun S hS ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
            by_cases hu0 : u S = 0
            · simp [hu0]
            · have hcard1 : (A₁.filter (fun x ↦ x ∈ S)).card ≤ 1 := by
                refine Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_
                by_contra hne
                exact hu0 (hdisj_A1_star x₁ (Finset.mem_filter.mp hx₁).1
                  x₂ (Finset.mem_filter.mp hx₂).1 hne S (Finset.mem_filter.mp hS).1
                  (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2)
              calc (A₁.filter (fun x ↦ x ∈ S)).card * u S ≤ 1 * u S :=
                    Nat.mul_le_mul_right _ hcard1
                _ = u S := one_mul _
    rcases ha1_ex with ⟨v₀, hv₀⟩
    have hv₀A : v₀ ∈ A₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀⟩
    have hA1_pos : 1 ≤ A₁.card := Finset.card_pos.mpr ⟨v₀, hv₀A⟩
    have hB_ge4 : 4 ≤ B.card := by
      rw [← hW_card v₀ hv₀A]
      exact Finset.card_le_card (hWsubB v₀ hv₀A)
    have hB_sum_ge : 2 * B.card ≤ ∑ x ∈ B, a x := by
      calc 2 * B.card = ∑ _x ∈ B, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ B, a x := Finset.sum_le_sum ha2_B
    have hB_le6 : B.card ≤ 6 := by omega
    rcases (by omega : B.card = 4 ∨ B.card = 5 ∨ B.card = 6) with hB4 | hB5 | hB6
    · exact slack_sum_13_B4 u a W A₁ B h13 hdeg1_eq ha1_A1 hsum_AB hW_card hW_mem hWsubB huW0
        hsupp hA1_deg2_le hv₀A hB4
    · exact slack_sum_13_B5 u a W A₁ B h13 hsum_div4 hsum_div3 hdeg1_eq ha_le3 hdeg2_le hdeg2_symm
        ha1_A1 ha2_B hdisj_AB hsum_AB hA1_pos hW_card hW_mem_iff hWsubB huW0 hsupp hdisj_A1_star
        hA1_deg2_le hB5
    · exact slack_sum_13_B6 u a W A₁ B h13 hsum_div3 hdeg1_eq hdeg2_le ha2_B hdisj_AB hsum_AB
        hA1_pos hW_card hW_mem_iff hWsubB hv₀A hv₀ hB6
  · push Not at ha1_ex
    exact slack_sum_13_no_a1 u a hu_le3 h13 hsum_div3 hdeg1_eq hsum_a ha_le3 hdeg2_le hdeg2_symm
      hpair_inc ha1_ex

/-! ### 2. Main Upper Bound `T_{4,4}(9) ≤ 72` -/

/-- Slack-parity upper bound `T_{4,4}(9) ≤ 72` (improving Theorem 2.3's bound of `75`). -/
theorem packingNumber_4_4_9_le_72 : packingNumber 4 4 9 ≤ 72 := by
  rw [packingNumber_le_iff]
  intro C hC
  by_contra hgt
  push Not at hgt
  have hle75 : C.card ≤ 75 :=
    (card_le_packingNumber_of_isPacking hC).trans
      ((packingNumber_upper_bound (a := 4) (b := 4) (m := 9) (by omega)).trans (by decide))
  rw [isPacking_iff] at hC
  let S4 : Finset (Finset (Fin 9)) := Finset.univ.powersetCard 4
  let u : Finset (Fin 9) → ℕ := fun S ↦ 3 - coverCount C S
  have hS4card : S4.card = 126 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
  have hu_le3 : ∀ S ∈ S4, u S ≤ 3 := fun S _ ↦ Nat.sub_le _ _
  have hsum_u : ∑ S ∈ S4, u S = 378 - 5 * C.card := by
    have hadd : ∑ S ∈ S4, (u S + coverCount C S) = ∑ _S ∈ S4, 3 := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hcc := hC.2 S (Finset.mem_powersetCard.mp hS).2
      dsimp [u]; omega
    rw [Finset.sum_add_distrib, Finset.sum_const, hS4card, smul_eq_mul,
      sum_coverCount_fin9_all hC.1] at hadd
    omega
  have hsum_div4 : ∀ v : Fin 9, 4 ∣ ∑ S ∈ S4.filter (fun S ↦ v ∈ S), u S := fun v ↦ by
    let S4v := S4.filter (fun S ↦ v ∈ S)
    have hS4vcard : S4v.card = 56 := by
      have hbij : S4v.card = ((Finset.univ.erase v : Finset (Fin 9)).powersetCard 3).card := by
        refine Finset.card_bij (fun S _ ↦ S.erase v) ?_ ?_ ?_
        · intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hSS4, hvS⟩
          exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase v (Finset.subset_univ S),
            by rw [Finset.card_erase_of_mem hvS, (Finset.mem_powersetCard.mp hSS4).2]⟩
        · intro S₁ hS₁ S₂ hS₂ heq
          have hv₁ := (Finset.mem_filter.mp hS₁).2
          have hv₂ := (Finset.mem_filter.mp hS₂).2
          calc S₁ = insert v (S₁.erase v) := (Finset.insert_erase hv₁).symm
            _ = insert v (S₂.erase v) := by rw [heq]
            _ = S₂ := Finset.insert_erase hv₂
        · intro R hR
          rcases Finset.mem_powersetCard.mp hR with ⟨hRsub, hRc⟩
          have hvR : v ∉ R := fun h ↦ (Finset.mem_erase.mp (hRsub h)).1 rfl
          exact ⟨insert v R, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hvR, hRc]⟩,
            Finset.mem_insert_self v R⟩, Finset.erase_insert hvR⟩
      rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, Fintype.card_fin]
      decide
    have hadd : ∑ S ∈ S4v, (u S + coverCount C S) = ∑ _S ∈ S4v, 3 := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hcc := hC.2 S (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
      dsimp [u]; omega
    rw [Finset.sum_add_distrib, Finset.sum_const, hS4vcard, smul_eq_mul] at hadd
    dsimp [S4v] at hadd
    rw [sum_coverCount_fin9_mem hC.1 v] at hadd
    have hdv : (C.filter fun E ↦ v ∈ E).card ≤ 42 := by omega
    exact ⟨42 - (C.filter fun E ↦ v ∈ E).card, by omega⟩
  have hsum_div3 : ∀ v w : Fin 9, v ≠ w →
      3 ∣ ∑ S ∈ S4.filter (fun S ↦ v ∈ S ∧ w ∈ S), u S := fun v w hvw ↦ by
    let S4vw := S4.filter (fun S ↦ v ∈ S ∧ w ∈ S)
    have hS4vwcard : S4vw.card = 21 := by
      have hbij : S4vw.card =
          (((Finset.univ.erase v).erase w : Finset (Fin 9)).powersetCard 2).card := by
        refine Finset.card_bij (fun S _ ↦ (S.erase v).erase w) ?_ ?_ ?_
        · intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hSS4, hvS, hwS⟩
          refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase w
            (Finset.erase_subset_erase v (Finset.subset_univ S)), ?_⟩
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvw.symm, hwS⟩),
            Finset.card_erase_of_mem hvS, (Finset.mem_powersetCard.mp hSS4).2]
        · intro S₁ hS₁ S₂ hS₂ heq
          have hv₁ := (Finset.mem_filter.mp hS₁).2.1
          have hw₁ := Finset.mem_erase.mpr ⟨hvw.symm, (Finset.mem_filter.mp hS₁).2.2⟩
          have hv₂ := (Finset.mem_filter.mp hS₂).2.1
          have hw₂ := Finset.mem_erase.mpr ⟨hvw.symm, (Finset.mem_filter.mp hS₂).2.2⟩
          have h1 : S₁.erase v = S₂.erase v := by
            calc S₁.erase v = insert w ((S₁.erase v).erase w) := (Finset.insert_erase hw₁).symm
              _ = insert w ((S₂.erase v).erase w) := by rw [heq]
              _ = S₂.erase v := Finset.insert_erase hw₂
          calc S₁ = insert v (S₁.erase v) := (Finset.insert_erase hv₁).symm
            _ = insert v (S₂.erase v) := by rw [h1]
            _ = S₂ := Finset.insert_erase hv₂
        · intro R hR
          rcases Finset.mem_powersetCard.mp hR with ⟨hRsub, hRc⟩
          have hvR : v ∉ R := fun h ↦
            (Finset.mem_erase.mp (Finset.erase_subset w _ (hRsub h))).1 rfl
          have hwR : w ∉ R := fun h ↦ (Finset.mem_erase.mp (hRsub h)).1 rfl
          exact ⟨insert v (insert w R), Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, by
              rw [Finset.card_insert_of_notMem (by simp [hvw, hvR]),
                Finset.card_insert_of_notMem hwR, hRc]⟩,
            ⟨Finset.mem_insert_self v _, Finset.mem_insert_of_mem (Finset.mem_insert_self w _)⟩⟩,
            by rw [Finset.erase_insert (by simp [hvw, hvR]), Finset.erase_insert hwR]⟩
      rw [hbij, Finset.card_powersetCard,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvw.symm, Finset.mem_univ w⟩),
        Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
      decide
    have hadd : ∑ S ∈ S4vw, (u S + coverCount C S) = ∑ _S ∈ S4vw, 3 := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hcc := hC.2 S (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
      dsimp [u]; omega
    rw [Finset.sum_add_distrib, Finset.sum_const, hS4vwcard, smul_eq_mul] at hadd
    dsimp [S4vw] at hadd
    rw [sum_coverCount_fin9_pair hC.1 hvw] at hadd
    have hdvw : (C.filter fun E ↦ v ∈ E ∧ w ∈ E).card ≤ 21 := by omega
    exact ⟨21 - (C.filter fun E ↦ v ∈ E ∧ w ∈ E).card, by omega⟩
  have hsum_deg_le : ∀ v : Fin 9, ∑ S ∈ S4.filter (fun S ↦ v ∈ S), u S ≤ ∑ S ∈ S4, u S :=
    fun v ↦ Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  rcases (by omega : C.card = 75 ∨ C.card = 74 ∨ C.card = 73) with h75 | h74 | h73
  · have h3 : ∑ S ∈ S4, u S = 3 := by rw [hsum_u, h75]
    have hpos : ∃ S₀ ∈ S4, 0 < u S₀ := by
      by_contra hzero; push Not at hzero
      have hz : ∑ S ∈ S4, u S = 0 :=
        Finset.sum_eq_zero fun S hS ↦ Nat.eq_zero_of_le_zero (hzero S hS)
      omega
    rcases hpos with ⟨S₀, hS₀, hu₀⟩
    rcases Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hS₀).2]; omega) with ⟨v, hv⟩
    have hv_le : ∑ S ∈ S4.filter (fun S ↦ v ∈ S), u S ≤ 3 := (hsum_deg_le v).trans_eq h3
    have hv_ge : 1 ≤ ∑ S ∈ S4.filter (fun S ↦ v ∈ S), u S :=
      (Nat.succ_le_of_lt hu₀).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨hS₀, hv⟩))
    rcases hsum_div4 v with ⟨k, hk⟩
    omega
  · exact slack_sum_8_false u hu_le3 (by rw [hsum_u, h74]) hsum_div4 hsum_div3
  · exact slack_sum_13_false u hu_le3 (by rw [hsum_u, h73]) hsum_div4 hsum_div3

/-- Slack-parity upper bound `T_{4,4}(9) ≤ 73` (corollary of `packingNumber_4_4_9_le_72`). -/
theorem packingNumber_4_4_9_le_73 : packingNumber 4 4 9 ≤ 73 :=
  packingNumber_4_4_9_le_72.trans (by omega)

end Papers.arxiv_2203_02283
