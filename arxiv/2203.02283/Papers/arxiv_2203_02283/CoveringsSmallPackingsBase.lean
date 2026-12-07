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
import Mathlib.Tactic.Ring

/-!
# Slack-Parity Helpers for `T_{4,4}(9) ≤ 72` (`arXiv:2203.02283`)

This helper module provides double-counting identities on `Fin 9`, the impossibility of total
slack `8` (`slack_sum_8_false`), and structural star/degree lemmas for total slack `13`, used by
`Papers.arxiv_2203_02283.CoveringsSmallPackings`.
-/

public section

open Finset

namespace Papers.arxiv_2203_02283

/-! ### 1. General Multiset Double Counting -/

private lemma sum_filter_card_eq_sum_map {α β : Type*} (C : Multiset β)
    (S : Finset α) (R : α → β → Prop) [DecidableRel R] :
    ∑ x ∈ S, (C.filter fun T ↦ R x T).card =
      (C.map fun T ↦ (S.filter fun x ↦ R x T).card).sum := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons E M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ← ih]
    have hstep : ∀ x ∈ S, ((E ::ₘ M).filter fun T ↦ R x T).card =
        (if R x E then 1 else 0) + (M.filter fun T ↦ R x T).card := fun x _ ↦ by
      rw [Multiset.filter_cons]
      split_ifs <;> simp [Nat.add_comm]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.card_filter]

private lemma sum_map_const_nat {α : Type*} (C : Multiset α) (c : ℕ) :
    (C.map fun _ ↦ c).sum = c * C.card := by
  rw [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_comm]

private lemma sum_filter_ite_eq_mul_filter_card {α : Type*} (C : Multiset α)
    (P : α → Prop) [DecidablePred P] (c : ℕ) :
    (C.map fun x ↦ if P x then c else 0).sum = c * (C.filter P).card := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons, ih]
    by_cases ha : P a
    · simp only [ha, ↓reduceIte, Multiset.card_add, Multiset.card_singleton]; ring
    · simp [ha]

lemma sum_coverCount_fin9_all {C : Multiset (Finset (Fin 9))}
    (hC : ∀ E ∈ C, E.card = 5) :
    ∑ S ∈ (Finset.univ : Finset (Fin 9)).powersetCard 4, coverCount C S = 5 * C.card := by
  let S4 := (Finset.univ : Finset (Fin 9)).powersetCard 4
  simp_rw [coverCount_def]
  rw [sum_filter_card_eq_sum_map]
  have hcon : C.map (fun E ↦ (S4.filter fun S ↦ S ⊆ E).card) = C.map (fun _ ↦ 5) := by
    refine Multiset.map_congr rfl fun E hE ↦ ?_
    have heq : S4.filter (fun S ↦ S ⊆ E) = E.powersetCard 4 := by
      ext S
      simp only [S4, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
    rw [heq, Finset.card_powersetCard, hC E hE]
    decide
  rw [hcon, sum_map_const_nat]

lemma sum_coverCount_fin9_mem {C : Multiset (Finset (Fin 9))}
    (hC : ∀ E ∈ C, E.card = 5) (v : Fin 9) :
    ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ v ∈ S),
        coverCount C S = 4 * (C.filter fun E ↦ v ∈ E).card := by
  let S4v := ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ v ∈ S)
  simp_rw [coverCount_def]
  rw [sum_filter_card_eq_sum_map]
  have hcon : C.map (fun E ↦ (S4v.filter fun S ↦ S ⊆ E).card) =
      (C.map fun E ↦ if v ∈ E then 4 else 0) := by
    refine Multiset.map_congr rfl fun E hE ↦ ?_
    by_cases hv : v ∈ E
    · simp only [hv, ↓reduceIte]
      have hbij : (S4v.filter fun S ↦ S ⊆ E).card = ((E.erase v).powersetCard 3).card := by
        refine Finset.card_bij (fun S _ ↦ S.erase v) ?_ ?_ ?_
        · intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hSS4v, hSE⟩
          rcases Finset.mem_filter.mp hSS4v with ⟨hSS4, hvS⟩
          refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase v hSE, ?_⟩
          rw [Finset.card_erase_of_mem hvS, (Finset.mem_powersetCard.mp hSS4).2]
        · intro S₁ hS₁ S₂ hS₂ heq
          have hv₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hS₁).1).2
          have hv₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hS₂).1).2
          calc S₁ = insert v (S₁.erase v) := (Finset.insert_erase hv₁).symm
            _ = insert v (S₂.erase v) := by rw [heq]
            _ = S₂ := Finset.insert_erase hv₂
        · intro R hR
          rcases Finset.mem_powersetCard.mp hR with ⟨hRE, hRc⟩
          have hvR : v ∉ R := fun h ↦ (Finset.mem_erase.mp (hRE h)).1 rfl
          refine ⟨insert v R, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self v R⟩,
            Finset.insert_subset_iff.mpr ⟨hv, hRE.trans (Finset.erase_subset v E)⟩⟩,
            Finset.erase_insert hvR⟩
          rw [Finset.card_insert_of_notMem hvR, hRc]
      rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hv, hC E hE]
      decide
    · simp only [hv, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S hS hSE
      exact hv (hSE (Finset.mem_filter.mp hS).2)
  rw [hcon, sum_filter_ite_eq_mul_filter_card]

lemma sum_coverCount_fin9_pair {C : Multiset (Finset (Fin 9))}
    (hC : ∀ E ∈ C, E.card = 5) {v w : Fin 9} (hvw : v ≠ w) :
    ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ v ∈ S ∧ w ∈ S),
        coverCount C S = 3 * (C.filter fun E ↦ v ∈ E ∧ w ∈ E).card := by
  let S4vw := ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ v ∈ S ∧ w ∈ S)
  simp_rw [coverCount_def]
  rw [sum_filter_card_eq_sum_map]
  have hcon : C.map (fun E ↦ (S4vw.filter fun S ↦ S ⊆ E).card) =
      (C.map fun E ↦ if v ∈ E ∧ w ∈ E then 3 else 0) := by
    refine Multiset.map_congr rfl fun E hE ↦ ?_
    by_cases hvwE : v ∈ E ∧ w ∈ E
    · simp only [hvwE]
      have hbij : (S4vw.filter fun S ↦ S ⊆ E).card =
          (((E.erase v).erase w).powersetCard 2).card := by
        refine Finset.card_bij (fun S _ ↦ (S.erase v).erase w) ?_ ?_ ?_
        · intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hSS4vw, hSE⟩
          rcases Finset.mem_filter.mp hSS4vw with ⟨hSS4, hvS, hwS⟩
          have hwSv : w ∈ S.erase v := Finset.mem_erase.mpr ⟨hvw.symm, hwS⟩
          refine Finset.mem_powersetCard.mpr
            ⟨Finset.erase_subset_erase w (Finset.erase_subset_erase v hSE), ?_⟩
          rw [Finset.card_erase_of_mem hwSv, Finset.card_erase_of_mem hvS,
            (Finset.mem_powersetCard.mp hSS4).2]
        · intro S₁ hS₁ S₂ hS₂ heq
          have hv₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hS₁).1).2.1
          have hw₁ := Finset.mem_erase.mpr ⟨hvw.symm,
            (Finset.mem_filter.mp (Finset.mem_filter.mp hS₁).1).2.2⟩
          have hv₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hS₂).1).2.1
          have hw₂ := Finset.mem_erase.mpr ⟨hvw.symm,
            (Finset.mem_filter.mp (Finset.mem_filter.mp hS₂).1).2.2⟩
          have h1 : S₁.erase v = S₂.erase v := by
            calc S₁.erase v = insert w ((S₁.erase v).erase w) := (Finset.insert_erase hw₁).symm
              _ = insert w ((S₂.erase v).erase w) := by rw [heq]
              _ = S₂.erase v := Finset.insert_erase hw₂
          calc S₁ = insert v (S₁.erase v) := (Finset.insert_erase hv₁).symm
            _ = insert v (S₂.erase v) := by rw [h1]
            _ = S₂ := Finset.insert_erase hv₂
        · intro R hR
          rcases Finset.mem_powersetCard.mp hR with ⟨hRE, hRc⟩
          have hvR : v ∉ R := fun h ↦
            (Finset.mem_erase.mp (Finset.erase_subset w (E.erase v) (hRE h))).1 rfl
          have hwR : w ∉ R := fun h ↦ (Finset.mem_erase.mp (hRE h)).1 rfl
          refine ⟨insert v (insert w R), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
              ⟨Finset.mem_insert_self v _, Finset.mem_insert_of_mem (Finset.mem_insert_self w _)⟩⟩,
            Finset.insert_subset_iff.mpr ⟨hvwE.1, Finset.insert_subset_iff.mpr ⟨hvwE.2,
              hRE.trans ((Finset.erase_subset w _).trans (Finset.erase_subset v E))⟩⟩⟩, ?_⟩
          · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hwR, hRc]
            simp [hvw, hvR]
          · rw [Finset.erase_insert, Finset.erase_insert hwR]
            simp [hvw, hvR]
      rw [hbij, Finset.card_powersetCard,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvw.symm, hvwE.2⟩),
        Finset.card_erase_of_mem hvwE.1, hC E hE]
      decide
    · simp only [hvwE, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S hS hSE
      exact hvwE ⟨hSE (Finset.mem_filter.mp hS).2.1, hSE (Finset.mem_filter.mp hS).2.2⟩
  rw [hcon, sum_filter_ite_eq_mul_filter_card]

/-! ### 2. Impossibility of Total Slack `8` -/

lemma slack_sum_8_false (u : Finset (Fin 9) → ℕ)
    (hu_le3 : ∀ S ∈ (Finset.univ : Finset (Fin 9)).powersetCard 4, u S ≤ 3)
    (h8 : ∑ S ∈ (Finset.univ : Finset (Fin 9)).powersetCard 4, u S = 8)
    (hsum_div4 : ∀ v : Fin 9,
      4 ∣ ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ v ∈ S), u S)
    (hsum_div3 : ∀ v w : Fin 9, v ≠ w →
      3 ∣ ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ v ∈ S ∧ w ∈ S),
        u S) :
    False := by
  let S4 : Finset (Finset (Fin 9)) := Finset.univ.powersetCard 4
  change ∀ S ∈ S4, u S ≤ 3 at hu_le3
  change ∑ S ∈ S4, u S = 8 at h8
  change ∀ v : Fin 9, 4 ∣ ∑ S ∈ S4.filter (fun S ↦ v ∈ S), u S at hsum_div4
  change ∀ v w : Fin 9, v ≠ w → 3 ∣ ∑ S ∈ S4.filter (fun S ↦ v ∈ S ∧ w ∈ S), u S at hsum_div3
  have hsum_deg_le : ∀ v : Fin 9, ∑ S ∈ S4.filter (fun S ↦ v ∈ S), u S ≤ ∑ S ∈ S4, u S :=
    fun v ↦ Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hdeg_le4 : ∀ v : Fin 9, ∑ S ∈ S4.filter (fun S ↦ v ∈ S), u S ≤ 4 := fun v ↦ by
    have hle8 : ∑ S ∈ S4.filter (fun S ↦ v ∈ S), u S ≤ 8 := (hsum_deg_le v).trans_eq h8
    rcases hsum_div4 v with ⟨k, hk⟩
    by_contra hgt4
    have hv8 : ∑ S ∈ S4.filter (fun S ↦ v ∈ S), u S = 8 := by omega
    have hzero_out : ∀ S ∈ S4, v ∉ S → u S = 0 := fun S hS hvS ↦ by
      by_contra huS
      have hns : S ∉ S4.filter (fun T ↦ v ∈ T) := fun h ↦ hvS (Finset.mem_filter.mp h).2
      have hsub : insert S (S4.filter (fun T ↦ v ∈ T)) ⊆ S4 :=
        Finset.insert_subset_iff.mpr ⟨hS, Finset.filter_subset _ _⟩
      have hle := Finset.sum_le_sum_of_subset hsub (f := u)
      rw [Finset.sum_insert hns] at hle
      omega
    have hw0 : ∀ w : Fin 9, w ≠ v → ∑ S ∈ S4.filter (fun S ↦ w ∈ S), u S = 0 := fun w hwv ↦ by
      have heq : ∑ S ∈ S4.filter (fun S ↦ w ∈ S), u S =
          ∑ S ∈ S4.filter (fun S ↦ v ∈ S ∧ w ∈ S), u S := by
        rw [← Finset.sum_filter_add_sum_filter_not (S4.filter (fun S ↦ w ∈ S)) (fun S ↦ v ∈ S)]
        have hz : ∑ S ∈ (S4.filter (fun S ↦ w ∈ S)).filter (fun S ↦ v ∉ S), u S = 0 :=
          Finset.sum_eq_zero fun S hS ↦
            hzero_out S (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
              (Finset.mem_filter.mp hS).2
        have hf : (S4.filter (fun S ↦ w ∈ S)).filter (fun S ↦ v ∈ S) =
            S4.filter (fun S ↦ v ∈ S ∧ w ∈ S) := by
          rw [Finset.filter_filter]; exact Finset.filter_congr fun S _ ↦ and_comm
        rw [hz, add_zero, hf]
      have hle_w : ∑ S ∈ S4.filter (fun S ↦ w ∈ S), u S ≤ 8 := (hsum_deg_le w).trans_eq h8
      rcases hsum_div4 w with ⟨kw, hkw⟩
      rcases hsum_div3 v w hwv.symm with ⟨kvw, hkvw⟩
      rw [heq] at hkw
      omega
    have hpos : ∃ S₀ ∈ S4, 0 < u S₀ := by
      by_contra hzero; push Not at hzero
      have hz : ∑ S ∈ S4, u S = 0 :=
        Finset.sum_eq_zero fun S hS ↦ Nat.eq_zero_of_le_zero (hzero S hS)
      omega
    rcases hpos with ⟨S₀, hS₀, hu₀⟩
    have hS₀c : S₀.card = 4 := (Finset.mem_powersetCard.mp hS₀).2
    have hne_sub : (S₀.erase v).Nonempty := Finset.card_pos.mp (by
      by_cases hv : v ∈ S₀
      · rw [Finset.card_erase_of_mem hv, hS₀c]; omega
      · rw [Finset.erase_eq_of_notMem hv, hS₀c]; omega)
    rcases hne_sub with ⟨w, hw⟩
    have hwv := (Finset.mem_erase.mp hw).1
    have hwS₀ := Finset.mem_of_mem_erase hw
    have hmem : S₀ ∈ S4.filter (fun S ↦ w ∈ S) := Finset.mem_filter.mpr ⟨hS₀, hwS₀⟩
    have hle := Finset.single_le_sum (f := u) (fun _ _ ↦ Nat.zero_le _) hmem
    have := hw0 w hwv
    omega
  have hdeg_eq04 : ∀ v : Fin 9,
      ∑ S ∈ S4.filter (fun S ↦ v ∈ S), u S = 0 ∨
        ∑ S ∈ S4.filter (fun S ↦ v ∈ S), u S = 4 := fun v ↦ by
    rcases hsum_div4 v with ⟨k, hk⟩
    have := hdeg_le4 v
    omega
  have hpos : ∃ S_init ∈ S4, 0 < u S_init := by
    by_contra hzero; push Not at hzero
    have hz : ∑ S ∈ S4, u S = 0 :=
      Finset.sum_eq_zero fun S hS ↦ Nat.eq_zero_of_le_zero (hzero S hS)
    omega
  rcases hpos with ⟨S_init, hS_init, hu_init⟩
  rcases Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hS_init).2]; omega) with ⟨v, hv⟩
  have hv4 : ∑ S ∈ S4.filter (fun S ↦ v ∈ S), u S = 4 := by
    have hge1 : 1 ≤ ∑ S ∈ S4.filter (fun S ↦ v ∈ S), u S :=
      (Nat.succ_le_of_lt hu_init).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨hS_init, hv⟩))
    rcases hdeg_eq04 v with h0 | h4 <;> omega
  let deg2v : Fin 9 → ℕ := fun w ↦ ∑ S ∈ S4.filter (fun S ↦ v ∈ S ∧ w ∈ S), u S
  have hdeg2v_le : ∀ w : Fin 9, deg2v w ≤ 4 := fun w ↦ by
    have hsub : S4.filter (fun S ↦ v ∈ S ∧ w ∈ S) ⊆ S4.filter (fun S ↦ v ∈ S) :=
      fun S hS ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2.1⟩
    exact (Finset.sum_le_sum_of_subset hsub).trans_eq hv4
  have hdeg2v_eq : ∀ w ∈ Finset.univ.erase v, deg2v w = 0 ∨ deg2v w = 3 := fun w hw ↦ by
    rcases hsum_div3 v w (Ne.symm (Finset.mem_erase.mp hw).1) with ⟨k, hk⟩
    have hle := hdeg2v_le w
    change deg2v w = 3 * k at hk
    omega
  let W := (Finset.univ.erase v).filter fun w ↦ deg2v w = 3
  have hsum_deg2v : ∑ w ∈ Finset.univ.erase v, deg2v w = 12 := by
    have hswap : ∀ S ∈ S4.filter (fun S ↦ v ∈ S),
        ((Finset.univ.erase v).filter fun w ↦ w ∈ S).card = 3 := fun S hS ↦ by
      have hfe : (Finset.univ.erase v).filter (fun w ↦ w ∈ S) = S.erase v := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      rw [hfe, Finset.card_erase_of_mem (Finset.mem_filter.mp hS).2,
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2]
    have hrew : ∀ w ∈ Finset.univ.erase v,
        deg2v w = ∑ S ∈ S4.filter (fun S ↦ v ∈ S), if w ∈ S then u S else 0 := fun w _ ↦ by
      dsimp [deg2v]
      have hf : (S4.filter (fun S ↦ v ∈ S)).filter (fun S ↦ w ∈ S) =
          S4.filter (fun S ↦ v ∈ S ∧ w ∈ S) := by rw [Finset.filter_filter]
      rw [← Finset.sum_filter, hf]
    calc ∑ w ∈ Finset.univ.erase v, deg2v w
        = ∑ w ∈ Finset.univ.erase v, ∑ S ∈ S4.filter (fun S ↦ v ∈ S),
            if w ∈ S then u S else 0 := Finset.sum_congr rfl hrew
      _ = ∑ S ∈ S4.filter (fun S ↦ v ∈ S),
            ∑ w ∈ Finset.univ.erase v, if w ∈ S then u S else 0 := Finset.sum_comm
      _ = ∑ S ∈ S4.filter (fun S ↦ v ∈ S), 3 * u S := by
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, hswap S hS, smul_eq_mul]
      _ = 3 * ∑ S ∈ S4.filter (fun S ↦ v ∈ S), u S := by rw [← Finset.mul_sum]
      _ = 12 := by rw [hv4]
  have hW_card : W.card = 4 := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase v) (fun w ↦ deg2v w = 3)]
      at hsum_deg2v
    have h1 : ∑ w ∈ W, deg2v w = 3 * W.card := by
      rw [Finset.sum_congr rfl fun w hw ↦ (Finset.mem_filter.mp hw).2]
      simp [W, Nat.mul_comm]
    have h0 : ∑ w ∈ (Finset.univ.erase v).filter (fun w ↦ deg2v w ≠ 3), deg2v w = 0 :=
      Finset.sum_eq_zero fun w hw ↦ by
        have hw' := Finset.mem_filter.mp hw
        rcases hdeg2v_eq w hw'.1 with h | h
        · exact h
        · exact False.elim (hw'.2 h)
    change ∑ w ∈ W, deg2v w +
        ∑ w ∈ (Finset.univ.erase v).filter (fun w ↦ deg2v w ≠ 3), deg2v w = 12 at hsum_deg2v
    omega
  have hW_out1 : ∀ w ∈ W, ∑ S ∈ S4.filter (fun S ↦ v ∉ S ∧ w ∈ S), u S = 1 := fun w hw ↦ by
    have hwdeg3 : deg2v w = 3 := (Finset.mem_filter.mp hw).2
    have hw4 : ∑ S ∈ S4.filter (fun S ↦ w ∈ S), u S = 4 := by
      have hge : 3 ≤ ∑ S ∈ S4.filter (fun S ↦ w ∈ S), u S := by
        have hsub : S4.filter (fun S ↦ v ∈ S ∧ w ∈ S) ⊆ S4.filter (fun S ↦ w ∈ S) :=
          fun S hS ↦ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2.2⟩
        exact hwdeg3 ▸ Finset.sum_le_sum_of_subset hsub
      rcases hdeg_eq04 w with h0 | h4 <;> omega
    rw [← Finset.sum_filter_add_sum_filter_not (S4.filter (fun S ↦ w ∈ S)) (fun S ↦ v ∈ S)]
      at hw4
    have hf1 : (S4.filter (fun S ↦ w ∈ S)).filter (fun S ↦ v ∈ S) =
        S4.filter (fun S ↦ v ∈ S ∧ w ∈ S) := by
      rw [Finset.filter_filter]; exact Finset.filter_congr fun S _ ↦ and_comm
    have hf2 : (S4.filter (fun S ↦ w ∈ S)).filter (fun S ↦ v ∉ S) =
        S4.filter (fun S ↦ v ∉ S ∧ w ∈ S) := by
      rw [Finset.filter_filter]; exact Finset.filter_congr fun S _ ↦ and_comm
    rw [hf1, hf2] at hw4
    dsimp [deg2v] at hwdeg3
    omega
  have hsum_out : ∑ S ∈ S4.filter (fun S ↦ v ∉ S), u S = 4 := by
    rw [← Finset.sum_filter_add_sum_filter_not S4 (fun S ↦ v ∈ S)] at h8
    omega
  have hex_out : ∃ S₀ ∈ S4.filter (fun S ↦ v ∉ S), 0 < u S₀ := by
    by_contra hzero; push Not at hzero
    have hz : ∑ S ∈ S4.filter (fun S ↦ v ∉ S), u S = 0 :=
      Finset.sum_eq_zero fun S hS ↦ Nat.eq_zero_of_le_zero (hzero S hS)
    omega
  rcases hex_out with ⟨S₀, hS₀, hu₀⟩
  have hS₀S4 := (Finset.mem_filter.mp hS₀).1
  have hvS₀ := (Finset.mem_filter.mp hS₀).2
  have hS₀c : S₀.card = 4 := (Finset.mem_powersetCard.mp hS₀S4).2
  by_cases hhit : ∃ w ∈ S₀, w ∈ W
  · rcases hhit with ⟨w₀, hw₀S₀, hw₀W⟩
    have hu₀_eq1 : u S₀ = 1 := by
      have hmem : S₀ ∈ S4.filter (fun S ↦ v ∉ S ∧ w₀ ∈ S) :=
        Finset.mem_filter.mpr ⟨hS₀S4, hvS₀, hw₀S₀⟩
      have hle := Finset.single_le_sum (f := u) (fun _ _ ↦ Nat.zero_le _) hmem
      have h1 := hW_out1 w₀ hw₀W
      omega
    have hS₀subW : S₀ ⊆ W := fun z hzS₀ ↦ by
      by_contra hznW
      have hz_ne_v : z ≠ v := fun h ↦ hvS₀ (h ▸ hzS₀)
      have hz_in_ev : z ∈ Finset.univ.erase v :=
        Finset.mem_erase.mpr ⟨hz_ne_v, Finset.mem_univ z⟩
      have hdeg2vz : deg2v z = 0 := by
        rcases hdeg2v_eq z hz_in_ev with h0 | h3
        · exact h0
        · exact False.elim (hznW (Finset.mem_filter.mpr ⟨hz_in_ev, h3⟩))
      have hwz : w₀ ≠ z := fun h ↦ hznW (h ▸ hw₀W)
      have heq_wz : ∑ S ∈ S4.filter (fun S ↦ w₀ ∈ S ∧ z ∈ S), u S =
          ∑ S ∈ S4.filter (fun S ↦ v ∉ S ∧ w₀ ∈ S ∧ z ∈ S), u S := by
        rw [← Finset.sum_filter_add_sum_filter_not (S4.filter (fun S ↦ w₀ ∈ S ∧ z ∈ S))
          (fun S ↦ v ∈ S)]
        have hz_in : ∑ S ∈ (S4.filter (fun S ↦ w₀ ∈ S ∧ z ∈ S)).filter (fun S ↦ v ∈ S), u S =
            0 := by
          have hsub : (S4.filter (fun S ↦ w₀ ∈ S ∧ z ∈ S)).filter (fun S ↦ v ∈ S) ⊆
              S4.filter (fun S ↦ v ∈ S ∧ z ∈ S) := fun S hS ↦
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1,
              (Finset.mem_filter.mp hS).2,
              (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2.2⟩
          have hle := Finset.sum_le_sum_of_subset hsub (f := u)
          dsimp [deg2v] at hdeg2vz
          omega
        have hf : (S4.filter (fun S ↦ w₀ ∈ S ∧ z ∈ S)).filter (fun S ↦ v ∉ S) =
            S4.filter (fun S ↦ v ∉ S ∧ w₀ ∈ S ∧ z ∈ S) := by
          rw [Finset.filter_filter]
          exact Finset.filter_congr fun S _ ↦ ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h3, h1, h2⟩,
            fun ⟨h3, h1, h2⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
        rw [hz_in, zero_add, hf]
      have hle1 : ∑ S ∈ S4.filter (fun S ↦ v ∉ S ∧ w₀ ∈ S ∧ z ∈ S), u S ≤ 1 := by
        have hsub : S4.filter (fun S ↦ v ∉ S ∧ w₀ ∈ S ∧ z ∈ S) ⊆
            S4.filter (fun S ↦ v ∉ S ∧ w₀ ∈ S) := fun S hS ↦
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).1,
            (Finset.mem_filter.mp hS).2.1, (Finset.mem_filter.mp hS).2.2.1⟩
        exact (Finset.sum_le_sum_of_subset hsub).trans_eq (hW_out1 w₀ hw₀W)
      have hmem_wz : S₀ ∈ S4.filter (fun S ↦ v ∉ S ∧ w₀ ∈ S ∧ z ∈ S) :=
        Finset.mem_filter.mpr ⟨hS₀S4, hvS₀, hw₀S₀, hzS₀⟩
      have hge1 : 1 ≤ ∑ S ∈ S4.filter (fun S ↦ v ∉ S ∧ w₀ ∈ S ∧ z ∈ S), u S :=
        hu₀_eq1 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem_wz
      rcases hsum_div3 w₀ z hwz with ⟨k, hk⟩
      omega
    have hS₀eqW : S₀ = W := Finset.eq_of_subset_of_card_le hS₀subW (by rw [hS₀c, hW_card])
    have hrem_sum : ∑ S ∈ (S4.filter (fun S ↦ v ∉ S)).erase S₀, u S = 3 := by
      have := Finset.add_sum_erase (S4.filter (fun S ↦ v ∉ S)) u hS₀
      omega
    have hex_S₁ : ∃ S₁ ∈ (S4.filter (fun S ↦ v ∉ S)).erase S₀, 0 < u S₁ := by
      by_contra hzero; push Not at hzero
      have hz : ∑ S ∈ (S4.filter (fun S ↦ v ∉ S)).erase S₀, u S = 0 :=
        Finset.sum_eq_zero fun S hS ↦ Nat.eq_zero_of_le_zero (hzero S hS)
      omega
    rcases hex_S₁ with ⟨S₁, hS₁, hu₁⟩
    have hS₁ne : S₁ ≠ S₀ := (Finset.mem_erase.mp hS₁).1
    have hS₁out := Finset.mem_of_mem_erase hS₁
    have hS₁S4 := (Finset.mem_filter.mp hS₁out).1
    have hvS₁ := (Finset.mem_filter.mp hS₁out).2
    have hS₁c : S₁.card = 4 := (Finset.mem_powersetCard.mp hS₁S4).2
    have hdisjW : Disjoint S₁ W := by
      rw [Finset.disjoint_left]
      intro w hwS₁ hwW
      have hwS₀ : w ∈ S₀ := hS₀eqW ▸ hwW
      have hsub : {S₀, S₁} ⊆ S4.filter (fun S ↦ v ∉ S ∧ w ∈ S) := fun S hS ↦ by
        rcases Finset.mem_insert.mp hS with rfl | hS
        · exact Finset.mem_filter.mpr ⟨hS₀S4, hvS₀, hwS₀⟩
        · rw [Finset.mem_singleton.mp hS]
          exact Finset.mem_filter.mpr ⟨hS₁S4, hvS₁, hwS₁⟩
      have hle := Finset.sum_le_sum_of_subset hsub (f := u)
      rw [Finset.sum_pair hS₁ne.symm, hW_out1 w hwW] at hle
      omega
    rcases Finset.card_pos.mp (by rw [hS₁c]; omega) with ⟨x, hxS₁⟩
    have hxW : x ∉ W := Finset.disjoint_left.mp hdisjW hxS₁
    have hxS₀ : x ∉ S₀ := hS₀eqW ▸ hxW
    have hx_ne_v : x ≠ v := fun h ↦ hvS₁ (h ▸ hxS₁)
    have hx_ev : x ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hx_ne_v, Finset.mem_univ x⟩
    have hdeg2vx : deg2v x = 0 := by
      rcases hdeg2v_eq x hx_ev with h0 | h3
      · exact h0
      · exact False.elim (hxW (Finset.mem_filter.mpr ⟨hx_ev, h3⟩))
    have hx_le3 : ∑ S ∈ S4.filter (fun S ↦ x ∈ S), u S ≤ 3 := by
      rw [← Finset.sum_filter_add_sum_filter_not (S4.filter (fun S ↦ x ∈ S)) (fun S ↦ v ∈ S)]
      have hf1 : (S4.filter (fun S ↦ x ∈ S)).filter (fun S ↦ v ∈ S) =
          S4.filter (fun S ↦ v ∈ S ∧ x ∈ S) := by
        rw [Finset.filter_filter]; exact Finset.filter_congr fun S _ ↦ and_comm
      have hf2 : (S4.filter (fun S ↦ x ∈ S)).filter (fun S ↦ v ∉ S) ⊆
          (S4.filter (fun S ↦ v ∉ S)).erase S₀ := fun S hS ↦ by
        have hxS := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
        have hSS4 := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
        have hvS := (Finset.mem_filter.mp hS).2
        exact Finset.mem_erase.mpr ⟨fun heq ↦ hxS₀ (heq ▸ hxS),
          Finset.mem_filter.mpr ⟨hSS4, hvS⟩⟩
      rw [hf1]
      have hle := Finset.sum_le_sum_of_subset hf2 (f := u)
      dsimp [deg2v] at hdeg2vx
      omega
    have hx_ge1 : 1 ≤ ∑ S ∈ S4.filter (fun S ↦ x ∈ S), u S :=
      (Nat.succ_le_of_lt hu₁).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨hS₁S4, hxS₁⟩))
    rcases hsum_div4 x with ⟨k, hk⟩
    omega
  · push Not at hhit
    have hall_out : ∀ x ∈ S₀, ∑ S ∈ S4.filter (fun S ↦ v ∉ S ∧ x ∈ S), u S = 4 := fun x hx ↦ by
      have hxnW := hhit x hx
      have hx_ne_v : x ≠ v := fun h ↦ hvS₀ (h ▸ hx)
      have hx_ev : x ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hx_ne_v, Finset.mem_univ x⟩
      have hdeg2vx : deg2v x = 0 := by
        rcases hdeg2v_eq x hx_ev with h0 | h3
        · exact h0
        · exact False.elim (hxnW (Finset.mem_filter.mpr ⟨hx_ev, h3⟩))
      have hx_ge1 : 1 ≤ ∑ S ∈ S4.filter (fun S ↦ x ∈ S), u S :=
        (Nat.succ_le_of_lt hu₀).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨hS₀S4, hx⟩))
      have hx4 : ∑ S ∈ S4.filter (fun S ↦ x ∈ S), u S = 4 := by
        rcases hdeg_eq04 x with h0 | h4 <;> omega
      rw [← Finset.sum_filter_add_sum_filter_not (S4.filter (fun S ↦ x ∈ S)) (fun S ↦ v ∈ S)]
        at hx4
      have hf1 : (S4.filter (fun S ↦ x ∈ S)).filter (fun S ↦ v ∈ S) =
          S4.filter (fun S ↦ v ∈ S ∧ x ∈ S) := by
        rw [Finset.filter_filter]; exact Finset.filter_congr fun S _ ↦ and_comm
      have hf2 : (S4.filter (fun S ↦ x ∈ S)).filter (fun S ↦ v ∉ S) =
          S4.filter (fun S ↦ v ∉ S ∧ x ∈ S) := by
        rw [Finset.filter_filter]; exact Finset.filter_congr fun S _ ↦ and_comm
      rw [hf1, hf2] at hx4
      dsimp [deg2v] at hdeg2vx
      omega
    have hall_eq_S₀ : ∀ S ∈ S4.filter (fun S ↦ v ∉ S), u S > 0 → S = S₀ := fun S hS huS ↦ by
      have hSS4 := (Finset.mem_filter.mp hS).1
      have hS₀subS : S₀ ⊆ S := fun x hx ↦ by
        by_contra hxnS
        have hsub : insert S (S4.filter (fun T ↦ v ∉ T ∧ x ∈ T)) ⊆ S4.filter (fun T ↦ v ∉ T) :=
          Finset.insert_subset_iff.mpr ⟨hS, fun T hT ↦ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hT).1, (Finset.mem_filter.mp hT).2.1⟩⟩
        have hns : S ∉ S4.filter (fun T ↦ v ∉ T ∧ x ∈ T) := fun h ↦
          hxnS (Finset.mem_filter.mp h).2.2
        have hle := Finset.sum_le_sum_of_subset hsub (f := u)
        rw [Finset.sum_insert hns, hall_out x hx] at hle
        omega
      exact (Finset.eq_of_subset_of_card_le hS₀subS
        (by rw [hS₀c, (Finset.mem_powersetCard.mp hSS4).2])).symm
    have hsum_eq_uS₀ : ∑ S ∈ S4.filter (fun S ↦ v ∉ S), u S = u S₀ := by
      rw [← Finset.add_sum_erase (S4.filter (fun S ↦ v ∉ S)) u hS₀]
      have hz_rest : ∑ S ∈ (S4.filter (fun S ↦ v ∉ S)).erase S₀, u S = 0 :=
        Finset.sum_eq_zero fun S hS ↦ by
          by_contra hne
          have := hall_eq_S₀ S (Finset.mem_of_mem_erase hS) (Nat.pos_of_ne_zero hne)
          exact (Finset.mem_erase.mp hS).1 this
      omega
    have := hu_le3 S₀ hS₀S4
    omega

/-! ### 3. Star and Neighborhood Helpers for Total Slack `13` -/

lemma slack13_sum_deg2 (u : Finset (Fin 9) → ℕ) (v : Fin 9) :
    ∑ w ∈ Finset.univ.erase v,
        ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter
          (fun S ↦ v ∈ S ∧ w ∈ S), u S =
      3 * ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter
        (fun S ↦ v ∈ S), u S := by
  let S4 : Finset (Finset (Fin 9)) := Finset.univ.powersetCard 4
  change ∑ w ∈ Finset.univ.erase v, ∑ S ∈ S4.filter (fun S ↦ v ∈ S ∧ w ∈ S), u S =
    3 * ∑ S ∈ S4.filter (fun S ↦ v ∈ S), u S
  have hswap : ∀ S ∈ S4.filter (fun S ↦ v ∈ S),
      ((Finset.univ.erase v).filter fun w ↦ w ∈ S).card = 3 := fun S hS ↦ by
    have hfe : (Finset.univ.erase v).filter (fun w ↦ w ∈ S) = S.erase v := by
      ext w; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    rw [hfe, Finset.card_erase_of_mem (Finset.mem_filter.mp hS).2,
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2]
  have hrew : ∀ w ∈ Finset.univ.erase v,
      ∑ S ∈ S4.filter (fun S ↦ v ∈ S ∧ w ∈ S), u S =
        ∑ S ∈ S4.filter (fun S ↦ v ∈ S), if w ∈ S then u S else 0 := fun w _ ↦ by
    have hf : (S4.filter (fun S ↦ v ∈ S)).filter (fun S ↦ w ∈ S) =
        S4.filter (fun S ↦ v ∈ S ∧ w ∈ S) := by rw [Finset.filter_filter]
    rw [← Finset.sum_filter, hf]
  calc ∑ w ∈ Finset.univ.erase v, ∑ S ∈ S4.filter (fun S ↦ v ∈ S ∧ w ∈ S), u S
      = ∑ w ∈ Finset.univ.erase v, ∑ S ∈ S4.filter (fun S ↦ v ∈ S),
          if w ∈ S then u S else 0 := Finset.sum_congr rfl hrew
    _ = ∑ S ∈ S4.filter (fun S ↦ v ∈ S),
          ∑ w ∈ Finset.univ.erase v, if w ∈ S then u S else 0 := Finset.sum_comm
    _ = ∑ S ∈ S4.filter (fun S ↦ v ∈ S), 3 * u S := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, hswap S hS, smul_eq_mul]
    _ = 3 * ∑ S ∈ S4.filter (fun S ↦ v ∈ S), u S := by rw [← Finset.mul_sum]

lemma slack13_W_props (u : Finset (Fin 9) → ℕ)
    (hsum_div3 : ∀ v w : Fin 9, v ≠ w →
      3 ∣ ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ v ∈ S ∧ w ∈ S),
        u S)
    {v : Fin 9}
    (hv4 : ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ v ∈ S),
      u S = 4) :
    let S4 := (Finset.univ : Finset (Fin 9)).powersetCard 4
    let W := (Finset.univ.erase v).filter fun w ↦
      ∑ S ∈ S4.filter (fun S ↦ v ∈ S ∧ w ∈ S), u S = 3
    W.card = 4 ∧ v ∉ W ∧
      (∀ S ∈ S4, v ∈ S → 0 < u S → S ⊆ insert v W) ∧
      (∀ w ∈ W, u ((insert v W).erase w) = 1) := by
  intro S4 W
  let deg2v : Fin 9 → ℕ := fun w ↦ ∑ S ∈ S4.filter (fun S ↦ v ∈ S ∧ w ∈ S), u S
  have hdeg2v_le : ∀ w : Fin 9, deg2v w ≤ 4 := fun w ↦ by
    have hsub : S4.filter (fun S ↦ v ∈ S ∧ w ∈ S) ⊆ S4.filter (fun S ↦ v ∈ S) :=
      fun S hS ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2.1⟩
    exact (Finset.sum_le_sum_of_subset hsub).trans_eq hv4
  have hdeg2v_eq : ∀ w ∈ Finset.univ.erase v, deg2v w = 0 ∨ deg2v w = 3 := fun w hw ↦ by
    rcases hsum_div3 v w (Ne.symm (Finset.mem_erase.mp hw).1) with ⟨k, hk⟩
    have hle := hdeg2v_le w
    change deg2v w = 3 * k at hk
    omega
  have hsum_v : ∑ w ∈ Finset.univ.erase v, deg2v w = 12 := by
    change ∑ w ∈ Finset.univ.erase v,
        ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter
          (fun S ↦ v ∈ S ∧ w ∈ S), u S = 12
    rw [slack13_sum_deg2 u v, hv4]
  have hW_card : W.card = 4 := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase v) (fun w ↦ deg2v w = 3)]
      at hsum_v
    have h1 : ∑ w ∈ W, deg2v w = 3 * W.card := by
      rw [Finset.sum_congr rfl fun w hw ↦ (Finset.mem_filter.mp hw).2]
      simp [W, Nat.mul_comm]
    have h0 : ∑ w ∈ (Finset.univ.erase v).filter (fun w ↦ deg2v w ≠ 3), deg2v w = 0 :=
      Finset.sum_eq_zero fun w hw ↦ by
        have hw' := Finset.mem_filter.mp hw
        rcases hdeg2v_eq w hw'.1 with h | h
        · exact h
        · exact False.elim (hw'.2 h)
    change ∑ w ∈ W, deg2v w +
        ∑ w ∈ (Finset.univ.erase v).filter (fun w ↦ deg2v w ≠ 3), deg2v w = 12 at hsum_v
    omega
  have hv_nW : v ∉ W := fun hvW ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp hvW).1).1 rfl
  have hsub_star : ∀ S ∈ S4, v ∈ S → 0 < u S → S ⊆ insert v W := by
    intro S hSS4 hvS huS z hzS
    by_cases hzv : z = v
    · exact hzv ▸ Finset.mem_insert_self v W
    · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ z⟩, ?_⟩)
      have hmem : S ∈ S4.filter (fun T ↦ v ∈ T ∧ z ∈ T) :=
        Finset.mem_filter.mpr ⟨hSS4, hvS, hzS⟩
      have hge : 1 ≤ deg2v z :=
        (Nat.succ_le_of_lt huS).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)
      rcases hdeg2v_eq z (Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ z⟩) with h0 | h3
      · omega
      · exact h3
  have hu_erase : ∀ w ∈ W, u ((insert v W).erase w) = 1 := by
    intro w hwW
    have hwdeg3 : deg2v w = 3 := (Finset.mem_filter.mp hwW).2
    have hwv : w ≠ v := (Finset.mem_erase.mp (Finset.mem_filter.mp hwW).1).1
    have hrem1 : ∑ S ∈ S4.filter (fun S ↦ v ∈ S ∧ w ∉ S), u S = 1 := by
      have hsp := Finset.sum_filter_add_sum_filter_not (S4.filter (fun S ↦ v ∈ S))
        (fun S ↦ w ∈ S) (f := u)
      have hf1 : (S4.filter (fun S ↦ v ∈ S)).filter (fun S ↦ w ∈ S) =
          S4.filter (fun S ↦ v ∈ S ∧ w ∈ S) := by rw [Finset.filter_filter]
      have hf2 : (S4.filter (fun S ↦ v ∈ S)).filter (fun S ↦ w ∉ S) =
          S4.filter (fun S ↦ v ∈ S ∧ w ∉ S) := by rw [Finset.filter_filter]
      rw [hf1, hf2] at hsp
      dsimp only [S4] at hsp
      dsimp only [deg2v, S4] at hwdeg3
      rw [hwdeg3, hv4] at hsp
      dsimp only [S4]
      omega
    let Ew := (insert v W).erase w
    have hEwS4 : Ew ∈ S4 := by
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      have hwQ : w ∈ insert v W := Finset.mem_insert_of_mem hwW
      rw [Finset.card_erase_of_mem hwQ, Finset.card_insert_of_notMem hv_nW, hW_card]
    have hEw_mem : Ew ∈ S4.filter (fun S ↦ v ∈ S ∧ w ∉ S) :=
      Finset.mem_filter.mpr ⟨hEwS4, Finset.mem_erase.mpr ⟨hwv.symm, Finset.mem_insert_self v _⟩,
        Finset.notMem_erase w _⟩
    have hrest0 : ∑ S ∈ (S4.filter (fun S ↦ v ∈ S ∧ w ∉ S)).erase Ew, u S = 0 := by
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      by_contra huS
      have hne : S ≠ Ew := (Finset.mem_erase.mp hS).1
      have hSf := Finset.mem_of_mem_erase hS
      have hSS4 := (Finset.mem_filter.mp hSf).1
      have hvS := (Finset.mem_filter.mp hSf).2.1
      have hwS := (Finset.mem_filter.mp hSf).2.2
      have hSsubQ := hsub_star S hSS4 hvS (Nat.pos_of_ne_zero huS)
      have hSsubEw : S ⊆ Ew := fun z hz ↦ Finset.mem_erase.mpr
        ⟨fun hzw ↦ hwS (hzw ▸ hz), hSsubQ hz⟩
      have hEw_card : Ew.card = 4 := (Finset.mem_powersetCard.mp hEwS4).2
      have hSeq : S = Ew := Finset.eq_of_subset_of_card_le hSsubEw
        (by rw [(Finset.mem_powersetCard.mp hSS4).2, hEw_card])
      exact hne hSeq
    have hadd := Finset.add_sum_erase (S4.filter (fun S ↦ v ∈ S ∧ w ∉ S)) u hEw_mem
    rw [hrest0, add_zero] at hadd
    exact hadd.trans hrem1
  exact ⟨hW_card, hv_nW, hsub_star, hu_erase⟩

lemma slack13_huW_zero (u : Finset (Fin 9) → ℕ)
    (hu_le3 : ∀ S ∈ (Finset.univ : Finset (Fin 9)).powersetCard 4, u S ≤ 3)
    (h13 : ∑ S ∈ (Finset.univ : Finset (Fin 9)).powersetCard 4, u S = 13)
    (hsum_div4 : ∀ v : Fin 9,
      4 ∣ ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ v ∈ S), u S)
    (hsum_div3 : ∀ v w : Fin 9, v ≠ w →
      3 ∣ ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ v ∈ S ∧ w ∈ S),
        u S)
    {v : Fin 9}
    (hv4 : ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ v ∈ S),
      u S = 4) :
    u ((Finset.univ.erase v).filter fun w ↦
      ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ v ∈ S ∧ w ∈ S),
        u S = 3) = 0 := by
  let S4 : Finset (Finset (Fin 9)) := Finset.univ.powersetCard 4
  let W := (Finset.univ.erase v).filter fun w ↦
    ∑ S ∈ S4.filter (fun S ↦ v ∈ S ∧ w ∈ S), u S = 3
  change u W = 0
  by_contra huW_ne
  rcases slack13_W_props u hsum_div3 hv4 with ⟨hW_card, hv_nW, _, hu_erase⟩
  let Q := insert v W
  have hQcard : Q.card = 5 := by rw [Finset.card_insert_of_notMem hv_nW, hW_card]
  let u' : Finset (Fin 9) → ℕ := fun S ↦ if S ⊆ Q then u S - 1 else u S
  have hu_ge1_Q : ∀ S ∈ Q.powersetCard 4, 1 ≤ u S := fun S hS ↦ by
    rcases Finset.mem_powersetCard.mp hS with ⟨hSQ, hSc⟩
    by_cases hvS : v ∈ S
    · have hex_miss : ∃ w ∈ W, w ∉ S := by
        by_contra hnone; push Not at hnone
        have hQsubS : Q ⊆ S := Finset.insert_subset_iff.mpr ⟨hvS, hnone⟩
        have := Finset.card_le_card hQsubS
        omega
      rcases hex_miss with ⟨w, hwW, hwS⟩
      have hSsubEw : S ⊆ Q.erase w := fun z hz ↦
        Finset.mem_erase.mpr ⟨fun hzw ↦ hwS (hzw ▸ hz), hSQ hz⟩
      have hEwc : (Q.erase w).card = 4 := by
        rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hwW), hQcard]
      have hSeq : S = Q.erase w := Finset.eq_of_subset_of_card_le hSsubEw (by omega)
      rw [hSeq, hu_erase w hwW]
    · have hSsubW : S ⊆ W := fun z hz ↦ by
        rcases Finset.mem_insert.mp (hSQ hz) with rfl | hzW
        · exact False.elim (hvS hz)
        · exact hzW
      have hSeqW : S = W := Finset.eq_of_subset_of_card_le hSsubW (by rw [hW_card, hSc])
      rw [hSeqW]; exact Nat.pos_of_ne_zero huW_ne
  have hQ4_eq : S4.filter (fun S ↦ S ⊆ Q) = Q.powersetCard 4 := by
    ext S; simp only [S4, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
  have hQ4_card : (Q.powersetCard 4).card = 5 := by
    rw [Finset.card_powersetCard, hQcard]; decide
  have hu'_le3 : ∀ S ∈ S4, u' S ≤ 3 := fun S hS ↦ by
    have h3 := hu_le3 S hS
    dsimp [u']; split_ifs <;> omega
  have h8' : ∑ S ∈ S4, u' S = 8 := by
    have hstep : ∑ S ∈ S4, (u' S + if S ⊆ Q then 1 else 0) = ∑ S ∈ S4, u S := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      by_cases hSQ : S ⊆ Q
      · have h1 := hu_ge1_Q S (hQ4_eq ▸ Finset.mem_filter.mpr ⟨hS, hSQ⟩)
        dsimp [u']; simp only [hSQ, ↓reduceIte]; omega
      · dsimp [u']; simp only [hSQ, ↓reduceIte, Nat.add_zero]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
      mul_one, hQ4_eq, hQ4_card] at hstep
    dsimp only [S4] at hstep
    rw [h13] at hstep
    dsimp only [S4]
    omega
  have hdiv4' : ∀ x : Fin 9, 4 ∣ ∑ S ∈ S4.filter (fun S ↦ x ∈ S), u' S := fun x ↦ by
    have hstep : ∑ S ∈ S4.filter (fun S ↦ x ∈ S), (u' S + if S ⊆ Q then 1 else 0) =
        ∑ S ∈ S4.filter (fun S ↦ x ∈ S), u S := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hSS4 := (Finset.mem_filter.mp hS).1
      by_cases hSQ : S ⊆ Q
      · have h1 := hu_ge1_Q S (hQ4_eq ▸ Finset.mem_filter.mpr ⟨hSS4, hSQ⟩)
        dsimp [u']; simp only [hSQ, ↓reduceIte]; omega
      · dsimp [u']; simp only [hSQ, ↓reduceIte, Nat.add_zero]
    rw [Finset.sum_add_distrib] at hstep
    have hcnt : ∑ S ∈ S4.filter (fun S ↦ x ∈ S), (if S ⊆ Q then 1 else 0) =
        if x ∈ Q then 4 else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      by_cases hxQ : x ∈ Q
      · simp only [hxQ, ↓reduceIte]
        have hf : (S4.filter (fun S ↦ x ∈ S)).filter (fun S ↦ S ⊆ Q) =
            (Q.powersetCard 4).filter (fun S ↦ x ∈ S) := by
          ext S
          simp only [S4, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
          exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h3, h1⟩, h2⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h2, h3⟩, h1⟩⟩
        rw [hf]
        have hbij : ((Q.powersetCard 4).filter (fun S ↦ x ∈ S)).card =
            ((Q.erase x).powersetCard 3).card := by
          refine Finset.card_bij (fun S _ ↦ S.erase x) ?_ ?_ ?_
          · intro S hS
            rcases Finset.mem_filter.mp hS with ⟨hSQ4, hxS⟩
            rcases Finset.mem_powersetCard.mp hSQ4 with ⟨hSQ, hSc⟩
            exact Finset.mem_powersetCard.mpr
              ⟨Finset.erase_subset_erase x hSQ, by rw [Finset.card_erase_of_mem hxS, hSc]⟩
          · intro S₁ hS₁ S₂ hS₂ heq
            have hx₁ := (Finset.mem_filter.mp hS₁).2
            have hx₂ := (Finset.mem_filter.mp hS₂).2
            calc S₁ = insert x (S₁.erase x) := (Finset.insert_erase hx₁).symm
              _ = insert x (S₂.erase x) := by rw [heq]
              _ = S₂ := Finset.insert_erase hx₂
          · intro R hR
            rcases Finset.mem_powersetCard.mp hR with ⟨hRQ, hRc⟩
            have hxR : x ∉ R := fun h ↦ (Finset.mem_erase.mp (hRQ h)).1 rfl
            exact ⟨insert x R, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
              ⟨Finset.insert_subset_iff.mpr ⟨hxQ, hRQ.trans (Finset.erase_subset x Q)⟩,
                by rw [Finset.card_insert_of_notMem hxR, hRc]⟩, Finset.mem_insert_self x R⟩,
              Finset.erase_insert hxR⟩
        rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hxQ, hQcard]
        decide
      · simp only [hxQ, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro S hS hSQ
        exact hxQ (hSQ (Finset.mem_filter.mp hS).2)
    rw [hcnt] at hstep
    rcases hsum_div4 x with ⟨k, hk⟩
    dsimp only [S4] at hstep
    rw [hk] at hstep
    by_cases hxQ : x ∈ Q
    · simp only [hxQ, ↓reduceIte] at hstep
      exact ⟨k - 1, by dsimp only [S4]; omega⟩
    · simp only [hxQ, ↓reduceIte] at hstep
      exact ⟨k, by dsimp only [S4]; omega⟩
  have hdiv3' : ∀ x y : Fin 9, x ≠ y →
      3 ∣ ∑ S ∈ S4.filter (fun S ↦ x ∈ S ∧ y ∈ S), u' S := fun x y hxy ↦ by
    have hstep : ∑ S ∈ S4.filter (fun S ↦ x ∈ S ∧ y ∈ S), (u' S + if S ⊆ Q then 1 else 0) =
        ∑ S ∈ S4.filter (fun S ↦ x ∈ S ∧ y ∈ S), u S := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hSS4 := (Finset.mem_filter.mp hS).1
      by_cases hSQ : S ⊆ Q
      · have h1 := hu_ge1_Q S (hQ4_eq ▸ Finset.mem_filter.mpr ⟨hSS4, hSQ⟩)
        dsimp [u']; simp only [hSQ, ↓reduceIte]; omega
      · dsimp [u']; simp only [hSQ, ↓reduceIte, Nat.add_zero]
    rw [Finset.sum_add_distrib] at hstep
    have hcnt : ∑ S ∈ S4.filter (fun S ↦ x ∈ S ∧ y ∈ S), (if S ⊆ Q then 1 else 0) =
        if x ∈ Q ∧ y ∈ Q then 3 else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      by_cases hxyQ : x ∈ Q ∧ y ∈ Q
      · simp only [hxyQ, and_self, ↓reduceIte]
        have hf : (S4.filter (fun S ↦ x ∈ S ∧ y ∈ S)).filter (fun S ↦ S ⊆ Q) =
            (Q.powersetCard 4).filter (fun S ↦ x ∈ S ∧ y ∈ S) := by
          ext S
          simp only [S4, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
          exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h3, h1⟩, h2⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h2, h3⟩, h1⟩⟩
        rw [hf]
        have hbij : ((Q.powersetCard 4).filter (fun S ↦ x ∈ S ∧ y ∈ S)).card =
            (((Q.erase x).erase y).powersetCard 2).card := by
          refine Finset.card_bij (fun S _ ↦ (S.erase x).erase y) ?_ ?_ ?_
          · intro S hS
            rcases Finset.mem_filter.mp hS with ⟨hSQ4, hxS, hyS⟩
            rcases Finset.mem_powersetCard.mp hSQ4 with ⟨hSQ, hSc⟩
            have hySx : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyS⟩
            refine Finset.mem_powersetCard.mpr
              ⟨Finset.erase_subset_erase y (Finset.erase_subset_erase x hSQ), ?_⟩
            rw [Finset.card_erase_of_mem hySx, Finset.card_erase_of_mem hxS, hSc]
          · intro S₁ hS₁ S₂ hS₂ heq
            have hx₁ := (Finset.mem_filter.mp hS₁).2.1
            have hy₁ := Finset.mem_erase.mpr ⟨hxy.symm, (Finset.mem_filter.mp hS₁).2.2⟩
            have hx₂ := (Finset.mem_filter.mp hS₂).2.1
            have hy₂ := Finset.mem_erase.mpr ⟨hxy.symm, (Finset.mem_filter.mp hS₂).2.2⟩
            have h1 : S₁.erase x = S₂.erase x := by
              calc S₁.erase x = insert y ((S₁.erase x).erase y) :=
                    (Finset.insert_erase hy₁).symm
                _ = insert y ((S₂.erase x).erase y) := by rw [heq]
                _ = S₂.erase x := Finset.insert_erase hy₂
            calc S₁ = insert x (S₁.erase x) := (Finset.insert_erase hx₁).symm
              _ = insert x (S₂.erase x) := by rw [h1]
              _ = S₂ := Finset.insert_erase hx₂
          · intro R hR
            rcases Finset.mem_powersetCard.mp hR with ⟨hRQ, hRc⟩
            have hxR : x ∉ R := fun h ↦
              (Finset.mem_erase.mp (Finset.erase_subset y (Q.erase x) (hRQ h))).1 rfl
            have hyR : y ∉ R := fun h ↦ (Finset.mem_erase.mp (hRQ h)).1 rfl
            refine ⟨insert x (insert y R), Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
              ⟨Finset.insert_subset_iff.mpr ⟨hxyQ.1, Finset.insert_subset_iff.mpr ⟨hxyQ.2,
                hRQ.trans ((Finset.erase_subset y _).trans (Finset.erase_subset x Q))⟩⟩, ?_⟩,
              ⟨Finset.mem_insert_self x _,
                Finset.mem_insert_of_mem (Finset.mem_insert_self y _)⟩⟩, ?_⟩
            · rw [Finset.card_insert_of_notMem (by simp [hxy, hxR]),
                Finset.card_insert_of_notMem hyR, hRc]
            · rw [Finset.erase_insert (by simp [hxy, hxR]), Finset.erase_insert hyR]
        rw [hbij, Finset.card_powersetCard,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hxyQ.2⟩),
          Finset.card_erase_of_mem hxyQ.1, hQcard]
        decide
      · simp only [hxyQ, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro S hS hSQ
        exact hxyQ ⟨hSQ (Finset.mem_filter.mp hS).2.1, hSQ (Finset.mem_filter.mp hS).2.2⟩
    rw [hcnt] at hstep
    rcases hsum_div3 x y hxy with ⟨k, hk⟩
    dsimp only [S4] at hstep
    rw [hk] at hstep
    by_cases hxyQ : x ∈ Q ∧ y ∈ Q
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hxyQ))] at hstep
      exact ⟨k - 1, by dsimp only [S4]; omega⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hxyQ h))] at hstep
      exact ⟨k, by dsimp only [S4]; omega⟩
  exact slack_sum_8_false u' hu'_le3 h8' hdiv4' hdiv3'

lemma slack13_hW_ge2 (u : Finset (Fin 9) → ℕ)
    (hu_le3 : ∀ S ∈ (Finset.univ : Finset (Fin 9)).powersetCard 4, u S ≤ 3)
    (h13 : ∑ S ∈ (Finset.univ : Finset (Fin 9)).powersetCard 4, u S = 13)
    (hsum_div4 : ∀ v : Fin 9,
      4 ∣ ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ v ∈ S), u S)
    (hsum_div3 : ∀ v w : Fin 9, v ≠ w →
      3 ∣ ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ v ∈ S ∧ w ∈ S),
        u S)
    {v : Fin 9}
    (hv4 : ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ v ∈ S),
      u S = 4) :
    ∀ w ∈ (Finset.univ.erase v).filter (fun w ↦
      ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ v ∈ S ∧ w ∈ S),
        u S = 3),
      8 ≤ ∑ S ∈ ((Finset.univ : Finset (Fin 9)).powersetCard 4).filter (fun S ↦ w ∈ S), u S := by
  let S4 : Finset (Finset (Fin 9)) := Finset.univ.powersetCard 4
  let W := (Finset.univ.erase v).filter fun w ↦
    ∑ S ∈ S4.filter (fun S ↦ v ∈ S ∧ w ∈ S), u S = 3
  intro w hwW
  rcases slack13_W_props u hsum_div3 hv4 with ⟨hW_card, hv_nW, _, hu_erase⟩
  have huW0 : u W = 0 := slack13_huW_zero u hu_le3 h13 hsum_div4 hsum_div3 hv4
  have hwdeg3 : ∑ S ∈ S4.filter (fun S ↦ v ∈ S ∧ w ∈ S), u S = 3 :=
    (Finset.mem_filter.mp hwW).2
  have hge3 : 3 ≤ ∑ S ∈ S4.filter (fun S ↦ w ∈ S), u S := by
    have hsub : S4.filter (fun S ↦ v ∈ S ∧ w ∈ S) ⊆ S4.filter (fun S ↦ w ∈ S) :=
      fun S hS ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2.2⟩
    exact hwdeg3 ▸ Finset.sum_le_sum_of_subset hsub
  rcases hsum_div4 w with ⟨kw, hkw⟩
  dsimp only [S4] at hge3
  rw [hkw] at hge3
  by_contra hlt8
  rw [hkw] at hlt8
  have hw4 : ∑ S ∈ S4.filter (fun S ↦ w ∈ S), u S = 4 := by dsimp only [S4]; omega
  have hout1 : ∑ S ∈ S4.filter (fun S ↦ v ∉ S ∧ w ∈ S), u S = 1 := by
    have hsp := Finset.sum_filter_add_sum_filter_not (S4.filter (fun S ↦ w ∈ S))
      (fun S ↦ v ∈ S) (f := u)
    have hf1 : (S4.filter (fun S ↦ w ∈ S)).filter (fun S ↦ v ∈ S) =
        S4.filter (fun S ↦ v ∈ S ∧ w ∈ S) := by
      rw [Finset.filter_filter]; exact Finset.filter_congr fun S _ ↦ and_comm
    have hf2 : (S4.filter (fun S ↦ w ∈ S)).filter (fun S ↦ v ∉ S) =
        S4.filter (fun S ↦ v ∉ S ∧ w ∈ S) := by
      rw [Finset.filter_filter]; exact Finset.filter_congr fun S _ ↦ and_comm
    rw [hf1, hf2, hwdeg3, hw4] at hsp
    omega
  have hex_S0 : ∃ S₀ ∈ S4.filter (fun S ↦ v ∉ S ∧ w ∈ S), u S₀ = 1 := by
    have hpos : ∃ S₀ ∈ S4.filter (fun S ↦ v ∉ S ∧ w ∈ S), 0 < u S₀ := by
      by_contra hz; push Not at hz
      have hsum0 : ∑ S ∈ S4.filter (fun S ↦ v ∉ S ∧ w ∈ S), u S = 0 :=
        Finset.sum_eq_zero fun S hS ↦ Nat.eq_zero_of_le_zero (hz S hS)
      omega
    rcases hpos with ⟨S₀, hS₀, huS₀⟩
    have hle := Finset.single_le_sum (f := u) (fun _ _ ↦ Nat.zero_le _) hS₀
    exact ⟨S₀, hS₀, by omega⟩
  rcases hex_S0 with ⟨S₀, hS₀, huS₀⟩
  have hS₀S4 := (Finset.mem_filter.mp hS₀).1
  have hvS₀ := (Finset.mem_filter.mp hS₀).2.1
  have hwS₀ := (Finset.mem_filter.mp hS₀).2.2
  have hWsubS0 : W ⊆ S₀ := fun w' hw'W ↦ by
    by_cases hww' : w' = w
    · exact hww' ▸ hwS₀
    · have hW2 : ((W.erase w).erase w').card = 2 := by
        have hw'W' : w' ∈ W.erase w := Finset.mem_erase.mpr ⟨hww', hw'W⟩
        rw [Finset.card_erase_of_mem hw'W', Finset.card_erase_of_mem hwW, hW_card]
      let T := ((W.erase w).erase w').image fun z ↦ (insert v W).erase z
      have hTsub : T ⊆ S4.filter (fun S ↦ v ∈ S ∧ w ∈ S ∧ w' ∈ S) := fun S hS ↦ by
        rcases Finset.mem_image.mp hS with ⟨z, hz, rfl⟩
        have hzw' := (Finset.mem_erase.mp hz).1
        have hz' := Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)
        have hzw := hz'.1
        have hzW := hz'.2
        have hzv : z ≠ v := fun h ↦ hv_nW (by have hzW' := hzW; rwa [h] at hzW')
        have hSS4 : (insert v W).erase z ∈ S4 := by
          refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
          rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hzW),
            Finset.card_insert_of_notMem hv_nW, hW_card]
        exact Finset.mem_filter.mpr ⟨hSS4, Finset.mem_erase.mpr
          ⟨hzv.symm, Finset.mem_insert_self v _⟩,
          Finset.mem_erase.mpr ⟨hzw.symm, Finset.mem_insert_of_mem hwW⟩,
          Finset.mem_erase.mpr ⟨hzw'.symm, Finset.mem_insert_of_mem hw'W⟩⟩
      have hTcard : T.card = 2 := by
        rw [Finset.card_image_of_injOn]
        · exact hW2
        · intro z₁ hz₁ z₂ hz₂ heq
          have hz₂W := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz₂)
          by_contra hne
          have hz₂in : z₂ ∈ (insert v W).erase z₁ :=
            Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_insert_of_mem hz₂W⟩
          dsimp only at heq
          rw [heq] at hz₂in
          exact (Finset.mem_erase.mp hz₂in).1 rfl
      have hge2_in : 2 ≤ ∑ S ∈ S4.filter (fun S ↦ v ∈ S ∧ w ∈ S ∧ w' ∈ S), u S := by
        have hT1 : ∑ S ∈ T, u S = 2 := by
          have hc : ∑ S ∈ T, u S = ∑ _S ∈ T, 1 := by
            refine Finset.sum_congr rfl fun S hS ↦ ?_
            rcases Finset.mem_image.mp hS with ⟨z, hz, rfl⟩
            exact hu_erase z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
          rw [hc, Finset.sum_const, smul_eq_mul, mul_one, hTcard]
        exact hT1 ▸ Finset.sum_le_sum_of_subset hTsub
      have hle1_out : ∑ S ∈ S4.filter (fun S ↦ v ∉ S ∧ w ∈ S ∧ w' ∈ S), u S ≤ 1 := by
        have hsub : S4.filter (fun S ↦ v ∉ S ∧ w ∈ S ∧ w' ∈ S) ⊆
            S4.filter (fun S ↦ v ∉ S ∧ w ∈ S) := fun S hS ↦
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).1,
            (Finset.mem_filter.mp hS).2.1, (Finset.mem_filter.mp hS).2.2.1⟩
        exact (Finset.sum_le_sum_of_subset hsub).trans_eq hout1
      have hle2_in : ∑ S ∈ S4.filter (fun S ↦ v ∈ S ∧ w ∈ S ∧ w' ∈ S), u S ≤ 2 := by
        let Ew' := (insert v W).erase w'
        have hw'v : w' ≠ v := (Finset.mem_erase.mp (Finset.mem_filter.mp hw'W).1).1
        have hEw'S4 : Ew' ∈ S4 := by
          refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
          rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hw'W),
            Finset.card_insert_of_notMem hv_nW, hW_card]
        have hEw'_mem : Ew' ∈ S4.filter (fun S ↦ v ∈ S ∧ w ∈ S) :=
          Finset.mem_filter.mpr ⟨hEw'S4, Finset.mem_erase.mpr
            ⟨hw'v.symm, Finset.mem_insert_self v _⟩,
            Finset.mem_erase.mpr ⟨Ne.symm hww', Finset.mem_insert_of_mem hwW⟩⟩
        have hsub : insert Ew' (S4.filter (fun S ↦ v ∈ S ∧ w ∈ S ∧ w' ∈ S)) ⊆
            S4.filter (fun S ↦ v ∈ S ∧ w ∈ S) :=
          Finset.insert_subset_iff.mpr ⟨hEw'_mem, fun S hS ↦
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).1,
              (Finset.mem_filter.mp hS).2.1, (Finset.mem_filter.mp hS).2.2.1⟩⟩
        have hns : Ew' ∉ S4.filter (fun S ↦ v ∈ S ∧ w ∈ S ∧ w' ∈ S) := fun h ↦
          Finset.notMem_erase w' _ (Finset.mem_filter.mp h).2.2.2
        have hle := Finset.sum_le_sum_of_subset hsub (f := u)
        rw [Finset.sum_insert hns, hu_erase w' hw'W, hwdeg3] at hle
        omega
      have hsp_ww' : ∑ S ∈ S4.filter (fun S ↦ w ∈ S ∧ w' ∈ S), u S =
          ∑ S ∈ S4.filter (fun S ↦ v ∈ S ∧ w ∈ S ∧ w' ∈ S), u S +
            ∑ S ∈ S4.filter (fun S ↦ v ∉ S ∧ w ∈ S ∧ w' ∈ S), u S := by
        rw [← Finset.sum_filter_add_sum_filter_not (S4.filter (fun S ↦ w ∈ S ∧ w' ∈ S))
          (fun S ↦ v ∈ S)]
        have hf1 : (S4.filter (fun S ↦ w ∈ S ∧ w' ∈ S)).filter (fun S ↦ v ∈ S) =
            S4.filter (fun S ↦ v ∈ S ∧ w ∈ S ∧ w' ∈ S) := by
          rw [Finset.filter_filter]
          exact Finset.filter_congr fun S _ ↦ ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h3, h1, h2⟩,
            fun ⟨h3, h1, h2⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
        have hf2 : (S4.filter (fun S ↦ w ∈ S ∧ w' ∈ S)).filter (fun S ↦ v ∉ S) =
            S4.filter (fun S ↦ v ∉ S ∧ w ∈ S ∧ w' ∈ S) := by
          rw [Finset.filter_filter]
          exact Finset.filter_congr fun S _ ↦ ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h3, h1, h2⟩,
            fun ⟨h3, h1, h2⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
        rw [hf1, hf2]
      rcases hsum_div3 w w' (Ne.symm hww') with ⟨k, hk⟩
      dsimp only [S4] at hsp_ww'
      rw [hk] at hsp_ww'
      dsimp only [S4] at hge2_in hle1_out hle2_in
      have hpos_out : 1 ≤ ∑ S ∈ S4.filter (fun S ↦ v ∉ S ∧ w ∈ S ∧ w' ∈ S), u S := by
        dsimp only [S4]; omega
      by_contra hw'nS₀
      have hns : S₀ ∉ S4.filter (fun S ↦ v ∉ S ∧ w ∈ S ∧ w' ∈ S) := fun h ↦
        hw'nS₀ (Finset.mem_filter.mp h).2.2.2
      have hsub : insert S₀ (S4.filter (fun S ↦ v ∉ S ∧ w ∈ S ∧ w' ∈ S)) ⊆
          S4.filter (fun S ↦ v ∉ S ∧ w ∈ S) :=
        Finset.insert_subset_iff.mpr ⟨hS₀, fun S hS ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2.1,
            (Finset.mem_filter.mp hS).2.2.1⟩⟩
      have hle := Finset.sum_le_sum_of_subset hsub (f := u)
      rw [Finset.sum_insert hns, huS₀, hout1] at hle
      omega
  have hSeqW : S₀ = W := (Finset.eq_of_subset_of_card_le hWsubS0
    (by rw [hW_card, (Finset.mem_powersetCard.mp hS₀S4).2])).symm
  rw [hSeqW, huW0] at huS₀
  omega

end Papers.arxiv_2203_02283
