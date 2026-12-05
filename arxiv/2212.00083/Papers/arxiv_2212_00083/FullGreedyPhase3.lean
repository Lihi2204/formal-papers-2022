module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miranda Christ, Mihalis Yannakakis, "The
   Smoothed Complexity of Policy Iteration for Markov Decision Processes", arXiv:2212.00083,
   https://arxiv.org/abs/2212.00083. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00083.FullGreedyPhase2

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2 (Part 2b): Phase 3 Single-Step Theorem

Formalizes `full_phase3_step` (`greedy.tex:490-515`), showing that one greedy step from
`FullPhase3State B i π` transitions to `FullStrongInvariant (fullNextBits B i) π'`.
-/

public section

namespace Papers.arxiv_2212_00083

open PaperLib.Probability.Control

private theorem full_phase3_b_step {n : ℕ} {P : FullParams n} (hP : FullGoodParams P)
    {B : Fin n → Bool} {i : Fin n}
    {π π' πW : AbsorbingMDP.Policy (FullState n) (FullAction n)}
    (hP3 : FullPhase3State B i π) (hW : FullWeakInvariant B πW)
    (hπ : (fullMDP P hP).IsProper π)
    (hstep : ∀ s, (¬(fullMDP P hP).Switchable π s → π' s = π s) ∧
      ((fullMDP P hP).Switchable π s →
        ∀ a, (fullMDP P hP).appeal π s a ≤ (fullMDP P hP).appeal π s (π' s)))
    (hd_hi : ∀ m : Fin (n + 1), i.val + 1 ≤ m.val →
      (fullMDP P hP).val π (.d m) = (fullMDP P hP).val πW (.d m))
    (hval_bi : (fullMDP P hP).val π (.b i) = P.r i + (fullMDP P hP).val πW (.d i.succ))
    (hval_w0 : (fullMDP P hP).val π (.w 0) = (fullMDP P hP).val π (.b i) - P.c i)
    (hval_b0_ub_of_pos : 0 < i.val →
      (fullMDP P hP).val π (.b ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩) ≤
        (∑ j ∈ Finset.univ.filter (· < i), P.r j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j ∧ B j = true), (P.r j - P.c j)))
    (hw0_gap : ∀ j : Fin n, j < i →
      (fullMDP P hP).val π (.b j) + P.δMax < (fullMDP P hP).val π (.w 0))
    (hval_b0_nn : 0 ≤ (fullMDP P hP).val π (.b ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩))
    (hval_bk_notB : ∀ (k : Fin n) (hk : 0 < k.val), fullAddBit B i k = false →
      ∃ m : Fin (fullGadgetCount k.val + 1),
        fullBAct π k hk = some m ∧
        (fullMDP P hP).val π (.b k) =
          (fullMDP P hP).val π (.b ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩) + P.δ k m)
    (k : Fin n) (hk : 0 < k.val) :
    (if fullNextBits B i k then fullBAct π' k hk = none
     else fullBAct π' k hk = some ⟨if i.val = 0 then 3 else 0, by
       rw [fullGadgetCount_eq]; split_ifs <;> omega⟩) := by
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hveq := fullMDP_val_eqs hP hπ
  have hvbW := prop_valbound hP hW
  have hmin := hP3.1; have hBi := hP3.2.1
  have hrc_nn : ∀ j : Fin n, 0 ≤ P.r j - P.c j := fun j ↦ by
    have hrc := hP.hrewcost j
    have hsn : 0 ≤ ∑ y ∈ Finset.univ.filter (· < j), P.r y :=
      Finset.sum_nonneg fun y _ ↦ (hP.hr_pos y).le
    have := hP.hεMax_pos; have := hP.hδMax_pos; nlinarith
  have hunion_le : ∀ (s₁ s₂ : Finset (Fin n)),
      ∑ x ∈ s₁ ∪ s₂, (P.r x - P.c x) ≤
        (∑ x ∈ s₁, (P.r x - P.c x)) + ∑ x ∈ s₂, (P.r x - P.c x) := fun s₁ s₂ ↦ by
    have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := fun x ↦ P.r x - P.c x)
    have hnn : 0 ≤ ∑ j ∈ s₁ ∩ s₂, (P.r j - P.c j) := Finset.sum_nonneg fun j _ ↦ hrc_nn j
    linarith
  rcases lt_trichotomy k i with hlt | rfl | hgt
  · -- `0 < k < i`: switches from `none` (`1`) to `a^k_0`!
    have hi0 : i.val ≠ 0 := by change k.val < i.val at hlt; omega
    rw [fullNextBits_of_lt B hlt]
    simp only [Bool.false_eq_true, ↓reduceIte, hi0]
    have hcur : fullBAct π k hk = none := by
      have h1 := hP3.2.2.2.2.2 k hk
      rw [fullAddBit_of_ne B (ne_of_lt hlt), hmin k hlt] at h1; exact h1
    have hgt_0 : (fullMDP P hP).val π (.b k) <
        (fullMDP P hP).appeal π (.b k) (mkFullBAct k hk (some 0)) := by
      rw [(fullMDP_appeal hP π).2.2.2.2.2.2.1 k hk]
      linarith [hw0_gap k hlt, hP.hδMax_pos]
    have hsw : (fullMDP P hP).Switchable π (.b k) :=
      (AbsorbingMDP.switchable_iff ..).mpr ⟨by simp, _, hgt_0⟩
    have hbest : ∀ a : FullAction n (.b k), a ≠ mkFullBAct k hk (some 0) →
        (fullMDP P hP).appeal π (.b k) a <
          (fullMDP P hP).appeal π (.b k) (mkFullBAct k hk (some 0)) := fun a ha ↦ by
      obtain ⟨ca, rfl⟩ := exists_eq_mkFullBAct k hk a
      cases ca with
      | none => rw [← hcur, fullBAct_mk, hπ.appeal_self]; exact hgt_0
      | some j =>
        by_cases hj0 : j.val = 0
        · have hjz : j = 0 := Fin.ext hj0
          exact absurd (by rw [hjz]) ha
        · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
          rw [(fullMDP_appeal hP π).2.2.2.2.2.2.2.1 k hk j hjpos,
            (fullMDP_appeal hP π).2.2.2.2.2.2.1 k hk]
          have hp0 := hP.hp_pos k j hjpos; have hp1 := hP.hp_lt k j hjpos
          have hδ := hP.hδ_le k j
          have h0lt : (⟨0, hn0⟩ : Fin n) < i := lt_of_le_of_lt (Nat.zero_le _) hlt
          have hg1 := hw0_gap k hlt; have hg2 := hw0_gap ⟨0, hn0⟩ h0lt
          have h1 := mul_lt_mul_of_pos_left
            (show P.δ k j + (fullMDP P hP).val π (.b ⟨0, hn0⟩) <
              (fullMDP P hP).val π (.w 0) by linarith) hp0
          have h2 := mul_lt_mul_of_pos_left
            (show (fullMDP P hP).val π (.b k) < (fullMDP P hP).val π (.w 0) by
              linarith [hP.hδMax_pos]) (sub_pos.mpr hp1)
          linarith
    have hmax := (hstep (.b k)).2 hsw
    by_contra hne
    have ha : π' (.b k) ≠ mkFullBAct k hk (some 0) := fun h ↦ hne (fullBAct_eq_of_mk h)
    linarith [hbest _ ha, hmax (mkFullBAct k hk (some 0))]
  · -- `k = i`: `b_i` stays `none` (`1`)!
    rw [fullNextBits_self]
    simp only [↓reduceIte]
    have hcur : fullBAct π k hk = none := by
      have h1 := hP3.2.2.2.2.2 k hk; rw [fullAddBit_self] at h1; exact h1
    have hnot : ¬(fullMDP P hP).Switchable π (.b k) := by
      rw [AbsorbingMDP.switchable_iff]; rintro ⟨_, a, ha⟩
      obtain ⟨ca, rfl⟩ := exists_eq_mkFullBAct k hk a
      cases ca with
      | none => rw [← hcur, fullBAct_mk, hπ.appeal_self] at ha; exact absurd ha (lt_irrefl _)
      | some j =>
        have h0lt : (⟨0, hn0⟩ : Fin n) < k := hk
        have hvb0_lt : (fullMDP P hP).val π (.b ⟨0, hn0⟩) + P.δMax <
            (fullMDP P hP).val π (.b k) := by
          have := hw0_gap ⟨0, hn0⟩ h0lt; rw [hval_w0] at this; linarith [hP.hc_nonneg k]
        by_cases hj0 : j.val = 0
        · have hjz : j = 0 := Fin.ext hj0; subst hjz
          rw [(fullMDP_appeal hP π).2.2.2.2.2.2.1 k hk, hval_w0] at ha
          linarith [hP.hc_pos k hk]
        · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
          rw [(fullMDP_appeal hP π).2.2.2.2.2.2.2.1 k hk j hjpos] at ha
          have hp0 := hP.hp_pos k j hjpos; have hδ := hP.hδ_le k j
          have h1 := mul_lt_mul_of_pos_left
            (show P.δ k j + (fullMDP P hP).val π (.b ⟨0, hn0⟩) <
              (fullMDP P hP).val π (.b k) by linarith) hp0
          linarith
    rw [fullBAct_congr k hk ((hstep (.b k)).1 hnot)]; exact hcur
  · -- `i < k`: either `k ∈ B` (stays `none`) or `k ∉ B` (`a^k_2 → a^k_3` if `i = 0`, else `a^k_0`)
    have hne : k ≠ i := ne_of_gt hgt
    rw [fullNextBits_of_gt B hgt]
    cases hBk : B k with
    | true =>
      simp only [↓reduceIte]
      have hcur : fullBAct π k hk = none := by
        have h1 := hP3.2.2.2.2.2 k hk
        rw [fullAddBit_of_ne B hne, hBk] at h1; exact h1
      have hnot : ¬(fullMDP P hP).Switchable π (.b k) := by
        rw [AbsorbingMDP.switchable_iff]; rintro ⟨_, a, ha⟩
        obtain ⟨ca, rfl⟩ := exists_eq_mkFullBAct k hk a
        cases ca with
        | none => rw [← hcur, fullBAct_mk, hπ.appeal_self] at ha; exact absurd ha (lt_irrefl _)
        | some j =>
          have hvk : (fullMDP P hP).val π (.b k) = P.r k + (fullMDP P hP).val πW (.d k.succ) := by
            rw [hveq.2.2.2.2.2.2.2.2.2.2 k hk, hcur]; dsimp only
            rw [hd_hi k.succ (by change i.val < k.val at hgt; simp [Fin.val_succ]; omega)]
          have hlo := (hvbW.2.2 k).1
          have hcost := hP.hcost k hk
          have hle_n : ((n - k.val : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n k.val
          have hmul_k : 2 * ((n - k.val : ℕ) : ℝ) * P.εMax ≤ 2 * (n : ℝ) * P.εMax := by
            nlinarith [hle_n, hP.hεMax_pos]
          have hvb0_lt : (fullMDP P hP).val π (.b ⟨0, hn0⟩) + P.δMax <
              (fullMDP P hP).val π (.b k) := by
            by_cases hi0 : i.val = 0
            · have hi_eq : i = ⟨0, hn0⟩ := Fin.ext hi0
              have hb0' : (fullMDP P hP).val π (.b ⟨0, hn0⟩) =
                  P.r ⟨0, hn0⟩ + (fullMDP P hP).val πW (.d i.succ) := by
                rw [← hi_eq, hval_bi]
              have hd_ub := (hvbW.2.2 i).2
              have hsub :
                  insert (⟨0, hn0⟩ : Fin n)
                    (Finset.univ.filter (fun x : Fin n ↦ i < x ∧ B x = true)) ⊆
                  (Finset.univ.filter (· < k)) ∪
                    insert k (Finset.univ.filter (fun x : Fin n ↦ k < x ∧ B x = true)) := by
                intro x hx
                simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_union] at hx ⊢
                rcases hx with rfl | ⟨_, hBx⟩
                · exact .inl hk
                · rcases lt_trichotomy x k with h1 | rfl | h2
                  · exact .inl h1
                  · exact .inr (.inl rfl)
                  · exact .inr (.inr ⟨h2, hBx⟩)
              have h0nm : (⟨0, hn0⟩ : Fin n) ∉
                  Finset.univ.filter (fun x : Fin n ↦ i < x ∧ B x = true) := by simp [hi_eq]
              have hknm : k ∉ Finset.univ.filter (fun x : Fin n ↦ k < x ∧ B x = true) := by simp
              have hdisj : Disjoint (Finset.univ.filter (· < k))
                  (insert k (Finset.univ.filter (fun x : Fin n ↦ k < x ∧ B x = true))) := by
                rw [Finset.disjoint_left]; intro x h1 h2
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at h1 h2
                rcases h2 with rfl | ⟨h2, _⟩
                · exact lt_irrefl _ h1
                · exact absurd (lt_trans h1 h2) (lt_irrefl _)
              have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun x ↦ P.r x - P.c x)
                fun x _ _ ↦ hrc_nn x
              rw [Finset.sum_insert h0nm, hP.hc_zero hn0, sub_zero, Finset.sum_union hdisj,
                Finset.sum_insert hknm] at h1
              have h3 : ∑ x ∈ Finset.univ.filter (· < k), (P.r x - P.c x) ≤
                  ∑ x ∈ Finset.univ.filter (· < k), P.r x :=
                Finset.sum_le_sum fun x _ ↦ by linarith [hP.hc_nonneg x]
              linarith
            · have hb0_ub := hval_b0_ub_of_pos (Nat.pos_of_ne_zero hi0)
              have hsub_t : Finset.univ.filter (fun x : Fin n ↦ i < x ∧ B x = true) ⊆
                  (Finset.univ.filter (fun x : Fin n ↦ i < x ∧ x < k)) ∪
                  insert k (Finset.univ.filter (fun x : Fin n ↦ k < x ∧ B x = true)) :=
                fun x hx ↦ by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                    Finset.mem_insert] at hx ⊢
                  rcases lt_trichotomy x k with h1 | rfl | h2
                  · exact .inl ⟨hx.1, h1⟩
                  · exact .inr (.inl rfl)
                  · exact .inr (.inr ⟨h2, hx.2⟩)
              have hknm : k ∉ Finset.univ.filter (fun x : Fin n ↦ k < x ∧ B x = true) := by simp
              have ht1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_t (f := fun x ↦ P.r x - P.c x)
                fun x _ _ ↦ hrc_nn x
              have ht2 := hunion_le (Finset.univ.filter (fun x : Fin n ↦ i < x ∧ x < k))
                (insert k (Finset.univ.filter (fun x : Fin n ↦ k < x ∧ B x = true)))
              rw [Finset.sum_insert hknm] at ht2
              have hdisj2 : Disjoint (Finset.univ.filter (· < i))
                  (Finset.univ.filter (fun x : Fin n ↦ i < x ∧ x < k)) := by
                rw [Finset.disjoint_left]; intro x h1 h2
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                exact absurd (lt_trans h1 h2.1) (lt_irrefl _)
              have hsub_u : (Finset.univ.filter (· < i)) ∪
                  (Finset.univ.filter (fun x : Fin n ↦ i < x ∧ x < k)) ⊆
                  Finset.univ.filter (· < k) := fun x hx ↦ by
                simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                rcases hx with h | h
                · exact lt_trans h hgt
                · exact h.2
              have hsum_u :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun x _ _ ↦ (hP.hr_pos x).le
              rw [Finset.sum_union hdisj2] at hsum_u
              have ht3 : ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ i < x ∧ x < k), (P.r x - P.c x) ≤
                  ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ i < x ∧ x < k), P.r x :=
                Finset.sum_le_sum fun x _ ↦ by linarith [hP.hc_nonneg x]
              linarith
          have hvw0_lt : (fullMDP P hP).val π (.w 0) < (fullMDP P hP).val π (.b k) := by
            rw [hval_w0, hval_bi]
            have hhi_i := (hvbW.2.2 i).2
            have hsub_t : Finset.univ.filter (fun x : Fin n ↦ i < x ∧ B x = true) ⊆
                (Finset.univ.filter (fun x : Fin n ↦ i < x ∧ x < k)) ∪
                insert k (Finset.univ.filter (fun x : Fin n ↦ k < x ∧ B x = true)) :=
              fun x hx ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                  Finset.mem_insert] at hx ⊢
                rcases lt_trichotomy x k with h1 | rfl | h2
                · exact .inl ⟨hx.1, h1⟩
                · exact .inr (.inl rfl)
                · exact .inr (.inr ⟨h2, hx.2⟩)
            have hknm : k ∉ Finset.univ.filter (fun x : Fin n ↦ k < x ∧ B x = true) := by simp
            have ht1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_t (f := fun x ↦ P.r x - P.c x)
              fun x _ _ ↦ hrc_nn x
            have ht2 := hunion_le (Finset.univ.filter (fun x : Fin n ↦ i < x ∧ x < k))
              (insert k (Finset.univ.filter (fun x : Fin n ↦ k < x ∧ B x = true)))
            rw [Finset.sum_insert hknm] at ht2
            have hsub0 : insert i (Finset.univ.filter (fun x : Fin n ↦ i < x ∧ x < k)) ⊆
                Finset.univ.filter (· < k) := fun x hx ↦ by
              simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              rcases hx with rfl | h
              · exact hgt
              · exact h.2
            have hinm : i ∉ Finset.univ.filter (fun x : Fin n ↦ i < x ∧ x < k) := by simp
            have hsum0 := Finset.sum_le_sum_of_subset_of_nonneg hsub0 fun x _ _ ↦ (hP.hr_pos x).le
            rw [Finset.sum_insert hinm] at hsum0
            have ht3 : ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ i < x ∧ x < k), (P.r x - P.c x) ≤
                ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ i < x ∧ x < k), P.r x :=
              Finset.sum_le_sum fun x _ ↦ by linarith [hP.hc_nonneg x]
            linarith [hP.hc_nonneg i, hP.hδMax_pos]
          by_cases hj0 : j.val = 0
          · have hjz : j = 0 := Fin.ext hj0; subst hjz
            rw [(fullMDP_appeal hP π).2.2.2.2.2.2.1 k hk] at ha; linarith
          · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
            rw [(fullMDP_appeal hP π).2.2.2.2.2.2.2.1 k hk j hjpos] at ha
            have hp0 := hP.hp_pos k j hjpos; have hδ := hP.hδ_le k j
            have h1 := mul_lt_mul_of_pos_left
              (show P.δ k j + (fullMDP P hP).val π (.b ⟨0, hn0⟩) <
                (fullMDP P hP).val π (.b k) by linarith) hp0
            linarith
      rw [fullBAct_congr k hk ((hstep (.b k)).1 hnot)]; exact hcur
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hadd : fullAddBit B i k = false := by rw [fullAddBit_of_ne B hne, hBk]
      obtain ⟨m, hact, hval_bk⟩ := hval_bk_notB k hk hadd
      have hm_eq : m.val = if i.val = 0 then 2 else fullGadgetCount i.val + 2 := by
        have := hP3.2.2.2.2.2 k hk; simp only [hadd, Bool.false_eq_true, ↓reduceIte] at this
        obtain ⟨_, hact'⟩ := this
        rw [hact] at hact'; exact congr_arg Fin.val (Option.some.inj hact')
      by_cases hi0 : i.val = 0
      · -- `i = 0`: `b_k` increments from `a^k_2` to `a^k_3`!
        simp only [hi0, ↓reduceIte]
        have hlt3 : 3 < fullGadgetCount k.val + 1 := by rw [fullGadgetCount_eq]; omega
        have hm2 : m.val = 2 := by simpa [hi0] using hm_eq
        let j3 : Fin (fullGadgetCount k.val + 1) := ⟨3, hlt3⟩
        have hm_lt : m < j3 := by change m.val < 3; omega
        have hp3_pos : 0 < P.p k j3 := hP.hp_pos k j3 (by simp [j3])
        have hδ_pos : 0 < P.δ k j3 - P.δ k m := sub_pos.mpr (hP.hδ_mono k hk hm_lt)
        have happ_j : ∀ j' : Fin (fullGadgetCount k.val + 1), 0 < j'.val →
            (fullMDP P hP).appeal π (.b k) (mkFullBAct k hk (some j')) =
              (fullMDP P hP).val π (.b k) + P.p k j' * (P.δ k j' - P.δ k m) := fun j' hj' ↦ by
          rw [(fullMDP_appeal hP π).2.2.2.2.2.2.2.1 k hk j' hj', hval_bk]; ring
        have happ3 := happ_j j3 (by simp [j3])
        have hgt3 : (fullMDP P hP).val π (.b k) <
            (fullMDP P hP).appeal π (.b k) (mkFullBAct k hk (some j3)) := by
          rw [happ3]; linarith [mul_pos hp3_pos hδ_pos]
        have hsw : (fullMDP P hP).Switchable π (.b k) :=
          (AbsorbingMDP.switchable_iff ..).mpr ⟨by simp, _, hgt3⟩
        have hbest : ∀ a : FullAction n (.b k), a ≠ mkFullBAct k hk (some j3) →
            (fullMDP P hP).appeal π (.b k) a <
              (fullMDP P hP).appeal π (.b k) (mkFullBAct k hk (some j3)) := fun a ha ↦ by
          obtain ⟨ca, rfl⟩ := exists_eq_mkFullBAct k hk a
          cases ca with
          | none =>
            rw [(fullMDP_appeal hP π).2.2.2.2.2.1 k hk, hveq.2.2.2.2.2.1 ⟨k, hk⟩,
              hd_hi k.succ (by simp [Fin.val_succ, hi0]), happ3]
            have hd_ub := (hvbW.2.2 k).2
            have hsum_le :
                ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ k < x ∧ B x = true), (P.r x - P.c x) ≤
                ∑ x ∈ Finset.univ.filter (k < ·), P.r x := by
              calc ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ k < x ∧ B x = true), (P.r x - P.c x)
                  ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ k < x ∧ B x = true), P.r x :=
                    Finset.sum_le_sum fun x _ ↦ by linarith [hP.hc_nonneg x]
                _ ≤ ∑ x ∈ Finset.univ.filter (k < ·), P.r x :=
                    Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ by
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.1)
                      (fun x _ _ ↦ (hP.hr_pos x).le)
            have hvbk_nn : 0 ≤ (fullMDP P hP).val π (.b k) := by
              rw [hval_bk]; linarith [hP.hδ_nonneg k hk m]
            have hα := hP.hα_vs_gadget k hk m j3 hm_lt
            have hα_mul := mul_le_mul_of_nonneg_left
              (show P.r k + (fullMDP P hP).val πW (.d k.succ) - (fullMDP P hP).val π (.b k) ≤
                P.r k + ∑ x ∈ Finset.univ.filter (k < ·), P.r x by linarith) (hP.hα_pos k).le
            linarith
          | some j' =>
            by_cases hj'0 : j'.val = 0
            · have hj'z : j' = 0 := Fin.ext hj'0; subst hj'z
              rw [(fullMDP_appeal hP π).2.2.2.2.2.2.1 k hk, hval_w0,
                show i = ⟨0, hn0⟩ from Fin.ext hi0, hP.hc_zero hn0, sub_zero, happ3, hval_bk]
              linarith [mul_pos hp3_pos hδ_pos, hP.hδ_nonneg k hk m]
            · rw [happ_j j' (Nat.pos_of_ne_zero hj'0), happ3]
              rcases lt_trichotomy j' j3 with hlt' | rfl | hgt'
              · have hle_m : j'.val ≤ m.val := by
                  have : j'.val < 3 := hlt'
                  omega
                rcases lt_or_eq_of_le hle_m with hlt_m | heq_m
                · have hneg := mul_neg_of_pos_of_neg (hP.hp_pos k j' (Nat.pos_of_ne_zero hj'0))
                    (sub_neg.mpr (hP.hδ_mono k hk hlt_m))
                  linarith [mul_pos hp3_pos hδ_pos]
                · have : j' = m := Fin.ext heq_m; subst this; rw [sub_self, mul_zero]
                  linarith [mul_pos hp3_pos hδ_pos]
              · exact absurd rfl ha
              · linarith [hP.haction1_step k hk m j3 j' hm_lt hgt']
        have hmax := (hstep (.b k)).2 hsw
        by_contra hne'
        have ha : π' (.b k) ≠ mkFullBAct k hk (some j3) := fun h ↦ hne' (fullBAct_eq_of_mk h)
        linarith [hbest _ ha, hmax (mkFullBAct k hk (some j3))]
      · -- `i > 0`: `b_k` resets to `a^k_0` (using `hα_vs_reset` for action `1`!)
        simp only [hi0, ↓reduceIte]
        have h0lt : (⟨0, hn0⟩ : Fin n) < i := Nat.pos_of_ne_zero hi0
        have hgap0 := hw0_gap ⟨0, hn0⟩ h0lt
        have hgt_0 : (fullMDP P hP).val π (.b k) <
            (fullMDP P hP).appeal π (.b k) (mkFullBAct k hk (some 0)) := by
          rw [(fullMDP_appeal hP π).2.2.2.2.2.2.1 k hk, hval_bk]
          linarith [hP.hδ_le k m]
        have hsw : (fullMDP P hP).Switchable π (.b k) :=
          (AbsorbingMDP.switchable_iff ..).mpr ⟨by simp, _, hgt_0⟩
        have hbest : ∀ a : FullAction n (.b k), a ≠ mkFullBAct k hk (some 0) →
            (fullMDP P hP).appeal π (.b k) a <
              (fullMDP P hP).appeal π (.b k) (mkFullBAct k hk (some 0)) := fun a ha ↦ by
          obtain ⟨ca, rfl⟩ := exists_eq_mkFullBAct k hk a
          cases ca with
          | none =>
            rw [(fullMDP_appeal hP π).2.2.2.2.2.1 k hk, hveq.2.2.2.2.2.1 ⟨k, hk⟩,
              hd_hi k.succ (by change i.val < k.val at hgt; simp [Fin.val_succ]; omega),
              (fullMDP_appeal hP π).2.2.2.2.2.2.1 k hk]
            have hd_ub := (hvbW.2.2 k).2
            have hsum_le :
                ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ k < x ∧ B x = true), (P.r x - P.c x) ≤
                ∑ x ∈ Finset.univ.filter (k < ·), P.r x := by
              calc ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ k < x ∧ B x = true), (P.r x - P.c x)
                  ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ k < x ∧ B x = true), P.r x :=
                    Finset.sum_le_sum fun x _ ↦ by linarith [hP.hc_nonneg x]
                _ ≤ ∑ x ∈ Finset.univ.filter (k < ·), P.r x :=
                    Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ by
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.1)
                      (fun x _ _ ↦ (hP.hr_pos x).le)
            have hvbk_nn : 0 ≤ (fullMDP P hP).val π (.b k) := by
              rw [hval_bk]; linarith [hP.hδ_nonneg k hk m]
            have hlo_i := (hvbW.2.2 i).1
            have hb0_ub := hval_b0_ub_of_pos (Nat.pos_of_ne_zero hi0)
            have hαr := hP.hα_vs_reset i k hgt
            have hle_n : ((n - i.val : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n i.val
            have hmul_i : 2 * ((n - i.val : ℕ) : ℝ) * P.εMax ≤ 2 * (n : ℝ) * P.εMax := by
              nlinarith [hle_n, hP.hεMax_pos]
            have hα_mul := mul_le_mul_of_nonneg_left
              (show P.r k + (fullMDP P hP).val πW (.d k.succ) - (fullMDP P hP).val π (.b k) ≤
                P.r k + ∑ x ∈ Finset.univ.filter (k < ·), P.r x by linarith) (hP.hα_pos k).le
            have hδm := hP.hδ_le k m
            rw [hval_w0, hval_bi]
            linarith
          | some j' =>
            by_cases hj'0 : j'.val = 0
            · have hj'z : j' = 0 := Fin.ext hj'0
              exact absurd (by rw [hj'z]) ha
            · have hjpos : 0 < j'.val := Nat.pos_of_ne_zero hj'0
              rw [(fullMDP_appeal hP π).2.2.2.2.2.2.2.1 k hk j' hjpos,
                (fullMDP_appeal hP π).2.2.2.2.2.2.1 k hk, hval_bk]
              have hp0 := hP.hp_pos k j' hjpos; have hp1 := hP.hp_lt k j' hjpos
              have hδ1 := hP.hδ_le k m; have hδ2 := hP.hδ_le k j'
              have h1 := mul_lt_mul_of_pos_left
                (show P.δ k j' + (fullMDP P hP).val π (.b ⟨0, hn0⟩) <
                  (fullMDP P hP).val π (.w 0) by linarith) hp0
              have h2 := mul_lt_mul_of_pos_left
                (show (fullMDP P hP).val π (.b ⟨0, hn0⟩) + P.δ k m <
                  (fullMDP P hP).val π (.w 0) by linarith) (sub_pos.mpr hp1)
              linarith
        have hmax := (hstep (.b k)).2 hsw
        by_contra hne'
        have ha : π' (.b k) ≠ mkFullBAct k hk (some 0) := fun h ↦ hne' (fullBAct_eq_of_mk h)
        linarith [hbest _ ha, hmax (mkFullBAct k hk (some 0))]

/-- **Phase 3 step** (`greedy.tex:490-515`): from `FullPhase3State B i π`, one greedy step
transitions to `FullStrongInvariant (fullNextBits B i) π'`. -/
theorem full_phase3_step {n : ℕ} {P : FullParams n} (hP : FullGoodParams P)
    {B : Fin n → Bool} {i : Fin n}
    {π π' : AbsorbingMDP.Policy (FullState n) (FullAction n)}
    (hP3 : FullPhase3State B i π)
    (hstep : (fullMDP P hP).IsGreedyStep π π') :
    FullStrongInvariant (fullNextBits B i) π' := by
  have hπ := fullPhase3_isProper hP hP3
  have hveq := fullMDP_val_eqs hP hπ
  have hmin := hP3.1; have hBi := hP3.2.1
  let πW := fullWeakTwin B π i
  have hW : FullWeakInvariant B πW := fullWeakTwin_isWeak hBi
    (fun k hgt ↦ by
      have := hP3.2.2.2.1 k; have hnot : ¬(k.val ≤ i.val) := by omega
      simpa [hnot] using this)
    (fun k hk hki ↦ by
      have := hP3.2.2.2.2.2 k hk
      rw [fullAddBit_of_ne B hki] at this
      cases hBk : B k with
      | true => simp only [hBk, ↓reduceIte] at this ⊢; exact this
      | false =>
        simp only [hBk, Bool.false_eq_true, ↓reduceIte] at this ⊢
        obtain ⟨hm, hact⟩ := this; exact ⟨_, hact⟩)
    (fun hn h0i ↦ by
      have hB0 : B ⟨0, hn⟩ = true := hmin ⟨0, hn⟩
        (show (0 : ℕ) < i.val from Nat.pos_of_ne_zero fun h ↦ h0i (Fin.ext h.symm))
      rw [hB0, hP3.2.2.2.2.1 hn])
  have hπW := fullMDP_isProper_of_weak hP hW
  have hveqW := fullMDP_val_eqs hP hπW
  have hvbW := prop_valbound hP hW
  set M := fullMDP P hP
  rw [AbsorbingMDP.isGreedyStep_iff] at hstep
  -- Transfer values for all indices strictly above `i` (`k ≥ i.val + 1`)!
  have hval_hi := fullMDP_val_eq_above hP hπ hπW (i.val + 1)
    (fun k hk ↦ (fullWAct_fullWeakTwin_of_gt B π (by omega)).symm)
    (fun k hk ℓ h ↦ by
      have hs := hP3.2.2.2.1 k; have hnot : ¬(k.val ≤ i.val) := by omega
      simp only [hnot, ↓reduceDIte] at hs; rw [h] at hs; exact hs.1)
    (fun k hk ↦ by
      have hki : k ≠ i := fun h ↦ by rw [h] at hk; omega
      rw [(hP3.2.2.1 k).1, fullAddBit_of_ne B hki, fullCAct_fullWeakTwin])
    (fun k hk h ↦ by
      have hki : k ≠ i := fun h ↦ by rw [h] at hk; omega
      rw [(hP3.2.2.1 k).1, fullAddBit_of_ne B hki] at h; exact h)
    (fun k _ ↦ by rw [(hP3.2.2.1 k).2, fullDAct_fullWeakTwin])
    (fun h0 _ _ ↦ by omega)
    (fun k hk hki hBk ↦ by
      have hne : k ≠ i := fun h ↦ by rw [h] at hki; omega
      have h1 := hP3.2.2.2.2.2 k hk; have h2 := hW.2.2.2 k hk
      rw [fullAddBit_of_ne B hne] at h1
      simp only [hBk, ↓reduceIte] at h1 h2; exact ⟨h1, h2⟩)
  have hd_hi : ∀ k : Fin (n + 1), i.val + 1 ≤ k.val → M.val π (.d k) = M.val πW (.d k) := fun k hk ↦
    (hval_hi.1 k hk).2.2
  have hw_hi : ∀ k : Fin (n + 1), i.val + 1 ≤ k.val → M.val π (.w k) = M.val πW (.w k) := fun k hk ↦
    (hval_hi.1 k hk).1
  have hc_hi : ∀ k : Fin (n + 1), i.val + 1 ≤ k.val → M.val π (.c k) = M.val πW (.c k) := fun k hk ↦
    (hval_hi.1 k hk).2.1
  have hb_hi : ∀ k : Fin n, i.val + 1 ≤ k.val → B k = true → M.val π (.b k) = M.val πW (.b k) :=
    fun k hk hBk ↦ hval_hi.2 k hk hBk
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hrc_nn : ∀ j : Fin n, 0 ≤ P.r j - P.c j := fun j ↦ by
    have hrc := hP.hrewcost j
    have hsn : 0 ≤ ∑ y ∈ Finset.univ.filter (· < j), P.r y :=
      Finset.sum_nonneg fun y _ ↦ (hP.hr_pos y).le
    have := hP.hεMax_pos; have := hP.hδMax_pos; nlinarith
  have hsum_nn : ∀ (S : Finset (Fin n)), 0 ≤ ∑ j ∈ S, (P.r j - P.c j) := fun S ↦
    Finset.sum_nonneg fun j _ ↦ hrc_nn j
  have hunion_le : ∀ (s₁ s₂ : Finset (Fin n)),
      ∑ x ∈ s₁ ∪ s₂, (P.r x - P.c x) ≤
        (∑ x ∈ s₁, (P.r x - P.c x)) + ∑ x ∈ s₂, (P.r x - P.c x) := fun s₁ s₂ ↦ by
    have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := fun x ↦ P.r x - P.c x)
    have hnn := hsum_nn (s₁ ∩ s₂)
    linarith
  have hval_bi : M.val π (.b i) = P.r i + M.val πW (.d i.succ) := by
    by_cases hi0 : 0 < i.val
    · have h1 := hP3.2.2.2.2.2 i hi0; rw [fullAddBit_self] at h1; simp only [↓reduceIte] at h1
      rw [hveq.2.2.2.2.2.2.2.2.2.2 i hi0, h1]; dsimp only
      rw [hd_hi i.succ (by simp [Fin.val_succ])]
    · have hi_eq : i = ⟨0, hn0⟩ := Fin.ext (by simp; omega)
      subst hi_eq
      rw [hveq.2.2.2.2.2.2.2.2.2.1 hn0, hP3.2.2.2.2.1 hn0]
      simp only [↓reduceIte]
      have hs1 : (⟨1, by omega⟩ : Fin (n + 1)) = (⟨0, hn0⟩ : Fin n).succ :=
        Fin.ext (by simp)
      rw [hs1, hd_hi _ (by simp)]
  have hval_w_le : ∀ k : Fin n, k.val ≤ i.val →
    M.val π (.w k.castSucc) = M.val π (.b i) - P.c i := by
    intro k hki
    have hw := hP3.2.2.2.1 k; simp only [hki, ↓reduceDIte] at hw
    rw [hveq.2.2.2.2.2.2.1 k, hw]
  have hval_w0 : M.val π (.w 0) = M.val π (.b i) - P.c i := by
    have h0eq : (0 : Fin (n + 1)) = (⟨0, hn0⟩ : Fin n).castSucc := Fin.ext rfl
    rw [h0eq]; exact hval_w_le ⟨0, hn0⟩ (Nat.zero_le _)
  -- Upper bound on `val π (b j)` for ALL `j < i` (same right-hand path `d_{j+1} → ... → d_i →
  -- w_{i+1}`!).
  have hval_low : ∀ j : Fin n, j < i →
      M.val π (.b j) = M.val πW (.b j) ∧ M.val π (.c j.castSucc) = M.val πW (.c j.castSucc) ∧
        M.val π (.d j.castSucc) = M.val πW (.d j.castSucc) := by
    suffices h : ∀ m : ℕ, ∀ j : Fin n, i.val - 1 - j.val = m → j < i →
        M.val π (.b j) = M.val πW (.b j) ∧ M.val π (.c j.castSucc) = M.val πW (.c j.castSucc) ∧
          M.val π (.d j.castSucc) = M.val πW (.d j.castSucc) from fun j hj ↦ h _ j rfl hj
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro j hjm hji
      have hBj : B j = true := hmin j hji
      have hds : M.val π (.d j.succ) = M.val πW (.d j.succ) := by
        by_cases hj1 : j.val + 1 < i.val
        · let j1 : Fin n := ⟨j.val + 1, lt_trans hj1 i.isLt⟩
          have hs : j.succ = j1.castSucc := Fin.ext rfl
          rw [hs]
          exact (ih _ (by dsimp [j1]; change j.val < i.val at hji; omega) j1 rfl hj1).2.2
        · have hj_eq : j.succ = i.castSucc :=
            Fin.ext (by simp [Fin.val_succ]; change j.val < i.val at hji; omega)
          rw [hj_eq, hveq.2.2.2.2.2.2.2.2.1 i, hveqW.2.2.2.2.2.2.2.2.1 i,
            (hP3.2.2.1 i).2, (hW.1 i).2, hBi]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact hw_hi i.succ (by simp [Fin.val_succ])
      have hbj : M.val π (.b j) = M.val πW (.b j) := by
        by_cases hj0 : 0 < j.val
        · have h1 := hP3.2.2.2.2.2 j hj0; have h2 := hW.2.2.2 j hj0
          have hji' : j ≠ i := ne_of_lt hji
          rw [fullAddBit_of_ne B hji'] at h1
          simp only [hBj, ↓reduceIte] at h1 h2
          rw [hveq.2.2.2.2.2.2.2.2.2.2 j hj0, hveqW.2.2.2.2.2.2.2.2.2.2 j hj0, h1, h2]
          dsimp only; rw [hds]
        · have hj_eq : j = ⟨0, hn0⟩ := Fin.ext (by simp; omega)
          subst hj_eq
          rw [hveq.2.2.2.2.2.2.2.2.2.1 hn0, hveqW.2.2.2.2.2.2.2.2.2.1 hn0,
            hP3.2.2.2.2.1 hn0, hW.2.2.1 hn0, hBj]
          simp only [↓reduceIte]
          have hs1 : (⟨1, by omega⟩ : Fin (n + 1)) = (⟨0, hn0⟩ : Fin n).succ :=
            Fin.ext (by simp)
          rw [hs1, hds]
      have hcj : M.val π (.c j.castSucc) = M.val πW (.c j.castSucc) := by
        have hji' : j ≠ i := ne_of_lt hji
        rw [hveq.2.2.2.2.2.2.2.1 j, hveqW.2.2.2.2.2.2.2.1 j, (hP3.2.2.1 j).1, (hW.1 j).1,
          fullAddBit_of_ne B hji']
        simp only [hBj, ↓reduceIte, hbj]
      have hdj : M.val π (.d j.castSucc) = M.val πW (.d j.castSucc) := by
        rw [hveq.2.2.2.2.2.2.2.2.1 j, hveqW.2.2.2.2.2.2.2.2.1 j, (hP3.2.2.1 j).2, (hW.1 j).2]
        simp only [hBj, ↓reduceIte, hcj]
      exact ⟨hbj, hcj, hdj⟩
  -- Key Phase-3 separation when `0 < i.val`: `val π (w 0) = val π (b i) - c i > val π (b_0) + δMax`
  -- AND `> val π (b j) + 2n εMax + δMax` for every `j < i`!
  have hval_b0_ub_of_pos : 0 < i.val →
      M.val π (.b ⟨0, hn0⟩) ≤
        (∑ j ∈ Finset.univ.filter (· < i), P.r j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j ∧ B j = true), (P.r j - P.c j)) := by
    intro hi0
    rw [(hval_low ⟨0, hn0⟩ hi0).1]
    have hmax : M.val πW (.b ⟨0, hn0⟩) ≤ _ := prop_maxval hn0 hP hW
    have hsub :
        insert (⟨0, hn0⟩ : Fin n)
          (Finset.univ.filter (fun j : Fin n ↦ (⟨0, hn0⟩ : Fin n) < j ∧ B j = true)) ⊆
        (Finset.univ.filter (· < i)) ∪ (Finset.univ.filter (fun j : Fin n ↦ i < j ∧
          B j = true)) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union] at hj ⊢
      rcases hj with rfl | ⟨_, hBj⟩
      · exact .inl hi0
      · rcases lt_trichotomy j i with h1 | rfl | h2
        · exact .inl h1
        · simp [hBi] at hBj
        · exact .inr ⟨h2, hBj⟩
    have h0nm : (⟨0, hn0⟩ : Fin n) ∉
        Finset.univ.filter (fun j : Fin n ↦ (⟨0, hn0⟩ : Fin n) < j ∧ B j = true) := by simp
    have h1 : P.r ⟨0, hn0⟩ +
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (⟨0, hn0⟩ : Fin n) < j ∧ B j = true),
            (P.r j - P.c j) =
        ∑ j ∈ insert (⟨0, hn0⟩ : Fin n)
          (Finset.univ.filter (fun j : Fin n ↦ (⟨0, hn0⟩ : Fin n) < j ∧ B j = true)),
            (P.r j - P.c j) := by rw [Finset.sum_insert h0nm, hP.hc_zero, sub_zero]
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun x ↦ P.r x - P.c x)
      fun x _ _ ↦ hrc_nn x
    have h3 := hunion_le (Finset.univ.filter (· < i))
      (Finset.univ.filter (fun j : Fin n ↦ i < j ∧ B j = true))
    have h4 : ∑ x ∈ Finset.univ.filter (· < i), (P.r x - P.c x) ≤
        ∑ x ∈ Finset.univ.filter (· < i), P.r x :=
      Finset.sum_le_sum fun x _ ↦ by linarith [hP.hc_nonneg x]
    linarith
  have hval_low_ub : ∀ j : Fin n, j < i →
      M.val π (.b j) ≤
        (∑ k ∈ Finset.univ.filter (· < i), P.r k) +
        (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k ∧ B k = true), (P.r k - P.c k)) := by
    intro j hji
    rw [(hval_low j hji).1]
    have hhi := (hvbW.1 j (hmin j hji)).2
    have hsub :
        Finset.univ.filter (fun k : Fin n ↦ j < k ∧ B k = true) ⊆
        ((Finset.univ.filter (· < i)).erase j) ∪
          (Finset.univ.filter (fun k : Fin n ↦ i < k ∧ B k = true)) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_erase] at hk ⊢
      rcases lt_trichotomy k i with h1 | rfl | h2
      · exact .inl ⟨ne_of_gt hk.1, h1⟩
      · simp [hBi] at hk
      · exact .inr ⟨h2, hk.2⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun x ↦ P.r x - P.c x)
      fun x _ _ ↦ hrc_nn x
    have h2 := hunion_le ((Finset.univ.filter (· < i)).erase j)
      (Finset.univ.filter (fun k : Fin n ↦ i < k ∧ B k = true))
    have h3 : P.r j + ∑ x ∈ (Finset.univ.filter (· < i)).erase j, (P.r x - P.c x) ≤
        ∑ x ∈ Finset.univ.filter (· < i), P.r x := by
      have hjmem : j ∈ Finset.univ.filter (· < i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩
      have hle : ∑ x ∈ (Finset.univ.filter (· < i)).erase j, (P.r x - P.c x) ≤
          ∑ x ∈ (Finset.univ.filter (· < i)).erase j, P.r x :=
        Finset.sum_le_sum fun x _ ↦ by linarith [hP.hc_nonneg x]
      have := Finset.add_sum_erase (Finset.univ.filter (· < i)) P.r hjmem
      linarith
    linarith
  have hw0_gap : ∀ j : Fin n, j < i → M.val π (.b j) + P.δMax < M.val π (.w 0) := fun j hji ↦ by
    rw [hval_w0, hval_bi]
    have hlo := (hvbW.2.2 i).1; have hub := hval_low_ub j hji
    have hrc := hP.hrewcost i
    have hle_n : ((n - i.val : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n i.val
    have := hP.hεMax_pos; nlinarith
  have hbit_val : ∀ j : Fin n, M.val π (fullBitEntry j) = M.val π (.b j) - P.c j := fun j ↦ by
    by_cases hj0 : 0 < j.val
    · rw [fullBitEntry_of_pos hj0]; exact hveq.2.2.2.2.1 ⟨j, hj0⟩
    · rw [fullBitEntry_of_zero (Nat.eq_zero_of_not_pos hj0)]
      have h0 : j = ⟨0, hn0⟩ := Fin.ext (by simp; omega)
      rw [h0, hP.hc_zero, sub_zero]
  have hval_b0_nn : 0 ≤ M.val π (.b ⟨0, hn0⟩) := by
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, hn0⟩ := Fin.ext hi0
      rw [← hi_eq, hval_bi]
      have hlo := (hvbW.2.2 i).1; have hrc := hP.hrewcost i
      have hsn : 0 ≤ ∑ y ∈ Finset.univ.filter (· < i), P.r y :=
        Finset.sum_nonneg fun y _ ↦ (hP.hr_pos y).le
      have hle_n : ((n - i.val : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n i.val
      have := hP.hεMax_pos; have := hP.hδMax_pos; have := hP.hc_nonneg i
      nlinarith [hsum_nn (Finset.univ.filter (fun j : Fin n ↦ i < j ∧ B j = true))]
    · have h0lt : (⟨0, hn0⟩ : Fin n) < i := Nat.pos_of_ne_zero hi0
      rw [(hval_low ⟨0, hn0⟩ h0lt).1]
      have hlo := (hvbW.1 ⟨0, hn0⟩ (hmin ⟨0, hn0⟩ h0lt)).1
      have hrc := hP.hrewcost ⟨0, hn0⟩; rw [hP.hc_zero, sub_zero] at hrc
      have hsn : 0 ≤ ∑ y ∈ Finset.univ.filter (· < (⟨0, hn0⟩ : Fin n)), P.r y :=
        Finset.sum_nonneg fun y _ ↦ (hP.hr_pos y).le
      have := hP.hδMax_pos; simp only [Nat.sub_zero] at hlo
      linarith [hsum_nn (Finset.univ.filter (fun j : Fin n ↦ (⟨0, hn0⟩ : Fin n) < j ∧ B j = true))]
  have hval_bk_notB : ∀ (k : Fin n) (hk : 0 < k.val), fullAddBit B i k = false →
      ∃ m : Fin (fullGadgetCount k.val + 1),
        fullBAct π k hk = some m ∧ M.val π (.b k) = M.val π (.b ⟨0, hn0⟩) + P.δ k m := by
    intro k hk hadd
    have hact := hP3.2.2.2.2.2 k hk; simp only [hadd, Bool.false_eq_true, ↓reduceIte] at hact
    obtain ⟨hm, heq⟩ := hact
    refine ⟨_, heq, ?_⟩
    rw [hveq.2.2.2.2.2.2.2.2.2.2 k hk, heq]
    have hpos : (if i.val = 0 then 2 else fullGadgetCount i.val + 2) ≠ 0 := by split_ifs <;> omega
    dsimp only; rw [ite_eq_right hpos]
  -- Helper: `val π (b_k) - c k < val π (w ℓ)` for `k > i, k ∉ B, ℓ ≤ k` (used for `w` and `c`!).
  have hnotB_lt_w_hi : ∀ (k ℓ : Fin n), i.val < k.val → fullAddBit B i k = false →
      i.val < ℓ.val → ℓ ≤ k → M.val π (.b k) - P.c k < M.val πW (.w ℓ.castSucc) := by
    intro k ℓ hki hadd _hℓi hℓk
    have hk0 : 0 < k.val := by omega
    obtain ⟨m, _, hvm⟩ := hval_bk_notB k hk0 hadd
    have hw_lo := (hvbW.2.1 ℓ).1
    have hsub :
        (Finset.univ.filter (fun x : Fin n ↦ i < x ∧ B x = true)) ⊆
        (Finset.univ.filter (· < k)) ∪ (Finset.univ.filter (fun x : Fin n ↦ ℓ ≤ x ∧
          B x = true)) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
      by_cases hlt : x < k
      · exact .inl hlt
      · exact .inr ⟨le_trans hℓk (not_lt.mp hlt), hx.2⟩
    have hcost := hP.hcost k hk0
    have hle_n : ((n - ℓ.val : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n ℓ.val
    have hδ := hP.hδ_le k m
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, hn0⟩ := Fin.ext hi0
      have hb0_eq' : M.val π (.b ⟨0, hn0⟩) = P.r ⟨0, hn0⟩ + M.val πW (.d i.succ) := by
        rw [← hi_eq, hval_bi]
      have hd_ub := (hvbW.2.2 i).2
      have _h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun x ↦ P.r x - P.c x)
        fun x _ _ ↦ hrc_nn x
      have h2 := hunion_le (Finset.univ.filter (· < k))
        (Finset.univ.filter (fun x : Fin n ↦ ℓ ≤ x ∧ B x = true))
      have hsub' :
          insert (⟨0, hn0⟩ : Fin n) (Finset.univ.filter (fun x : Fin n ↦ i < x ∧ B x = true)) ⊆
          (Finset.univ.filter (· < k)) ∪ (Finset.univ.filter (fun x : Fin n ↦ ℓ ≤ x ∧
            B x = true)) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union] at hx ⊢
        rcases hx with rfl | ⟨_, hBx⟩
        · exact .inl hk0
        · by_cases hlt : x < k
          · exact .inl hlt
          · exact .inr ⟨le_trans hℓk (not_lt.mp hlt), hBx⟩
      have h0nm : (⟨0, hn0⟩ : Fin n) ∉ Finset.univ.filter (fun x : Fin n ↦ i < x ∧ B x = true) := by
        simp [hi_eq]
      have h1' := Finset.sum_le_sum_of_subset_of_nonneg hsub' (f := fun x ↦ P.r x - P.c x)
        fun x _ _ ↦ hrc_nn x
      rw [Finset.sum_insert h0nm, hP.hc_zero, sub_zero] at h1'
      have h4 : ∑ x ∈ Finset.univ.filter (· < k), (P.r x - P.c x) ≤
          ∑ x ∈ Finset.univ.filter (· < k), P.r x :=
        Finset.sum_le_sum fun x _ ↦ by linarith [hP.hc_nonneg x]
      have := hP.hεMax_pos; nlinarith
    · have hb0_ub := hval_b0_ub_of_pos (Nat.pos_of_ne_zero hi0)
      have hsum_split : (∑ x ∈ Finset.univ.filter (· < i), P.r x) +
          (∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ i < x ∧ B x = true), (P.r x - P.c x)) ≤
          (∑ x ∈ Finset.univ.filter (· < k), P.r x) +
          (∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ ℓ ≤ x ∧ B x = true), (P.r x - P.c x)) := by
        have hdisj2 : Disjoint (Finset.univ.filter (· < i))
            (Finset.univ.filter (fun x : Fin n ↦ i < x ∧ x < k)) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact absurd (lt_trans h1 h2.1) (lt_irrefl _)
        have hsub_u : (Finset.univ.filter (· < i)) ∪ (Finset.univ.filter (fun x : Fin n ↦ i < x ∧
          x < k)) ⊆
            Finset.univ.filter (· < k) := fun x hx ↦ by
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rcases hx with h | h
          · exact lt_trans h hki
          · exact h.2
        have hsum_u := Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun x _ _ ↦ (hP.hr_pos x).le
        rw [Finset.sum_union hdisj2] at hsum_u
        have hsub_t : Finset.univ.filter (fun x : Fin n ↦ i < x ∧ B x = true) ⊆
            (Finset.univ.filter (fun x : Fin n ↦ i < x ∧ x < k)) ∪
            (Finset.univ.filter (fun x : Fin n ↦ ℓ ≤ x ∧ B x = true)) := fun x hx ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
          by_cases hlt : x < k
          · exact .inl ⟨hx.1, hlt⟩
          · exact .inr ⟨le_trans hℓk (not_lt.mp hlt), hx.2⟩
        have ht1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_t (f := fun x ↦ P.r x - P.c x)
          fun x _ _ ↦ hrc_nn x
        have ht2 := hunion_le (Finset.univ.filter (fun x : Fin n ↦ i < x ∧ x < k))
          (Finset.univ.filter (fun x : Fin n ↦ ℓ ≤ x ∧ B x = true))
        have ht3 : ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ i < x ∧ x < k), (P.r x - P.c x) ≤
            ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ i < x ∧ x < k), P.r x :=
          Finset.sum_le_sum fun x _ ↦ by linarith [hP.hc_nonneg x]
        linarith
      have := hP.hεMax_pos; nlinarith
  -- Now prove every component of `FullStrongInvariant (fullNextBits B i) π'`!
  refine ⟨⟨fun k ↦ ?_, fun k ↦ ?_, fun hn ↦ ?_, fun k hk ↦ ?_⟩, fun k hk hnext_k ↦ ?_⟩
  · -- `c_k` and `d_k`
    constructor
    · rcases lt_trichotomy k i with hlt | rfl | hgt
      · -- `k < i`: `c_k` switches from `true` to `false` (`fullNextBits B i k = false`)!
        rw [fullNextBits_of_lt B hlt]
        have hC : fullCAct π k = true := by
          rw [(hP3.2.2.1 k).1, fullAddBit_of_ne B (ne_of_lt hlt), hmin k hlt]
        have hgt_c : M.val π (.c k.castSucc) < M.appeal π (.c k.castSucc) (mkFullCAct k false) := by
          rw [(fullMDP_appeal hP π).2.2.2.2.2.2.2.2.2.2.1 k, hveq.2.2.2.2.2.2.2.1 k, hC]
          simp only [↓reduceIte]
          have hks : k.succ = (⟨k.val + 1, lt_of_le_of_lt hlt i.isLt⟩ : Fin n).castSucc :=
            Fin.ext rfl
          have hkle : k.val + 1 ≤ i.val := by change k.val < i.val at hlt; omega
          rw [hks, hval_w_le ⟨k.val + 1, lt_of_le_of_lt hlt i.isLt⟩ hkle, ← hval_w0]
          have := hw0_gap k hlt; have := hP.hc_nonneg k; have := hP.hεc_pos k; have := hP.hδMax_pos
          linarith
        have hsw : M.Switchable π (.c k.castSucc) :=
          (AbsorbingMDP.switchable_iff ..).mpr ⟨by simp [M], _, hgt_c⟩
        have hmax := (hstep (.c k.castSucc)).2 hsw (mkFullCAct k false)
        cases hnext : fullCAct π' k with
        | false => rfl
        | true =>
          rw [← fullCAct_mk π' k, hnext, ← hC, fullCAct_mk, hπ.appeal_self] at hmax; linarith
      · -- `k = i`: `c_i` stays `true` (`fullNextBits B i i = true`)!
        rw [fullNextBits_self]
        have hC : fullCAct π k = true := by rw [(hP3.2.2.1 k).1, fullAddBit_self]
        have hnot : ¬M.Switchable π (.c k.castSucc) := by
          rw [AbsorbingMDP.switchable_iff]; rintro ⟨_, a, ha⟩
          obtain ⟨ca, rfl⟩ := exists_eq_mkFullCAct k a
          cases ca with
          | true => rw [← hC, fullCAct_mk, hπ.appeal_self] at ha; exact absurd ha (lt_irrefl _)
          | false =>
            rw [(fullMDP_appeal hP π).2.2.2.2.2.2.2.2.2.2.1 k, hveq.2.2.2.2.2.2.2.1 k, hC] at ha
            simp only [↓reduceIte] at ha
            rw [hval_bi, hw_hi k.succ (by simp [Fin.val_succ])] at ha
            have hdw : M.val πW (.w k.succ) - 2 * P.εMax ≤ M.val πW (.d k.succ) :=
              val_d_ge_w hP hW k
            linarith [hP.hεc_le k, hP.h4eps k, hP.hεMax_pos]
        rw [fullCAct_congr k ((hstep (.c k.castSucc)).1 hnot)]; exact hC
      · -- `i < k`: `c_k` stays `B k` (`fullNextBits B i k = B k`)!
        have hne : k ≠ i := ne_of_gt hgt
        rw [fullNextBits_of_gt B hgt]
        have hnot : ¬M.Switchable π (.c k.castSucc) := by
          have hswW :=
            (lemma_switchable hP hW (.c k.castSucc)).not.mpr (by rintro ⟨_, h, _⟩; cases h)
          rw [AbsorbingMDP.switchable_iff] at hswW ⊢; rintro ⟨_, a, ha⟩
          obtain ⟨ca, rfl⟩ := exists_eq_mkFullCAct k a
          cases ca with
          | false =>
            rw [(fullMDP_appeal hP π).2.2.2.2.2.2.2.2.2.2.1 k,
              hc_hi k.castSucc (by change i.val < k.val at hgt; simp; omega),
              hw_hi k.succ (by change i.val < k.val at hgt; simp [Fin.val_succ]; omega)] at ha
            exact hswW ⟨by simp, mkFullCAct k false, by
              rwa [(fullMDP_appeal hP πW).2.2.2.2.2.2.2.2.2.2.1 k]⟩
          | true =>
            cases hBk : B k with
            | true =>
              have hC : fullCAct π k = true := by
                rw [(hP3.2.2.1 k).1, fullAddBit_of_ne B hne, hBk]
              rw [← hC, fullCAct_mk, hπ.appeal_self] at ha; exact absurd ha (lt_irrefl _)
            | false =>
              have hC : fullCAct π k = false := by
                rw [(hP3.2.2.1 k).1, fullAddBit_of_ne B hne, hBk]
              rw [(fullMDP_appeal hP π).2.2.2.2.2.2.2.2.2.2.2.1 k, hbit_val,
                hveq.2.2.2.2.2.2.2.1 k, hC] at ha
              simp only [Bool.false_eq_true, ↓reduceIte] at ha
              rw [hw_hi k.succ (by change i.val < k.val at hgt; simp [Fin.val_succ]; omega)] at ha
              have hadd : fullAddBit B i k = false := by rw [fullAddBit_of_ne B hne, hBk]
              by_cases hk1 : k.val + 1 < n
              · let k1 : Fin n := ⟨k.val + 1, hk1⟩
                have hs : k.succ = k1.castSucc := Fin.ext rfl
                rw [hs] at ha
                have hk0 : 0 < k.val := by change i.val < k.val at hgt; omega
                obtain ⟨m, _, hvm⟩ := hval_bk_notB k hk0 hadd
                have hw_lo := (hvbW.2.1 k1).1
                have hcost := hP.hcost k hk0
                have hle_n : ((n - k1.val : ℕ) : ℝ) ≤ (n : ℝ) := by
                  exact_mod_cast Nat.sub_le n k1.val
                have hδ := hP.hδ_le k m
                have hsub_t : Finset.univ.filter (fun x : Fin n ↦ i < x ∧ B x = true) ⊆
                    (Finset.univ.filter (fun x : Fin n ↦ i < x ∧ x < k)) ∪
                    (Finset.univ.filter (fun x : Fin n ↦ k1 ≤ x ∧ B x = true)) := fun x hx ↦ by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
                  rcases lt_trichotomy x k with h1 | rfl | h2
                  · exact .inl ⟨hx.1, h1⟩
                  · simp [hBk] at hx
                  · have _hlt_kx : k.val < x.val := h2
                    exact .inr ⟨by change k.val + 1 ≤ x.val; omega, hx.2⟩
                have ht1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_t (f :=
                  fun x ↦ P.r x - P.c x)
                  fun x _ _ ↦ hrc_nn x
                have ht2 := hunion_le (Finset.univ.filter (fun x : Fin n ↦ i < x ∧ x < k))
                  (Finset.univ.filter (fun x : Fin n ↦ k1 ≤ x ∧ B x = true))
                have ht3 : ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ i < x ∧
                  x < k), (P.r x - P.c x) ≤
                    ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ i < x ∧ x < k), P.r x :=
                  Finset.sum_le_sum fun x _ ↦ by linarith [hP.hc_nonneg x]
                by_cases hi0 : i.val = 0
                · have hi_eq : i = ⟨0, hn0⟩ := Fin.ext hi0
                  have hb0_eq' : M.val π (.b ⟨0, hn0⟩) = P.r ⟨0, hn0⟩ + M.val πW (.d i.succ) := by
                    rw [← hi_eq, hval_bi]
                  have hd_ub := (hvbW.2.2 i).2
                  have _hdisj0 : Disjoint (Finset.univ.filter (fun x : Fin n ↦ i < x ∧ x < k))
                      ({⟨0, hn0⟩} : Finset (Fin n)) := by
                    rw [Finset.disjoint_singleton_right]
                    simp [hi_eq]
                  have hsub0 : insert (⟨0, hn0⟩ : Fin n)
                      (Finset.univ.filter (fun x : Fin n ↦ i < x ∧ x < k)) ⊆
                      Finset.univ.filter (· < k) := fun x hx ↦ by
                    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
                      true_and] at hx ⊢
                    rcases hx with rfl | h
                    · exact hk0
                    · exact h.2
                  have h0nm : (⟨0, hn0⟩ : Fin n) ∉
                      Finset.univ.filter (fun x : Fin n ↦ i < x ∧ x < k) := by simp [hi_eq]
                  have hsum0 :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub0 fun x _ _ ↦ (hP.hr_pos x).le
                  rw [Finset.sum_insert h0nm] at hsum0
                  have := hP.hεMax_pos; have := hP.hεc_pos k; nlinarith
                · have hb0_ub := hval_b0_ub_of_pos (Nat.pos_of_ne_zero hi0)
                  have hdisj2 : Disjoint (Finset.univ.filter (· < i))
                      (Finset.univ.filter (fun x : Fin n ↦ i < x ∧ x < k)) := by
                    rw [Finset.disjoint_left]; intro x h1 h2
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                    exact absurd (lt_trans h1 h2.1) (lt_irrefl _)
                  have hsub_u : (Finset.univ.filter (· < i)) ∪
                      (Finset.univ.filter (fun x : Fin n ↦ i < x ∧ x < k)) ⊆
                      Finset.univ.filter (· < k) := fun x hx ↦ by
                    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                      true_and] at hx ⊢
                    rcases hx with h | h
                    · exact lt_trans h hgt
                    · exact h.2
                  have hsum_u :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun x _ _ ↦ (hP.hr_pos x).le
                  rw [Finset.sum_union hdisj2] at hsum_u
                  have := hP.hεMax_pos; have := hP.hεc_pos k; nlinarith
              · have hl : k.succ = Fin.last n :=
                  Fin.ext (by simp [Fin.val_succ, Fin.val_last]; have := k.isLt; omega)
                rw [hl, hveqW.2.1] at ha
                have hk0 : 0 < k.val := by change i.val < k.val at hgt; omega
                obtain ⟨m, _, hvm⟩ := hval_bk_notB k hk0 hadd
                have hcost := hP.hcost k hk0; have hδ := hP.hδ_le k m
                have hsub_t : Finset.univ.filter (fun x : Fin n ↦ i < x ∧ B x = true) ⊆
                    Finset.univ.filter (fun x : Fin n ↦ i < x ∧ x < k) := fun x hx ↦ by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                  have hne : x ≠ k := fun h ↦ by rw [h] at hx; simp [hBk] at hx
                  have hnv : x.val ≠ k.val := fun h ↦ hne (Fin.ext h)
                  have := x.isLt; exact ⟨hx.1, by change x.val < k.val; omega⟩
                have ht1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_t (f :=
                  fun x ↦ P.r x - P.c x)
                  fun x _ _ ↦ hrc_nn x
                have ht3 : ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ i < x ∧
                  x < k), (P.r x - P.c x) ≤
                    ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ i < x ∧ x < k), P.r x :=
                  Finset.sum_le_sum fun x _ ↦ by linarith [hP.hc_nonneg x]
                by_cases hi0 : i.val = 0
                · have hi_eq : i = ⟨0, hn0⟩ := Fin.ext hi0
                  have hb0_eq' : M.val π (.b ⟨0, hn0⟩) = P.r ⟨0, hn0⟩ + M.val πW (.d i.succ) := by
                    rw [← hi_eq, hval_bi]
                  have hd_ub := (hvbW.2.2 i).2
                  have hsub0 : insert (⟨0, hn0⟩ : Fin n)
                      (Finset.univ.filter (fun x : Fin n ↦ i < x ∧ x < k)) ⊆
                      Finset.univ.filter (· < k) := fun x hx ↦ by
                    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
                      true_and] at hx ⊢
                    rcases hx with rfl | h
                    · exact hk0
                    · exact h.2
                  have h0nm : (⟨0, hn0⟩ : Fin n) ∉
                      Finset.univ.filter (fun x : Fin n ↦ i < x ∧ x < k) := by simp [hi_eq]
                  have hsum0 :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub0 fun x _ _ ↦ (hP.hr_pos x).le
                  rw [Finset.sum_insert h0nm] at hsum0
                  have := hP.hεMax_pos; have := hP.hεc_pos k; nlinarith
                · have hb0_ub := hval_b0_ub_of_pos (Nat.pos_of_ne_zero hi0)
                  have hdisj2 : Disjoint (Finset.univ.filter (· < i))
                      (Finset.univ.filter (fun x : Fin n ↦ i < x ∧ x < k)) := by
                    rw [Finset.disjoint_left]; intro x h1 h2
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                    exact absurd (lt_trans h1 h2.1) (lt_irrefl _)
                  have hsub_u : (Finset.univ.filter (· < i)) ∪
                      (Finset.univ.filter (fun x : Fin n ↦ i < x ∧ x < k)) ⊆
                      Finset.univ.filter (· < k) := fun x hx ↦ by
                    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                      true_and] at hx ⊢
                    rcases hx with h | h
                    · exact lt_trans h hgt
                    · exact h.2
                  have hsum_u :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun x _ _ ↦ (hP.hr_pos x).le
                  rw [Finset.sum_union hdisj2] at hsum_u
                  have := hP.hεMax_pos; have := hP.hεc_pos k; nlinarith
        rw [fullCAct_congr k ((hstep (.c k.castSucc)).1 hnot), (hP3.2.2.1 k).1,
          fullAddBit_of_ne B hne]
    · -- `d_k`
      rcases lt_trichotomy k i with hlt | rfl | hgt
      · -- `k < i`: `d_k` switches `true → false`!
        rw [fullNextBits_of_lt B hlt]
        have hD : fullDAct π k = true := by rw [(hP3.2.2.1 k).2, hmin k hlt]
        have hgt_d : M.val π (.d k.castSucc) < M.appeal π (.d k.castSucc) (mkFullDAct k false) := by
          rw [(fullMDP_appeal hP π).2.2.2.2.2.2.2.2.2.2.2.2.2.1 k,
            hveq.2.2.2.2.2.2.2.2.1 k, hD, hveq.2.2.2.2.2.2.2.1 k]
          have hC : fullCAct π k = true := by
            rw [(hP3.2.2.1 k).1, fullAddBit_of_ne B (ne_of_lt hlt), hmin k hlt]
          rw [hC]; simp only [↓reduceIte]
          have hks : k.succ = (⟨k.val + 1, lt_of_le_of_lt hlt i.isLt⟩ : Fin n).castSucc :=
            Fin.ext rfl
          have hkle : k.val + 1 ≤ i.val := by change k.val < i.val at hlt; omega
          rw [hks, hval_w_le ⟨k.val + 1, lt_of_le_of_lt hlt i.isLt⟩ hkle, ← hval_w0]
          have := hw0_gap k hlt; have := hP.hc_nonneg k; have := hP.hεc_pos k
          have := hP.hεd_pos k; have := hP.hδMax_pos; linarith
        have hsw : M.Switchable π (.d k.castSucc) :=
          (AbsorbingMDP.switchable_iff ..).mpr ⟨by simp [M], _, hgt_d⟩
        have hmax := (hstep (.d k.castSucc)).2 hsw (mkFullDAct k false)
        cases hnext : fullDAct π' k with
        | false => rfl
        | true =>
          rw [← fullDAct_mk π' k, hnext, ← hD, fullDAct_mk, hπ.appeal_self] at hmax; linarith
      · -- `k = i`: `d_i` switches `false → true`!
        rw [fullNextBits_self]
        have hD : fullDAct π k = false := by rw [(hP3.2.2.1 k).2, hBi]
        have hC : fullCAct π k = true := by rw [(hP3.2.2.1 k).1, fullAddBit_self]
        have hgt_d : M.val π (.d k.castSucc) < M.appeal π (.d k.castSucc) (mkFullDAct k true) := by
          rw [(fullMDP_appeal hP π).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k,
            hveq.2.2.2.2.2.2.2.2.1 k, hD, hveq.2.2.2.2.2.2.2.1 k, hC]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hval_bi, hw_hi k.succ (by simp [Fin.val_succ])]
          have hdw : M.val πW (.w k.succ) - 2 * P.εMax ≤ M.val πW (.d k.succ) :=
            val_d_ge_w hP hW k
          linarith [hP.hεc_le k, hP.hεd_le k, hP.h4eps k, hP.hεMax_pos]
        have hsw : M.Switchable π (.d k.castSucc) :=
          (AbsorbingMDP.switchable_iff ..).mpr ⟨by simp [M], _, hgt_d⟩
        have hmax := (hstep (.d k.castSucc)).2 hsw (mkFullDAct k true)
        cases hnext : fullDAct π' k with
        | true => rfl
        | false =>
          rw [← fullDAct_mk π' k, hnext, ← hD, fullDAct_mk, hπ.appeal_self] at hmax; linarith
      · -- `i < k`: `d_k` stays `B k`!
        rw [fullNextBits_of_gt B hgt]
        have hnot : ¬M.Switchable π (.d k.castSucc) := by
          have hswW :=
            (lemma_switchable hP hW (.d k.castSucc)).not.mpr (by rintro ⟨_, h, _⟩; cases h)
          rw [AbsorbingMDP.switchable_iff] at hswW ⊢; rintro ⟨_, a, ha⟩
          obtain ⟨ca, rfl⟩ := exists_eq_mkFullDAct k a
          cases ca with
          | false =>
            rw [(fullMDP_appeal hP π).2.2.2.2.2.2.2.2.2.2.2.2.2.1 k,
              hd_hi k.castSucc (by change i.val < k.val at hgt; simp; omega),
              hw_hi k.succ (by change i.val < k.val at hgt; simp [Fin.val_succ]; omega)] at ha
            exact hswW ⟨by simp, mkFullDAct k false, by
              rwa [(fullMDP_appeal hP πW).2.2.2.2.2.2.2.2.2.2.2.2.2.1 k]⟩
          | true =>
            rw [(fullMDP_appeal hP π).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k,
              hd_hi k.castSucc (by change i.val < k.val at hgt; simp; omega),
              hc_hi k.castSucc (by change i.val < k.val at hgt; simp; omega)] at ha
            exact hswW ⟨by simp, mkFullDAct k true, by
              rwa [(fullMDP_appeal hP πW).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k]⟩
        rw [fullDAct_congr k ((hstep (.d k.castSucc)).1 hnot)]; exact (hP3.2.2.1 k).2
  · -- `w_k` is NOT switchable anywhere!
    have hnot : ¬M.Switchable π (.w k.castSucc) := by
      by_cases hki : k.val ≤ i.val
      · rw [AbsorbingMDP.switchable_iff]; rintro ⟨_, a, ha⟩
        obtain ⟨ca, rfl⟩ := exists_eq_mkFullWAct k a
        rw [hval_w_le k hki] at ha
        cases ca with
        | none =>
          rw [(fullMDP_appeal hP π).2.1 k, hveq.1] at ha
          have hpos : 0 < M.val π (.b i) - P.c i := by
            rw [hval_bi]
            have hlo := (hvbW.2.2 i).1; have hrc := hP.hrewcost i
            have hsn : 0 ≤ ∑ y ∈ Finset.univ.filter (· < i), P.r y :=
              Finset.sum_nonneg fun y _ ↦ (hP.hr_pos y).le
            have hle_n : ((n - i.val : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n i.val
            have := hP.hεMax_pos; have := hP.hδMax_pos
            nlinarith [hsum_nn (Finset.univ.filter (fun j : Fin n ↦ i < j ∧ B j = true))]
          linarith
        | some ℓ =>
          rw [(fullMDP_appeal hP π).1 k ℓ, hbit_val] at ha
          rcases lt_trichotomy ℓ.1 i with hlt | heq | hgt
          · have := hw0_gap ℓ.1 hlt; rw [hval_w0] at this
            have := hP.hc_nonneg ℓ.1; have := hP.hδMax_pos; linarith
          · rw [heq] at ha; exact absurd ha (lt_irrefl _)
          · cases hBℓ : B ℓ.1 with
            | true =>
              rw [hb_hi ℓ.1 (by change i.val < ℓ.1.val at hgt; omega) hBℓ, hval_bi] at ha
              have hlo := (hvbW.2.2 i).1; have hhi := (hvbW.1 ℓ.1 hBℓ).2
              have hsub :
                  insert ℓ.1 (Finset.univ.filter (fun j : Fin n ↦ ℓ.1 < j ∧ B j = true)) ⊆
                  Finset.univ.filter (fun j : Fin n ↦ i < j ∧ B j = true) := fun j hj ↦ by
                simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                rcases hj with rfl | ⟨hgt', hBj⟩
                · exact ⟨hgt, hBℓ⟩
                · exact ⟨lt_trans hgt hgt', hBj⟩
              have hnm : ℓ.1 ∉ Finset.univ.filter (fun j : Fin n ↦ ℓ.1 < j ∧ B j = true) := by simp
              have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun x ↦ P.r x - P.c x)
                fun x _ _ ↦ hrc_nn x
              rw [Finset.sum_insert hnm] at h1
              have hrc := hP.hrewcost i
              have hsn : 0 ≤ ∑ y ∈ Finset.univ.filter (· < i), P.r y :=
                Finset.sum_nonneg fun y _ ↦ (hP.hr_pos y).le
              have hle_n : ((n - i.val : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n i.val
              have := hP.hεMax_pos; have := hP.hδMax_pos; nlinarith
            | false =>
              have hadd : fullAddBit B i ℓ.1 = false := by
                rw [fullAddBit_of_ne B (ne_of_gt hgt), hBℓ]
              have hlt := hnotB_lt_w_hi ℓ.1 ℓ.1 hgt hadd hgt le_rfl
              have hhi := (hvbW.2.1 ℓ.1).2
              have hlo := (hvbW.2.2 i).1
              have hsub : Finset.univ.filter (fun j : Fin n ↦ ℓ.1 ≤ j ∧ B j = true) ⊆
                  Finset.univ.filter (fun j : Fin n ↦ i < j ∧ B j = true) := fun j hj ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                exact ⟨lt_of_lt_of_le hgt hj.1, hj.2⟩
              have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun x ↦ P.r x - P.c x)
                fun x _ _ ↦ hrc_nn x
              rw [hval_bi] at ha
              have hrc := hP.hrewcost i
              have hsn : 0 ≤ ∑ y ∈ Finset.univ.filter (· < i), P.r y :=
                Finset.sum_nonneg fun y _ ↦ (hP.hr_pos y).le
              have hle_n : ((n - i.val : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n i.val
              have := hP.hεMax_pos; have := hP.hδMax_pos; nlinarith
      · have hswW := (lemma_switchable hP hW (.w k.castSucc)).not.mpr (by rintro ⟨_, h, _⟩; cases h)
        rw [AbsorbingMDP.switchable_iff] at hswW ⊢; rintro ⟨_, a, ha⟩
        obtain ⟨ca, rfl⟩ := exists_eq_mkFullWAct k a
        cases ca with
        | none =>
          rw [(fullMDP_appeal hP π).2.1 k, hw_hi k.castSucc (by simp; omega), hveq.1] at ha
          exact hswW ⟨by simp, mkFullWAct k none, by
            rwa [(fullMDP_appeal hP πW).2.1 k, hveqW.1]⟩
        | some ℓ =>
          rw [(fullMDP_appeal hP π).1 k ℓ, hbit_val, hw_hi k.castSucc (by simp; omega)] at ha
          have hℓi : i.val < ℓ.1.val := by have : k.val ≤ ℓ.1.val := ℓ.2; omega
          cases hBℓ : B ℓ.1 with
          | true =>
            rw [hb_hi ℓ.1 (by omega) hBℓ] at ha
            exact hswW ⟨by simp, mkFullWAct k (some ℓ), by
              rw [(fullMDP_appeal hP πW).1 k ℓ]
              have hbitW : M.val πW (fullBitEntry ℓ.1) = M.val πW (.b ℓ.1) - P.c ℓ.1 := by
                rw [fullBitEntry_of_pos (by omega)]; exact hveqW.2.2.2.2.1 ⟨ℓ.1, by omega⟩
              rwa [hbitW]⟩
          | false =>
            have hadd : fullAddBit B i ℓ.1 = false := by
              rw [fullAddBit_of_ne B (show ℓ.1 ≠ i from fun h ↦ by rw [h] at hℓi; omega), hBℓ]
            linarith [hnotB_lt_w_hi ℓ.1 k hℓi hadd (by omega) ℓ.2]
    rw [fullWAct_congr k ((hstep (.w k.castSucc)).1 hnot)]
    by_cases hki : k.val ≤ i.val
    · have hw := hP3.2.2.2.1 k; simp only [hki, ↓reduceDIte] at hw; rw [hw]
      exact ⟨fullNextBits_self B i, fun j _ hji ↦ fullNextBits_of_lt B hji⟩
    · have hw := hP3.2.2.2.1 k; simp only [hki, ↓reduceDIte] at hw
      cases hwa : fullWAct π k with
      | none =>
        rw [hwa] at hw; dsimp only at hw ⊢
        intro j hkj
        have hgt : i < j := by change i.val < j.val; have : k.val ≤ j.val := hkj; omega
        rw [fullNextBits_of_gt B hgt, hw j hkj]
      | some ℓ =>
        rw [hwa] at hw; dsimp only at hw ⊢
        have hℓgt : i < ℓ.1 := by change i.val < ℓ.1.val; have : k.val ≤ ℓ.1.val := ℓ.2; omega
        refine ⟨by rw [fullNextBits_of_gt B hℓgt, hw.1], fun j hkj hlt ↦ ?_⟩
        have hjgt : i < j := by change i.val < j.val; have : k.val ≤ j.val := hkj; omega
        rw [fullNextBits_of_gt B hjgt, hw.2 j hkj hlt]
  · -- `b_0`: stays `true` if `i = 0`, switches `true → false` if `i > 0`!
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, hn⟩ := Fin.ext hi0
      rw [hi_eq, fullNextBits_self]
      have hnot : ¬M.Switchable π (.b ⟨0, hn⟩) := by
        rw [AbsorbingMDP.switchable_iff]; rintro ⟨_, a, ha⟩
        obtain ⟨ca, hca⟩ := exists_eq_mkFullB0Act hn a
        rw [hca] at ha
        cases ca with
        | true => rw [← hP3.2.2.2.2.1 hn, fullB0Act_mk,
          hπ.appeal_self] at ha; exact absurd ha (lt_irrefl _)
        | false =>
          rw [(fullMDP_appeal hP π).2.2.2.2.2.2.2.2.1 hn, hveq.2.2.2.2.2.2.2.2.2.1 hn,
            hP3.2.2.2.2.1 hn] at ha
          simp only [↓reduceIte] at ha
          rw [hw_hi ⟨1, by omega⟩ (by simp [hi0]), hd_hi ⟨1, by omega⟩ (by simp [hi0])] at ha
          have hs1 : (⟨1, by omega⟩ : Fin (n + 1)) = (⟨0, hn⟩ : Fin n).succ :=
            Fin.ext (by simp)
          rw [hs1] at ha
          have hdw : M.val πW (.w (⟨0, hn⟩ : Fin n).succ) - 2 * P.εMax ≤
              M.val πW (.d (⟨0, hn⟩ : Fin n).succ) := val_d_ge_w hP hW ⟨0, hn⟩
          dsimp only [M] at hdw
          linarith [hP.h4eps ⟨0, hn⟩, hP.hc_zero hn, hP.hεMax_pos]
      rw [fullB0Act_congr hn ((hstep (.b ⟨0, hn⟩)).1 hnot)]; exact hP3.2.2.2.2.1 hn
    · have h0lt : (⟨0, hn⟩ : Fin n) < i := Nat.pos_of_ne_zero hi0
      rw [fullNextBits_of_lt B h0lt]
      have hgt0 : M.val π (.b ⟨0, hn⟩) < M.appeal π (.b ⟨0, hn⟩) (mkFullB0Act hn false) := by
        rw [(fullMDP_appeal hP π).2.2.2.2.2.2.2.2.1 hn]
        have h1lt : 1 < n := by have := i.isLt; omega
        have h1eq' : (⟨1, by omega⟩ : Fin (n + 1)) = (⟨1, h1lt⟩ : Fin n).castSucc := Fin.ext rfl
        rw [h1eq', hval_w_le ⟨1, h1lt⟩ (by dsimp; omega), ← hval_w0]
        linarith [hw0_gap ⟨0, hn⟩ h0lt, hP.hδMax_pos]
      have hsw : M.Switchable π (.b ⟨0, hn⟩) :=
        (AbsorbingMDP.switchable_iff ..).mpr ⟨by simp [M], _, hgt0⟩
      have hmax := (hstep (.b ⟨0, hn⟩)).2 hsw (mkFullB0Act hn false)
      cases hnext : fullB0Act hn π' with
      | false => rfl
      | true =>
        rw [← fullB0Act_mk hn π', hnext, ← hP3.2.2.2.2.1 hn, fullB0Act_mk, hπ.appeal_self] at hmax
        linarith
  · -- `b_k` (`k > 0`) for `FullWeakInvariant`
    have hb := full_phase3_b_step hP hP3 hW hπ hstep hd_hi hval_bi hval_w0
      hval_b0_ub_of_pos hw0_gap hval_b0_nn hval_bk_notB k hk
    cases hnb : fullNextBits B i k with
    | true => simpa [hnb] using hb
    | false =>
      simp only [hnb, Bool.false_eq_true, ↓reduceIte] at hb ⊢
      exact ⟨_, hb⟩
  · -- Strong-invariant synchronization condition on `fullNextBits B i`!
    have hb := full_phase3_b_step hP hP3 hW hπ hstep hd_hi hval_bi hval_w0
      hval_b0_ub_of_pos hw0_gap hval_b0_nn hval_bk_notB k hk
    simp only [hnext_k, Bool.false_eq_true, ↓reduceIte] at hb
    rw [hb]; congr 1; apply Fin.ext; dsimp only
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩ := Fin.ext hi0
      rw [hi_eq, fullNextBits_self]; simp
    · have h0lt : (⟨0, lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩ : Fin n) < i :=
        Nat.pos_of_ne_zero hi0
      rw [fullNextBits_of_lt B h0lt]; simp [hi0]

end Papers.arxiv_2212_00083
