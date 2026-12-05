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

public import Papers.arxiv_2212_00083.FullGreedyValues

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2 (Part 1b): Switchability Lemma and Concrete Parameters

Continues `FullGreedyValues.lean` (`greedy.tex:215-452`):
* `val_d_ge_w`: under `FullWeakInvariant B π`, `val(d_{i+1}) ≥ val(w_{i+1}) - 2 ε_max` for all `i`.
* `lemma_switchable` (`lemma:switchable`): exact characterization of switchable states under the
  weak invariant (`Switchable π s ↔ ∃ i, s = .b i ∧ B i = false`).
* `fullConcreteParams`, `fullConcreteParams_good`: concrete Section 3.2 parameters and proof that
  they satisfy `FullGoodParams` for all `n ≥ 1`.
* `prop_cost_fails_at_one`: Case-1 compiling witness showing literal Proposition 6 fails at `i = 1`
  (`c(1) = 0`).
-/

public section

namespace Papers.arxiv_2212_00083

open PaperLib.Probability.Control

/-- **Proposition 9 (`prop:action1`, `greedy.tex:382-399`)** in parameterized form:
under `FullGoodParams P` and `FullWeakInvariant B π`, for any `i > 0` with `b_i = a^i_j`, `b_i` is
switchable and its unique highest-appeal action is `a^i_{j+1}` (`j < f(i)`) or `1` (`j = f(i)`). -/
theorem prop_action1 {n : ℕ} {P : FullParams n} (hP : FullGoodParams P)
    {B : Fin n → Bool} {π : AbsorbingMDP.Policy (FullState n) (FullAction n)}
    (hW : FullWeakInvariant B π) (i : Fin n) (hi : 0 < i.val)
    (j : Fin (fullGadgetCount i.val + 1)) (hact : fullBAct π i hi = some j) :
    let M := fullMDP P hP
    if hj : j.val < fullGadgetCount i.val then
      let j1 : Fin (fullGadgetCount i.val + 1) := ⟨j.val + 1, by omega⟩
      M.val π (.b i) < M.appeal π (.b i) (mkFullBAct i hi (some j1)) ∧
      ∀ a : FullAction n (.b i), a ≠ mkFullBAct i hi (some j1) →
        M.appeal π (.b i) a < M.appeal π (.b i) (mkFullBAct i hi (some j1))
    else
      M.val π (.b i) < M.appeal π (.b i) (mkFullBAct i hi none) ∧
      ∀ a : FullAction n (.b i), a ≠ mkFullBAct i hi none →
        M.appeal π (.b i) a < M.appeal π (.b i) (mkFullBAct i hi none) := by
  dsimp only
  set M := fullMDP P hP
  have hπ : M.IsProper π := fullMDP_isProper_of_weak hP hW
  split_ifs with hj
  · let j1 : Fin (fullGadgetCount i.val + 1) := ⟨j.val + 1, by omega⟩
    have hjlt : j < j1 := by change j.val < j.val + 1; omega
    have hδ_gt : 0 < P.δ i j1 - P.δ i j := sub_pos.mpr (hP.hδ_mono i hi hjlt)
    have hp1_pos : 0 < P.p i j1 := hP.hp_pos i j1 (by dsimp [j1]; omega)
    have happ_j1 : M.appeal π (.b i) (mkFullBAct i hi (some j1)) =
        M.val π (.b i) + P.p i j1 * (P.δ i j1 - P.δ i j) := by
      rw [show M = fullMDP P hP from rfl, lemma_delta hP hW i hi j j1 hact]; simp [j1]
    refine ⟨by rw [happ_j1]; nlinarith, fun a ha ↦ ?_⟩
    obtain ⟨ca, rfl⟩ := exists_eq_mkFullBAct i hi a
    cases ca with
    | none =>
      rw [(fullMDP_appeal hP π).2.2.2.2.2.1 i hi,
        (fullMDP_val_eqs hP hπ).2.2.2.2.2.1 ⟨i, hi⟩, happ_j1]
      have hd_ub := (prop_valbound hP hW).2.2 i |>.2
      have hsum_le :
          ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k ∧ B k = true), (P.r k - P.c k) ≤
          ∑ k ∈ Finset.univ.filter (i < ·), P.r k := by
        calc ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k ∧ B k = true), (P.r k - P.c k)
            ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k ∧ B k = true), P.r k :=
              Finset.sum_le_sum fun k _ ↦ by linarith [hP.hc_nonneg k]
          _ ≤ ∑ k ∈ Finset.univ.filter (i < ·), P.r k :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk.1)
                (fun k _ _ ↦ (hP.hr_pos k).le)
      have hvb_nn : 0 ≤ M.val π (.b i) := by
        have hvb := (fullMDP_val_eqs hP hπ).2.2.2.2.2.2.2.2.2.2 i hi
        rw [hact] at hvb; dsimp only at hvb
        have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
        have hwb := lemma_wb hn0 hP hW
        have h0_nn : 0 ≤ M.val π (.b ⟨0, hn0⟩) := by
          rw [hwb]
          have h0eq : (⟨0, hn0⟩ : Fin n).castSucc = 0 := Fin.ext rfl
          rw [← h0eq]
          have hlo := (prop_valbound hP hW).2.1 ⟨0, hn0⟩ |>.1
          cases hB0 : B ⟨0, hn0⟩ with
          | true =>
            have h0in : (⟨0, hn0⟩ : Fin n) ∈
                Finset.univ.filter (fun j : Fin n ↦ (⟨0, hn0⟩ : Fin n) ≤ j ∧ B j = true) := by
              simp [hB0]
            have hsum_ge : P.r ⟨0, hn0⟩ ≤
                ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (⟨0, hn0⟩ : Fin n) ≤ j ∧ B j = true),
                  (P.r j - P.c j) := by
              rw [← Finset.add_sum_erase _ _ h0in, hP.hc_zero, sub_zero]
              have : 0 ≤ ∑ x ∈ (Finset.univ.filter (fun j : Fin n ↦
                  (⟨0, hn0⟩ : Fin n) ≤ j ∧ B j = true)).erase ⟨0, hn0⟩, (P.r x - P.c x) :=
                Finset.sum_nonneg fun x _ ↦ by
                  have hrc := hP.hrewcost x
                  have hsn : 0 ≤ ∑ k ∈ Finset.univ.filter (· < x), P.r k :=
                    Finset.sum_nonneg fun k _ ↦ (hP.hr_pos k).le
                  have := hP.hεMax_pos; have := hP.hδMax_pos; nlinarith
              linarith
            have hrc0 := hP.hrewcost ⟨0, hn0⟩
            rw [hP.hc_zero, sub_zero] at hrc0
            have hsn : 0 ≤ ∑ k ∈ Finset.univ.filter (· < (⟨0, hn0⟩ : Fin n)), P.r k :=
              Finset.sum_nonneg fun k _ ↦ (hP.hr_pos k).le
            have := hP.hδMax_pos
            simp only [Nat.sub_zero] at hlo
            linarith
          | false =>
            have hw0 := (fullMDP_val_eqs hP hπ).2.2.2.2.2.2.1 ⟨0, hn0⟩
            rw [hw0]
            cases hwa : fullWAct π ⟨0, hn0⟩ with
            | none => exact le_rfl
            | some ℓ =>
              dsimp only
              have hspec := hW.2.1 ⟨0, hn0⟩; rw [hwa] at hspec; dsimp only at hspec
              have hlo' := (prop_valbound hP hW).1 ℓ.1 hspec.1 |>.1
              have hrc := hP.hrewcost ℓ.1
              have hsn : 0 ≤ ∑ k ∈ Finset.univ.filter (· < ℓ.1), P.r k :=
                Finset.sum_nonneg fun k _ ↦ (hP.hr_pos k).le
              have hsum_nn : 0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ℓ.1 < k ∧ B k = true),
                  (P.r k - P.c k) := Finset.sum_nonneg fun k _ ↦ by
                have hrc' := hP.hrewcost k
                have hsn' : 0 ≤ ∑ m ∈ Finset.univ.filter (· < k), P.r m :=
                  Finset.sum_nonneg fun m _ ↦ (hP.hr_pos m).le
                have := hP.hεMax_pos; have := hP.hδMax_pos; nlinarith
              have hle_n : ((n - ℓ.1.val : ℕ) : ℝ) ≤ (n : ℝ) := by
                exact_mod_cast Nat.sub_le n ℓ.1.val
              have := hP.hεMax_pos; have := hP.hδMax_pos
              nlinarith
        rw [hvb]; split_ifs with hj0
        · rwa [← hwb]
        · linarith [hP.hδ_nonneg i hi j]
      have hα := hP.hα_vs_gadget i hi j j1 hjlt
      have hαp := hP.hα_pos i
      nlinarith
    | some j' =>
      rw [lemma_delta hP hW i hi j j' hact, happ_j1]
      rcases lt_trichotomy j' j1 with hlt | rfl | hgt
      · rcases lt_or_eq_of_le (show j'.val ≤ j.val by
            have : j'.val < j.val + 1 := hlt; omega) with hlt' | heq'
        · have hδ_neg : P.δ i j' - P.δ i j < 0 := sub_neg.mpr (hP.hδ_mono i hi hlt')
          have hp_pos : 0 < (if j'.val = 0 then (1 : ℝ) else P.p i j') := by
            split_ifs with h0
            · norm_num
            · exact hP.hp_pos i j' (Nat.pos_of_ne_zero h0)
          have := mul_neg_of_pos_of_neg hp_pos hδ_neg
          nlinarith
        · have : j' = j := Fin.ext heq'
          subst this; rw [sub_self, mul_zero]; nlinarith
      · exact absurd rfl ha
      · have hj'0 : j'.val ≠ 0 := by have : j.val + 1 < j'.val := hgt; omega
        simp only [hj'0, ↓reduceIte]
        linarith [hP.haction1_step i hi j j1 j' hjlt hgt]
  · have hlast : j = Fin.last (fullGadgetCount i.val) :=
      Fin.ext (by simp [Fin.val_last]; have := j.isLt; omega)
    subst hlast
    obtain ⟨hgt, hlt_all⟩ := lemma_action1 hP hW i hi hact
    refine ⟨hgt, fun a ha ↦ ?_⟩
    obtain ⟨ca, rfl⟩ := exists_eq_mkFullBAct i hi a
    cases ca with
    | none => exact absurd rfl ha
    | some j' =>
      by_cases hjeq : j' = Fin.last (fullGadgetCount i.val)
      · rw [hjeq, ← hact, fullBAct_mk, hπ.appeal_self]; exact hgt
      · exact hlt_all j' hjeq

/-- Helper reused in `lemma_switchable` and Phase 2: under `FullWeakInvariant B π`,
`val(w_{i+1}) - 2 ε_max ≤ val(d_{i+1})` for every `i : Fin n`. -/
theorem val_d_ge_w {n : ℕ} {P : FullParams n} (hP : FullGoodParams P)
    {B : Fin n → Bool} {π : AbsorbingMDP.Policy (FullState n) (FullAction n)}
    (hW : FullWeakInvariant B π) (ii : Fin n) :
    let M := fullMDP P hP
    M.val π (.w ii.succ) - 2 * P.εMax ≤ M.val π (.d ii.succ) := by
  dsimp only
  set M := fullMDP P hP
  have hπ := fullMDP_isProper_of_weak hP hW
  have hveq := fullMDP_val_eqs hP hπ
  by_cases hi1 : ii.val + 1 < n
  · let i1 : Fin n := ⟨ii.val + 1, hi1⟩
    have hs : ii.succ = i1.castSucc := Fin.ext rfl
    rw [hs, hveq.2.2.2.2.2.2.2.2.1 i1, hveq.2.2.2.2.2.2.1 i1]
    cases hB1 : B i1 with
    | true =>
      have hD1 : fullDAct π i1 = true := by rw [(hW.1 i1).2, hB1]
      have hC1 : fullCAct π i1 = true := by rw [(hW.1 i1).1, hB1]
      rw [hD1, ite_eq_left rfl, hveq.2.2.2.2.2.2.2.1 i1, hC1, ite_eq_left rfl]
      have hspec := hW.2.1 i1
      cases hwa : fullWAct π i1 with
      | none =>
        rw [hwa] at hspec; dsimp only at hspec
        exact absurd (hspec i1 le_rfl) (by simp [hB1])
      | some ℓ =>
        dsimp only
        rw [hwa] at hspec; dsimp only at hspec
        have hℓ : ℓ.1 = i1 := by
          by_contra hne
          exact absurd (hspec.2 i1 le_rfl (lt_of_le_of_ne ℓ.2 (fun h ↦ hne h.symm)))
            (by simp [hB1])
        rw [hℓ]; linarith [hP.hεc_le i1, hP.hεd_le i1]
    | false =>
      have hD1 : fullDAct π i1 = false := by rw [(hW.1 i1).2, hB1]
      rw [hD1]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hi2 : ii.val + 2 < n
      · let i2 : Fin n := ⟨ii.val + 2, hi2⟩
        have hs2 : i1.succ = i2.castSucc := Fin.ext rfl
        rw [hs2, hveq.2.2.2.2.2.2.1 i2]
        have hs1 := hW.2.1 i1; have hs2' := hW.2.1 i2
        cases hw1 : fullWAct π i1 <;> cases hw2 : fullWAct π i2
        · linarith [hP.hεMax_pos]
        · rename_i ℓ2; rw [hw1] at hs1; rw [hw2] at hs2'; dsimp only at hs1 hs2'
          exact absurd (hs1 ℓ2.1 (le_trans (by change ii.val + 1 ≤ ii.val + 2; omega) ℓ2.2))
            (by simp [hs2'.1])
        · rename_i ℓ1; rw [hw1] at hs1; rw [hw2] at hs2'; dsimp only at hs1 hs2'
          have hne1 : ℓ1.1 ≠ i1 := fun h ↦ by rw [h] at hs1; simp [hB1] at hs1
          have hge2 : i2 ≤ ℓ1.1 := by
            change ii.val + 2 ≤ ℓ1.1.val
            have : ii.val + 1 ≤ ℓ1.1.val := ℓ1.2
            have : ℓ1.1.val ≠ ii.val + 1 := fun h ↦ hne1 (Fin.ext h)
            omega
          exact absurd (hs2' ℓ1.1 hge2) (by simp [hs1.1])
        · rename_i ℓ1 ℓ2; dsimp only; rw [hw1] at hs1; rw [hw2] at hs2'; dsimp only at hs1 hs2'
          have hne1 : ℓ1.1 ≠ i1 := fun h ↦ by rw [h] at hs1; simp [hB1] at hs1
          have hge2 : i2 ≤ ℓ1.1 := by
            change ii.val + 2 ≤ ℓ1.1.val
            have : ii.val + 1 ≤ ℓ1.1.val := ℓ1.2
            have : ℓ1.1.val ≠ ii.val + 1 := fun h ↦ hne1 (Fin.ext h)
            omega
          have heq : ℓ1.1 = ℓ2.1 := by
            rcases lt_trichotomy ℓ1.1 ℓ2.1 with hlt | heq | hgt
            · exact absurd (hs2'.2 ℓ1.1 hge2 hlt) (by simp [hs1.1])
            · exact heq
            · exact absurd (hs1.2 ℓ2.1
                (le_trans (by change ii.val + 1 ≤ ii.val + 2; omega) ℓ2.2) hgt) (by simp [hs2'.1])
          rw [heq]; linarith [hP.hεMax_pos]
      · have hl : i1.succ = Fin.last n :=
          Fin.ext (by simp [Fin.val_succ, Fin.val_last]; dsimp [i1]; have := ii.isLt; omega)
        rw [hl, hveq.2.1]
        cases hw1 : fullWAct π i1 with
        | none => linarith [hP.hεMax_pos]
        | some ℓ1 =>
          have hs1 := hW.2.1 i1; rw [hw1] at hs1; dsimp only at hs1
          have : ℓ1.1 = i1 := Fin.ext (by
            have := ℓ1.1.isLt; have : i1.val ≤ ℓ1.1.val := ℓ1.2; dsimp [i1] at *; omega)
          rw [this] at hs1; simp [hB1] at hs1
  · have hl : ii.succ = Fin.last n :=
      Fin.ext (by simp [Fin.val_succ, Fin.val_last]; have := ii.isLt; omega)
    rw [hl, hveq.2.1, hveq.2.2.2.1]
    linarith [hP.hεcTop_le, hP.hεdTop_le]

/-- **Lemma `lemma_switchable` (`lemma:switchable`, `greedy.tex:414-452`)**:
under `FullGoodParams P` and `FullWeakInvariant B π`, the set of switchable states is **exact**:
precisely `{ b_i | B i = false }`! -/
theorem lemma_switchable {n : ℕ} {P : FullParams n} (hP : FullGoodParams P)
    {B : Fin n → Bool} {π : AbsorbingMDP.Policy (FullState n) (FullAction n)}
    (hW : FullWeakInvariant B π) :
    let M := fullMDP P hP
    ∀ s : FullState n, M.Switchable π s ↔ ∃ i : Fin n, s = .b i ∧ B i = false := by
  dsimp only
  set M := fullMDP P hP
  have hπ := fullMDP_isProper_of_weak hP hW
  have hveq := fullMDP_val_eqs hP hπ
  have hvb := prop_valbound hP hW
  have hsum_nn : ∀ (S : Finset (Fin n)), 0 ≤ ∑ j ∈ S, (P.r j - P.c j) := fun S ↦
    Finset.sum_nonneg fun j _ ↦ by
      have hrc := hP.hrewcost j
      have hsn : 0 ≤ ∑ k ∈ Finset.univ.filter (· < j), P.r k :=
        Finset.sum_nonneg fun k _ ↦ (hP.hr_pos k).le
      have := hP.hεMax_pos; have := hP.hδMax_pos; nlinarith
  have hval_w_nn : ∀ i : Fin n, 0 ≤ M.val π (.w i.castSucc) := fun i ↦ by
    rw [hveq.2.2.2.2.2.2.1 i]
    cases hwa : fullWAct π i with
    | none => exact le_rfl
    | some ℓ =>
      have hspec := hW.2.1 i; rw [hwa] at hspec
      have hlo := (hvb.1 ℓ.1 hspec.1).1
      have hrc := hP.hrewcost ℓ.1
      have hsn : 0 ≤ ∑ k ∈ Finset.univ.filter (· < ℓ.1), P.r k :=
        Finset.sum_nonneg fun k _ ↦ (hP.hr_pos k).le
      have hle_n : ((n - ℓ.1.val : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n ℓ.1.val
      have := hP.hεMax_pos; have := hP.hδMax_pos
      nlinarith [hsum_nn (Finset.univ.filter (fun j : Fin n ↦ ℓ.1 < j ∧ B j = true))]
  have hrc_nn : ∀ x : Fin n, 0 ≤ P.r x - P.c x := fun x ↦ by
    have hrc := hP.hrewcost x
    have hsn : 0 ≤ ∑ y ∈ Finset.univ.filter (· < x), P.r y :=
      Finset.sum_nonneg fun y _ ↦ (hP.hr_pos y).le
    have : (0 : ℝ) ≤ 2 * (n : ℝ) * P.εMax := by have := hP.hεMax_pos; positivity
    linarith [hP.hδMax_pos]
  have hunion_le : ∀ (s₁ s₂ : Finset (Fin n)),
      ∑ x ∈ s₁ ∪ s₂, (P.r x - P.c x) ≤
        ∑ x ∈ s₁, (P.r x - P.c x) + ∑ x ∈ s₂, (P.r x - P.c x) := fun s₁ s₂ ↦ by
    have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := fun x ↦ P.r x - P.c x)
    have hnn := hsum_nn (s₁ ∩ s₂)
    linarith
  -- Helper: for any `j ∉ B` (`j > 0`), `val(b_j) - c(j) < val(w_k)` for ALL `k ≤ j`.
  have hnotB_lt_w : ∀ (k j : Fin n), k ≤ j → B j = false → 0 < j.val →
      M.val π (.b j) - P.c j < M.val π (.w k.castSucc) := by
    intro k j hkj hBj hj0
    have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
    have hact := hW.2.2.2 j hj0; simp only [hBj, Bool.false_eq_true, ↓reduceIte] at hact
    obtain ⟨m, hm⟩ := hact
    have hval_bj : M.val π (.b j) ≤ M.val π (.b ⟨0, hn0⟩) + P.δMax := by
      have := hveq.2.2.2.2.2.2.2.2.2.2 j hj0; rw [hm] at this; rw [this]; dsimp only
      split_ifs with hm0
      · rw [← lemma_wb hn0 hP hW]; linarith [hP.hδMax_pos]
      · linarith [hP.hδ_le j m]
    have hmax := prop_maxval hn0 hP hW
    have hwk_lo := (hvb.2.1 k).1
    have hsub_le :
        P.r ⟨0, hn0⟩ +
          ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ (⟨0, hn0⟩ : Fin n) < x ∧ B x = true),
            (P.r x - P.c x) ≤
        (∑ x ∈ Finset.univ.filter (· < j), P.r x) +
          (∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ k ≤ x ∧ B x = true), (P.r x - P.c x)) := by
      have hsub :
          insert (⟨0, hn0⟩ : Fin n)
            (Finset.univ.filter (fun x : Fin n ↦ (⟨0, hn0⟩ : Fin n) < x ∧ B x = true)) ⊆
          (Finset.univ.filter (· < j)) ∪
            (Finset.univ.filter (fun x : Fin n ↦ k ≤ x ∧ B x = true)) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union] at hx ⊢
        rcases hx with rfl | ⟨_, hBx⟩
        · exact .inl hj0
        · by_cases hlt : x < j
          · exact .inl hlt
          · exact .inr ⟨le_trans hkj (not_lt.mp hlt), hBx⟩
      have h0nm : (⟨0, hn0⟩ : Fin n) ∉
          Finset.univ.filter (fun x : Fin n ↦ (⟨0, hn0⟩ : Fin n) < x ∧ B x = true) := by simp
      have h1 :
          P.r ⟨0, hn0⟩ +
            ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ (⟨0, hn0⟩ : Fin n) < x ∧ B x = true),
              (P.r x - P.c x) =
          ∑ x ∈ insert (⟨0, hn0⟩ : Fin n)
            (Finset.univ.filter (fun x : Fin n ↦ (⟨0, hn0⟩ : Fin n) < x ∧ B x = true)),
              (P.r x - P.c x) := by
        rw [Finset.sum_insert h0nm, hP.hc_zero, sub_zero]
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ P.r x - P.c x)
        hsub fun x _ _ ↦ hrc_nn x
      have h3 := hunion_le (Finset.univ.filter (· < j))
        (Finset.univ.filter (fun x : Fin n ↦ k ≤ x ∧ B x = true))
      have h4 : ∑ x ∈ Finset.univ.filter (· < j), (P.r x - P.c x) ≤
          ∑ x ∈ Finset.univ.filter (· < j), P.r x :=
        Finset.sum_le_sum fun x _ ↦ by linarith [hP.hc_nonneg x]
      linarith
    have hcost := hP.hcost j hj0
    have hle_n : ((n - k.val : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n k.val
    have := hP.hεMax_pos
    nlinarith
  intro s
  cases s with
  | sink =>
    simp [AbsorbingMDP.switchable_iff, M]
  | bMinus _ | bPlus _ =>
    constructor
    · rw [AbsorbingMDP.switchable_iff]; rintro ⟨_, a, ha⟩
      have h1 : π _ = a := rfl; rw [← h1, hπ.appeal_self] at ha; exact absurd ha (lt_irrefl _)
    · rintro ⟨_, h, _⟩; exact absurd h (by simp)
  | w i =>
    constructor
    · rw [AbsorbingMDP.switchable_iff]; rintro ⟨_, a, ha⟩
      by_cases hi : i.val < n
      · let ii : Fin n := ⟨i.val, hi⟩
        have hieq : i = ii.castSucc := Fin.ext rfl
        revert a ha; rw [hieq]; intro a ha
        obtain ⟨ca, rfl⟩ := exists_eq_mkFullWAct ii a
        cases ca with
        | none =>
          rw [(fullMDP_appeal hP π).2.1 ii, hveq.1] at ha
          linarith [hval_w_nn ii]
        | some ℓ =>
          rw [(fullMDP_appeal hP π).1 ii ℓ] at ha
          have hbit : M.val π (fullBitEntry ℓ.1) = M.val π (.b ℓ.1) - P.c ℓ.1 := by
            by_cases hℓ0 : 0 < ℓ.1.val
            · rw [fullBitEntry_of_pos hℓ0]; exact hveq.2.2.2.2.1 ⟨ℓ.1, hℓ0⟩
            · rw [fullBitEntry_of_zero (Nat.eq_zero_of_not_pos hℓ0)]
              have h0 : ℓ.1 = ⟨0, lt_of_le_of_lt (Nat.zero_le _) ℓ.1.isLt⟩ :=
                Fin.ext (Nat.eq_zero_of_not_pos hℓ0)
              rw [h0, hP.hc_zero, sub_zero]
          rw [hbit] at ha
          cases hBℓ : B ℓ.1 with
          | false =>
            by_cases hℓ0 : 0 < ℓ.1.val
            · linarith [hnotB_lt_w ii ℓ.1 ℓ.2 hBℓ hℓ0]
            · have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hi
              have hℓeq : ℓ.1 = ⟨0, hn0⟩ := Fin.ext (Nat.eq_zero_of_not_pos hℓ0)
              have hiieq : ii = ⟨0, hn0⟩ := Fin.ext (by
                have _h1 : ii.val ≤ ℓ.1.val := ℓ.2
                have _h2 : ℓ.1.val = 0 := Nat.eq_zero_of_not_pos hℓ0
                dsimp; omega)
              rw [hℓeq, hiieq, hP.hc_zero, sub_zero] at ha
              have h0c : (⟨0, hn0⟩ : Fin n).castSucc = 0 := Fin.ext rfl
              rw [h0c, lemma_wb hn0 hP hW] at ha
              exact absurd ha (lt_irrefl _)
          | true =>
            have hspec := hW.2.1 ii
            cases hwa : fullWAct π ii with
            | none =>
              rw [hwa] at hspec
              exact absurd (hspec ℓ.1 ℓ.2) (by simp [hBℓ])
            | some ℓ0 =>
              rw [hwa] at hspec
              rcases lt_trichotomy ℓ.1 ℓ0.1 with hlt | heq | hgt
              · exact absurd (hspec.2 ℓ.1 ℓ.2 hlt) (by simp [hBℓ])
              · have h1 : M.val π (.w ii.castSucc) = M.val π (.b ℓ.1) - P.c ℓ.1 := by
                  rw [hveq.2.2.2.2.2.2.1 ii, hwa]; dsimp only; rw [heq]
                linarith
              · have hlo := (hvb.2.1 ii).1
                have hhi := (hvb.1 ℓ.1 hBℓ).2
                have hsub :
                    insert ℓ0.1 (insert ℓ.1
                      (Finset.univ.filter (fun j : Fin n ↦ ℓ.1 < j ∧ B j = true))) ⊆
                    Finset.univ.filter (fun j : Fin n ↦ ii ≤ j ∧ B j = true) := by
                  intro j hj
                  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
                    true_and] at hj ⊢
                  rcases hj with rfl | rfl | ⟨hgt', hBj⟩
                  · exact ⟨ℓ0.2, hspec.1⟩
                  · exact ⟨ℓ.2, hBℓ⟩
                  · exact ⟨le_trans ℓ.2 hgt'.le, hBj⟩
                have hnm1 : ℓ0.1 ∉ insert ℓ.1
                    (Finset.univ.filter (fun j : Fin n ↦ ℓ.1 < j ∧ B j = true)) := by
                  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
                    not_or, not_and]
                  exact ⟨ne_of_lt hgt, fun hlt' _ ↦ absurd (lt_trans hgt hlt') (lt_irrefl _)⟩
                have hnm2 : ℓ.1 ∉ Finset.univ.filter (fun j : Fin n ↦ ℓ.1 < j ∧ B j = true) := by
                  simp
                have hsum_ge := Finset.sum_le_sum_of_subset_of_nonneg
                  (f := fun j ↦ P.r j - P.c j) hsub fun j _ _ ↦ hrc_nn j
                rw [Finset.sum_insert hnm1, Finset.sum_insert hnm2] at hsum_ge
                have hrc0 := hP.hrewcost ℓ0.1
                have hsn0 : 0 ≤ ∑ m ∈ Finset.univ.filter (· < ℓ0.1), P.r m :=
                  Finset.sum_nonneg fun m _ ↦ (hP.hr_pos m).le
                have hle_n : ((n - ii.val : ℕ) : ℝ) ≤ (n : ℝ) := by
                  exact_mod_cast Nat.sub_le n ii.val
                dsimp only [M] at ha
                have := hP.hεMax_pos; have := hP.hδMax_pos
                nlinarith
      · have hsub := fullAction_w_last_subsingleton hi
        have h1 : π (.w i) = a := Subsingleton.elim _ _
        rw [← h1, hπ.appeal_self] at ha; exact absurd ha (lt_irrefl _)
    · rintro ⟨_, h, _⟩; exact absurd h (by simp)
  | c i =>
    constructor
    · rw [AbsorbingMDP.switchable_iff]; rintro ⟨_, a, ha⟩
      by_cases hi : i.val < n
      · let ii : Fin n := ⟨i.val, hi⟩
        have hieq : i = ii.castSucc := Fin.ext rfl
        revert a ha; rw [hieq]; intro a ha
        obtain ⟨ca, rfl⟩ := exists_eq_mkFullCAct ii a
        cases ca with
        | false =>
          cases hB : B ii with
          | false =>
            have hC : fullCAct π ii = false := by rw [(hW.1 ii).1, hB]
            rw [← hC, fullCAct_mk, hπ.appeal_self] at ha; exact absurd ha (lt_irrefl _)
          | true =>
            have hC : fullCAct π ii = true := by rw [(hW.1 ii).1, hB]
            rw [(fullMDP_appeal hP π).2.2.2.2.2.2.2.2.2.2.1 ii, hveq.2.2.2.2.2.2.2.1 ii,
              hC, ite_eq_left rfl] at ha
            have hd_ge_w := val_d_ge_w hP hW ii
            have hval_bii : M.val π (.b ii) = P.r ii + M.val π (.d ii.succ) := by
              by_cases hii0 : 0 < ii.val
              · have := hveq.2.2.2.2.2.2.2.2.2.2 ii hii0
                have hact := hW.2.2.2 ii hii0; simp only [hB, ↓reduceIte] at hact
                rw [hact] at this; exact this
              · have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hi
                have heq0 : ii = ⟨0, hn0⟩ := Fin.ext (Nat.eq_zero_of_not_pos hii0)
                rw [heq0]
                have := hveq.2.2.2.2.2.2.2.2.2.1 hn0
                rw [hW.2.2.1 hn0, show B ⟨0, hn0⟩ = true from heq0 ▸ hB] at this
                simpa [Fin.succ] using this
            dsimp only [M] at hval_bii hd_ge_w
            linarith [hP.hεc_le ii, hP.h4eps ii, hP.hεMax_pos]
        | true =>
          cases hB : B ii with
          | true =>
            have hC : fullCAct π ii = true := by rw [(hW.1 ii).1, hB]
            rw [← hC, fullCAct_mk, hπ.appeal_self] at ha; exact absurd ha (lt_irrefl _)
          | false =>
            have hC : fullCAct π ii = false := by rw [(hW.1 ii).1, hB]
            rw [(fullMDP_appeal hP π).2.2.2.2.2.2.2.2.2.2.2.1 ii, hveq.2.2.2.2.2.2.2.1 ii,
              hC] at ha
            simp only [Bool.false_eq_true, ↓reduceIte] at ha
            have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hi
            have hbit : M.val π (fullBitEntry ii) = M.val π (.b ii) - P.c ii := by
              by_cases hii0 : 0 < ii.val
              · rw [fullBitEntry_of_pos hii0]; exact hveq.2.2.2.2.1 ⟨ii, hii0⟩
              · rw [fullBitEntry_of_zero (Nat.eq_zero_of_not_pos hii0)]
                have h0 : ii = ⟨0, hn0⟩ := Fin.ext (Nat.eq_zero_of_not_pos hii0)
                rw [h0, hP.hc_zero, sub_zero]
            rw [hbit] at ha
            by_cases hii0 : 0 < ii.val
            · have hlt_w : M.val π (.b ii) - P.c ii < M.val π (.w ii.succ) := by
                have hact := hW.2.2.2 ii hii0
                simp only [hB, Bool.false_eq_true, ↓reduceIte] at hact
                obtain ⟨m, hm⟩ := hact
                have hval_bii : M.val π (.b ii) ≤ M.val π (.b ⟨0, hn0⟩) + P.δMax := by
                  have := hveq.2.2.2.2.2.2.2.2.2.2 ii hii0; rw [hm] at this; rw [this]; dsimp only
                  split_ifs with hm0
                  · rw [← lemma_wb hn0 hP hW]; linarith [hP.hδMax_pos]
                  · linarith [hP.hδ_le ii m]
                have hmax := prop_maxval hn0 hP hW
                have hcost := hP.hcost ii hii0
                by_cases hi1 : ii.val + 1 < n
                · let i1 : Fin n := ⟨ii.val + 1, hi1⟩
                  have hs : ii.succ = i1.castSucc := Fin.ext rfl
                  rw [hs]
                  have hwi1_lo := (hvb.2.1 i1).1
                  have hsub_le :
                      P.r ⟨0, hn0⟩ +
                        ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦
                          (⟨0, hn0⟩ : Fin n) < x ∧ B x = true), (P.r x - P.c x) ≤
                      (∑ x ∈ Finset.univ.filter (· < ii), P.r x) +
                        (∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ i1 ≤ x ∧ B x = true),
                          (P.r x - P.c x)) := by
                    have hsub :
                        insert (⟨0, hn0⟩ : Fin n)
                          (Finset.univ.filter (fun x : Fin n ↦
                            (⟨0, hn0⟩ : Fin n) < x ∧ B x = true)) ⊆
                        (Finset.univ.filter (· < ii)) ∪
                          (Finset.univ.filter (fun x : Fin n ↦ i1 ≤ x ∧ B x = true)) := by
                      intro x hx
                      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
                        Finset.mem_union] at hx ⊢
                      rcases hx with rfl | ⟨_, hBx⟩
                      · exact .inl hii0
                      · rcases lt_trichotomy x ii with hlt | rfl | hgt
                        · exact .inl hlt
                        · simp [hB] at hBx
                        · exact .inr ⟨by
                            change ii.val + 1 ≤ x.val; have : ii.val < x.val := hgt; omega, hBx⟩
                    have h0nm : (⟨0, hn0⟩ : Fin n) ∉
                        Finset.univ.filter (fun x : Fin n ↦
                          (⟨0, hn0⟩ : Fin n) < x ∧ B x = true) := by simp
                    have h1 :
                        P.r ⟨0, hn0⟩ +
                          ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦
                            (⟨0, hn0⟩ : Fin n) < x ∧ B x = true), (P.r x - P.c x) =
                        ∑ x ∈ insert (⟨0, hn0⟩ : Fin n)
                          (Finset.univ.filter (fun x : Fin n ↦
                            (⟨0, hn0⟩ : Fin n) < x ∧ B x = true)), (P.r x - P.c x) := by
                      rw [Finset.sum_insert h0nm, hP.hc_zero, sub_zero]
                    have h2 := Finset.sum_le_sum_of_subset_of_nonneg
                      (f := fun x ↦ P.r x - P.c x) hsub fun x _ _ ↦ hrc_nn x
                    have h3 := hunion_le (Finset.univ.filter (· < ii))
                      (Finset.univ.filter (fun x : Fin n ↦ i1 ≤ x ∧ B x = true))
                    have h4 : ∑ x ∈ Finset.univ.filter (· < ii), (P.r x - P.c x) ≤
                        ∑ x ∈ Finset.univ.filter (· < ii), P.r x :=
                      Finset.sum_le_sum fun x _ ↦ by linarith [hP.hc_nonneg x]
                    linarith
                  have hle_n : ((n - i1.val : ℕ) : ℝ) ≤ (n : ℝ) := by
                    exact_mod_cast Nat.sub_le n i1.val
                  have := hP.hεMax_pos; nlinarith
                · have hl : ii.succ = Fin.last n :=
                    Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; have := ii.isLt; omega)
                  rw [hl, hveq.2.1]
                  have hsub_le :
                      P.r ⟨0, hn0⟩ +
                        ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦
                          (⟨0, hn0⟩ : Fin n) < x ∧ B x = true), (P.r x - P.c x) ≤
                      ∑ x ∈ Finset.univ.filter (· < ii), P.r x := by
                    have hsub :
                        insert (⟨0, hn0⟩ : Fin n)
                          (Finset.univ.filter (fun x : Fin n ↦
                            (⟨0, hn0⟩ : Fin n) < x ∧ B x = true)) ⊆
                        Finset.univ.filter (· < ii) := by
                      intro x hx
                      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
                        true_and] at hx ⊢
                      rcases hx with rfl | ⟨_, hBx⟩
                      · exact hii0
                      · have hlt_n : x.val < n := x.isLt
                        have hne : x ≠ ii := fun h ↦ by rw [h] at hBx; simp [hB] at hBx
                        have hne_val : x.val ≠ ii.val := fun h ↦ hne (Fin.ext h)
                        change x.val < ii.val; omega
                    have h0nm : (⟨0, hn0⟩ : Fin n) ∉
                        Finset.univ.filter (fun x : Fin n ↦
                          (⟨0, hn0⟩ : Fin n) < x ∧ B x = true) := by simp
                    have h1 :
                        P.r ⟨0, hn0⟩ +
                          ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦
                            (⟨0, hn0⟩ : Fin n) < x ∧ B x = true), (P.r x - P.c x) =
                        ∑ x ∈ insert (⟨0, hn0⟩ : Fin n)
                          (Finset.univ.filter (fun x : Fin n ↦
                            (⟨0, hn0⟩ : Fin n) < x ∧ B x = true)), (P.r x - P.c x) := by
                      rw [Finset.sum_insert h0nm, hP.hc_zero, sub_zero]
                    have h2 := Finset.sum_le_sum_of_subset_of_nonneg
                      (f := fun x ↦ P.r x - P.c x) hsub fun x _ _ ↦ hrc_nn x
                    have h3 : ∑ x ∈ Finset.univ.filter (· < ii), (P.r x - P.c x) ≤
                        ∑ x ∈ Finset.univ.filter (· < ii), P.r x :=
                      Finset.sum_le_sum fun x _ ↦ by linarith [hP.hc_nonneg x]
                    linarith
                  have := hP.hεMax_pos; nlinarith
              linarith [hP.hεc_pos ii]
            · have h0 : ii = ⟨0, hn0⟩ := Fin.ext (Nat.eq_zero_of_not_pos hii0)
              rw [h0, hP.hc_zero, sub_zero] at ha
              have hb0_eq : M.val π (.b ⟨0, hn0⟩) = M.val π (.w (⟨0, hn0⟩ : Fin n).succ) := by
                have := hveq.2.2.2.2.2.2.2.2.2.1 hn0
                rw [hW.2.2.1 hn0, show B ⟨0, hn0⟩ = false from h0 ▸ hB] at this
                simpa [Fin.succ] using this
              linarith [hP.hεc_pos ⟨0, hn0⟩]
      · have hsub := fullAction_c_last_subsingleton hi
        have h1 : π (.c i) = a := Subsingleton.elim _ _
        rw [← h1, hπ.appeal_self] at ha; exact absurd ha (lt_irrefl _)
    · rintro ⟨_, h, _⟩; exact absurd h (by simp)
  | d i =>
    constructor
    · rw [AbsorbingMDP.switchable_iff]; rintro ⟨_, a, ha⟩
      by_cases hi : i.val < n
      · let ii : Fin n := ⟨i.val, hi⟩
        have hieq : i = ii.castSucc := Fin.ext rfl
        revert a ha; rw [hieq]; intro a ha
        obtain ⟨ca, rfl⟩ := exists_eq_mkFullDAct ii a
        cases ca with
        | false =>
          cases hB : B ii with
          | false =>
            have hD : fullDAct π ii = false := by rw [(hW.1 ii).2, hB]
            rw [← hD, fullDAct_mk, hπ.appeal_self] at ha; exact absurd ha (lt_irrefl _)
          | true =>
            have hD : fullDAct π ii = true := by rw [(hW.1 ii).2, hB]
            have hC : fullCAct π ii = true := by rw [(hW.1 ii).1, hB]
            rw [(fullMDP_appeal hP π).2.2.2.2.2.2.2.2.2.2.2.2.2.1 ii,
              hveq.2.2.2.2.2.2.2.2.1 ii, hD, ite_eq_left rfl,
              hveq.2.2.2.2.2.2.2.1 ii, hC, ite_eq_left rfl] at ha
            have hd_ge_w := val_d_ge_w hP hW ii
            have hval_bii : M.val π (.b ii) = P.r ii + M.val π (.d ii.succ) := by
              by_cases hii0 : 0 < ii.val
              · have := hveq.2.2.2.2.2.2.2.2.2.2 ii hii0
                have hact := hW.2.2.2 ii hii0; simp only [hB, ↓reduceIte] at hact
                rw [hact] at this; exact this
              · have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hi
                have heq0 : ii = ⟨0, hn0⟩ := Fin.ext (Nat.eq_zero_of_not_pos hii0)
                rw [heq0]
                have := hveq.2.2.2.2.2.2.2.2.2.1 hn0
                rw [hW.2.2.1 hn0, show B ⟨0, hn0⟩ = true from heq0 ▸ hB] at this
                simpa [Fin.succ] using this
            dsimp only [M] at hval_bii hd_ge_w
            linarith [hP.hεc_le ii, hP.hεd_le ii, hP.h4eps ii]
        | true =>
          cases hB : B ii with
          | true =>
            have hD : fullDAct π ii = true := by rw [(hW.1 ii).2, hB]
            rw [← hD, fullDAct_mk, hπ.appeal_self] at ha; exact absurd ha (lt_irrefl _)
          | false =>
            have hD : fullDAct π ii = false := by rw [(hW.1 ii).2, hB]
            have hC : fullCAct π ii = false := by rw [(hW.1 ii).1, hB]
            rw [(fullMDP_appeal hP π).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ii,
              hveq.2.2.2.2.2.2.2.2.1 ii, hD, hveq.2.2.2.2.2.2.2.1 ii, hC] at ha
            simp only [Bool.false_eq_true, ↓reduceIte] at ha
            linarith [hP.hεd_pos ii]
      · have hsub := fullAction_d_last_subsingleton hi
        have h1 : π (.d i) = a := Subsingleton.elim _ _
        rw [← h1, hπ.appeal_self] at ha; exact absurd ha (lt_irrefl _)
    · rintro ⟨_, h, _⟩; exact absurd h (by simp)
  | b i =>
    constructor
    · intro hsw
      refine ⟨i, rfl, ?_⟩
      by_contra hBn
      have hBt : B i = true := by cases h : B i <;> simp_all
      rw [AbsorbingMDP.switchable_iff] at hsw
      obtain ⟨_, a, ha⟩ := hsw
      by_cases hi : 0 < i.val
      · obtain ⟨ca, rfl⟩ := exists_eq_mkFullBAct i hi a
        have hact : fullBAct π i hi = none := by
          have := hW.2.2.2 i hi; simpa [hBt] using this
        cases ca with
        | none =>
          rw [← hact, fullBAct_mk, hπ.appeal_self] at ha; exact absurd ha (lt_irrefl _)
        | some j =>
          have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
          have hlo := (hvb.1 i hBt).1
          have hmax := prop_maxval hn0 hP hW
          have hwb := lemma_wb hn0 hP hW
          have hsub :
              insert (⟨0, hn0⟩ : Fin n)
                (Finset.univ.filter (fun k : Fin n ↦ (⟨0, hn0⟩ : Fin n) < k ∧ B k = true)) ⊆
              (Finset.univ.filter (· < i)) ∪
                insert i (Finset.univ.filter (fun k : Fin n ↦ i < k ∧ B k = true)) := by
            intro k hk
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_union] at hk ⊢
            rcases hk with rfl | ⟨_, hBk⟩
            · exact .inl hi
            · rcases lt_trichotomy k i with hlt | rfl | hgt
              · exact .inl hlt
              · exact .inr (.inl rfl)
              · exact .inr (.inr ⟨hgt, hBk⟩)
          have h0nm : (⟨0, hn0⟩ : Fin n) ∉
              Finset.univ.filter (fun k : Fin n ↦ (⟨0, hn0⟩ : Fin n) < k ∧ B k = true) := by simp
          have hinm : i ∉ Finset.univ.filter (fun k : Fin n ↦ i < k ∧ B k = true) := by simp
          have hdisj : Disjoint (Finset.univ.filter (· < i))
              (insert i (Finset.univ.filter (fun k : Fin n ↦ i < k ∧ B k = true))) := by
            rw [Finset.disjoint_left]; intro k h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at h1 h2
            rcases h2 with rfl | ⟨hgt, _⟩
            · exact lt_irrefl _ h1
            · exact absurd (lt_trans h1 hgt) (lt_irrefl _)
          have h1 :
              P.r ⟨0, hn0⟩ +
                ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (⟨0, hn0⟩ : Fin n) < k ∧ B k = true),
                  (P.r k - P.c k) =
              ∑ k ∈ insert (⟨0, hn0⟩ : Fin n)
                (Finset.univ.filter (fun k : Fin n ↦ (⟨0, hn0⟩ : Fin n) < k ∧ B k = true)),
                  (P.r k - P.c k) := by
            rw [Finset.sum_insert h0nm, hP.hc_zero, sub_zero]
          have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k ↦ P.r k - P.c k)
            hsub fun k _ _ ↦ hrc_nn k
          rw [← h1, Finset.sum_union hdisj, Finset.sum_insert hinm] at h2
          have h3 : ∑ k ∈ Finset.univ.filter (· < i), (P.r k - P.c k) ≤
              ∑ k ∈ Finset.univ.filter (· < i), P.r k :=
            Finset.sum_le_sum fun k _ ↦ by linarith [hP.hc_nonneg k]
          have hcost := hP.hcost i hi
          have hle_n : ((n - i.val : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n i.val
          have hvb1_lt : M.val π (.b ⟨0, hn0⟩) + P.δMax < M.val π (.b i) := by
            have := hP.hεMax_pos; nlinarith
          by_cases hj0 : j.val = 0
          · have hjz : j = 0 := Fin.ext hj0; subst hjz
            rw [(fullMDP_appeal hP π).2.2.2.2.2.2.1 i hi, ← hwb] at ha
            linarith [hP.hδMax_pos]
          · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
            rw [(fullMDP_appeal hP π).2.2.2.2.2.2.2.1 i hi j hjpos] at ha
            have hp0 := hP.hp_pos i j hjpos
            have hp1 := hP.hp_lt i j hjpos
            have hδle := hP.hδ_le i j
            nlinarith
      · have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
        have hi_eq : i = ⟨0, hn0⟩ := Fin.ext (by dsimp; omega)
        subst hi_eq
        obtain ⟨ca, hca⟩ := exists_eq_mkFullB0Act hn0 a
        rw [hca] at ha
        have hact : fullB0Act hn0 π = true := by rw [hW.2.2.1 hn0, hBt]
        cases ca with
        | true =>
          rw [← hact, fullB0Act_mk, hπ.appeal_self] at ha; exact absurd ha (lt_irrefl _)
        | false =>
          rw [(fullMDP_appeal hP π).2.2.2.2.2.2.2.2.1 hn0] at ha
          have hlo := (hvb.1 ⟨0, hn0⟩ hBt).1
          have hhi : M.val π (.w ⟨1, by omega⟩) ≤
              ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (⟨0, hn0⟩ : Fin n) < j ∧ B j = true),
                (P.r j - P.c j) := by
            by_cases hn1 : 1 < n
            · let i1 : Fin n := ⟨1, hn1⟩
              have h1eq : (⟨1, by omega⟩ : Fin (n + 1)) = i1.castSucc := Fin.ext rfl
              rw [h1eq]
              have hle := (hvb.2.1 i1).2
              have hfeq : Finset.univ.filter (fun j : Fin n ↦ i1 ≤ j ∧ B j = true) =
                  Finset.univ.filter (fun j : Fin n ↦ (⟨0, hn0⟩ : Fin n) < j ∧ B j = true) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by change 0 < j.val; have : 1 ≤ j.val := h1; omega, h2⟩,
                  fun ⟨h1, h2⟩ ↦ ⟨by change 1 ≤ j.val; have : 0 < j.val := h1; omega, h2⟩⟩
              rwa [hfeq] at hle
            · have hlast : (⟨1, by omega⟩ : Fin (n + 1)) = Fin.last n :=
                Fin.ext (by simp; omega)
              rw [hlast, hveq.2.1]; exact hsum_nn _
          have hrc0 := hP.hrewcost ⟨0, hn0⟩
          rw [hP.hc_zero, sub_zero] at hrc0
          have hsn : 0 ≤ ∑ k ∈ Finset.univ.filter (· < (⟨0, hn0⟩ : Fin n)), P.r k :=
            Finset.sum_nonneg fun k _ ↦ (hP.hr_pos k).le
          have := hP.hδMax_pos
          simp only [Nat.sub_zero] at hlo
          linarith
    · rintro ⟨j, hj_eq, hBj⟩
      have hji : j = i := (FullState.b.inj hj_eq).symm
      rw [hji] at hBj
      rw [AbsorbingMDP.switchable_iff]
      refine ⟨by simp [M], ?_⟩
      by_cases hi : 0 < i.val
      · have hact := hW.2.2.2 i hi; simp only [hBj, Bool.false_eq_true, ↓reduceIte] at hact
        obtain ⟨m, hm⟩ := hact
        have hpa := prop_action1 hP hW i hi m hm
        split_ifs at hpa with hlt
        · exact ⟨mkFullBAct i hi (some ⟨m.val + 1, by omega⟩), hpa.1⟩
        · exact ⟨mkFullBAct i hi none, hpa.1⟩
      · have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
        have hi_eq : i = ⟨0, hn0⟩ := Fin.ext (Nat.eq_zero_of_not_pos hi)
        subst hi_eq
        refine ⟨mkFullB0Act hn0 true, ?_⟩
        rw [(fullMDP_appeal hP π).2.2.2.2.2.2.2.2.2.1 hn0,
          hveq.2.2.2.2.2.2.2.2.2.1 hn0, hW.2.2.1 hn0, hBj]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hd_lo := (hvb.2.2 ⟨0, hn0⟩).1
        have hw_hi : M.val π (.w ⟨1, by omega⟩) ≤
            ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (⟨0, hn0⟩ : Fin n) < k ∧ B k = true),
              (P.r k - P.c k) := by
          by_cases hn1 : 1 < n
          · let i1 : Fin n := ⟨1, hn1⟩
            have h1eq : (⟨1, by omega⟩ : Fin (n + 1)) = i1.castSucc := Fin.ext rfl
            rw [h1eq]
            have hle := (hvb.2.1 i1).2
            have hfeq : Finset.univ.filter (fun k : Fin n ↦ i1 ≤ k ∧ B k = true) =
                Finset.univ.filter (fun k : Fin n ↦ (⟨0, hn0⟩ : Fin n) < k ∧ B k = true) := by
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by change 0 < k.val; have : 1 ≤ k.val := h1; omega, h2⟩,
                fun ⟨h1, h2⟩ ↦ ⟨by change 1 ≤ k.val; have : 0 < k.val := h1; omega, h2⟩⟩
            rwa [hfeq] at hle
          · have hlast : (⟨1, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp; omega)
            rw [hlast, hveq.2.1]; exact hsum_nn _
        have hrc0 := hP.hrewcost ⟨0, hn0⟩
        rw [hP.hc_zero, sub_zero] at hrc0
        have hsn : 0 ≤ ∑ k ∈ Finset.univ.filter (· < (⟨0, hn0⟩ : Fin n)), P.r k :=
          Finset.sum_nonneg fun k _ ↦ (hP.hr_pos k).le
        have := hP.hδMax_pos
        simp only [Nat.sub_zero, Fin.succ_mk] at hd_lo
        linarith

/-! ### Concrete Section 3.2 Parameters & Case-1 Witness for Proposition 6 (`greedy.tex:215-296`) -/

/-- Concrete Section 3.2 parameter values (`greedy.tex:215-221, 233, 269`):
`r(i) = 2^(2i+1)`, `c(1) = 0`, `c(i) = 2^(2i)` (`i ≥ 2`), `ε = δ = 2^(-100n)`,
`δ_j = 3j δ`, `p_j = 2^(-2j)`, `α = 2^(-1000n)`. -/
noncomputable def fullConcreteParams (n : ℕ) : FullParams n where
  r i := (2 : ℝ) ^ (2 * (i.val + 1) + 1)
  c i := if i.val = 0 then 0 else (2 : ℝ) ^ (2 * (i.val + 1))
  εc _ := (2 : ℝ)⁻¹ ^ (100 * n)
  εd _ := (2 : ℝ)⁻¹ ^ (100 * n)
  εcTop := (2 : ℝ)⁻¹ ^ (100 * n)
  εdTop := (2 : ℝ)⁻¹ ^ (100 * n)
  εMax := (2 : ℝ)⁻¹ ^ (100 * n)
  δ _ j := 3 * (j.val : ℝ) * (2 : ℝ)⁻¹ ^ (100 * n)
  δMax := 3 * ((6 * n + 3 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (100 * n)
  p _ j := (2 : ℝ)⁻¹ ^ (2 * j.val)
  α _ := (2 : ℝ)⁻¹ ^ (1000 * n)

/-- Case-1 witness (`greedy.tex:290`): literal Proposition 6
(`c(i) > δ_max + 2n ε_max + ∑_{j<i} r(j)`) fails at `i = 1` (`0`-based `⟨0, hn⟩`) because
`c(1) = 0` (`greedy.tex:221`). -/
theorem prop_cost_fails_at_one {n : ℕ} (hn : 1 ≤ n) :
    let P := fullConcreteParams n
    ¬(P.δMax + 2 * (n : ℝ) * P.εMax +
        ∑ j ∈ Finset.univ.filter (· < (⟨0, hn⟩ : Fin n)), P.r j < P.c ⟨0, hn⟩) := by
  dsimp [fullConcreteParams]
  push Not
  have h1 : (0 : ℝ) ≤ 3 * ((6 * n + 3 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (100 * n) := by positivity
  have h2 : (0 : ℝ) ≤ 2 * (n : ℝ) * (2 : ℝ)⁻¹ ^ (100 * n) := by positivity
  have h3 : (0 : ℝ) ≤ ∑ j ∈ Finset.univ.filter (· < (⟨0, hn⟩ : Fin n)),
      (2 : ℝ) ^ (2 * (j.val + 1) + 1) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  linarith

/-- Geometric sum helper: `∑_{j < k} 2^(2(j+1) + 1) ≤ 2^(2(k+1)) - 4`. -/
private theorem sum_pow_two_step_le (k : ℕ) :
    ∑ j ∈ Finset.range k, (2 : ℝ) ^ (2 * (j + 1) + 1) ≤ (2 : ℝ) ^ (2 * (k + 1)) - 4 := by
  induction k with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hpow : (2 : ℝ) ^ (2 * (m + 1 + 1)) = 4 * (2 : ℝ) ^ (2 * (m + 1)) := by
      rw [show 2 * (m + 1 + 1) = 2 * (m + 1) + 2 by omega, pow_add]; ring
    have hpow2 : (2 : ℝ) ^ (2 * (m + 1) + 1) = 2 * (2 : ℝ) ^ (2 * (m + 1)) := by
      rw [pow_add]; ring
    have hge : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * (m + 1)) := by
      have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * (m + 1)) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at this; exact this
    linarith

/-- Verification that `fullConcreteParams n` satisfies `FullGoodParams` for every `n ≥ 1`. -/
theorem fullConcreteParams_good {n : ℕ} (hn : 1 ≤ n) :
    FullGoodParams (fullConcreteParams n) := by
  have hsum_filter : ∀ i : Fin n,
      ∑ j ∈ Finset.univ.filter (· < i), (2 : ℝ) ^ (2 * (j.val + 1) + 1) ≤
        (2 : ℝ) ^ (2 * (i.val + 1)) - 4 := by
    intro i
    have heq : ∑ j ∈ Finset.univ.filter (· < i), (2 : ℝ) ^ (2 * (j.val + 1) + 1) =
        ∑ j ∈ Finset.range i.val, (2 : ℝ) ^ (2 * (j + 1) + 1) := by
      refine Finset.sum_bij (fun j _ ↦ j.val) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_range.mpr hj
      · intro a _ b _ h; exact Fin.ext h
      · intro m hm; refine ⟨⟨m, lt_trans (Finset.mem_range.mp hm) i.isLt⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Finset.mem_range.mp hm
      · intro _ _; rfl
    rw [heq]; exact sum_pow_two_step_le i.val
  have h2pow : (2 : ℝ) ^ (100 * n) ≥ (2 : ℝ) ^ (50 * n) * ((20 * n + 9 : ℕ) : ℝ) := by
    have h50 : ((20 * n + 9 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (50 * n) := by
      have h1 : ((50 * n : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (50 * n) := by
        have := Nat.lt_two_pow_self (n := 50 * n)
        exact_mod_cast this
      have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast at h1 ⊢; linarith
    have h100 : (2 : ℝ) ^ (100 * n) = (2 : ℝ) ^ (50 * n) * (2 : ℝ) ^ (50 * n) := by
      rw [← pow_add, show 50 * n + 50 * n = 100 * n by omega]
    rw [h100]
    exact mul_le_mul_of_nonneg_left h50 (by positivity)
  have hsmall_lt : 3 * ((6 * n + 3 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (100 * n) +
      2 * (n : ℝ) * (2 : ℝ)⁻¹ ^ (100 * n) < 1 := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (100 * n) := by positivity
    rw [inv_pow]
    have hcomb : 3 * ((6 * n + 3 : ℕ) : ℝ) * ((2 : ℝ) ^ (100 * n))⁻¹ +
        2 * (n : ℝ) * ((2 : ℝ) ^ (100 * n))⁻¹ =
        ((20 * n + 9 : ℕ) : ℝ) / (2 : ℝ) ^ (100 * n) := by push_cast; ring
    rw [hcomb, div_lt_one hpos]
    have hge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (50 * n) := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (50 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
      simpa using this
    have hnn : (0 : ℝ) < ((20 * n + 9 : ℕ) : ℝ) := by positivity
    nlinarith
  have hpow_ge_one : ∀ k : ℕ, (1 : ℝ) ≤ (2 : ℝ) ^ k := fun k ↦
    one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  refine
    { hr_pos := fun _ ↦ by dsimp [fullConcreteParams]; positivity
      hc_zero := fun _ ↦ by simp [fullConcreteParams]
      hc_pos := fun i hi ↦ by dsimp [fullConcreteParams]; rw [ite_eq_right (by omega)]; positivity
      hεMax_pos := by dsimp [fullConcreteParams]; positivity
      hεc_pos := fun _ ↦ by dsimp [fullConcreteParams]; positivity
      hεc_le := fun _ ↦ le_rfl
      hεd_pos := fun _ ↦ by dsimp [fullConcreteParams]; positivity
      hεd_le := fun _ ↦ le_rfl
      hεcTop_pos := by dsimp [fullConcreteParams]; positivity
      hεcTop_le := le_rfl
      hεdTop_pos := by dsimp [fullConcreteParams]; positivity
      hεdTop_le := le_rfl
      hδMax_pos := by dsimp [fullConcreteParams]; positivity
      hδ_zero := fun _ ↦ by simp [fullConcreteParams]
      hδ_mono := fun i _ j1 j2 hlt ↦ by
        dsimp [fullConcreteParams]
        have hpos : (0 : ℝ) < 3 * (2 : ℝ)⁻¹ ^ (100 * n) := by positivity
        have hcast : (j1.val : ℝ) < (j2.val : ℝ) := by exact_mod_cast hlt
        nlinarith
      hδ_le := fun i j ↦ by
        dsimp [fullConcreteParams]
        have hjle : (j.val : ℝ) ≤ ((6 * n + 3 : ℕ) : ℝ) := by
          exact_mod_cast (show j.val ≤ 6 * n + 3 by
            have := j.isLt; have := fullGadgetCount_eq i.val; have := i.isLt; omega)
        have hpos : (0 : ℝ) ≤ 3 * (2 : ℝ)⁻¹ ^ (100 * n) := by positivity
        nlinarith
      hp_pos := fun _ _ _ ↦ by dsimp [fullConcreteParams]; positivity
      hp_lt := fun _ j hj ↦ by
        dsimp [fullConcreteParams]
        rw [inv_pow, inv_lt_one_iff₀]; right
        have : (2 : ℝ) ^ 1 < (2 : ℝ) ^ (2 * j.val) :=
          pow_lt_pow_right₀ (by norm_num) (by omega)
        linarith
      hα_pos := fun _ ↦ by dsimp [fullConcreteParams]; positivity
      hα_lt := fun _ ↦ by
        dsimp [fullConcreteParams]
        rw [inv_pow, inv_lt_one_iff₀]; right
        have : (2 : ℝ) ^ 1 < (2 : ℝ) ^ (1000 * n) :=
          pow_lt_pow_right₀ (by norm_num) (by omega)
        linarith
      hrewcost := fun i ↦ by
        dsimp [fullConcreteParams]
        have hrc : (2 : ℝ) ^ (2 * (i.val + 1) + 1) -
            (if i.val = 0 then 0 else (2 : ℝ) ^ (2 * (i.val + 1))) ≥
            (2 : ℝ) ^ (2 * (i.val + 1)) := by
          rw [pow_succ]
          split_ifs <;> linarith [hpow_ge_one (2 * (i.val + 1))]
        linarith [hsum_filter i]
      h4eps := fun i ↦ by
        dsimp [fullConcreteParams]
        have hrc : (2 : ℝ) ^ (2 * (i.val + 1) + 1) -
            (if i.val = 0 then 0 else (2 : ℝ) ^ (2 * (i.val + 1))) ≥ 4 := by
          have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * (i.val + 1)) := by
            have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * (i.val + 1)) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            norm_num at this; exact this
          rw [pow_succ]; split_ifs <;> linarith
        have h1 : (2 : ℝ)⁻¹ ^ (100 * n) ≤ (2 : ℝ)⁻¹ ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        norm_num at h1; linarith
      hcost := fun i hi ↦ by
        dsimp [fullConcreteParams]
        rw [ite_eq_right (by omega)]
        linarith [hsum_filter i]
      haction1_step := fun i _ j j1 j2 hlt1 hlt2 ↦ by
        dsimp [fullConcreteParams]
        set d1 : ℕ := j1.val - j.val
        set d2 : ℕ := j2.val - j.val
        have hd1 : 0 < d1 := by have : j.val < j1.val := hlt1; omega
        have hd2 : d1 < d2 := by
          have : j.val < j1.val := hlt1; have : j1.val < j2.val := hlt2; omega
        have hsub1 : (j1.val : ℝ) - (j.val : ℝ) = (d1 : ℝ) := by
          have : j.val ≤ j1.val := hlt1.le; exact (Nat.cast_sub this).symm
        have hsub2 : (j2.val : ℝ) - (j.val : ℝ) = (d2 : ℝ) := by
          have : j.val ≤ j2.val := (lt_trans hlt1 hlt2).le
          exact (Nat.cast_sub this).symm
        have hfac : (2 : ℝ)⁻¹ ^ (2 * j2.val) * (d2 : ℝ) < (2 : ℝ)⁻¹ ^ (2 * j1.val) * (d1 : ℝ) := by
          have hpow : (2 : ℝ)⁻¹ ^ (2 * j2.val) =
              (2 : ℝ)⁻¹ ^ (2 * j1.val) * (2 : ℝ)⁻¹ ^ (2 * (j2.val - j1.val)) := by
            rw [← pow_add, show 2 * j1.val + 2 * (j2.val - j1.val) = 2 * j2.val by
              have : j1.val ≤ j2.val := hlt2.le; omega]
          rw [hpow, mul_assoc]
          refine mul_lt_mul_of_pos_left ?_ (by positivity)
          have hk : (d2 : ℝ) < (2 : ℝ) ^ (2 * (j2.val - j1.val)) * (d1 : ℝ) := by
            have hlin : ∀ m : ℕ, 1 ≤ m → (d1 + m : ℝ) < (2 : ℝ) ^ (2 * m) * (d1 : ℝ) := by
              intro m hm
              have hd1r : (1 : ℝ) ≤ (d1 : ℝ) := by exact_mod_cast hd1
              have hmr : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
              have h4m : ∀ k : ℕ, 1 ≤ k → (2 : ℝ) ^ (2 * k) ≥ 3 * (k : ℝ) + 1 := by
                intro k hk
                induction k with
                | zero => omega
                | succ t iht =>
                  by_cases ht : t = 0
                  · subst ht; norm_num
                  · have := iht (by omega)
                    rw [show 2 * (t + 1) = 2 * t + 2 by omega, pow_add]
                    norm_num; linarith
              have := h4m m hm
              nlinarith
            have hmeq : d2 = d1 + (j2.val - j1.val) := by omega
            have h1 := hlin (j2.val - j1.val) (by omega)
            rw [hmeq]; exact_mod_cast h1
          rw [inv_pow]
          have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (2 * (j2.val - j1.val)) := by positivity
          rw [← div_eq_inv_mul, div_lt_iff₀ hpos2]
          linarith
        have hδpos : (0 : ℝ) < 3 * (2 : ℝ)⁻¹ ^ (100 * n) := by positivity
        have hL : (2 : ℝ)⁻¹ ^ (2 * j2.val) *
            (3 * (j2.val : ℝ) * (2 : ℝ)⁻¹ ^ (100 * n) - 3 * (j.val : ℝ) * (2 : ℝ)⁻¹ ^ (100 * n)) =
            ((2 : ℝ)⁻¹ ^ (2 * j2.val) * (d2 : ℝ)) * (3 * (2 : ℝ)⁻¹ ^ (100 * n)) := by
          rw [← hsub2]; ring
        have hR : (2 : ℝ)⁻¹ ^ (2 * j1.val) *
            (3 * (j1.val : ℝ) * (2 : ℝ)⁻¹ ^ (100 * n) - 3 * (j.val : ℝ) * (2 : ℝ)⁻¹ ^ (100 * n)) =
            ((2 : ℝ)⁻¹ ^ (2 * j1.val) * (d1 : ℝ)) * (3 * (2 : ℝ)⁻¹ ^ (100 * n)) := by
          rw [← hsub1]; ring
        rw [hL, hR]
        exact mul_lt_mul_of_pos_right hfac hδpos
      hα_vs_gadget := fun i _ j j1 hlt ↦ by
        dsimp [fullConcreteParams]
        have hsum_ub : (2 : ℝ) ^ (2 * (i.val + 1) + 1) +
            ∑ k ∈ Finset.univ.filter (i < ·), (2 : ℝ) ^ (2 * (k.val + 1) + 1) ≤
            (2 : ℝ) ^ (2 * n + 2) := by
          have hsub : insert i (Finset.univ.filter (i < ·)) ⊆ Finset.univ := Finset.subset_univ _
          have hinm : i ∉ Finset.univ.filter (i < ·) := by simp
          have h1 := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun k : Fin n ↦ (2 : ℝ) ^ (2 * (k.val + 1) + 1)) hsub fun _ _ _ ↦ by positivity
          rw [Finset.sum_insert hinm] at h1
          have h2 : ∑ k : Fin n, (2 : ℝ) ^ (2 * (k.val + 1) + 1) =
              ∑ k ∈ Finset.range n, (2 : ℝ) ^ (2 * (k + 1) + 1) := by
            refine Finset.sum_bij (fun k _ ↦ k.val) (fun k _ ↦ Finset.mem_range.mpr k.isLt)
              (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ⟨⟨m, Finset.mem_range.mp hm⟩,
                Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
          rw [h2] at h1
          have hpoweq : (2 : ℝ) ^ (2 * (n + 1)) = (2 : ℝ) ^ (2 * n + 2) := by ring_nf
          linarith [sum_pow_two_step_le n]
        have hα_ub : (2 : ℝ)⁻¹ ^ (1000 * n) * (2 : ℝ) ^ (2 * n + 2) ≤ (2 : ℝ)⁻¹ ^ (900 * n) := by
          rw [inv_pow, inv_pow, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
          rw [inv_mul_eq_div, le_div_iff₀ (by positivity), ← pow_add]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        have hα_le : (2 : ℝ)⁻¹ ^ (1000 * n) * ((2 : ℝ) ^ (2 * (i.val + 1) + 1) +
            ∑ k ∈ Finset.univ.filter (i < ·), (2 : ℝ) ^ (2 * (k.val + 1) + 1)) ≤
            (2 : ℝ)⁻¹ ^ (900 * n) :=
          le_trans (mul_le_mul_of_nonneg_left hsum_ub (by positivity)) hα_ub
        have hδ_diff : (1 : ℝ) ≤ (j1.val : ℝ) - (j.val : ℝ) := by
          have : j.val + 1 ≤ j1.val := hlt
          have hsub : (j1.val : ℝ) - (j.val : ℝ) = ((j1.val - j.val : ℕ) : ℝ) :=
            (Nat.cast_sub (by omega)).symm
          rw [hsub]; exact_mod_cast (show 1 ≤ j1.val - j.val by omega)
        have hj1_le : 2 * j1.val ≤ 20 * n := by
          have := j1.isLt; have := fullGadgetCount_eq i.val; have := i.isLt; omega
        have hp_ge : (2 : ℝ)⁻¹ ^ (20 * n) ≤ (2 : ℝ)⁻¹ ^ (2 * j1.val) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hj1_le
        have hRHS_ge : (2 : ℝ)⁻¹ ^ (120 * n) < (2 : ℝ)⁻¹ ^ (2 * j1.val) *
            (3 * (j1.val : ℝ) * (2 : ℝ)⁻¹ ^ (100 * n) -
              3 * (j.val : ℝ) * (2 : ℝ)⁻¹ ^ (100 * n)) := by
          have hrew : 3 * (j1.val : ℝ) * (2 : ℝ)⁻¹ ^ (100 * n) -
              3 * (j.val : ℝ) * (2 : ℝ)⁻¹ ^ (100 * n) =
              3 * ((j1.val : ℝ) - (j.val : ℝ)) * (2 : ℝ)⁻¹ ^ (100 * n) := by ring
          rw [hrew]
          have h3 : (2 : ℝ)⁻¹ ^ (100 * n) <
              3 * ((j1.val : ℝ) - (j.val : ℝ)) * (2 : ℝ)⁻¹ ^ (100 * n) := by
            have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (100 * n) := by positivity
            nlinarith
          have h4 : (2 : ℝ)⁻¹ ^ (120 * n) = (2 : ℝ)⁻¹ ^ (20 * n) * (2 : ℝ)⁻¹ ^ (100 * n) := by
            rw [← pow_add, show 20 * n + 100 * n = 120 * n by omega]
          rw [h4]
          calc (2 : ℝ)⁻¹ ^ (20 * n) * (2 : ℝ)⁻¹ ^ (100 * n)
              ≤ (2 : ℝ)⁻¹ ^ (2 * j1.val) * (2 : ℝ)⁻¹ ^ (100 * n) :=
                mul_le_mul_of_nonneg_right hp_ge (by positivity)
            _ < (2 : ℝ)⁻¹ ^ (2 * j1.val) *
                (3 * ((j1.val : ℝ) - (j.val : ℝ)) * (2 : ℝ)⁻¹ ^ (100 * n)) :=
                mul_lt_mul_of_pos_left h3 (by positivity)
        have hlt_pow : (2 : ℝ)⁻¹ ^ (900 * n) < (2 : ℝ)⁻¹ ^ (120 * n) := by
          rw [inv_pow, inv_pow, inv_lt_inv₀ (by positivity) (by positivity)]
          exact pow_lt_pow_right₀ (by norm_num) (by omega)
        linarith
      hα_vs_reset := fun i i' _ ↦ by
        dsimp [fullConcreteParams]
        have hsum_ub : (2 : ℝ) ^ (2 * (i'.val + 1) + 1) +
            ∑ k ∈ Finset.univ.filter (i' < ·), (2 : ℝ) ^ (2 * (k.val + 1) + 1) ≤
            (2 : ℝ) ^ (2 * n + 2) := by
          have hsub : insert i' (Finset.univ.filter (i' < ·)) ⊆ Finset.univ := Finset.subset_univ _
          have hinm : i' ∉ Finset.univ.filter (i' < ·) := by simp
          have h1 := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun k : Fin n ↦ (2 : ℝ) ^ (2 * (k.val + 1) + 1)) hsub fun _ _ _ ↦ by positivity
          rw [Finset.sum_insert hinm] at h1
          have h2 : ∑ k : Fin n, (2 : ℝ) ^ (2 * (k.val + 1) + 1) =
              ∑ k ∈ Finset.range n, (2 : ℝ) ^ (2 * (k + 1) + 1) := by
            refine Finset.sum_bij (fun k _ ↦ k.val) (fun k _ ↦ Finset.mem_range.mpr k.isLt)
              (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ⟨⟨m, Finset.mem_range.mp hm⟩,
                Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
          rw [h2] at h1
          have hpoweq : (2 : ℝ) ^ (2 * (n + 1)) = (2 : ℝ) ^ (2 * n + 2) := by ring_nf
          linarith [sum_pow_two_step_le n]
        have hα_ub : (2 : ℝ)⁻¹ ^ (1000 * n) * (2 : ℝ) ^ (2 * n + 2) ≤ 1 := by
          rw [inv_pow, ← div_eq_inv_mul, div_le_one (by positivity)]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        have hα_le : (2 : ℝ)⁻¹ ^ (1000 * n) * ((2 : ℝ) ^ (2 * (i'.val + 1) + 1) +
            ∑ k ∈ Finset.univ.filter (i' < ·), (2 : ℝ) ^ (2 * (k.val + 1) + 1)) ≤ 1 :=
          le_trans (mul_le_mul_of_nonneg_left hsum_ub (by positivity)) hα_ub
        have hrc : (2 : ℝ) ^ (2 * (i.val + 1) + 1) -
            (if i.val = 0 then 0 else (2 : ℝ) ^ (2 * (i.val + 1))) ≥
            (2 : ℝ) ^ (2 * (i.val + 1)) := by
          rw [pow_succ]; split_ifs <;> linarith [hpow_ge_one (2 * (i.val + 1))]
        linarith [hsum_filter i] }

end Papers.arxiv_2212_00083
