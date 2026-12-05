module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuto Mitsunobu, Reiji Suda, Vorapong
   Suppakitpaisarn, "Worst-Case Analysis of LPT Scheduling on Small Number of Non-Identical
   Processors", arXiv:2203.02724, https://arxiv.org/abs/2203.02724. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02724.Domination
public import Papers.arxiv_2203_02724.Poly

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tight Approximation Ratio for `n = m + 1` and the `m = 2` Bound

This module formalizes Lemma 1 (, Section 2.1, Gonzalez–Ibarra–Sahni 1977) and
Theorem 1 (, Section 3) of Mitsunobu–Suda–Suppakitpaisarn (`arXiv:2203.02724`).

## Main definitions

* `Papers.arxiv_2203_02724.gisInstance`: the Gonzalez–Ibarra–Sahni lower-bound instance with
  `m` processors and `m + 1` tasks attaining approximation ratio `ρ_m` on every valid LPT schedule.

## Main results

* `Papers.arxiv_2203_02724.gisInstance_approxRatio`: `OPT = 1`, `LPT = ρ_m`, and `ρ_I = ρ_m`
  for `gisInstance m`.
* `Papers.arxiv_2203_02724.theorem_thm1`: every minimal instance `(m, m + 1, s, t)` has
  `ρ_I ≤ ρ_m`.
* `Papers.arxiv_2203_02724.lemma_lem1`: combined statement of Lemma 1 (attainment of `ρ_m` at
  `(m, m + 1)` and upper bound `ρ_I ≤ ρ_2` for all `2`-processor instances).
-/

public section

namespace Papers.arxiv_2203_02724

section GISLowerBound

/-- Recursive processor speeds for the Gonzalez–Ibarra–Sahni lower-bound instance:
`s(0) = 2` and `s(k + 1) = ρ_m · s(k) - 1`. -/
noncomputable def gisSpeedRec (m : ℕ) : ℕ → ℝ
  | 0 => 2
  | k + 1 => rho m * gisSpeedRec m k - 1

/-- Closed form `gisSpeedRec m k = 2 · ρ_m^k - ∑_{j=0}^{k-1} ρ_m^j`. -/
theorem gisSpeedRec_eq (m k : ℕ) :
    gisSpeedRec m k = 2 * (rho m) ^ k - ∑ j ∈ Finset.range k, (rho m) ^ j := by
  induction k with
  | zero => simp [gisSpeedRec]
  | succ k ih =>
    have hmul : rho m * ∑ j ∈ Finset.range k, (rho m) ^ j =
        (∑ j ∈ Finset.range (k + 1), (rho m) ^ j) - 1 := by
      clear ih
      rw [Finset.mul_sum]
      induction k with
      | zero => simp
      | succ j ihj =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ihj]
        ring
    simp only [gisSpeedRec, ih]
    rw [mul_sub, hmul]
    ring

/-- Step difference `gisSpeedRec m k - gisSpeedRec m (k + 1) = ρ_m^k · (3 - 2 ρ_m)`. -/
theorem gisSpeedRec_sub_succ (m k : ℕ) :
    gisSpeedRec m k - gisSpeedRec m (k + 1) = (rho m) ^ k * (3 - 2 * rho m) := by
  induction k with
  | zero =>
    simp [gisSpeedRec]
    ring
  | succ k ih =>
    simp only [gisSpeedRec]
    have h : (rho m * gisSpeedRec m k - 1) - (rho m * (rho m * gisSpeedRec m k - 1) - 1) =
        rho m * (gisSpeedRec m k - (rho m * gisSpeedRec m k - 1)) := by ring
    rw [h]
    change rho m * (gisSpeedRec m k - gisSpeedRec m (k + 1)) = _
    rw [ih]
    ring

/-- Strict monotonicity (decreasing) of `gisSpeedRec m` for `m ≥ 1`. -/
theorem gisSpeedRec_strictAnti {m : ℕ} (hm : 1 ≤ m) : StrictAnti (gisSpeedRec m) := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  have hdiff := gisSpeedRec_sub_succ m k
  have hpos : 0 < (rho m) ^ k * (3 - 2 * rho m) :=
    mul_pos (pow_pos (rho_pos m) k) (by linarith [rho_lt_three_halves hm])
  linarith

/-- Terminal relation `ρ_m · gisSpeedRec m (m - 1) = 2` for `m ≥ 1`. -/
theorem rho_mul_gisSpeedRec_last {m : ℕ} (hm : 1 ≤ m) :
    rho m * gisSpeedRec m (m - 1) = 2 := by
  rw [gisSpeedRec_eq]
  have hsum : rho m * ∑ j ∈ Finset.range (m - 1), (rho m) ^ j =
      ∑ k ∈ Finset.Ico 1 m, (rho m) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro a _ b _ h; omega
    · intro k hk
      obtain ⟨hk1, hkm⟩ := Finset.mem_Ico.mp hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _; ring
  have hpow : rho m * (2 * (rho m) ^ (m - 1)) = 2 * (rho m) ^ m := by
    rw [show 2 * (rho m) ^ m = rho m * (2 * (rho m) ^ (m - 1)) by
      have : (rho m) ^ m = rho m * (rho m) ^ (m - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hm]
      rw [this]; ring]
  rw [mul_sub, hpow, hsum]
  have hroot := charPoly_rho hm
  rw [charPoly_eq] at hroot
  linarith

/-- Every speed `gisSpeedRec m k` for `k < m` strictly exceeds `1`. -/
theorem one_lt_gisSpeedRec {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : k < m) :
    1 < gisSpeedRec m k := by
  have hle : gisSpeedRec m (m - 1) ≤ gisSpeedRec m k :=
    (gisSpeedRec_strictAnti hm).antitone (by omega)
  have hlast : 1 < gisSpeedRec m (m - 1) := by
    have hmul := rho_mul_gisSpeedRec_last hm
    have hlt := rho_lt_three_halves hm
    have hpos := rho_pos m
    nlinarith
  linarith

/-- The Gonzalez–Ibarra–Sahni instance with `m ≥ 1` processors and `m + 1` tasks attaining
approximation ratio `ρ_m` (Lemma 1 of `arXiv:2203.02724`). -/
noncomputable def gisInstance (m : ℕ) (hm : 1 ≤ m) : Instance m (m + 1) where
  speed p := gisSpeedRec m p.val
  size i := if i.val + 1 < m then gisSpeedRec m (i.val + 1) else 1
  speed_pos p := lt_trans zero_lt_one (one_lt_gisSpeedRec hm p.isLt)
  size_nonneg i := by
    split_ifs with h
    · exact (lt_trans zero_lt_one (one_lt_gisSpeedRec hm h)).le
    · norm_num

/-- Key identity: `(t(p) + 1) / s(p) = ρ_m` for every processor `p` in `gisInstance m hm`. -/
theorem gisInstance_completion_eq_rho {m : ℕ} (hm : 1 ≤ m) (p : Fin m) :
    ((gisInstance m hm).size p.castSucc + 1) / (gisInstance m hm).speed p = rho m := by
  dsimp [gisInstance]
  have hsp_pos : 0 < gisSpeedRec m p.val := lt_trans zero_lt_one (one_lt_gisSpeedRec hm p.isLt)
  rw [div_eq_iff hsp_pos.ne']
  split_ifs with h
  · simp only [gisSpeedRec]
    ring
  · have hp : p.val = m - 1 := by have := p.isLt; omega
    rw [hp]
    linarith [rho_mul_gisSpeedRec_last hm]

/-- `t(p) < s(p)` for every `p : Fin m` in `gisInstance m hm`. -/
theorem gisInstance_size_lt_speed {m : ℕ} (hm : 1 ≤ m) (p : Fin m) :
    (gisInstance m hm).size p.castSucc < (gisInstance m hm).speed p := by
  dsimp [gisInstance]
  split_ifs with h
  · exact gisSpeedRec_strictAnti hm (by omega : p.val < p.val + 1)
  · exact one_lt_gisSpeedRec hm p.isLt

/-- Total task size equals total processor speed in `gisInstance m hm`. -/
theorem gisInstance_sum_size_eq_sum_speed {m : ℕ} (hm : 1 ≤ m) :
    ∑ i : Fin (m + 1), (gisInstance m hm).size i =
      ∑ p : Fin m, (gisInstance m hm).speed p := by
  rw [Fin.sum_univ_castSucc]
  dsimp [gisInstance]
  have hlast : ¬ (m + 1 < m) := by omega
  simp only [hlast, ↓reduceIte]
  -- Split off index `0` from RHS and index `m - 1` from LHS.
  have hsum_eq :
      (∑ i : Fin m, if i.val + 1 < m then gisSpeedRec m (i.val + 1) else 1) + 1 =
        ∑ p : Fin m, gisSpeedRec m p.val := by
    have hsplit : ∑ i : Fin m, (if i.val + 1 < m then gisSpeedRec m (i.val + 1) else 1) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val + 1 < m),
          gisSpeedRec m (i.val + 1)) + 1 := by
      have hlast_m : (⟨m - 1, by omega⟩ : Fin m) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ hlast_m]
      have hcond1 : ¬ ((m - 1) + 1 < m) := by omega
      simp only [hcond1, ↓reduceIte]
      rw [add_comm]
      congr 1
      have hfilt : Finset.univ.erase (⟨m - 1, by omega⟩ : Fin m) =
          Finset.univ.filter (fun i : Fin m ↦ i.val + 1 < m) := by
        ext i
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and,
          ne_eq, Fin.ext_iff]
        have := i.isLt
        omega
      rw [hfilt]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i.val + 1 < m := (Finset.mem_filter.mp hi).2
      simp [hi']
    rw [hsplit]
    have h0 : (⟨0, by omega⟩ : Fin m) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ h0]
    have hs0 : gisSpeedRec m 0 = 2 := rfl
    rw [hs0]
    have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val + 1 < m),
        gisSpeedRec m (i.val + 1) =
        ∑ p ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), gisSpeedRec m p.val := by
      refine Finset.sum_bij (fun i hi ↦ ⟨i.val + 1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff]
        omega
      · intro a _ b _ h
        ext; exact Nat.succ.inj (congrArg Fin.val h)
      · intro p hp
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff] at hp
        have hp_lt := p.isLt
        refine ⟨⟨p.val - 1, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · ext; dsimp; omega
      · intro i _; rfl
    rw [hbij]
    ring
  simpa only [Fin.val_castSucc] using hsum_eq

/-- Optimal makespan of `gisInstance m hm` equals `1`. -/
theorem optMakespan_gisInstance {m : ℕ} (hm : 1 ≤ m) :
    optMakespan (gisInstance m hm) = 1 := by
  apply le_antisymm
  · -- Construct the optimal schedule mapping `i < m - 1 ↦ i + 1` and `{m - 1, m} ↦ 0`.
    let A_opt : Fin (m + 1) → Fin m := fun i ↦
      if h : i.val + 1 < m then ⟨i.val + 1, h⟩ else ⟨0, by omega⟩
    refine le_trans (optMakespan_le (gisInstance m hm) A_opt) ?_
    rw [makespan_le_iff (by omega)]
    intro p
    rw [completionTime_eq_div, div_le_one ((gisInstance m hm).speed_pos p), workload_eq_sum]
    by_cases hp0 : p.val = 0
    · have hp_eq : p = ⟨0, by omega⟩ := Fin.ext hp0
      rw [hp_eq]
      have hts : taskSet A_opt ⟨0, by omega⟩ =
          {⟨m - 1, by omega⟩, ⟨m, by omega⟩} := by
        ext i
        simp only [mem_taskSet, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, A_opt]
        split_ifs with h
        · constructor
          · intro h0; simp at h0
          · rintro (h1 | h2) <;> omega
        · have := i.isLt
          constructor
          · intro _; omega
          · intro _; rfl
      rw [hts, Finset.sum_pair (by intro h; have h' : m - 1 = m := congrArg Fin.val h; omega)]
      dsimp [gisInstance]
      have h1 : ¬ ((m - 1) + 1 < m) := by omega
      have h2 : ¬ (m + 1 < m) := by omega
      simp only [h1, h2, ↓reduceIte, gisSpeedRec]
      norm_num
    · have hts : taskSet A_opt p = {⟨p.val - 1, by have := p.isLt; omega⟩} := by
        ext i
        simp only [mem_taskSet, Finset.mem_singleton, Fin.ext_iff, A_opt]
        split_ifs with h
        · change i.val + 1 = p.val ↔ i.val = p.val - 1
          omega
        · change 0 = p.val ↔ i.val = p.val - 1
          have := i.isLt
          omega
      rw [hts, Finset.sum_singleton]
      dsimp [gisInstance]
      have hcond : p.val - 1 + 1 < m := by have := p.isLt; omega
      simp only [hcond, ↓reduceIte]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ p.val)]
  · have hsum := sum_size_le_optMakespan_mul_sum_speed (gisInstance m hm) (by omega)
    rw [gisInstance_sum_size_eq_sum_speed hm] at hsum
    have hsp_pos : 0 < ∑ p : Fin m, (gisInstance m hm).speed p :=
      Finset.sum_pos (fun p _ ↦ (gisInstance m hm).speed_pos p)
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
    nlinarith

/-- Every valid LPT schedule on `gisInstance m hm` has makespan exactly `ρ_m`. -/
theorem makespan_gisInstance_of_isLPTSchedule {m : ℕ} (hm : 1 ≤ m) {A : Fin (m + 1) → Fin m}
    (hA : IsLPTSchedule (gisInstance m hm) A) :
    makespan (gisInstance m hm) A = rho m := by
  let I := gisInstance m hm
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · -- `m = 1`: `ρ_1 = 1`, `OPT = 1`, unique schedule.
    have hall : ∀ B : Fin 2 → Fin 1, B = A := fun B ↦ by funext i; exact Subsingleton.elim _ _
    obtain ⟨B, hB⟩ := exists_optAssignment I Nat.one_pos
    rw [← hall B, (isOptimal_iff I B).mp hB, optMakespan_gisInstance le_rfl, rho_one]
  · -- `m ≥ 2`: `1 < ρ_m`, strictly decreasing speeds and first `m - 1` task sizes.
    obtain ⟨σ, hσ⟩ := (isLPTSchedule_iff I A).mp hA
    obtain ⟨hσ_anti, hσ_min⟩ := (isLPTScheduleWith_iff I A σ).mp hσ
    have hrho_gt1 : 1 < rho m := one_lt_rho hm2
    -- First show `I.size (σ k) = I.size k` for all `k : Fin (m + 1)`.
    have hsize_anti : Antitone I.size := by
      intro a b hab
      dsimp [I, gisInstance]
      by_cases ha : a.val + 1 < m <;> by_cases hb : b.val + 1 < m <;>
        simp only [ha, hb, ↓reduceIte]
      · rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · exact ((gisSpeedRec_strictAnti hm) (by omega : a.val + 1 < b.val + 1)).le
      · exact (one_lt_gisSpeedRec hm ha).le
      · have hab' : a.val ≤ b.val := hab; omega
      · exact le_rfl
    have hσ_size : ∀ k : Fin (m + 1), I.size (σ k) = I.size k := by
      -- Two antitone sequences that are permutations of each other are pointwise equal.
      have hcard_ge : ∀ c : ℝ,
          (Finset.univ.filter (fun k : Fin (m + 1) ↦ c ≤ I.size (σ k))).card =
            (Finset.univ.filter (fun k : Fin (m + 1) ↦ c ≤ I.size k)).card := by
        intro c
        refine Finset.card_bij (fun k _ ↦ σ k) ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
        · intro a _ b _ h; exact σ.injective h
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨σ.symm j, by simp [hj], σ.apply_symm_apply j⟩
      intro k
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle := hcard_ge (I.size k)
        have hsub : Finset.univ.filter (fun j : Fin (m + 1) ↦ I.size k ≤ I.size (σ j)) ⊂
            Finset.univ.filter (fun j : Fin (m + 1) ↦ I.size k ≤ I.size j) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun j hj ↦ ?_, fun heq ↦ ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            have hjk : j < k := by
              by_contra hge
              push Not at hge
              have h1 : I.size (σ j) ≤ I.size (σ k) := hσ_anti hge
              linarith
            exact hsize_anti hjk.le
          · have hk_mem : k ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ I.size k ≤ I.size j) := by
              simp
            rw [← heq] at hk_mem
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk_mem
            linarith
        exact absurd (Finset.card_lt_card hsub) (not_lt.mpr hle.ge)
      · have hle := hcard_ge (I.size (σ k))
        have hsub : Finset.univ.filter (fun j : Fin (m + 1) ↦ I.size (σ k) ≤ I.size j) ⊂
            Finset.univ.filter (fun j : Fin (m + 1) ↦ I.size (σ k) ≤ I.size (σ j)) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun j hj ↦ ?_, fun heq ↦ ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            have hjk : j < k := by
              by_contra hge
              push Not at hge
              have h1 : I.size j ≤ I.size k := hsize_anti hge
              linarith
            exact hσ_anti hjk.le
          · have hk_mem :
                k ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ I.size (σ k) ≤ I.size (σ j)) := by
              simp
            rw [← heq] at hk_mem
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk_mem
            linarith
        exact absurd (Finset.card_lt_card hsub) (not_lt.mpr hle.le)
    -- Prove by strong induction on `k < m` that `A (σ k) = ⟨k, _⟩`.
    have hassign_nat : ∀ k : ℕ, (hk : k < m) → A (σ (⟨k, hk⟩ : Fin m).castSucc) = ⟨k, hk⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk
        let kf : Fin m := ⟨k, hk⟩
        -- Compute `prefixWorkload` at step `kf.castSucc`.
        have hpw_lt : ∀ j : Fin m, j < kf →
            prefixWorkload I A σ kf.castSucc j = I.size j.castSucc := by
          intro j hjk
          rw [prefixWorkload_eq_sum]
          have hfilt : Finset.univ.filter (fun r : Fin (m + 1) ↦ r < kf.castSucc ∧ A (σ r) = j) =
              {j.castSucc} := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨hrk, hAr⟩
              have hr_lt_k : r.val < k := hrk
              have hr_lt_m : r.val < m := by omega
              let r' : Fin m := ⟨r.val, hr_lt_m⟩
              have hr_eq : r = r'.castSucc := by ext; rfl
              rw [hr_eq] at hAr
              have hAr' : A (σ r'.castSucc) = r' := ih r.val hr_lt_k hr_lt_m
              have hr'j : r' = j := hAr'.symm.trans hAr
              rw [hr_eq, hr'j]
            · rintro rfl
              exact ⟨Fin.castSucc_lt_castSucc_iff.mpr hjk, ih j.val hjk j.isLt⟩
          rw [hfilt, Finset.sum_singleton, hσ_size]
        have hpw_ge : ∀ p : Fin m, kf ≤ p → prefixWorkload I A σ kf.castSucc p = 0 := by
          intro p hkp
          rw [prefixWorkload_eq_sum]
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          rw [Finset.mem_filter] at hr
          have hr_lt_k : r.val < k := hr.2.1
          have hr_lt_m : r.val < m := by omega
          let r' : Fin m := ⟨r.val, hr_lt_m⟩
          have hr_eq : r = r'.castSucc := by ext; rfl
          have hAr' : A (σ r'.castSucc) = r' := ih r.val hr_lt_k hr_lt_m
          have hcontra : r' = p := hAr'.symm.trans (hr_eq ▸ hr.2.2)
          have hval : r'.val = p.val := congrArg Fin.val hcontra
          have hr'v : r'.val = r.val := rfl
          have hkp' : k ≤ p.val := hkp
          omega
        -- Step `kf.castSucc` must choose `kf` because every other processor is strictly worse.
        have hstep := hσ_min kf.castSucc kf
        have hval_k : (prefixWorkload I A σ kf.castSucc kf + I.size (σ kf.castSucc)) / I.speed kf <
            1 := by
          rw [hpw_ge kf le_rfl, zero_add, hσ_size, div_lt_one (I.speed_pos kf)]
          exact gisInstance_size_lt_speed hm kf
        by_contra hne
        let q := A (σ kf.castSucc)
        rcases lt_or_gt_of_ne (show q ≠ kf from hne) with hqk | hkq
        · have hge_rho : rho m ≤
              (prefixWorkload I A σ kf.castSucc q + I.size (σ kf.castSucc)) / I.speed q := by
            rw [hpw_lt q hqk, hσ_size]
            have h1 : 1 ≤ I.size kf.castSucc := by
              dsimp [I, gisInstance]
              split_ifs with h
              · exact (one_lt_gisSpeedRec hm h).le
              · exact le_rfl
            have hdiv := div_le_div_of_nonneg_right
              (add_le_add_right h1 (I.size q.castSucc)) (I.speed_pos q).le
            rwa [gisInstance_completion_eq_rho hm q] at hdiv
          linarith
        · have hstrict :
              (prefixWorkload I A σ kf.castSucc kf + I.size (σ kf.castSucc)) / I.speed kf <
                (prefixWorkload I A σ kf.castSucc q + I.size (σ kf.castSucc)) / I.speed q := by
            rw [hpw_ge kf le_rfl, hpw_ge q hkq.le, zero_add, hσ_size]
            have hsz_pos : 0 < I.size kf.castSucc := by
              dsimp [I, gisInstance]
              split_ifs with h
              · exact lt_trans zero_lt_one (one_lt_gisSpeedRec hm h)
              · norm_num
            exact div_lt_div_of_pos_left hsz_pos (I.speed_pos q)
              (gisSpeedRec_strictAnti hm hkq)
          linarith
    have hassign : ∀ k : Fin m, A (σ k.castSucc) = k := fun k ↦ hassign_nat k.val k.isLt
    -- Now compute the workload of every processor after all `m + 1` tasks are assigned.
    let q_last : Fin m := A (σ (Fin.last m))
    have hwork_all : ∀ p : Fin m,
        workload I A p = I.size p.castSucc + if q_last = p then 1 else 0 := by
      intro p
      rw [workload_eq_sum]
      have hts : taskSet A p =
          if q_last = p then {σ p.castSucc, σ (Fin.last m)} else {σ p.castSucc} := by
        ext x
        split_ifs with hqp
        · simp only [mem_taskSet, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hAx
            have hxr : x = σ (σ.symm x) := (σ.apply_symm_apply x).symm
            rw [hxr] at hAx ⊢
            generalize hr : σ.symm x = r at hAx ⊢
            revert hAx
            refine Fin.lastCases (fun _ ↦ Or.inr rfl) (fun j hAj ↦ Or.inl ?_) r
            have hjp : j = p := (hassign j).symm.trans hAj
            rw [hjp]
          · rintro (rfl | rfl)
            · exact hassign p
            · exact hqp
        · simp only [mem_taskSet, Finset.mem_singleton]
          constructor
          · intro hAx
            have hxr : x = σ (σ.symm x) := (σ.apply_symm_apply x).symm
            rw [hxr] at hAx ⊢
            generalize hr : σ.symm x = r at hAx ⊢
            revert hAx
            refine Fin.lastCases (fun hAl ↦ absurd hAl hqp) (fun j hAj ↦ ?_) r
            have hjp : j = p := (hassign j).symm.trans hAj
            rw [hjp]
          · rintro rfl
            exact hassign p
      rw [hts]
      split_ifs with hqp
      · have hne : σ p.castSucc ≠ σ (Fin.last m) :=
          fun h ↦ absurd (σ.injective h) (ne_of_lt (Fin.castSucc_lt_last p))
        rw [Finset.sum_pair hne, hσ_size, hσ_size]
        have hlast_sz : I.size (Fin.last m) = 1 := by
          dsimp [I, gisInstance]
          have hnot : ¬ (m + 1 < m) := by omega
          simp [hnot]
        rw [hlast_sz]
      · rw [Finset.sum_singleton, hσ_size, add_zero]
    -- Every processor has completion time ≤ ρ_m, and `q_last` attains ρ_m.
    apply le_antisymm
    · rw [makespan_le_iff (by omega)]
      intro p
      rw [completionTime_eq_div, hwork_all p]
      split_ifs
      · exact le_of_eq (gisInstance_completion_eq_rho hm p)
      · rw [add_zero]
        exact le_trans ((div_lt_one (I.speed_pos p)).mpr (gisInstance_size_lt_speed hm p)).le
          hrho_gt1.le
    · have hql : completionTime I A q_last = rho m := by
        rw [completionTime_eq_div, hwork_all q_last]
        simp only [↓reduceIte]
        exact gisInstance_completion_eq_rho hm q_last
      rw [← hql]
      exact completionTime_le_makespan I A q_last

/-- The worst-case LPT makespan of `gisInstance m hm` equals `ρ_m`. -/
theorem lptMakespan_gisInstance {m : ℕ} (hm : 1 ≤ m) :
    lptMakespan (gisInstance m hm) = rho m := by
  obtain ⟨A, hA, hAm⟩ := exists_lptSchedule_eq_lptMakespan (gisInstance m hm) (by omega)
  rw [← hAm]
  exact makespan_gisInstance_of_isLPTSchedule hm hA

/-- The approximation ratio of `gisInstance m hm` equals `ρ_m`. -/
theorem approxRatio_gisInstance {m : ℕ} (hm : 1 ≤ m) :
    approxRatio (gisInstance m hm) = rho m := by
  rw [approxRatio_eq_div, lptMakespan_gisInstance hm, optMakespan_gisInstance hm, div_one]

/-- In any minimal instance `(m, n)` with `n ≥ m + 1`, we have `ρ_m' < ρ_I` for all
`1 ≤ m' ≤ m` with `(m', m' + 1) ≠ (m, n)`. -/
theorem rho_lt_approxRatio_of_minimal {m n m' : ℕ} {I : Instance m n}
    (hmin : IsMinimal I) (hm'1 : 1 ≤ m') (hm'le : m' ≤ m) (hn'le : m' + 1 ≤ n)
    (hne : (m', m' + 1) ≠ (m, n)) :
    rho m' < approxRatio I := by
  have hlt := ((isMinimal_iff I).mp hmin).2.2.2 m' (m' + 1) hm'le hn'le hne
    (gisInstance m' hm'1) (by omega) (by omega)
    (by rw [optMakespan_gisInstance hm'1]; norm_num)
  rwa [approxRatio_gisInstance hm'1] at hlt

end GISLowerBound

section Theorem1AndLemma1

/-- Geometric chain helper: if `u (k + 1) ≥ ρ * u k - 1` for `a ≤ k < b` with `0 ≤ ρ`, then
`u b ≥ ρ^(b - a) * u a - ∑ j ∈ Finset.range (b - a), ρ^j`. -/
theorem linear_chain_bound {u : ℕ → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) {a b : ℕ} (hab : a ≤ b)
    (hstep : ∀ k, a ≤ k → k < b → ρ * u k - 1 ≤ u (k + 1)) :
    ρ ^ (b - a) * u a - ∑ j ∈ Finset.range (b - a), ρ ^ j ≤ u b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    have hk_step := hstep k hak (Nat.lt_succ_self k)
    have hih := ih (fun j hj1 hj2 ↦ hstep j hj1 (Nat.lt_succ_of_lt hj2))
    have hmul : ρ * (ρ ^ (k - a) * u a - ∑ j ∈ Finset.range (k - a), ρ ^ j) ≤ ρ * u k :=
      mul_le_mul_of_nonneg_left hih hρ
    have hsub : k + 1 - a = (k - a) + 1 := by omega
    rw [hsub]
    have hsum : ρ * ∑ j ∈ Finset.range (k - a), ρ ^ j + 1 =
        ∑ j ∈ Finset.range ((k - a) + 1), ρ ^ j := by
      rw [Finset.mul_sum]
      clear hih hmul hk_step hstep
      induction (k - a) with
      | zero => simp
      | succ d ihd =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        linarith [show ρ * ρ ^ d = ρ ^ (d + 1) by ring]
    have hpow : ρ * (ρ ^ (k - a) * u a) = ρ ^ ((k - a) + 1) * u a := by ring
    linarith

/-- **Theorem 1** (, Section 3 of `arXiv:2203.02724`):
If `I = (m, m + 1, s, t)` is minimal, then its approximation ratio is at most `ρ_m`. -/
theorem theorem_thm1 {m : ℕ} {I : Instance m (m + 1)} (hmin : IsMinimal I) :
    approxRatio I ≤ rho m := by
  have hm := ((isMinimal_iff I).mp hmin).1
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · rw [approxRatio_one_proc I ((isMinimal_iff I).mp hmin).2.2.1, rho_one]
  · -- Normalize `I` canonically.
    obtain ⟨I', A, A_opt, hmin', hnorm', hratio', hord', hmax', hoptA', _, htie'⟩ :=
      exists_canonical_minimal hmin
    rw [← hratio']
    obtain ⟨_, _, _, hspeed', hsize', hlast'⟩ := (isNormalized_iff I').mp hnorm'
    let ρ := approxRatio I'
    have hρ_gt1 : 1 < ρ := one_lt_approxRatio_of_minimal hmin' (by simp; omega)
    have hρ_pos : 0 < ρ := by linarith
    -- Step 1: In `T'_I`, every processor has exactly 1 task, and `T'_I(p) = {p}`.
    have hne_lpt : ∀ p : Fin m, (lptWithoutLast A p).Nonempty := fun p ↦
      lemma_sec31_lpt hmin' hnorm' hord' hmax' hoptA' hρ_gt1 p
    have hcard_lpt : ∀ p : Fin m, (lptWithoutLast A p).card = 1 := by
      have hsum := sum_card_lptWithoutLast A (Nat.succ_pos m)
      simp only [Nat.add_sub_cancel] at hsum
      intro p
      by_contra hne1
      have hge1 : ∀ q : Fin m, 1 ≤ (lptWithoutLast A q).card :=
        fun q ↦ Finset.card_pos.mpr (hne_lpt q)
      have hge2 : 2 ≤ (lptWithoutLast A p).card := by have := hge1 p; omega
      have hsum_gt : m + 1 ≤ ∑ q : Fin m, (lptWithoutLast A q).card := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
        have hrest : m - 1 ≤ ∑ q ∈ Finset.univ.erase p, (lptWithoutLast A q).card := by
          calc m - 1 = ∑ _q ∈ Finset.univ.erase p, 1 := by
                simp [Finset.card_erase_of_mem (Finset.mem_univ p)]
            _ ≤ ∑ q ∈ Finset.univ.erase p, (lptWithoutLast A q).card :=
                Finset.sum_le_sum fun q _ ↦ hge1 q
        omega
      omega
    have hfirst_strict := firstTask_strictMono hnorm' hord' htie' hne_lpt
    have hfirst_val : ∀ p : Fin m, ((lptWithoutLast A p).min' (hne_lpt p)).val = p.val := by
      have hlo : ∀ k : ℕ, (hk : k < m) →
          k ≤ ((lptWithoutLast A ⟨k, hk⟩).min' (hne_lpt ⟨k, hk⟩)).val := by
        intro k
        induction k with
        | zero => intro _; exact Nat.zero_le _
        | succ k ih =>
          intro hk
          have hlt : ((lptWithoutLast A ⟨k, by omega⟩).min' (hne_lpt ⟨k, by omega⟩)).val <
              ((lptWithoutLast A ⟨k + 1, hk⟩).min' (hne_lpt ⟨k + 1, hk⟩)).val :=
            hfirst_strict (by change k < k + 1; omega)
          have hih := ih (by omega)
          omega
      have hhi : ∀ d : ℕ, ∀ k : ℕ, (hk : k < m) → m - 1 - k = d →
          ((lptWithoutLast A ⟨k, hk⟩).min' (hne_lpt ⟨k, hk⟩)).val ≤ k := by
        intro d
        induction d with
        | zero =>
          intro k hk hd
          have hmem := Finset.min'_mem (lptWithoutLast A ⟨k, hk⟩) (hne_lpt ⟨k, hk⟩)
          have h1 := (mem_lptWithoutLast.mp hmem).2
          omega
        | succ d ih =>
          intro k hk hd
          have hlt : ((lptWithoutLast A ⟨k, hk⟩).min' (hne_lpt ⟨k, hk⟩)).val <
              ((lptWithoutLast A ⟨k + 1, by omega⟩).min' (hne_lpt ⟨k + 1, by omega⟩)).val :=
            hfirst_strict (by change k < k + 1; omega)
          have hih := ih (k + 1) (by omega) (by omega)
          omega
      intro p
      exact le_antisymm (hhi (m - 1 - p.val) p.val p.isLt rfl) (hlo p.val p.isLt)
    have hlpt_eq : ∀ p : Fin m, lptWithoutLast A p = {p.castSucc} := by
      intro p
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hcard_lpt p)
      have hx_min : x = (lptWithoutLast A p).min' (hne_lpt p) := by
        have hmem : (lptWithoutLast A p).min' (hne_lpt p) ∈ ({x} : Finset (Fin (m + 1))) :=
          hx ▸ Finset.min'_mem (lptWithoutLast A p) (hne_lpt p)
        exact (Finset.mem_singleton.mp hmem).symm
      have hx_eq : x = p.castSucc := by
        ext; rw [hx_min, hfirst_val p]; rfl
      rw [hx, hx_eq]
    have hsec21_eq : ∀ p : Fin m, ρ * I'.speed p ≤ I'.size p.castSucc + 1 := by
      intro p
      have h := lemma_sec21 hmin' hnorm' hord' hmax' p
      rw [workloadWithoutLast_eq_sum, hlpt_eq p, Finset.sum_singleton] at h
      exact (le_div_iff₀ (I'.speed_pos p)).mp h
    -- Step 2: In `A_opt`, `|T*_I(0)| = 2` and `|T*_I(p)| = 1` for `p ≥ 1`.
    let p0 : Fin m := ⟨0, hm⟩
    have hne_opt : ∀ p : Fin m, (taskSet A_opt p).Nonempty := fun p ↦
      lemma_sec31_opt hmin' hnorm' hord' hmax' hoptA' p
    have hcard_p0_ge2 : 2 ≤ (taskSet A_opt p0).card :=
      lemma_sec32 hmin' hnorm' hord' hmax' hoptA' hm2
    have hcard_opt_sum : ∑ p : Fin m, (taskSet A_opt p).card = m + 1 := sum_card_taskSet A_opt
    have hcard_opt_rest : ∀ p : Fin m, p ≠ p0 → (taskSet A_opt p).card = 1 := by
      intro p hp
      by_contra hne1
      have hge1 : ∀ q : Fin m, 1 ≤ (taskSet A_opt q).card :=
        fun q ↦ Finset.card_pos.mpr (hne_opt q)
      have hge2 : 2 ≤ (taskSet A_opt p).card := by have := hge1 p; omega
      have hsum_ge : m + 2 ≤ ∑ q : Fin m, (taskSet A_opt q).card := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0)]
        have hp_mem : p ∈ Finset.univ.erase p0 := Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩
        rw [← Finset.add_sum_erase _ _ hp_mem]
        have hrest : m - 2 ≤ ∑ q ∈ (Finset.univ.erase p0).erase p, (taskSet A_opt q).card := by
          calc m - 2 = ∑ _q ∈ (Finset.univ.erase p0).erase p, 1 := by
                simp only [Finset.sum_const, Finset.card_erase_of_mem hp_mem,
                  Finset.card_erase_of_mem (Finset.mem_univ p0), Finset.card_univ,
                  Fintype.card_fin, smul_eq_mul, mul_one]
                omega
            _ ≤ ∑ q ∈ (Finset.univ.erase p0).erase p, (taskSet A_opt q).card :=
                Finset.sum_le_sum fun q _ ↦ hge1 q
        omega
      omega
    -- Step 3: Self-domination forces `T*_I(p) = {p - 1}` for all `1 ≤ p < m`.
    have hopt_single_lt : ∀ p : Fin m, p ≠ p0 →
        ∃ j : Fin (m + 1), taskSet A_opt p = {j} ∧ j.val < p.val := by
      intro p hp
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (hcard_opt_rest p hp)
      refine ⟨j, hj, ?_⟩
      by_contra hge
      push Not at hge
      have hdom : Dominates I' A A_opt p p := by
        rw [dominates_iff]
        refine ⟨le_rfl, fun _ ↦ p.castSucc, fun _ _ ↦ by rw [hlpt_eq p]; simp, fun i hi ↦ ?_⟩
        rw [hlpt_eq p, Finset.mem_singleton] at hi
        subst hi
        rw [hj]
        simp only [Finset.filter_singleton, ↓reduceIte, Finset.sum_singleton]
        exact hsize' (Fin.le_iff_val_le_val.mpr hge)
      exact principle_of_domination hmin' hnorm' hord' hmax' hoptA' p p hdom
    have hopt_eq_nat : ∀ k : ℕ, (hk : k < m) → k ≠ 0 →
        taskSet A_opt ⟨k, hk⟩ = {⟨k - 1, by omega⟩} := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk hk0
        let pf : Fin m := ⟨k, hk⟩
        have hpf_ne : pf ≠ p0 := fun h ↦ hk0 (congrArg Fin.val h)
        obtain ⟨j, hj_eq, hj_lt⟩ := hopt_single_lt pf hpf_ne
        have hj_val : j.val = k - 1 := by
          by_contra hne
          have hj_lt_k : j.val < k := hj_lt
          have hj_lt' : j.val + 1 < k := by omega
          let q : Fin m := ⟨j.val + 1, by omega⟩
          have hq_eq := ih (j.val + 1) hj_lt' (by omega) (by omega)
          have hj_in_q : j ∈ taskSet A_opt q := by
            rw [hq_eq, Finset.mem_singleton]
            ext; simp
          have hj_in_p : j ∈ taskSet A_opt pf := by rw [hj_eq]; simp
          have hqp : q = pf := (mem_taskSet.mp hj_in_q).symm.trans (mem_taskSet.mp hj_in_p)
          have hval := congrArg Fin.val hqp
          dsimp [q, pf] at hval
          omega
        rw [hj_eq]
        congr 1
        ext; exact hj_val
    have hopt_eq : ∀ p : Fin m, p ≠ p0 →
        taskSet A_opt p = {⟨p.val - 1, by have := p.isLt; omega⟩} :=
      fun p hp ↦ hopt_eq_nat p.val p.isLt (fun h ↦ hp (Fin.ext h))
    -- Consequently `T*_I(0) = {m - 1, m}`.
    have hopt_p0 : taskSet A_opt p0 = {⟨m - 1, by omega⟩, ⟨m, by omega⟩} := by
      ext j
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hj0
        by_contra hneither
        push Not at hneither
        have hj_lt : j.val + 1 < m := by
          have := j.isLt
          have h1 : j.val ≠ m - 1 := fun h ↦ hneither.1 (Fin.ext h)
          have h2 : j.val ≠ m := fun h ↦ hneither.2 (Fin.ext h)
          omega
        let q : Fin m := ⟨j.val + 1, hj_lt⟩
        have hq_ne : q ≠ p0 := by intro h; have := congrArg Fin.val h; simp [q, p0] at this
        have hj_in_q : j ∈ taskSet A_opt q := by
          rw [hopt_eq q hq_ne, Finset.mem_singleton]; ext; simp [q]
        exact hq_ne ((mem_taskSet.mp hj_in_q).symm.trans (mem_taskSet.mp hj0))
      · rintro (rfl | rfl)
        · by_contra hnot0
          have hAq : A_opt ⟨m - 1, by omega⟩ ≠ p0 := fun h ↦ hnot0 (mem_taskSet.mpr h)
          have hmem : (⟨m - 1, by omega⟩ : Fin (m + 1)) ∈
              taskSet A_opt (A_opt ⟨m - 1, by omega⟩) := mem_taskSet.mpr rfl
          rw [hopt_eq _ hAq, Finset.mem_singleton] at hmem
          have hval : m - 1 = (A_opt ⟨m - 1, by omega⟩).val - 1 := congrArg Fin.val hmem
          have hlt := (A_opt ⟨m - 1, by omega⟩).isLt
          omega
        · by_contra hnot0
          have hAq : A_opt ⟨m, by omega⟩ ≠ p0 := fun h ↦ hnot0 (mem_taskSet.mpr h)
          have hmem : (⟨m, by omega⟩ : Fin (m + 1)) ∈
              taskSet A_opt (A_opt ⟨m, by omega⟩) := mem_taskSet.mpr rfl
          rw [hopt_eq _ hAq, Finset.mem_singleton] at hmem
          have hval : m = (A_opt ⟨m, by omega⟩).val - 1 := congrArg Fin.val hmem
          have hlt := (A_opt ⟨m, by omega⟩).isLt
          omega
    -- Step 4: Extract speed-task inequalities and close via `charPoly m ρ ≤ 0`.
    have hs0_ge : I'.size ⟨m - 1, by omega⟩ + 1 ≤ I'.speed p0 := by
      have hw := workload_le_speed_of_optimal hnorm' hoptA' p0
      rw [workload_eq_sum, hopt_p0,
        Finset.sum_pair (by intro h; have h' : m - 1 = m := congrArg Fin.val h; omega)] at hw
      have hmlast : I'.size ⟨m, by omega⟩ = 1 := hlast'
      linarith
    have hs0_ge2 : 2 ≤ I'.speed p0 := by
      linarith [one_le_size_of_normalized hnorm' ⟨m - 1, by omega⟩]
    have hsp_step : ∀ k : ℕ, (hk : k + 1 < m) →
        ρ * I'.speed ⟨k, by omega⟩ - 1 ≤ I'.speed ⟨k + 1, hk⟩ := by
      intro k hk
      let q : Fin m := ⟨k + 1, hk⟩
      have hq_ne : q ≠ p0 := by intro h; have := congrArg Fin.val h; simp [q, p0] at this
      have hwk := workload_le_speed_of_optimal hnorm' hoptA' q
      rw [workload_eq_sum, hopt_eq q hq_ne, Finset.sum_singleton] at hwk
      have hsec := hsec21_eq ⟨k, by omega⟩
      have hidx : (⟨k + 1 - 1, by omega⟩ : Fin (m + 1)) = (⟨k, by omega⟩ : Fin m).castSucc := by
        ext; change k + 1 - 1 = k; omega
      rw [hidx] at hwk
      linarith
    let u : ℕ → ℝ := fun k ↦ if h : k < m then I'.speed ⟨k, h⟩ else 0
    have hchain := linear_chain_bound (u := u) hρ_pos.le (a := 0) (b := m - 1) (Nat.zero_le _)
      (fun k _ hk ↦ by
        simp only [u, show k < m by omega, show k + 1 < m by omega, ↓reduceDIte]
        exact hsp_step k (by omega))
    simp only [Nat.sub_zero, u, hm, show m - 1 < m by omega, ↓reduceDIte] at hchain
    have hs0_ge_last : ρ * I'.speed ⟨m - 1, by omega⟩ ≤ I'.speed p0 := by
      have hsec := hsec21_eq ⟨m - 1, by omega⟩
      have hcast : (⟨m - 1, by omega⟩ : Fin m).castSucc = ⟨m - 1, by omega⟩ := rfl
      rw [hcast] at hsec
      linarith
    have hmul_chain : ρ * (ρ ^ (m - 1) * I'.speed p0 - ∑ j ∈ Finset.range (m - 1), ρ ^ j) ≤
        I'.speed p0 :=
      le_trans (mul_le_mul_of_nonneg_left hchain hρ_pos.le) hs0_ge_last
    have hsum_shift : ρ * ∑ j ∈ Finset.range (m - 1), ρ ^ j =
        ∑ j ∈ Finset.Ico 1 m, ρ ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro a _ b _ h; omega
      · intro j hj; obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _; ring
    have hpow_m : ρ * (ρ ^ (m - 1) * I'.speed p0) = ρ ^ m * I'.speed p0 := by
      rw [show ρ ^ m = ρ * ρ ^ (m - 1) by rw [← pow_succ', Nat.sub_add_cancel hm]]
      ring
    rw [mul_sub, hpow_m, hsum_shift] at hmul_chain
    have hpow_gt1 : 1 < ρ ^ m := one_lt_pow₀ hρ_gt1 (by omega)
    have hpoly_le : charPoly m ρ ≤ 0 := by
      rw [charPoly_eq]
      nlinarith
    exact (charPoly_le_zero_iff hm hρ_pos).mp hpoly_le

/-- **Lemma 1, Part 2** (, Section 2.1 of `arXiv:2203.02724`):
No instance with `2` processors has approximation ratio greater than `ρ_2`. -/
theorem approxRatio_le_rho_two {n : ℕ} (I : Instance 2 n) (hn : 0 < n)
    (hopt : 0 < optMakespan I) : approxRatio I ≤ rho 2 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨m', n', J, hm'le, _, hminJ, hgtJ⟩ :=
    exists_minimal_of_approxRatio_gt I (by omega) hn hopt hgt
  have hm'pos := ((isMinimal_iff J).mp hminJ).1
  have hm'2 : m' = 2 := by
    by_contra hne
    have hm'1 : m' = 1 := by omega
    subst hm'1
    have h1 := approxRatio_one_proc J ((isMinimal_iff J).mp hminJ).2.2.1
    linarith [one_lt_rho (by omega : 2 ≤ 2)]
  subst hm'2
  obtain ⟨J', A, A_opt, hmin', hnorm', hratio', hord', hmax', hoptA', _, _⟩ :=
    exists_canonical_minimal hminJ
  rw [← hratio'] at hgtJ
  have hρ_gt1 : 1 < approxRatio J' := lt_trans (one_lt_rho (by omega : 2 ≤ 2)) hgtJ
  -- By Lemma `lem15`, `n' ≤ 1 / (ρ_{J'} - 1) < 1 / (32/25 - 1) = 25/7 < 4`, so `n' ≤ 3`.
  obtain ⟨hn'_le, hsum_le⟩ := lemma_lem15 hmin' hnorm' hord' hmax' hoptA' hρ_gt1
  have hρ_gt_rat : (32 : ℝ) / 25 < approxRatio J' := lt_trans rho_two_gt hgtJ
  have hn'_lt4 : n' < 4 := by
    have hbound : ((2 : ℝ) - 1) / (approxRatio J' - 1) < 4 := by
      rw [div_lt_iff₀ (by linarith : 0 < approxRatio J' - 1)]
      linarith
    have hcast : (n' : ℝ) < 4 := lt_of_le_of_lt (le_trans hn'_le hsum_le) hbound
    exact_mod_cast hcast
  -- By Lemma `sec31`, `n' - 1 ≥ 2`, so `n' ≥ 3`.
  have hn'_pos := ((isMinimal_iff J').mp hmin').2.1
  have hn'_ge3 : 3 ≤ n' := by
    have hsum := sum_card_lptWithoutLast A hn'_pos
    have hge2 : 2 ≤ ∑ p : Fin 2, (lptWithoutLast A p).card := by
      calc 2 = ∑ _p : Fin 2, 1 := by simp
        _ ≤ ∑ p : Fin 2, (lptWithoutLast A p).card :=
            Finset.sum_le_sum fun p _ ↦
              Finset.card_pos.mpr (lemma_sec31_lpt hmin' hnorm' hord' hmax' hoptA' hρ_gt1 p)
    omega
  have hn'3 : n' = 3 := by omega
  subst hn'3
  have hle := theorem_thm1 hmin'
  linarith

/-- **Lemma 1** (, Section 2.1 of `arXiv:2203.02724`, Gonzalez–Ibarra–Sahni 1977):
For every `m ≥ 1`, there exists an instance with `m` processors and `m + 1` tasks whose
approximation ratio equals `ρ_m`; moreover, every `2`-processor instance has ratio at most
`ρ_2`. -/
theorem lemma_lem1 :
    (∀ m : ℕ, 1 ≤ m → ∃ I : Instance m (m + 1), 0 < optMakespan I ∧ approxRatio I = rho m) ∧
    (∀ (n : ℕ) (I : Instance 2 n), 0 < n → 0 < optMakespan I → approxRatio I ≤ rho 2) :=
  ⟨fun m hm ↦ ⟨gisInstance m hm, by rw [optMakespan_gisInstance hm]; norm_num,
      approxRatio_gisInstance hm⟩,
    fun _ I hn hopt ↦ approxRatio_le_rho_two I hn hopt⟩

end Theorem1AndLemma1

end Papers.arxiv_2203_02724
