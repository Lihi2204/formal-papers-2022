module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Huang, Shihao Zhang, Lvzhou Li,
   "Quantum Algorithms for Identifying Hidden Strings with Applications to Matroid Problems",
   arXiv:2211.10667, https://arxiv.org/abs/2211.10667, DOI:
   https://doi.org/10.1016/j.tcs.2023.114255. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_10667.SubSetGrover
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Algorithm for HSP with the Sub-set Oracle (Section 3.2)

This module formalizes Algorithm 4 (`al:hidden-with-independence`) and Theorem 2 (`th:independence`)
of Xiaowei Huang, Shihao Zhang, and Lvzhou Li,
*Quantum Algorithms for Identifying Hidden Strings with Applications to Matroid Problems*
(`arXiv:2211.10667`).

## Main definitions

* `Papers.arxiv_2211_10667.phase2Budget`: Phase 2 query budget `max B (2 * ⌊π √n / 4⌋₊)`.
* `Papers.arxiv_2211_10667.phase2U`: combined Phase 2 unitary (two-stage Grover for large `|τ|`,
  exact scan of `Δ_τ` for small `|τ|`).
* `Papers.arxiv_2211_10667.alg4Init`, `alg4U`, `alg4Readout`: a single coherent
  `(k + phase2Budget n B)`-query `Cslib.Quantum.run` realization of Algorithm 4
  (`al:hidden-with-independence`), composing Algorithm 3 (`alg3U`) with classically controlled
  Phase 2 search (`Cslib.Quantum.controlled`).

## Main results

* `Papers.arxiv_2211_10667.phase2Budget_le`: `phase2Budget n B ≤ (B + π / 2) * √n` for `n ≥ 1`.
* `Papers.arxiv_2211_10667.alg4_success_prob_ge`: joint Phase 1 + Phase 2 success lower bound
  `(M_k / 2^n) * (1 - 3 / (B - 1))`.
* `Papers.arxiv_2211_10667.theorem2_subset_hsp`: **Theorem 2** (`th:independence`), solving HSP
  with any target constant probability `p < 1` in `n / 2 + O(√n)` queries to `O_sub`.
-/

public section

namespace Papers.arxiv_2211_10667

open Finset Cslib Cslib.BitString Cslib.Quantum

/-- Query budget for Phase 2 of Algorithm 4: `max B (2 * ⌊π √n / 4⌋₊)`. -/
noncomputable def phase2Budget (n B : ℕ) : ℕ :=
  max B (2 * ⌊Real.pi * Real.sqrt n / 4⌋₊)

theorem phase2Budget_le {n B : ℕ} (hn : 1 ≤ n) :
    (phase2Budget n B : ℝ) ≤ ((B : ℝ) + Real.pi / 2) * Real.sqrt n := by
  have hsq1 : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hpi : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  rw [phase2Budget, Nat.cast_max]
  refine max_le ?_ ?_
  · nlinarith
  · push_cast
    have hfl : (⌊Real.pi * Real.sqrt n / 4⌋₊ : ℝ) ≤ Real.pi * Real.sqrt n / 4 :=
      Nat.floor_le (by positivity)
    nlinarith

/-- Phase 2 unitary controlled on `τ`: two-stage Grover for `max B 3 ≤ |τ|`, exact scan of `Δ_τ`
for `|τ| < max B 3`. -/
noncomputable def phase2U {n : ℕ} (B : ℕ) (τ : BitString n) :
    ℕ → State (2 ^ n) (Phase2Work n) →ₗᵢ[ℂ] State (2 ^ n) (Phase2Work n) :=
  if h : max B 3 ≤ weight τ then twoStageGroverU τ (by omega) else exactScanU τ

/-- Classical readout of Algorithm 4 producing a candidate 2-element set `{s, s'}` from the final
basis registers `(q₂, q₁, mask, τ)`. -/
@[expose] def alg4Readout {n : ℕ} (B : ℕ) :
    Fin (2 ^ n) × Bool × Alg4Work n → Finset (BitString n)
  | (q₂, _, (((q₁, _), mask), τ)) =>
    if max B 3 ≤ weight τ then
      {(BitString.equivFin n).symm q₁, (BitString.equivFin n).symm q₂}
    else
      (idxSet mask).image (flipBit τ)

private theorem phase2_success_prob_ge {n B : ℕ} (hB : 3 ≤ B) {s s' : BitString n}
    (h : IsHSPPair s s') :
    let q₀ : Fin (2 ^ n) := BitString.equivFin n 0
    let τ := bitOr s s'
    1 - 3 / ((B - 1 : ℕ) : ℝ) ≤
      measureProb
        (run (phase2U B τ) (ket (q₀, false, ((q₀, false), 0)))
          (subSetOracleInput {s, s'}) (phase2Budget n B))
        (univ.filter fun p => alg4Readout B (p.1, p.2.1, (p.2.2, τ)) = {s, s'}) := by
  intro q₀ τ
  set o := subSetOracleInput {s, s'}
  set Q := phase2Budget n B
  have hmaxB : max B 3 = B := max_eq_left hB
  by_cases hge : max B 3 ≤ weight τ
  · -- Large weight `|τ| ≥ B ≥ 3`: two-stage Grover search on `Δ_τ`.
    set M := weight τ
    have hM3 : 3 ≤ M := by omega
    have hMB : B ≤ M := by omega
    have hMn : M ≤ n := by
      have := Finset.card_le_univ (idxSet τ)
      simpa [M, card_idxSet] using this
    have hQge : groverTwoSteps M + groverOneSteps (M - 1) ≤ Q := by
      have h1 : groverTwoSteps M ≤ ⌊Real.pi * Real.sqrt n / 4⌋₊ := by
        refine Nat.le_floor ?_
        calc (groverTwoSteps M : ℝ) ≤ Real.pi * Real.sqrt M / 4 := groverTwoSteps_le hM3
          _ ≤ Real.pi * Real.sqrt n / 4 := by gcongr
      have h2 : groverOneSteps (M - 1) ≤ ⌊Real.pi * Real.sqrt n / 4⌋₊ := by
        refine Nat.le_floor ?_
        have hM1n : ((M - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : M - 1 ≤ n)
        calc (groverOneSteps (M - 1) : ℝ) ≤ Real.pi * Real.sqrt (M - 1 : ℕ) / 4 :=
              groverOneSteps_le (M := M - 1) (by omega)
          _ ≤ Real.pi * Real.sqrt n / 4 := by gcongr
      calc groverTwoSteps M + groverOneSteps (M - 1)
          ≤ 2 * ⌊Real.pi * Real.sqrt n / 4⌋₊ := by omega
        _ ≤ Q := le_max_right _ _
    have hge' : max B 3 ≤ weight τ := hge
    have hphase2 : phase2U B τ = twoStageGroverU τ hM3 := by
      simp only [phase2U, hge', ↓reduceDIte]
    -- Locate the two marked indices `us, us' : Fin M` corresponding to `s, s' ∈ Δ_τ`.
    have hs_mem : s ∈ deltaStrings τ := h.mem_deltaStrings_left
    have hs'_mem : s' ∈ deltaStrings τ := h.mem_deltaStrings_right
    obtain ⟨us, hus⟩ := exists_deltaElem_eq hs_mem
    obtain ⟨us', hus'⟩ := exists_deltaElem_eq hs'_mem
    have hus_ne : us ≠ us' := fun heq =>
      h.ne (hus.symm.trans ((congrArg (deltaElem τ) heq).trans hus'))
    have ho_iff : ∀ u : Fin M, (o ∘ deltaEmb τ) u = true ↔ u = us ∨ u = us' := by
      intro u
      change subSetOracle {s, s'}
          ((BitString.equivFin n).symm (BitString.equivFin n (deltaElem τ u))) = true ↔ _
      rw [Equiv.symm_apply_apply]
      constructor
      · intro hsub
        have hmem := (h.mem_deltaStrings_and_subSetOracle_iff (deltaElem_mem_deltaStrings τ u)).mp
          hsub
        rcases hmem with h1 | h1
        · exact Or.inl (deltaElem_injective τ (h1.trans hus.symm))
        · exact Or.inr (deltaElem_injective τ (h1.trans hus'.symm))
      · rintro (rfl | rfl)
        · rw [hus]
          exact (h.mem_deltaStrings_and_subSetOracle_iff h.mem_deltaStrings_left).mpr (Or.inl rfl)
        · rw [hus']
          exact (h.mem_deltaStrings_and_subSetOracle_iff h.mem_deltaStrings_right).mpr (Or.inr rfl)
    have hfilt_pair :
        (univ.filter fun u : Fin M => (o ∘ deltaEmb τ) u = true) = {us, us'} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact ho_iff u
    have hwt2 : weight (o ∘ deltaEmb τ) = 2 := by
      change (univ.filter fun u : Fin M => (o ∘ deltaEmb τ) u = true).card = 2
      rw [hfilt_pair, Finset.card_pair hus_ne]
    -- Find Stage 2b indices `vs' : Fin (M - 1)` for `s'` after removing `us`, and vice versa.
    have hM_eq : weight τ = (M - 1) + 1 := by dsimp [M]; omega
    have hex_vs' : ∃ v : Fin (M - 1),
        (us.cast hM_eq).succAbove v = us'.cast hM_eq :=
      Fin.exists_succAbove_eq fun heq =>
        hus_ne (Fin.ext (by simpa using congrArg Fin.val heq)).symm
    obtain ⟨vs', hvs'⟩ := hex_vs'
    have hex_vs : ∃ v : Fin (M - 1),
        (us'.cast hM_eq).succAbove v = us.cast hM_eq :=
      Fin.exists_succAbove_eq (fun heq => hus_ne (Fin.ext (by simpa using congrArg Fin.val heq)))
    obtain ⟨vs, hvs⟩ := hex_vs
    have herase_s : deltaEraseEmb τ (by omega) us vs' = deltaEmb τ us' := by
      change deltaEmb τ (((us.cast hM_eq).succAbove vs').cast _) = deltaEmb τ us'
      rw [hvs']
      rfl
    have herase_s' : deltaEraseEmb τ (by omega) us' vs = deltaEmb τ us := by
      change deltaEmb τ (((us'.cast hM_eq).succAbove vs).cast _) = deltaEmb τ us
      rw [hvs]
      rfl
    have hmark_s : o ∘ deltaEraseEmb τ (by omega) us = marked vs' := by
      funext v
      apply Bool.eq_iff_iff.mpr
      simp only [Function.comp_apply, marked, decide_eq_true_eq]
      have hne_u := deltaEraseEmb_ne_self τ (by omega) us v
      constructor
      · intro hv
        have hv' : (o ∘ deltaEmb τ)
            (((us.cast (by omega : M = (M - 1) + 1)).succAbove v).cast (by omega)) = true := hv
        rcases (ho_iff _).mp hv' with h1 | h1
        · exact absurd (congrArg (deltaEmb τ) h1) hne_u
        · have h2 : (us.cast (by omega : M = (M - 1) + 1)).succAbove v =
              (us.cast (by omega : M = (M - 1) + 1)).succAbove vs' := by
            rw [hvs']
            exact Fin.ext (by simpa using congrArg Fin.val h1)
          exact Fin.succAbove_right_injective h2
      · rintro rfl
        rw [herase_s]
        exact (ho_iff us').mpr (Or.inr rfl)
    have hmark_s' : o ∘ deltaEraseEmb τ (by omega) us' = marked vs := by
      funext v
      apply Bool.eq_iff_iff.mpr
      simp only [Function.comp_apply, marked, decide_eq_true_eq]
      have hne_u := deltaEraseEmb_ne_self τ (by omega) us' v
      constructor
      · intro hv
        have hv' : (o ∘ deltaEmb τ)
            (((us'.cast (by omega : M = (M - 1) + 1)).succAbove v).cast (by omega)) = true := hv
        rcases (ho_iff _).mp hv' with h1 | h1
        · have h2 : (us'.cast (by omega : M = (M - 1) + 1)).succAbove v =
              (us'.cast (by omega : M = (M - 1) + 1)).succAbove vs := by
            rw [hvs]
            exact Fin.ext (by simpa using congrArg Fin.val h1)
          exact Fin.succAbove_right_injective h2
        · exact absurd (congrArg (deltaEmb τ) h1) hne_u
      · rintro rfl
        rw [herase_s']
        exact (ho_iff us).mpr (Or.inl rfl)
    -- Two distinct winning basis states corresponding to `(s, s')` and `(s', s)`.
    set p₁ : Fin (2 ^ n) × Bool × Phase2Work n :=
      (deltaEmb τ us', false, ((deltaEmb τ us, true), 0))
    set p₂ : Fin (2 ^ n) × Bool × Phase2Work n :=
      (deltaEmb τ us, false, ((deltaEmb τ us', true), 0))
    have hp_ne : p₁ ≠ p₂ := fun heq =>
      hus_ne ((deltaEmb τ).injective (Prod.mk.inj heq).1).symm
    have hp1_mem : p₁ ∈ univ.filter fun p => alg4Readout B (p.1, p.2.1, (p.2.2, τ)) = {s, s'} := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [p₁, alg4Readout, hge', ↓reduceIte]
      change {(BitString.equivFin n).symm (BitString.equivFin n (deltaElem τ us)),
        (BitString.equivFin n).symm (BitString.equivFin n (deltaElem τ us'))} = {s, s'}
      simp only [Equiv.symm_apply_apply, hus, hus']
    have hp2_mem : p₂ ∈ univ.filter fun p => alg4Readout B (p.1, p.2.1, (p.2.2, τ)) = {s, s'} := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [p₂, alg4Readout, hge', ↓reduceIte]
      change {(BitString.equivFin n).symm (BitString.equivFin n (deltaElem τ us')),
        (BitString.equivFin n).symm (BitString.equivFin n (deltaElem τ us))} = {s, s'}
      simp only [Equiv.symm_apply_apply, hus, hus', Finset.pair_comm]
    have hsub : ({p₁, p₂} : Finset _) ⊆
        univ.filter fun p => alg4Readout B (p.1, p.2.1, (p.2.2, τ)) = {s, s'} := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact hp1_mem
      · rw [Finset.mem_singleton.mp hp']; exact hp2_mem
    -- Relate `‖run (grover K) ... (i, true, ())‖^2` to `regProb`.
    have hgrover_regProb : ∀ {K : ℕ} (hK : 0 < K) (y : Fin K → Bool) (k : ℕ) (i : Fin K),
        ‖(run (grover K) (uniform K) y k).ofLp (i, true, ())‖ ^ 2 =
          regProb (run (grover K) (uniform K) y k) i := by
      intro K hK y k i
      rw [regProb_eq_sum]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.univ_unit, sum_singleton]
      have h0 : (run (grover K) (uniform K) y k).ofLp (i, false, ()) = 0 := by
        rw [run_grover_of_weight hK]; simp [groverControl]
      rw [h0, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    set k₁ := groverTwoSteps M
    set k₂ := groverOneSteps (M - 1)
    set ψ := run (phase2U B τ) (ket (q₀, false, ((q₀, false), 0))) o Q
    have hamp_p1 : ‖ψ.ofLp p₁‖ ^ 2 =
        regProb (run (grover M) (uniform M) (o ∘ deltaEmb τ) k₁) us *
        regProb (run (grover (M - 1)) (uniform (M - 1)) (marked vs') k₂) vs' := by
      have hrun :=
        run_twoStageGroverU τ hM3 o hQge (deltaEmb τ us') false ((deltaEmb τ us, true), 0)
      change ‖(run (phase2U B τ) (ket (q₀, false, ((q₀, false), 0))) o Q).ofLp p₁‖ ^ 2 = _
      rw [hphase2]
      dsimp only [p₁]
      rw [hrun]
      simp only [and_self, ↓reduceIte, decodeDeltaIdx_deltaEmb, embedGroverState_apply_image,
        ← herase_s, hmark_s, norm_mul, mul_pow]
      rw [hgrover_regProb (by omega), hgrover_regProb (by omega)]
    have hamp_p2 : ‖ψ.ofLp p₂‖ ^ 2 =
        regProb (run (grover M) (uniform M) (o ∘ deltaEmb τ) k₁) us' *
        regProb (run (grover (M - 1)) (uniform (M - 1)) (marked vs) k₂) vs := by
      have hrun :=
        run_twoStageGroverU τ hM3 o hQge (deltaEmb τ us) false ((deltaEmb τ us', true), 0)
      change ‖(run (phase2U B τ) (ket (q₀, false, ((q₀, false), 0))) o Q).ofLp p₂‖ ^ 2 = _
      rw [hphase2]
      dsimp only [p₂]
      rw [hrun]
      simp only [and_self, ↓reduceIte, decodeDeltaIdx_deltaEmb, embedGroverState_apply_image,
        ← herase_s', hmark_s', norm_mul, mul_pow]
      rw [hgrover_regProb (by omega), hgrover_regProb (by omega)]
    have hstage1 := (grover_two_marked_success hM3 hwt2).1
    rw [hfilt_pair, Finset.sum_pair hus_ne] at hstage1
    have hstage2a := grover_one_marked_success (by omega : 2 ≤ M - 1) vs'
    have hstage2b := grover_one_marked_success (by omega : 2 ≤ M - 1) vs
    have hprob_ge :
        (1 - 2 / (M : ℝ)) * (1 - ((M - 1 : ℕ) : ℝ)⁻¹) ≤
          measureProb ψ
            (univ.filter fun p => alg4Readout B (p.1, p.2.1, (p.2.2, τ)) = {s, s'}) := by
      have hsum_le : ‖ψ.ofLp p₁‖ ^ 2 + ‖ψ.ofLp p₂‖ ^ 2 ≤
          measureProb ψ
            (univ.filter fun p => alg4Readout B (p.1, p.2.1, (p.2.2, τ)) = {s, s'}) := by
        have hpair_sum : ‖ψ.ofLp p₁‖ ^ 2 + ‖ψ.ofLp p₂‖ ^ 2 =
            ∑ p ∈ ({p₁, p₂} : Finset _), ‖ψ.ofLp p‖ ^ 2 :=
          (Finset.sum_pair (f := fun p => ‖ψ.ofLp p‖ ^ 2) hp_ne).symm
        rw [hpair_sum, measureProb]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      have hr1_nonneg : 0 ≤ regProb (run (grover M) (uniform M) (o ∘ deltaEmb τ) k₁) us := by
        rw [regProb_eq_sum]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hr2_nonneg : 0 ≤ regProb (run (grover M) (uniform M) (o ∘ deltaEmb τ) k₁) us' := by
        rw [regProb_eq_sum]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hfac_nonneg : (0 : ℝ) ≤ 1 - ((M - 1 : ℕ) : ℝ)⁻¹ := by
        have h1 : (1 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M - 1)
        have hinv : ((M - 1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
        linarith
      calc (1 - 2 / (M : ℝ)) * (1 - ((M - 1 : ℕ) : ℝ)⁻¹)
          ≤ (regProb (run (grover M) (uniform M) (o ∘ deltaEmb τ) k₁) us +
              regProb (run (grover M) (uniform M) (o ∘ deltaEmb τ) k₁) us') *
              (1 - ((M - 1 : ℕ) : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_right hstage1 hfac_nonneg
        _ ≤ ‖ψ.ofLp p₁‖ ^ 2 + ‖ψ.ofLp p₂‖ ^ 2 := by
            rw [hamp_p1, hamp_p2, add_mul]
            exact add_le_add
              (mul_le_mul_of_nonneg_left hstage2a hr1_nonneg)
              (mul_le_mul_of_nonneg_left hstage2b hr2_nonneg)
        _ ≤ measureProb ψ (univ.filter fun p => alg4Readout B (p.1, p.2.1, (p.2.2, τ)) = {s, s'}) :=
            hsum_le
    -- Elementary arithmetic: `(1 - 2/M) * (1 - 1/(M-1)) ≥ 1 - 3/(B-1)`.
    have hB1_pos : (0 : ℝ) < ((B - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < B - 1)
    have hM1_ge : ((B - 1 : ℕ) : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : B - 1 ≤ M - 1)
    have hM_ge : ((B - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : B - 1 ≤ M)
    have h2M : 2 / (M : ℝ) ≤ 2 / ((B - 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hB1_pos hM_ge
    have h1M1 : ((M - 1 : ℕ) : ℝ)⁻¹ ≤ 1 / ((B - 1 : ℕ) : ℝ) := by
      rw [one_div]; exact inv_anti₀ hB1_pos hM1_ge
    have hprod_ge : 1 - 3 / ((B - 1 : ℕ) : ℝ) ≤ (1 - 2 / (M : ℝ)) * (1 - ((M - 1 : ℕ) : ℝ)⁻¹) := by
      have hpos_prod : (0 : ℝ) ≤ (2 / (M : ℝ)) * ((M - 1 : ℕ) : ℝ)⁻¹ := by positivity
      linarith [show (1 - 2 / (M : ℝ)) * (1 - ((M - 1 : ℕ) : ℝ)⁻¹) =
        1 - 2 / (M : ℝ) - ((M - 1 : ℕ) : ℝ)⁻¹ + (2 / (M : ℝ)) * ((M - 1 : ℕ) : ℝ)⁻¹ by ring,
        show 3 / ((B - 1 : ℕ) : ℝ) = 2 / ((B - 1 : ℕ) : ℝ) + 1 / ((B - 1 : ℕ) : ℝ) by ring]
    exact hprod_ge.trans hprob_ge
  · -- Small weight `|τ| < max B 3 = B ≤ Q`: exact scan succeeds with probability `1`.
    have hwQ : weight τ ≤ Q := le_trans (by omega : weight τ ≤ B) (le_max_left _ _)
    have hphase2 : phase2U B τ = exactScanU τ := by simp only [phase2U, hge, ↓reduceDIte]
    rw [hphase2, run_exactScanU τ {s, s'} hwQ]
    set mask : BitString n := fun j => τ j && subSetOracle {s, s'} (flipBit τ j)
    set pstar : Fin (2 ^ n) × Bool × Phase2Work n := (q₀, false, ((q₀, false), mask))
    have hread : alg4Readout B (pstar.1, pstar.2.1, (pstar.2.2, τ)) = {s, s'} := by
      simp only [pstar, alg4Readout, hge, ↓reduceIte]
      ext x
      simp only [Finset.mem_image, mem_idxSet, Finset.mem_insert, Finset.mem_singleton, mask,
        Bool.and_eq_true]
      constructor
      · rintro ⟨j, ⟨hτj, hsub⟩, rfl⟩
        exact (h.mem_deltaStrings_and_subSetOracle_iff (mem_deltaStrings.mpr ⟨j, hτj, rfl⟩)).mp hsub
      · rintro (rfl | rfl)
        · obtain ⟨j, hτj, hj⟩ := mem_deltaStrings.mp h.mem_deltaStrings_left
          exact ⟨j, ⟨hτj, by
            rw [← hj]
            exact (h.mem_deltaStrings_and_subSetOracle_iff h.mem_deltaStrings_left).mpr
              (Or.inl rfl)⟩, hj.symm⟩
        · obtain ⟨j, hτj, hj⟩ := mem_deltaStrings.mp h.mem_deltaStrings_right
          exact ⟨j, ⟨hτj, by
            rw [← hj]
            exact (h.mem_deltaStrings_and_subSetOracle_iff h.mem_deltaStrings_right).mpr
              (Or.inr rfl)⟩, hj.symm⟩
    have hprob1 : (1 : ℝ) ≤
        measureProb (ket pstar)
          (univ.filter fun p => alg4Readout B (p.1, p.2.1, (p.2.2, τ)) = {s, s'}) := by
      rw [measureProb]
      have hmem : pstar ∈ univ.filter fun p => alg4Readout B (p.1, p.2.1, (p.2.2, τ)) = {s, s'} :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hread⟩
      calc (1 : ℝ) = ‖(ket pstar).ofLp pstar‖ ^ 2 := by simp [ket_apply]
        _ ≤ _ := Finset.single_le_sum (f := fun p => ‖(ket pstar).ofLp p‖ ^ 2)
            (fun _ _ => sq_nonneg _) hmem
    have hsub1 : 1 - 3 / ((B - 1 : ℕ) : ℝ) ≤ 1 := by
      have : (0 : ℝ) ≤ 3 / ((B - 1 : ℕ) : ℝ) := by positivity
      linarith
    exact hsub1.trans hprob1

/-- Lift a `State (2^n) (BitString n)` isometry to `State (2^n) (Alg4Work n)` acting on `(q, b, τ)`
and leaving `Phase2Work n` untouched. -/
noncomputable def liftAlg3ToAlg4 {n : ℕ}
    (U : State (2 ^ n) (BitString n) →ₗᵢ[ℂ] State (2 ^ n) (BitString n)) :
    State (2 ^ n) (Alg4Work n) →ₗᵢ[ℂ] State (2 ^ n) (Alg4Work n) :=
  let e : (Fin (2 ^ n) × Bool × Alg4Work n) ≃ (Fin (2 ^ n) × Bool × (BitString n × Phase2Work n)) :=
    { toFun := fun (q, b, (w, τ)) => (q, b, (τ, w))
      invFun := fun (q, b, (τ, w)) => (q, b, (w, τ))
      left_inv := fun (_, _, (_, _)) => rfl
      right_inv := fun (_, _, (_, _)) => rfl }
  let iso : State (2 ^ n) (Alg4Work n) ≃ₗᵢ[ℂ] State (2 ^ n) (BitString n × Phase2Work n) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  iso.symm.toLinearIsometry.comp
    ((controlled fun _ : Phase2Work n => U).comp iso.toLinearIsometry)

private theorem liftAlg3ToAlg4_apply {n : ℕ}
    (U : State (2 ^ n) (BitString n) →ₗᵢ[ℂ] State (2 ^ n) (BitString n))
    (ψ : State (2 ^ n) (Alg4Work n)) (q : Fin (2 ^ n)) (b : Bool) (w : Phase2Work n)
    (τ : BitString n) :
    (liftAlg3ToAlg4 U ψ).ofLp (q, b, (w, τ)) =
      (U (WithLp.toLp 2 fun (q', b', τ') => ψ.ofLp (q', b', (w, τ')))).ofLp (q, b, τ) := rfl

private theorem liftAlg3ToAlg4_run {n : ℕ}
    (U : ℕ → State (2 ^ n) (BitString n) →ₗᵢ[ℂ] State (2 ^ n) (BitString n))
    (ψ₀ : State (2 ^ n) (BitString n)) (w₀ : Phase2Work n) (x : Fin (2 ^ n) → Bool) (k : ℕ) :
    run (fun t => liftAlg3ToAlg4 (U t))
      (WithLp.toLp 2 fun (q, b, (w, τ)) => if w = w₀ then ψ₀.ofLp (q, b, τ) else 0) x k =
    WithLp.toLp 2 fun (q, b, (w, τ)) =>
      if w = w₀ then (run U ψ₀ x k).ofLp (q, b, τ) else 0 := by
  induction k with
  | zero =>
    ext ⟨q, b, ⟨w, τ⟩⟩
    rw [run, liftAlg3ToAlg4_apply, run]
    by_cases hw : w = w₀
    · subst hw; simp only [↓reduceIte]
    · simp only [hw, ↓reduceIte]
      have h0 : (WithLp.toLp 2 fun (_ : Fin (2 ^ n) × Bool × BitString n) => (0 : ℂ) :
          State (2 ^ n) (BitString n)) = 0 := rfl
      rw [h0, map_zero]; rfl
  | succ k ih =>
    ext ⟨q, b, ⟨w, τ⟩⟩
    rw [run, ih, liftAlg3ToAlg4_apply, run]
    by_cases hw : w = w₀
    · subst hw
      simp only [↓reduceIte]
      refine congrArg (fun v => (U (k + 1) v).ofLp (q, b, τ)) ?_
      ext ⟨q', b', τ'⟩
      simp [phaseOracle_apply]
    · simp only [hw, ↓reduceIte]
      have h0 : (WithLp.toLp 2 fun (p : Fin (2 ^ n) × Bool × BitString n) =>
          (phaseOracle x (WithLp.toLp 2 fun (q', b', (w', τ')) =>
            if w' = w₀ then (run U ψ₀ x k).ofLp (q', b', τ') else 0)).ofLp
              (p.1, p.2.1, (w, p.2.2)) : State (2 ^ n) (BitString n)) = 0 := by
        ext ⟨q', b', τ'⟩
        simp [phaseOracle_apply, hw]
      rw [h0, map_zero]; rfl

/-- Initial state `|0, false, (((0, false), 0^n), 0^n)⟩` of Algorithm 4. -/
noncomputable def alg4Init (n : ℕ) : State (2 ^ n) (Alg4Work n) := by
  classical
  let q₀ := BitString.equivFin n 0
  exact ket (q₀, false, (((q₀, false), (0 : BitString n)), (0 : BitString n)))

theorem norm_alg4Init (n : ℕ) : ‖alg4Init n‖ = 1 := by
  classical
  exact norm_ket _

/-- Complete coherent unitary schedule for Algorithm 4 (`al:hidden-with-independence`):
runs Algorithm 3 for `k` queries into register `τ`, then runs `controlled (phase2U B)` for
`phase2Budget n B` queries. -/
noncomputable def alg4U (n k B : ℕ) :
    ℕ → State (2 ^ n) (Alg4Work n) →ₗᵢ[ℂ] State (2 ^ n) (Alg4Work n) :=
  fun t =>
    if t < k then liftAlg3ToAlg4 (alg3U n k t)
    else if t = k then
      (controlled fun τ => phase2U B τ 0).comp (liftAlg3ToAlg4 (alg3U n k k))
    else controlled fun τ => phase2U B τ (t - k)

/-- Combined Phase 1 + Phase 2 success-probability lower bound for Algorithm 4. -/
theorem alg4_success_prob_ge {n k B : ℕ} (hB : 3 ≤ B) {s s' : BitString n} (h : IsHSPPair s s') :
    let T := k + phase2Budget n B
    let ψ := run (alg4U n k B) (alg4Init n) (subSetOracleInput {s, s'}) T
    have hψ : ‖ψ‖ = 1 := by rw [norm_run, norm_alg4Init]
    ENNReal.ofReal (((ballCount n k : ℝ) / (2 : ℝ) ^ n) * (1 - 3 / ((B - 1 : ℕ) : ℝ))) ≤
      measureOut ψ hψ (alg4Readout B) {s, s'} := by
  classical
  intro T ψ hψ
  set q₀ : Fin (2 ^ n) := BitString.equivFin n 0
  set w₀ : Phase2Work n := ((q₀, false), 0)
  set o := subSetOracleInput {s, s'}
  -- State right after Phase 1 (before `phase2U B τ 0`).
  set ψ₁ := run (fun t => liftAlg3ToAlg4 (alg3U n k t)) (alg4Init n) o k
  have hψ₁ : ψ₁ = WithLp.toLp 2 fun (q, b, (w, τ)) =>
      if w = w₀ then (run (alg3U n k) (alg3Init n) o k).ofLp (q, b, τ) else 0 := by
    have hinit : alg4Init n =
        WithLp.toLp 2 fun (q, b, (w, τ)) =>
          if w = w₀ then (alg3Init n).ofLp (q, b, τ) else 0 := by
      ext ⟨q, b, ⟨w, τ⟩⟩
      simp only [alg4Init, ket_apply, alg3Init_apply, Prod.mk.injEq]
      by_cases hw : w = w₀
      · subst hw; simp [q₀, w₀]
      · simp [hw, q₀, w₀]
    rw [show ψ₁ = run (fun t => liftAlg3ToAlg4 (alg3U n k t))
      (WithLp.toLp 2 fun (q, b, (w, τ)) =>
        if w = w₀ then (alg3Init n).ofLp (q, b, τ) else 0) o k from by rw [← hinit]]
    exact liftAlg3ToAlg4_run (alg3U n k) (alg3Init n) w₀ o k
  -- Relate `run (alg4U n k B) ... (k + r)` to running `controlled (phase2U B)` from `ψ₁`.
  have hrun_k : run (alg4U n k B) (alg4Init n) o k =
      (controlled fun τ => phase2U B τ 0) ψ₁ := by
    have hbefore : ∀ t < k,
        run (alg4U n k B) (alg4Init n) o t =
          run (fun r => liftAlg3ToAlg4 (alg3U n k r)) (alg4Init n) o t := fun t ht =>
      run_congr (fun r hr => by simp [alg4U, show r < k by omega]) _ _
    cases hk : k with
    | zero =>
      dsimp only [ψ₁]
      rw [hk]
      simp [run, alg4U]
    | succ m =>
      rw [hk] at hbefore
      dsimp only [ψ₁]
      rw [hk, run, hbefore m (by omega), run]
      simp only [alg4U, lt_self_iff_false, ↓reduceIte, LinearIsometry.coe_comp, Function.comp_apply]
  have hrun_add : ∀ r : ℕ,
      run (alg4U n k B) (alg4Init n) o (k + r) =
        run (fun s => controlled fun τ => phase2U B τ s) ψ₁ o r := by
    intro r
    induction r with
    | zero => simpa [run] using hrun_k
    | succ r ih =>
      rw [← Nat.add_assoc, run, ih, run, alg4U]
      have hn1 : ¬(k + r + 1 < k) := by omega
      have hn2 : k + r + 1 ≠ k := by omega
      have hsub : k + r + 1 - k = r + 1 := by omega
      simp only [hn1, hn2, ↓reduceIte, hsub]
  -- Evaluate the slice at `τ₀ = bitOr s s'`.
  set τ₀ := bitOr s s'
  have hτ₀ : bitOrSet ({s, s'} : Finset (BitString n)) = τ₀ := bitOrSet_pair s s'
  set amp : ℂ := (run (alg3U n k) (alg3Init n) o k).ofLp (q₀, false, τ₀)
  have hslice_ψ₁ : slice τ₀ ψ₁ = amp • ket (q₀, false, w₀) := by
    ext ⟨q, b, w⟩
    rw [slice_apply, hψ₁, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, ket_apply]
    dsimp only
    by_cases hqb : q = q₀ ∧ b = false
    · obtain ⟨rfl, rfl⟩ := hqb
      by_cases hw : w = w₀
      · subst hw; simp [amp]
      · simp [hw]
    · rw [run_alg3_apply]
      have hnot : ¬(q = BitString.equivFin n 0 ∧ b = false) := hqb
      have hne : ¬(q = q₀ ∧ b = false ∧ w = w₀) := fun h1 => hqb ⟨h1.1, h1.2.1⟩
      simp [hnot, hne]
  have hamp_norm : ‖amp‖ ^ 2 = (ballCount n k : ℝ) / (2 : ℝ) ^ n := by
    have hamp_eq := run_alg3_apply n k ({s, s'} : Finset (BitString n)) q₀ false τ₀
    simp only [q₀, and_self, ↓reduceIte] at hamp_eq
    change ‖(run (alg3U n k) (alg3Init n) o k).ofLp (q₀, false, τ₀)‖ ^ 2 = _
    rw [hamp_eq, hτ₀, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h0 : τ₀ + τ₀ = 0 := by funext l; change (τ₀ l ^^ τ₀ l) = false; simp
    rw [h0]
    have hsum : (∑ x ∈ univ.filter (fun x : BitString n => weight x ≤ k),
        signVal (x ⬝ᵥ (0 : BitString n))) = (ballCount n k : ℝ) := by
      simp only [dotProduct_zero, Bool.zero_eq_false, signVal_false, Finset.sum_const,
        nsmul_eq_mul, mul_one, ← ballCount_eq_card]
    rw [hsum, mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
    have hMne : (ballCount n k : ℝ) ≠ 0 := by exact_mod_cast (ballCount_pos n k).ne'
    field_simp [hMne]
  -- Lower bound `measureOut` by the single slice `τ₀`.
  rw [measureOut_eq_ofReal_measureProb]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [measureProb_eq_sum_slice]
  refine le_trans ?_
    (Finset.single_le_sum (fun _ _ => measureProb_nonneg _ _) (Finset.mem_univ τ₀))
  refine le_trans ?_ (le_of_eq (congrArg (measureProb (slice τ₀ ψ))
    (show (univ.filter fun p : Fin (2 ^ n) × Bool × Phase2Work n =>
        alg4Readout B (p.1, p.2.1, (p.2.2, τ₀)) = {s, s'}) = _ by ext ⟨i, b, w⟩; simp)))
  have hslice_final :
      slice τ₀ ψ = amp • run (phase2U B τ₀) (ket (q₀, false, w₀)) o (phase2Budget n B) := by
    change slice τ₀ (run (alg4U n k B) (alg4Init n) o (k + phase2Budget n B)) = _
    rw [hrun_add, slice_run, hslice_ψ₁, run_smul]
  have hslice_prob :
      measureProb (slice τ₀ ψ)
        (univ.filter fun p => alg4Readout B (p.1, p.2.1, (p.2.2, τ₀)) = {s, s'}) =
      ((ballCount n k : ℝ) / (2 : ℝ) ^ n) *
        measureProb (run (phase2U B τ₀) (ket (q₀, false, w₀)) o (phase2Budget n B))
          (univ.filter fun p => alg4Readout B (p.1, p.2.1, (p.2.2, τ₀)) = {s, s'}) := by
    rw [hslice_final, measureProb_smul, hamp_norm]
  rw [hslice_prob]
  exact mul_le_mul_of_nonneg_left (phase2_success_prob_ge hB h) (by positivity)

/-- **Theorem 2 (`th:independence`, `main.tex:409-413`)**:
For any target success probability `p < 1`, there exist a constant `C > 0` and Phase 2 threshold
`B : ℕ` (independent of `n`, `s`, `s'`) such that for every `n ≥ 2`, there is a Phase 1 query
count `k : ℕ` with total query complexity `T = k + phase2Budget n B ≤ n / 2 + C √n` such that
Algorithm 4 (`alg4U n k B`) identifies `{s, s'}` for every HSP pair `(s, s')` with probability at
least `p` using `T` queries to the quantum sub-set oracle `O_sub`. -/
theorem theorem2_subset_hsp {p : ℝ} (hp : p < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ B : ℕ, ∀ (n : ℕ), 2 ≤ n →
      ∃ k : ℕ,
        ((k + phase2Budget n B : ℕ) : ℝ) ≤ (n : ℝ) / 2 + C * Real.sqrt n ∧
        ∀ (s s' : BitString n), IsHSPPair s s' →
          let ψ := run (alg4U n k B) (alg4Init n) (subSetOracleInput {s, s'})
            (k + phase2Budget n B)
          have hψ : ‖ψ‖ = 1 := by rw [norm_run, norm_alg4Init]
          ENNReal.ofReal p ≤ measureOut ψ hψ (alg4Readout B) {s, s'} := by
  let δ : ℝ := (1 - max p 0) / 2
  have hδ_pos : 0 < δ := by
    have : max p 0 < 1 := max_lt hp zero_lt_one
    dsimp [δ]; linarith
  have hδ_le : δ ≤ 1 / 2 := by
    have : (0 : ℝ) ≤ max p 0 := le_max_right _ _
    dsimp [δ]; linarith
  let lam : ℝ := Real.sqrt (max 0 (Real.log (1 / δ)) / 2)
  have hlam : 0 ≤ lam := Real.sqrt_nonneg _
  let B : ℕ := max 3 (⌈3 / δ⌉₊ + 2)
  have hB3 : 3 ≤ B := le_max_left _ _
  let C : ℝ := lam + (B : ℝ) + Real.pi / 2
  have hC_pos : 0 < C := by
    have hB_pos : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    dsimp [C]; linarith
  refine ⟨C, hC_pos, B, fun n hn => ?_⟩
  let k : ℕ := ⌊(n : ℝ) / 2 + lam * Real.sqrt n⌋₊
  refine ⟨k, ?_, fun s s' h => ?_⟩
  · push_cast
    have hk_le : (k : ℝ) ≤ (n : ℝ) / 2 + lam * Real.sqrt n := Nat.floor_le (by positivity)
    have hp2_le := phase2Budget_le (B := B) (by omega : 1 ≤ n)
    dsimp only [C]
    linarith
  · intro ψ hψ
    have hge := alg4_success_prob_ge (k := k) hB3 h
    refine le_trans ?_ hge
    refine ENNReal.ofReal_le_ofReal ?_
    -- Phase 1 lower bound `ballCount n k / 2^n ≥ 1 - δ`.
    have htail := ballCount_tail_le_exp (by omega : 1 ≤ n) hlam
    have hexp_le : Real.exp (-2 * lam ^ 2) ≤ δ := by
      have hlam2 : lam ^ 2 = max 0 (Real.log (1 / δ)) / 2 := Real.sq_sqrt (by positivity)
      rw [hlam2]
      have hlog : Real.log (1 / δ) ≤ max 0 (Real.log (1 / δ)) := le_max_right _ _
      calc Real.exp (-2 * (max 0 (Real.log (1 / δ)) / 2))
          ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (Real.log δ) := by rw [one_div, Real.log_inv, neg_neg]
        _ = δ := Real.exp_log hδ_pos
    have hp1 : 1 - δ ≤ (ballCount n k : ℝ) / (2 : ℝ) ^ n := by linarith
    -- Phase 2 lower bound `1 - 3 / (B - 1) ≥ 1 - δ`.
    have hB1_ge : 3 / δ ≤ ((B - 1 : ℕ) : ℝ) := by
      have hceil : 3 / δ ≤ (⌈3 / δ⌉₊ : ℝ) := Nat.le_ceil _
      have hnat : ⌈3 / δ⌉₊ ≤ B - 1 := by omega
      exact hceil.trans (by exact_mod_cast hnat)
    have hB1_pos : (0 : ℝ) < ((B - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < B - 1)
    have h3B : 3 / ((B - 1 : ℕ) : ℝ) ≤ δ := by
      rw [div_le_iff₀ hB1_pos]
      have hmul := mul_le_mul_of_nonneg_left hB1_ge hδ_pos.le
      rw [mul_div_cancel₀ _ hδ_pos.ne'] at hmul
      linarith
    have hp2 : 1 - δ ≤ 1 - 3 / ((B - 1 : ℕ) : ℝ) := by linarith
    have h1δ_nonneg : 0 ≤ 1 - δ := by linarith
    have hprod : (1 - δ) * (1 - δ) ≤
        ((ballCount n k : ℝ) / (2 : ℝ) ^ n) * (1 - 3 / ((B - 1 : ℕ) : ℝ)) :=
      mul_le_mul hp1 hp2 h1δ_nonneg (by positivity)
    have hp_le : p ≤ (1 - δ) * (1 - δ) := by
      have hpmax : p ≤ max p 0 := le_max_left _ _
      have hsq : (1 - δ) * (1 - δ) = max p 0 + δ ^ 2 := by dsimp [δ]; ring
      nlinarith [sq_nonneg δ]
    exact hp_le.trans hprod

end Papers.arxiv_2211_10667
