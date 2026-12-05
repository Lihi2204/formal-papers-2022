module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yogesh Dahiya, Meena Mahajan, "On (Simple)
   Decision Tree Rank", arXiv:2209.12877, https://arxiv.org/abs/2209.12877, DOI:
   https://doi.org/10.1016/j.tcs.2023.114177. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12877.GameProofs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 9 (Asymmetric Game), Lemma 5.6 Remark, and Joint Non-Vacuity Witnesses

Formalizes the asymmetric Prover–Delayer game strategy for `Tribes^d_n` from Section 9
(`submission.tex:1334-1361`), the `AND_n ∘ Parity_n` average certificate complexity identity from
Lemma 5.6 (`submission.tex:848`), and intended-domain joint non-vacuity witnesses for
*"On (Simple) Decision Tree Rank"* (`arXiv:2209.12877`), under standard Lean axioms:

* `dualTribesAsymDelayer`, `dualTribesAsymDelayer_guarantees`: explicit `(1 - 1/k, 1/k)` Delayer
  strategy in the asymmetric Prover–Delayer game on `Tribes^d_n`, proving
  `n log₂ n ≤ ASym-Value(R_{Tribes^d_n}) = log₂ DTSize(Tribes^d_n)`.
* `avgCert_and_parity`: exact formula
  `C_avg(AND_n ∘ Parity_n) = n² (1/2)^n + n (1 - (1/2)^n)` (`n ≥ 1`).
* `nonvacuity_symm_cert_maj5`, `nonvacuity_compose_rank_bounds_maj3_parity3`,
  `nonvacuity_game_char_tribes3`, `nonvacuity_conj_relation_tribes3`: concrete intended-domain
  joint non-vacuity witnesses.
-/

public section

open scoped BigOperators
open PaperLib Cslib Cslib.BitString Cslib.QueryComplexity

namespace Papers.arxiv_2209_12877

/-! ## Section 9.7: Explicit Asymmetric Delayer Strategy for `Tribes^d_n` -/

/-- Explicit asymmetric Delayer strategy for `Tribes^d_n` (`submission.tex:1334-1361`):
on query `x_{i, j}`, lets `k` be the number of free variables in row `i` at the time of the query
and responds with `(p_0, p_1) = (1 - 1/k, 1/k)` (or uniform `(1/2, 1/2)` if `k = 0`). -/
noncomputable def dualTribesAsymDelayer (n : ℕ) : AsymDelayerStrategy (Fin (n * n)) :=
  fun ρ q ↦
    let i := (finProdFinEquiv.symm q).1
    let k := (Finset.univ.filter fun j : Fin n ↦ ρ (finProdFinEquiv (i, j)) = none).card
    if hk : 1 ≤ k then
      { p0 := 1 - 1 / (k : ℝ)
        p1 := 1 / (k : ℝ)
        hp0 := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
          have hle : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ hk1 (by positivity)
          linarith
        hp1 := by positivity
        hsum := by ring }
    else uniformAsymDist

/-- **Section 9 Asymmetric Game Proof** (`submission.tex:1334-1361`):
For `n ≥ 1`, `dualTribesAsymDelayer n` guarantees at least `n * log₂ n` points against every valid
asymmetric Prover strategy on `Tribes^d_n`, yielding `n * log₂ n ≤ log₂ DTSize(Tribes^d_n)` via
Proposition 3.4. -/
theorem dualTribesAsymDelayer_guarantees {n : ℕ} (hn : 1 ≤ n) :
    AsymDelayerGuarantees (graphRel (dualTribesSq n)) (dualTribesAsymDelayer n)
        ↑((n : ℝ) * Real.logb 2 (n : ℝ)) ∧
      (n : ℝ) * Real.logb 2 (n : ℝ) ≤ Real.logb 2 (dtSize (dualTribesSq n) : ℝ) := by
  have hguar : AsymDelayerGuarantees (graphRel (dualTribesSq n)) (dualTribesAsymDelayer n)
      ↑((n : ℝ) * Real.logb 2 (n : ℝ)) := by
    intro P hP
    let rowFree (ρ : PartialAssignment (Fin (n * n))) (i : Fin n) : ℕ :=
      (Finset.univ.filter fun j : Fin n ↦ ρ (finProdFinEquiv (i, j)) = none).card
    let NoDeadRow (ρ : PartialAssignment (Fin (n * n))) : Prop :=
      ∀ i : Fin n, (∃ j : Fin n, ρ (finProdFinEquiv (i, j)) = some true) ∨ 1 ≤ rowFree ρ i
    let rowRem (ρ : PartialAssignment (Fin (n * n))) (i : Fin n) : ℝ :=
      if ∃ j : Fin n, ρ (finProdFinEquiv (i, j)) = some true then 0
      else Real.logb 2 (rowFree ρ i : ℝ)
    suffices haux : ∀ (fuel : ℕ) (hist : PlayHistory (Fin (n * n))),
        (historyToAssign hist).free.card ≤ fuel →
        NoDeadRow (historyToAssign hist) →
        ↑(∑ i : Fin n, rowRem (historyToAssign hist) i) ≤
          asymGameScoreAux (graphRel (dualTribesSq n)) P (dualTribesAsymDelayer n) fuel hist by
      have hnd0 : NoDeadRow PartialAssignment.empty := fun i ↦
        Or.inr (by simpa [rowFree] using hn)
      have hsum0 : (∑ i : Fin n, rowRem PartialAssignment.empty i) =
          (n : ℝ) * Real.logb 2 (n : ℝ) := by
        have hrr : ∀ i : Fin n, rowRem PartialAssignment.empty i = Real.logb 2 (n : ℝ) :=
          fun i ↦ by simp [rowRem, rowFree]
        simp [hrr]
      have hres := haux (Fintype.card (Fin (n * n))) [] (Finset.card_le_univ _)
        (by simpa [historyToAssign_nil] using hnd0)
      rw [asymGameScore_eq_aux]
      simpa [historyToAssign_nil, hsum0] using hres
    intro fuel
    induction fuel with
    | zero =>
      intro hist hcard hnd
      have hfree0 : (historyToAssign hist).free = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hsum0 : (∑ i : Fin n, rowRem (historyToAssign hist) i) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rcases hnd i with htrue | hrf_pos
        · simp [rowRem, htrue]
        · obtain ⟨j, hj⟩ := Finset.card_pos.mp hrf_pos
          have hnone := (Finset.mem_filter.mp hj).2
          exact (Finset.notMem_empty _ (hfree0 ▸ PartialAssignment.mem_free.mpr hnone)).elim
      simp [hsum0]
    | succ fuel ih =>
      intro hist hcard hnd
      rw [asymGameScoreAux_succ]
      set ρ := historyToAssign hist
      split_ifs with hdet
      · have hall_true : ∀ i : Fin n, ∃ j : Fin n, ρ (finProdFinEquiv (i, j)) = some true := by
          intro i₀
          by_contra hnot_t
          rcases hnd i₀ with htrue | hrf_pos
          · exact hnot_t htrue
          · have hconst := relDetermined_graphRel_iff.mp hdet
            let x₁ : BitString (n * n) := fun _ ↦ true
            let x₀ : BitString (n * n) := fun k ↦ decide ((finProdFinEquiv.symm k).1 ≠ i₀)
            have hf1 : dualTribesSq n (ρ.fill x₁) = true := by
              rw [dualTribes_eq_true_iff]
              intro i
              rcases hnd i with ⟨j, hj⟩ | hp
              · exact ⟨j, PartialAssignment.fill_of_eq_some hj x₁⟩
              · obtain ⟨j, hj⟩ := Finset.card_pos.mp hp
                exact ⟨j, by rw [PartialAssignment.fill_of_eq_none (Finset.mem_filter.mp hj).2]⟩
            have hf0 : dualTribesSq n (ρ.fill x₀) = false := by
              rw [← Bool.not_eq_true, dualTribes_eq_true_iff]
              push Not
              refine ⟨i₀, fun j ↦ ?_⟩
              cases hv : ρ (finProdFinEquiv (i₀, j)) with
              | none =>
                rw [PartialAssignment.fill_of_eq_none hv]
                simp only [x₀, finProdFinEquiv.symm_apply_apply, ne_self_iff_false, decide_false]
                decide
              | some b =>
                cases b
                · rw [PartialAssignment.fill_of_eq_some hv]; decide
                · exact (hnot_t ⟨j, hv⟩).elim
            exact Bool.false_ne_true (hf0.symm.trans ((hconst x₀ x₁).trans hf1))
        have hsum0 : (∑ i : Fin n, rowRem ρ i) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by simp [rowRem, hall_true i]
        simp [hsum0]
      · obtain ⟨q, chooseBit, hPhist, hnone⟩ := hP hist hdet
        rw [hPhist]; dsimp
        change ρ q = none at hnone
        rw [ite_eq_left hnone]
        have hupd_eq : ∀ c : Bool,
            historyToAssign (hist ++ [(q, c)]) = Function.update ρ q (some c) :=
          fun c ↦ historyToAssign_append_singleton hist q c
        let i₀ := (finProdFinEquiv.symm q).1
        let j₀ := (finProdFinEquiv.symm q).2
        have hq_eq : finProdFinEquiv (i₀, j₀) = q := finProdFinEquiv.apply_symm_apply q
        let k := rowFree ρ i₀
        have hk_pos : 1 ≤ k :=
          Finset.one_le_card.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀,
            by simpa [hq_eq] using hnone⟩⟩
        have hk_pos' : 1 ≤ (Finset.univ.filter fun j : Fin n ↦
            ρ (finProdFinEquiv ((finProdFinEquiv.symm q).1, j)) = none).card := hk_pos
        set d := dualTribesAsymDelayer n ρ q
        set b := chooseBit d
        have hd_p0 : d.p0 = 1 - 1 / (k : ℝ) := by
          dsimp [d, dualTribesAsymDelayer]; rw [dite_eq_left hk_pos']
        have hd_p1 : d.p1 = 1 / (k : ℝ) := by
          dsimp [d, dualTribesAsymDelayer]; rw [dite_eq_left hk_pos']
        have hfuel_b : (historyToAssign (hist ++ [(q, b)])).free.card ≤ fuel := by
          have hc := card_free_update_some hnone b
          rw [hupd_eq]; omega
        have hrr_ne : ∀ i ≠ i₀,
            rowRem (historyToAssign (hist ++ [(q, b)])) i = rowRem ρ i := fun i hne ↦ by
          rw [hupd_eq]
          have htrue_iff : (∃ j : Fin n,
              Function.update ρ q (some b) (finProdFinEquiv (i, j)) = some true) ↔
              (∃ j : Fin n, ρ (finProdFinEquiv (i, j)) = some true) := by
            refine exists_congr fun j ↦ ?_
            have hne_q : finProdFinEquiv (i, j) ≠ q := fun he ↦
              hne (Prod.mk.inj (finProdFinEquiv.injective (he.trans hq_eq.symm))).1
            simp [Function.update_of_ne hne_q]
          have hrf_eq : rowFree (Function.update ρ q (some b)) i = rowFree ρ i := by
            dsimp [rowFree]; congr 1; ext j
            have hne_q : finProdFinEquiv (i, j) ≠ q := fun he ↦
              hne (Prod.mk.inj (finProdFinEquiv.injective (he.trans hq_eq.symm))).1
            simp [Function.update_of_ne hne_q]
          dsimp [rowRem]
          by_cases ht : ∃ j : Fin n, ρ (finProdFinEquiv (i, j)) = some true
          · rw [ite_eq_left (htrue_iff.mpr ht), ite_eq_left ht]
          · rw [ite_eq_right (mt htrue_iff.mp ht), ite_eq_right ht, hrf_eq]
        have hrf_i₀_upd : rowFree (historyToAssign (hist ++ [(q, b)])) i₀ + 1 = k := by
          rw [hupd_eq]
          have hj₀_mem : j₀ ∈ Finset.univ.filter
              (fun j : Fin n ↦ ρ (finProdFinEquiv (i₀, j)) = none) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, by simpa [hq_eq] using hnone⟩
          have herase_eq : (Finset.univ.filter fun j : Fin n ↦
              Function.update ρ q (some b) (finProdFinEquiv (i₀, j)) = none) =
              (Finset.univ.filter fun j : Fin n ↦ ρ (finProdFinEquiv (i₀, j)) = none).erase j₀ := by
            ext j
            rcases eq_or_ne j j₀ with rfl | hne
            · simp [hq_eq]
            · have hne_q : finProdFinEquiv (i₀, j) ≠ q := fun he ↦
                hne (Prod.mk.inj (finProdFinEquiv.injective (he.trans hq_eq.symm))).2
              simp [hne, Function.update_of_ne hne_q]
          dsimp [rowFree, k]
          rw [herase_eq]
          exact Finset.card_erase_add_one hj₀_mem
        by_cases hhas_true : ∃ j : Fin n, ρ (finProdFinEquiv (i₀, j)) = some true
        · obtain ⟨j_t, hj_t⟩ := hhas_true
          have hj_t_ne : finProdFinEquiv (i₀, j_t) ≠ q := fun he ↦ by
            rw [he, hnone] at hj_t; cases hj_t
          have htrue' : ∃ j : Fin n,
              historyToAssign (hist ++ [(q, b)]) (finProdFinEquiv (i₀, j)) = some true := by
            refine ⟨j_t, ?_⟩
            rw [hupd_eq, Function.update_of_ne hj_t_ne]
            exact hj_t
          have hnd' : NoDeadRow (historyToAssign (hist ++ [(q, b)])) := fun i ↦ by
            rcases eq_or_ne i i₀ with rfl | hne
            · exact Or.inl htrue'
            · rcases hnd i with ⟨j, hj⟩ | hp
              · refine Or.inl ⟨j, ?_⟩
                rw [hupd_eq]
                have hne_q : finProdFinEquiv (i, j) ≠ q := fun he ↦
                  hne (Prod.mk.inj (finProdFinEquiv.injective (he.trans hq_eq.symm))).1
                simpa [Function.update_of_ne hne_q] using hj
              · refine Or.inr ?_
                have hrf_eq : rowFree (historyToAssign (hist ++ [(q, b)])) i = rowFree ρ i := by
                  rw [hupd_eq]; dsimp [rowFree]; congr 1; ext j
                  have hne_q : finProdFinEquiv (i, j) ≠ q := fun he ↦
                    hne (Prod.mk.inj (finProdFinEquiv.injective (he.trans hq_eq.symm))).1
                  simp [Function.update_of_ne hne_q]
                rwa [hrf_eq]
          have ih' := ih (hist ++ [(q, b)]) hfuel_b hnd'
          have hsum_eq : (∑ i : Fin n, rowRem (historyToAssign (hist ++ [(q, b)])) i) =
              ∑ i : Fin n, rowRem ρ i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rcases eq_or_ne i i₀ with rfl | hne
            · dsimp only [rowRem]
              rw [ite_eq_left htrue', ite_eq_left ⟨j_t, hj_t⟩]
            · exact hrr_ne i hne
          rw [← hsum_eq]
          exact le_add_of_nonneg_of_le (asymRoundScore_nonneg (d.prob_le_one b)) ih'
        · have hrr_i₀ : rowRem ρ i₀ = Real.logb 2 (k : ℝ) := ite_eq_right hhas_true
          cases hb : b
          · rcases eq_or_lt_of_le hk_pos with hk1 | hk_gt1
            · have hp0_zero : d.prob false = 0 := by
                change d.p0 = 0
                rw [hd_p0, ← hk1, Nat.cast_one, div_one, sub_self]
              have hrnd_top : asymRoundScore (d.prob false) = ⊤ := by
                rw [hp0_zero, asymRoundScore_of_nonpos le_rfl]
              rw [hrnd_top, WithTop.top_add]
              exact le_top
            · have hnd' : NoDeadRow (historyToAssign (hist ++ [(q, b)])) := fun i ↦ by
                rcases eq_or_ne i i₀ with rfl | hne
                · exact Or.inr (by omega)
                · rcases hnd i with ⟨j, hj⟩ | hp
                  · refine Or.inl ⟨j, ?_⟩
                    rw [hupd_eq]
                    have hne_q : finProdFinEquiv (i, j) ≠ q := fun he ↦
                      hne (Prod.mk.inj (finProdFinEquiv.injective (he.trans hq_eq.symm))).1
                    simpa [Function.update_of_ne hne_q] using hj
                  · refine Or.inr ?_
                    have hrf_eq : rowFree (historyToAssign (hist ++ [(q, b)])) i = rowFree ρ i := by
                      rw [hupd_eq]; dsimp [rowFree]; congr 1; ext j
                      have hne_q : finProdFinEquiv (i, j) ≠ q := fun he ↦
                        hne (Prod.mk.inj (finProdFinEquiv.injective (he.trans hq_eq.symm))).1
                      simp [Function.update_of_ne hne_q]
                    rwa [hrf_eq]
              have ih' := ih (hist ++ [(q, b)]) hfuel_b hnd'
              have hnot_true' : ¬ ∃ j : Fin n,
                  historyToAssign (hist ++ [(q, b)]) (finProdFinEquiv (i₀, j)) = some true := by
                rintro ⟨j, hj⟩
                rw [hupd_eq, hb] at hj
                by_cases hje : j = j₀
                · subst hje; simp [hq_eq] at hj
                · have hne_q : finProdFinEquiv (i₀, j) ≠ q := fun he ↦
                    hje (Prod.mk.inj (finProdFinEquiv.injective (he.trans hq_eq.symm))).2
                  rw [Function.update_of_ne hne_q] at hj
                  exact hhas_true ⟨j, hj⟩
              have hrr_i₀' : rowRem (historyToAssign (hist ++ [(q, b)])) i₀ =
                  Real.logb 2 ((k - 1 : ℕ) : ℝ) := by
                dsimp [rowRem]
                rw [ite_eq_right hnot_true']
                congr 2; omega
              have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_gt1
              have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
                have : 1 ≤ k - 1 := by omega
                exact Nat.cast_pos.mpr this
              have hk_pos_r : (0 : ℝ) < (k : ℝ) := by linarith
              have hp0_eq : d.prob b = ((k - 1 : ℕ) : ℝ) / (k : ℝ) := by
                rw [hb]; change d.p0 = _
                rw [hd_p0, Nat.cast_sub hk_pos, Nat.cast_one]
                field_simp
              have hp0_pos : 0 < d.prob b := by rw [hp0_eq]; positivity
              have hrnd : asymRoundScore (d.prob b) =
                  ↑(Real.logb 2 ((k : ℝ) / ((k - 1 : ℕ) : ℝ))) := by
                rw [asymRoundScore_of_pos hp0_pos, hp0_eq, one_div_div]
              rw [hb] at hrnd ih' hrr_ne hrr_i₀'
              rw [hrnd]
              have htel : Real.logb 2 ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) +
                  (∑ i : Fin n, rowRem (historyToAssign (hist ++ [(q, false)])) i) =
                  ∑ i : Fin n, rowRem ρ i := by
                have h1 := Finset.add_sum_erase Finset.univ
                  (fun i ↦ rowRem (historyToAssign (hist ++ [(q, false)])) i) (Finset.mem_univ i₀)
                have h2 := Finset.add_sum_erase Finset.univ (fun i ↦ rowRem ρ i)
                  (Finset.mem_univ i₀)
                have hrest : ∑ i ∈ Finset.univ.erase i₀,
                    rowRem (historyToAssign (hist ++ [(q, false)])) i =
                    ∑ i ∈ Finset.univ.erase i₀, rowRem ρ i :=
                  Finset.sum_congr rfl fun i hi ↦ hrr_ne i (Finset.mem_erase.mp hi).1
                have hlog_mul : Real.logb 2 ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) +
                    Real.logb 2 ((k - 1 : ℕ) : ℝ) = Real.logb 2 (k : ℝ) := by
                  rw [← Real.logb_mul (div_ne_zero hk_pos_r.ne' hkm1_pos.ne') hkm1_pos.ne',
                    div_mul_cancel₀ _ hkm1_pos.ne']
                rw [hrr_i₀'] at h1
                rw [hrr_i₀] at h2
                linarith
              rw [← htel, WithTop.coe_add]
              exact add_le_add_right ih' _
          · have htrue' : ∃ j : Fin n,
                historyToAssign (hist ++ [(q, b)]) (finProdFinEquiv (i₀, j)) = some true :=
              ⟨j₀, by rw [hupd_eq, hb, hq_eq, Function.update_self]⟩
            have hnd' : NoDeadRow (historyToAssign (hist ++ [(q, b)])) := fun i ↦ by
              rcases eq_or_ne i i₀ with rfl | hne
              · exact Or.inl htrue'
              · rcases hnd i with ⟨j, hj⟩ | hp
                · refine Or.inl ⟨j, ?_⟩
                  rw [hupd_eq]
                  have hne_q : finProdFinEquiv (i, j) ≠ q := fun he ↦
                    hne (Prod.mk.inj (finProdFinEquiv.injective (he.trans hq_eq.symm))).1
                  simpa [Function.update_of_ne hne_q] using hj
                · refine Or.inr ?_
                  have hrf_eq : rowFree (historyToAssign (hist ++ [(q, b)])) i = rowFree ρ i := by
                    rw [hupd_eq]; dsimp [rowFree]; congr 1; ext j
                    have hne_q : finProdFinEquiv (i, j) ≠ q := fun he ↦
                      hne (Prod.mk.inj (finProdFinEquiv.injective (he.trans hq_eq.symm))).1
                    simp [Function.update_of_ne hne_q]
                  rwa [hrf_eq]
            have ih' := ih (hist ++ [(q, b)]) hfuel_b hnd'
            have hrr_i₀' : rowRem (historyToAssign (hist ++ [(q, b)])) i₀ = 0 :=
              ite_eq_left htrue'
            have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
            have hp1_eq : d.prob b = 1 / (k : ℝ) := by rw [hb]; exact hd_p1
            have hp1_pos : 0 < d.prob b := by rw [hp1_eq]; positivity
            have hrnd : asymRoundScore (d.prob b) = ↑(Real.logb 2 (k : ℝ)) := by
              rw [asymRoundScore_of_pos hp1_pos, hp1_eq, one_div_one_div]
            rw [hb] at hrnd ih' hrr_ne hrr_i₀'
            rw [hrnd]
            have htel : Real.logb 2 (k : ℝ) +
                (∑ i : Fin n, rowRem (historyToAssign (hist ++ [(q, true)])) i) =
                ∑ i : Fin n, rowRem ρ i := by
              have h1 := Finset.add_sum_erase Finset.univ
                (fun i ↦ rowRem (historyToAssign (hist ++ [(q, true)])) i) (Finset.mem_univ i₀)
              have h2 := Finset.add_sum_erase Finset.univ (fun i ↦ rowRem ρ i)
                (Finset.mem_univ i₀)
              have hrest : ∑ i ∈ Finset.univ.erase i₀,
                  rowRem (historyToAssign (hist ++ [(q, true)])) i =
                  ∑ i ∈ Finset.univ.erase i₀, rowRem ρ i :=
                Finset.sum_congr rfl fun i hi ↦ hrr_ne i (Finset.mem_erase.mp hi).1
              rw [hrr_i₀'] at h1
              rw [hrr_i₀] at h2
              linarith
            rw [← htel, WithTop.coe_add]
            exact add_le_add_right ih' _
  refine ⟨hguar, ?_⟩
  rw [prop_game_size_fn]
  exact le_asymGameValue_of_guarantees (isCompleteRel_graphRel (dualTribesSq n)) hguar

/-! ## Lemma 5.6 Remark: Exact `C_avg(AND_n ∘ Parity_n)` Formula (`submission.tex:848`) -/

/-- Exact average certificate complexity of `AND_n ∘ Parity_n` (`n ≥ 1`, `submission.tex:848`):
`C_avg(AND_n ∘ Parity_n) = n² * (1/2)^n + n * (1 - (1/2)^n)`. -/
theorem avgCert_and_parity {n : ℕ} (hn : 1 ≤ n) :
    avgCert (comp (andFn n) (parityFn n)) =
      (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n + (n : ℝ) * (1 - (1 / 2 : ℝ) ^ n) := by
  let f := comp (andFn n) (parityFn n)
  have hcert1 : ∀ x : BitString (n * n), f x = true → certAt f x = n * n := fun x hx ↦ by
    have hall : ∀ i : Fin n, parityFn n (fun j ↦ x (finProdFinEquiv (i, j))) = true := by
      dsimp [f] at hx
      rwa [comp_andFn_eq_true_iff] at hx
    refine le_antisymm (certificateComplexityAt_le_card f x) ?_
    have hsens : n * n ≤ sensitivityAt f x := by
      have hc : (Finset.univ : Finset (Fin (n * n))).card = n * n := Fintype.card_fin (n * n)
      refine hc.symm.le.trans (card_le_sensitivityAt fun k _ ↦ ?_)
      unfold IsSensitiveCoord
      rw [hx]
      let i₀ := (finProdFinEquiv.symm k).1
      let j₀ := (finProdFinEquiv.symm k).2
      have hk_eq : finProdFinEquiv (i₀, j₀) = k := finProdFinEquiv.apply_symm_apply k
      have hfalse : f (Function.update x k (!x k)) = false := by
        dsimp [f]
        rw [comp_andFn_eq_false_iff]
        refine ⟨i₀, ?_⟩
        have hrow_upd : (fun j ↦ Function.update x k (!x k) (finProdFinEquiv (i₀, j))) =
            Function.update (fun j ↦ x (finProdFinEquiv (i₀, j))) j₀
              (!x (finProdFinEquiv (i₀, j₀))) := by
          ext j
          rcases eq_or_ne j j₀ with rfl | hne
          · simp [hk_eq]
          · have hne_k : finProdFinEquiv (i₀, j) ≠ k := fun he ↦
              hne (Prod.mk.inj (finProdFinEquiv.injective (he.trans hk_eq.symm))).2
            rw [Function.update_of_ne hne_k, Function.update_of_ne hne]
        rw [parityFn_eq_parityOn, hrow_upd, parityOn_update_not (Finset.mem_univ j₀)]
        have ht := hall i₀
        rw [parityFn_eq_parityOn] at ht
        rw [ht]; rfl
      rw [hfalse]; decide
    exact hsens.trans ((sensitivityAt_le_blockSensitivityAt f x).trans
      (blockSensitivityAt_le_certificateComplexityAt f x))
  have hcert0 : ∀ x : BitString (n * n), f x = false → certAt f x = n := fun x hx ↦ by
    have hex0 : ∃ i₀ : Fin n, parityFn n (fun j ↦ x (finProdFinEquiv (i₀, j))) = false := by
      dsimp [f] at hx
      rwa [comp_andFn_eq_false_iff] at hx
    obtain ⟨i₀, hi₀⟩ := hex0
    refine le_antisymm ?_ ?_
    · let S : Finset (Fin (n * n)) := Finset.univ.map ⟨fun j : Fin n ↦ finProdFinEquiv (i₀, j),
        fun j₁ j₂ he ↦ (Prod.mk.inj (finProdFinEquiv.injective he)).2⟩
      refine (certificateComplexityAt_le (S := S) fun y hy ↦ ?_).trans_eq (by simp [S])
      rw [hx]
      dsimp [f]
      rw [comp_andFn_eq_false_iff]
      refine ⟨i₀, ?_⟩
      have hsame : (fun j ↦ y (finProdFinEquiv (i₀, j))) =
          fun j ↦ x (finProdFinEquiv (i₀, j)) := funext fun j ↦
        hy _ (Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩)
      rwa [hsame]
    · refine le_certificateComplexityAt fun S hS ↦ ?_
      by_contra! hlt_n
      have hfree_row : ∀ i : Fin n, ∃ j : Fin n, finProdFinEquiv (i, j) ∉ S := fun i ↦ by
        by_contra! hall_in
        let emb : Fin n ↪ Fin (n * n) := ⟨fun j ↦ finProdFinEquiv (i, j),
          fun j₁ j₂ he ↦ (Prod.mk.inj (finProdFinEquiv.injective he)).2⟩
        have hsub : Finset.univ.map emb ⊆ S := fun k hk ↦ by
          rcases Finset.mem_map.mp hk with ⟨j, _, rfl⟩
          exact hall_in j
        have hge_n : n ≤ S.card := by
          simpa using Finset.card_le_card hsub
        omega
      choose jFree hjFree using hfree_row
      let y : BitString (n * n) := fun k ↦
        let i := (finProdFinEquiv.symm k).1
        let j := (finProdFinEquiv.symm k).2
        if j = jFree i then
          !parityOn (Finset.univ.erase (jFree i)) (fun j' ↦ x (finProdFinEquiv (i, j')))
        else x k
      have hyS : ∀ k ∈ S, y k = x k := fun k hk ↦ by
        let i := (finProdFinEquiv.symm k).1
        let j := (finProdFinEquiv.symm k).2
        have hj_ne : j ≠ jFree i := fun he ↦ by
          have hk_eq : finProdFinEquiv (i, j) = k := finProdFinEquiv.apply_symm_apply k
          exact hjFree i (he ▸ hk_eq ▸ hk)
        dsimp [y]
        exact ite_eq_right hj_ne
      have hfy : f y = true := by
        dsimp [f]
        rw [comp_andFn_eq_true_iff]
        intro i
        rw [parityFn_eq_parityOn, parityOn_eq_xor_erase (Finset.mem_univ (jFree i))]
        have hj_val : y (finProdFinEquiv (i, jFree i)) =
            !parityOn (Finset.univ.erase (jFree i)) (fun j' ↦ x (finProdFinEquiv (i, j'))) := by
          simp only [y, finProdFinEquiv.symm_apply_apply, ↓reduceIte]
        have hrest : parityOn (Finset.univ.erase (jFree i))
            (fun j' ↦ y (finProdFinEquiv (i, j'))) =
            parityOn (Finset.univ.erase (jFree i)) (fun j' ↦ x (finProdFinEquiv (i, j'))) :=
          parityOn_congr fun j' hj' ↦ by
            have hne : j' ≠ jFree i := (Finset.mem_erase.mp hj').1
            simp only [y, finProdFinEquiv.symm_apply_apply, hne, ↓reduceIte]
        rw [hj_val, hrest]
        cases parityOn (Finset.univ.erase (jFree i)) (fun j' ↦ x (finProdFinEquiv (i, j'))) <;> rfl
      exact Bool.false_ne_true (hx.symm.trans ((hS y hyS).symm.trans hfy))
  let trueSet := Finset.univ.filter fun x : BitString (n * n) ↦ f x = true
  let falseSet := Finset.univ.filter fun x : BitString (n * n) ↦ f x = false
  have hrow_card : (Finset.univ.filter fun z : BitString n ↦ parityFn n z = true).card =
      2 ^ (n - 1) := by
    let T1 := Finset.univ.filter fun z : BitString n ↦ parityFn n z = true
    let T0 := Finset.univ.filter fun z : BitString n ↦ parityFn n z = false
    have hbij : T1.card = T0.card := by
      let j₀ : Fin n := ⟨0, hn⟩
      refine Finset.card_bij (fun z _ ↦ Function.update z j₀ (!z j₀))
        (fun z hz ↦ ?_) (fun z₁ _ z₂ _ he ↦ ?_)
        (fun w hw ↦ ⟨Function.update w j₀ (!w j₀), ?_, ?_⟩)
      · have hzt := (Finset.mem_filter.mp hz).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [parityFn_eq_parityOn] at hzt ⊢
        rw [parityOn_update_not (Finset.mem_univ j₀), hzt]; rfl
      · ext j
        rcases eq_or_ne j j₀ with rfl | hne
        · have := congrFun he j₀
          rw [Function.update_self, Function.update_self] at this
          exact Bool.not_inj this
        · have := congrFun he j; simpa [Function.update_of_ne hne] using this
      · have hwf := (Finset.mem_filter.mp hw).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [parityFn_eq_parityOn] at hwf ⊢
        rw [parityOn_update_not (Finset.mem_univ j₀), hwf]; rfl
      · ext j
        rcases eq_or_ne j j₀ with rfl | hne
        · simp
        · simp [hne]
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (BitString n)))
      (p := fun z ↦ parityFn n z = true)
    have hnot : (Finset.univ.filter fun z : BitString n ↦ ¬parityFn n z = true) = T0 := by
      ext z; simp [T0]
    rw [hnot, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hpart
    change T1.card + T0.card = 2 ^ n at hpart
    have h2pow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
      simp [pow_succ']
    rw [← hbij, h2pow] at hpart
    change T1.card = 2 ^ (n - 1)
    omega
  have htrue_card : trueSet.card = (2 ^ (n - 1)) ^ n := by
    let T1 := Finset.univ.filter fun z : BitString n ↦ parityFn n z = true
    have heq_bij : trueSet.card = (Fintype.piFinset fun _ : Fin n ↦ T1).card := by
      refine Finset.card_bij (fun x _ i ↦ fun j ↦ x (finProdFinEquiv (i, j)))
        (fun x hx ↦ ?_) (fun x₁ _ x₂ _ he ↦ ?_)
        (fun g hg ↦ ⟨fun k ↦ g (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2, ?_, ?_⟩)
      · have hxt := (Finset.mem_filter.mp hx).2
        dsimp [f] at hxt
        rw [comp_andFn_eq_true_iff] at hxt
        exact Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxt i⟩
      · ext k
        let p := finProdFinEquiv.symm k
        have h := congrFun (congrFun he p.1) p.2
        rwa [Prod.mk.eta, finProdFinEquiv.apply_symm_apply] at h
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp [f]
        rw [comp_andFn_eq_true_iff]
        intro i
        have hgi := Fintype.mem_piFinset.mp hg i
        simpa using (Finset.mem_filter.mp hgi).2
      · ext i j; simp only [finProdFinEquiv.symm_apply_apply]
    rw [heq_bij, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hrow_card]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (BitString (n * n)))) (p := fun x ↦ f x = true)
  have hnot_eq : (Finset.univ.filter fun x : BitString (n * n) ↦ ¬f x = true) = falseSet := by
    ext x; simp [falseSet]
  rw [hnot_eq, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hpart
  change trueSet.card + falseSet.card = 2 ^ (n * n) at hpart
  rw [avgCert_eq_inv_pow_mul_sum]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (BitString (n * n)))
    (fun x ↦ f x = true) (fun x ↦ (certAt f x : ℝ))
  rw [hnot_eq] at hsplit
  change (2 : ℝ)⁻¹ ^ (n * n) * ∑ a : BitString (n * n), (certAt f a : ℝ) = _
  rw [← hsplit]
  have hs1 : ∑ x ∈ trueSet, (certAt f x : ℝ) = (trueSet.card : ℝ) * ((n : ℝ) ^ 2) := by
    rw [Finset.sum_congr rfl fun x hx ↦ by
        rw [hcert1 x (Finset.mem_filter.mp hx).2, Nat.cast_mul, ← sq],
      Finset.sum_const, nsmul_eq_mul]
  have hs0 : ∑ x ∈ falseSet, (certAt f x : ℝ) = (falseSet.card : ℝ) * (n : ℝ) := by
    rw [Finset.sum_congr rfl fun x hx ↦ by rw [hcert0 x (Finset.mem_filter.mp hx).2],
      Finset.sum_const, nsmul_eq_mul]
  change (2 : ℝ)⁻¹ ^ (n * n) *
    ((∑ x ∈ trueSet, (certAt f x : ℝ)) + ∑ x ∈ falseSet, (certAt f x : ℝ)) = _
  rw [hs1, hs0]
  have hp1 : (2 : ℝ)⁻¹ ^ (n * n) * (trueSet.card : ℝ) = (1 / 2 : ℝ) ^ n := by
    rw [htrue_card]
    push_cast
    have hbase : (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ (n - 1) = (1 / 2 : ℝ) := by
      obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero,
        one_pow, mul_one]
      norm_num
    rw [pow_mul, ← mul_pow, hbase]
  have hp_tot : (2 : ℝ)⁻¹ ^ (n * n) * ((trueSet.card : ℝ) + (falseSet.card : ℝ)) = 1 := by
    have hpr : (trueSet.card : ℝ) + (falseSet.card : ℝ) = (2 : ℝ) ^ (n * n) := by
      exact_mod_cast hpart
    rw [hpr, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
  have hp0 : (2 : ℝ)⁻¹ ^ (n * n) * (falseSet.card : ℝ) = 1 - (1 / 2 : ℝ) ^ n := by
    linarith
  calc (2 : ℝ)⁻¹ ^ (n * n) * ((trueSet.card : ℝ) * (n : ℝ) ^ 2 + (falseSet.card : ℝ) * (n : ℝ))
      = ((2 : ℝ)⁻¹ ^ (n * n) * (trueSet.card : ℝ)) * (n : ℝ) ^ 2 +
          ((2 : ℝ)⁻¹ ^ (n * n) * (falseSet.card : ℝ)) * (n : ℝ) := by ring
    _ = (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n + (n : ℝ) * (1 - (1 / 2 : ℝ) ^ n) := by
        rw [hp1, hp0]; ring

/-! ## Concrete Intended-Domain Joint Non-Vacuity Witnesses (`docs/CHECKLIST.md`) -/

/-- Joint non-vacuity witness for Lemma 5.9 on `Maj_5 : BooleanFunction 5`. -/
theorem nonvacuity_symm_cert_maj5 :
    IsSymmetric (majFn 5) ∧ ¬ Function.IsConst (majFn 5) ∧
      cert (majFn 5) = 3 ∧ dtRank (majFn 5) = 3 := by
  have hm := tab_maj_odd 2
  have hnc : ¬ Function.IsConst (majFn 5) := fun hc ↦ by
    have h0 := Cslib.DecisionTree.complexity_eq_zero_iff.mpr hc
    change dtDepth (majFn (2 * 2 + 1)) = 0 at h0
    rw [hm.1] at h0; omega
  have heq : majFn 5 = thrFn 5 3 := by
    ext x; rw [Bool.eq_iff_iff, majFn_eq_true_iff, threshold_eq_true_iff]; omega
  exact ⟨heq ▸ isSymmetric_threshold 3, hnc, hm.2.2.2.1, hm.2.2.2.2.2⟩

/-- Joint non-vacuity witness for Theorem 6.6 on `Maj_3 ∘ Parity_3 : BooleanFunction 9`. -/
theorem nonvacuity_compose_rank_bounds_maj3_parity3 :
    ¬ Function.IsConst (majFn 3) ∧ ¬ Function.IsConst (parityFn 3) ∧
      7 ≤ dtRank (comp (majFn 3) (parityFn 3)) ∧
      dtRank (comp (majFn 3) (parityFn 3)) ≤ 9 := by
  have hm := tab_maj_odd 1
  have hp := tab_parity (n := 3) (by norm_num)
  have hnc_m : ¬ Function.IsConst (majFn 3) := fun hc ↦ by
    have h0 := Cslib.DecisionTree.complexity_eq_zero_iff.mpr hc
    change dtDepth (majFn (2 * 1 + 1)) = 0 at h0
    rw [hm.1] at h0; omega
  have hnc_p : ¬ Function.IsConst (parityFn 3) := fun hc ↦ by
    have h0 := Cslib.DecisionTree.complexity_eq_zero_iff.mpr hc
    change dtDepth (parityFn 3) = 0 at h0
    rw [hp.1] at h0; omega
  have hb := thm_compose_rank_bounds hnc_m hnc_p
  change (dtDepth (majFn (2 * 1 + 1)) * (dtRank (parityFn 3) - 1) + 1 ≤ _) ∧
    (_ ≤ dtDepth (majFn (2 * 1 + 1)) * dtRank (parityFn 3)) at hb
  rw [hm.1, hp.2.2.2.2.2] at hb
  exact ⟨hnc_m, hnc_p, by omega, by omega⟩

/-- Joint non-vacuity witness for Theorem 3.1, Proposition 3.4, and Section 9 game strategies on
`Tribes^d_3 : BooleanFunction 9`. -/
theorem nonvacuity_game_char_tribes3 :
    IsCompleteRel (graphRel (dualTribesSq 3)) ∧
      gameValue (graphRel (dualTribesSq 3)) = 3 ∧
      (3 : ℝ) * Real.logb 2 3 ≤ asymGameValue (graphRel (dualTribesSq 3)) := by
  have hR := isCompleteRel_graphRel (dualTribesSq 3)
  have hval : gameValue (graphRel (dualTribesSq 3)) = 3 := by
    rw [← thm_game_rank_fn]
    exact (thm_rank_tribes (n := 3) (by norm_num)).1 (m := 3) (by norm_num) |>.2
  have hasym : (3 : ℝ) * Real.logb 2 3 ≤ asymGameValue (graphRel (dualTribesSq 3)) := by
    rw [← prop_game_size_fn]
    exact (dualTribesAsymDelayer_guarantees (n := 3) (by norm_num)).2
  exact ⟨hR, hval, hasym⟩

/-- Joint non-vacuity witness for Theorem 7.4 on `Tribes^d_{3, 2} : BooleanFunction 6`. -/
theorem nonvacuity_conj_relation_tribes3 :
    ¬ Function.IsConst (dualTribes 3 2) ∧
      3 ≤ conjDepth (dualTribes 3 2) ∧
      (conjDepth (dualTribes 3 2) : ℝ) ≤ Real.logb (3 / 2) (dtSize (dualTribes 3 2) : ℝ) := by
  have hrk : dtRank (dualTribes 3 2) = 3 :=
    (thm_rank_tribes (n := 3) (by norm_num)).1 (m := 2) (le_refl 2) |>.2
  have hnc : ¬ Function.IsConst (dualTribes 3 2) := fun hc ↦ by
    have := PaperLib.DecisionTree.rankComplexity_eq_zero_iff_isConst.mpr hc
    change dtRank (dualTribes 3 2) = 0 at this
    omega
  have hconj := thm_simple_conj_relation (dualTribes 3 2)
  exact ⟨hnc, by have := hconj.1; omega, hconj.2.1⟩

end Papers.arxiv_2209_12877
