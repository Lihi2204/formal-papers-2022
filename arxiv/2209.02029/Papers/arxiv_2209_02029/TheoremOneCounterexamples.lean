module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo A. Carrasco, Diego Fuentes, Eduardo
   Moreno, "Approximation algorithm for resource-constrained project scheduling problems with
   net present value objective", arXiv:2209.02029, https://arxiv.org/abs/2209.02029. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02029.ApproximationGuarantee

/-!
# Literal Theorem 1 Counterexamples

Compiling counterexamples for the unqualified horizon feasibility, completion-time bound,
approximation ratio, and `\tau_{T_I} = T` claims in Section 4 Theorem 1 of
Carrasco, Fuentes, and Moreno (`main_arXiv.tex`,
`arXiv:2209.02029`, lines 303–345):

1. `constAvailInst`, `not_thm_main_const_avail`, & `not_thm_main_all_optimal`: constant
   availability and nonnegative revenues, refuting horizon feasibility and the `γ`-approximation
   bound on truncated schedules across every `IsAggOptimal` solution and every topological order.
2. `constAvailCompInst` & `not_completion_bound_const_avail`: constant availability, refuting line
   320's completion bound `C_j ≤ ((1 + 2ε)/(1 + ε)) τ_s`.
3. `unitProcInst` & `not_algSort_horizon_unit_proc`: unit processing times and constant
   availability, refuting horizon feasibility across every `IsAggOptimal` solution and topological
   order.
4. `unlimitedResInst` & `not_algSort_horizon_unlimited_res`: zero resource demands (`q = 0`) and
   `p_j ≤ T` on chain precedence `1 → 0`, refuting horizon feasibility.
5. `not_gamma_agg_eq_paper_gamma`: strict inequality for line 343's substitution `\tau_{T_I} = T`
   whenever `r > 0`.

## Main declarations

- `Papers.arxiv_2209_02029.constAvailInst`,
  `Papers.arxiv_2209_02029.not_thm_main_const_avail`,
  `Papers.arxiv_2209_02029.not_thm_main_all_optimal`,
  `Papers.arxiv_2209_02029.constAvailCompInst`,
  `Papers.arxiv_2209_02029.not_completion_bound_const_avail`,
  `Papers.arxiv_2209_02029.unitProcInst`,
  `Papers.arxiv_2209_02029.not_algSort_horizon_unit_proc`,
  `Papers.arxiv_2209_02029.unlimitedResInst`,
  `Papers.arxiv_2209_02029.not_algSort_horizon_unlimited_res`,
  `Papers.arxiv_2209_02029.not_gamma_agg_eq_paper_gamma`.

## Source correspondence

- `main_arXiv.tex` (`arXiv:2209.02029`), Section 4
  (`\label{thm:main}`, lines 303–345).

## Formalization Notes

- Compiling counterexamples for the Section 4 statement discrepancies; see
  `Papers/arxiv_2209_02029/README.md` (`## Refuted Key Results` and `## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2209_02029

open Finset Relation

private lemma not_transGen_bot {α : Type*} {a b : α} (h : TransGen (⊥ : Digraph α).Adj a b) :
    False := by
  obtain ⟨_, hadj, _⟩ := TransGen.head'_iff.mp h
  exact hadj

private lemma card_Icc_inter_le_len (a b u : ℕ) :
    (Finset.Icc a b ∩ Finset.Icc 1 u).card ≤ b + 1 - a :=
  (Finset.card_le_card Finset.inter_subset_left).trans (by rw [Nat.card_Icc])

private lemma card_Icc_inter_le_sub (a b u : ℕ) (ha : 2 ≤ a) :
    (Finset.Icc a b ∩ Finset.Icc 1 u).card ≤ u - 1 := by
  have hsub : Finset.Icc a b ∩ Finset.Icc 1 u ⊆ Finset.Icc 2 u := fun v hv ↦ by
    simp only [Finset.mem_inter, Finset.mem_Icc] at hv ⊢; omega
  exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)

private lemma nat_ceil_eq (n : ℕ) {x : ℝ} (h1 : ((n - 1 : ℕ) : ℝ) < x) (h2 : x ≤ (n : ℝ)) :
    Nat.ceil x = n := by
  refine le_antisymm (Nat.ceil_le.mpr h2) ?_; by_contra hlt
  linarith [Nat.le_ceil x, (Nat.cast_le.mpr (by omega) : (Nat.ceil x : ℝ) ≤ ((n - 1 : ℕ) : ℝ))]

private lemma fin2_topOrder_bot :
    IsTopologicalOrder (⊥ : Digraph (Fin 2)) Finset.univ [(0 : Fin 2), 1] := by
  rw [isTopologicalOrder_iff]
  exact ⟨by decide, fun x ↦ ⟨fun _ ↦ Finset.mem_univ x, fun _ ↦ by fin_cases x <;> decide⟩,
    fun _ _ _ _ hadj ↦ False.elim hadj⟩

/-! ### Literal Theorem 1 Counterexamples (Section 4) -/

section LiteralTheoremOneCounterexamples

/-- Constant-availability two-job instance (`T = 3, f = (1, 100), p = (1, 3), q = (1, 1),
avail = 1, prec = ⊥, r = 1`) refuting horizon feasibility and the `γ`-approximation claim for
`\eqref{eq:Orig}` even with constant availability and nonnegative revenues. -/
def constAvailInst : ProjectInstance (Fin 2) (Fin 1) :=
  ⟨3, fun j ↦ if j = 0 then 1 else 100, fun j ↦ if j = 0 then 1 else 3,
    fun _ _ ↦ 1, fun _ _ ↦ 1, ⊥, 1⟩

lemma constAvailInst_isAcyclic : constAvailInst.prec.IsAcyclic := Digraph.isAcyclic_bot

/-- Unique optimal aggregated solution `(0 ↦ 0, 1 ↦ 2)` for `constAvailInst` at `ε = 1`. -/
def constAvailX : Fin 2 → ℕ → ℝ
  | 0, 0 => 1 | 1, 2 => 1 | _, _ => 0

/-- **Constant-availability counterexample to literal Theorem 1**:
`constAvailInst` satisfies all standing hypotheses (`0 < r`, `∀ j, 0 ≤ f j`, constant `avail = 1`,
`0 < origOptValue`), `constAvailX` is `IsAggOptimal`, yet `algSort` places job `1` at `C 1 = 4 > 3`,
violating `\eqref{eq:Orig}` horizon feasibility and yielding truncated NPV
`1 / 2 < (1 / 8) * (25 / 2) = gammaPaper 1 3 1 * origOptValue constAvailInst`. -/
theorem not_thm_main_const_avail :
    HasPosProcTime constAvailInst ∧ HasNonnegDemand constAvailInst ∧
    HasNonnegAvail constAvailInst ∧ constAvailInst.prec.IsAcyclic ∧
    0 < constAvailInst.discountRate ∧ (∀ j : Fin 2, 0 ≤ constAvailInst.revenue j) ∧
    (∀ t₁ t₂ : ℕ, ∀ k : Fin 1, constAvailInst.avail t₁ k = constAvailInst.avail t₂ k) ∧
    origOptValue constAvailInst = 25 / 2 ∧
    IsAggOptimal constAvailInst constAvailInst_isAcyclic 1 constAvailX ∧
    IsTopologicalOrder constAvailInst.prec Finset.univ [0, 1] ∧
    algSort constAvailInst 1 constAvailX [0, 1] 1 = WithBot.some 4 ∧
    ¬ IsScheduleFeasible constAvailInst constAvailInst.horizon
        (algSort constAvailInst 1 constAvailX [0, 1]) ∧
    scheduleNPV constAvailInst
        (truncateSchedule constAvailInst.horizon (algSort constAvailInst 1 constAvailX [0, 1])) <
      gammaPaper constAvailInst.discountRate constAvailInst.horizon 1 *
        origOptValue constAvailInst := by
  have hhp : HasPosProcTime constAvailInst := fun j ↦ by
    fin_cases j <;> dsimp [constAvailInst] <;> decide
  have hhq : HasNonnegDemand constAvailInst := fun _ _ ↦ by dsimp [constAvailInst]; norm_num
  have hhR : HasNonnegAvail constAvailInst := fun _ _ ↦ by dsimp [constAvailInst]; norm_num
  have hf : ∀ j : Fin 2, 0 ≤ constAvailInst.revenue j := fun j ↦ by
    fin_cases j <;> dsimp [constAvailInst] <;> norm_num
  have htau1 : tau 1 1 = 2 := by rw [tau_one]; norm_num
  have htau2 : tau 1 2 = 4 := by rw [tau_def]; norm_num
  have htau3 : tau 1 3 = 8 := by rw [tau_def]; norm_num
  have hTI : aggHorizon 1 constAvailInst.horizon = 2 :=
    aggHorizon_eq_of_bounds zero_lt_one (by decide)
      (by dsimp [constAvailInst]; rw [htau1]; norm_num)
      (by dsimp [constAvailInst]; rw [htau2]; norm_num)
  have hidx1 : intervalIdx 1 ((constAvailInst.procTime 0 : ℕ) : ℝ) = 0 :=
    (intervalIdx_eq_zero_iff zero_lt_one).mpr (by dsimp [constAvailInst]; norm_num)
  have hidx3 : intervalIdx 1 ((constAvailInst.procTime 1 : ℕ) : ℝ) = 2 := hTI
  have hsched_opt : IsScheduleFeasible constAvailInst 3
      (fun j ↦ if j = 0 then ⊥ else WithBot.some 3) := by
    rw [isScheduleFeasible_iff]
    refine ⟨fun j t h ↦ by
        fin_cases j
        · simp at h
        · change (if (1 : Fin 2) = 0 then ⊥ else WithBot.some 3) = ↑t at h
          simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte] at h
          obtain rfl := WithBot.coe_inj.mp h; dsimp [constAvailInst]
          exact ⟨le_rfl, by decide, le_rfl⟩,
      fun _ _ _ _ hadj ↦ False.elim hadj, fun t ht k ↦ ?_⟩
    rw [Finset.mem_Icc] at ht; rw [Fin.sum_univ_two, Subsingleton.elim k 0]
    dsimp only [constAvailInst]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl <;>
    · rw [card_Icc_inter_eq_min (by decide)]
      norm_num [Finset.sum_Icc_succ_top]
  have horig_val : origOptValue constAvailInst = 25 / 2 := by
    have hx := (scheduleEquivOrigFeasibleAt constAvailInst 3 ⟨_, hsched_opt⟩).2
    have hnpv : origNPVAt constAvailInst 3
        (scheduleToBin fun j ↦ if j = 0 then ⊥ else WithBot.some 3) = 25 / 2 := by
      rw [origNPVAt_scheduleToBin_of_feasible hsched_opt, scheduleNPV_def, Fin.sum_univ_two]
      norm_num [constAvailInst]
    refine le_antisymm ?_ (hnpv ▸ origNPVAt_le_origOptValueAt hx)
    obtain ⟨y, hy⟩ := exists_isOrigOptimalAt constAvailInst 3 hhR
    change origOptValueAt constAvailInst 3 ≤ 25 / 2
    rw [← hy.origNPVAt_eq_origOptValueAt, ← scheduleNPV_binToSchedule hy.1]
    have hC := isScheduleFeasible_binToSchedule_of_isOrigFeasibleAt hy.1
    rw [scheduleNPV_def, Fin.sum_univ_two]
    cases hC1 : binToSchedule 3 y 1 with
    | bot =>
      cases hC0 : binToSchedule 3 y 0 with
      | bot => norm_num
      | coe t0 =>
        have hp : (1 : ℝ) ≤ (1 + 1 : ℝ) ^ t0 := one_le_pow₀ (by norm_num)
        dsimp only [constAvailInst]
        simp only [↓reduceIte]
        linarith [div_le_self zero_le_one hp]
    | coe t1 =>
      have ht1b := hC.bounds hC1; dsimp [constAvailInst] at ht1b
      obtain rfl : t1 = 3 := by omega
      have hres3 := hC.resources_le (Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩) 0
      cases hC0 : binToSchedule 3 y 0 with
      | bot => dsimp only; norm_num [constAvailInst]
      | coe t0 =>
        exfalso; have ht0b := hC.bounds hC0; dsimp [constAvailInst] at ht0b
        rw [Fin.sum_univ_two, hC0, hC1] at hres3
        dsimp only [constAvailInst] at hres3
        simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte] at hres3
        rw [card_Icc_inter_eq_min (by omega), card_Icc_inter_eq_min (by decide)] at hres3
        norm_num [Finset.sum_Icc_succ_top, show min 1 (3 + 1 - t0) = 1 by omega] at hres3
  have hXfeas : IsAggFeasible constAvailInst constAvailInst_isAcyclic 1 constAvailX := by
    rw [isAggFeasible_iff]
    refine ⟨fun j s ↦ by fin_cases j <;> rcases s with _ | _ | _ | s <;> simp [constAvailX],
      fun j s hs ↦ by rw [hTI] at hs; fin_cases j <;> rcases s with _ | _ | _ | s <;>
        first | omega | simp [constAvailX],
      fun j s hs ↦ by
        fin_cases j
        · change s < intervalIdx 1 ((constAvailInst.procTime 0 : ℕ) : ℝ) at hs
          rw [hidx1] at hs; exact absurd hs (Nat.not_lt_zero s)
        · change s < intervalIdx 1 ((constAvailInst.procTime 1 : ℕ) : ℝ) at hs
          rw [hidx3] at hs; rcases s with _ | _ | s <;> first | omega | simp [constAvailX],
      fun j ↦ by rw [hTI, show Finset.Icc 0 2 = {0, 1, 2} by decide]
                 fin_cases j <;> norm_num [constAvailX],
      fun _ _ hjk ↦ False.elim (not_transGen_bot hjk), fun t ht k ↦ ?_⟩
    rw [hTI, Finset.mem_Icc] at ht; rw [Fin.sum_univ_two, Subsingleton.elim k 0]
    dsimp only [constAvailInst]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; push_cast
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
    · have hi0 : intervalIdx 1 (tau 1 0 + (1 : ℝ)) = 1 := by
        rw [tau_zero, show (1 + 1 : ℝ) = tau 1 1 by rw [htau1]; norm_num,
          intervalIdx_tau zero_lt_one]
      have hi1 : intervalIdx 1 (tau 1 0 + (3 : ℝ)) = 2 := by
        rw [tau_zero, show (1 + 3 : ℝ) = tau 1 2 by rw [htau2]; norm_num,
          intervalIdx_tau zero_lt_one]
      rw [hi0, hi1, show 1 - 1 = 0 from rfl, show 2 - 1 = 1 from rfl, Finset.Icc_self,
        show Finset.Icc 0 1 = {0, 1} by decide, tau_zero,
        nat_ceil_eq 1 (by norm_num) (by norm_num), Finset.Icc_self,
        Finset.sum_singleton, Finset.sum_singleton, Finset.sum_pair (by decide)]
      norm_num [constAvailX]
    · have hi0 : intervalIdx 1 (tau 1 1 + (1 : ℝ)) = 2 := intervalIdx_eq_of_bounds zero_lt_one 2
        (by decide) (by rw [htau1]; norm_num) (by rw [htau1, htau2]; norm_num)
      have hi1 : intervalIdx 1 (tau 1 1 + (3 : ℝ)) = 3 := intervalIdx_eq_of_bounds zero_lt_one 3
        (by decide) (by rw [htau1, htau2]; norm_num) (by rw [htau1, htau3]; norm_num)
      rw [hi0, hi1, show 2 - 1 = 1 from rfl, show 3 - 1 = 2 from rfl,
        show Finset.Icc 0 1 = {0, 1} by decide, show Finset.Icc 0 2 = {0, 1, 2} by decide,
        nat_ceil_eq 2 (by rw [htau1]; norm_num) (by rw [htau1]; norm_num)]
      simp [constAvailX, htau1, htau2]; norm_num
    · have hi0 : intervalIdx 1 (tau 1 2 + (1 : ℝ)) = 3 := intervalIdx_eq_of_bounds zero_lt_one 3
        (by decide) (by rw [htau2]; norm_num) (by rw [htau2, htau3]; norm_num)
      have hi1 : intervalIdx 1 (tau 1 2 + (3 : ℝ)) = 3 := intervalIdx_eq_of_bounds zero_lt_one 3
        (by decide) (by rw [htau2]; norm_num) (by rw [htau2, htau3]; norm_num)
      rw [hi0, hi1, show 3 - 1 = 2 from rfl, show Finset.Icc 0 2 = {0, 1, 2} by decide,
        nat_ceil_eq 4 (by rw [htau2]; norm_num) (by rw [htau2]; norm_num)]
      simp [constAvailX, htau2]; norm_num
  have hXopt : IsAggOptimal constAvailInst constAvailInst_isAcyclic 1 constAvailX := by
    refine ⟨hXfeas, fun Y hY ↦ ?_⟩
    have hY10 : Y 1 0 = 0 := hY.eq_zero_of_lt_intervalIdx 1 (by rw [hidx3]; decide)
    have hY11 : Y 1 1 = 0 := hY.eq_zero_of_lt_intervalIdx 1 (by rw [hidx3]; decide)
    have hsum0 : Y 0 0 + Y 0 1 + Y 0 2 ≤ 1 := by
      have := hY.sum_le_one 0
      rwa [hTI, show Finset.Icc 0 2 = {0, 1, 2} by decide, Finset.sum_insert (by decide),
        Finset.sum_pair (by decide), ← add_assoc] at this
    have h0nn := hY.nonneg 0 0; have h1nn := hY.nonneg 0 1; have h2nn := hY.nonneg 0 2
    have h12 := hY.le_one 1 2
    have hr0 : 0 < constAvailInst.revenue 0 := by dsimp [constAvailInst]; norm_num
    have hr1 : 0 < constAvailInst.revenue 1 := by dsimp [constAvailInst]; norm_num
    rw [aggNPV_def, aggNPV_def, Fin.sum_univ_two, Fin.sum_univ_two, hTI,
      show Finset.Icc 0 2 = {0, 1, 2} by decide]
    simp only [hr0, hr1, ite_true]
    simp_rw [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    rw [hY10, hY11]
    dsimp only [constAvailInst]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    norm_num [constAvailX, intervalStart_zero, intervalStart_succ, tau_zero, htau1]; linarith
  have horder : algJobOrder (aggHorizon 1 constAvailInst.horizon) constAvailX [0, 1] =
      [(0, 0), (1, 2)] := by
    classical
    rw [algJobOrder_def, hTI, show List.range (2 + 1) = [0, 1, 2] by decide]; simp [constAvailX]
  have hest0 : algEarliestStartTime constAvailInst 1 (fun _ ↦ ⊥) 0 0 = 1 := by
    refine le_antisymm ?_ (procTime_le_algEarliestStartTime constAvailInst 1 _ 0 0)
    rw [algEarliestStartTime_def]
    refine max_le (max_le (by simp) (by dsimp [constAvailInst]; decide))
      (Finset.sup_le fun k _ ↦ ?_)
    split_ifs <;> exact Nat.zero_le _
  have hres0 : HasCumResourcesFor constAvailInst (fun _ ↦ ⊥) 0 1 := fun u hu k ↦ by
    rw [Subsingleton.elim k 0, cumResourceUsage_bot, schedTerm_bot, sub_zero, zero_add,
      schedTerm_coe, cumResourceAvail_def]
    dsimp [constAvailInst]
    have hcard : (Finset.Icc 1 1 ∩ Finset.Icc 1 u).card ≤ 1 := card_Icc_inter_le_len 1 1 u
    rw [one_mul, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    exact_mod_cast hcard.trans hu
  have hstep0 := algStep_eq_update_of_earliest hest0 hres0
  have hest1 : algEarliestStartTime constAvailInst 1 (Function.update (fun _ ↦ ⊥) 0 (1 : ℕ)) 1 2 =
      3 := by
    refine le_antisymm ?_ (procTime_le_algEarliestStartTime constAvailInst 1 _ 1 2)
    rw [algEarliestStartTime_def]
    refine max_le (max_le (by rw [intervalFirstPeriod_succ, htau1]; norm_num)
      (by dsimp [constAvailInst]; decide)) (Finset.sup_le fun k _ ↦ ?_)
    split_ifs with hadj
    · dsimp [constAvailInst] at hadj; exact False.elim hadj
    · exact Nat.zero_le _
  have hnot3 : ¬ HasCumResourcesFor constAvailInst (Function.update (fun _ ↦ ⊥) 0 (1 : ℕ)) 1 3 :=
    fun h ↦ by
      have h3 := h 3 (by decide) 0
      rw [cumResourceUsage_def, Fin.sum_univ_two, cumResourceAvail_def,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), Function.update_self] at h3
      simp only [schedTerm_coe, schedTerm_bot, sub_zero] at h3
      dsimp only [constAvailInst] at h3
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte] at h3
      norm_num [Finset.sum_Icc_succ_top] at h3
  have hres4 : HasCumResourcesFor constAvailInst (Function.update (fun _ ↦ ⊥) 0 (1 : ℕ)) 1 4 :=
    fun u hu k ↦ by
      rw [Subsingleton.elim k 0, cumResourceUsage_def, Fin.sum_univ_two, cumResourceAvail_def,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), Function.update_self]
      simp only [schedTerm_coe, schedTerm_bot, sub_zero]
      dsimp only [constAvailInst]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
      have h0 : (Finset.Icc (1 + 1 - 1) 1 ∩ Finset.Icc 1 u).card ≤ 1 := card_Icc_inter_le_len 1 1 u
      have h1 : (Finset.Icc (4 + 1 - 3) 4 ∩ Finset.Icc 1 u).card ≤ u - 1 :=
        card_Icc_inter_le_sub 2 4 u (by decide)
      rw [one_mul, one_mul, add_zero, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
      exact_mod_cast (by omega : _ + _ ≤ u + 1 - 1)
  have hstep1 := algStep_eq_update_of_spec (hest1.le.trans (by decide)) hres4 fun t' ht0 ht' ↦ by
    obtain rfl : t' = 3 := by omega
    exact hnot3
  have halg_eq : algSort constAvailInst 1 constAvailX [0, 1] =
      Function.update (Function.update (fun _ ↦ ⊥) 0 (1 : ℕ)) 1 (4 : ℕ) := by
    rw [algSort_def, horder]; dsimp only [List.foldl]; rw [hstep0, hstep1]
  have halg1 : algSort constAvailInst 1 constAvailX [0, 1] 1 = WithBot.some 4 := by
    rw [halg_eq, Function.update_self]; rfl
  have halg0 : algSort constAvailInst 1 constAvailX [0, 1] 0 = WithBot.some 1 := by
    rw [halg_eq, Function.update_of_ne (by decide), Function.update_self]; rfl
  have hnot_feas : ¬ IsScheduleFeasible constAvailInst constAvailInst.horizon
      (algSort constAvailInst 1 constAvailX [0, 1]) := fun hC ↦ by
    have hb := (hC.bounds halg1).2.2; dsimp [constAvailInst] at hb; omega
  have htrunc : scheduleNPV constAvailInst
      (truncateSchedule constAvailInst.horizon (algSort constAvailInst 1 constAvailX [0, 1])) =
      1 / 2 := by
    have ht0 : truncateSchedule constAvailInst.horizon
        (algSort constAvailInst 1 constAvailX [0, 1]) 0 = WithBot.some 1 := by
      rw [truncateSchedule_def, halg0]; dsimp only [constAvailInst]; rfl
    have ht1 : truncateSchedule constAvailInst.horizon
        (algSort constAvailInst 1 constAvailX [0, 1]) 1 = ⊥ := by
      rw [truncateSchedule_def, halg1]; dsimp only [constAvailInst]; rfl
    rw [scheduleNPV_def, Fin.sum_univ_two, ht0, ht1]
    norm_num [constAvailInst]
  have hgam : gammaPaper constAvailInst.discountRate constAvailInst.horizon 1 = 1 / 8 := by
    rw [gammaPaper_def]; dsimp only [constAvailInst]
    have hexp : -((3 : ℕ) : ℝ) * (2 * 1 / (1 + 1)) = ((-3 : ℤ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_intCast]; norm_num
  refine ⟨hhp, hhq, hhR, constAvailInst_isAcyclic, by dsimp [constAvailInst]; norm_num, hf,
    fun _ _ _ ↦ rfl, horig_val, hXopt, fin2_topOrder_bot, halg1, hnot_feas, ?_⟩
  rw [htrunc, hgam, horig_val]; norm_num

private lemma fin2_list_of_nodup_mem {σ : List (Fin 2)} (hnodup : σ.Nodup)
    (hmem : ∀ j : Fin 2, j ∈ σ) : σ = [0, 1] ∨ σ = [1, 0] := by
  rcases σ with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · exact absurd (hmem 0) (by decide)
  · fin_cases a
    · exact absurd (hmem 1) (by decide)
    · exact absurd (hmem 0) (by decide)
  · rw [List.nodup_cons, List.mem_singleton] at hnodup
    fin_cases a <;> fin_cases b <;>
      first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hnodup.1
  · rw [List.nodup_cons, List.nodup_cons, List.mem_cons, List.mem_cons, List.mem_cons] at hnodup
    exfalso; fin_cases a <;> fin_cases b <;> fin_cases c <;> tauto

private lemma tau_one_one : tau 1 1 = 2 := by rw [tau_one]; norm_num

private lemma tau_one_two : tau 1 2 = 4 := by rw [tau_def]; norm_num

private lemma constAvailInst_aggHorizon : aggHorizon 1 constAvailInst.horizon = 2 :=
  aggHorizon_eq_of_bounds zero_lt_one (by decide)
    (by dsimp [constAvailInst]; rw [tau_one_one]; norm_num)
    (by dsimp [constAvailInst]; rw [tau_one_two]; norm_num)

private lemma constAvail_opt_coords {X : Fin 2 → ℕ → ℝ}
    (hX : IsAggOptimal constAvailInst constAvailInst_isAcyclic 1 X)
    (hXopt : IsAggOptimal constAvailInst constAvailInst_isAcyclic 1 constAvailX) :
    ((X 0 0 = 1 ∧ X 0 1 = 0) ∨ (X 0 0 = 0 ∧ X 0 1 = 1)) ∧
      X 0 2 = 0 ∧ X 1 0 = 0 ∧ X 1 1 = 0 ∧ X 1 2 = 1 := by
  have htau1 := tau_one_one
  have hTI := constAvailInst_aggHorizon
  have hidx3 : intervalIdx 1 ((constAvailInst.procTime 1 : ℕ) : ℝ) = 2 := hTI
  have hX10 : X 1 0 = 0 := hX.1.eq_zero_of_lt_intervalIdx 1 (by rw [hidx3]; decide)
  have hX11 : X 1 1 = 0 := hX.1.eq_zero_of_lt_intervalIdx 1 (by rw [hidx3]; decide)
  have hsum0 : X 0 0 + X 0 1 + X 0 2 ≤ 1 := by
    have := hX.1.sum_le_one 0
    rwa [hTI, show Finset.Icc 0 2 = {0, 1, 2} by decide, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), ← add_assoc] at this
  have hge : (51 / 2 : ℝ) ≤ (1 / 2) * X 0 0 + (1 / 2) * X 0 1 + (1 / 4) * X 0 2 + 25 * X 1 2 := by
    have hopt := hX.2 constAvailX hXopt.1
    have hr0 : 0 < constAvailInst.revenue 0 := by dsimp [constAvailInst]; norm_num
    have hr1 : 0 < constAvailInst.revenue 1 := by dsimp [constAvailInst]; norm_num
    rw [aggNPV_def, aggNPV_def, Fin.sum_univ_two, Fin.sum_univ_two, hTI,
      show Finset.Icc 0 2 = {0, 1, 2} by decide] at hopt
    simp only [hr0, hr1, ite_true] at hopt
    simp_rw [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at hopt
    rw [hX10, hX11] at hopt
    dsimp only [constAvailInst] at hopt
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte] at hopt
    norm_num [constAvailX, intervalStart_zero, intervalStart_succ, tau_zero, htau1] at hopt
    linarith
  have h00nn := hX.1.nonneg 0 0
  have h01nn := hX.1.nonneg 0 1
  have h02nn := hX.1.nonneg 0 2
  have hX12 : X 1 2 = 1 := by
    rcases hX.1.binary 1 2 with h | h
    · exfalso; rw [h] at hge; linarith
    · exact h
  have hX02 : X 0 2 = 0 := by
    rcases hX.1.binary 0 2 with h | h
    · exact h
    · exfalso; rw [h, hX12] at hge; linarith
  have hX0_01 : (X 0 0 = 1 ∧ X 0 1 = 0) ∨ (X 0 0 = 0 ∧ X 0 1 = 1) := by
    rcases hX.1.binary 0 0 with h0 | h0 <;> rcases hX.1.binary 0 1 with h1 | h1
    · exfalso; rw [h0, h1, hX02, hX12] at hge; linarith
    · exact Or.inr ⟨h0, h1⟩
    · exact Or.inl ⟨h0, h1⟩
    · exfalso; linarith
  exact ⟨hX0_01, hX02, hX10, hX11, hX12⟩

private lemma constAvail_algSort_zero_of_opt {X : Fin 2 → ℕ → ℝ} {σ : List (Fin 2)}
    (hσ : σ = [0, 1] ∨ σ = [1, 0])
    (hX0 : (X 0 0 = 1 ∧ X 0 1 = 0) ∨ (X 0 0 = 0 ∧ X 0 1 = 1))
    (hX02 : X 0 2 = 0) (hX10 : X 1 0 = 0) (hX11 : X 1 1 = 0) (hX12 : X 1 2 = 1) :
    ∃ t₀ : ℕ, algSort constAvailInst 1 X σ 0 = ↑t₀ ∧ 1 ≤ t₀ ∧ t₀ ≤ 2 := by
  have hTI := constAvailInst_aggHorizon
  have hstep1_0 : ∀ C₀ : Fin 2 → WithBot ℕ, algStep constAvailInst 1 C₀ 1 2 0 = C₀ 0 := fun C₀ ↦ by
    rw [algStep_def]; dsimp only
    split_ifs <;> [exact @Function.update_of_ne _ _ (Classical.decEq _) _ _ (by decide) _ _; rfl]
  have h0ne1 : (0 : ℝ) ≠ 1 := by norm_num
  rcases hX0 with ⟨h00, h01⟩ | ⟨h00, h01⟩
  · have hord : algJobOrder (aggHorizon 1 constAvailInst.horizon) X σ = [(0, 0), (1, 2)] := by
      classical
      rw [algJobOrder_def, hTI, show List.range (2 + 1) = [0, 1, 2] by decide]
      rcases hσ with rfl | rfl <;>
        simp only [List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
          List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.append_nil,
          h00, h01, hX02, hX10, hX11, hX12, decide_true, decide_eq_false h0ne1,
          Bool.false_eq_true, ↓reduceIte]
    have hest0 : algEarliestStartTime constAvailInst 1 (fun _ ↦ ⊥) 0 0 = 1 := by
      refine le_antisymm ?_ (procTime_le_algEarliestStartTime constAvailInst 1 _ 0 0)
      rw [algEarliestStartTime_def]
      refine max_le (max_le (by simp only [intervalFirstPeriod_zero, Nat.le_refl])
        (by dsimp [constAvailInst]; decide)) (Finset.sup_le fun k _ ↦ ?_)
      split_ifs <;> exact Nat.zero_le _
    have hres0 : HasCumResourcesFor constAvailInst (fun _ ↦ ⊥) 0 1 := fun u hu k ↦ by
      rw [Subsingleton.elim k 0, cumResourceUsage_bot, schedTerm_bot, sub_zero, zero_add,
        schedTerm_coe, cumResourceAvail_def]
      dsimp [constAvailInst]
      have hcard : (Finset.Icc 1 1 ∩ Finset.Icc 1 u).card ≤ 1 := card_Icc_inter_le_len 1 1 u
      rw [one_mul, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
      exact_mod_cast hcard.trans hu
    refine ⟨1, ?_, le_rfl, by decide⟩
    rw [algSort_def, hord]; dsimp only [List.foldl]
    rw [hstep1_0, algStep_eq_update_of_earliest hest0 hres0, Function.update_self]
  · have hord : algJobOrder (aggHorizon 1 constAvailInst.horizon) X σ = [(0, 1), (1, 2)] := by
      classical
      rw [algJobOrder_def, hTI, show List.range (2 + 1) = [0, 1, 2] by decide]
      rcases hσ with rfl | rfl <;>
        simp only [List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil,
          List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.append_nil,
          h00, h01, hX02, hX10, hX11, hX12, decide_true, decide_eq_false h0ne1,
          Bool.false_eq_true, ↓reduceIte]
    have hest0 : algEarliestStartTime constAvailInst 1 (fun _ ↦ ⊥) 0 1 = 2 := by
      refine le_antisymm ?_ (by
        have := intervalFirstPeriod_le_algEarliestStartTime constAvailInst 1 (fun _ ↦ ⊥) 0 1
        rwa [intervalFirstPeriod_succ, tau_zero, Nat.floor_one] at this)
      rw [algEarliestStartTime_def]
      refine max_le (max_le (by rw [intervalFirstPeriod_succ, tau_zero]; norm_num)
        (by dsimp [constAvailInst]; decide)) (Finset.sup_le fun k _ ↦ ?_)
      split_ifs <;> exact Nat.zero_le _
    have hres0 : HasCumResourcesFor constAvailInst (fun _ ↦ ⊥) 0 2 := fun u hu k ↦ by
      rw [Subsingleton.elim k 0, cumResourceUsage_bot, schedTerm_bot, sub_zero, zero_add,
        schedTerm_coe, cumResourceAvail_def]
      dsimp [constAvailInst]
      have hcard : (Finset.Icc 2 2 ∩ Finset.Icc 1 u).card ≤ 1 := card_Icc_inter_le_len 2 2 u
      rw [one_mul, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
      exact_mod_cast hcard.trans hu
    refine ⟨2, ?_, by decide, le_rfl⟩
    rw [algSort_def, hord]; dsimp only [List.foldl]
    rw [hstep1_0, algStep_eq_update_of_earliest hest0 hres0, Function.update_self]

/-- **Universal-quantifier refutation of literal Theorem 1 (`\label{thm:main}`,
`main_arXiv.tex:303–345`)**: `constAvailInst` satisfies every standing and local hypothesis
(`HasPosProcTime`, `HasNonnegDemand`, `HasNonnegAvail`, `IsAcyclic`, minimal precedence
`transReduction prec = prec`, `0 < discountRate`, `0 ≤ revenue`, `procTime ≤ horizon`, constant
availability, and `0 < origOptValue`), yet for every optimal aggregated solution `X` at `ε = 1`
and every topological order `σ`, `algSort constAvailInst 1 X σ` violates horizon feasibility
`IsScheduleFeasible constAvailInst constAvailInst.horizon`, and its horizon-truncated schedule
strictly fails the claimed `gammaPaper` approximation bound. -/
theorem not_thm_main_all_optimal :
    HasPosProcTime constAvailInst ∧ HasNonnegDemand constAvailInst ∧
    HasNonnegAvail constAvailInst ∧ constAvailInst.prec.IsAcyclic ∧
    transReduction constAvailInst.prec = constAvailInst.prec ∧
    0 < constAvailInst.discountRate ∧ (∀ j : Fin 2, 0 ≤ constAvailInst.revenue j) ∧
    (∀ j : Fin 2, constAvailInst.procTime j ≤ constAvailInst.horizon) ∧
    (∀ t₁ t₂ : ℕ, ∀ k : Fin 1, constAvailInst.avail t₁ k = constAvailInst.avail t₂ k) ∧
    0 < origOptValue constAvailInst ∧
    ∀ X : Fin 2 → ℕ → ℝ, IsAggOptimal constAvailInst constAvailInst_isAcyclic 1 X →
      ∀ σ : List (Fin 2), IsTopologicalOrder constAvailInst.prec Finset.univ σ →
        ¬ IsScheduleFeasible constAvailInst constAvailInst.horizon
            (algSort constAvailInst 1 X σ) ∧
        scheduleNPV constAvailInst
            (truncateSchedule constAvailInst.horizon (algSort constAvailInst 1 X σ)) <
          gammaPaper constAvailInst.discountRate constAvailInst.horizon 1 *
            origOptValue constAvailInst := by
  obtain ⟨hhp, hhq, hhR, hacyc, hr, hf, havail, horig, hXopt, -, -, -, -⟩ :=
    not_thm_main_const_avail
  have hred : transReduction constAvailInst.prec = constAvailInst.prec :=
    le_antisymm (transReduction_le _) (fun _ _ h ↦ False.elim h)
  have hp_le : ∀ j : Fin 2, constAvailInst.procTime j ≤ constAvailInst.horizon := fun j ↦ by
    fin_cases j <;> dsimp [constAvailInst] <;> decide
  have horig_pos : 0 < origOptValue constAvailInst := by rw [horig]; norm_num
  refine ⟨hhp, hhq, hhR, hacyc, hred, hr, hf, hp_le, havail, horig_pos, fun X hX σ hσ ↦ ?_⟩
  have hTI := constAvailInst_aggHorizon
  obtain ⟨hX0_01, hX02, hX10, hX11, hX12⟩ := constAvail_opt_coords hX hXopt
  have hσ_cases := fin2_list_of_nodup_mem hσ.1 fun j ↦ (hσ.2.1 j).mpr (Finset.mem_univ j)
  obtain ⟨t₀, hC0, ht0_ge, ht0_le⟩ :=
    constAvail_algSort_zero_of_opt hσ_cases hX0_01 hX02 hX10 hX11 hX12
  have hspec := algSort_spec zero_lt_one hhq hhR hX.1 hσ
  obtain ⟨t₁, hC1, -, -⟩ := hspec.2.2.1 1 2
    (by rw [hTI]; exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩) hX12
  have ht1_ge : 3 ≤ t₁ := (hspec.2.1 1 t₁ hC1).1
  have ht1_gt : 3 < t₁ := by
    by_contra hle
    obtain rfl : t₁ = 3 := by omega
    have hcum := hspec.2.2.2.2 3 (by decide) 0
    rw [cumResourceUsage_def, Fin.sum_univ_two, hC0, hC1, schedTerm_coe, schedTerm_coe,
      cumResourceAvail_def] at hcum
    dsimp only [constAvailInst] at hcum
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte] at hcum
    have h0inter : Finset.Icc (t₀ + 1 - 1) t₀ ∩ Finset.Icc 1 3 = {t₀} := by
      ext v; simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_singleton]; omega
    have h1inter : Finset.Icc (3 + 1 - 3) 3 ∩ Finset.Icc 1 3 = Finset.Icc 1 3 := by
      ext v; simp only [Finset.mem_inter, Finset.mem_Icc]; omega
    rw [h0inter, h1inter, Finset.card_singleton, Nat.card_Icc] at hcum
    norm_num [Finset.sum_Icc_succ_top] at hcum
  refine ⟨fun hC ↦ by have hb := (hC.bounds hC1).2.2; dsimp [constAvailInst] at hb; omega, ?_⟩
  have ht0 : truncateSchedule constAvailInst.horizon (algSort constAvailInst 1 X σ) 0 = ↑t₀ := by
    rw [truncateSchedule_def, hC0]; dsimp only [constAvailInst]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega : t₀ ≤ 3) h
  have ht1 : truncateSchedule constAvailInst.horizon (algSort constAvailInst 1 X σ) 1 = ⊥ := by
    rw [truncateSchedule_def, hC1]; dsimp only [constAvailInst]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_le.mpr ht1_gt)
  have hnpv_le : scheduleNPV constAvailInst
      (truncateSchedule constAvailInst.horizon (algSort constAvailInst 1 X σ)) ≤ 1 / 2 := by
    rw [scheduleNPV_def, Fin.sum_univ_two, ht0, ht1]
    dsimp only [constAvailInst]
    simp only [Fin.isValue, ↓reduceIte, add_zero]
    have hpow : (2 : ℝ) ≤ (1 + 1 : ℝ) ^ t₀ :=
      (by norm_num : (2 : ℝ) = (1 + 1 : ℝ) ^ 1).symm ▸
        pow_le_pow_right₀ (by norm_num) ht0_ge
    exact (div_le_div_of_nonneg_left zero_le_one (by norm_num) hpow).trans_eq (by norm_num)
  have hgam : gammaPaper constAvailInst.discountRate constAvailInst.horizon 1 = 1 / 8 := by
    rw [gammaPaper_def]; dsimp only [constAvailInst]
    have hexp : -((3 : ℕ) : ℝ) * (2 * 1 / (1 + 1)) = ((-3 : ℤ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_intCast]; norm_num
  rw [hgam, horig]; linarith

/-- Single-job constant-availability instance (`T = 2, p_0 = 1, q = 3 / 2, avail = 1, ε = 1 / 3`)
refuting line 320's completion-time bound `C_j ≤ ((1 + 2ε)/(1+ε)) τ_s` on an optimal aggregated
solution. -/
noncomputable def constAvailCompInst : ProjectInstance (Fin 1) (Fin 1) :=
  ⟨2, fun _ ↦ 10, fun _ ↦ 1, fun _ _ ↦ 3 / 2, fun _ _ ↦ 1, ⊥, 1⟩

lemma constAvailCompInst_isAcyclic : constAvailCompInst.prec.IsAcyclic := Digraph.isAcyclic_bot

/-- Unique optimal aggregated solution `X_{0,1} = 1` for `constAvailCompInst` at `ε = 1 / 3`. -/
def constAvailCompX (_ : Fin 1) (s : ℕ) : ℝ := if s = 1 then 1 else 0

/-- Even with constant availability `avail = 1` and an `IsAggOptimal` solution at `ε = 1 / 3`,
`algSort` places job `0` at `C 0 = 2 > 5 / 3 = ((1 + 2 * (1 / 3)) / (1 + 1 / 3)) * tau (1/3) 1`.
-/
theorem not_completion_bound_const_avail :
    HasPosProcTime constAvailCompInst ∧ HasNonnegDemand constAvailCompInst ∧
    HasNonnegAvail constAvailCompInst ∧ constAvailCompInst.prec.IsAcyclic ∧
    IsAggOptimal constAvailCompInst constAvailCompInst_isAcyclic (1 / 3) constAvailCompX ∧
    algSort constAvailCompInst (1 / 3) constAvailCompX [0] 0 = WithBot.some 2 ∧
    constAvailCompX 0 1 = 1 ∧
    ((1 + 2 * (1 / 3 : ℝ)) / (1 + 1 / 3)) * tau (1 / 3) 1 < (2 : ℝ) := by
  have hε : (0 : ℝ) < 1 / 3 := by norm_num
  have hhp : HasPosProcTime constAvailCompInst := fun _ ↦ by dsimp [constAvailCompInst]; decide
  have hhq : HasNonnegDemand constAvailCompInst := fun _ _ ↦ by
    dsimp [constAvailCompInst]; norm_num
  have hhR : HasNonnegAvail constAvailCompInst := fun _ _ ↦ by dsimp [constAvailCompInst]; norm_num
  have htau1 : tau (1 / 3) 1 = 4 / 3 := by rw [tau_def]; norm_num
  have htau2 : tau (1 / 3) 2 = 16 / 9 := by rw [tau_def]; norm_num
  have htau3 : tau (1 / 3) 3 = 64 / 27 := by rw [tau_def]; norm_num
  have htau4 : tau (1 / 3) 4 = 256 / 81 := by rw [tau_def]; norm_num
  have htau5 : tau (1 / 3) 5 = 1024 / 243 := by rw [tau_def]; norm_num
  have hTI : aggHorizon (1 / 3) constAvailCompInst.horizon = 3 :=
    aggHorizon_eq_of_bounds hε (by decide)
      (by dsimp [constAvailCompInst]; rw [htau2]; norm_num)
      (by dsimp [constAvailCompInst]; rw [htau3]; norm_num)
  have hidx1 : intervalIdx (1 / 3) ((constAvailCompInst.procTime 0 : ℕ) : ℝ) = 0 :=
    (intervalIdx_eq_zero_iff hε).mpr (by dsimp [constAvailCompInst]; norm_num)
  have hidx2 : intervalIdx (1 / 3) (2 : ℝ) = 3 :=
    intervalIdx_eq_of_bounds hε 3 (by decide) (by rw [htau2]; norm_num) (by rw [htau3]; norm_num)
  have hidx73 : intervalIdx (1 / 3) (tau (1 / 3) 1 + 1) = 3 :=
    intervalIdx_eq_of_bounds hε 3 (by decide) (by rw [htau1, htau2]; norm_num)
      (by rw [htau1, htau3]; norm_num)
  have hidx259 : intervalIdx (1 / 3) (tau (1 / 3) 2 + 1) = 4 :=
    intervalIdx_eq_of_bounds hε 4 (by decide) (by rw [htau2, htau3]; norm_num)
      (by rw [htau2, htau4]; norm_num)
  have hidx9127 : intervalIdx (1 / 3) (tau (1 / 3) 3 + 1) = 5 :=
    intervalIdx_eq_of_bounds hε 5 (by decide) (by rw [htau3, htau4]; norm_num)
      (by rw [htau3, htau5]; norm_num)
  have hXfeas : IsAggFeasible constAvailCompInst constAvailCompInst_isAcyclic
      (1 / 3) constAvailCompX := by
    rw [isAggFeasible_iff]
    refine ⟨fun _ s ↦ Optimization.isBinary_ite (s = 1),
      fun _ s hs ↦ by rw [hTI] at hs; simp [constAvailCompX, show s ≠ 1 by omega],
      fun j s hs ↦ by rw [Subsingleton.elim j 0, hidx1] at hs; exact absurd hs (Nat.not_lt_zero s),
      fun _ ↦ by rw [hTI, show Finset.Icc 0 3 = {0, 1, 2, 3} by decide]; norm_num [constAvailCompX],
      fun _ _ hjk ↦ False.elim (not_transGen_bot hjk), fun t ht k ↦ ?_⟩
    rw [hTI, Finset.mem_Icc] at ht; rw [Fin.sum_univ_one, Subsingleton.elim k 0]
    dsimp only [constAvailCompInst]
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl
    · rw [tau_zero, Nat.cast_one, show (1 + 1 : ℝ) = 2 by norm_num, hidx2,
        show 3 - 1 = 2 from rfl, show Finset.Icc 0 2 = {0, 1, 2} by decide,
        nat_ceil_eq 1 (by norm_num) (by norm_num), Finset.Icc_self, Finset.sum_singleton,
        Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      norm_num [constAvailCompX, htau1]
    · rw [Nat.cast_one, hidx73, show 3 - 1 = 2 from rfl, show Finset.Icc 0 2 = {0, 1, 2} by decide,
        nat_ceil_eq 2 (by rw [htau1]; norm_num) (by rw [htau1]; norm_num),
        show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_insert (by decide),
        Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
      norm_num [constAvailCompX]
    · rw [Nat.cast_one, hidx259, show 4 - 1 = 3 from rfl,
        show Finset.Icc 0 3 = {0, 1, 2, 3} by decide,
        nat_ceil_eq 2 (by rw [htau2]; norm_num) (by rw [htau2]; norm_num),
        show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
      norm_num [constAvailCompX, htau1, htau2]
    · rw [Nat.cast_one, hidx9127, show 5 - 1 = 4 from rfl,
        show Finset.Icc 0 4 = {0, 1, 2, 3, 4} by decide,
        nat_ceil_eq 3 (by rw [htau3]; norm_num) (by rw [htau3]; norm_num),
        show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
        Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      norm_num [constAvailCompX, htau1, htau3]
  have hXopt : IsAggOptimal constAvailCompInst constAvailCompInst_isAcyclic
      (1 / 3) constAvailCompX := by
    refine ⟨hXfeas, fun Y hY ↦ ?_⟩
    have hY0 : Y 0 0 = 0 := by
      have hres0 := hY.resources_le (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩) 0
      rw [Fin.sum_univ_one] at hres0; dsimp only [constAvailCompInst] at hres0
      rw [tau_zero, Nat.cast_one, show (1 + 1 : ℝ) = 2 by norm_num, hidx2, show 3 - 1 = 2 from rfl,
        show Finset.Icc 0 2 = {0, 1, 2} by decide, nat_ceil_eq 1 (by norm_num) (by norm_num),
        Finset.Icc_self, Finset.sum_singleton, Finset.sum_insert (by decide),
        Finset.sum_pair (by decide)] at hres0
      have hc1 : (0 : ℝ) ≤ (3 / 2) * (1 - max 0 (tau (1 / 3) 1 - 1)) * Y 0 1 :=
        mul_nonneg (mul_nonneg (by norm_num) (by rw [htau1]; norm_num)) (hY.nonneg 0 1)
      have hc2 : (0 : ℝ) ≤ (3 / 2) * (1 - max 0 (tau (1 / 3) 2 - 1)) * Y 0 2 :=
        mul_nonneg (mul_nonneg (by norm_num) (by rw [htau2]; norm_num)) (hY.nonneg 0 2)
      rcases hY.binary 0 0 with h | h
      · exact h
      · exfalso; rw [h] at hres0; norm_num at hres0; linarith
    have hsum : Y 0 1 + Y 0 2 + Y 0 3 ≤ 1 := by
      have := hY.sum_le_one 0
      rwa [hTI, show Finset.Icc 0 3 = {0, 1, 2, 3} by decide, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_pair (by decide), hY0, zero_add,
        ← add_assoc] at this
    have hle_div : ∀ s : ℕ, (10 : ℝ) / (1 + 1) ^ intervalStart (1 / 3) s ≤ 5 := fun s ↦ by
      have hp : (2 : ℝ) ≤ (1 + 1 : ℝ) ^ intervalStart (1 / 3) s :=
        (by norm_num : (2 : ℝ) = (1 + 1 : ℝ) ^ (1 : ℝ)).symm ▸
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (one_le_intervalStart hε.le s)
      exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp).trans_eq (by norm_num)
    have hr0 : 0 < constAvailCompInst.revenue 0 := by dsimp [constAvailCompInst]; norm_num
    rw [aggNPV_def, aggNPV_def, Fin.sum_univ_one, Fin.sum_univ_one, hTI,
      show Finset.Icc 0 3 = {0, 1, 2, 3} by decide]
    simp only [hr0, ite_true]
    simp_rw [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2, 3} : Finset ℕ)),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
    rw [hY0]
    dsimp only [constAvailCompInst]
    norm_num [constAvailCompX, intervalStart_succ, tau_zero, Real.rpow_one]
    have hm2 := mul_le_mul_of_nonneg_right (hle_div 2) (hY.nonneg 0 2)
    have hm3 := mul_le_mul_of_nonneg_right (hle_div 3) (hY.nonneg 0 3)
    simp only [intervalStart_succ, show (1 + 1 : ℝ) = 2 by norm_num] at hm2 hm3
    linarith
  have horder : algJobOrder (aggHorizon (1 / 3) constAvailCompInst.horizon)
      constAvailCompX [0] = [(0, 1)] := by
    classical
    rw [algJobOrder_def, hTI, show List.range (3 + 1) = [0, 1, 2, 3] by decide]
    simp [constAvailCompX]
  have hest : algEarliestStartTime constAvailCompInst (1 / 3) (fun _ ↦ ⊥) 0 1 = 2 := by
    refine le_antisymm ?_ (by
      have := intervalFirstPeriod_le_algEarliestStartTime constAvailCompInst (1 / 3) (fun _ ↦ ⊥) 0 1
      rwa [intervalFirstPeriod_succ, tau_zero, Nat.floor_one] at this)
    rw [algEarliestStartTime_def]
    refine max_le (max_le (by rw [intervalFirstPeriod_succ, tau_zero]; norm_num)
      (by dsimp [constAvailCompInst]; decide)) (Finset.sup_le fun k _ ↦ ?_)
    split_ifs <;> exact Nat.zero_le _
  have hres2 : HasCumResourcesFor constAvailCompInst (fun _ ↦ ⊥) 0 2 := fun u hu k ↦ by
    rw [Subsingleton.elim k 0, cumResourceUsage_bot, schedTerm_bot, sub_zero, zero_add,
      schedTerm_coe, cumResourceAvail_def]
    dsimp only [constAvailCompInst]
    rcases eq_or_lt_of_le hu with rfl | hu2
    · norm_num [show Finset.Icc 2 2 ∩ Finset.Icc 1 1 = ∅ by decide]
    · have hcard : ((Finset.Icc 2 2 ∩ Finset.Icc 1 u).card : ℝ) ≤ 1 := by
        exact_mod_cast card_Icc_inter_le_len 2 2 u
      have hle : (3 / 2 : ℝ) * ((Finset.Icc 2 2 ∩ Finset.Icc 1 u).card : ℝ) ≤ 2 := by linarith
      have hav : (2 : ℝ) ≤ ∑ v ∈ Finset.Icc 1 u, (1 : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; exact_mod_cast hu2
      exact hle.trans hav
  have halg0 : algSort constAvailCompInst (1 / 3) constAvailCompX [0] 0 = WithBot.some 2 := by
    rw [algSort_def, horder]; dsimp only [List.foldl]
    rw [algStep_eq_update_of_earliest hest hres2, Function.update_self]; rfl
  exact ⟨hhp, hhq, hhR, constAvailCompInst_isAcyclic, hXopt, halg0, rfl,
    by rw [htau1]; norm_num⟩

/-- Unit-processing, constant-availability instance (`Fin 4`, `T = 3`, `p_j = 1`, `q = 1`,
`avail = 1`, `f_j = 1`, `r = 1 / 2`) where every optimal aggregated solution at `ε = 1` schedules
all 4 jobs, forcing `algSort` beyond `T = 3`. -/
noncomputable def unitProcInst : ProjectInstance (Fin 4) (Fin 1) :=
  ⟨3, fun _ ↦ 1, fun _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1, ⊥, 1 / 2⟩

lemma unitProcInst_isAcyclic : unitProcInst.prec.IsAcyclic := Digraph.isAcyclic_bot

/-- Even with unit processing times `p_j = 1`, constant availability `avail = 1`, and positive
revenues, every `IsAggOptimal` solution and every topological order makes `algSort` schedule at
least one job past `inst.horizon = 3`. -/
theorem not_algSort_horizon_unit_proc :
    HasPosProcTime unitProcInst ∧ HasNonnegDemand unitProcInst ∧
    HasNonnegAvail unitProcInst ∧ unitProcInst.prec.IsAcyclic ∧
    (∀ j : Fin 4, unitProcInst.procTime j = 1) ∧
    (∀ t₁ t₂ : ℕ, ∀ k : Fin 1, unitProcInst.avail t₁ k = unitProcInst.avail t₂ k) ∧
    (∀ X : Fin 4 → ℕ → ℝ, IsAggOptimal unitProcInst unitProcInst_isAcyclic 1 X →
      ∀ σ : List (Fin 4), IsTopologicalOrder unitProcInst.prec Finset.univ σ →
        ∃ j : Fin 4, ∃ t : ℕ, algSort unitProcInst 1 X σ j = ↑t ∧ unitProcInst.horizon < t ∧
          ¬ IsScheduleFeasible unitProcInst unitProcInst.horizon (algSort unitProcInst 1 X σ)) := by
  have hhp : HasPosProcTime unitProcInst := fun _ ↦ by dsimp [unitProcInst]; decide
  have hhq : HasNonnegDemand unitProcInst := fun _ _ ↦ by dsimp [unitProcInst]; norm_num
  have hhR : HasNonnegAvail unitProcInst := fun _ _ ↦ by dsimp [unitProcInst]; norm_num
  have htau1 : tau 1 1 = 2 := by rw [tau_one]; norm_num
  have htau2 : tau 1 2 = 4 := by rw [tau_def]; norm_num
  have htau3 : tau 1 3 = 8 := by rw [tau_def]; norm_num
  have hTI : aggHorizon 1 unitProcInst.horizon = 2 :=
    aggHorizon_eq_of_bounds zero_lt_one (by decide)
      (by dsimp [unitProcInst]; rw [htau1]; norm_num)
      (by dsimp [unitProcInst]; rw [htau2]; norm_num)
  have hidx1 : ∀ j : Fin 4, intervalIdx 1 ((unitProcInst.procTime j : ℕ) : ℝ) = 0 := fun _ ↦
    (intervalIdx_eq_zero_iff zero_lt_one).mpr (by dsimp [unitProcInst]; norm_num)
  let Xstar : Fin 4 → ℕ → ℝ := fun j s ↦
    if (j = 0 ∧ s = 0) ∨ (j = 1 ∧ s = 1) ∨ ((j = 2 ∨ j = 3) ∧ s = 2) then 1 else 0
  have hXfeas : IsAggFeasible unitProcInst unitProcInst_isAcyclic 1 Xstar := by
    rw [isAggFeasible_iff]
    refine ⟨fun j s ↦ Optimization.isBinary_ite _,
      fun j s hs ↦ by rw [hTI] at hs; simp only [Xstar]; split_ifs with h <;> first | omega | rfl,
      fun j s hs ↦ by rw [hidx1] at hs; exact absurd hs (Nat.not_lt_zero s),
      fun j ↦ by rw [hTI, show Finset.Icc 0 2 = {0, 1, 2} by decide]
                 fin_cases j <;> norm_num [Xstar],
      fun _ _ hjk ↦ False.elim (not_transGen_bot hjk), fun t ht k ↦ ?_⟩
    rw [hTI, Finset.mem_Icc] at ht; rw [Subsingleton.elim k 0]
    dsimp only [unitProcInst]; push_cast
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
    · have hi : intervalIdx 1 (tau 1 0 + (1 : ℝ)) = 1 := by
        rw [tau_zero, show (1 + 1 : ℝ) = tau 1 1 by rw [htau1]; norm_num,
          intervalIdx_tau zero_lt_one]
      rw [hi, tau_zero, nat_ceil_eq 1 (by norm_num) (by norm_num)]
      norm_num [Fin.sum_univ_four, Xstar]
    · have hi : intervalIdx 1 (tau 1 1 + (1 : ℝ)) = 2 := intervalIdx_eq_of_bounds
        zero_lt_one 2 (by decide) (by rw [htau1]; norm_num) (by rw [htau1, htau2]; norm_num)
      rw [hi, show 2 - 1 = 1 from rfl, show Finset.Icc 0 1 = {0, 1} by decide,
        nat_ceil_eq 2 (by rw [htau1]; norm_num) (by rw [htau1]; norm_num)]
      norm_num [Fin.sum_univ_four, Xstar, htau1, Finset.sum_Icc_succ_top]
    · have hi : intervalIdx 1 (tau 1 2 + (1 : ℝ)) = 3 := intervalIdx_eq_of_bounds
        zero_lt_one 3 (by decide) (by rw [htau2]; norm_num) (by rw [htau2, htau3]; norm_num)
      rw [hi, show 3 - 1 = 2 from rfl, show Finset.Icc 0 2 = {0, 1, 2} by decide,
        nat_ceil_eq 4 (by rw [htau2]; norm_num) (by rw [htau2]; norm_num)]
      norm_num [Fin.sum_univ_four, Xstar, htau1, htau2, Finset.sum_Icc_succ_top]
  have hXstar_val : aggNPV unitProcInst 1 Xstar = 20 / 9 := by
    rw [aggNPV_def, hTI, Fin.sum_univ_four, show Finset.Icc 0 2 = {0, 1, 2} by decide]
    norm_num [Xstar, unitProcInst, intervalStart_zero, intervalStart_succ, tau_zero, htau1]
  refine ⟨hhp, hhq, hhR, unitProcInst_isAcyclic, fun _ ↦ rfl, fun _ _ _ ↦ rfl,
    fun X hX σ hσ ↦ ?_⟩
  have hge : 20 / 9 ≤ aggNPV unitProcInst 1 X := hXstar_val ▸ hX.2 Xstar hXfeas
  have hall : ∀ j : Fin 4, ∃ s ∈ Finset.Icc 0 (aggHorizon 1 unitProcInst.horizon), X j s = 1 := by
    intro j; by_contra hno
    have hj0 : ∀ s ∈ Finset.Icc 0 2, X j s = 0 := fun s hs ↦
      (hX.1.binary j s).eq_zero_of_ne_one fun h1 ↦ hno ⟨s, hTI.symm ▸ hs, h1⟩
    have hrpos : ∀ i : Fin 4, 0 < unitProcInst.revenue i := fun _ ↦ by
      dsimp [unitProcInst]; norm_num
    have hsum_le : aggNPV unitProcInst 1 X ≤ 2 := by
      rw [aggNPV_def, hTI]
      simp only [hrpos, ite_true]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        Finset.sum_eq_zero (fun s hs ↦ by rw [hj0 s hs, mul_zero]), zero_add]
      refine (Finset.sum_le_sum (g := fun _ ↦ (2 / 3 : ℝ)) fun i _ ↦ ?_).trans (by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
          Fintype.card_fin]
        norm_num)
      have hterm : ∀ s ∈ Finset.Icc 0 2, (unitProcInst.revenue i /
          (1 + unitProcInst.discountRate) ^ intervalStart 1 s) * X i s ≤ (2 / 3) * X i s := by
        intro s _
        refine mul_le_mul_of_nonneg_right ?_ (hX.1.nonneg i s)
        have hp : (3 / 2 : ℝ) ≤ (1 + (1 / 2 : ℝ)) ^ intervalStart 1 s :=
          (by norm_num : (3 / 2 : ℝ) = (1 + 1 / 2 : ℝ) ^ (1 : ℝ)).symm ▸
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (one_le_intervalStart zero_le_one s)
        dsimp [unitProcInst]
        exact (div_le_div_of_nonneg_left zero_le_one (by norm_num) hp).trans_eq (by norm_num)
      have hsum_i := hX.1.sum_le_one i
      rw [hTI] at hsum_i
      exact (Finset.sum_le_sum hterm).trans ((Finset.mul_sum _ _ _).symm.trans_le
        ((mul_le_mul_of_nonneg_left hsum_i (by norm_num)).trans_eq (mul_one _)))
    linarith
  have hspec := algSort_spec zero_lt_one hhq hhR hX.1 hσ
  have hsupp : ∀ j : Fin 4, ∃ t : ℕ, algSort unitProcInst 1 X σ j = ↑t ∧ 1 ≤ t := fun j ↦ by
    obtain ⟨s, hs, hXjs⟩ := hall j; obtain ⟨t, hCt, -, -⟩ := hspec.2.2.1 j s hs hXjs
    exact ⟨t, hCt, (hspec.2.1 j t hCt).2⟩
  have hgt : ∃ j : Fin 4, ∃ t : ℕ, algSort unitProcInst 1 X σ j = ↑t ∧
      unitProcInst.horizon < t := by
    by_contra hle; push Not at hle
    have hcum := hspec.2.2.2.2 3 (by decide) 0
    have h4 : (4 : ℝ) ≤ cumResourceUsage unitProcInst (algSort unitProcInst 1 X σ) 3 0 := by
      rw [cumResourceUsage_def]
      calc (4 : ℝ) = ∑ _ : Fin 4, (1 : ℝ) := by simp
        _ ≤ ∑ j : Fin 4, schedTerm unitProcInst j (algSort unitProcInst 1 X σ j) 3 0 :=
          Finset.sum_le_sum fun j _ ↦ by
            obtain ⟨t, hCt, ht1⟩ := hsupp j
            have ht3 : t ≤ 3 := hle j t hCt
            rw [hCt, schedTerm_coe]
            have hinter : Finset.Icc (t + 1 - unitProcInst.procTime j) t ∩ Finset.Icc 1 3 =
                {t} := by
              ext v; simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_singleton]
              dsimp [unitProcInst]; omega
            rw [hinter, Finset.card_singleton]; norm_num [unitProcInst]
    have hav3 : cumResourceAvail unitProcInst 3 0 = 3 := by
      rw [cumResourceAvail_def]; dsimp [unitProcInst]; norm_num [Finset.sum_Icc_succ_top]
    linarith
  obtain ⟨j, t, hCt, hgt_T⟩ := hgt
  exact ⟨j, t, hCt, hgt_T, fun hC ↦ by have := (hC.bounds hCt).2.2; omega⟩

/-- Unlimited-resource, chain-precedence instance (`1 → 0`, `T = 3`, `p = (2, 2)`, `q = 0`,
`f = (10, 100)`) where every `p_j ≤ T` and `demand = 0`, yet `algSort` gives `C 1 = 4 > 3`. -/
def unlimitedResInst : ProjectInstance (Fin 2) (Fin 1) :=
  ⟨3, fun j ↦ if j = 0 then 10 else 100, fun _ ↦ 2, fun _ _ ↦ 0, fun _ _ ↦ 1,
    ⟨fun j k ↦ j = 1 ∧ k = 0⟩, 1⟩

lemma unlimitedResInst_isAcyclic : unlimitedResInst.prec.IsAcyclic :=
  Digraph.isAcyclic_reverse_iff.mp (Digraph.isAcyclic_iff_exists_linearOrder.mpr
    ⟨inferInstance, fun _ _ ⟨h1, h0⟩ ↦ by subst h1 h0; decide⟩)

/-- Even with `demand = 0`, `∀ j, procTime j ≤ horizon`, and `0 < origOptValue`, every
`IsAggOptimal` solution and every topological order makes `algSort` schedule job `1` past
`unlimitedResInst.horizon = 3`. -/
theorem not_algSort_horizon_unlimited_res :
    HasPosProcTime unlimitedResInst ∧ HasNonnegDemand unlimitedResInst ∧
    HasNonnegAvail unlimitedResInst ∧ unlimitedResInst.prec.IsAcyclic ∧
    (∀ j : Fin 2, ∀ k : Fin 1, unlimitedResInst.demand j k = 0) ∧
    (∀ j : Fin 2, unlimitedResInst.procTime j ≤ unlimitedResInst.horizon) ∧
    origOptValue unlimitedResInst = 5 / 2 ∧
    (∀ X : Fin 2 → ℕ → ℝ, IsAggOptimal unlimitedResInst unlimitedResInst_isAcyclic 1 X →
      ∀ σ : List (Fin 2), IsTopologicalOrder unlimitedResInst.prec Finset.univ σ →
        ∃ t : ℕ, algSort unlimitedResInst 1 X σ 1 = ↑t ∧ unlimitedResInst.horizon < t ∧
          ¬ IsScheduleFeasible unlimitedResInst unlimitedResInst.horizon
              (algSort unlimitedResInst 1 X σ)) := by
  have hhp : HasPosProcTime unlimitedResInst := fun _ ↦ by dsimp [unlimitedResInst]; decide
  have hhq : HasNonnegDemand unlimitedResInst := fun _ _ ↦ by dsimp [unlimitedResInst]; norm_num
  have hhR : HasNonnegAvail unlimitedResInst := fun _ _ ↦ by dsimp [unlimitedResInst]; norm_num
  have htau1 : tau 1 1 = 2 := by rw [tau_one]; norm_num
  have htau2 : tau 1 2 = 4 := by rw [tau_def]; norm_num
  have htau3 : tau 1 3 = 8 := by rw [tau_def]; norm_num
  have hTI : aggHorizon 1 unlimitedResInst.horizon = 2 :=
    aggHorizon_eq_of_bounds zero_lt_one (by decide)
      (by dsimp [unlimitedResInst]; rw [htau1]; norm_num)
      (by dsimp [unlimitedResInst]; rw [htau2]; norm_num)
  have hidx2 : ∀ j : Fin 2, intervalIdx 1 ((unlimitedResInst.procTime j : ℕ) : ℝ) = 1 := fun _ ↦ by
    dsimp [unlimitedResInst]; rw [← htau1, intervalIdx_tau zero_lt_one]
  have hΔ : longestPathDuration unlimitedResInst.prec unlimitedResInst_isAcyclic
      unlimitedResInst.procTime 1 0 = 2 := by
    obtain ⟨m, ⟨_, rfl⟩, -, heq⟩ := exists_adj_longestPathDuration_eq_add
      unlimitedResInst_isAcyclic unlimitedResInst.procTime (TransGen.single ⟨rfl, rfl⟩)
    rw [longestPathDuration_self, Nat.add_zero] at heq; exact heq
  have hsched0 : IsScheduleFeasible unlimitedResInst 3
      (fun j ↦ if j = 0 then WithBot.some 2 else ⊥) := by
    rw [isScheduleFeasible_iff]
    refine ⟨fun j t h ↦ by
        fin_cases j
        · change (if (0 : Fin 2) = 0 then WithBot.some 2 else ⊥) = ↑t at h
          simp only [↓reduceIte] at h; obtain rfl := WithBot.coe_inj.mp h
          dsimp [unlimitedResInst]; exact ⟨le_rfl, by decide, by decide⟩
        · change (if (1 : Fin 2) = 0 then WithBot.some 2 else ⊥) = ↑t at h
          simp at h,
      fun j k t h hjk ↦ by exfalso; obtain ⟨rfl, rfl⟩ := hjk; simp at h,
      fun t ht k ↦ by
        rw [Fin.sum_univ_two, Subsingleton.elim k 0]
        dsimp only [unlimitedResInst]
        simp only [zero_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        norm_num⟩
  have horig_val : origOptValue unlimitedResInst = 5 / 2 := by
    have hx := (scheduleEquivOrigFeasibleAt unlimitedResInst 3 ⟨_, hsched0⟩).2
    have hnpv : origNPVAt unlimitedResInst 3
        (scheduleToBin fun j ↦ if j = 0 then WithBot.some 2 else ⊥) = 5 / 2 := by
      rw [origNPVAt_scheduleToBin_of_feasible hsched0, scheduleNPV_def, Fin.sum_univ_two]
      norm_num [unlimitedResInst]
    refine le_antisymm ?_ (hnpv ▸ origNPVAt_le_origOptValueAt hx)
    obtain ⟨y, hy⟩ := exists_isOrigOptimalAt unlimitedResInst 3 hhR
    change origOptValueAt unlimitedResInst 3 ≤ 5 / 2
    rw [← hy.origNPVAt_eq_origOptValueAt, ← scheduleNPV_binToSchedule hy.1]
    have hC := isScheduleFeasible_binToSchedule_of_isOrigFeasibleAt hy.1
    rw [scheduleNPV_def, Fin.sum_univ_two]
    cases hC1 : binToSchedule 3 y 1 with
    | bot =>
      cases hC0 : binToSchedule 3 y 0 with
      | bot => norm_num
      | coe t0 =>
        have ht0 := (hC.bounds hC0).1; dsimp [unlimitedResInst] at ht0
        have hpow : (4 : ℝ) ≤ (1 + 1 : ℝ) ^ t0 :=
          (by norm_num : (4 : ℝ) = (1 + 1 : ℝ) ^ 2).symm ▸
            pow_le_pow_right₀ (by norm_num) ht0
        dsimp only [unlimitedResInst]
        rw [add_zero]; exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow).trans_eq
          (by norm_num)
    | coe t1 =>
      exfalso; obtain ⟨t0, hC0, hprec⟩ := hC.prec_le hC1 ⟨rfl, rfl⟩
      have ht0 := (hC.bounds hC0).1; have ht1 := (hC.bounds hC1).2.2
      dsimp [unlimitedResInst] at ht0 hprec ht1; omega
  let Xstar : Fin 2 → ℕ → ℝ := fun j s ↦
    if (j = 0 ∧ s = 1) ∨ (j = 1 ∧ s = 2) then 1 else 0
  have hXfeas : IsAggFeasible unlimitedResInst unlimitedResInst_isAcyclic 1 Xstar := by
    rw [isAggFeasible_iff]
    refine ⟨fun j s ↦ Optimization.isBinary_ite _,
      fun j s hs ↦ by rw [hTI] at hs; simp only [Xstar]; split_ifs with h <;> first | omega | rfl,
      fun j s hs ↦ by rw [hidx2] at hs; simp only [Xstar]; split_ifs with h <;> first | omega | rfl,
      fun j ↦ by rw [hTI, show Finset.Icc 0 2 = {0, 1, 2} by decide]
                 fin_cases j <;> norm_num [Xstar],
      fun j k hjk t ht ↦ ?_, fun t _ k ↦ by
        rw [Fin.sum_univ_two]; simp only [unlimitedResInst, zero_mul, Finset.sum_const_zero,
          add_zero]
        exact Finset.sum_nonneg fun _ _ ↦ zero_le_one⟩
    have hj1 : j = 1 ∧ k = 0 := by
      induction hjk with
      | single h => exact h
      | @tail _ _ _ hbc ih => exfalso; obtain ⟨rfl, rfl⟩ := ih; cases hbc.1
    obtain ⟨rfl, rfl⟩ := hj1; rw [hTI, Finset.mem_Icc] at ht
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
    · rw [Finset.Icc_self, Finset.sum_singleton, show Xstar 1 0 = 0 by norm_num [Xstar]]
      exact aggPrecBound_nonneg fun _ _ ↦ (Optimization.isBinary_ite _).nonneg
    · rw [show Finset.Icc 0 1 = {0, 1} by decide]; norm_num [Xstar]
      exact aggPrecBound_nonneg fun _ _ ↦ (Optimization.isBinary_ite _).nonneg
    · rw [show Finset.Icc 0 2 = {0, 1, 2} by decide, hΔ,
        aggPrecBound_of_one_le (by rw [htau2]; norm_num),
        show tau 1 2 - ((2 : ℕ) : ℝ) = 2 by rw [htau2]; norm_num,
        show intervalIdx 1 (2 : ℝ) = 1 by rw [← htau1, intervalIdx_tau zero_lt_one],
        show Finset.Icc 0 1 = {0, 1} by decide]
      norm_num [Xstar]
  have hXstar_val : aggNPV unlimitedResInst 1 Xstar = 30 := by
    rw [aggNPV_def, hTI, Fin.sum_univ_two, show Finset.Icc 0 2 = {0, 1, 2} by decide]
    norm_num [Xstar, unlimitedResInst, intervalStart_zero, intervalStart_succ, tau_zero, htau1]
  refine ⟨hhp, hhq, hhR, unlimitedResInst_isAcyclic, fun _ _ ↦ rfl,
    fun _ ↦ by dsimp [unlimitedResInst]; decide, horig_val, fun X hX σ hσ ↦ ?_⟩
  have hge : 30 ≤ aggNPV unlimitedResInst 1 X := hXstar_val ▸ hX.2 Xstar hXfeas
  have h1_sched : ∃ s ∈ Finset.Icc 0 (aggHorizon 1 unlimitedResInst.horizon), X 1 s = 1 := by
    by_contra hno
    have hX10 : ∀ s ∈ Finset.Icc 0 2, X 1 s = 0 := fun s hs ↦
      (hX.1.binary 1 s).eq_zero_of_ne_one fun h1 ↦ hno ⟨s, hTI.symm ▸ hs, h1⟩
    have hr0 : 0 < unlimitedResInst.revenue 0 := by dsimp [unlimitedResInst]; norm_num
    have hr1 : 0 < unlimitedResInst.revenue 1 := by dsimp [unlimitedResInst]; norm_num
    rw [aggNPV_def, hTI, Fin.sum_univ_two] at hge
    simp only [hr0, hr1, ite_true] at hge
    have h0_le : ∑ s ∈ Finset.Icc 0 2, (unlimitedResInst.revenue 0 /
        (1 + unlimitedResInst.discountRate) ^ intervalStart 1 s) * X 0 s ≤ 5 := by
      have hterm : ∀ s ∈ Finset.Icc 0 2, (unlimitedResInst.revenue 0 /
          (1 + unlimitedResInst.discountRate) ^ intervalStart 1 s) * X 0 s ≤ 5 * X 0 s :=
        fun s _ ↦ mul_le_mul_of_nonneg_right (by
          have hp : (2 : ℝ) ≤ (1 + 1 : ℝ) ^ intervalStart 1 s :=
            (by norm_num : (2 : ℝ) = (1 + 1 : ℝ) ^ (1 : ℝ)).symm ▸
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (one_le_intervalStart zero_le_one s)
          dsimp [unlimitedResInst]
          exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp).trans_eq (by norm_num))
          (hX.1.nonneg 0 s)
      have hsum_0 := hX.1.sum_le_one 0
      rw [hTI] at hsum_0
      exact (Finset.sum_le_sum hterm).trans ((Finset.mul_sum _ _ _).symm.trans_le
        ((mul_le_mul_of_nonneg_left hsum_0 (by norm_num)).trans_eq (mul_one _)))
    have h1_0 : ∑ s ∈ Finset.Icc 0 2, (unlimitedResInst.revenue 1 /
        (1 + unlimitedResInst.discountRate) ^ intervalStart 1 s) * X 1 s = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by rw [hX10 s hs, mul_zero]
    rw [h1_0, add_zero] at hge; linarith
  have hspec := algSort_spec zero_lt_one hhq hhR hX.1 hσ
  obtain ⟨s, hs, hX1s⟩ := h1_sched
  obtain ⟨t₁, hC1, -, -⟩ := hspec.2.2.1 1 s hs hX1s
  obtain ⟨t₀, hC0, hprec⟩ := hspec.2.2.2.1 1 0 t₁ hC1 ⟨rfl, rfl⟩
  have ht₀ := (hspec.2.1 0 t₀ hC0).1
  dsimp [unlimitedResInst] at ht₀ hprec
  exact ⟨t₁, hC1, by dsimp [unlimitedResInst]; omega,
    fun hC ↦ by have hb := (hC.bounds hC1).2.2; dsimp [unlimitedResInst] at hb; omega⟩

/-- Line 343's substitution `τ_{T_I} = T` fails strictly whenever `r > 0` and `τ_{T_I} > T`,
exemplified at `T = 3, ε = 1` where `aggHorizon 1 3 = 2` and `tau 1 2 = 4 > 3`. -/
theorem not_gamma_agg_eq_paper_gamma {r : ℝ} (hr : 0 < r) :
    (1 + r) ^ (-(tau 1 (aggHorizon 1 3) * (2 * 1 / (1 + 1)))) < gammaPaper r 3 1 := by
  have htau1 : tau 1 1 = 2 := by rw [tau_one]; norm_num
  have htau2 : tau 1 2 = 4 := by rw [tau_def]; norm_num
  have hTI : aggHorizon 1 3 = 2 := aggHorizon_eq_of_bounds zero_lt_one (by decide)
    (by rw [show 2 - 1 = 1 from rfl, htau1]; norm_num) (by rw [htau2]; norm_num)
  rw [gammaPaper_def, hTI, htau2]
  exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)

end LiteralTheoremOneCounterexamples

end Papers.arxiv_2209_02029
