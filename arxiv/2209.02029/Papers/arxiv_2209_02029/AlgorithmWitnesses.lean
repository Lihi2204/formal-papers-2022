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
# Numerical Evaluations, Literal Algorithm 1 Counterexamples, and Remark Witness

Concrete numerical evaluations, literal Algorithm 1 counterexamples, and the
concrete Section 4 negative-revenue witness for Carrasco, Fuentes, and Moreno
(`main_arXiv.tex`, `arXiv:2209.02029`, lines 104, 280–297,
347–367, 395, 450, and 512):

1. **Numerical `gammaPaper`, rate conversions, and interval counts**: two-year and five-year
   `gammaPaper` lower bounds (Section 1.2, line 104; Section 4, line 367), PSPLib weekly-to-annual
   and underground mining daily-to-annual rate conversions (Sections 5.2–5.3, lines 395 and 450),
   and `\epsilon = 0.1` geometric interval counts `aggHorizon (1/10) 49 = 41`,
   `aggHorizon (1/10) 50 = 42`, and `aggHorizon (1/10) 1800 = 79` (Section 5.3, line 512).
2. **Literal Algorithm 1 counterexamples (Section 4, lines 287–293)**:
   `not_algSort_literal_init_ge_procTime`, `not_algSort_literal_window_length`, and
   `not_cumResource_prefix_only_sufficient`.
3. **Negative-revenue witness (Section 4 Remark, lines 347–354)**: `negRevWitnessInst` and
   `negRevWitness_inapprox`.

## Main declarations

- `Papers.arxiv_2209_02029.gammaPaper_two_years_ten_pct`,
  `Papers.arxiv_2209_02029.gammaPaper_five_years_five_pct`,
  `Papers.arxiv_2209_02029.psplib_weekly_annual_rate`,
  `Papers.arxiv_2209_02029.mining_daily_annual_rate`,
  `Papers.arxiv_2209_02029.mining_interval_counts`.
- `Papers.arxiv_2209_02029.litInitInst`,
  `Papers.arxiv_2209_02029.not_algSort_literal_init_ge_procTime`,
  `Papers.arxiv_2209_02029.litWinInst`,
  `Papers.arxiv_2209_02029.not_algSort_literal_window_length`,
  `Papers.arxiv_2209_02029.prefixOnlyInst`,
  `Papers.arxiv_2209_02029.not_cumResource_prefix_only_sufficient`.
- `Papers.arxiv_2209_02029.negRevWitnessInst`,
  `Papers.arxiv_2209_02029.negRevWitness_inapprox`.

## Source correspondence

- `main_arXiv.tex` (`arXiv:2209.02029`):
  - Section 1.2 (line 104), Section 4 (lines 357–367), Section 5.2 (line 395), and Section 5.3
    (lines 450, 512): numerical bounds, rate conversions, and interval counts.
  - Section 4 (`\label{alg:sort}`, lines 280–297; Remark, lines 347–354): literal Algorithm 1
    counterexamples and concrete negative-revenue witness.

## Formalization Notes

- Compiling counterexamples for Section 4 Algorithm 1 (`\label{alg:sort}`, lines 287–293) and
  verification of Section 5.3 (line 512: `aggHorizon (1/10) 49 = 41` vs
  `aggHorizon (1/10) 50 = 42`); see `Papers/arxiv_2209_02029/README.md` (`## Formalization Notes`).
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

private lemma nat_ceil_eq (n : ℕ) {x : ℝ} (h1 : ((n - 1 : ℕ) : ℝ) < x) (h2 : x ≤ (n : ℝ)) :
    Nat.ceil x = n := by
  refine le_antisymm (Nat.ceil_le.mpr h2) ?_; by_contra hlt
  linarith [Nat.le_ceil x, (Nat.cast_le.mpr (by omega) : (Nat.ceil x : ℝ) ≤ ((n - 1 : ℕ) : ℝ))]

private lemma schedTerm_some {J K : Type*} (inst : ProjectInstance J K) (j : J)
    (t u : ℕ) (k : K) : schedTerm inst j (WithBot.some t) u k =
      inst.demand j k * ((Finset.Icc (t + 1 - inst.procTime j) t ∩ Finset.Icc 1 u).card : ℝ) :=
  schedTerm_coe inst j t u k

/-! ### 1. Numerical `gammaPaper`, Rate Conversions, and Mining Interval Counts -/

section NumericalWitnesses

/-- Two-year `gammaPaper` at 10% annual discount and `ε = 1` equals `100 / 121 > 4 / 5 > 3 / 4`
(Section 1.2, line 104; Section 4, line 367). -/
theorem gammaPaper_two_years_ten_pct :
    gammaPaper (1 / 10) 2 1 = 100 / 121 ∧
      (4 / 5 : ℝ) < gammaPaper (1 / 10) 2 1 ∧ (3 / 4 : ℝ) < gammaPaper (1 / 10) 2 1 := by
  have hexp : -(2 : ℝ) * (2 * 1 / (1 + 1)) = ((-2 : ℤ) : ℝ) := by norm_num
  have hval : gammaPaper (1 / 10) 2 1 = 100 / 121 := by
    rw [gammaPaper_def, Nat.cast_ofNat, hexp, Real.rpow_intCast]; norm_num
  exact ⟨hval, by linarith, by linarith⟩

/-- Five-year `gammaPaper` at 5% annual discount and `ε = 1` exceeds `7 / 10` (Section 4,
line 367). -/
theorem gammaPaper_five_years_five_pct :
    gammaPaper (1 / 20) 5 1 = 3200000 / 4084101 ∧ (7 / 10 : ℝ) < gammaPaper (1 / 20) 5 1 := by
  have hexp : -(5 : ℝ) * (2 * 1 / (1 + 1)) = ((-5 : ℤ) : ℝ) := by norm_num
  have hval : gammaPaper (1 / 20) 5 1 = 3200000 / 4084101 := by
    rw [gammaPaper_def, Nat.cast_ofNat, hexp, Real.rpow_intCast]; norm_num
  exact ⟨hval, by linarith⟩

/-- PSPLib weekly-to-annual rate conversion (Section 5.2, line 395): `(1 + 0.001)^52 ∈ (1.053,
1.055)`. -/
theorem psplib_weekly_annual_rate :
    (1053 / 1000 : ℝ) < (1 + 1 / 1000 : ℝ) ^ 52 ∧ (1 + 1 / 1000 : ℝ) ^ 52 < 1055 / 1000 := by
  constructor <;> norm_num

/-- Underground mining daily-to-annual rate conversion (Section 5.3, line 450):
`(1 + 0.0002)^365 = ((1 + 0.0002)^5)^73 ∈ (1.075, 1.076)`. -/
theorem mining_daily_annual_rate :
    (1075 / 1000 : ℝ) < ((1 + 1 / 5000 : ℝ) ^ 5) ^ 73 ∧
    ((1 + 1 / 5000 : ℝ) ^ 5) ^ 73 < 1076 / 1000 ∧
    (1 + 1 / 5000 : ℝ) ^ 365 = ((1 + 1 / 5000 : ℝ) ^ 5) ^ 73 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [← pow_mul]

/-- Underground mining interval counts at `ε = 1 / 10` (Section 5.3, line 512):
`aggHorizon (1/10) 49 = 41`, `aggHorizon (1/10) 50 = 42`, and `aggHorizon (1/10) 1800 = 79`. -/
theorem mining_interval_counts :
    aggHorizon (1 / 10) 49 = 41 ∧ aggHorizon (1 / 10) 50 = 42 ∧
      aggHorizon (1 / 10) 1800 = 79 := by
  have hε : (0 : ℝ) < 1 / 10 := by norm_num
  have h40 : tau (1 / 10) 40 < 49 := by rw [tau_def]; norm_num
  have h41_gt : (49 : ℝ) ≤ tau (1 / 10) 41 := by rw [tau_def]; norm_num
  have h41_lt : tau (1 / 10) 41 < 50 := by rw [tau_def]; norm_num
  have h42 : (50 : ℝ) ≤ tau (1 / 10) 42 := by rw [tau_def]; norm_num
  have h78 : tau (1 / 10) 78 < 1800 := by rw [tau_def]; norm_num
  have h79 : (1800 : ℝ) ≤ tau (1 / 10) 79 := by rw [tau_def]; norm_num
  exact ⟨aggHorizon_eq_of_bounds hε (by decide) h40 (by exact_mod_cast h41_gt),
    aggHorizon_eq_of_bounds hε (by decide) h41_lt (by exact_mod_cast h42),
    aggHorizon_eq_of_bounds hε (by decide) h78 (by exact_mod_cast h79)⟩

end NumericalWitnesses

/-! ### 2. Literal Algorithm 1 Counterexamples (Section 4) -/

section LiteralAlgorithmCounterexamples

private lemma topOrder_fin1_bot :
    IsTopologicalOrder (⊥ : Digraph (Fin 1)) Finset.univ [(0 : Fin 1)] := by
  rw [isTopologicalOrder_iff]
  exact ⟨List.nodup_singleton 0, fun x ↦ ⟨fun _ ↦ Finset.mem_univ x,
    fun _ ↦ by rw [Subsingleton.elim x 0]; exact List.mem_singleton.mpr rfl⟩,
    fun _ _ _ _ hadj ↦ False.elim hadj⟩

/-- Single-job instance (`T = 4, p_0 = 4, q = 0, avail = 1, f = 10`) demonstrating that literal
line 289 (`max{⌊τ_{s-1}⌋ + 1, ...}` without `p_j`) violates `p_j ≤ C_j`. -/
def litInitInst : ProjectInstance (Fin 1) (Fin 1) :=
  ⟨4, fun _ ↦ 10, fun _ ↦ 4, fun _ _ ↦ 0, fun _ _ ↦ 1, ⊥, 1⟩

lemma litInitInst_isAcyclic : litInitInst.prec.IsAcyclic := Digraph.isAcyclic_bot

/-- Optimal aggregated solution `X_{0,2} = 1` for `litInitInst` at `ε = 1`. -/
def litInitX (_ : Fin 1) (s : ℕ) : ℝ := if s = 2 then 1 else 0

/-- Literal line 289 initializes `t = ⌊τ_1⌋ + 1 = 3 < 4 = p_0`, producing an infeasible schedule on
`litInitInst`, whereas repaired `algSort` returns `C 0 = 4`, which is `IsScheduleFeasible`. -/
theorem not_algSort_literal_init_ge_procTime :
    HasPosProcTime litInitInst ∧ HasNonnegDemand litInitInst ∧ HasNonnegAvail litInitInst ∧
    litInitInst.prec.IsAcyclic ∧
    IsAggOptimal litInitInst litInitInst_isAcyclic 1 litInitX ∧
    let t_lit := Nat.floor (tau 1 (2 - 1)) + 1
    t_lit = 3 ∧ t_lit < litInitInst.procTime 0 ∧
    HasCumResourcesFor litInitInst (fun _ ↦ ⊥) 0 t_lit ∧
    ¬ IsScheduleFeasible litInitInst litInitInst.horizon (fun _ ↦ (↑t_lit : WithBot ℕ)) ∧
    algSort litInitInst 1 litInitX [0] = (fun _ ↦ ((4 : ℕ) : WithBot ℕ)) ∧
    IsScheduleFeasible litInitInst litInitInst.horizon (algSort litInitInst 1 litInitX [0]) := by
  have hhp : HasPosProcTime litInitInst := fun _ ↦ by dsimp [litInitInst]; decide
  have hhq : HasNonnegDemand litInitInst := fun _ _ ↦ by dsimp [litInitInst]; norm_num
  have hhR : HasNonnegAvail litInitInst := fun _ _ ↦ by dsimp [litInitInst]; norm_num
  have htau1 : tau 1 1 = 2 := by rw [tau_one]; norm_num
  have htau2 : tau 1 2 = 4 := by rw [tau_def]; norm_num
  have hTI : aggHorizon 1 litInitInst.horizon = 2 := by
    dsimp [litInitInst]; rw [aggHorizon_def, Nat.cast_ofNat, ← htau2, intervalIdx_tau zero_lt_one]
  have hidx4 : intervalIdx 1 ((litInitInst.procTime 0 : ℕ) : ℝ) = 2 := by
    dsimp [litInitInst]; rw [← htau2, intervalIdx_tau zero_lt_one]
  have hXfeas : IsAggFeasible litInitInst litInitInst_isAcyclic 1 litInitX := by
    rw [isAggFeasible_iff]
    refine ⟨fun _ s ↦ Optimization.isBinary_ite (s = 2),
      fun _ s hs ↦ by rw [hTI] at hs; simp [litInitX, show s ≠ 2 by omega],
      fun j s hs ↦ by rw [Subsingleton.elim j 0, hidx4] at hs; simp [litInitX, show s ≠ 2 by omega],
      fun _ ↦ by rw [hTI, show Finset.Icc 0 2 = {0, 1, 2} by decide]; norm_num [litInitX],
      fun _ _ hjk ↦ False.elim (not_transGen_bot hjk),
      fun s _ _ ↦ by
        rw [Fintype.sum_unique]; refine (le_of_eq (Finset.sum_eq_zero fun u _ ↦ ?_)).trans
          (hhR.sum_avail_nonneg _ _)
        dsimp [litInitInst]; ring⟩
  have hXopt : IsAggOptimal litInitInst litInitInst_isAcyclic 1 litInitX := by
    refine ⟨hXfeas, fun Y hY ↦ ?_⟩
    have hY0 : Y 0 0 = 0 := hY.eq_zero_of_lt_intervalIdx 0 (by rw [hidx4]; decide)
    have hY1 : Y 0 1 = 0 := hY.eq_zero_of_lt_intervalIdx 0 (by rw [hidx4]; decide)
    have hY2_le : Y 0 2 ≤ 1 := hY.le_one 0 2
    have hrev0 : 0 < litInitInst.revenue 0 := by dsimp [litInitInst]; norm_num
    rw [aggNPV_def, aggNPV_def, Fin.sum_univ_one, Fin.sum_univ_one, hTI,
      show Finset.Icc 0 2 = {0, 1, 2} by decide]
    simp only [hrev0, ite_true]
    simp_rw [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    rw [hY0, hY1]
    norm_num [litInitInst, litInitX]
    exact mul_le_of_le_one_right (div_nonneg (by norm_num) (Real.rpow_pos_of_pos
      (by norm_num) _).le) hY2_le
  have ht_lit : Nat.floor (tau 1 1) + 1 = 3 := by
    rw [htau1]; norm_num
  have hcum3 : HasCumResourcesFor litInitInst (fun _ ↦ ⊥) 0 3 := fun u _ k ↦ by
    simp only [cumResourceUsage_bot, schedTerm_bot, sub_zero, schedTerm_coe,
      show litInitInst.demand 0 k = 0 from rfl, zero_mul, add_zero, cumResourceAvail_def]
    exact hhR.sum_avail_nonneg u k
  have hnot_feas : ¬ IsScheduleFeasible litInitInst litInitInst.horizon
      (fun _ ↦ ((3 : ℕ) : WithBot ℕ)) := fun hC ↦ by
    have h4 := (hC.bounds (j := 0) (t := 3) rfl).1
    dsimp [litInitInst] at h4; omega
  have horder : algJobOrder (aggHorizon 1 litInitInst.horizon) litInitX [0] = [(0, 2)] := by
    classical
    rw [algJobOrder_def, hTI, show List.range (2 + 1) = [0, 1, 2] by decide]; simp [litInitX]
  have hest : algEarliestStartTime litInitInst 1 (fun _ ↦ ⊥) 0 2 = 4 := by
    refine le_antisymm ?_ (procTime_le_algEarliestStartTime litInitInst 1 _ 0 2)
    rw [algEarliestStartTime_def]
    refine max_le (max_le (by rw [intervalFirstPeriod_succ, htau1]; norm_num) le_rfl)
      (Finset.sup_le fun k _ ↦ ?_)
    split_ifs <;> exact Nat.zero_le _
  have hres4 : HasCumResourcesFor litInitInst (fun _ ↦ ⊥) 0 4 := fun u _ k ↦ by
    simp only [cumResourceUsage_bot, schedTerm_bot, sub_zero, schedTerm_coe,
      show litInitInst.demand 0 k = 0 from rfl, zero_mul, add_zero, cumResourceAvail_def]
    exact hhR.sum_avail_nonneg u k
  have halg_eq : algSort litInitInst 1 litInitX [0] = fun _ ↦ ((4 : ℕ) : WithBot ℕ) := by
    rw [algSort_def, horder]; dsimp only [List.foldl]
    rw [algStep_eq_update_of_earliest hest hres4]
    ext j; rw [Subsingleton.elim j 0, Function.update_self]
  have halg_feas : IsScheduleFeasible litInitInst litInitInst.horizon
      (algSort litInitInst 1 litInitX [0]) :=
    isScheduleFeasible_algSort_of_le zero_lt_one hhq hhR hXfeas topOrder_fin1_bot fun _ t h ↦ by
      rw [halg_eq] at h; obtain rfl := WithBot.coe_inj.mp h; exact le_rfl
  dsimp only; rw [show 2 - 1 = 1 from rfl, ht_lit]
  exact ⟨hhp, hhq, hhR, litInitInst_isAcyclic, hXopt, rfl, by dsimp [litInitInst]; decide,
    hcum3, hnot_feas, halg_eq, halg_feas⟩

/-- Single-job instance (`T = 2, p_0 = 1, q = 1`, `avail 1 0 = 1`, `avail _ 0 = 0` else) showing
that literal line 290's `(p_j + 1)`-period window `[t - p_j, t]` rejects every `t ≥ 2`. -/
def litWinInst : ProjectInstance (Fin 1) (Fin 1) :=
  ⟨2, fun _ ↦ 10, fun _ ↦ 1, fun _ _ ↦ 1, fun t _ ↦ if t = 1 then 1 else 0, ⊥, 1⟩

lemma litWinInst_isAcyclic : litWinInst.prec.IsAcyclic := Digraph.isAcyclic_bot

/-- Interval-1 assignment `X_{0,1} = 1` for `litWinInst` at `ε = 1`. -/
def litWinX (_ : Fin 1) (s : ℕ) : ℝ := if s = 1 then 1 else 0

/-- `litWinX` is `IsAggFeasible` and repaired `algSort` produces `C 0 = 2` (`IsScheduleFeasible`),
whereas literal line 290's `[t - p_j, t]` window demands `2 > 1 = cumResourceAvail litWinInst t 0`
at every `t ≥ 2`. -/
theorem not_algSort_literal_window_length :
    HasPosProcTime litWinInst ∧ HasNonnegDemand litWinInst ∧ HasNonnegAvail litWinInst ∧
    litWinInst.prec.IsAcyclic ∧
    IsAggFeasible litWinInst litWinInst_isAcyclic 1 litWinX ∧
    algSort litWinInst 1 litWinX [0] = (fun _ ↦ ((2 : ℕ) : WithBot ℕ)) ∧
    IsScheduleFeasible litWinInst litWinInst.horizon (algSort litWinInst 1 litWinX [0]) ∧
    ∀ t : ℕ, 2 ≤ t →
      cumResourceAvail litWinInst t 0 <
        litWinInst.demand 0 0 * ((Finset.Icc (t - litWinInst.procTime 0) t ∩
          Finset.Icc 1 t).card : ℝ) := by
  have hhp : HasPosProcTime litWinInst := fun _ ↦ by dsimp [litWinInst]; decide
  have hhq : HasNonnegDemand litWinInst := fun _ _ ↦ by dsimp [litWinInst]; norm_num
  have hhR : HasNonnegAvail litWinInst := fun t _ ↦ by
    dsimp [litWinInst]; split_ifs <;> norm_num
  have htau1 : tau 1 1 = 2 := by rw [tau_one]; norm_num
  have htau2 : tau 1 2 = 4 := by rw [tau_def]; norm_num
  have hTI : aggHorizon 1 litWinInst.horizon = 1 := by
    dsimp [litWinInst]; rw [aggHorizon_def, Nat.cast_ofNat, ← htau1, intervalIdx_tau zero_lt_one]
  have hidx1 : intervalIdx 1 ((litWinInst.procTime 0 : ℕ) : ℝ) = 0 :=
    (intervalIdx_eq_zero_iff zero_lt_one).mpr (by dsimp [litWinInst]; norm_num)
  have hcum_all : ∀ u : ℕ, 1 ≤ u → cumResourceAvail litWinInst u 0 = 1 := fun u hu ↦ by
    rw [cumResourceAvail_def, Finset.sum_eq_single (1 : ℕ)
      (fun v _ hne ↦ by simp [litWinInst, hne])
      (fun hn ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, hu⟩) hn)]
    simp [litWinInst]
  have hXfeas : IsAggFeasible litWinInst litWinInst_isAcyclic 1 litWinX := by
    rw [isAggFeasible_iff]
    refine ⟨fun _ s ↦ Optimization.isBinary_ite (s = 1),
      fun _ s hs ↦ by rw [hTI] at hs; simp [litWinX, show s ≠ 1 by omega],
      fun j s hs ↦ by rw [Subsingleton.elim j 0, hidx1] at hs; exact absurd hs (Nat.not_lt_zero s),
      fun _ ↦ by rw [hTI, show Finset.Icc 0 1 = {0, 1} by decide]; norm_num [litWinX],
      fun _ _ hjk ↦ False.elim (not_transGen_bot hjk), fun t ht k ↦ ?_⟩
    rw [hTI, Finset.mem_Icc] at ht; rw [Fin.sum_univ_one, Subsingleton.elim k 0]
    dsimp only [litWinInst]
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · have hi : intervalIdx 1 (1 + (1 : ℝ)) = 1 := by
        rw [show (1 + 1 : ℝ) = tau 1 1 by rw [htau1]; norm_num, intervalIdx_tau zero_lt_one]
      rw [tau_zero, Nat.cast_one, hi, show 1 - 1 = 0 from rfl, Finset.Icc_self,
        Finset.sum_singleton, nat_ceil_eq 1 (by norm_num) (by norm_num), Finset.Icc_self,
        Finset.sum_singleton]
      norm_num [litWinX]
    · have hi : intervalIdx 1 (tau 1 1 + (1 : ℝ)) = 2 := intervalIdx_eq_of_bounds zero_lt_one 2
        (by decide) (by rw [htau1]; norm_num) (by rw [htau1, htau2]; norm_num)
      rw [Nat.cast_one, hi, show 2 - 1 = 1 from rfl, show Finset.Icc 0 1 = {0, 1} by decide,
        Finset.sum_pair (by decide), nat_ceil_eq 2 (by rw [htau1]; norm_num)
          (by rw [htau1]; norm_num), show Finset.Icc 1 2 = {1, 2} by decide,
        Finset.sum_pair (by decide)]
      norm_num [litWinX, htau1]
  have horder : algJobOrder (aggHorizon 1 litWinInst.horizon) litWinX [0] = [(0, 1)] := by
    classical
    rw [algJobOrder_def, hTI, show List.range (1 + 1) = [0, 1] by decide]; simp [litWinX]
  have hest : algEarliestStartTime litWinInst 1 (fun _ ↦ ⊥) 0 1 = 2 := by
    refine le_antisymm ?_ (by
      have := intervalFirstPeriod_le_algEarliestStartTime litWinInst 1 (fun _ ↦ ⊥) 0 1
      rwa [intervalFirstPeriod_succ, tau_zero, Nat.floor_one] at this)
    rw [algEarliestStartTime_def]
    refine max_le (max_le (by rw [intervalFirstPeriod_succ, tau_zero]; norm_num)
      (by dsimp [litWinInst]; decide)) (Finset.sup_le fun k _ ↦ ?_)
    split_ifs <;> exact Nat.zero_le _
  have hres2 : HasCumResourcesFor litWinInst (fun _ ↦ ⊥) 0 2 := fun u hu k ↦ by
    rw [Subsingleton.elim k 0, cumResourceUsage_bot, schedTerm_bot, sub_zero, zero_add,
      schedTerm_coe, hcum_all u hu]
    dsimp [litWinInst]
    have hcard : (Finset.Icc 2 2 ∩ Finset.Icc 1 u).card ≤ 1 := card_Icc_inter_le_len 2 2 u
    rw [one_mul]; exact_mod_cast hcard
  have halg_eq : algSort litWinInst 1 litWinX [0] = fun _ ↦ ((2 : ℕ) : WithBot ℕ) := by
    rw [algSort_def, horder]; dsimp only [List.foldl]
    rw [algStep_eq_update_of_earliest hest hres2]
    ext j; rw [Subsingleton.elim j 0, Function.update_self]
  refine ⟨hhp, hhq, hhR, litWinInst_isAcyclic, hXfeas, halg_eq,
    isScheduleFeasible_algSort_of_le zero_lt_one hhq hhR hXfeas topOrder_fin1_bot (fun _ t h ↦ by
      rw [halg_eq] at h; obtain rfl := WithBot.coe_inj.mp h; exact le_rfl),
    fun t ht ↦ ?_⟩
  rw [hcum_all t (by omega)]
  have hinter : Finset.Icc (t - litWinInst.procTime 0) t ∩ Finset.Icc 1 t =
      Finset.Icc (t - 1) t := by
    ext v; simp only [Finset.mem_inter, Finset.mem_Icc]; dsimp [litWinInst]; omega
  rw [hinter, Nat.card_Icc, show t + 1 - (t - 1) = 2 by omega]
  dsimp [litWinInst]; norm_num

/-- Two-job, one-resource instance (`T = 3, p = (1, 1), q = (2, 1)`, `avail = (1, 0, 1)`) showing
that checking cumulative resources only on `[1, t]` is insufficient when earlier jobs occupy
later periods `u > t`. -/
def prefixOnlyInst : ProjectInstance (Fin 2) (Fin 1) :=
  ⟨3, fun j ↦ if j = 0 then 10 else 1, fun _ ↦ 1, fun j _ ↦ if j = 0 then 2 else 1,
    fun t _ ↦ if t = 1 ∨ t = 3 then 1 else 0, ⊥, 1⟩

/-- On the feasible partial schedule `C = (↑3, ⊥)` of `prefixOnlyInst`, placing job `1` at `t = 1`
satisfies cumulative resource availability on `[1, t]`, yet fails `HasCumResourcesFor` at `u = 3`
and makes `Function.update C 1 (↑1)` infeasible. -/
theorem not_cumResource_prefix_only_sufficient :
    HasPosProcTime prefixOnlyInst ∧ HasNonnegDemand prefixOnlyInst ∧
    HasNonnegAvail prefixOnlyInst ∧ prefixOnlyInst.prec.IsAcyclic ∧
    let C : Fin 2 → WithBot ℕ := fun j ↦ if j = 0 then WithBot.some 3 else ⊥
    IsScheduleFeasible prefixOnlyInst prefixOnlyInst.horizon C ∧
    (∀ u ∈ Finset.Icc 1 1, ∀ k : Fin 1,
      cumResourceUsage prefixOnlyInst (Function.update C 1 (WithBot.some 1)) u k ≤
        cumResourceAvail prefixOnlyInst u k) ∧
    ¬ HasCumResourcesFor prefixOnlyInst C 1 1 ∧
    ¬ IsScheduleFeasible prefixOnlyInst prefixOnlyInst.horizon
      (Function.update C 1 (WithBot.some 1)) := by
  have hhp : HasPosProcTime prefixOnlyInst := fun _ ↦ by dsimp [prefixOnlyInst]; decide
  have hhq : HasNonnegDemand prefixOnlyInst := fun j _ ↦ by
    dsimp [prefixOnlyInst]; split_ifs <;> norm_num
  have hhR : HasNonnegAvail prefixOnlyInst := fun t _ ↦ by
    dsimp [prefixOnlyInst]; split_ifs <;> norm_num
  have hav1 : cumResourceAvail prefixOnlyInst 1 0 = 1 := by
    rw [cumResourceAvail_def, Finset.Icc_self, Finset.sum_singleton]
    simp [prefixOnlyInst]
  have hav2 : cumResourceAvail prefixOnlyInst 2 0 = 1 := by
    rw [cumResourceAvail_def, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
    dsimp [prefixOnlyInst]; norm_num
  have hav3 : cumResourceAvail prefixOnlyInst 3 0 = 2 := by
    rw [cumResourceAvail_def, show Finset.Icc 1 3 = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    dsimp [prefixOnlyInst]; norm_num
  let C : Fin 2 → WithBot ℕ := fun j ↦ if j = 0 then WithBot.some 3 else ⊥
  have hC0 : C 0 = WithBot.some 3 := rfl
  have hC1 : C 1 = ⊥ := rfl
  have hCfeas : IsScheduleFeasible prefixOnlyInst prefixOnlyInst.horizon C := by
    rw [isScheduleFeasible_iff]
    refine ⟨fun j t h ↦ by
        fin_cases j
        · simp only [C] at h; obtain rfl := WithBot.coe_inj.mp h
          dsimp [prefixOnlyInst]; exact ⟨by decide, by decide, le_rfl⟩
        · simp [C] at h,
      fun _ _ _ _ hadj ↦ False.elim hadj, fun t ht k ↦ ?_⟩
    rw [Finset.mem_Icc] at ht; rw [Fin.sum_univ_two, Subsingleton.elim k 0, ← cumResourceAvail_def]
    dsimp only [prefixOnlyInst] at ht
    rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl
    · rw [hav1]; dsimp only [C, prefixOnlyInst]; norm_num
    · rw [hav2]; dsimp only [C, prefixOnlyInst]; norm_num
    · rw [hav3]; dsimp only [C, prefixOnlyInst]; norm_num
  have hpref : ∀ u ∈ Finset.Icc 1 1, ∀ k : Fin 1,
      cumResourceUsage prefixOnlyInst (Function.update C 1 (WithBot.some 1)) u k ≤
        cumResourceAvail prefixOnlyInst u k := fun u hu k ↦ by
    obtain rfl : u = 1 := by simp only [Finset.mem_Icc] at hu; omega
    rw [Subsingleton.elim k 0, cumResourceUsage_def, Fin.sum_univ_two, hav1,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.update_self, hC0,
      schedTerm_some, schedTerm_some]
    dsimp [prefixOnlyInst]; norm_num
  have hnot_cum : ¬ HasCumResourcesFor prefixOnlyInst C 1 1 := fun h ↦ by
    have h3 := h 3 (by decide) 0
    rw [cumResourceUsage_def, Fin.sum_univ_two, hav3, hC0, hC1,
      schedTerm_bot, schedTerm_some, schedTerm_coe, sub_zero] at h3
    dsimp [prefixOnlyInst] at h3; norm_num at h3
  have hnot_feas : ¬ IsScheduleFeasible prefixOnlyInst prefixOnlyInst.horizon
      (Function.update C 1 (WithBot.some 1)) := fun hC' ↦ by
    have h3 := hC'.resources_le (t := 3) (by dsimp [prefixOnlyInst]; decide) 0
    rw [Fin.sum_univ_two, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Function.update_self, hC0, ← cumResourceAvail_def, hav3] at h3
    dsimp only [prefixOnlyInst] at h3; norm_num at h3
  exact ⟨hhp, hhq, hhR, Digraph.isAcyclic_bot, hCfeas, hpref, hnot_cum, hnot_feas⟩

end LiteralAlgorithmCounterexamples

/-! ### 3. Section 4 Remark Negative-Revenue Witness (`negRevWitnessInst`) -/

section NegativeRevenueWitness

/-- Concrete two-job negative-revenue instance (`r = 1, f = (-1, 3/2), p = (3, 1), T = 4`)
from Section 4 Remark (lines 347–354). -/
noncomputable def negRevWitnessInst : ProjectInstance (Fin 2) (Fin 1) :=
  negRevTemplateInst 1 (3 / 2) 3

lemma negRevWitnessInst_isAcyclic : negRevWitnessInst.prec.IsAcyclic :=
  negRevTemplateInst_isAcyclic 1 (3 / 2) 3

/-- Concrete Section 4 Remark negative-revenue witness: `origOptValue = 0`, `0 < aggOptValue`,
and every optimal aggregated solution makes `algSort` produce a feasible schedule with
`scheduleNPV = -1 / 32 < 0` (while `aggNPV`, `aggAllStartNPV`, and `aggAllEndNPV` are all `> 0`).
-/
theorem negRevWitness_inapprox :
    HasPosProcTime negRevWitnessInst ∧ HasNonnegDemand negRevWitnessInst ∧
    HasNonnegAvail negRevWitnessInst ∧ origOptValue negRevWitnessInst = 0 ∧
    0 < aggOptValue negRevWitnessInst negRevWitnessInst_isAcyclic 1 ∧
    ∀ X : Fin 2 → ℕ → ℝ, IsAggOptimal negRevWitnessInst negRevWitnessInst_isAcyclic 1 X →
      0 < aggNPV negRevWitnessInst 1 X ∧ 0 < aggAllStartNPV negRevWitnessInst 1 X ∧
      0 < aggAllEndNPV negRevWitnessInst 1 X ∧
      ∀ σ : List (Fin 2), IsTopologicalOrder negRevWitnessInst.prec Finset.univ σ →
        IsScheduleFeasible negRevWitnessInst negRevWitnessInst.horizon
          (algSort negRevWitnessInst 1 X σ) ∧
        scheduleNPV negRevWitnessInst (algSort negRevWitnessInst 1 X σ) < 0 := by
  have h := @negRevTemplate_props 1 1 (3 / 2) zero_lt_one zero_lt_one (by norm_num)
    (by norm_num) 2 3 (by decide) (by rw [show 2 - 1 = 1 from rfl, tau_one]; norm_num)
    (by rw [tau_def]; norm_num)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

end NegativeRevenueWitness

end Papers.arxiv_2209_02029
