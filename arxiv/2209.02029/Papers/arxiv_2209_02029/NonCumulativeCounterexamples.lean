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

public import Papers.arxiv_2209_02029.AggregationExtensions
public import Papers.arxiv_2209_02029.NonCumulativeResources

/-!
# Non-Cumulative Resource Counterexamples and Inapproximability

Formalization of the Section 4 non-cumulative source discrepancies and inapproximability result from
Carrasco, Fuentes, and Moreno (`main_arXiv.tex`,
`arXiv:2209.02029`, lines 375–380):

1. **Literal aggregated inequality & counterexamples (line 376)**: `IsPaperAggRenewFeasible`,
   `paperRenewRhsInst`, `not_prop_ub_paper_renew_rhs_ceil`, `paperRenewLhsInst`, and
   `not_prop_ub_paper_renew_lhs_min`.
2. **Inapproximability (line 379)**: `IsOrigRenewFeasibleAt.eq_zero_of_avail_lt_demand`,
   `IsScheduleRenewFeasible.eq_bot_of_avail_lt_demand`, `noncumImpossInst`, `noncumImpossAggX`, and
   `no_approx_guarantee_noncumulative` (`origRenewOptValue = 0 < γ * aggRenewOptValue`).

## Main declarations

- `Papers.arxiv_2209_02029.IsPaperAggRenewFeasible`,
  `Papers.arxiv_2209_02029.paperRenewRhsInst`,
  `Papers.arxiv_2209_02029.not_prop_ub_paper_renew_rhs_ceil`,
  `Papers.arxiv_2209_02029.paperRenewLhsInst`,
  `Papers.arxiv_2209_02029.not_prop_ub_paper_renew_lhs_min`.
- `Papers.arxiv_2209_02029.IsOrigRenewFeasibleAt.eq_zero_of_avail_lt_demand`,
  `Papers.arxiv_2209_02029.IsScheduleRenewFeasible.eq_bot_of_avail_lt_demand`,
  `Papers.arxiv_2209_02029.noncumImpossInst`,
  `Papers.arxiv_2209_02029.noncumImpossAggX`,
  `Papers.arxiv_2209_02029.no_approx_guarantee_noncumulative`.

## Source correspondence

- `main_arXiv.tex` (`arXiv:2209.02029`), Section 4 (lines
  375–380): literal line 376 inequality and line 379 non-cumulative inapproximability example.

## Formalization Notes

- **Section 4, line 376 (right-hand range)**: Summing availabilities over
  `\lceil \tau_{t-1} \rceil + 1 \dots \lceil \tau_t \rceil` skips `\lfloor \tau_{t-1} \rfloor + 1`
  when `\tau_{t-1} \notin \mathbb{Z}` and includes `\lceil \tau_t \rceil \notin I_t` when
  `\tau_t \notin \mathbb{Z}`, refuting `\label{prop:UB}` (`not_prop_ub_paper_renew_rhs_ceil`).
- **Section 4, line 376 (left-hand `min`)**: `\min\{p_j - (\tau_u - \tau_t), \tau_t - \tau_{t-1}\}`
  can exceed `|I_t \cap \mathbb{N}|` (`not_prop_ub_paper_renew_lhs_min`).
-/

@[expose] public section

namespace Papers.arxiv_2209_02029

open Finset Relation

/-! ### 1. Literal Paper Aggregated Renewable Constraint & Counterexamples (Section 4, line 376) -/

section PaperAggRenew

private lemma nat_ceil_eq (n : ℕ) {x : ℝ} (h1 : ((n - 1 : ℕ) : ℝ) < x) (h2 : x ≤ (n : ℝ)) :
    Nat.ceil x = n := by
  refine le_antisymm (Nat.ceil_le.mpr h2) ?_; by_contra hlt
  linarith [Nat.le_ceil x, (Nat.cast_le.mpr (by omega) : (Nat.ceil x : ℝ) ≤ ((n - 1 : ℕ) : ℝ))]

private lemma nat_floor_eq (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (h1 : (n : ℝ) ≤ x)
    (h2 : x < ((n + 1 : ℕ) : ℝ)) : Nat.floor x = n :=
  le_antisymm (Nat.lt_succ_iff.mp ((Nat.floor_lt hx).mpr h2)) (Nat.le_floor h1)

private lemma not_transGen_bot {α : Type*} {a b : α} (h : TransGen (⊥ : Digraph α).Adj a b) :
    False := by
  induction h with | single hadj => exact hadj | tail _ hadj => exact hadj

private lemma paperAggMap_two_eq_one {ε : ℝ} (hε : 0 < ε) (h1 : tau ε 1 < 2) (h2 : 2 ≤ tau ε 2) :
    aggHorizon ε 2 = 2 ∧ paperAggMap 2 ε
      (scheduleToBin (fun (_ : Fin 1) ↦ ((2 : ℕ) : WithBot ℕ))) 0 2 = 1 := by
  let C : Fin 1 → WithBot ℕ := fun _ ↦ ((2 : ℕ) : WithBot ℕ)
  have hidx1 : intervalIdx ε (1 : ℝ) = 0 := (intervalIdx_eq_zero_iff hε).mpr le_rfl
  have hidx2 : intervalIdx ε (2 : ℝ) = 2 := le_antisymm ((intervalIdx_le_iff_le_tau hε).mpr h2)
    (Nat.succ_le_of_lt ((lt_intervalIdx_iff_tau_lt hε).mpr h1))
  have hfil : (Finset.Icc 1 2).filter (fun t : ℕ ↦ intervalIdx ε (t : ℝ) = 2) = {2} := by
    ext t; simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨ht, hi⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨by decide, hidx2⟩⟩
    rw [Finset.mem_Icc] at ht; rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
    · rw [Nat.cast_one, hidx1] at hi; exact absurd hi (by decide)
    · rfl
  refine ⟨hidx2, ?_⟩; rw [paperAggMap_def, show aggHorizon ε 2 = 2 from hidx2]
  split_ifs with hmem
  · rw [aggMap_def, hfil, Finset.sum_singleton, scheduleToBin_of_eq (C := C) (j := 0) (t := 2) rfl]
  · exact absurd (by decide : 2 ∈ Finset.Icc 1 2) hmem

/-- Literal aggregated renewable feasibility predicate from Section 4, line 376 over `1 .. T_I`.
-/
def IsPaperAggRenewFeasible {J K : Type*} [Fintype J] (inst : ProjectInstance J K)
    (hacyc : inst.prec.IsAcyclic) (ε : ℝ) (X : J → ℕ → ℝ) : Prop :=
  (∀ j t, Optimization.IsBinary (X j t)) ∧
  (∀ j t, t ∉ Finset.Icc 1 (aggHorizon ε inst.horizon) → X j t = 0) ∧
  (∀ j, ∀ t ∈ Finset.Icc 1 (aggHorizon ε inst.horizon),
    t < intervalIdx ε (inst.procTime j : ℝ) → X j t = 0) ∧
  (∀ j, ∑ t ∈ Finset.Icc 1 (aggHorizon ε inst.horizon), X j t ≤ 1) ∧
  (∀ j k, TransGen inst.prec.Adj j k → ∀ t ∈ Finset.Icc 1 (aggHorizon ε inst.horizon),
    ∑ u ∈ Finset.Icc 1 t, X j u ≤ ∑ u ∈ Finset.Icc 1
      (intervalIdx ε (tau ε t - longestPathDuration inst.prec hacyc inst.procTime j k)), X k u) ∧
  (∀ t ∈ Finset.Icc 1 (aggHorizon ε inst.horizon), ∀ k,
    ∑ j : J, ∑ u ∈ Finset.Icc t (intervalIdx ε (tau ε t + inst.procTime j) - 1),
      inst.demand j k * min ((inst.procTime j : ℝ) - (tau ε u - tau ε t))
        (tau ε t - tau ε (t - 1)) * X j u ≤
      ∑ s ∈ Finset.Icc (Nat.ceil (tau ε (t - 1)) + 1) (Nat.ceil (tau ε t)), inst.avail s k)

lemma isPaperAggRenewFeasible_def {J K : Type*} [Fintype J] (i : ProjectInstance J K)
    (h : i.prec.IsAcyclic) (ε : ℝ) (X : J → ℕ → ℝ) : IsPaperAggRenewFeasible i h ε X =
      ((∀ j t, Optimization.IsBinary (X j t)) ∧
        (∀ j t, t ∉ Finset.Icc 1 (aggHorizon ε i.horizon) → X j t = 0) ∧
        (∀ j, ∀ t ∈ Finset.Icc 1 (aggHorizon ε i.horizon),
          t < intervalIdx ε (i.procTime j : ℝ) → X j t = 0) ∧
        (∀ j, ∑ t ∈ Finset.Icc 1 (aggHorizon ε i.horizon), X j t ≤ 1) ∧
        (∀ j k, TransGen i.prec.Adj j k → ∀ t ∈ Finset.Icc 1 (aggHorizon ε i.horizon),
          ∑ u ∈ Finset.Icc 1 t, X j u ≤ ∑ u ∈ Finset.Icc 1
            (intervalIdx ε (tau ε t - longestPathDuration i.prec h i.procTime j k)), X k u) ∧
        (∀ t ∈ Finset.Icc 1 (aggHorizon ε i.horizon), ∀ k, ∑ j : J,
          ∑ u ∈ Finset.Icc t (intervalIdx ε (tau ε t + i.procTime j) - 1),
            i.demand j k * min ((i.procTime j : ℝ) - (tau ε u - tau ε t))
              (tau ε t - tau ε (t - 1)) * X j u ≤
            ∑ s ∈ Finset.Icc (Nat.ceil (tau ε (t - 1)) + 1) (Nat.ceil (tau ε t)),
              i.avail s k)) := rfl

@[simp, grind =] theorem isPaperAggRenewFeasible_iff {J K : Type*} [Fintype J]
    (i : ProjectInstance J K) (h : i.prec.IsAcyclic) (ε : ℝ) (X : J → ℕ → ℝ) :
    IsPaperAggRenewFeasible i h ε X ↔ (∀ j t, Optimization.IsBinary (X j t)) ∧
      (∀ j t, t ∉ Finset.Icc 1 (aggHorizon ε i.horizon) → X j t = 0) ∧
      (∀ j, ∀ t ∈ Finset.Icc 1 (aggHorizon ε i.horizon),
        t < intervalIdx ε (i.procTime j : ℝ) → X j t = 0) ∧
      (∀ j, ∑ t ∈ Finset.Icc 1 (aggHorizon ε i.horizon), X j t ≤ 1) ∧
      (∀ j k, TransGen i.prec.Adj j k → ∀ t ∈ Finset.Icc 1 (aggHorizon ε i.horizon),
        ∑ u ∈ Finset.Icc 1 t, X j u ≤ ∑ u ∈ Finset.Icc 1
          (intervalIdx ε (tau ε t - longestPathDuration i.prec h i.procTime j k)), X k u) ∧
      (∀ t ∈ Finset.Icc 1 (aggHorizon ε i.horizon), ∀ k, ∑ j : J,
        ∑ u ∈ Finset.Icc t (intervalIdx ε (tau ε t + i.procTime j) - 1),
          i.demand j k * min ((i.procTime j : ℝ) - (tau ε u - tau ε t))
            (tau ε t - tau ε (t - 1)) * X j u ≤
          ∑ s ∈ Finset.Icc (Nat.ceil (tau ε (t - 1)) + 1) (Nat.ceil (tau ε t)),
            i.avail s k) := .rfl

/-- Single-job instance (`T = 2, p_0 = 1, q = 1, R = (0, 1, 0, ...)`) for line 376 at `ε = 1/2`.
-/
def paperRenewRhsInst : ProjectInstance (Fin 1) (Fin 1) :=
  ⟨2, fun _ ↦ 1, fun _ ↦ 1, fun _ _ ↦ 1, fun t _ ↦ if t = 2 then 1 else 0, ⊥, 1⟩

lemma paperRenewRhsInst_def : paperRenewRhsInst =
    ⟨2, fun _ ↦ 1, fun _ ↦ 1, fun _ _ ↦ 1, fun t _ ↦ if t = 2 then 1 else 0, ⊥, 1⟩ := rfl

@[simp] theorem paperRenewRhsInst_horizon : paperRenewRhsInst.horizon = 2 := rfl

@[simp] theorem paperRenewRhsInst_revenue (j : Fin 1) : paperRenewRhsInst.revenue j = 1 := rfl

@[simp] theorem paperRenewRhsInst_procTime (j : Fin 1) : paperRenewRhsInst.procTime j = 1 := rfl

@[simp] theorem paperRenewRhsInst_demand (j k : Fin 1) : paperRenewRhsInst.demand j k = 1 := rfl

@[simp] theorem paperRenewRhsInst_avail (t : ℕ) (k : Fin 1) :
    paperRenewRhsInst.avail t k = if t = 2 then 1 else 0 := rfl

@[simp] theorem paperRenewRhsInst_prec : paperRenewRhsInst.prec = ⊥ := rfl

@[simp] theorem paperRenewRhsInst_discountRate : paperRenewRhsInst.discountRate = 1 := rfl

theorem paperRenewRhsInst_isAcyclic : paperRenewRhsInst.prec.IsAcyclic := Digraph.isAcyclic_bot

private lemma paperRenew_eval_lhs (i : ProjectInstance (Fin 1) (Fin 1)) (hT : i.horizon = 2)
    (hq0 : i.demand 0 0 = 1) {ε : ℝ} (htop : intervalIdx ε (tau ε 2 + (i.procTime 0 : ℝ)) = 3)
    (hX02 : paperAggMap 2 ε (scheduleToBin (fun (_ : Fin 1) ↦ ((2 : ℕ) : WithBot ℕ))) 0 2 = 1) :
    ∑ j : Fin 1, ∑ u ∈ Finset.Icc 2 (intervalIdx ε (tau ε 2 + i.procTime j) - 1),
      i.demand j 0 * min ((i.procTime j : ℝ) - (tau ε u - tau ε 2)) (tau ε 2 - tau ε (2 - 1)) *
        paperAggMap i.horizon ε (scheduleToBin (fun (_ : Fin 1) ↦ ((2 : ℕ) : WithBot ℕ))) j u =
      min (i.procTime 0 : ℝ) (tau ε 2 - tau ε 1) := by
  rw [Fintype.sum_unique, Fin.default_eq_zero, htop, show 3 - 1 = 2 from rfl, Finset.Icc_self,
    Finset.sum_singleton, hT, hq0, show 2 - 1 = 1 from rfl, hX02, sub_self, sub_zero, one_mul,
    mul_one]

/-- **Counterexample to `\label{prop:UB}` under the literal right-hand ceiling range (line 376)**:
`paperRenewRhsInst` satisfies all standing hypotheses and `x = scheduleToBin (fun _ ↦ 2)` is
`IsOrigRenewFeasible`; yet at `ε = 1/2`, `paperAggMap 2 (1/2) x` violates `IsPaperAggRenewFeasible`
at `t = 2` (`3/4 ≤ 0` is false). -/
theorem not_prop_ub_paper_renew_rhs_ceil :
    HasPosProcTime paperRenewRhsInst ∧ HasNonnegDemand paperRenewRhsInst ∧
    HasNonnegAvail paperRenewRhsInst ∧ 0 < paperRenewRhsInst.discountRate ∧
    (∀ j : Fin 1, 0 ≤ paperRenewRhsInst.revenue j) ∧ (0 : ℝ) < 1 / 2 ∧
    IsOrigRenewFeasible paperRenewRhsInst
      (scheduleToBin (fun (_ : Fin 1) ↦ ((2 : ℕ) : WithBot ℕ))) ∧
    ¬ IsPaperAggRenewFeasible paperRenewRhsInst paperRenewRhsInst_isAcyclic (1 / 2)
        (paperAggMap paperRenewRhsInst.horizon (1 / 2)
          (scheduleToBin (fun (_ : Fin 1) ↦ ((2 : ℕ) : WithBot ℕ)))) := by
  have hsched : IsScheduleRenewFeasible paperRenewRhsInst 2 (fun _ ↦ ((2 : ℕ) : WithBot ℕ)) := by
    rw [isScheduleRenewFeasible_iff]
    refine ⟨fun _ t h ↦ by obtain rfl : t = 2 := (WithBot.coe_eq_coe.mp h).symm; simp,
      fun _ _ _ _ hjk ↦ False.elim hjk, fun t ht _ ↦ ?_⟩
    rw [Finset.mem_Icc] at ht; rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl <;> simp
  have hε : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨hTI, hX02⟩ := paperAggMap_two_eq_one hε (by rw [tau_def]; norm_num)
    (by rw [tau_def]; norm_num)
  have htop : intervalIdx (1 / 2) (tau (1 / 2) 2 + (paperRenewRhsInst.procTime 0 : ℝ)) = 3 :=
    le_antisymm ((intervalIdx_le_iff_le_tau hε).mpr (by simp [tau_def]; norm_num))
      (Nat.succ_le_of_lt ((lt_intervalIdx_iff_tau_lt hε).mpr (by simp [tau_def])))
  refine ⟨by simp [hasPosProcTime_iff], by simp [hasNonnegDemand_iff],
    fun t _ ↦ by simp; split_ifs <;> norm_num, by simp, fun _ ↦ by simp, hε,
    isOrigRenewFeasibleAt_scheduleToBin_iff.mpr hsched, fun hfeas ↦ ?_⟩
  have hres := hfeas.2.2.2.2.2 2 (by rw [paperRenewRhsInst_horizon, hTI]; decide) 0
  rw [paperRenew_eval_lhs paperRenewRhsInst rfl rfl htop hX02, show 2 - 1 = 1 from rfl,
    nat_ceil_eq 2 (by rw [tau_def]; norm_num) (by rw [tau_def]; norm_num),
    nat_ceil_eq 3 (by rw [tau_def]; norm_num) (by rw [tau_def]; norm_num),
    show 2 + 1 = 3 from rfl, Finset.Icc_self, Finset.sum_singleton, paperRenewRhsInst_procTime,
    paperRenewRhsInst_avail, tau_def, tau_def] at hres
  norm_num at hres

/-- Single-job instance (`T = 2, p_0 = 2, q = 1, R = (1, 1, 0, ...)`) for line 376 at `ε = 4/5`.
-/
def paperRenewLhsInst : ProjectInstance (Fin 1) (Fin 1) :=
  ⟨2, fun _ ↦ 1, fun _ ↦ 2, fun _ _ ↦ 1, fun t _ ↦ if t = 1 ∨ t = 2 then 1 else 0, ⊥, 1⟩

lemma paperRenewLhsInst_def : paperRenewLhsInst =
    ⟨2, fun _ ↦ 1, fun _ ↦ 2, fun _ _ ↦ 1, fun t _ ↦ if t = 1 ∨ t = 2 then 1 else 0, ⊥, 1⟩ := rfl

@[simp] theorem paperRenewLhsInst_horizon : paperRenewLhsInst.horizon = 2 := rfl

@[simp] theorem paperRenewLhsInst_revenue (j : Fin 1) : paperRenewLhsInst.revenue j = 1 := rfl

@[simp] theorem paperRenewLhsInst_procTime (j : Fin 1) : paperRenewLhsInst.procTime j = 2 := rfl

@[simp] theorem paperRenewLhsInst_demand (j k : Fin 1) : paperRenewLhsInst.demand j k = 1 := rfl

@[simp] theorem paperRenewLhsInst_avail (t : ℕ) (k : Fin 1) :
    paperRenewLhsInst.avail t k = if t = 1 ∨ t = 2 then 1 else 0 := rfl

@[simp] theorem paperRenewLhsInst_prec : paperRenewLhsInst.prec = ⊥ := rfl

@[simp] theorem paperRenewLhsInst_discountRate : paperRenewLhsInst.discountRate = 1 := rfl

theorem paperRenewLhsInst_isAcyclic : paperRenewLhsInst.prec.IsAcyclic := Digraph.isAcyclic_bot

/-- **Counterexample to `\label{prop:UB}` under the left-hand continuous-width `min` (line 376)**:
`paperRenewLhsInst` satisfies all standing hypotheses and `x = scheduleToBin (fun _ ↦ 2)` is
`IsOrigRenewFeasible`; yet at `ε = 4/5`, `paperAggMap 2 (4/5) x` violates both
`IsPaperAggRenewFeasible` and the integer-endpoint RHS variant (`36/25 > 1`). -/
theorem not_prop_ub_paper_renew_lhs_min :
    HasPosProcTime paperRenewLhsInst ∧ HasNonnegDemand paperRenewLhsInst ∧
    HasNonnegAvail paperRenewLhsInst ∧ 0 < paperRenewLhsInst.discountRate ∧
    (∀ j : Fin 1, 0 ≤ paperRenewLhsInst.revenue j) ∧ (0 : ℝ) < 4 / 5 ∧
    let x := scheduleToBin (fun (_ : Fin 1) ↦ ((2 : ℕ) : WithBot ℕ))
    let X := paperAggMap paperRenewLhsInst.horizon (4 / 5) x
    IsOrigRenewFeasible paperRenewLhsInst x ∧
    ¬ IsPaperAggRenewFeasible paperRenewLhsInst paperRenewLhsInst_isAcyclic (4 / 5) X ∧
    ¬ (∀ t ∈ Finset.Icc 1 (aggHorizon (4 / 5) paperRenewLhsInst.horizon), ∀ k : Fin 1,
        ∑ j : Fin 1, ∑ u ∈ Finset.Icc t
          (intervalIdx (4 / 5) (tau (4 / 5) t + paperRenewLhsInst.procTime j) - 1),
          paperRenewLhsInst.demand j k *
            min ((paperRenewLhsInst.procTime j : ℝ) - (tau (4 / 5) u - tau (4 / 5) t))
              (tau (4 / 5) t - tau (4 / 5) (t - 1)) * X j u ≤
          ∑ s ∈ Finset.Icc (intervalFirstPeriod (4 / 5) t) (Nat.ceil (tau (4 / 5) t)),
            paperRenewLhsInst.avail s k) := by
  have hsched : IsScheduleRenewFeasible paperRenewLhsInst 2 (fun _ ↦ ((2 : ℕ) : WithBot ℕ)) := by
    rw [isScheduleRenewFeasible_iff]
    refine ⟨fun _ t h ↦ by obtain rfl : t = 2 := (WithBot.coe_eq_coe.mp h).symm; simp,
      fun _ _ _ _ hjk ↦ False.elim hjk, fun t ht _ ↦ ?_⟩
    rw [Finset.mem_Icc] at ht; rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl <;> simp
  have hε : (0 : ℝ) < 4 / 5 := by norm_num
  obtain ⟨hTI, hX02⟩ := paperAggMap_two_eq_one hε (by rw [tau_def]; norm_num)
    (by rw [tau_def]; norm_num)
  have htop : intervalIdx (4 / 5) (tau (4 / 5) 2 + (paperRenewLhsInst.procTime 0 : ℝ)) = 3 :=
    le_antisymm ((intervalIdx_le_iff_le_tau hε).mpr (by simp [tau_def]; norm_num))
      (Nat.succ_le_of_lt ((lt_intervalIdx_iff_tau_lt hε).mpr (by simp [tau_def])))
  have hc2 := nat_ceil_eq 4 (x := tau (4 / 5) 2) (by rw [tau_def]; norm_num)
    (by rw [tau_def]; norm_num)
  have hfp2 : intervalFirstPeriod (4 / 5) 2 = 2 := by
    rw [intervalFirstPeriod_succ, nat_floor_eq 1 (by rw [tau_def]; norm_num)
      (by rw [tau_def]; norm_num) (by rw [tau_def]; norm_num)]
  have h2mem : 2 ∈ Finset.Icc 1 (aggHorizon (4 / 5) paperRenewLhsInst.horizon) := by
    rw [paperRenewLhsInst_horizon, hTI]; decide
  refine ⟨by simp [hasPosProcTime_iff], by simp [hasNonnegDemand_iff],
    fun t _ ↦ by simp; split_ifs <;> norm_num, by simp, fun _ ↦ by simp, hε,
    isOrigRenewFeasibleAt_scheduleToBin_iff.mpr hsched, fun hfeas ↦ ?_, fun hvar ↦ ?_⟩
  · have hres := hfeas.2.2.2.2.2 2 h2mem 0
    rw [paperRenew_eval_lhs paperRenewLhsInst rfl rfl htop hX02, show 2 - 1 = 1 from rfl,
      nat_ceil_eq 2 (by rw [tau_def]; norm_num) (by rw [tau_def]; norm_num), hc2,
      show 2 + 1 = 3 from rfl, show Finset.Icc 3 4 = {3, 4} by decide, Finset.sum_pair (by decide),
      paperRenewLhsInst_procTime, tau_def, tau_def] at hres
    norm_num [paperRenewLhsInst_avail] at hres
  · have hres := hvar 2 h2mem 0
    rw [paperRenew_eval_lhs paperRenewLhsInst rfl rfl htop hX02, hfp2, hc2,
      show Finset.Icc 2 4 = {2, 3, 4} by decide, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), paperRenewLhsInst_procTime, tau_def, tau_def] at hres
    norm_num [paperRenewLhsInst_avail] at hres

end PaperAggRenew

/-! ### 2. Impossibility of Extending the Approximation Guarantee (Section 4, line 379) -/

section NoncumImpossibility

/-- Per-period shortfall infeasibility (line 379): if `0 < p_j` and `avail < demand` on `1 .. T`,
every renewable-feasible `x` satisfies `x j t = 0`. -/
theorem IsOrigRenewFeasibleAt.eq_zero_of_avail_lt_demand {J K : Type*} [Fintype J]
    {i : ProjectInstance J K} {T : ℕ} {x : J → ℕ → ℝ} (hx : IsOrigRenewFeasibleAt i T x)
    (hq : HasNonnegDemand i) {j : J} (hpj : 0 < i.procTime j)
    (hshort : ∀ t ∈ Finset.Icc 1 T, ∃ k : K, i.avail t k < i.demand j k) (t : ℕ) : x j t = 0 := by
  by_cases ht : t ∈ Finset.Icc 1 T
  · obtain ⟨k, hlt⟩ := hshort t ht; by_contra hne
    have hinner := Finset.single_le_sum (s := Finset.Icc t (t + i.procTime j - 1))
      (f := fun u ↦ i.demand j k * x j u)
      (fun u _ ↦ mul_nonneg (hq.demand_nonneg j k) (hx.nonneg j u))
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have houter := Finset.single_le_sum
      (f := fun j' : J ↦ ∑ u ∈ Finset.Icc t (t + i.procTime j' - 1), i.demand j' k * x j' u)
      (fun j' _ ↦ Finset.sum_nonneg fun u _ ↦ mul_nonneg (hq.demand_nonneg j' k) (hx.nonneg j' u))
      (Finset.mem_univ j)
    have hle := (hinner.trans houter).trans (hx.resources_le ht k)
    rw [(hx.binary j t).eq_one_of_ne_zero hne, mul_one] at hle; linarith
  · exact hx.eq_zero_of_notMem j ht

/-- Schedule counterpart of `eq_zero_of_avail_lt_demand` (`C j = ⊥`). -/
theorem IsScheduleRenewFeasible.eq_bot_of_avail_lt_demand {J K : Type*} [Fintype J]
    {i : ProjectInstance J K} {T : ℕ} {C : J → WithBot ℕ} (hC : IsScheduleRenewFeasible i T C)
    (hq : HasNonnegDemand i) {j : J} (hpj : 0 < i.procTime j)
    (hshort : ∀ t ∈ Finset.Icc 1 T, ∃ k : K, i.avail t k < i.demand j k) : C j = ⊥ := by
  cases hCj : C j with
  | bot => rfl
  | coe t => linarith [scheduleToBin_of_eq hCj,
      (isOrigRenewFeasibleAt_scheduleToBin_iff.mpr hC).eq_zero_of_avail_lt_demand hq hpj hshort t]

/-- Concrete `Fin 1` instance (`T = 8, r = 1, p_0 = 1, q = 2, f_0 = 10, R = 1`) for line 379. -/
def noncumImpossInst : ProjectInstance (Fin 1) (Fin 1) :=
  ⟨8, fun _ ↦ 10, fun _ ↦ 1, fun _ _ ↦ 2, fun _ _ ↦ 1, ⊥, 1⟩

lemma noncumImpossInst_def : noncumImpossInst =
    ⟨8, fun _ ↦ 10, fun _ ↦ 1, fun _ _ ↦ 2, fun _ _ ↦ 1, ⊥, 1⟩ := rfl

@[simp] theorem noncumImpossInst_horizon : noncumImpossInst.horizon = 8 := rfl

@[simp] theorem noncumImpossInst_revenue (j : Fin 1) : noncumImpossInst.revenue j = 10 := rfl

@[simp] theorem noncumImpossInst_procTime (j : Fin 1) : noncumImpossInst.procTime j = 1 := rfl

@[simp] theorem noncumImpossInst_demand (j k : Fin 1) : noncumImpossInst.demand j k = 2 := rfl

@[simp] theorem noncumImpossInst_avail (t : ℕ) (k : Fin 1) : noncumImpossInst.avail t k = 1 := rfl

@[simp] theorem noncumImpossInst_prec : noncumImpossInst.prec = ⊥ := rfl

@[simp] theorem noncumImpossInst_discountRate : noncumImpossInst.discountRate = 1 := rfl

theorem noncumImpossInst_isAcyclic : noncumImpossInst.prec.IsAcyclic := Digraph.isAcyclic_bot

/-- Aggregated solution scheduling job `0` in interval `s = 3` (`I_3 = (4, 8]`) at `ε = 1`. -/
def noncumImpossAggX (_ : Fin 1) (s : ℕ) : ℝ := if s = 3 then 1 else 0

lemma noncumImpossAggX_def (j : Fin 1) (s : ℕ) :
    noncumImpossAggX j s = if s = 3 then 1 else 0 := rfl

@[simp] theorem noncumImpossAggX_apply (j : Fin 1) (s : ℕ) :
    noncumImpossAggX j s = if s = 3 then 1 else 0 := rfl

/-- **Impossibility of Extending `\label{thm:main}` to Non-Cumulative Resources** (line 379):
`noncumImpossInst` satisfies all standing assumptions, yet `origRenewOptValue = 0` while
`noncumImpossAggX` is both `IsAggRenewFeasible` and `IsPaperAggRenewFeasible` with
`0 < aggRenewOptValue`, so `scheduleNPV = 0 < γ * aggRenewOptValue` for all `γ > 0`. -/
theorem no_approx_guarantee_noncumulative :
    HasPosProcTime noncumImpossInst ∧ HasNonnegDemand noncumImpossInst ∧
    HasNonnegAvail noncumImpossInst ∧ 0 < noncumImpossInst.discountRate ∧
    (∀ j : Fin 1, 0 ≤ noncumImpossInst.revenue j) ∧ origRenewOptValue noncumImpossInst = 0 ∧
    IsAggRenewFeasible noncumImpossInst noncumImpossInst_isAcyclic 1 noncumImpossAggX ∧
    IsPaperAggRenewFeasible noncumImpossInst noncumImpossInst_isAcyclic 1 noncumImpossAggX ∧
    0 < aggRenewOptValue noncumImpossInst noncumImpossInst_isAcyclic 1 ∧
    (∀ γ : ℝ, 0 < γ → ∀ C : Fin 1 → WithBot ℕ,
      IsScheduleRenewFeasible noncumImpossInst noncumImpossInst.horizon C →
      scheduleNPV noncumImpossInst C = 0 ∧ scheduleNPV noncumImpossInst C <
        γ * aggRenewOptValue noncumImpossInst noncumImpossInst_isAcyclic 1) := by
  have hp : HasPosProcTime noncumImpossInst := by simp [hasPosProcTime_iff]
  have hq : HasNonnegDemand noncumImpossInst := by simp [hasNonnegDemand_iff]
  have hR : HasNonnegAvail noncumImpossInst := by simp [hasNonnegAvail_iff]
  have hshort : ∀ t ∈ Finset.Icc 1 noncumImpossInst.horizon,
      ∃ k : Fin 1, noncumImpossInst.avail t k < noncumImpossInst.demand 0 k :=
    fun _ _ ↦ ⟨0, by norm_num⟩
  have horig_zero : origRenewOptValue noncumImpossInst = 0 := by
    obtain ⟨x, hx_opt⟩ := exists_isOrigRenewOptimalAt noncumImpossInst noncumImpossInst.horizon hR
    change origRenewOptValueAt noncumImpossInst noncumImpossInst.horizon = 0
    rw [← hx_opt.origNPVAt_eq_origRenewOptValueAt, origNPVAt_def]
    exact Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun t _ ↦ by
      rw [Subsingleton.elim j 0, hx_opt.1.eq_zero_of_avail_lt_demand hq (hp 0) hshort t, mul_zero]
  have htau2 : tau 1 2 = 4 := by rw [tau_def]; norm_num
  have htau3 : tau 1 3 = 8 := by rw [tau_def]; norm_num
  have hTI : aggHorizon 1 noncumImpossInst.horizon = 3 := by
    rw [aggHorizon_def, noncumImpossInst_horizon, Nat.cast_ofNat, ← htau3,
      intervalIdx_tau zero_lt_one]
  have hidx1 : intervalIdx 1 (1 : ℝ) = 0 := (intervalIdx_eq_zero_iff zero_lt_one).mpr le_rfl
  have hidx9 : intervalIdx 1 (tau 1 3 + 1) = 4 := le_antisymm
    ((intervalIdx_le_iff_le_tau zero_lt_one).mpr (by rw [htau3, tau_def]; norm_num))
    (Nat.succ_le_of_lt ((lt_intervalIdx_iff_tau_lt zero_lt_one).mpr (by linarith)))
  have hlt3_zero : ∀ t ≤ 2, ∀ f : Fin 1 → ℕ → ℝ,
      ∑ j : Fin 1, ∑ u ∈ Finset.Icc t (intervalIdx 1 (tau 1 t + 1) - 1),
        f j u * noncumImpossAggX j u = 0 := by
    intro t ht2 _; have h2 : tau 1 t ≤ 4 := htau2 ▸ (tau_le_tau_iff zero_lt_one).mpr ht2
    have hidx_le := (intervalIdx_le_iff_le_tau zero_lt_one).mpr
      (by linarith : tau 1 t + 1 ≤ tau 1 3)
    have hidx_pos : 0 < intervalIdx 1 (tau 1 t + 1) := (lt_intervalIdx_iff_tau_lt zero_lt_one).mpr
      (by rw [tau_zero]; linarith [one_le_tau zero_le_one t])
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun u hu ↦ by
      simp [noncumImpossAggX_apply, show u ≠ 3 by have := (Finset.mem_Icc.mp hu).2; omega]
  have hbin : ∀ j t, Optimization.IsBinary (noncumImpossAggX j t) :=
    fun j t ↦ noncumImpossAggX_apply j t ▸ Optimization.isBinary_ite (t = 3)
  have hf2 : Nat.floor (tau 1 2) = 4 :=
    nat_floor_eq 4 (by linarith) (by rw [htau2]; norm_num) (by rw [htau2]; norm_num)
  have hf3 : Nat.floor (tau 1 3) = 8 :=
    nat_floor_eq 8 (by linarith) (by rw [htau3]; norm_num) (by rw [htau3]; norm_num)
  have hagg : IsAggRenewFeasible noncumImpossInst noncumImpossInst_isAcyclic 1
      noncumImpossAggX := by
    rw [isAggRenewFeasible_iff]; refine ⟨hbin,
      fun _ t ht ↦ by rw [hTI] at ht; simp [show t ≠ 3 by omega],
      fun _ t ht ↦ by simp [hidx1] at ht,
      fun _ ↦ by rw [hTI, show Finset.Icc 0 3 = {0, 1, 2, 3} by decide]; norm_num,
      fun _ _ hjk ↦ False.elim (not_transGen_bot hjk), fun _ t ht ↦ ?_, fun t ht _ ↦ ?_⟩
    · by_cases ht3 : t = 3 <;> [subst ht3; simp [ht3]]
      rw [intervalFirstPeriod_succ, hf2, hf3] at ht; omega
    · rw [hTI, Finset.mem_Icc] at ht; rcases (by omega : t ≤ 2 ∨ t = 3) with ht2 | rfl
      · simp only [noncumImpossInst_procTime, Nat.cast_one]
        rw [hlt3_zero t ht2 _]; exact Finset.sum_nonneg fun _ _ ↦ by simp
      · rw [Fintype.sum_unique, noncumImpossInst_procTime, Nat.cast_one, hidx9,
          show 4 - 1 = 3 from rfl, Finset.Icc_self, Finset.sum_singleton, noncumImpossInst_demand,
          aggRenewCoeff_self, min_self, noncumImpossAggX_apply, intervalFirstPeriod_succ, hf2, hf3]
        norm_num [noncumImpossInst_avail]
  have hpap : IsPaperAggRenewFeasible noncumImpossInst noncumImpossInst_isAcyclic 1
      noncumImpossAggX := by
    rw [isPaperAggRenewFeasible_iff]; refine ⟨hbin,
      fun _ t ht ↦ by rw [hTI, Finset.mem_Icc] at ht; simp [show t ≠ 3 by omega],
      fun _ t _ ht ↦ by simp [hidx1] at ht,
      fun _ ↦ by rw [hTI, show Finset.Icc 1 3 = {1, 2, 3} by decide]; norm_num,
      fun _ _ hjk ↦ False.elim (not_transGen_bot hjk), fun t ht _ ↦ ?_⟩
    rw [hTI, Finset.mem_Icc] at ht; rcases (by omega : t ≤ 2 ∨ t = 3) with ht2 | rfl
    · simp only [noncumImpossInst_procTime, Nat.cast_one]
      rw [hlt3_zero t ht2 _]; exact Finset.sum_nonneg fun _ _ ↦ by simp
    · rw [Fintype.sum_unique, noncumImpossInst_procTime, Nat.cast_one, hidx9,
        show 4 - 1 = 3 from rfl, Finset.Icc_self, Finset.sum_singleton, noncumImpossInst_demand,
        noncumImpossAggX_apply, show 3 - 1 = 2 from rfl,
        nat_ceil_eq 4 (by rw [htau2]; norm_num) (by rw [htau2]; norm_num),
        nat_ceil_eq 8 (by rw [htau3]; norm_num) (by rw [htau3]; norm_num), htau2, htau3]
      norm_num [noncumImpossInst_avail]
  have hrev : (0 : ℝ) < noncumImpossInst.revenue default := by simp
  have hval : 0 < aggNPV noncumImpossInst 1 noncumImpossAggX := by
    rw [aggNPV_def, hTI, Fintype.sum_unique, ite_eq_left_iff.mpr fun hn ↦ absurd hrev hn]
    simp only [noncumImpossInst_revenue, noncumImpossInst_discountRate]
    rw [Finset.sum_eq_single 3 (fun s _ hs ↦ by rw [noncumImpossAggX_apply]; simp [hs])
      (fun hn ↦ absurd (by decide : 3 ∈ Finset.Icc 0 3) hn), noncumImpossAggX_apply,
      show (if (3 : ℕ) = 3 then (1 : ℝ) else 0) = 1 by norm_num, mul_one]
    refine div_pos ?_ (Real.rpow_pos_of_pos ?_ _) <;> norm_num
  have hagg_pos := hval.trans_le (aggNPV_le_aggRenewOptValue hagg)
  refine ⟨hp, hq, hR, by simp, fun _ ↦ by simp, horig_zero, hagg, hpap, hagg_pos,
    fun γ hγ C hC ↦ ?_⟩
  have hC0 : scheduleNPV noncumImpossInst C = 0 := by
    rw [show C = fun _ ↦ ⊥ from funext fun j ↦
      Subsingleton.elim j 0 ▸ hC.eq_bot_of_avail_lt_demand hq (hp 0) hshort, scheduleNPV_bot]
  exact ⟨hC0, hC0.trans_lt (mul_pos hγ hagg_pos)⟩

end NoncumImpossibility

end Papers.arxiv_2209_02029
