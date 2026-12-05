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

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2209_02029.PrecedenceDag

/-!
# RCPSP-DC Problem Formulation and Schedule–MIP Equivalence

Formalization of Section 2 of Carrasco, Fuentes, and Moreno
(`main_arXiv.tex`, `arXiv:2209.02029`, lines 110–174):

1. **Instances & schedules (Section 2.1, `\eqref{eq:npv}`)**: `ProjectInstance`, `withPrec`,
   `HasNonnegAvail`, `HasNonnegDemand`, `HasPosProcTime`, `activePeriodsUpTo`,
   `card_Icc_inter_eq_min`, `IsScheduleFeasible`, and `scheduleNPV`.
2. **Time-indexed "at" MIP `\eqref{eq:Orig}` (Section 2.2)**: `IsOrigFeasibleAt`, `origNPVAt`,
   `IsOrigOptimalAt`, `origOptValueAt`, boundedness, zero feasibility, and optimal attainment.
3. **Schedule–MIP equivalence**: `scheduleToBin`, `binToSchedule`,
   `isOrigFeasibleAt_scheduleToBin_iff`, `scheduleEquivOrigFeasibleAt`, and NPV preservation.

## Main declarations

- `Papers.arxiv_2209_02029.ProjectInstance`,
  `Papers.arxiv_2209_02029.ProjectInstance.withPrec`,
  `Papers.arxiv_2209_02029.HasNonnegAvail`, `Papers.arxiv_2209_02029.HasNonnegDemand`,
  `Papers.arxiv_2209_02029.HasPosProcTime`, `Papers.arxiv_2209_02029.activePeriodsUpTo`,
  `Papers.arxiv_2209_02029.activePeriodsUpTo_eq_natMin`,
  `Papers.arxiv_2209_02029.card_Icc_inter_eq_min`,
  `Papers.arxiv_2209_02029.IsScheduleFeasible`, `Papers.arxiv_2209_02029.scheduleNPV`,
  `Papers.arxiv_2209_02029.scheduleNPV_eq_sum_filter`.
- `Papers.arxiv_2209_02029.IsOrigFeasibleAt`, `Papers.arxiv_2209_02029.IsOrigFeasible`,
  `Papers.arxiv_2209_02029.origNPVAt`, `Papers.arxiv_2209_02029.origNPV`,
  `Papers.arxiv_2209_02029.IsOrigOptimalAt`, `Papers.arxiv_2209_02029.origOptValueAt`,
  `Papers.arxiv_2209_02029.IsOrigOptimal`, `Papers.arxiv_2209_02029.origOptValue`,
  `Papers.arxiv_2209_02029.origNPVAt_bddAbove`,
  `Papers.arxiv_2209_02029.zero_isOrigFeasibleAt`,
  `Papers.arxiv_2209_02029.exists_isOrigOptimalAt`.
- `Papers.arxiv_2209_02029.scheduleToBin`, `Papers.arxiv_2209_02029.binToSchedule`,
  `Papers.arxiv_2209_02029.scheduleEquivOrigFeasibleAt`,
  `Papers.arxiv_2209_02029.origNPVAt_scheduleToBin`,
  `Papers.arxiv_2209_02029.scheduleNPV_binToSchedule`.

## Source correspondence

- `main_arXiv.tex`, Section 2 (lines 110–174): `\eqref{eq:npv}`,
  `\eqref{eq:Orig}`, `\eqref{eq:Orig1}`, `\eqref{eq:OrigOnce}`, `\eqref{eq:OrigPrec}`,
  `\eqref{eq:OrigResources}`, `\eqref{eq:prec_at}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_02029

open Finset Relation

/-! ### 1. Project Instances and Standing Hypotheses -/

section ProjectInstance

/-- An RCPSP-DC instance on job type `J` and resource type `K`, specifying horizon `T`, nominal
revenues `f_j`, processing times `p_j`, per-period demands `q_{jk}`, fresh availabilities `R_{kt}`,
precedence digraph `prec` (`prec.Adj j k` means `k` precedes `j`), and discount rate `r`. -/
@[ext]
structure ProjectInstance (J K : Type*) where
  /-- Discrete time horizon `T`. -/
  horizon : ℕ
  /-- Nominal revenue `f_j` received upon completing job `j`. -/
  revenue : J → ℝ
  /-- Processing time `p_j` (number of time periods) of job `j`. -/
  procTime : J → ℕ
  /-- Resource demand `q_{jk}` consumed by job `j` per active period of resource `k`. -/
  demand : J → K → ℝ
  /-- Fresh availability `R_{kt}` of resource `k` arriving at time period `t`. -/
  avail : ℕ → K → ℝ
  /-- Precedence digraph (`prec.Adj j k` means job `k` must finish before `j` starts). -/
  prec : Digraph J
  /-- Per-period discount rate `r`. -/
  discountRate : ℝ

variable {J K : Type*}

/-- Replace the precedence digraph of `inst` with `D`, leaving all other parameters fixed. -/
def ProjectInstance.withPrec (inst : ProjectInstance J K) (D : Digraph J) : ProjectInstance J K :=
  { inst with prec := D }

lemma ProjectInstance.withPrec_def (i : ProjectInstance J K) (D : Digraph J) :
    i.withPrec D = ⟨i.horizon, i.revenue, i.procTime, i.demand, i.avail, D, i.discountRate⟩ := rfl

@[simp] theorem ProjectInstance.withPrec_horizon (i : ProjectInstance J K) (D : Digraph J) :
    (i.withPrec D).horizon = i.horizon := rfl
@[simp] theorem ProjectInstance.withPrec_revenue (i : ProjectInstance J K) (D : Digraph J) :
    (i.withPrec D).revenue = i.revenue := rfl
@[simp] theorem ProjectInstance.withPrec_procTime (i : ProjectInstance J K) (D : Digraph J) :
    (i.withPrec D).procTime = i.procTime := rfl
@[simp] theorem ProjectInstance.withPrec_demand (i : ProjectInstance J K) (D : Digraph J) :
    (i.withPrec D).demand = i.demand := rfl
@[simp] theorem ProjectInstance.withPrec_avail (i : ProjectInstance J K) (D : Digraph J) :
    (i.withPrec D).avail = i.avail := rfl
@[simp] theorem ProjectInstance.withPrec_prec (i : ProjectInstance J K) (D : Digraph J) :
    (i.withPrec D).prec = D := rfl
@[simp] theorem ProjectInstance.withPrec_discountRate (i : ProjectInstance J K) (D : Digraph J) :
    (i.withPrec D).discountRate = i.discountRate := rfl
@[simp] theorem ProjectInstance.withPrec_self (i : ProjectInstance J K) :
    i.withPrec i.prec = i := rfl
@[simp] theorem ProjectInstance.withPrec_withPrec (i : ProjectInstance J K) (D₁ D₂ : Digraph J) :
    (i.withPrec D₁).withPrec D₂ = i.withPrec D₂ := rfl

/-- All fresh resource availabilities `inst.avail t k` are nonnegative. -/
def HasNonnegAvail (inst : ProjectInstance J K) : Prop := ∀ t : ℕ, ∀ k : K, 0 ≤ inst.avail t k

lemma hasNonnegAvail_def (i : ProjectInstance J K) :
    HasNonnegAvail i = (∀ t : ℕ, ∀ k : K, 0 ≤ i.avail t k) := rfl

@[simp, grind =] theorem hasNonnegAvail_iff (i : ProjectInstance J K) :
    HasNonnegAvail i ↔ ∀ t : ℕ, ∀ k : K, 0 ≤ i.avail t k := .rfl

theorem HasNonnegAvail.avail_nonneg {i : ProjectInstance J K} (h : HasNonnegAvail i)
    (t : ℕ) (k : K) : 0 ≤ i.avail t k := h t k

theorem HasNonnegAvail.sum_avail_nonneg {i : ProjectInstance J K} (h : HasNonnegAvail i)
    (t : ℕ) (k : K) : 0 ≤ ∑ u ∈ Finset.Icc 1 t, i.avail u k := Finset.sum_nonneg fun u _ ↦ h u k

theorem hasNonnegAvail_withPrec_iff (i : ProjectInstance J K) (D : Digraph J) :
    HasNonnegAvail (i.withPrec D) ↔ HasNonnegAvail i := .rfl

/-- All per-period resource demands `inst.demand j k` are nonnegative. -/
def HasNonnegDemand (inst : ProjectInstance J K) : Prop := ∀ j : J, ∀ k : K, 0 ≤ inst.demand j k

lemma hasNonnegDemand_def (i : ProjectInstance J K) :
    HasNonnegDemand i = (∀ j : J, ∀ k : K, 0 ≤ i.demand j k) := rfl

@[simp, grind =] theorem hasNonnegDemand_iff (i : ProjectInstance J K) :
    HasNonnegDemand i ↔ ∀ j : J, ∀ k : K, 0 ≤ i.demand j k := .rfl

theorem HasNonnegDemand.demand_nonneg {i : ProjectInstance J K} (h : HasNonnegDemand i)
    (j : J) (k : K) : 0 ≤ i.demand j k := h j k

theorem hasNonnegDemand_withPrec_iff (i : ProjectInstance J K) (D : Digraph J) :
    HasNonnegDemand (i.withPrec D) ↔ HasNonnegDemand i := .rfl

/-- Every job has strictly positive processing time `0 < inst.procTime j`. -/
def HasPosProcTime (inst : ProjectInstance J K) : Prop := ∀ j : J, 0 < inst.procTime j

lemma hasPosProcTime_def (i : ProjectInstance J K) :
    HasPosProcTime i = (∀ j : J, 0 < i.procTime j) := rfl

@[simp, grind =] theorem hasPosProcTime_iff (i : ProjectInstance J K) :
    HasPosProcTime i ↔ ∀ j : J, 0 < i.procTime j := .rfl

theorem HasPosProcTime.procTime_pos {i : ProjectInstance J K} (h : HasPosProcTime i) (j : J) :
    0 < i.procTime j := h j

theorem hasPosProcTime_withPrec_iff (i : ProjectInstance J K) (D : Digraph J) :
    HasPosProcTime (i.withPrec D) ↔ HasPosProcTime i := .rfl

end ProjectInstance

/-! ### 2. Active Periods and Completion-Time Schedules -/

section CompletionSchedules

/-- Number of periods up to `t` during which a job of duration `p` finishing at `u` is active. -/
def activePeriodsUpTo (p u t : ℕ) : ℝ :=
  if u ≤ t + p - 1 then (p : ℝ) - max 0 ((u : ℝ) - (t : ℝ)) else 0

lemma activePeriodsUpTo_def (p u t : ℕ) : activePeriodsUpTo p u t =
    if u ≤ t + p - 1 then (p : ℝ) - max 0 ((u : ℝ) - (t : ℝ)) else 0 := rfl

/-- Exact natural-number minimum formula `activePeriodsUpTo p u t = min p (t + p - u)`. -/
theorem activePeriodsUpTo_eq_natMin (p u t : ℕ) :
    activePeriodsUpTo p u t = ((min p (t + p - u) : ℕ) : ℝ) := by
  rw [activePeriodsUpTo_def]; rcases Nat.eq_zero_or_pos p with rfl | hp
  · split_ifs with h
    · simp [max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr (by omega : u ≤ t)))]
    · simp
  · split_ifs with h
    · by_cases hut : u ≤ t
      · rw [min_eq_left (by omega : p ≤ t + p - u),
          max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr hut)), sub_zero]
      · rw [min_eq_right (by omega : t + p - u ≤ p),
          max_eq_right (sub_nonneg.mpr (Nat.cast_le.mpr (by omega)))]
        have hR : ((t + p - u : ℕ) : ℝ) + u = t + p := by
          exact_mod_cast Nat.sub_add_cancel (by omega : u ≤ t + p)
        linarith
    · simp [show t + p - u = 0 by omega]

/-- For `p ≤ u`, `[u + 1 - p, u] ∩ [1, t]` has cardinality `min p (t + p - u)`. -/
theorem card_Icc_inter_eq_min {p u t : ℕ} (hpu : p ≤ u) :
    (Finset.Icc (u + 1 - p) u ∩ Finset.Icc 1 t).card = min p (t + p - u) := by
  have hinter : Finset.Icc (u + 1 - p) u ∩ Finset.Icc 1 t =
      Finset.Icc (max (u + 1 - p) 1) (min u t) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_Icc]; omega
  rw [hinter, Nat.card_Icc]; rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · rw [max_eq_left (by omega : 1 ≤ u + 1 - p)]
    by_cases hut : u ≤ t
    · rw [min_eq_left hut, min_eq_left (by omega : p ≤ t + p - u)]; omega
    · rw [min_eq_right (by omega : t ≤ u)]
      by_cases hle : u + 1 - p ≤ t
      · rw [min_eq_right (by omega : t + p - u ≤ p)]; omega
      · simp [show t + p - u = 0 by omega]; omega

/-- For `p ≤ u`, `activePeriodsUpTo p u t` equals the cardinality of `[u + 1 - p, u] ∩ [1, t]`. -/
theorem activePeriodsUpTo_eq_card_Icc_inter {p u t : ℕ} (hpu : p ≤ u) :
    activePeriodsUpTo p u t = ((Finset.Icc (u + 1 - p) u ∩ Finset.Icc 1 t).card : ℝ) := by
  rw [activePeriodsUpTo_eq_natMin, card_Icc_inter_eq_min hpu]

theorem activePeriodsUpTo_nonneg (p u t : ℕ) : 0 ≤ activePeriodsUpTo p u t := by
  rw [activePeriodsUpTo_eq_natMin]; exact Nat.cast_nonneg _

theorem activePeriodsUpTo_le (p u t : ℕ) : activePeriodsUpTo p u t ≤ p := by
  rw [activePeriodsUpTo_eq_natMin]; exact Nat.cast_le.mpr (min_le_left _ _)

@[simp] theorem activePeriodsUpTo_zero_left (u t : ℕ) : activePeriodsUpTo 0 u t = 0 := by
  simp [activePeriodsUpTo_eq_natMin]

theorem activePeriodsUpTo_eq_p_of_le {p u t : ℕ} (h : u ≤ t) : activePeriodsUpTo p u t = p := by
  rw [activePeriodsUpTo_eq_natMin, min_eq_left (by omega)]

theorem activePeriodsUpTo_eq_zero_of_lt {p u t : ℕ} (h : t + p - 1 < u) :
    activePeriodsUpTo p u t = 0 := by rw [activePeriodsUpTo_def]; simp [not_le.mpr h]

theorem activePeriodsUpTo_eq_zero_of_le {p u t : ℕ} (h : t + p ≤ u) :
    activePeriodsUpTo p u t = 0 := by
  rw [activePeriodsUpTo_eq_natMin, show t + p - u = 0 by omega]; simp

theorem activePeriodsUpTo_mono_t {p u t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    activePeriodsUpTo p u t₁ ≤ activePeriodsUpTo p u t₂ := by
  rw [activePeriodsUpTo_eq_natMin, activePeriodsUpTo_eq_natMin]
  exact Nat.cast_le.mpr (min_le_min_left p (Nat.sub_le_sub_right (Nat.add_le_add_right h p) u))

variable {J K : Type*}

/-- Feasibility of a completion-time schedule `C : J → WithBot ℕ` for `inst` over horizon `T`. -/
def IsScheduleFeasible [Fintype J] (inst : ProjectInstance J K) (T : ℕ)
    (C : J → WithBot ℕ) : Prop :=
  (∀ j : J, ∀ t : ℕ, C j = ↑t → inst.procTime j ≤ t ∧ 1 ≤ t ∧ t ≤ T) ∧
  (∀ j k : J, ∀ tj : ℕ, C j = ↑tj → inst.prec.Adj j k →
    ∃ tk : ℕ, C k = ↑tk ∧ tk + inst.procTime j ≤ tj) ∧
  (∀ t ∈ Finset.Icc 1 T, ∀ k : K, ∑ j : J, (match C j with
    | ⊥ => 0
    | (u : ℕ) =>
      inst.demand j k * ((Finset.Icc (u + 1 - inst.procTime j) u ∩ Finset.Icc 1 t).card : ℝ)) ≤
      ∑ u ∈ Finset.Icc 1 t, inst.avail u k)

lemma isScheduleFeasible_def [Fintype J] (i : ProjectInstance J K) (T : ℕ) (C : J → WithBot ℕ) :
    IsScheduleFeasible i T C = ((∀ j : J, ∀ t : ℕ, C j = ↑t → i.procTime j ≤ t ∧ 1 ≤ t ∧ t ≤ T) ∧
      (∀ j k : J, ∀ tj : ℕ, C j = ↑tj → i.prec.Adj j k →
        ∃ tk : ℕ, C k = ↑tk ∧ tk + i.procTime j ≤ tj) ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ k : K, ∑ j : J, (match C j with
        | ⊥ => 0
        | (u : ℕ) =>
          i.demand j k * ((Finset.Icc (u + 1 - i.procTime j) u ∩ Finset.Icc 1 t).card : ℝ)) ≤
          ∑ u ∈ Finset.Icc 1 t, i.avail u k)) := rfl

@[simp, grind =] theorem isScheduleFeasible_iff [Fintype J] (i : ProjectInstance J K) (T : ℕ)
    (C : J → WithBot ℕ) : IsScheduleFeasible i T C ↔
      (∀ j : J, ∀ t : ℕ, C j = ↑t → i.procTime j ≤ t ∧ 1 ≤ t ∧ t ≤ T) ∧
      (∀ j k : J, ∀ tj : ℕ, C j = ↑tj → i.prec.Adj j k →
        ∃ tk : ℕ, C k = ↑tk ∧ tk + i.procTime j ≤ tj) ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ k : K, ∑ j : J, (match C j with
        | ⊥ => 0
        | (u : ℕ) =>
          i.demand j k * ((Finset.Icc (u + 1 - i.procTime j) u ∩ Finset.Icc 1 t).card : ℝ)) ≤
          ∑ u ∈ Finset.Icc 1 t, i.avail u k) := .rfl

theorem IsScheduleFeasible.bounds [Fintype J] {i : ProjectInstance J K} {T : ℕ}
    {C : J → WithBot ℕ} (hC : IsScheduleFeasible i T C) {j : J} {t : ℕ} (hj : C j = ↑t) :
    i.procTime j ≤ t ∧ 1 ≤ t ∧ t ≤ T := hC.1 j t hj

theorem IsScheduleFeasible.prec_le [Fintype J] {i : ProjectInstance J K} {T : ℕ}
    {C : J → WithBot ℕ} (hC : IsScheduleFeasible i T C) {j k : J} {tj : ℕ} (hj : C j = ↑tj)
    (hjk : i.prec.Adj j k) : ∃ tk : ℕ, C k = ↑tk ∧ tk + i.procTime j ≤ tj := hC.2.1 j k tj hj hjk

theorem IsScheduleFeasible.resources_le [Fintype J] {i : ProjectInstance J K} {T : ℕ}
    {C : J → WithBot ℕ} (hC : IsScheduleFeasible i T C) {t : ℕ} (ht : t ∈ Finset.Icc 1 T)
    (k : K) : ∑ j : J, (match C j with
      | ⊥ => 0
      | (u : ℕ) =>
        i.demand j k * ((Finset.Icc (u + 1 - i.procTime j) u ∩ Finset.Icc 1 t).card : ℝ)) ≤
      ∑ u ∈ Finset.Icc 1 t, i.avail u k := hC.2.2 t ht k

/-- Cumulative resource inequality for a feasible schedule expressed via `activePeriodsUpTo`. -/
theorem IsScheduleFeasible.resources_activePeriodsUpTo_le [Fintype J]
    {inst : ProjectInstance J K} {T : ℕ} {C : J → WithBot ℕ} (hC : IsScheduleFeasible inst T C)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T) (k : K) : ∑ j : J, (match C j with
      | ⊥ => 0 | (u : ℕ) => inst.demand j k * activePeriodsUpTo (inst.procTime j) u t) ≤
      ∑ u ∈ Finset.Icc 1 t, inst.avail u k := by
  refine (le_of_eq ?_).trans (hC.resources_le ht k)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases hCj : C j with | bot => rfl | coe u =>
    dsimp only; rw [activePeriodsUpTo_eq_card_Icc_inter (hC.bounds hCj).1]

/-- Leaving all jobs unscheduled (`⊥`) is schedule-feasible whenever availabilities are ≥ 0. -/
theorem isScheduleFeasible_bot [Fintype J] (inst : ProjectInstance J K) (T : ℕ)
    (hR : ∀ t : ℕ, ∀ k : K, 0 ≤ inst.avail t k) : IsScheduleFeasible inst T (fun _ ↦ ⊥) :=
  ⟨fun _ _ h ↦ absurd h WithBot.bot_ne_coe, fun _ _ _ h _ ↦ absurd h WithBot.bot_ne_coe,
    fun _ _ k ↦ by simpa using Finset.sum_nonneg fun u _ ↦ hR u k⟩

/-- Net present value (NPV) of a completion-time schedule `C : J → WithBot ℕ`. -/
noncomputable def scheduleNPV [Fintype J] (inst : ProjectInstance J K) (C : J → WithBot ℕ) : ℝ :=
  ∑ j : J, match C j with | ⊥ => 0 | (t : ℕ) => inst.revenue j / (1 + inst.discountRate) ^ t

lemma scheduleNPV_def [Fintype J] (inst : ProjectInstance J K) (C : J → WithBot ℕ) :
    scheduleNPV inst C = ∑ j : J, match C j with
      | ⊥ => 0 | (t : ℕ) => inst.revenue j / (1 + inst.discountRate) ^ t := rfl

@[simp] theorem scheduleNPV_bot [Fintype J] (inst : ProjectInstance J K) :
    scheduleNPV inst (fun _ ↦ ⊥) = 0 := by simp [scheduleNPV_def]

/-- Equivalent form of `scheduleNPV` summed over scheduled jobs `C j ≥ 0` on `WithBot ℕ`. -/
theorem scheduleNPV_eq_sum_filter [Fintype J] (inst : ProjectInstance J K) (C : J → WithBot ℕ) :
    scheduleNPV inst C =
      ∑ j ∈ Finset.univ.filter (fun j : J ↦ ((0 : ℕ) : WithBot ℕ) ≤ C j),
        inst.revenue j / (1 + inst.discountRate) ^ (C j).unbotD 0 := by
  rw [scheduleNPV_def, Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ ↦ by cases C j <;> simp

end CompletionSchedules

/-! ### 3. Time-Indexed "At" MIP Formulation `\eqref{eq:Orig}` -/

section OrigMIP
variable {J K : Type*}

/-- Feasibility of a binary time-indexed vector `x : J → ℕ → ℝ` for `\eqref{eq:Orig}` over `T`. -/
def IsOrigFeasibleAt [Fintype J] (inst : ProjectInstance J K) (T : ℕ) (x : J → ℕ → ℝ) : Prop :=
  (∀ j : J, ∀ t : ℕ, Optimization.IsBinary (x j t)) ∧
  (∀ j : J, ∀ t : ℕ, t ∉ Finset.Icc 1 T → x j t = 0) ∧
  (∀ j : J, ∀ t : ℕ, t < inst.procTime j → x j t = 0) ∧
  (∀ j : J, ∑ t ∈ Finset.Icc 1 T, x j t ≤ 1) ∧
  (∀ j k : J, inst.prec.Adj j k → ∀ t ∈ Finset.Icc 1 T,
    ∑ u ∈ Finset.Icc 1 t, x j u ≤ ∑ u ∈ Finset.Icc 1 (t - inst.procTime j), x k u) ∧
  (∀ t ∈ Finset.Icc 1 T, ∀ k : K, ∑ j : J, ∑ u ∈ Finset.Icc 1 (t + inst.procTime j - 1),
    inst.demand j k * activePeriodsUpTo (inst.procTime j) u t * x j u ≤
      ∑ u ∈ Finset.Icc 1 t, inst.avail u k)

lemma isOrigFeasibleAt_def [Fintype J] (i : ProjectInstance J K) (T : ℕ) (x : J → ℕ → ℝ) :
    IsOrigFeasibleAt i T x = ((∀ j t, Optimization.IsBinary (x j t)) ∧
      (∀ j t, t ∉ Finset.Icc 1 T → x j t = 0) ∧ (∀ j t, t < i.procTime j → x j t = 0) ∧
      (∀ j, ∑ t ∈ Finset.Icc 1 T, x j t ≤ 1) ∧ (∀ j k, i.prec.Adj j k → ∀ t ∈ Finset.Icc 1 T,
        ∑ u ∈ Finset.Icc 1 t, x j u ≤ ∑ u ∈ Finset.Icc 1 (t - i.procTime j), x k u) ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ k, ∑ j : J, ∑ u ∈ Finset.Icc 1 (t + i.procTime j - 1),
        i.demand j k * activePeriodsUpTo (i.procTime j) u t * x j u ≤
          ∑ u ∈ Finset.Icc 1 t, i.avail u k)) := rfl

@[simp, grind =] theorem isOrigFeasibleAt_iff [Fintype J] (i : ProjectInstance J K) (T : ℕ)
    (x : J → ℕ → ℝ) : IsOrigFeasibleAt i T x ↔ (∀ j t, Optimization.IsBinary (x j t)) ∧
      (∀ j t, t ∉ Finset.Icc 1 T → x j t = 0) ∧ (∀ j t, t < i.procTime j → x j t = 0) ∧
      (∀ j, ∑ t ∈ Finset.Icc 1 T, x j t ≤ 1) ∧ (∀ j k, i.prec.Adj j k → ∀ t ∈ Finset.Icc 1 T,
        ∑ u ∈ Finset.Icc 1 t, x j u ≤ ∑ u ∈ Finset.Icc 1 (t - i.procTime j), x k u) ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ k, ∑ j : J, ∑ u ∈ Finset.Icc 1 (t + i.procTime j - 1),
        i.demand j k * activePeriodsUpTo (i.procTime j) u t * x j u ≤
          ∑ u ∈ Finset.Icc 1 t, i.avail u k) := .rfl

/-- Feasibility for `\eqref{eq:Orig}` at the instance horizon `inst.horizon`. -/
abbrev IsOrigFeasible [Fintype J] (inst : ProjectInstance J K) (x : J → ℕ → ℝ) : Prop :=
  IsOrigFeasibleAt inst inst.horizon x

theorem IsOrigFeasibleAt.binary [Fintype J] {i : ProjectInstance J K} {T : ℕ} {x : J → ℕ → ℝ}
    (hx : IsOrigFeasibleAt i T x) (j : J) (t : ℕ) : Optimization.IsBinary (x j t) := hx.1 j t
theorem IsOrigFeasibleAt.nonneg [Fintype J] {i : ProjectInstance J K} {T : ℕ} {x : J → ℕ → ℝ}
    (hx : IsOrigFeasibleAt i T x) (j : J) (t : ℕ) : 0 ≤ x j t := (hx.binary j t).nonneg
theorem IsOrigFeasibleAt.le_one [Fintype J] {i : ProjectInstance J K} {T : ℕ} {x : J → ℕ → ℝ}
    (hx : IsOrigFeasibleAt i T x) (j : J) (t : ℕ) : x j t ≤ 1 := (hx.binary j t).le_one
theorem IsOrigFeasibleAt.eq_zero_of_notMem [Fintype J] {i : ProjectInstance J K} {T : ℕ}
    {x : J → ℕ → ℝ} (hx : IsOrigFeasibleAt i T x) (j : J) {t : ℕ} (ht : t ∉ Finset.Icc 1 T) :
    x j t = 0 := hx.2.1 j t ht
theorem IsOrigFeasibleAt.eq_zero_of_lt_procTime [Fintype J] {i : ProjectInstance J K} {T : ℕ}
    {x : J → ℕ → ℝ} (hx : IsOrigFeasibleAt i T x) (j : J) {t : ℕ} (ht : t < i.procTime j) :
    x j t = 0 := hx.2.2.1 j t ht
theorem IsOrigFeasibleAt.sum_le_one [Fintype J] {i : ProjectInstance J K} {T : ℕ} {x : J → ℕ → ℝ}
    (hx : IsOrigFeasibleAt i T x) (j : J) : ∑ t ∈ Finset.Icc 1 T, x j t ≤ 1 := hx.2.2.2.1 j
theorem IsOrigFeasibleAt.prec_le [Fintype J] {i : ProjectInstance J K} {T : ℕ} {x : J → ℕ → ℝ}
    (hx : IsOrigFeasibleAt i T x) {j k : J} (hjk : i.prec.Adj j k) {t : ℕ}
    (ht : t ∈ Finset.Icc 1 T) :
    ∑ u ∈ Finset.Icc 1 t, x j u ≤ ∑ u ∈ Finset.Icc 1 (t - i.procTime j), x k u :=
  hx.2.2.2.2.1 j k hjk t ht
theorem IsOrigFeasibleAt.resources_le [Fintype J] {i : ProjectInstance J K} {T : ℕ}
    {x : J → ℕ → ℝ} (hx : IsOrigFeasibleAt i T x) {t : ℕ} (ht : t ∈ Finset.Icc 1 T) (k : K) :
    ∑ j : J, ∑ u ∈ Finset.Icc 1 (t + i.procTime j - 1),
      i.demand j k * activePeriodsUpTo (i.procTime j) u t * x j u ≤
        ∑ u ∈ Finset.Icc 1 t, i.avail u k := hx.2.2.2.2.2 t ht k

private lemma sum_Icc_activePeriodsUpTo_eq_sum_Icc {p T t : ℕ} {q : ℝ} {f : ℕ → ℝ}
    (hf : ∀ u : ℕ, u ∉ Finset.Icc 1 T → f u = 0) :
    ∑ u ∈ Finset.Icc 1 (t + p - 1), q * activePeriodsUpTo p u t * f u =
      ∑ u ∈ Finset.Icc 1 T, q * activePeriodsUpTo p u t * f u := by
  classical
  refine (Finset.sum_subset Finset.inter_subset_left fun u hu hnot ↦ ?_).symm.trans
    (Finset.sum_subset Finset.inter_subset_right fun u hu hnot ↦ ?_)
  · simp [hf u fun huT ↦ hnot (Finset.mem_inter.mpr ⟨hu, huT⟩)]
  · have hnotP : u ∉ Finset.Icc 1 (t + p - 1) := fun huP ↦ hnot (Finset.mem_inter.mpr ⟨huP, hu⟩)
    rw [Finset.mem_Icc] at hu hnotP; push Not at hnotP
    rw [activePeriodsUpTo_eq_zero_of_lt (hnotP hu.1), mul_zero, zero_mul]

/-- Cumulative resource inequality summed over the full horizon `Finset.Icc 1 T`. -/
theorem IsOrigFeasibleAt.resources_sum_Icc_le [Fintype J] {inst : ProjectInstance J K} {T : ℕ}
    {x : J → ℕ → ℝ} (hx : IsOrigFeasibleAt inst T x) {t : ℕ} (ht : t ∈ Finset.Icc 1 T) (k : K) :
    ∑ j : J, ∑ u ∈ Finset.Icc 1 T,
      inst.demand j k * activePeriodsUpTo (inst.procTime j) u t * x j u ≤
        ∑ u ∈ Finset.Icc 1 t, inst.avail u k :=
  (le_of_eq (Finset.sum_congr rfl fun j _ ↦
    (sum_Icc_activePeriodsUpTo_eq_sum_Icc fun _ hu ↦ hx.eq_zero_of_notMem j hu).symm)).trans
    (hx.resources_le ht k)

/-- Net present value (NPV) objective `\textrm{NPV}(x)` of `\eqref{eq:Orig}` over horizon `T`. -/
noncomputable def origNPVAt [Fintype J] (inst : ProjectInstance J K) (T : ℕ) (x : J → ℕ → ℝ) : ℝ :=
  ∑ j : J, ∑ t ∈ Finset.Icc 1 T, (inst.revenue j / (1 + inst.discountRate) ^ t) * x j t

lemma origNPVAt_def [Fintype J] (inst : ProjectInstance J K) (T : ℕ) (x : J → ℕ → ℝ) :
    origNPVAt inst T x = ∑ j : J, ∑ t ∈ Finset.Icc 1 T,
      (inst.revenue j / (1 + inst.discountRate) ^ t) * x j t := rfl

@[simp] theorem origNPVAt_zero [Fintype J] (inst : ProjectInstance J K) (T : ℕ) :
    origNPVAt inst T (fun _ _ ↦ 0) = 0 := by simp [origNPVAt_def]

/-- Net present value objective at the instance horizon `inst.horizon`. -/
noncomputable abbrev origNPV [Fintype J] (inst : ProjectInstance J K) (x : J → ℕ → ℝ) : ℝ :=
  origNPVAt inst inst.horizon x

/-- Optimality of a feasible solution `x` for `\eqref{eq:Orig}` at horizon `T`. -/
def IsOrigOptimalAt [Fintype J] (inst : ProjectInstance J K) (T : ℕ) (x : J → ℕ → ℝ) : Prop :=
  IsOrigFeasibleAt inst T x ∧
    ∀ y : J → ℕ → ℝ, IsOrigFeasibleAt inst T y → origNPVAt inst T y ≤ origNPVAt inst T x

lemma isOrigOptimalAt_def [Fintype J] (inst : ProjectInstance J K) (T : ℕ) (x : J → ℕ → ℝ) :
    IsOrigOptimalAt inst T x = (IsOrigFeasibleAt inst T x ∧
      ∀ y : J → ℕ → ℝ, IsOrigFeasibleAt inst T y → origNPVAt inst T y ≤ origNPVAt inst T x) := rfl

@[simp, grind =] theorem isOrigOptimalAt_iff [Fintype J] (inst : ProjectInstance J K) (T : ℕ)
    (x : J → ℕ → ℝ) : IsOrigOptimalAt inst T x ↔ IsOrigFeasibleAt inst T x ∧
      ∀ y : J → ℕ → ℝ, IsOrigFeasibleAt inst T y → origNPVAt inst T y ≤ origNPVAt inst T x := .rfl

/-- Optimal objective value of `\eqref{eq:Orig}` over horizon `T`. -/
noncomputable def origOptValueAt [Fintype J] (inst : ProjectInstance J K) (T : ℕ) : ℝ :=
  sSup { v : ℝ | ∃ x : J → ℕ → ℝ, IsOrigFeasibleAt inst T x ∧ origNPVAt inst T x = v }

lemma origOptValueAt_def [Fintype J] (inst : ProjectInstance J K) (T : ℕ) : origOptValueAt inst T =
    sSup { v : ℝ | ∃ x : J → ℕ → ℝ, IsOrigFeasibleAt inst T x ∧ origNPVAt inst T x = v } := rfl

/-- Optimality of `x` at the instance horizon `inst.horizon`. -/
abbrev IsOrigOptimal [Fintype J] (inst : ProjectInstance J K) (x : J → ℕ → ℝ) : Prop :=
  IsOrigOptimalAt inst inst.horizon x

/-- Optimal objective value of `\eqref{eq:Orig}` at the instance horizon `inst.horizon`. -/
noncomputable abbrev origOptValue [Fintype J] (inst : ProjectInstance J K) : ℝ :=
  origOptValueAt inst inst.horizon

/-- Unconditional upper bound on `origNPVAt inst T x` for any feasible `x`. -/
theorem origNPVAt_le_sum_abs_div [Fintype J] {inst : ProjectInstance J K} {T : ℕ}
    {x : J → ℕ → ℝ} (hx : IsOrigFeasibleAt inst T x) :
    origNPVAt inst T x ≤
      ∑ j : J, ∑ t ∈ Finset.Icc 1 T, |inst.revenue j / (1 + inst.discountRate) ^ t| :=
  Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun t _ ↦
    (mul_le_mul_of_nonneg_right (le_abs_self _) (hx.nonneg j t)).trans
      ((mul_le_mul_of_nonneg_left (hx.le_one j t) (abs_nonneg _)).trans_eq (mul_one _))

/-- When `0 ≤ inst.discountRate`, `origNPVAt inst T x` is at most `∑ j, max (inst.revenue j) 0`. -/
theorem origNPVAt_le_sum_max_zero [Fintype J] {inst : ProjectInstance J K} {T : ℕ}
    (hr : 0 ≤ inst.discountRate) {x : J → ℕ → ℝ} (hx : IsOrigFeasibleAt inst T x) :
    origNPVAt inst T x ≤ ∑ j : J, max (inst.revenue j) 0 := by
  rw [origNPVAt_def]; refine Finset.sum_le_sum fun j _ ↦ ?_
  have h1r : ∀ t : ℕ, 1 ≤ (1 + inst.discountRate) ^ t := fun t ↦ one_le_pow₀ (by linarith)
  have hterm : ∀ t ∈ Finset.Icc 1 T,
      (inst.revenue j / (1 + inst.discountRate) ^ t) * x j t ≤ max (inst.revenue j) 0 * x j t :=
    fun t _ ↦ mul_le_mul_of_nonneg_right (by
      by_cases hrev : 0 ≤ inst.revenue j
      · rw [max_eq_left hrev]; exact div_le_self hrev (h1r t)
      · rw [max_eq_right (le_of_not_ge hrev)]
        exact div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hrev)
          (lt_of_lt_of_le zero_lt_one (h1r t)).le) (hx.nonneg j t)
  exact (Finset.sum_le_sum hterm).trans ((Finset.mul_sum (Finset.Icc 1 T) (fun t ↦ x j t)
    (max (inst.revenue j) 0)).symm ▸ (mul_le_mul_of_nonneg_left (hx.sum_le_one j)
    (le_max_right _ _)).trans_eq (mul_one _))

/-- The set of achievable `origNPVAt` values is bounded above. -/
theorem origNPVAt_bddAbove [Fintype J] (inst : ProjectInstance J K) (T : ℕ) :
    BddAbove { v : ℝ | ∃ x : J → ℕ → ℝ, IsOrigFeasibleAt inst T x ∧ origNPVAt inst T x = v } :=
  ⟨_, by rintro v ⟨x, hx, rfl⟩; exact origNPVAt_le_sum_abs_div hx⟩

/-- Every feasible solution has objective value at most `origOptValueAt inst T`. -/
theorem origNPVAt_le_origOptValueAt [Fintype J] {inst : ProjectInstance J K} {T : ℕ}
    {x : J → ℕ → ℝ} (hx : IsOrigFeasibleAt inst T x) :
    origNPVAt inst T x ≤ origOptValueAt inst T :=
  le_csSup (origNPVAt_bddAbove inst T) ⟨x, hx, rfl⟩

/-- Any optimal solution attains `origOptValueAt inst T`. -/
theorem IsOrigOptimalAt.origNPVAt_eq_origOptValueAt [Fintype J] {inst : ProjectInstance J K}
    {T : ℕ} {x : J → ℕ → ℝ} (hx : IsOrigOptimalAt inst T x) :
    origNPVAt inst T x = origOptValueAt inst T :=
  le_antisymm (origNPVAt_le_origOptValueAt hx.1)
    (csSup_le ⟨origNPVAt inst T x, x, hx.1, rfl⟩ fun _ ⟨y, hy, heq⟩ ↦ heq ▸ hx.2 y hy)

/-- A feasible solution is optimal iff its objective equals `origOptValueAt inst T`. -/
theorem isOrigOptimalAt_iff_eq_origOptValueAt [Fintype J] {inst : ProjectInstance J K} {T : ℕ}
    {x : J → ℕ → ℝ} (hx : IsOrigFeasibleAt inst T x) :
    IsOrigOptimalAt inst T x ↔ origNPVAt inst T x = origOptValueAt inst T :=
  ⟨IsOrigOptimalAt.origNPVAt_eq_origOptValueAt,
    fun heq ↦ ⟨hx, fun _ hy ↦ (origNPVAt_le_origOptValueAt hy).trans heq.symm.le⟩⟩

/-- Leaving all jobs unscheduled (`x = 0`) is feasible whenever fresh availabilities are ≥ 0. -/
theorem zero_isOrigFeasibleAt [Fintype J] (inst : ProjectInstance J K) (T : ℕ)
    (hR : ∀ t : ℕ, ∀ k : K, 0 ≤ inst.avail t k) : IsOrigFeasibleAt inst T (fun _ _ ↦ 0) :=
  ⟨fun _ _ ↦ Optimization.isBinary_zero, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ ↦ by simp,
    fun _ _ _ _ _ ↦ by simp, fun _ _ k ↦ by simpa using Finset.sum_nonneg fun u _ ↦ hR u k⟩

/-- Whenever `\eqref{eq:Orig}` has at least one feasible solution, an optimal solution exists. -/
theorem exists_isOrigOptimalAt_of_nonempty [Fintype J] {inst : ProjectInstance J K} {T : ℕ}
    (hne : ∃ x : J → ℕ → ℝ, IsOrigFeasibleAt inst T x) :
    ∃ x : J → ℕ → ℝ, IsOrigOptimalAt inst T x := by
  classical
  let enc : { x : J → ℕ → ℝ // IsOrigFeasibleAt inst T x } →
      (J × { t : ℕ // t ∈ Finset.Icc 1 T }) → Bool := fun x p ↦ decide (x.1 p.1 p.2.1 = 1)
  have henc_inj : Function.Injective enc := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy; apply Subtype.ext; ext j t; dsimp only
    by_cases ht : t ∈ Finset.Icc 1 T
    · have hdec : decide (x j t = 1) = decide (y j t = 1) := congr_fun hxy (j, ⟨t, ht⟩)
      have hiff : x j t = 1 ↔ y j t = 1 :=
        eq_iff_iff.mp (by simpa only [decide_eq_true_iff] using congrArg (· = true) hdec)
      rcases hx.binary j t with h0 | h1 <;> rcases hy.binary j t with k0 | k1 <;> simp_all
    · rw [hx.eq_zero_of_notMem j ht, hy.eq_zero_of_notMem j ht]
  let _ : Finite { x : J → ℕ → ℝ // IsOrigFeasibleAt inst T x } := Finite.of_injective enc henc_inj
  have hS_fin : (Set.range (fun x : { x : J → ℕ → ℝ // IsOrigFeasibleAt inst T x } ↦
      origNPVAt inst T x.1)).Finite := Set.finite_range _
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨v_max, hv_mem, hv_max⟩ := hS_fin.toFinset.exists_max_image id
    ⟨origNPVAt inst T x₀, hS_fin.mem_toFinset.mpr ⟨⟨x₀, hx₀⟩, rfl⟩⟩
  obtain ⟨⟨x_opt, hx_opt⟩, hx_eq⟩ := hS_fin.mem_toFinset.mp hv_mem
  exact ⟨x_opt, hx_opt, fun y hy ↦
    (hv_max (origNPVAt inst T y) (hS_fin.mem_toFinset.mpr ⟨⟨y, hy⟩, rfl⟩)).trans_eq hx_eq.symm⟩

/-- Whenever fresh availabilities are nonnegative, `\eqref{eq:Orig}` attains its optimal value. -/
theorem exists_isOrigOptimalAt [Fintype J] (inst : ProjectInstance J K) (T : ℕ)
    (hR : ∀ t : ℕ, ∀ k : K, 0 ≤ inst.avail t k) : ∃ x : J → ℕ → ℝ, IsOrigOptimalAt inst T x :=
  exists_isOrigOptimalAt_of_nonempty ⟨fun _ _ ↦ 0, zero_isOrigFeasibleAt inst T hR⟩

/-- Whenever fresh availabilities are nonnegative, `0 ≤ origOptValueAt inst T`. -/
theorem origOptValueAt_nonneg [Fintype J] (inst : ProjectInstance J K) (T : ℕ)
    (hR : ∀ t : ℕ, ∀ k : K, 0 ≤ inst.avail t k) : 0 ≤ origOptValueAt inst T :=
  (origNPVAt_zero inst T).symm.trans_le
    (origNPVAt_le_origOptValueAt (zero_isOrigFeasibleAt inst T hR))

end OrigMIP

/-! ### 4. Schedule–MIP Equivalence -/

section ScheduleEquivalence
variable {J K : Type*}

/-- Convert a completion-time schedule `C : J → WithBot ℕ` to binary time-indexed variables
`x_{jt} ∈ {0, 1}` indicating whether job `j` finishes at time `t`. -/
def scheduleToBin (C : J → WithBot ℕ) (j : J) (t : ℕ) : ℝ := if C j = ↑t then 1 else 0

lemma scheduleToBin_def (C : J → WithBot ℕ) (j : J) (t : ℕ) :
    scheduleToBin C j t = if C j = ↑t then 1 else 0 := rfl

@[simp] theorem scheduleToBin_of_eq {C : J → WithBot ℕ} {j : J} {t : ℕ} (h : C j = ↑t) :
    scheduleToBin C j t = 1 := by rw [scheduleToBin_def]; simp [h]

@[simp] theorem scheduleToBin_of_ne {C : J → WithBot ℕ} {j : J} {t : ℕ} (h : C j ≠ ↑t) :
    scheduleToBin C j t = 0 := by rw [scheduleToBin_def]; simp [h]

theorem isBinary_scheduleToBin (C : J → WithBot ℕ) (j : J) (t : ℕ) :
    Optimization.IsBinary (scheduleToBin C j t) := by
  rw [scheduleToBin_def]; exact Optimization.isBinary_ite (C j = ↑t)

@[simp] theorem scheduleToBin_eq_one_iff (C : J → WithBot ℕ) (j : J) (t : ℕ) :
    scheduleToBin C j t = 1 ↔ C j = ↑t := by
  rw [scheduleToBin_def]; split_ifs with h
  · simp [h]
  · exact ⟨fun h01 ↦ by norm_num at h01, fun heq ↦ (h heq).elim⟩

@[simp] theorem scheduleToBin_eq_zero_iff (C : J → WithBot ℕ) (j : J) (t : ℕ) :
    scheduleToBin C j t = 0 ↔ C j ≠ ↑t := by
  rw [scheduleToBin_def]; split_ifs with h
  · exact ⟨fun h10 ↦ by norm_num at h10, fun hne ↦ (hne h).elim⟩
  · simp [h]

/-- Convert a binary time-indexed vector `x : J → ℕ → ℝ` over horizon `T` back to a completion-time
schedule `C : J → WithBot ℕ`. -/
noncomputable def binToSchedule (T : ℕ) (x : J → ℕ → ℝ) (j : J) : WithBot ℕ :=
  @dite _ (∃ t ∈ Finset.Icc 1 T, x j t = 1) (Classical.propDecidable _)
    (fun h ↦ ↑(Classical.choose h)) (fun _ ↦ ⊥)

lemma binToSchedule_def (T : ℕ) (x : J → ℕ → ℝ) (j : J) : binToSchedule T x j =
    @dite _ (∃ t ∈ Finset.Icc 1 T, x j t = 1) (Classical.propDecidable _)
      (fun h ↦ ↑(Classical.choose h)) (fun _ ↦ ⊥) := rfl

/-- `binToSchedule T x j = ⊥` iff no `t ∈ Finset.Icc 1 T` satisfies `x j t = 1`. -/
theorem binToSchedule_eq_bot_iff (T : ℕ) (x : J → ℕ → ℝ) (j : J) :
    binToSchedule T x j = ⊥ ↔ ¬ ∃ t ∈ Finset.Icc 1 T, x j t = 1 := by
  rw [binToSchedule_def]; split_ifs with h
  · exact ⟨fun heq ↦ absurd heq WithBot.coe_ne_bot, fun hn ↦ (hn h).elim⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- If `t ∈ Icc 1 T` is the unique index with `x j t = 1`, `binToSchedule T x j = ↑t`. -/
theorem binToSchedule_eq_coe_of_unique {T : ℕ} {x : J → ℕ → ℝ} {j : J} {t : ℕ}
    (ht : t ∈ Finset.Icc 1 T) (hxt : x j t = 1)
    (huniq : ∀ u ∈ Finset.Icc 1 T, x j u = 1 → u = t) : binToSchedule T x j = ↑t := by
  rw [binToSchedule_def]; split_ifs with h
  · have hspec := Classical.choose_spec h; rw [huniq (Classical.choose h) hspec.1 hspec.2]
  · exact absurd ⟨t, ht, hxt⟩ h

/-- Under binary integrality and `∑_{t=1}^T f t ≤ 1`, at most one `t ∈ Icc 1 T` can equal `1`. -/
theorem unique_one_of_sum_le_one {T : ℕ} {f : ℕ → ℝ}
    (hbin : ∀ t ∈ Finset.Icc 1 T, Optimization.IsBinary (f t))
    (hsum : ∑ t ∈ Finset.Icc 1 T, f t ≤ 1) {t₁ t₂ : ℕ} (ht₁ : t₁ ∈ Finset.Icc 1 T)
    (ht₂ : t₂ ∈ Finset.Icc 1 T) (hf₁ : f t₁ = 1) (hf₂ : f t₂ = 1) : t₁ = t₂ := by
  by_contra hne
  have hsub : ({t₁, t₂} : Finset ℕ) ⊆ Finset.Icc 1 T := fun u hu ↦
    (Finset.mem_insert.mp hu).elim (· ▸ ht₁) (fun h ↦ (Finset.mem_singleton.mp h) ▸ ht₂)
  have h2 : (2 : ℝ) ≤ ∑ t ∈ Finset.Icc 1 T, f t := by
    calc (2 : ℝ) = f t₁ + f t₂ := by rw [hf₁, hf₂]; norm_num
      _ = ∑ t ∈ ({t₁, t₂} : Finset ℕ), f t := (Finset.sum_pair hne).symm
      _ ≤ ∑ t ∈ Finset.Icc 1 T, f t :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun u hu _ ↦ (hbin u hu).nonneg
  linarith

/-- Under binary integrality and `\eqref{eq:OrigOnce}`, `binToSchedule T x j = ↑t` holds iff
`t ∈ Finset.Icc 1 T` and `x j t = 1`. -/
theorem binToSchedule_eq_coe_iff_of_sum_le_one {T : ℕ} {x : J → ℕ → ℝ} {j : J}
    (hbin : ∀ t ∈ Finset.Icc 1 T, Optimization.IsBinary (x j t))
    (hsum : ∑ t ∈ Finset.Icc 1 T, x j t ≤ 1) (t : ℕ) :
    binToSchedule T x j = ↑t ↔ t ∈ Finset.Icc 1 T ∧ x j t = 1 := by
  refine ⟨fun heq ↦ ?_, fun ⟨ht, hxt⟩ ↦
    binToSchedule_eq_coe_of_unique ht hxt fun u hu hxu ↦
      unique_one_of_sum_le_one hbin hsum hu ht hxu hxt⟩
  rw [binToSchedule_def] at heq; split_ifs at heq with h
  · have hspec := Classical.choose_spec h
    have hch : Classical.choose h = t := WithBot.coe_eq_coe.mp heq; rwa [← hch]
  · exact absurd heq WithBot.bot_ne_coe

/-- Left-inverse property: `scheduleToBin (binToSchedule T x) = x`. -/
theorem scheduleToBin_binToSchedule {T : ℕ} {x : J → ℕ → ℝ}
    (hbin : ∀ j : J, ∀ t : ℕ, Optimization.IsBinary (x j t))
    (hsupp : ∀ j : J, ∀ t : ℕ, t ∉ Finset.Icc 1 T → x j t = 0)
    (hsum : ∀ j : J, ∑ t ∈ Finset.Icc 1 T, x j t ≤ 1) :
    scheduleToBin (binToSchedule T x) = x := by
  ext j t; by_cases ht : t ∈ Finset.Icc 1 T
  · have hiff := binToSchedule_eq_coe_iff_of_sum_le_one (fun u _ ↦ hbin j u) (hsum j) t
    rcases hbin j t with hx0 | hx1
    · rw [hx0, scheduleToBin_eq_zero_iff]; intro hc
      have h1 := (hiff.mp hc).2; rw [hx0] at h1; norm_num at h1
    · rw [hx1, scheduleToBin_eq_one_iff]; exact hiff.mpr ⟨ht, hx1⟩
  · rw [hsupp j t ht, scheduleToBin_eq_zero_iff]; intro hcoe
    exact ht ((binToSchedule_eq_coe_iff_of_sum_le_one (fun u _ ↦ hbin j u) (hsum j) t).mp hcoe).1

/-- Right-inverse property on schedules supported on `Finset.Icc 1 T`. -/
theorem binToSchedule_scheduleToBin {T : ℕ} {C : J → WithBot ℕ}
    (hC : ∀ j : J, ∀ t : ℕ, C j = ↑t → 1 ≤ t ∧ t ≤ T) :
    binToSchedule T (scheduleToBin C) = C := by
  ext j; cases hCj : C j with
  | bot => rw [binToSchedule_eq_bot_iff]; rintro ⟨t, -, ht1⟩
           rw [scheduleToBin_eq_one_iff, hCj] at ht1; exact WithBot.bot_ne_coe ht1
  | coe t => refine binToSchedule_eq_coe_of_unique (Finset.mem_Icc.mpr (hC j t hCj))
               (scheduleToBin_of_eq hCj) fun u _ hu1 ↦ by
               rw [scheduleToBin_eq_one_iff, hCj] at hu1; exact (WithBot.coe_eq_coe.mp hu1).symm

private lemma sum_Icc_scheduleToBin_eq_zero_of_bot {C : J → WithBot ℕ} {j : J}
    (hCj : C j = ⊥) (s : Finset ℕ) : ∑ u ∈ s, scheduleToBin C j u = 0 :=
  Finset.sum_eq_zero fun _ _ ↦ scheduleToBin_of_ne (by rw [hCj]; exact WithBot.bot_ne_coe)

private lemma sum_Icc_scheduleToBin_eq_one_of_mem {C : J → WithBot ℕ} {j : J} {t₀ : ℕ}
    (hCj : C j = ↑t₀) {s : Finset ℕ} (ht₀ : t₀ ∈ s) : ∑ u ∈ s, scheduleToBin C j u = 1 :=
  (Finset.sum_eq_single t₀ (fun _ _ hne ↦ scheduleToBin_of_ne (by
    rw [hCj]; exact fun h ↦ hne (WithBot.coe_eq_coe.mp h).symm))
    (fun hn ↦ (hn ht₀).elim)).trans (scheduleToBin_of_eq hCj)

private lemma sum_Icc_scheduleToBin_active {C : J → WithBot ℕ} {j : J} {p t : ℕ} {q : ℝ}
    (hge1 : ∀ u : ℕ, C j = ↑u → 1 ≤ u) :
    ∑ u ∈ Finset.Icc 1 (t + p - 1), q * activePeriodsUpTo p u t * scheduleToBin C j u =
      match C j with | ⊥ => 0 | (u : ℕ) => q * activePeriodsUpTo p u t := by
  cases hCj : C j with
  | bot =>
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [scheduleToBin_of_ne (by rw [hCj]; exact WithBot.bot_ne_coe), mul_zero]
  | coe u₀ =>
    dsimp only; have hu₀_ge1 : 1 ≤ u₀ := hge1 u₀ hCj
    by_cases hu₀_mem : u₀ ∈ Finset.Icc 1 (t + p - 1)
    · refine (Finset.sum_eq_single u₀ (fun u _ hne ↦ by
        have hne' : C j ≠ ↑u := by rw [hCj]; exact fun h ↦ hne (WithBot.coe_eq_coe.mp h).symm
        rw [scheduleToBin_of_ne hne', mul_zero]) (fun hn ↦ (hn hu₀_mem).elim)).trans ?_
      rw [scheduleToBin_of_eq hCj, mul_one]
    · rw [Finset.mem_Icc] at hu₀_mem; push Not at hu₀_mem
      rw [activePeriodsUpTo_eq_zero_of_lt (hu₀_mem hu₀_ge1), mul_zero]
      exact Finset.sum_eq_zero fun v hv ↦ by
        have hne : C j ≠ ↑v := by
          rw [hCj]; intro h; have hv_eq : u₀ = v := WithBot.coe_eq_coe.mp h
          have hv_le := (Finset.mem_Icc.mp hv).2; have hlt := hu₀_mem hu₀_ge1
          rw [hv_eq] at hlt; omega
        rw [scheduleToBin_of_ne hne, mul_zero]

/-- Equivalence between `IsOrigFeasibleAt inst T (scheduleToBin C)` and
`IsScheduleFeasible inst T C`. -/
theorem isOrigFeasibleAt_scheduleToBin_iff [Fintype J] {inst : ProjectInstance J K} {T : ℕ}
    {C : J → WithBot ℕ} :
    IsOrigFeasibleAt inst T (scheduleToBin C) ↔ IsScheduleFeasible inst T C := by
  constructor
  · intro hx
    have hbounds : ∀ j : J, ∀ t : ℕ, C j = ↑t → inst.procTime j ≤ t ∧ 1 ≤ t ∧ t ≤ T := by
      intro j t hCj; have h1 : scheduleToBin C j t = 1 := scheduleToBin_of_eq hCj
      refine ⟨(by by_contra hlt; have h0 := hx.eq_zero_of_lt_procTime j (not_le.mp hlt)
                  rw [h1] at h0; norm_num at h0),
        Finset.mem_Icc.mp (by by_contra hn; have h0 := hx.eq_zero_of_notMem j hn
                              rw [h1] at h0; norm_num at h0)⟩
    refine ⟨hbounds, fun j k tj hCj hjk ↦ ?_, fun t ht k ↦ ?_⟩
    · have ht : tj ∈ Finset.Icc 1 T :=
        Finset.mem_Icc.mpr ⟨(hbounds j tj hCj).2.1, (hbounds j tj hCj).2.2⟩
      have h1_le : (1 : ℝ) ≤ ∑ u ∈ Finset.Icc 1 tj, scheduleToBin C j u :=
        (sum_Icc_scheduleToBin_eq_one_of_mem hCj
          (Finset.mem_Icc.mpr ⟨(hbounds j tj hCj).2.1, le_rfl⟩)).ge
      obtain ⟨tk, htk_mem, htk_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (lt_of_lt_of_le zero_lt_one (h1_le.trans (hx.prec_le hjk ht))).ne'
      have hCk : C k = ↑tk := by by_contra hne; exact htk_ne (scheduleToBin_of_ne hne)
      exact ⟨tk, hCk, by have := (Finset.mem_Icc.mp htk_mem).2; have := (hbounds j tj hCj).1; omega⟩
    · refine (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)).trans (hx.resources_le ht k)
      rw [sum_Icc_scheduleToBin_active (fun u hu ↦ (hbounds j u hu).2.1)]
      cases hCj : C j with | bot => rfl | coe u₀ =>
        dsimp only; rw [activePeriodsUpTo_eq_card_Icc_inter (hbounds j u₀ hCj).1]
  · intro hC; refine ⟨fun j t ↦ isBinary_scheduleToBin C j t,
      fun j t ht ↦ (scheduleToBin_eq_zero_iff C j t).mpr fun hCj ↦
        ht (Finset.mem_Icc.mpr ⟨(hC.bounds hCj).2.1, (hC.bounds hCj).2.2⟩),
      fun j t ht ↦ (scheduleToBin_eq_zero_iff C j t).mpr fun hCj ↦
        absurd (hC.bounds hCj).1 (not_le.mpr ht),
      fun j ↦ ?_, fun j k hjk t _ ↦ ?_,
      fun t ht k ↦ (le_of_eq (Finset.sum_congr rfl fun j _ ↦
        sum_Icc_scheduleToBin_active (fun u hu ↦ (hC.bounds hu).2.1))).trans
        (hC.resources_activePeriodsUpTo_le ht k)⟩
    · cases hCj : C j with
      | bot => rw [sum_Icc_scheduleToBin_eq_zero_of_bot hCj]; exact zero_le_one
      | coe t₀ => exact (sum_Icc_scheduleToBin_eq_one_of_mem hCj
          (Finset.mem_Icc.mpr ⟨(hC.bounds hCj).2.1, (hC.bounds hCj).2.2⟩)).le
    · cases hCj : C j with
      | bot => rw [sum_Icc_scheduleToBin_eq_zero_of_bot hCj]
               exact Finset.sum_nonneg fun u _ ↦ (isBinary_scheduleToBin C k u).nonneg
      | coe tj =>
        by_cases htjt : tj ≤ t
        · obtain ⟨tk, hCk, _⟩ := hC.prec_le hCj hjk
          rw [sum_Icc_scheduleToBin_eq_one_of_mem hCj
            (Finset.mem_Icc.mpr ⟨(hC.bounds hCj).2.1, htjt⟩)]
          exact (scheduleToBin_of_eq hCk).symm.trans_le (Finset.single_le_sum
            (fun u _ ↦ (isBinary_scheduleToBin C k u).nonneg)
            (Finset.mem_Icc.mpr ⟨(hC.bounds hCk).2.1, by have := (hC.bounds hCj).1; omega⟩))
        · rw [Finset.sum_eq_zero fun u hu ↦ scheduleToBin_of_ne (by
            rw [hCj]; exact fun h ↦
              htjt ((WithBot.coe_eq_coe.mp h).symm ▸ (Finset.mem_Icc.mp hu).2))]
          exact Finset.sum_nonneg fun u _ ↦ (isBinary_scheduleToBin C k u).nonneg

/-- If `x` is MIP-feasible, `binToSchedule T x` is schedule-feasible. -/
theorem isScheduleFeasible_binToSchedule_of_isOrigFeasibleAt [Fintype J]
    {inst : ProjectInstance J K} {T : ℕ} {x : J → ℕ → ℝ} (hx : IsOrigFeasibleAt inst T x) :
    IsScheduleFeasible inst T (binToSchedule T x) := by
  rw [← isOrigFeasibleAt_scheduleToBin_iff]
  rwa [scheduleToBin_binToSchedule hx.binary (fun j _ ht ↦ hx.eq_zero_of_notMem j ht)
    hx.sum_le_one]

/-- Explicit bijection between feasible completion-time schedules and feasible binary time-indexed
solutions of `\eqref{eq:Orig}`. -/
noncomputable def scheduleEquivOrigFeasibleAt [Fintype J]
    (inst : ProjectInstance J K) (T : ℕ) :
    { C : J → WithBot ℕ // IsScheduleFeasible inst T C } ≃
      { x : J → ℕ → ℝ // IsOrigFeasibleAt inst T x } where
  toFun C := ⟨scheduleToBin C.1, isOrigFeasibleAt_scheduleToBin_iff.mpr C.2⟩
  invFun x := ⟨binToSchedule T x.1, isScheduleFeasible_binToSchedule_of_isOrigFeasibleAt x.2⟩
  left_inv C := Subtype.ext (binToSchedule_scheduleToBin fun _ _ h ↦
    ⟨(C.2.bounds h).2.1, (C.2.bounds h).2.2⟩)
  right_inv x := Subtype.ext (scheduleToBin_binToSchedule x.2.binary
    (fun j _ ht ↦ x.2.eq_zero_of_notMem j ht) x.2.sum_le_one)

@[simp] theorem scheduleEquivOrigFeasibleAt_apply [Fintype J]
    (inst : ProjectInstance J K) (T : ℕ)
    (C : { C : J → WithBot ℕ // IsScheduleFeasible inst T C }) :
    (scheduleEquivOrigFeasibleAt inst T C).1 = scheduleToBin C.1 := rfl

@[simp] theorem scheduleEquivOrigFeasibleAt_symm_apply [Fintype J]
    (inst : ProjectInstance J K) (T : ℕ) (x : { x : J → ℕ → ℝ // IsOrigFeasibleAt inst T x }) :
    ((scheduleEquivOrigFeasibleAt inst T).symm x).1 = binToSchedule T x.1 := rfl

/-- Value preservation from `scheduleNPV` to `origNPVAt` under `scheduleToBin`. -/
theorem origNPVAt_scheduleToBin [Fintype J] (inst : ProjectInstance J K) {T : ℕ}
    {C : J → WithBot ℕ} (hC : ∀ j : J, ∀ t : ℕ, C j = ↑t → 1 ≤ t ∧ t ≤ T) :
    origNPVAt inst T (scheduleToBin C) = scheduleNPV inst C := by
  rw [origNPVAt_def, scheduleNPV_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases hCj : C j with
  | bot =>
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [scheduleToBin_of_ne (by rw [hCj]; exact WithBot.bot_ne_coe), mul_zero]
  | coe t₀ =>
    dsimp only; have ht₀ : t₀ ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr (hC j t₀ hCj)
    refine (Finset.sum_eq_single t₀ (fun t _ hne ↦ by
      have hne' : C j ≠ ↑t := by rw [hCj]; exact fun h ↦ hne (WithBot.coe_eq_coe.mp h).symm
      rw [scheduleToBin_of_ne hne', mul_zero]) (fun hn ↦ (hn ht₀).elim)).trans ?_
    rw [scheduleToBin_of_eq hCj, mul_one]

/-- Value preservation for any feasible completion-time schedule `C`. -/
theorem origNPVAt_scheduleToBin_of_feasible [Fintype J] {inst : ProjectInstance J K} {T : ℕ}
    {C : J → WithBot ℕ} (hC : IsScheduleFeasible inst T C) :
    origNPVAt inst T (scheduleToBin C) = scheduleNPV inst C :=
  origNPVAt_scheduleToBin inst fun _ _ h ↦ ⟨(hC.bounds h).2.1, (hC.bounds h).2.2⟩

/-- Value preservation from `origNPVAt` to `scheduleNPV` under `binToSchedule`. -/
theorem scheduleNPV_binToSchedule [Fintype J] {inst : ProjectInstance J K} {T : ℕ}
    {x : J → ℕ → ℝ} (hx : IsOrigFeasibleAt inst T x) :
    scheduleNPV inst (binToSchedule T x) = origNPVAt inst T x := by
  have hfeq := isScheduleFeasible_binToSchedule_of_isOrigFeasibleAt hx
  rw [← origNPVAt_scheduleToBin_of_feasible hfeq,
    scheduleToBin_binToSchedule hx.binary (fun j _ ht ↦ hx.eq_zero_of_notMem j ht) hx.sum_le_one]

end ScheduleEquivalence

end Papers.arxiv_2209_02029
