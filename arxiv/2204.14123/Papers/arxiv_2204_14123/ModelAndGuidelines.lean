module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongdong Liu, Bin Li, Zizhan Zheng, Y.
   Thomas Hou, Bo Ji, "Towards Optimal Tradeoff Between Data Freshness and Update Cost in
   Information-update Systems", arXiv:2204.14123 (v2), https://arxiv.org/abs/2204.14123, DOI:
   https://doi.org/10.1109/JIOT.2023.3234872. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_14123.SystemModel
import Mathlib.Tactic

/-!
# Guidelines for Update Policy Design: Reactive and Capped Reactive Policies

This module formalizes the two policy design guidelines reducing online policies $\Pi$ to reactive
policies $\Pi^R$ and capped reactive policies $\Pi^{R+}$ (Section IV), and their sample-path
dominance proofs (Appendices A and B) from `arXiv:2204.14123v2`. All results are proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_14123.IsReactiveSchedule`, `Papers.arxiv_2204_14123.IsReactivePolicy`,
  `Papers.arxiv_2204_14123.requestDecision`, `Papers.arxiv_2204_14123.reactifySchedule`, and
  `Papers.arxiv_2204_14123.reactifyPolicy`: reactive policies $\Pi^R$ (Eq. (6)), request decision
  indicator $I_j^\pi$, per-request cost decomposition, constructive reactive modification
  (Appendix A), sample-path dominance (`totalCost_reactifySchedule_le`), strict improvement
  examples, and Lemma 1 (`reactive_policy_sufficient`).
* `Papers.arxiv_2204_14123.IsCappedReactiveSchedule`,
  `Papers.arxiv_2204_14123.IsCappedReactivePolicy`, `Papers.arxiv_2204_14123.deltaStar`,
  `Papers.arxiv_2204_14123.capReactiveSchedule`, `Papers.arxiv_2204_14123.capReactivePolicy`,
  and `Papers.arxiv_2204_14123.toCappedReactivePolicy`: capped reactive policies $\Pi^{R+}$,
  smallest AoI threshold $\Delta^*$ (Eq. (7)), constructive capped reactive modification
  (Appendix B), sample-path dominance (`totalCost_capReactiveSchedule_le`), strict improvement
  (`totalCost_capReactiveSchedule_lt`), Lemma 2 (`capped_reactive_policy_sufficient`), and the
  combined reduction from $\Pi$ to $\Pi^{R+}$ (Eq. (8)).

## Source correspondence

* Section IV-A (`sec:algDesign`, `sec:algDesign_reactive`), Eq. (6), Lemma 1
  (`lemma:reactive_policy_sufficient`), Appendix A (`appendix:reactive_policy_proof`), and Fig. 4
  (`fig:reactive_policy`): `IsReactiveSchedule`, `IsReactivePolicy`, `requestDecision`,
  `totalCost_eq_sum_requests_of_isReactiveSchedule`, `reactifySchedule`, `reactifyPolicy`,
  `aoi_reactifySchedule_le_at_request`, `updateCount_reactifySchedule_le`,
  `totalCost_reactifySchedule_le`, `reactive_policy_sufficient`.
* Section IV-B, Eqs. (7)–(8) (`eq:smallest_s`, `eq:optformula3`), Lemma 2 (`lemma:r+`), Appendix B
  (`appendix:capped_reactive_policy_proof`), Fig. 3 (`fig:policies_relation`), and Fig. 5
  (`fig:capped_reactive_policy`): `IsCappedReactiveSchedule`, `IsCappedReactivePolicy`,
  `deltaStar`, `capReactiveSchedule`, `capReactivePolicy`, `aoi_capReactiveSchedule_le`,
  `preAoi_capReactiveSchedule_le`, `totalCost_capReactiveSchedule_le`,
  `capped_reactive_policy_sufficient`, `online_capped_reactive_policy_sufficient`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_14123

/-! ### Section IV-A & Appendix A: Guideline 1 — Reactive Policies ($\Pi^R$) -/

/-- An update schedule `u : ℕ → Bool` is reactive with respect to `req` if it never updates at
slot `0` and only updates at request arrival times `req.r j` (`j ≥ 1`). -/
def IsReactiveSchedule (req : RequestStream) (u : ℕ → Bool) : Prop :=
  u 0 = false ∧ ∀ t ≥ 1, u t = true → ∃ j ≥ 1, req.r j = t

theorem isReactiveSchedule_iff (req : RequestStream) (u : ℕ → Bool) :
    IsReactiveSchedule req u ↔
      u 0 = false ∧ ∀ t ≥ 1, u t = true → ∃ j ≥ 1, req.r j = t := by rfl

theorem IsReactiveSchedule.zero {req : RequestStream} {u : ℕ → Bool}
    (h : IsReactiveSchedule req u) : u 0 = false :=
  h.1

theorem IsReactiveSchedule.arrival {req : RequestStream} {u : ℕ → Bool}
    (h : IsReactiveSchedule req u) {t : ℕ} (ht : 1 ≤ t) (hut : u t = true) :
    ∃ j ≥ 1, req.r j = t :=
  h.2 t ht hut

/-- A policy `π` is reactive (`π ∈ Π^R`) if `π req` is a reactive schedule for every request
stream `req`. -/
def IsReactivePolicy (π : Policy) : Prop :=
  ∀ req, IsReactiveSchedule req (π req)

theorem isReactivePolicy_iff (π : Policy) :
    IsReactivePolicy π ↔ ∀ req, IsReactiveSchedule req (π req) := by rfl

/-- Request-arrival decision indicator $I_j^\pi$: whether policy `π` updates the data upon
receiving the `j`-th request at time `req.r j`. -/
def requestDecision (π : Policy) (req : RequestStream) (j : ℕ) : Bool :=
  π req (req.r j)

@[simp]
theorem requestDecision_apply (π : Policy) (req : RequestStream) (j : ℕ) :
    requestDecision π req j = π req (req.r j) := by rfl

theorem isReactiveSchedule_iff_imp_isArrivalTime (req : RequestStream) (u : ℕ → Bool) :
    IsReactiveSchedule req u ↔ ∀ t, u t = true → req.isArrivalTime t = true := by
  constructor
  · rintro ⟨hu0, hut⟩ t ht
    cases t with
    | zero => rw [hu0] at ht; cases ht
    | succ t =>
      rw [req.isArrivalTime_eq_true_iff]
      exact hut (t + 1) (Nat.succ_pos t) ht
  · intro h
    refine ⟨?_, fun t _ hut ↦ (req.isArrivalTime_eq_true_iff t).1 (h t hut)⟩
    by_contra hu0
    have hu0' : u 0 = true := Bool.eq_true_of_not_eq_false hu0
    have harr := h 0 hu0'
    simp at harr

/-- For a reactive schedule `u`, the number of updates in `[1, r_N]` equals the number of request
arrivals `j ∈ [1, N]` at which `u (req.r j) = true`. -/
theorem updateCount_eq_card_filter_requests {req : RequestStream} {u : ℕ → Bool}
    (hreact : IsReactiveSchedule req u) (N : ℕ) :
    updateCount u req N = ((Finset.Icc 1 N).filter (fun j ↦ u (req.r j) = true)).card := by
  rw [updateCount_def]
  have himg :
      (Finset.Icc 1 (req.r N)).filter (fun t ↦ u t = true) =
        ((Finset.Icc 1 N).filter (fun j ↦ u (req.r j) = true)).image req.r := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨ht1, htrN⟩, hut⟩
      obtain ⟨j, hj1, rfl⟩ := hreact.2 t ht1 hut
      exact ⟨j, ⟨⟨hj1, req.r_le_iff.1 htrN⟩, hut⟩, rfl⟩
    · rintro ⟨j, ⟨⟨hj1, hjN⟩, huj⟩, rfl⟩
      exact ⟨⟨req.one_le_r hj1, req.r_le_iff.2 hjN⟩, huj⟩
  rw [himg, Finset.card_image_of_injective _ req.injective]

/-- When `f 0 = 0`, the staleness cost at request `j` is `0` if `u` updates at `req.r j` and
`f (preAoi u (req.r j))` otherwise. -/
theorem f_aoi_at_request {f : ℕ → ℝ} (hf0 : f 0 = 0) (u : ℕ → Bool) (req : RequestStream) :
    ∀ j : ℕ, f (aoi u (req.r j)) = if u (req.r j) then 0 else f (preAoi u (req.r j)) := by
  intro j
  by_cases hu : u (req.r j) = true
  · simp [aoi_pos_eq_zero_of_update hu, hu, hf0]
  · have hu' : u (req.r j) = false := Bool.eq_false_iff.2 hu
    simp [aoi_pos_eq_preAoi_of_not_update hu', hu']

/-- Per-request decomposition of total cost for a reactive schedule `u` (when `f 0 = 0`):
each request `j ∈ [1, N]` contributes update cost `p` if `u (req.r j) = true` and pre-decision
staleness cost `f (preAoi u (req.r j))` otherwise. -/
theorem totalCost_eq_sum_requests_of_isReactiveSchedule {f : ℕ → ℝ} (hf0 : f 0 = 0) (p : ℝ)
    {req : RequestStream} {u : ℕ → Bool} (hreact : IsReactiveSchedule req u) (N : ℕ) :
    totalCost f p u req N =
      ∑ j ∈ Finset.Icc 1 N, (if u (req.r j) then p else f (preAoi u (req.r j))) := by
  rw [totalCost_def, stalenessCostTotal_def]
  rw [updateCount_eq_card_filter_requests hreact N]
  have hstal :
      ∑ j ∈ Finset.Icc 1 N, f (aoi u (req.r j)) =
        ∑ j ∈ Finset.Icc 1 N, (if u (req.r j) then (0 : ℝ) else f (preAoi u (req.r j))) := by
    apply Finset.sum_congr rfl
    intro j _
    exact f_aoi_at_request hf0 u req j
  have hupd :
      p * (((Finset.Icc 1 N).filter (fun j ↦ u (req.r j) = true)).card : ℝ) =
        ∑ j ∈ Finset.Icc 1 N, (if u (req.r j) then p else 0) := by
    rw [Finset.card_filter]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : u (req.r j) = true <;> simp [h]
  rw [hstal, hupd, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : u (req.r j) = true <;> simp [h]

/-- Constructive reactive modification of a schedule `u`: updates at time `t` if and only if `t`
is a request arrival time `req.r j` (`j ≥ 1`) and `u` performed at least one update in the
inter-request interval `(req.r (j - 1), req.r j]`. -/
def reactifySchedule (req : RequestStream) (u : ℕ → Bool) (t : ℕ) : Bool :=
  decide (0 < ((Finset.Icc 1 t).filter (fun j ↦
    req.r j = t ∧
      0 < ((Finset.Ioc (req.r (j - 1)) (req.r j)).filter (fun s ↦ u s = true)).card)).card)

/-- Constructive reactive modification of a policy `π`. -/
def reactifyPolicy (π : Policy) : Policy :=
  fun req ↦ reactifySchedule req (π req)

@[simp]
theorem reactifySchedule_zero (req : RequestStream) (u : ℕ → Bool) :
    reactifySchedule req u 0 = false := by
  simp [reactifySchedule]

@[simp]
theorem reactifySchedule_eq_true_iff (req : RequestStream) (u : ℕ → Bool) (t : ℕ) :
    reactifySchedule req u t = true ↔
      ∃ j ≥ 1, req.r j = t ∧ ∃ s ∈ Finset.Ioc (req.r (j - 1)) (req.r j), u s = true := by
  simp only [reactifySchedule, decide_eq_true_eq, Finset.card_pos, Finset.Nonempty,
    Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨j, ⟨hj1, _⟩, hrt, s, hs, hus⟩
    exact ⟨j, hj1, hrt, s, hs, hus⟩
  · rintro ⟨j, hj1, hrt, s, hs, hus⟩
    exact ⟨j, ⟨hj1, hrt ▸ req.le_r j⟩, hrt, s, hs, hus⟩

theorem reactifySchedule_r_eq_true_iff (req : RequestStream) (u : ℕ → Bool) {j : ℕ}
    (hj : 1 ≤ j) :
    reactifySchedule req u (req.r j) = true ↔
      ∃ s ∈ Finset.Ioc (req.r (j - 1)) (req.r j), u s = true := by
  rw [reactifySchedule_eq_true_iff]
  constructor
  · rintro ⟨k, _, hkr, hs⟩
    have hkj : k = j := req.injective hkr
    subst hkj
    exact hs
  · intro hs
    exact ⟨j, hj, rfl, hs⟩

theorem reactifySchedule_eq_prevArrivalTime (req : RequestStream) (u : ℕ → Bool) (t : ℕ) :
    reactifySchedule req u t =
      (req.isArrivalTime t &&
        decide
          (0 < ((Finset.Ioc (req.prevArrivalTime t) t).filter (fun s ↦ u s = true)).card)) := by
  apply Bool.eq_iff_iff.2
  simp only [reactifySchedule_eq_true_iff, Bool.and_eq_true, req.isArrivalTime_eq_true_iff,
    decide_eq_true_eq, Finset.card_pos, Finset.Nonempty, Finset.mem_filter]
  constructor
  · rintro ⟨j, hj1, hrt, s, hs, hus⟩
    subst hrt
    refine ⟨⟨j, hj1, rfl⟩, s, ?_, hus⟩
    simpa [req.prevArrivalTime_r hj1] using hs
  · rintro ⟨⟨j, hj1, hrt⟩, s, hs, hus⟩
    subst hrt
    refine ⟨j, hj1, rfl, s, ?_, hus⟩
    simpa [req.prevArrivalTime_r hj1] using hs

theorem isReactiveSchedule_reactifySchedule (req : RequestStream) (u : ℕ → Bool) :
    IsReactiveSchedule req (reactifySchedule req u) := by
  refine ⟨reactifySchedule_zero req u, ?_⟩
  intro t _ ht
  rw [reactifySchedule_eq_true_iff] at ht
  rcases ht with ⟨j, hj1, hrt, _⟩
  exact ⟨j, hj1, hrt⟩

theorem isReactivePolicy_reactifyPolicy (π : Policy) :
    IsReactivePolicy (reactifyPolicy π) :=
  fun req ↦ isReactiveSchedule_reactifySchedule req (π req)

theorem isOnlinePolicy_reactifyPolicy {π : Policy} (hπ : IsOnlinePolicy π) :
    IsOnlinePolicy (reactifyPolicy π) := by
  rw [isOnlinePolicy_iff]
  refine ⟨fun req ↦ reactifySchedule_zero req (π req), ?_⟩
  intro req₁ req₂ t hEq
  simp only [reactifyPolicy, reactifySchedule_eq_prevArrivalTime]
  have hprev : req₁.prevArrivalTime t = req₂.prevArrivalTime t := by
    rw [RequestStream.prevArrivalTime_def, RequestStream.prevArrivalTime_def]
    congr 1
    apply Finset.filter_congr
    intro s hs
    rw [hEq s (le_of_lt (Finset.mem_Ico.1 hs).2)]
  rw [hEq t le_rfl, hprev]
  congr 1
  apply Bool.eq_iff_iff.2
  simp only [decide_eq_true_eq, Finset.card_pos, Finset.Nonempty, Finset.mem_filter]
  refine exists_congr (fun s ↦ and_congr_right (fun hs ↦ ?_))
  have hst : s ≤ t := (Finset.mem_Ioc.1 hs).2
  rw [hπ.congr (fun r hr ↦ hEq r (hr.trans hst))]

/-- If `u` is already reactive, `reactifySchedule req u` coincides with `u`. -/
theorem reactifySchedule_eq_self {req : RequestStream} {u : ℕ → Bool}
    (hreact : IsReactiveSchedule req u) :
    reactifySchedule req u = u := by
  funext t
  apply Bool.eq_iff_iff.2
  rw [reactifySchedule_eq_true_iff]
  constructor
  · rintro ⟨j, hj1, hrt, s, hs, hus⟩
    subst hrt
    have hspos : 1 ≤ s := by
      have := (Finset.mem_Ioc.1 hs).1
      omega
    obtain ⟨k, _, hks⟩ := hreact.2 s hspos hus
    rw [← hks] at hs hus
    rw [Finset.mem_Ioc, req.r_lt_iff, req.r_le_iff] at hs
    have hkj : k = j := by omega
    subst hkj
    exact hus
  · intro hut
    cases t with
    | zero => rw [hreact.1] at hut; cases hut
    | succ t =>
      obtain ⟨j, hj1, hrt⟩ := hreact.2 (t + 1) (Nat.succ_pos t) hut
      rw [← hrt] at hut ⊢
      refine ⟨j, hj1, rfl, req.r j, ?_, hut⟩
      rw [Finset.mem_Ioc]
      exact ⟨req.r_lt_iff.2 (by omega), le_rfl⟩

/-- At every request arrival time `req.r j`, the post-decision AoI under `reactifySchedule req u`
is no larger than under `u`. -/
theorem aoi_reactifySchedule_le_at_request (req : RequestStream) (u : ℕ → Bool) (j : ℕ) :
    aoi (reactifySchedule req u) (req.r j) ≤ aoi u (req.r j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj1 : 1 ≤ j + 1 := Nat.succ_pos j
    by_cases hupd : ∃ s ∈ Finset.Ioc (req.r j) (req.r (j + 1)), u s = true
    · have hreact : reactifySchedule req u (req.r (j + 1)) = true := by
        rw [reactifySchedule_r_eq_true_iff req u hj1]
        simpa using hupd
      rw [aoi_pos_eq_zero_of_update hreact]
      exact Nat.zero_le _
    · push Not at hupd
      apply aoi_le_of_no_update_Ioc (req.r_le_iff.2 (Nat.le_succ j)) ih
      intro s hs
      exact Bool.eq_false_iff.2 (hupd s hs)

/-- The reactive modification `reactifySchedule req u` performs no more updates than `u` over any
`N` requests. -/
theorem updateCount_reactifySchedule_le (req : RequestStream) (u : ℕ → Bool) (N : ℕ) :
    updateCount (reactifySchedule req u) req N ≤ updateCount u req N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [updateCount_succ, updateCount_succ]
    apply Nat.add_le_add ih
    have hj1 : 1 ≤ N + 1 := Nat.succ_pos N
    by_cases hupd : reactifySchedule req u (req.r (N + 1)) = true
    · have hsub :
          (Finset.Ioc (req.r N) (req.r (N + 1))).filter
              (fun t ↦ reactifySchedule req u t = true) ⊆
            {req.r (N + 1)} := by
        intro t ht
        rw [Finset.mem_filter, Finset.mem_Ioc] at ht
        obtain ⟨k, _, hkt, _⟩ := (reactifySchedule_eq_true_iff req u t).1 ht.2
        rw [← hkt, req.r_lt_iff, req.r_le_iff] at ht
        have hk : k = N + 1 := by omega
        subst hk
        rw [← hkt]
        exact Finset.mem_singleton_self _
      have hle1 :
          ((Finset.Ioc (req.r N) (req.r (N + 1))).filter
            (fun t ↦ reactifySchedule req u t = true)).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      obtain ⟨s, hs, hus⟩ := (reactifySchedule_r_eq_true_iff req u hj1).1 hupd
      have hge1 :
          1 ≤ ((Finset.Ioc (req.r N) (req.r (N + 1))).filter (fun t ↦ u t = true)).card := by
        refine Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨?_, hus⟩⟩
        simpa using hs
      exact hle1.trans hge1
    · simp only [Bool.not_eq_true] at hupd
      have hemp :
          (Finset.Ioc (req.r N) (req.r (N + 1))).filter
              (fun t ↦ reactifySchedule req u t = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro t ht hreact
        obtain ⟨k, _, hkt, _⟩ := (reactifySchedule_eq_true_iff req u t).1 hreact
        rw [← hkt, Finset.mem_Ioc, req.r_lt_iff, req.r_le_iff] at ht
        have hk : k = N + 1 := by omega
        subst hk
        rw [← hkt, hupd] at hreact
        cases hreact
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _

/-- The total staleness cost under `reactifySchedule req u` is no larger than under `u` whenever
`f` is non-decreasing. -/
theorem stalenessCostTotal_reactifySchedule_le {f : ℕ → ℝ} (hf : Monotone f)
    (req : RequestStream) (u : ℕ → Bool) (N : ℕ) :
    stalenessCostTotal f (reactifySchedule req u) req N ≤ stalenessCostTotal f u req N := by
  rw [stalenessCostTotal_def, stalenessCostTotal_def]
  apply Finset.sum_le_sum
  intro j _
  exact hf (aoi_reactifySchedule_le_at_request req u j)

/-- Sample-path dominance of `reactifySchedule`: for any request stream `req`, schedule `u`, and
request count `N`, the constructive reactive modification `reactifySchedule req u` achieves a total
cost no larger than `u`. -/
theorem totalCost_reactifySchedule_le {f : ℕ → ℝ} {p : ℝ} (hf : Monotone f) (hp : 0 ≤ p)
    (req : RequestStream) (u : ℕ → Bool) (N : ℕ) :
    totalCost f p (reactifySchedule req u) req N ≤ totalCost f p u req N := by
  rw [totalCost_def, totalCost_def]
  apply add_le_add (stalenessCostTotal_reactifySchedule_le hf req u N)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (updateCount_reactifySchedule_le req u N)) hp

/-- Sample-path dominance of `reactifySchedule` in per-request decomposed form when `f 0 = 0`. -/
theorem sum_requestCost_reactifySchedule_le {f : ℕ → ℝ} {p : ℝ}
    (hf0 : f 0 = 0) (hf : Monotone f) (hp : 0 ≤ p)
    (req : RequestStream) (u : ℕ → Bool) (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N,
        (if reactifySchedule req u (req.r j) then p
          else f (preAoi (reactifySchedule req u) (req.r j))) ≤
      totalCost f p u req N := by
  rw [← totalCost_eq_sum_requests_of_isReactiveSchedule hf0 p
    (isReactiveSchedule_reactifySchedule req u) N]
  exact totalCost_reactifySchedule_le hf hp req u N

/-- Strict staleness-cost improvement on the benchmark trajectory `fig2RequestStream` /
`fig2Schedule`: postponing the off-request update at $u_2 = 7$ to request $r_3 = 9$ strictly
reduces total cost over $N = 3$ requests whenever $f(0) = 0$ and $f(2) > 0$. -/
theorem totalCost_reactifySchedule_fig2_lt {f : ℕ → ℝ} {p : ℝ}
    (hf0 : f 0 = 0) (hf2 : 0 < f 2) :
    totalCost f p (reactifySchedule fig2RequestStream fig2Schedule) fig2RequestStream 3 <
      totalCost f p fig2Schedule fig2RequestStream 3 := by
  let u' := reactifySchedule fig2RequestStream fig2Schedule
  change totalCost f p u' fig2RequestStream 3 < _
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have h1_upd : updateCount u' fig2RequestStream 3 = 2 := by decide
  have h1_r1 : aoi u' (fig2RequestStream.r 1) = 3 := by decide
  have h1_r2 : aoi u' (fig2RequestStream.r 2) = 0 := by decide
  have h1_r3 : aoi u' (fig2RequestStream.r 3) = 0 := by decide
  have h2_upd : updateCount fig2Schedule fig2RequestStream 3 = 2 := by decide
  have h2_r1 : aoi fig2Schedule (fig2RequestStream.r 1) = 3 := by decide
  have h2_r2 : aoi fig2Schedule (fig2RequestStream.r 2) = 0 := by decide
  have h2_r3 : aoi fig2Schedule (fig2RequestStream.r 3) = 2 := by decide
  rw [totalCost_def, totalCost_def, stalenessCostTotal_def, stalenessCostTotal_def]
  rw [hIcc, h1_upd, h2_upd]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
    h1_r1, h1_r2, h1_r3, h2_r1, h2_r2, h2_r3, hf0]
  linarith

/-- Strict update-cost improvement example: when a non-reactive schedule updates both at an
off-request slot $u_1 = 1$ and at the next request arrival $r_1 = 2$, `reactifySchedule` merges
them into a single update at $r_1 = 2$, strictly lowering total cost by $p > 0$. -/
theorem totalCost_reactifySchedule_doubleUpdate_lt (f : ℕ → ℝ) {p : ℝ} (hp : 0 < p) :
    let req : RequestStream :=
      ⟨fun j ↦ 2 * j, by rfl, fun _ _ h ↦ Nat.mul_lt_mul_of_pos_left h (by decide)⟩
    let u : ℕ → Bool := fun t ↦ t == 1 || t == 2
    totalCost f p (reactifySchedule req u) req 1 < totalCost f p u req 1 := by
  intro req u
  have h1_upd : updateCount (reactifySchedule req u) req 1 = 1 := by decide
  have h1_r1 : aoi (reactifySchedule req u) (req.r 1) = 0 := by decide
  have h2_upd : updateCount u req 1 = 2 := by decide
  have h2_r1 : aoi u (req.r 1) = 0 := by decide
  rw [totalCost_def, totalCost_def, stalenessCostTotal_def, stalenessCostTotal_def]
  rw [Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton,
    h1_upd, h1_r1, h2_upd, h2_r1]
  push_cast
  linarith

/-- Sufficiency of reactive policies: for any policy `π`, there exists a reactive policy `π'`
(which is online whenever `π` is online) that achieves sample-path total cost, expected $N$-request
average cost, and long-term average expected cost no larger than that of `π`. -/
theorem reactive_policy_sufficient {f : ℕ → ℝ} {p : ℝ} (hf : Monotone f) (hp : 0 ≤ p)
    (π : Policy) :
    ∃ π' : Policy,
      IsReactivePolicy π' ∧
      (IsOnlinePolicy π → IsOnlinePolicy π') ∧
      (∀ req N, totalCost f p (π' req) req N ≤ totalCost f p (π req) req N) ∧
      (∀ req N, avgCostN f p (π' req) req N ≤ avgCostN f p (π req) req N) ∧
      (∀ {ι : Type*} (s : Finset ι) (w : ι → ℝ) (_ : ∀ i ∈ s, 0 ≤ w i)
        (ξ : ι → RequestStream) {c' c : ℝ},
        HasLongTermAvgCost s w ξ f p π' c' →
        HasLongTermAvgCost s w ξ f p π c →
        c' ≤ c) := by
  refine ⟨reactifyPolicy π, isReactivePolicy_reactifyPolicy π,
    isOnlinePolicy_reactifyPolicy,
    fun req N ↦ totalCost_reactifySchedule_le hf hp req (π req) N,
    fun req N ↦ avgCostN_le_of_totalCost_le (totalCost_reactifySchedule_le hf hp req (π req) N),
    fun s w hw ξ _ _ hc' hc ↦
      longTermAvgCost_le_of_pointwise s w hw ξ f p hc' hc
        (fun req N ↦ totalCost_reactifySchedule_le hf hp req (π req) N)⟩

/-! ### Section IV-B & Appendix B: Guideline 2 — Capped Reactive Policies ($\Pi^{R+}$) -/

/-- An update schedule `u : ℕ → Bool` is a capped reactive schedule with respect to penalty
function `f`, update cost `p`, and request stream `req` if it is reactive and updates at every
request arrival `req.r j` (`j ≥ 1`) whose pre-decision staleness cost `f (preAoi u (req.r j))`
is at least `p`. -/
def IsCappedReactiveSchedule (f : ℕ → ℝ) (p : ℝ) (req : RequestStream) (u : ℕ → Bool) : Prop :=
  IsReactiveSchedule req u ∧ ∀ j ≥ 1, p ≤ f (preAoi u (req.r j)) → u (req.r j) = true

theorem isCappedReactiveSchedule_iff (f : ℕ → ℝ) (p : ℝ) (req : RequestStream) (u : ℕ → Bool) :
    IsCappedReactiveSchedule f p req u ↔
      IsReactiveSchedule req u ∧ ∀ j ≥ 1, p ≤ f (preAoi u (req.r j)) → u (req.r j) = true := by rfl

/-- A policy `π` is a capped reactive policy (`π ∈ Π^{R+}`) if `π req` is a capped reactive
schedule for every request stream `req`. -/
def IsCappedReactivePolicy (f : ℕ → ℝ) (p : ℝ) (π : Policy) : Prop :=
  ∀ req, IsCappedReactiveSchedule f p req (π req)

theorem isCappedReactivePolicy_iff (f : ℕ → ℝ) (p : ℝ) (π : Policy) :
    IsCappedReactivePolicy f p π ↔ ∀ req, IsCappedReactiveSchedule f p req (π req) := by rfl

theorem IsReactivePolicy.schedule {π : Policy} (h : IsReactivePolicy π) (req : RequestStream) :
    IsReactiveSchedule req (π req) :=
  h req

theorem IsCappedReactiveSchedule.isReactiveSchedule {f : ℕ → ℝ} {p : ℝ} {req : RequestStream}
    {u : ℕ → Bool} (h : IsCappedReactiveSchedule f p req u) :
    IsReactiveSchedule req u :=
  h.1

theorem IsCappedReactiveSchedule.update_of_le {f : ℕ → ℝ} {p : ℝ} {req : RequestStream}
    {u : ℕ → Bool} (h : IsCappedReactiveSchedule f p req u) {j : ℕ} (hj : 1 ≤ j)
    (hge : p ≤ f (preAoi u (req.r j))) : u (req.r j) = true :=
  h.2 j hj hge

theorem IsCappedReactivePolicy.schedule {f : ℕ → ℝ} {p : ℝ} {π : Policy}
    (h : IsCappedReactivePolicy f p π) (req : RequestStream) :
    IsCappedReactiveSchedule f p req (π req) :=
  h req

theorem IsCappedReactivePolicy.isReactivePolicy {f : ℕ → ℝ} {p : ℝ} {π : Policy}
    (h : IsCappedReactivePolicy f p π) :
    IsReactivePolicy π :=
  fun req ↦ (h req).1

/-- Under a capped reactive schedule, the per-request cost at every request `j ≥ 1` is capped by
the update cost `p`. -/
theorem requestCost_le_p_of_isCappedReactiveSchedule {f : ℕ → ℝ} {p : ℝ}
    {req : RequestStream} {u : ℕ → Bool}
    (hcap : IsCappedReactiveSchedule f p req u) {j : ℕ} (hj : 1 ≤ j) :
    (if u (req.r j) then p else f (preAoi u (req.r j))) ≤ p := by
  by_cases hu : u (req.r j) = true
  · simp [hu]
  · have hu' : u (req.r j) = false := Bool.eq_false_iff.2 hu
    rw [hu']
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_contra hnot
    have hge : p ≤ f (preAoi u (req.r j)) := le_of_not_ge hnot
    exact hu (hcap.2 j hj hge)

/-- Under a capped reactive schedule (with `f 0 = 0`), the total cost over `N` requests is at most
`N * p`. -/
theorem totalCost_le_mul_p_of_isCappedReactiveSchedule {f : ℕ → ℝ} (hf0 : f 0 = 0) (p : ℝ)
    {req : RequestStream} {u : ℕ → Bool}
    (hcap : IsCappedReactiveSchedule f p req u) (N : ℕ) :
    totalCost f p u req N ≤ (N : ℝ) * p := by
  rw [totalCost_eq_sum_requests_of_isReactiveSchedule hf0 p hcap.1 N]
  calc
    ∑ j ∈ Finset.Icc 1 N, (if u (req.r j) then p else f (preAoi u (req.r j))) ≤
        ∑ _j ∈ Finset.Icc 1 N, p := by
      apply Finset.sum_le_sum
      intro j hj
      exact requestCost_le_p_of_isCappedReactiveSchedule hcap (Finset.mem_Icc.1 hj).1
    _ = (N : ℝ) * p := by
      simp [Finset.sum_const, Nat.card_Icc]

/-- The smallest Age-of-Information threshold $\Delta^* = \min \{\Delta \in \mathbb{N} \mid
f(\Delta) \ge p\}$. -/
noncomputable def deltaStar (f : ℕ → ℝ) (p : ℝ) (h : ∃ d : ℕ, p ≤ f d) : ℕ :=
  by classical exact Nat.find h

theorem p_le_f_deltaStar (f : ℕ → ℝ) (p : ℝ) (h : ∃ d : ℕ, p ≤ f d) :
    p ≤ f (deltaStar f p h) := by
  classical
  exact Nat.find_spec h

theorem f_lt_p_of_lt_deltaStar {f : ℕ → ℝ} {p : ℝ} (h : ∃ d : ℕ, p ≤ f d) {d : ℕ}
    (hd : d < deltaStar f p h) :
    f d < p := by
  classical
  exact lt_of_not_ge (Nat.find_min h hd)

theorem deltaStar_le_of_p_le_f {f : ℕ → ℝ} {p : ℝ} (h : ∃ d : ℕ, p ≤ f d) {d : ℕ}
    (hd : p ≤ f d) :
    deltaStar f p h ≤ d := by
  classical
  exact Nat.find_le hd

theorem p_le_f_iff_deltaStar_le {f : ℕ → ℝ} {p : ℝ} (h : ∃ d : ℕ, p ≤ f d)
    (hf : Monotone f) {d : ℕ} :
    p ≤ f d ↔ deltaStar f p h ≤ d := by
  constructor
  · exact deltaStar_le_of_p_le_f h
  · intro hle
    exact (p_le_f_deltaStar f p h).trans (hf hle)

theorem deltaStar_pos {f : ℕ → ℝ} {p : ℝ} (h : ∃ d : ℕ, p ≤ f d)
    (hf0 : f 0 = 0) (hp : 0 < p) :
    1 ≤ deltaStar f p h := by
  by_contra h0
  have hzero : deltaStar f p h = 0 := by omega
  have hle := p_le_f_deltaStar f p h
  rw [hzero, hf0] at hle
  linarith

theorem isCappedReactiveSchedule_iff_deltaStar {f : ℕ → ℝ} {p : ℝ}
    (h : ∃ d : ℕ, p ≤ f d) (hf : Monotone f) (req : RequestStream) (u : ℕ → Bool) :
    IsCappedReactiveSchedule f p req u ↔
      IsReactiveSchedule req u ∧
        ∀ j ≥ 1, deltaStar f p h ≤ preAoi u (req.r j) → u (req.r j) = true := by
  simp only [IsCappedReactiveSchedule, p_le_f_iff_deltaStar_le h hf]

/-- Boolean indicator deciding whether staleness cost `f d` is at least update cost `p`. -/
private noncomputable def exceedsCost (f : ℕ → ℝ) (p : ℝ) (d : ℕ) : Bool :=
  by classical exact decide (p ≤ f d)

private theorem exceedsCost_eq_true_iff (f : ℕ → ℝ) (p : ℝ) (d : ℕ) :
    exceedsCost f p d = true ↔ p ≤ f d := by
  classical
  simp [exceedsCost]

private theorem exceedsCost_eq_false_iff (f : ℕ → ℝ) (p : ℝ) (d : ℕ) :
    exceedsCost f p d = false ↔ f d < p := by
  rw [Bool.eq_false_iff, ne_eq, exceedsCost_eq_true_iff, not_le]

/-- Auxiliary AoI trajectory of the constructive capped reactive modification of `u`. -/
private noncomputable def capReactiveAoi (f : ℕ → ℝ) (p : ℝ) (req : RequestStream)
    (u : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
    if req.isArrivalTime (t + 1) &&
        (u (t + 1) || exceedsCost f p (capReactiveAoi f p req u t + 1)) then
      0
    else
      capReactiveAoi f p req u t + 1

/-- Constructive capped reactive modification of a schedule `u`: at any request arrival time
`t + 1`, updates if `u (t + 1)` updates or if the pre-decision staleness cost reaches `p`; never
updates at non-arrival times or at `t = 0`. -/
noncomputable def capReactiveSchedule (f : ℕ → ℝ) (p : ℝ) (req : RequestStream)
    (u : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | t + 1 =>
    req.isArrivalTime (t + 1) &&
      (u (t + 1) || exceedsCost f p (capReactiveAoi f p req u t + 1))

/-- Constructive capped reactive modification of a policy `π`. -/
noncomputable def capReactivePolicy (f : ℕ → ℝ) (p : ℝ) (π : Policy) : Policy :=
  fun req ↦ capReactiveSchedule f p req (π req)

@[simp]
theorem capReactiveSchedule_zero (f : ℕ → ℝ) (p : ℝ) (req : RequestStream) (u : ℕ → Bool) :
    capReactiveSchedule f p req u 0 = false := by rfl

private theorem aoi_capReactiveSchedule_eq (f : ℕ → ℝ) (p : ℝ) (req : RequestStream)
    (u : ℕ → Bool) (t : ℕ) :
    aoi (capReactiveSchedule f p req u) t = capReactiveAoi f p req u t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [aoi_succ, ih]
    rfl

theorem capReactiveSchedule_succ (f : ℕ → ℝ) (p : ℝ) (req : RequestStream)
    (u : ℕ → Bool) (t : ℕ) :
    capReactiveSchedule f p req u (t + 1) =
      by classical exact
        req.isArrivalTime (t + 1) &&
          (u (t + 1) ||
            decide (p ≤ f (preAoi (capReactiveSchedule f p req u) (t + 1)))) := by
  classical
  simp [capReactiveSchedule, exceedsCost, preAoi_succ, aoi_capReactiveSchedule_eq]

private theorem capReactiveSchedule_succ_exceedsCost (f : ℕ → ℝ) (p : ℝ) (req : RequestStream)
    (u : ℕ → Bool) (t : ℕ) :
    capReactiveSchedule f p req u (t + 1) =
      (req.isArrivalTime (t + 1) &&
        (u (t + 1) ||
          exceedsCost f p (preAoi (capReactiveSchedule f p req u) (t + 1)))) := by
  simp [capReactiveSchedule, preAoi_succ, aoi_capReactiveSchedule_eq]

theorem isReactiveSchedule_capReactiveSchedule (f : ℕ → ℝ) (p : ℝ) (req : RequestStream)
    (u : ℕ → Bool) :
    IsReactiveSchedule req (capReactiveSchedule f p req u) := by
  rw [isReactiveSchedule_iff_imp_isArrivalTime]
  intro t ht
  cases t with
  | zero => simp at ht
  | succ t =>
    rw [capReactiveSchedule_succ_exceedsCost, Bool.and_eq_true] at ht
    exact ht.1

theorem isCappedReactiveSchedule_capReactiveSchedule (f : ℕ → ℝ) (p : ℝ)
    (req : RequestStream) (u : ℕ → Bool) :
    IsCappedReactiveSchedule f p req (capReactiveSchedule f p req u) := by
  refine ⟨isReactiveSchedule_capReactiveSchedule f p req u, ?_⟩
  intro j hj hge
  have hrpos : 1 ≤ req.r j := req.one_le_r hj
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' hrpos
  have harr : req.isArrivalTime (t + 1) = true := by
    rw [← ht]
    exact req.isArrivalTime_r hj
  have hge' : exceedsCost f p (preAoi (capReactiveSchedule f p req u) (t + 1)) = true := by
    rw [exceedsCost_eq_true_iff, ← ht]
    exact hge
  rw [ht, capReactiveSchedule_succ_exceedsCost, harr, hge']
  simp

theorem isCappedReactivePolicy_capReactivePolicy (f : ℕ → ℝ) (p : ℝ) (π : Policy) :
    IsCappedReactivePolicy f p (capReactivePolicy f p π) :=
  fun req ↦ isCappedReactiveSchedule_capReactiveSchedule f p req (π req)

private theorem capReactiveAoi_congr (f : ℕ → ℝ) (p : ℝ) {req₁ req₂ : RequestStream}
    {u₁ u₂ : ℕ → Bool} {t : ℕ}
    (harr : ∀ s ≤ t, req₁.isArrivalTime s = req₂.isArrivalTime s)
    (hu : ∀ s ≤ t, u₁ s = u₂ s) :
    capReactiveAoi f p req₁ u₁ t = capReactiveAoi f p req₂ u₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih' := ih (fun s hs ↦ harr s (Nat.le_succ_of_le hs))
      (fun s hs ↦ hu s (Nat.le_succ_of_le hs))
    unfold capReactiveAoi
    rw [ih', harr (t + 1) le_rfl, hu (t + 1) le_rfl]

theorem isOnlinePolicy_capReactivePolicy (f : ℕ → ℝ) (p : ℝ) {π : Policy}
    (hπ : IsOnlinePolicy π) :
    IsOnlinePolicy (capReactivePolicy f p π) := by
  rw [isOnlinePolicy_iff]
  refine ⟨fun req ↦ capReactiveSchedule_zero f p req (π req), ?_⟩
  intro req₁ req₂ t hEq
  cases t with
  | zero => rfl
  | succ t =>
    have hu : ∀ s ≤ t + 1, π req₁ s = π req₂ s :=
      fun s hs ↦ hπ.congr (fun r hr ↦ hEq r (hr.trans hs))
    have haoi : capReactiveAoi f p req₁ (π req₁) t = capReactiveAoi f p req₂ (π req₂) t :=
      capReactiveAoi_congr f p (fun s hs ↦ hEq s (Nat.le_succ_of_le hs))
        (fun s hs ↦ hu s (Nat.le_succ_of_le hs))
    simp [capReactivePolicy, capReactiveSchedule, haoi, hEq (t + 1) le_rfl, hu (t + 1) le_rfl]

/-- For a reactive schedule `u`, every update of `u` is preserved by `capReactiveSchedule`. -/
theorem imp_capReactiveSchedule_of_isReactiveSchedule (f : ℕ → ℝ) (p : ℝ)
    {req : RequestStream} {u : ℕ → Bool} (hreact : IsReactiveSchedule req u)
    {t : ℕ} (hut : u t = true) :
    capReactiveSchedule f p req u t = true := by
  have harr : req.isArrivalTime t = true :=
    (isReactiveSchedule_iff_imp_isArrivalTime req u).1 hreact t hut
  cases t with
  | zero => simp at harr
  | succ t =>
    rw [capReactiveSchedule_succ_exceedsCost]
    simp [harr, hut]

/-- At every time-slot `t`, the post-decision AoI under `capReactiveSchedule f p req u` is no
larger than under any reactive schedule `u`. -/
theorem aoi_capReactiveSchedule_le (f : ℕ → ℝ) (p : ℝ) {req : RequestStream} {u : ℕ → Bool}
    (hreact : IsReactiveSchedule req u) (t : ℕ) :
    aoi (capReactiveSchedule f p req u) t ≤ aoi u t :=
  aoi_le_of_imp (fun _ _ ↦ imp_capReactiveSchedule_of_isReactiveSchedule f p hreact)

/-- At every time-slot `t`, the pre-decision AoI under `capReactiveSchedule f p req u` is no
larger than under any reactive schedule `u`. -/
theorem preAoi_capReactiveSchedule_le (f : ℕ → ℝ) (p : ℝ) {req : RequestStream} {u : ℕ → Bool}
    (hreact : IsReactiveSchedule req u) (t : ℕ) :
    preAoi (capReactiveSchedule f p req u) t ≤ preAoi u t :=
  preAoi_le_of_imp_all (fun _ ↦ imp_capReactiveSchedule_of_isReactiveSchedule f p hreact) t

/-- If `u` is already a capped reactive schedule, `capReactiveSchedule f p req u` equals `u`. -/
theorem capReactiveSchedule_eq_self {f : ℕ → ℝ} {p : ℝ} {req : RequestStream} {u : ℕ → Bool}
    (hcap : IsCappedReactiveSchedule f p req u) :
    capReactiveSchedule f p req u = u := by
  funext t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero => simp [hcap.1.1]
    | succ t =>
      have hpre :
          preAoi (capReactiveSchedule f p req u) (t + 1) = preAoi u (t + 1) :=
        preAoi_congr (fun s hs ↦ ih s (Nat.lt_succ_of_le hs))
      rw [capReactiveSchedule_succ_exceedsCost, hpre]
      by_cases harr : req.isArrivalTime (t + 1) = true
      · obtain ⟨j, hj1, hrt⟩ := (req.isArrivalTime_eq_true_iff (t + 1)).1 harr
        by_cases hge : p ≤ f (preAoi u (t + 1))
        · have hut : u (t + 1) = true := by
            rw [← hrt] at hge ⊢
            exact hcap.2 j hj1 hge
          simp [harr, hut]
        · have hexc : exceedsCost f p (preAoi u (t + 1)) = false :=
            (exceedsCost_eq_false_iff f p (preAoi u (t + 1))).2 (lt_of_not_ge hge)
          rw [harr, hexc]
          simp
      · simp only [Bool.not_eq_true] at harr
        have hut : u (t + 1) = false := by
          by_contra hu'
          have hu'' : u (t + 1) = true := Bool.eq_true_of_not_eq_false hu'
          have := (isReactiveSchedule_iff_imp_isArrivalTime req u).1 hcap.1 (t + 1) hu''
          rw [harr] at this
          cases this
        simp [harr, hut]

/-- Pointwise per-request cost dominance of `capReactiveSchedule f p req u` over a reactive
schedule `u`. -/
theorem requestCost_capReactiveSchedule_le {f : ℕ → ℝ} (hf : Monotone f) (p : ℝ)
    {req : RequestStream} {u : ℕ → Bool} (hreact : IsReactiveSchedule req u)
    {j : ℕ} (hj : 1 ≤ j) :
    (if capReactiveSchedule f p req u (req.r j) then p
      else f (preAoi (capReactiveSchedule f p req u) (req.r j))) ≤
      (if u (req.r j) then p else f (preAoi u (req.r j))) := by
  have hpre :
      f (preAoi (capReactiveSchedule f p req u) (req.r j)) ≤ f (preAoi u (req.r j)) :=
    hf (preAoi_capReactiveSchedule_le f p hreact (req.r j))
  by_cases hu : u (req.r j) = true
  · have hcap : capReactiveSchedule f p req u (req.r j) = true :=
      imp_capReactiveSchedule_of_isReactiveSchedule f p hreact hu
    simp [hu, hcap]
  · simp only [Bool.not_eq_true] at hu
    by_cases hcap : capReactiveSchedule f p req u (req.r j) = true
    · simp only [hcap, ↓reduceIte, hu, Bool.false_eq_true]
      have hrpos : 1 ≤ req.r j := req.one_le_r hj
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' hrpos
      rw [ht, capReactiveSchedule_succ_exceedsCost, ← ht] at hcap
      rw [hu, Bool.false_or, Bool.and_eq_true, exceedsCost_eq_true_iff] at hcap
      exact hcap.2.trans hpre
    · simp only [Bool.not_eq_true] at hcap
      simp [hu, hcap, hpre]

/-- Sample-path dominance of `capReactiveSchedule`: for any reactive schedule `u` and request count
`N`, the constructive capped reactive modification `capReactiveSchedule f p req u` achieves a total
cost no larger than `u`. -/
theorem totalCost_capReactiveSchedule_le {f : ℕ → ℝ} (hf0 : f 0 = 0) (hf : Monotone f)
    (p : ℝ) {req : RequestStream} {u : ℕ → Bool} (hreact : IsReactiveSchedule req u) (N : ℕ) :
    totalCost f p (capReactiveSchedule f p req u) req N ≤ totalCost f p u req N := by
  rw [totalCost_eq_sum_requests_of_isReactiveSchedule hf0 p
    (isReactiveSchedule_capReactiveSchedule f p req u) N,
    totalCost_eq_sum_requests_of_isReactiveSchedule hf0 p hreact N]
  apply Finset.sum_le_sum
  intro j hj
  exact requestCost_capReactiveSchedule_le hf p hreact (Finset.mem_Icc.1 hj).1

/-- Strict cost improvement of `capReactiveSchedule`: if a reactive schedule `u` fails to update at
a request `j₀ ∈ [1, N]` where the pre-decision staleness cost under `capReactiveSchedule` is at
least `p` and strictly below `f (preAoi u (req.r j₀))` (or `p < f (preAoi u (req.r j₀))`), then
`capReactiveSchedule` achieves strictly smaller total cost over `N` requests. -/
theorem totalCost_capReactiveSchedule_lt {f : ℕ → ℝ} (hf0 : f 0 = 0) (hf : Monotone f)
    (p : ℝ) {req : RequestStream} {u : ℕ → Bool} (hreact : IsReactiveSchedule req u) {N j₀ : ℕ}
    (hj₀ : j₀ ∈ Finset.Icc 1 N) (hu₀ : u (req.r j₀) = false)
    (hcap₀ : p ≤ f (preAoi (capReactiveSchedule f p req u) (req.r j₀)))
    (hlt : p < f (preAoi u (req.r j₀))) :
    totalCost f p (capReactiveSchedule f p req u) req N < totalCost f p u req N := by
  rw [totalCost_eq_sum_requests_of_isReactiveSchedule hf0 p
    (isReactiveSchedule_capReactiveSchedule f p req u) N,
    totalCost_eq_sum_requests_of_isReactiveSchedule hf0 p hreact N]
  apply Finset.sum_lt_sum
  · intro j hj
    exact requestCost_capReactiveSchedule_le hf p hreact (Finset.mem_Icc.1 hj).1
  · refine ⟨j₀, hj₀, ?_⟩
    have hj1 : 1 ≤ j₀ := (Finset.mem_Icc.1 hj₀).1
    have hupd : capReactiveSchedule f p req u (req.r j₀) = true :=
      (isCappedReactiveSchedule_capReactiveSchedule f p req u).2 j₀ hj1 hcap₀
    simp [hupd, hu₀, hlt]

/-- Sufficiency of capped reactive policies: for any reactive policy `π ∈ Π^R`, there exists a
capped reactive policy `π' ∈ Π^{R+}` (which is online whenever `π` is online) that achieves
sample-path total cost, expected $N$-request average cost, and long-term average expected cost no
larger than that of `π`. -/
theorem capped_reactive_policy_sufficient {f : ℕ → ℝ} (hf0 : f 0 = 0) (hf : Monotone f)
    (p : ℝ) {π : Policy} (hπ : IsReactivePolicy π) :
    ∃ π' : Policy,
      IsCappedReactivePolicy f p π' ∧
      (IsOnlinePolicy π → IsOnlinePolicy π') ∧
      (∀ req N, totalCost f p (π' req) req N ≤ totalCost f p (π req) req N) ∧
      (∀ req N, avgCostN f p (π' req) req N ≤ avgCostN f p (π req) req N) ∧
      (∀ {ι : Type*} (s : Finset ι) (w : ι → ℝ) (_ : ∀ i ∈ s, 0 ≤ w i)
        (ξ : ι → RequestStream) {c' c : ℝ},
        HasLongTermAvgCost s w ξ f p π' c' →
        HasLongTermAvgCost s w ξ f p π c →
        c' ≤ c) := by
  refine ⟨capReactivePolicy f p π, isCappedReactivePolicy_capReactivePolicy f p π,
    isOnlinePolicy_capReactivePolicy f p,
    fun req N ↦ totalCost_capReactiveSchedule_le hf0 hf p (hπ req) N,
    fun req N ↦ avgCostN_le_of_totalCost_le
      (totalCost_capReactiveSchedule_le hf0 hf p (hπ req) N),
    fun s w hw ξ _ _ hc' hc ↦
      longTermAvgCost_le_of_pointwise s w hw ξ f p hc' hc
        (fun req N ↦ totalCost_capReactiveSchedule_le hf0 hf p (hπ req) N)⟩

/-! ### Section IV-B: Combined Reduction from $\Pi$ to $\Pi^{R+}$ (Eq. (8) & Fig. 3) -/

/-- Combined two-step guideline transformation mapping any schedule `u` first to its reactive
modification and then to its capped reactive modification. -/
noncomputable def toCappedReactiveSchedule (f : ℕ → ℝ) (p : ℝ) (req : RequestStream)
    (u : ℕ → Bool) : ℕ → Bool :=
  capReactiveSchedule f p req (reactifySchedule req u)

/-- Combined two-step guideline transformation mapping any policy `π` into the class `Π^{R+}`
of capped reactive policies. -/
noncomputable def toCappedReactivePolicy (f : ℕ → ℝ) (p : ℝ) (π : Policy) : Policy :=
  capReactivePolicy f p (reactifyPolicy π)

theorem isCappedReactiveSchedule_toCappedReactiveSchedule (f : ℕ → ℝ) (p : ℝ)
    (req : RequestStream) (u : ℕ → Bool) :
    IsCappedReactiveSchedule f p req (toCappedReactiveSchedule f p req u) :=
  isCappedReactiveSchedule_capReactiveSchedule f p req (reactifySchedule req u)

theorem isCappedReactivePolicy_toCappedReactivePolicy (f : ℕ → ℝ) (p : ℝ) (π : Policy) :
    IsCappedReactivePolicy f p (toCappedReactivePolicy f p π) :=
  isCappedReactivePolicy_capReactivePolicy f p (reactifyPolicy π)

theorem isOnlinePolicy_toCappedReactivePolicy (f : ℕ → ℝ) (p : ℝ) {π : Policy}
    (hπ : IsOnlinePolicy π) :
    IsOnlinePolicy (toCappedReactivePolicy f p π) :=
  isOnlinePolicy_capReactivePolicy f p (isOnlinePolicy_reactifyPolicy hπ)

theorem totalCost_toCappedReactiveSchedule_le {f : ℕ → ℝ} {p : ℝ}
    (hf0 : f 0 = 0) (hf : Monotone f) (hp : 0 ≤ p)
    (req : RequestStream) (u : ℕ → Bool) (N : ℕ) :
    totalCost f p (toCappedReactiveSchedule f p req u) req N ≤ totalCost f p u req N :=
  (totalCost_capReactiveSchedule_le hf0 hf p (isReactiveSchedule_reactifySchedule req u) N).trans
    (totalCost_reactifySchedule_le hf hp req u N)

/-- Combined two-guideline reduction: for any online policy `π ∈ Π`, there exists an online capped
reactive policy `π' ∈ Π^{R+}` that achieves sample-path total cost, expected $N$-request average
cost, and long-term average expected cost no larger than that of `π`. -/
theorem online_capped_reactive_policy_sufficient {f : ℕ → ℝ} {p : ℝ}
    (hf0 : f 0 = 0) (hf : Monotone f) (hp : 0 ≤ p)
    {π : Policy} (hπ : IsOnlinePolicy π) :
    ∃ π' : Policy,
      IsOnlinePolicy π' ∧
      IsCappedReactivePolicy f p π' ∧
      (∀ req N, totalCost f p (π' req) req N ≤ totalCost f p (π req) req N) ∧
      (∀ req N, avgCostN f p (π' req) req N ≤ avgCostN f p (π req) req N) ∧
      (∀ {ι : Type*} (s : Finset ι) (w : ι → ℝ) (_ : ∀ i ∈ s, 0 ≤ w i)
        (ξ : ι → RequestStream) {c' c : ℝ},
        HasLongTermAvgCost s w ξ f p π' c' →
        HasLongTermAvgCost s w ξ f p π c →
        c' ≤ c) := by
  refine ⟨toCappedReactivePolicy f p π,
    isOnlinePolicy_toCappedReactivePolicy f p hπ,
    isCappedReactivePolicy_toCappedReactivePolicy f p π,
    fun req N ↦ totalCost_toCappedReactiveSchedule_le hf0 hf hp req (π req) N,
    fun req N ↦ avgCostN_le_of_totalCost_le
      (totalCost_toCappedReactiveSchedule_le hf0 hf hp req (π req) N),
    fun s w hw ξ _ _ hc' hc ↦
      longTermAvgCost_le_of_pointwise s w hw ξ f p hc' hc
        (fun req N ↦ totalCost_toCappedReactiveSchedule_le hf0 hf hp req (π req) N)⟩

end Papers.arxiv_2204_14123
