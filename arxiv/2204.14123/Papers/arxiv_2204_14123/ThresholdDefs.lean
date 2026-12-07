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

public import Papers.arxiv_2204_14123.ModelAndGuidelines
import Mathlib.Tactic

/-!
# Threshold-Based Update Policies

This module formalizes threshold-based update policies $\pi(\tau) \in \Pi^T$ (Definition 1,
Section VI of `arXiv:2204.14123v2`), their extended-threshold counterpart allowing $\tau = \infty$
(`none` in `Option ℕ` / `⊤` in `ℕ∞`) when $f(\Delta) < p$ for all $\Delta$, their online,
reactive, and capped-reactive membership properties, and the closed-form average-cost formula
expression from Theorem 2 (`eq:exp_avg_cost`).

## Main declarations

* `Papers.arxiv_2204_14123.thresholdSchedule` and
  `Papers.arxiv_2204_14123.thresholdPolicy`: threshold-based update schedule and policy
  $\pi(\tau)$ with positive integer threshold $\tau \ge 1$ (Definition 1).
* `Papers.arxiv_2204_14123.IsThresholdPolicy`: predicate characterizing threshold-based policies
  $\Pi^T$.
* `Papers.arxiv_2204_14123.extendedThresholdSchedule` and
  `Papers.arxiv_2204_14123.extendedThresholdPolicy`: threshold-based policies parameterized by
  `τ : Option ℕ` (`some k` for finite threshold `k ≥ 1`, `none` for never updating).
* `Papers.arxiv_2204_14123.thresholdAvgCostFormula`: closed-form average expected cost expression
  $(\lambda \sum_{t=1}^{\tau - 1} f(t) + p) / (\lambda(\tau - 1) + 1)$ (Eq. (13)).

## Source correspondence

* Section VI (`sec:threshold_optimality`), Definition 1 (`Threshold-based Policies`):
  `thresholdSchedule`, `thresholdPolicy`, `IsThresholdPolicy`.
* Section IV-B (`eq:smallest_s`, commented remark on $\Delta^* = \infty$):
  `extendedThresholdSchedule`, `extendedThresholdPolicy`.
* Section VI, Theorem 2 (`theorem:thresholdperformance`, Eq. `eq:exp_avg_cost`):
  `thresholdAvgCostFormula`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_14123

/-! ### Definition 1: Threshold-Based Policies ($\Pi^T$) -/

/-- Auxiliary AoI trajectory for a threshold-based schedule with threshold `tau : ℕ`. -/
private def thresholdAoi (tau : ℕ) (req : RequestStream) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
    if req.isArrivalTime (t + 1) && decide (tau ≤ thresholdAoi tau req t + 1) then
      0
    else
      thresholdAoi tau req t + 1

/-- Update schedule `π(tau)` on request stream `req`: updates at slot `t + 1` iff a request
arrives at `t + 1` and the pre-decision AoI is at least `tau`. -/
def thresholdSchedule (tau : ℕ) (req : RequestStream) : ℕ → Bool
  | 0 => false
  | t + 1 => req.isArrivalTime (t + 1) && decide (tau ≤ thresholdAoi tau req t + 1)

/-- Threshold-based policy `π(tau)` with threshold `tau : ℕ` (Definition 1). -/
def thresholdPolicy (tau : ℕ) : Policy :=
  fun req ↦ thresholdSchedule tau req

@[simp]
theorem thresholdPolicy_apply (tau : ℕ) (req : RequestStream) :
    thresholdPolicy tau req = thresholdSchedule tau req := by rfl

@[simp]
theorem thresholdSchedule_zero (tau : ℕ) (req : RequestStream) :
    thresholdSchedule tau req 0 = false := by rfl

private theorem aoi_thresholdSchedule_eq (tau : ℕ) (req : RequestStream) (t : ℕ) :
    aoi (thresholdSchedule tau req) t = thresholdAoi tau req t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [aoi_succ, ih]
    cases h : thresholdSchedule tau req (t + 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h' : (req.isArrivalTime (t + 1) && decide (tau ≤ thresholdAoi tau req t + 1)) = false :=
        h
      simp [thresholdAoi, h']
    · simp only [↓reduceIte]
      have h' : (req.isArrivalTime (t + 1) && decide (tau ≤ thresholdAoi tau req t + 1)) = true :=
        h
      simp [thresholdAoi, h']

theorem thresholdSchedule_succ (tau : ℕ) (req : RequestStream) (t : ℕ) :
    thresholdSchedule tau req (t + 1) =
      (req.isArrivalTime (t + 1) && decide (tau ≤ preAoi (thresholdSchedule tau req) (t + 1))) := by
  rw [preAoi_succ, aoi_thresholdSchedule_eq]
  rfl

theorem thresholdSchedule_r {tau : ℕ} (req : RequestStream) {j : ℕ} (hj : 1 ≤ j) :
    thresholdSchedule tau req (req.r j) =
      decide (tau ≤ preAoi (thresholdSchedule tau req) (req.r j)) := by
  have hrpos : 1 ≤ req.r j := req.one_le_r hj
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' hrpos
  rw [ht, thresholdSchedule_succ, ← ht, req.isArrivalTime_r hj, Bool.true_and]

theorem isReactiveSchedule_thresholdSchedule (tau : ℕ) (req : RequestStream) :
    IsReactiveSchedule req (thresholdSchedule tau req) := by
  rw [isReactiveSchedule_iff_imp_isArrivalTime]
  intro t ht
  cases t with
  | zero => simp at ht
  | succ t =>
    rw [thresholdSchedule_succ, Bool.and_eq_true] at ht
    exact ht.1

theorem isReactivePolicy_thresholdPolicy (tau : ℕ) :
    IsReactivePolicy (thresholdPolicy tau) := by
  rw [isReactivePolicy_iff]
  intro req
  exact isReactiveSchedule_thresholdSchedule tau req

private theorem thresholdAoi_congr (tau : ℕ) {req₁ req₂ : RequestStream} {t : ℕ}
    (harr : ∀ s ≤ t, req₁.isArrivalTime s = req₂.isArrivalTime s) :
    thresholdAoi tau req₁ t = thresholdAoi tau req₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih' := ih (fun s hs ↦ harr s (Nat.le_succ_of_le hs))
    unfold thresholdAoi
    rw [ih', harr (t + 1) le_rfl]

theorem isOnlinePolicy_thresholdPolicy (tau : ℕ) :
    IsOnlinePolicy (thresholdPolicy tau) := by
  rw [isOnlinePolicy_iff]
  refine ⟨fun req ↦ thresholdSchedule_zero tau req, ?_⟩
  intro req₁ req₂ t hEq
  cases t with
  | zero => rfl
  | succ t =>
    have haoi : thresholdAoi tau req₁ t = thresholdAoi tau req₂ t :=
      thresholdAoi_congr tau (fun s hs ↦ hEq s (Nat.le_succ_of_le hs))
    change (req₁.isArrivalTime (t + 1) && decide (tau ≤ thresholdAoi tau req₁ t + 1)) =
      (req₂.isArrivalTime (t + 1) && decide (tau ≤ thresholdAoi tau req₂ t + 1))
    rw [haoi, hEq (t + 1) le_rfl]

theorem isCappedReactiveSchedule_thresholdSchedule_of_imp {f : ℕ → ℝ} {p : ℝ} {tau : ℕ}
    (h : ∀ d : ℕ, p ≤ f d → tau ≤ d) (req : RequestStream) :
    IsCappedReactiveSchedule f p req (thresholdSchedule tau req) := by
  rw [isCappedReactiveSchedule_iff]
  refine ⟨isReactiveSchedule_thresholdSchedule tau req, ?_⟩
  intro j hj hge
  rw [thresholdSchedule_r req hj, decide_eq_true_eq]
  exact h _ hge

theorem isCappedReactiveSchedule_thresholdSchedule_of_le_deltaStar {f : ℕ → ℝ} {p : ℝ}
    (h : ∃ d : ℕ, p ≤ f d) {tau : ℕ} (htau : tau ≤ deltaStar f p h) (req : RequestStream) :
    IsCappedReactiveSchedule f p req (thresholdSchedule tau req) :=
  isCappedReactiveSchedule_thresholdSchedule_of_imp
    (fun _ hd ↦ htau.trans (deltaStar_le_of_p_le_f h hd)) req

theorem isCappedReactivePolicy_thresholdPolicy_of_le_deltaStar {f : ℕ → ℝ} {p : ℝ}
    (h : ∃ d : ℕ, p ≤ f d) {tau : ℕ} (htau : tau ≤ deltaStar f p h) :
    IsCappedReactivePolicy f p (thresholdPolicy tau) := by
  rw [isCappedReactivePolicy_iff]
  intro req
  exact isCappedReactiveSchedule_thresholdSchedule_of_le_deltaStar h htau req

/-- Predicate characterizing threshold-based policies `π ∈ Π^T` with threshold `tau`
(Definition 1, Section VI). -/
def IsThresholdPolicy (tau : ℕ) (π : Policy) : Prop :=
  IsReactivePolicy π ∧
    ∀ req, ∀ j ≥ 1, requestDecision π req j = decide (tau ≤ preAoi (π req) (req.r j))

theorem isThresholdPolicy_iff (tau : ℕ) (π : Policy) :
    IsThresholdPolicy tau π ↔
      IsReactivePolicy π ∧
        ∀ req, ∀ j ≥ 1, requestDecision π req j = decide (tau ≤ preAoi (π req) (req.r j)) := by
  rfl

theorem isThresholdPolicy_thresholdPolicy (tau : ℕ) :
    IsThresholdPolicy tau (thresholdPolicy tau) :=
  ⟨isReactivePolicy_thresholdPolicy tau, fun req j hj ↦ by
    rw [requestDecision_apply, thresholdPolicy_apply]
    exact thresholdSchedule_r req hj⟩

theorem eq_thresholdSchedule_of_isThresholdPolicy {tau : ℕ} {π : Policy}
    (hπ : IsThresholdPolicy tau π) (req : RequestStream) :
    π req = thresholdSchedule tau req := by
  funext t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero => rw [(hπ.1.schedule req).zero, thresholdSchedule_zero]
    | succ t =>
      have hpre : preAoi (π req) (t + 1) = preAoi (thresholdSchedule tau req) (t + 1) :=
        preAoi_congr (fun s hs ↦ ih s (Nat.lt_succ_of_le hs))
      by_cases harr : req.isArrivalTime (t + 1) = true
      · obtain ⟨j, hj1, hrt⟩ := (req.isArrivalTime_eq_true_iff (t + 1)).1 harr
        rw [← hrt] at hpre ⊢
        have hd := hπ.2 req j hj1
        rw [requestDecision_apply] at hd
        rw [hd, hpre, thresholdSchedule_r req hj1]
      · simp only [Bool.not_eq_true] at harr
        have h1 : π req (t + 1) = false := by
          by_contra hu
          have hu' : π req (t + 1) = true := Bool.eq_true_of_not_eq_false hu
          have := (isReactiveSchedule_iff_imp_isArrivalTime req (π req)).1
            (hπ.1.schedule req) (t + 1) hu'
          rw [harr] at this
          cases this
        rw [h1, thresholdSchedule_succ, harr, Bool.false_and]

theorem eq_thresholdPolicy_of_isThresholdPolicy {tau : ℕ} {π : Policy}
    (hπ : IsThresholdPolicy tau π) :
    π = thresholdPolicy tau :=
  funext (eq_thresholdSchedule_of_isThresholdPolicy hπ)

/-! ### Extended Threshold Policies (`Option ℕ`, Allowing Never-Updating `none` / $\tau =
  \infty$) -/

/-- Extended threshold schedule: `some tau` applies `thresholdSchedule tau`, while `none`
corresponds to $\tau = \infty$ (never updating). -/
def extendedThresholdSchedule (tau : Option ℕ) (req : RequestStream) : ℕ → Bool :=
  match tau with
  | some k => thresholdSchedule k req
  | none => fun _ ↦ false

/-- Extended threshold policy parameterized by `tau : Option ℕ`. -/
def extendedThresholdPolicy (tau : Option ℕ) : Policy :=
  fun req ↦ extendedThresholdSchedule tau req

@[simp]
theorem extendedThresholdSchedule_some (k : ℕ) (req : RequestStream) :
    extendedThresholdSchedule (some k) req = thresholdSchedule k req := by rfl

@[simp]
theorem extendedThresholdSchedule_none (req : RequestStream) (t : ℕ) :
    extendedThresholdSchedule none req t = false := by rfl

@[simp]
theorem extendedThresholdPolicy_apply (tau : Option ℕ) (req : RequestStream) :
    extendedThresholdPolicy tau req = extendedThresholdSchedule tau req := by rfl

theorem isOnlinePolicy_extendedThresholdPolicy (tau : Option ℕ) :
    IsOnlinePolicy (extendedThresholdPolicy tau) := by
  cases tau with
  | some k => exact isOnlinePolicy_thresholdPolicy k
  | none =>
    rw [isOnlinePolicy_iff]
    refine ⟨fun _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

theorem isReactivePolicy_extendedThresholdPolicy (tau : Option ℕ) :
    IsReactivePolicy (extendedThresholdPolicy tau) := by
  cases tau with
  | some k => exact isReactivePolicy_thresholdPolicy k
  | none =>
    rw [isReactivePolicy_iff]
    intro req
    rw [isReactiveSchedule_iff]
    refine ⟨rfl, fun _ _ h ↦ by cases h⟩

theorem isCappedReactivePolicy_extendedThresholdPolicy_none {f : ℕ → ℝ} {p : ℝ}
    (h : ∀ d : ℕ, f d < p) :
    IsCappedReactivePolicy f p (extendedThresholdPolicy none) := by
  rw [isCappedReactivePolicy_iff]
  intro req
  rw [isCappedReactiveSchedule_iff]
  refine ⟨(isReactivePolicy_extendedThresholdPolicy none).schedule req, ?_⟩
  intro j _ hge
  exfalso
  linarith [h (preAoi (extendedThresholdPolicy none req) (req.r j))]

/-! ### Closed-Form Threshold Average Cost Expression (Eq. (13)) -/

/-- Closed-form average expected cost expression
$\frac{\lambda \sum_{t=1}^{\tau - 1} f(t) + p}{\lambda(\tau - 1) + 1}$ from Eq. (13)
(`theorem:thresholdperformance`). -/
noncomputable def thresholdAvgCostFormula (f : ℕ → ℝ) (p lam : ℝ) (tau : ℕ) : ℝ :=
  (lam * (∑ t ∈ Finset.Icc 1 (tau - 1), f t) + p) / (lam * ((tau : ℝ) - 1) + 1)

theorem thresholdAvgCostFormula_def (f : ℕ → ℝ) (p lam : ℝ) (tau : ℕ) :
    thresholdAvgCostFormula f p lam tau =
      (lam * (∑ t ∈ Finset.Icc 1 (tau - 1), f t) + p) / (lam * ((tau : ℝ) - 1) + 1) := by rfl

@[simp]
theorem thresholdAvgCostFormula_one (f : ℕ → ℝ) (p lam : ℝ) :
    thresholdAvgCostFormula f p lam 1 = p := by
  simp [thresholdAvgCostFormula]

end Papers.arxiv_2204_14123
