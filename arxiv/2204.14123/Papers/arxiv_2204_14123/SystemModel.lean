module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongdong Liu, Bin Li, Zizhan Zheng, Y.
   Thomas Hou, Bo Ji, "Towards Optimal Tradeoff Between Data Freshness and Update Cost in
   Information-update Systems", arXiv:2204.14123 (v1), https://arxiv.org/abs/2204.14123, DOI:
   https://doi.org/10.1109/JIOT.2023.3234872. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

/-!
# Information-Update System Model and Problem Formulation

This module formalizes the discrete-time information-update system model, request arrival streams,
Age-of-Information (AoI) evolution, update counts, staleness and total costs, and online update
policies from Section III (`sec:model`, Eqs. (1)–(5)) of `arXiv:2204.14123v1`. All results are
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_14123.RequestStream`: request arrival time sequence $r_1 < r_2 < \cdots$
  with sentinel $r_0 = 0$, together with arrival-time predicate `RequestStream.isArrivalTime`
  (`isArrivalTime`), previous arrival time `RequestStream.prevArrivalTime`, and most recent request
  index `RequestStream.lastRequestIndex` (`lastRequestIndex`).
* `Papers.arxiv_2204_14123.aoi` and `Papers.arxiv_2204_14123.preAoi`: post-decision and
  pre-decision Age-of-Information (AoI) evolution (Eq. (1)) and concrete trajectory verification
  for Figure 2 (`fig2RequestStream`, `fig2Schedule`).
* `Papers.arxiv_2204_14123.updateCount`, `Papers.arxiv_2204_14123.stalenessCostTotal`,
  `Papers.arxiv_2204_14123.totalCost`, `Papers.arxiv_2204_14123.avgCostN`,
  `Papers.arxiv_2204_14123.expectedTotalCost`, `Papers.arxiv_2204_14123.expectedAvgCostN`, and
  `Papers.arxiv_2204_14123.HasLongTermAvgCost`: update count $U^\pi(N)$ (Eq. (2)), $N$-request
  staleness and total cost $C^\pi(N)$ (Eq. (3)), sample-path and expected $N$-request average cost,
  and long-term average expected cost $\bar{C}^\pi$ (Eqs. (4)–(5)).
* `Papers.arxiv_2204_14123.Policy` and `Papers.arxiv_2204_14123.IsOnlinePolicy`: online
  (causal) update policies $\Pi$.

## Source correspondence

* Section III (`sec:model`), Eqs. (1)–(5), and Fig. 2 (`fig:AoI_evolution`):
  `RequestStream`, `aoi`, `preAoi`, `updateCount`, `stalenessCostTotal`, `totalCost`, `avgCostN`,
  `expectedTotalCost`, `expectedAvgCostN`, `HasLongTermAvgCost`, `IsOnlinePolicy`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_14123

/-! ### Section III: Request Arrival Streams -/

/-- A request arrival stream, represented by the sequence `r : ℕ → ℕ` of request arrival
time-slots with sentinel `r 0 = 0` and strictly increasing arrival times `r 1 < r 2 < ...`. -/
@[ext]
structure RequestStream where
  /-- The `j`-th request arrival time-slot (`r 0 = 0` is the initial sentinel). -/
  r : ℕ → ℕ
  /-- The sentinel value at index `0` is `0`. -/
  r_zero : r 0 = 0
  /-- Request arrival times are strictly increasing. -/
  strictMono : StrictMono r

@[simp]
theorem RequestStream.r_zero_eq (req : RequestStream) : req.r 0 = 0 :=
  req.r_zero

theorem RequestStream.injective (req : RequestStream) : Function.Injective req.r :=
  req.strictMono.injective

@[simp]
theorem RequestStream.r_eq_iff (req : RequestStream) {i j : ℕ} :
    req.r i = req.r j ↔ i = j :=
  req.injective.eq_iff

@[simp]
theorem RequestStream.r_lt_iff (req : RequestStream) {i j : ℕ} :
    req.r i < req.r j ↔ i < j :=
  req.strictMono.lt_iff_lt

@[simp]
theorem RequestStream.r_le_iff (req : RequestStream) {i j : ℕ} :
    req.r i ≤ req.r j ↔ i ≤ j :=
  req.strictMono.le_iff_le

theorem RequestStream.le_r (req : RequestStream) (j : ℕ) : j ≤ req.r j :=
  req.strictMono.id_le j

theorem RequestStream.one_le_r (req : RequestStream) {j : ℕ} (hj : 1 ≤ j) : 1 ≤ req.r j :=
  hj.trans (req.le_r j)

@[simp]
theorem RequestStream.r_eq_zero_iff (req : RequestStream) {j : ℕ} :
    req.r j = 0 ↔ j = 0 := by
  conv_lhs => rw [← req.r_zero]
  exact req.r_eq_iff

@[simp]
theorem RequestStream.r_pos_iff (req : RequestStream) {j : ℕ} :
    0 < req.r j ↔ 0 < j := by
  conv_lhs => rw [← req.r_zero]
  exact req.r_lt_iff

/-- Decides whether time-slot `t` is a request arrival time `req.r j` for some `j ≥ 1`. -/
@[expose] def RequestStream.isArrivalTime (req : RequestStream) (t : ℕ) : Bool :=
  ((List.range t).map (· + 1)).any (fun j ↦ req.r j == t)

/-- Top-level alias for `RequestStream.isArrivalTime`. -/
abbrev isArrivalTime (req : RequestStream) (t : ℕ) : Bool :=
  req.isArrivalTime t

@[simp]
theorem RequestStream.isArrivalTime_zero (req : RequestStream) :
    req.isArrivalTime 0 = false := by
  rfl

@[simp]
theorem RequestStream.isArrivalTime_eq_true_iff (req : RequestStream) (t : ℕ) :
    req.isArrivalTime t = true ↔ ∃ j ≥ 1, req.r j = t := by
  simp only [RequestStream.isArrivalTime, List.any_map, List.any_eq_true, List.mem_range,
    Function.comp_apply, beq_iff_eq]
  constructor
  · rintro ⟨k, _, hrt⟩
    exact ⟨k + 1, Nat.succ_pos k, hrt⟩
  · rintro ⟨j, hj1, hrt⟩
    refine ⟨j - 1, ?_, ?_⟩
    · have hjle : j ≤ t := hrt ▸ req.le_r j
      omega
    · have : j - 1 + 1 = j := by omega
      rw [this, hrt]

@[simp]
theorem RequestStream.isArrivalTime_eq_false_iff (req : RequestStream) (t : ℕ) :
    req.isArrivalTime t = false ↔ ∀ j ≥ 1, req.r j ≠ t := by
  rw [Bool.eq_false_iff, ne_eq, req.isArrivalTime_eq_true_iff]
  push Not
  rfl

@[simp]
theorem RequestStream.isArrivalTime_r (req : RequestStream) {j : ℕ} (hj : 1 ≤ j) :
    req.isArrivalTime (req.r j) = true :=
  (req.isArrivalTime_eq_true_iff _).2 ⟨j, hj, rfl⟩

/-- The index of the most recent request that has arrived up to time-slot `t`
(`0` if no request has arrived by time `t`). -/
def RequestStream.lastRequestIndex (req : RequestStream) (t : ℕ) : ℕ :=
  ((Finset.range (t + 1)).filter (fun j ↦ req.r j ≤ t)).sup id

/-- Top-level alias for `RequestStream.lastRequestIndex`. -/
abbrev lastRequestIndex (req : RequestStream) (t : ℕ) : ℕ :=
  req.lastRequestIndex t

theorem RequestStream.le_lastRequestIndex_iff (req : RequestStream) {j t : ℕ} :
    j ≤ req.lastRequestIndex t ↔ req.r j ≤ t := by
  unfold RequestStream.lastRequestIndex
  constructor
  · intro hj
    have hmem : ∀ k ∈ (Finset.range (t + 1)).filter (fun k ↦ req.r k ≤ t), req.r k ≤ t := by
      intro k hk
      exact (Finset.mem_filter.1 hk).2
    have h0 : 0 ∈ (Finset.range (t + 1)).filter (fun k ↦ req.r k ≤ t) := by
      simp
    obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup _ ⟨0, h0⟩ id
    have hjk : j ≤ k := by
      simpa [hmax] using hj
    exact (req.r_le_iff.2 hjk).trans (hmem k hk)
  · intro hrt
    apply Finset.le_sup (f := id)
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le ((req.le_r j).trans hrt), hrt⟩

@[simp]
theorem RequestStream.r_lastRequestIndex_le (req : RequestStream) (t : ℕ) :
    req.r (req.lastRequestIndex t) ≤ t :=
  (req.le_lastRequestIndex_iff).1 le_rfl

theorem RequestStream.lt_r_lastRequestIndex_succ (req : RequestStream) (t : ℕ) :
    t < req.r (req.lastRequestIndex t + 1) := by
  by_contra h
  have hle : req.r (req.lastRequestIndex t + 1) ≤ t := le_of_not_gt h
  have hidx : req.lastRequestIndex t + 1 ≤ req.lastRequestIndex t :=
    (req.le_lastRequestIndex_iff).2 hle
  omega

@[simp]
theorem RequestStream.lastRequestIndex_r (req : RequestStream) (j : ℕ) :
    req.lastRequestIndex (req.r j) = j := by
  apply le_antisymm
  · rw [← req.r_le_iff]
    exact req.r_lastRequestIndex_le (req.r j)
  · exact (req.le_lastRequestIndex_iff).2 le_rfl

@[simp]
theorem RequestStream.lastRequestIndex_zero (req : RequestStream) :
    req.lastRequestIndex 0 = 0 := by
  simpa using req.lastRequestIndex_r 0

/-- The most recent request arrival time strictly before `t` (`0` if no request arrived
strictly before `t`). -/
def RequestStream.prevArrivalTime (req : RequestStream) (t : ℕ) : ℕ :=
  ((Finset.Ico 1 t).filter (fun s ↦ req.isArrivalTime s = true)).sup id

theorem RequestStream.prevArrivalTime_def (req : RequestStream) (t : ℕ) :
    req.prevArrivalTime t =
      ((Finset.Ico 1 t).filter (fun s ↦ req.isArrivalTime s = true)).sup id := by rfl

@[simp]
theorem RequestStream.prevArrivalTime_r (req : RequestStream) {j : ℕ} (hj : 1 ≤ j) :
    req.prevArrivalTime (req.r j) = req.r (j - 1) := by
  unfold RequestStream.prevArrivalTime
  apply le_antisymm
  · apply Finset.sup_le
    intro s hs
    rw [Finset.mem_filter, Finset.mem_Ico, req.isArrivalTime_eq_true_iff] at hs
    rcases hs with ⟨⟨_, hst⟩, k, _, rfl⟩
    have hkj : k < j := req.r_lt_iff.1 hst
    have hkle : k ≤ j - 1 := by omega
    exact req.r_le_iff.2 hkle
  · rcases eq_or_lt_of_le hj with rfl | hj2
    · simp
    · apply Finset.le_sup (f := id)
      rw [Finset.mem_filter, Finset.mem_Ico]
      have hj1 : 1 ≤ j - 1 := by omega
      have hlt : j - 1 < j := by omega
      exact ⟨⟨req.one_le_r hj1, req.r_lt_iff.2 hlt⟩, req.isArrivalTime_r hj1⟩

/-! ### Section III: Age-of-Information Evolution (Eq. (1)) -/

/-- Post-decision Age-of-Information (AoI) at the end of time-slot `t` under update schedule `u`.
At `t = 0`, `aoi u 0 = 0`; at time-slot `t + 1`, the AoI drops to `0` if `u (t + 1) = true` and
increases to `aoi u t + 1` otherwise. -/
@[expose] def aoi (u : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if u (t + 1) then 0 else aoi u t + 1

/-- Pre-decision Age-of-Information at the beginning of time-slot `t` upon request arrival,
before the update decision `u t` is applied. -/
@[expose] def preAoi (u : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => aoi u t + 1

@[simp]
theorem aoi_zero (u : ℕ → Bool) : aoi u 0 = 0 := by rfl

theorem aoi_succ (u : ℕ → Bool) (t : ℕ) :
    aoi u (t + 1) = if u (t + 1) then 0 else aoi u t + 1 := by rfl

@[simp]
theorem preAoi_zero (u : ℕ → Bool) : preAoi u 0 = 0 := by rfl

@[simp]
theorem preAoi_succ (u : ℕ → Bool) (t : ℕ) : preAoi u (t + 1) = aoi u t + 1 := by rfl

/-- The initial pre-decision AoI at time-slot `1` equals `1`. -/
theorem preAoi_one (u : ℕ → Bool) : preAoi u 1 = 1 := by rfl

theorem aoi_one_of_not_update {u : ℕ → Bool} (h : u 1 = false) : aoi u 1 = 1 := by
  simp [aoi, h]

theorem aoi_eq_zero_of_update {u : ℕ → Bool} {t : ℕ} (h : u (t + 1) = true) :
    aoi u (t + 1) = 0 := by
  simp [aoi, h]

theorem aoi_pos_eq_zero_of_update {u : ℕ → Bool} {t : ℕ} (h : u t = true) :
    aoi u t = 0 := by
  cases t with
  | zero => rfl
  | succ t => exact aoi_eq_zero_of_update h

theorem aoi_eq_preAoi_of_not_update {u : ℕ → Bool} {t : ℕ} (h : u (t + 1) = false) :
    aoi u (t + 1) = preAoi u (t + 1) := by
  simp [aoi, preAoi, h]

theorem aoi_pos_eq_preAoi_of_not_update {u : ℕ → Bool} {t : ℕ} (h : u t = false) :
    aoi u t = preAoi u t := by
  cases t with
  | zero => rfl
  | succ t => exact aoi_eq_preAoi_of_not_update h

theorem preAoi_pos (u : ℕ → Bool) (t : ℕ) : 1 ≤ preAoi u (t + 1) :=
  Nat.succ_le_succ (Nat.zero_le _)

theorem aoi_le_preAoi (u : ℕ → Bool) (t : ℕ) : aoi u t ≤ preAoi u t := by
  cases t with
  | zero => simp
  | succ t =>
    simp only [aoi_succ, preAoi_succ]
    split_ifs <;> omega

theorem aoi_le_t (u : ℕ → Bool) (t : ℕ) : aoi u t ≤ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [aoi_succ]
    split_ifs <;> omega

theorem aoi_le_time (u : ℕ → Bool) (t : ℕ) : aoi u t ≤ t :=
  aoi_le_t u t

theorem aoi_congr {u₁ u₂ : ℕ → Bool} {t : ℕ} (h : ∀ s ≤ t, u₁ s = u₂ s) :
    aoi u₁ t = aoi u₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih' : aoi u₁ t = aoi u₂ t := ih (fun s hs ↦ h s (Nat.le_succ_of_le hs))
    simp [aoi_succ, h (t + 1) le_rfl, ih']

theorem preAoi_congr {u₁ u₂ : ℕ → Bool} {t : ℕ} (h : ∀ s ≤ t, u₁ s = u₂ s) :
    preAoi u₁ (t + 1) = preAoi u₂ (t + 1) := by
  simp [preAoi_succ, aoi_congr h]

/-- One-step AoI monotonicity: if `aoi u' t ≤ aoi u t` and `u'` updates at `t + 1` whenever `u`
updates at `t + 1`, then `aoi u' (t + 1) ≤ aoi u (t + 1)`. -/
theorem aoi_succ_mono {u' u : ℕ → Bool} {t : ℕ}
    (ht : aoi u' t ≤ aoi u t) (hu : u (t + 1) = true → u' (t + 1) = true) :
    aoi u' (t + 1) ≤ aoi u (t + 1) := by
  simp only [aoi_succ]
  by_cases h1 : u (t + 1) = true
  · simp [h1, hu h1]
  · simp only [Bool.not_eq_true] at h1
    simp only [h1, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> omega

/-- If schedule `u'` updates at every slot `s ≤ t` where `u` updates, then `aoi u' t ≤ aoi u t`. -/
theorem aoi_le_of_imp {u' u : ℕ → Bool} {t : ℕ}
    (h : ∀ s ≤ t, u s = true → u' s = true) :
    aoi u' t ≤ aoi u t := by
  induction t with
  | zero => simp
  | succ t ih =>
    exact aoi_succ_mono (ih (fun s hs ↦ h s (Nat.le_succ_of_le hs))) (h (t + 1) le_rfl)

/-- If schedule `u'` updates at every slot `s ≤ t` where `u` updates, then
`preAoi u' (t + 1) ≤ preAoi u (t + 1)`. -/
theorem preAoi_le_of_imp {u' u : ℕ → Bool} {t : ℕ}
    (h : ∀ s ≤ t, u s = true → u' s = true) :
    preAoi u' (t + 1) ≤ preAoi u (t + 1) :=
  Nat.succ_le_succ (aoi_le_of_imp h)

theorem preAoi_le_of_imp_all {u' u : ℕ → Bool}
    (h : ∀ s, u s = true → u' s = true) (t : ℕ) :
    preAoi u' t ≤ preAoi u t := by
  cases t with
  | zero => simp
  | succ t => exact preAoi_le_of_imp (fun s _ ↦ h s)

/-- If `aoi u' a ≤ aoi u a` and `u` performs no updates in the interval `(a, b]`, then
`aoi u' b ≤ aoi u b`. -/
theorem aoi_le_of_no_update_Ioc {u' u : ℕ → Bool} {a b : ℕ} (hab : a ≤ b)
    (ha : aoi u' a ≤ aoi u a) (hu : ∀ s ∈ Finset.Ioc a b, u s = false) :
    aoi u' b ≤ aoi u b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0
    exact ha
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact ha
    · have hab' : a ≤ b := Nat.le_of_lt_succ hlt
      have ih' : aoi u' b ≤ aoi u b := by
        apply ih hab'
        intro s hs
        apply hu s
        rw [Finset.mem_Ioc] at hs ⊢
        exact ⟨hs.1, Nat.le_succ_of_le hs.2⟩
      have hub : u (b + 1) = false := by
        apply hu (b + 1)
        rw [Finset.mem_Ioc]
        exact ⟨hlt, le_rfl⟩
      simp only [aoi_succ, hub, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> omega

/-! ### Figure 2 Trajectory Verification (`AoI_evolution_v4.pdf`) -/

/-- Concrete benchmark request stream with request arrivals at $r_1 = 3$, $r_2 = 4$, and
$r_3 = 9$. -/
@[expose] def fig2RequestStream : RequestStream where
  r j :=
    match j with
    | 0 => 0
    | 1 => 3
    | 2 => 4
    | k + 3 => k + 9
  r_zero := by rfl
  strictMono := by
    intro a b hab
    match a, b with
    | 0, 1 => decide
    | 0, 2 => decide
    | 0, k + 3 => simp
    | 1, 2 => decide
    | 1, k + 3 => simp
    | 2, k + 3 => simp
    | k + 3, m + 3 => simp; omega

/-- Concrete benchmark update schedule with updates at time-slots $u_1 = 4$ and $u_2 = 7$. -/
@[expose] def fig2Schedule (t : ℕ) : Bool :=
  t == 4 || t == 7

@[simp]
theorem fig2_aoi_values :
    aoi fig2Schedule 1 = 1 ∧
    aoi fig2Schedule 2 = 2 ∧
    aoi fig2Schedule 3 = 3 ∧
    preAoi fig2Schedule 4 = 4 ∧
    aoi fig2Schedule 4 = 0 ∧
    aoi fig2Schedule 5 = 1 ∧
    aoi fig2Schedule 6 = 2 ∧
    preAoi fig2Schedule 7 = 3 ∧
    aoi fig2Schedule 7 = 0 ∧
    aoi fig2Schedule 8 = 1 ∧
    aoi fig2Schedule 9 = 2 := by
  decide

/-! ### Section III: Update Count, Staleness Cost, Total Cost, and Online Policies (Eqs. (2)–(5)) -/

/-- Number of updates $U^\pi(N)$ performed during `[1, r_N]` while serving `N` requests. -/
@[expose] def updateCount (u : ℕ → Bool) (req : RequestStream) (N : ℕ) : ℕ :=
  ((Finset.Icc 1 (req.r N)).filter (fun t ↦ u t = true)).card

theorem updateCount_def (u : ℕ → Bool) (req : RequestStream) (N : ℕ) :
    updateCount u req N = ((Finset.Icc 1 (req.r N)).filter (fun t ↦ u t = true)).card := by rfl

theorem updateCount_mono (u : ℕ → Bool) (req : RequestStream) {M N : ℕ} (h : M ≤ N) :
    updateCount u req M ≤ updateCount u req N :=
  Finset.card_le_card (fun _ ht ↦ let ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 h1).1,
      (Finset.mem_Icc.1 h1).2.trans (req.r_le_iff.2 h)⟩, h2⟩)

@[simp]
theorem updateCount_zero (u : ℕ → Bool) (req : RequestStream) :
    updateCount u req 0 = 0 := by
  simp [updateCount]

theorem updateCount_succ (u : ℕ → Bool) (req : RequestStream) (N : ℕ) :
    updateCount u req (N + 1) =
      updateCount u req N +
        ((Finset.Ioc (req.r N) (req.r (N + 1))).filter (fun t ↦ u t = true)).card := by
  unfold updateCount
  have hle : req.r N ≤ req.r (N + 1) := req.r_le_iff.2 (Nat.le_succ N)
  have hunion :
      Finset.Icc 1 (req.r (N + 1)) =
        Finset.Icc 1 (req.r N) ∪ Finset.Ioc (req.r N) (req.r (N + 1)) := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj :
      Disjoint (Finset.Icc 1 (req.r N)) (Finset.Ioc (req.r N) (req.r (N + 1))) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rw [Finset.mem_Icc] at ht1
    rw [Finset.mem_Ioc] at ht2
    omega
  rw [hunion, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]

/-- Total staleness cost $\sum_{j=1}^N f(\Delta(r_j))$ incurred over `N` requests. -/
def stalenessCostTotal (f : ℕ → ℝ) (u : ℕ → Bool) (req : RequestStream) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 N, f (aoi u (req.r j))

theorem stalenessCostTotal_def (f : ℕ → ℝ) (u : ℕ → Bool) (req : RequestStream) (N : ℕ) :
    stalenessCostTotal f u req N = ∑ j ∈ Finset.Icc 1 N, f (aoi u (req.r j)) := by rfl

@[simp]
theorem stalenessCostTotal_zero (f : ℕ → ℝ) (u : ℕ → Bool) (req : RequestStream) :
    stalenessCostTotal f u req 0 = 0 := by
  simp [stalenessCostTotal]

/-- Total cost $C^\pi(N) = \sum_{j=1}^N f(\Delta(r_j)) + p U^\pi(N)$ of serving `N` requests. -/
def totalCost (f : ℕ → ℝ) (p : ℝ) (u : ℕ → Bool) (req : RequestStream) (N : ℕ) : ℝ :=
  stalenessCostTotal f u req N + p * (updateCount u req N : ℝ)

theorem totalCost_def (f : ℕ → ℝ) (p : ℝ) (u : ℕ → Bool) (req : RequestStream) (N : ℕ) :
    totalCost f p u req N = stalenessCostTotal f u req N + p * (updateCount u req N : ℝ) := by rfl

@[simp]
theorem totalCost_zero (f : ℕ → ℝ) (p : ℝ) (u : ℕ → Bool) (req : RequestStream) :
    totalCost f p u req 0 = 0 := by
  simp [totalCost]

theorem stalenessCostTotal_nonneg {f : ℕ → ℝ} (hf : ∀ d, 0 ≤ f d)
    (u : ℕ → Bool) (req : RequestStream) (N : ℕ) :
    0 ≤ stalenessCostTotal f u req N :=
  Finset.sum_nonneg (fun _ _ ↦ hf _)

theorem stalenessCostTotal_mono {f : ℕ → ℝ} (hf : ∀ d, 0 ≤ f d)
    (u : ℕ → Bool) (req : RequestStream) {M N : ℕ} (h : M ≤ N) :
    stalenessCostTotal f u req M ≤ stalenessCostTotal f u req N :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right h) (fun _ _ _ ↦ hf _)

theorem totalCost_nonneg {f : ℕ → ℝ} {p : ℝ} (hf : ∀ d, 0 ≤ f d) (hp : 0 ≤ p)
    (u : ℕ → Bool) (req : RequestStream) (N : ℕ) :
    0 ≤ totalCost f p u req N :=
  add_nonneg (stalenessCostTotal_nonneg hf u req N) (mul_nonneg hp (Nat.cast_nonneg _))

theorem totalCost_mono {f : ℕ → ℝ} {p : ℝ} (hf : ∀ d, 0 ≤ f d) (hp : 0 ≤ p)
    (u : ℕ → Bool) (req : RequestStream) {M N : ℕ} (h : M ≤ N) :
    totalCost f p u req M ≤ totalCost f p u req N :=
  add_le_add (stalenessCostTotal_mono hf u req h)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (updateCount_mono u req h)) hp)

/-- Sample-path average cost $C^\pi(N) / N$ over `N` requests. -/
noncomputable def avgCostN (f : ℕ → ℝ) (p : ℝ) (u : ℕ → Bool) (req : RequestStream)
    (N : ℕ) : ℝ :=
  totalCost f p u req N / (N : ℝ)

theorem avgCostN_def (f : ℕ → ℝ) (p : ℝ) (u : ℕ → Bool) (req : RequestStream) (N : ℕ) :
    avgCostN f p u req N = totalCost f p u req N / (N : ℝ) := by rfl

theorem avgCostN_le_of_totalCost_le {f : ℕ → ℝ} {p : ℝ} {u' u : ℕ → Bool}
    {req : RequestStream} {N : ℕ}
    (h : totalCost f p u' req N ≤ totalCost f p u req N) :
    avgCostN f p u' req N ≤ avgCostN f p u req N :=
  div_le_div_of_nonneg_right h (Nat.cast_nonneg N)

/-- An update policy mapping each request arrival stream `req` and time-slot `t`
to a boolean update decision `π req t`. -/
abbrev Policy := RequestStream → ℕ → Bool

/-- Expected total cost $\mathbb{E}[C^\pi(N)]$ of serving `N` requests under policy `π` with
respect to a discrete distribution `(s, w, ξ)` over request streams. -/
def expectedTotalCost {ι : Type*} (s : Finset ι) (w : ι → ℝ) (ξ : ι → RequestStream)
    (f : ℕ → ℝ) (p : ℝ) (π : Policy) (N : ℕ) : ℝ :=
  ∑ i ∈ s, w i * totalCost f p (π (ξ i)) (ξ i) N

/-- Expected $N$-request average cost $\mathbb{E}[C^\pi(N)] / N$. -/
noncomputable def expectedAvgCostN {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (ξ : ι → RequestStream) (f : ℕ → ℝ) (p : ℝ) (π : Policy) (N : ℕ) : ℝ :=
  expectedTotalCost s w ξ f p π N / (N : ℝ)

/-- Predicate stating that the long-term average expected cost
$\bar{C}^\pi = \lim_{N \to \infty} \mathbb{E}[C^\pi(N)] / N$ equals `c`. -/
def HasLongTermAvgCost {ι : Type*} (s : Finset ι) (w : ι → ℝ) (ξ : ι → RequestStream)
    (f : ℕ → ℝ) (p : ℝ) (π : Policy) (c : ℝ) : Prop :=
  Filter.Tendsto (fun N ↦ expectedAvgCostN s w ξ f p π N) Filter.atTop (nhds c)

/-- Predicate stating that the sample-path long-term average cost
$\lim_{N \to \infty} C^\pi(N) / N$ on request stream `req` equals `c`. -/
def HasSamplePathLongTermAvgCost (f : ℕ → ℝ) (p : ℝ) (u : ℕ → Bool) (req : RequestStream)
    (c : ℝ) : Prop :=
  Filter.Tendsto (fun N ↦ avgCostN f p u req N) Filter.atTop (nhds c)

theorem expectedTotalCost_le_of_pointwise {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ξ : ι → RequestStream) (f : ℕ → ℝ) (p : ℝ)
    {π' π : Policy} {N : ℕ}
    (h : ∀ req, totalCost f p (π' req) req N ≤ totalCost f p (π req) req N) :
    expectedTotalCost s w ξ f p π' N ≤ expectedTotalCost s w ξ f p π N :=
  Finset.sum_le_sum (fun i hi ↦ mul_le_mul_of_nonneg_left (h (ξ i)) (hw i hi))

theorem expectedAvgCostN_le_of_pointwise {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ξ : ι → RequestStream) (f : ℕ → ℝ) (p : ℝ)
    {π' π : Policy} {N : ℕ}
    (h : ∀ req, totalCost f p (π' req) req N ≤ totalCost f p (π req) req N) :
    expectedAvgCostN s w ξ f p π' N ≤ expectedAvgCostN s w ξ f p π N :=
  div_le_div_of_nonneg_right (expectedTotalCost_le_of_pointwise s w hw ξ f p h)
    (Nat.cast_nonneg N)

theorem longTermAvgCost_le_of_pointwise {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ξ : ι → RequestStream) (f : ℕ → ℝ) (p : ℝ)
    {π' π : Policy} {c' c : ℝ}
    (hc' : HasLongTermAvgCost s w ξ f p π' c')
    (hc : HasLongTermAvgCost s w ξ f p π c)
    (h : ∀ req N, totalCost f p (π' req) req N ≤ totalCost f p (π req) req N) :
    c' ≤ c :=
  le_of_tendsto_of_tendsto hc' hc
    (Filter.Eventually.of_forall (fun N ↦
      expectedAvgCostN_le_of_pointwise s w hw ξ f p (fun req ↦ h req N)))

theorem totalCost_congr {f : ℕ → ℝ} {p : ℝ} {u₁ u₂ : ℕ → Bool}
    {req₁ req₂ : RequestStream} {N : ℕ}
    (hr : ∀ j ≤ N, req₁.r j = req₂.r j) (hu : ∀ t ≤ req₁.r N, u₁ t = u₂ t) :
    totalCost f p u₁ req₁ N = totalCost f p u₂ req₂ N := by
  have haoi : ∀ t ≤ req₁.r N, aoi u₁ t = aoi u₂ t :=
    fun t ht ↦ aoi_congr (fun s hs ↦ hu s (hs.trans ht))
  unfold totalCost stalenessCostTotal updateCount
  have hstal :
      ∑ j ∈ Finset.Icc 1 N, f (aoi u₁ (req₁.r j)) =
        ∑ j ∈ Finset.Icc 1 N, f (aoi u₂ (req₂.r j)) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjN : j ≤ N := (Finset.mem_Icc.1 hj).2
    have hrle : req₁.r j ≤ req₁.r N := req₁.r_le_iff.2 hjN
    rw [hr j hjN, ← haoi (req₂.r j) (hr j hjN ▸ hrle)]
  have hupd :
      ((Finset.Icc 1 (req₁.r N)).filter (fun t ↦ u₁ t = true)).card =
        ((Finset.Icc 1 (req₂.r N)).filter (fun t ↦ u₂ t = true)).card := by
    rw [hr N le_rfl]
    congr 1
    apply Finset.filter_congr
    intro t ht
    rw [hu t (hr N le_rfl ▸ (Finset.mem_Icc.1 ht).2)]
  rw [hstal, hupd]

/-- A policy `π ∈ Π` is online (causal) if it never updates at sentinel slot `0` and its update
decision at time-slot `t` depends only on the request arrivals up to time `t`. -/
def IsOnlinePolicy (π : Policy) : Prop :=
  (∀ req, π req 0 = false) ∧
    ∀ req₁ req₂ t, (∀ s ≤ t, req₁.isArrivalTime s = req₂.isArrivalTime s) →
      π req₁ t = π req₂ t

theorem IsOnlinePolicy.zero {π : Policy} (hπ : IsOnlinePolicy π) (req : RequestStream) :
    π req 0 = false :=
  hπ.1 req

theorem IsOnlinePolicy.congr {π : Policy} (hπ : IsOnlinePolicy π)
    {req₁ req₂ : RequestStream} {t : ℕ}
    (h : ∀ s ≤ t, req₁.isArrivalTime s = req₂.isArrivalTime s) :
    π req₁ t = π req₂ t :=
  hπ.2 req₁ req₂ t h

theorem isOnlinePolicy_iff (π : Policy) :
    IsOnlinePolicy π ↔
      (∀ req, π req 0 = false) ∧
        ∀ req₁ req₂ t, (∀ s ≤ t, req₁.isArrivalTime s = req₂.isArrivalTime s) →
          π req₁ t = π req₂ t :=
  Iff.rfl

end Papers.arxiv_2204_14123
