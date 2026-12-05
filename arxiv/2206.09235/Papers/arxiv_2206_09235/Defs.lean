module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz R. Bielecki, Igor Cialenco, and
   Andrzej Ruszczyński, "Risk Filtering and Risk-Averse Control of Markovian Systems Subject to
   Model Uncertainty", arXiv:2206.09235 (v1), https://arxiv.org/abs/2206.09235. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Basic.Real.Basic

/-!
# Shared Path, History, and Conditional Cost Carriers for Uncertain MDPs

This module builds the canonical 1-based finite-horizon path, history, tail-path, and conditional
cost-sequence spaces for discrete-time Markov decision processes under parametric Bayesian model
uncertainty (`arXiv:2206.09235v1`).

## Main declarations

* `Papers.arxiv_2206_09235.PathSpace`, `Papers.arxiv_2206_09235.BayesianPathSpace`,
  `Papers.arxiv_2206_09235.StateHistory`, `Papers.arxiv_2206_09235.ControlHistory`,
  `Papers.arxiv_2206_09235.InfoHistory`, `Papers.arxiv_2206_09235.TailPath`: 1-based
  finite-horizon path, Bayesian product path, state-history, control-history, information-history,
  and tail-path function spaces, together with `consIoc`, `headIoc`, `tailIoc`, `tailPrefixIoc`,
  `tailPathSuccEquiv`, `singletonHistory`, `snocHistory`, `prefixHistory`, `currentState`,
  `initialState`, `pathHistory`, `pathTail`, `glueHistoryTail`, and `pathSplitEquiv`.
* `Papers.arxiv_2206_09235.StageCostFun`, `Papers.arxiv_2206_09235.CondCostSeq`,
  `Papers.arxiv_2206_09235.headCostFun`, `Papers.arxiv_2206_09235.liftInitCost`,
  `Papers.arxiv_2206_09235.addInitConst`, `Papers.arxiv_2206_09235.replaceInitCost`,
  `Papers.arxiv_2206_09235.liftNextCost`, `Papers.arxiv_2206_09235.sliceCostSeq`: stage and
  multi-period conditional cost spaces and their initial-stage embeddings, constant shifts, and
  next-state slicing operators.

## Source correspondence

* Section 2: 1-based canonical path spaces $\Omega = \mathcal{X}^T$,
  $\widehat{\Omega} = \Omega \times \boldsymbol{\Theta}$, state histories $\mathcal{H}_t$,
  information histories $g_t$, and tail path spaces $\mathcal{X}^{T-t}$.
* Section 3.1 (`\label{s:filters}`, Definition `\label{basic-prop-pomdp}`): conditional cost
  spaces $\mathcal{Z}_{t,s}$ and $\mathcal{Z}^{t,T}$ and next-state cost slicing.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory

namespace Papers.arxiv_2206_09235

/-! ### 1. 1-Based Finite-Horizon Path, History, and Tail-Path Carriers -/

/-- Canonical 1-based finite-horizon state path space `Set.Icc 1 T → X`. -/
abbrev PathSpace (X : Type*) (T : ℕ) : Type _ := Set.Icc 1 T → X

/-- Bayesian joint path-and-parameter space `PathSpace X T × Θ`. -/
abbrev BayesianPathSpace (X Θ : Type*) (T : ℕ) : Type _ := PathSpace X T × Θ

/-- Observed state history up to stage `t`, modeled as `Set.Icc 1 t → X`. -/
abbrev StateHistory (X : Type*) (t : ℕ) : Type _ := Set.Icc 1 t → X

/-- Past control history strictly before stage `t`, modeled as `Set.Ico 1 t → U`. -/
abbrev ControlHistory (U : Type*) (t : ℕ) : Type _ := Set.Ico 1 t → U

/-- Full decision-time information history `(x₁, u₁, …, xₜ)` at stage `t`. -/
abbrev InfoHistory (X U : Type*) (t : ℕ) : Type _ := StateHistory X t × ControlHistory U t

/-- Tail state path over the half-open discrete interval `(t, s]`, modeled as `Set.Ioc t s → X`. -/
abbrev TailPath (X : Type*) (t s : ℕ) : Type _ := Set.Ioc t s → X

/-- The integer interval `Set.Ioc t s` is empty whenever `s ≤ t`. -/
theorem isEmpty_ioc_of_le {t s : ℕ} (h : s ≤ t) : IsEmpty (Set.Ioc t s) :=
  ⟨fun i ↦ Nat.not_lt.mpr (i.2.2.trans h) i.2.1⟩

/-- The degenerate integer interval `Set.Ioc t t` is empty, giving `Unique (TailPath X t t)`. -/
scoped instance instIsEmptyIocSelf (t : ℕ) : IsEmpty (Set.Ioc t t) := isEmpty_ioc_of_le le_rfl

/-- The half-open integer interval `Set.Ico a b` is empty whenever `b ≤ a`. -/
theorem isEmpty_ico_of_le {a b : ℕ} (h : b ≤ a) : IsEmpty (Set.Ico a b) :=
  ⟨fun i ↦ Nat.not_lt.mpr (h.trans i.2.1) i.2.2⟩

/-- The degenerate control-index interval `Set.Ico t t` is empty. -/
scoped instance instIsEmptyIcoSelf (t : ℕ) : IsEmpty (Set.Ico t t) := isEmpty_ico_of_le le_rfl

section TailPathCombinators

variable {X : Type*}

/-- Prepend a state `x` at step `t + 1` to a tail path on `Set.Ioc (t + 1) s`. -/
def consIoc {t s : ℕ} (x : X) (ys : TailPath X (t + 1) s) : TailPath X t s :=
  fun i ↦ if hi : i.val = t + 1 then x
    else ys ⟨i.val, ⟨Nat.lt_of_le_of_ne (Nat.succ_le_of_lt i.2.1) (Ne.symm hi), i.2.2⟩⟩

theorem consIoc_def {t s : ℕ} (x : X) (ys : TailPath X (t + 1) s) :
    consIoc x ys = fun i ↦ if hi : i.val = t + 1 then x
      else ys ⟨i.val, ⟨Nat.lt_of_le_of_ne (Nat.succ_le_of_lt i.2.1) (Ne.symm hi), i.2.2⟩⟩ := (rfl)

@[simp, grind =] theorem consIoc_apply_of_eq {t s : ℕ} (x : X) (ys : TailPath X (t + 1) s)
    {i : Set.Ioc t s} (hi : i.val = t + 1) : consIoc x ys i = x := dite_eq_left hi

@[simp, grind =] theorem consIoc_apply_gt {t s : ℕ} (x : X) (ys : TailPath X (t + 1) s)
    (j : Set.Ioc (t + 1) s) :
    consIoc x ys ⟨j.val, ⟨Nat.lt_of_succ_lt j.2.1, j.2.2⟩⟩ = ys j :=
  dite_eq_right (Nat.ne_of_gt j.2.1)

theorem consIoc_apply_of_gt {t s : ℕ} (x : X) (ys : TailPath X (t + 1) s) {i : Set.Ioc t s}
    (hi : t + 1 < i.val) : consIoc x ys i = ys ⟨i.val, ⟨hi, i.2.2⟩⟩ :=
  dite_eq_right (Nat.ne_of_gt hi)

/-- Extract the first coordinate `xs(t + 1)` of a nonempty tail path on `Set.Ioc t s`. -/
def headIoc {t s : ℕ} (h : t < s) (xs : TailPath X t s) : X := xs ⟨t + 1, ⟨Nat.lt_succ_self t, h⟩⟩

theorem headIoc_def {t s : ℕ} (h : t < s) (xs : TailPath X t s) :
    headIoc h xs = xs ⟨t + 1, ⟨Nat.lt_succ_self t, h⟩⟩ := (rfl)

/-- Drop the step `t + 1` coordinate of a tail path on `Set.Ioc t s`. -/
def tailIoc {t s : ℕ} (xs : TailPath X t s) : TailPath X (t + 1) s :=
  fun j ↦ xs ⟨j.val, ⟨Nat.lt_of_succ_lt j.2.1, j.2.2⟩⟩

theorem tailIoc_def {t s : ℕ} (xs : TailPath X t s) :
    tailIoc xs = fun j ↦ xs ⟨j.val, ⟨Nat.lt_of_succ_lt j.2.1, j.2.2⟩⟩ := (rfl)

@[grind =] theorem tailIoc_apply {t s : ℕ} (xs : TailPath X t s) (j : Set.Ioc (t + 1) s) :
    tailIoc xs j = xs ⟨j.val, ⟨Nat.lt_of_succ_lt j.2.1, j.2.2⟩⟩ := (rfl)

/-- Restrict a tail path on `Set.Ioc t T` to the prefix subinterval `Set.Ioc t s` for `s ≤ T`. -/
def tailPrefixIoc {t s T : ℕ} (hs : s ≤ T) (xs : TailPath X t T) : TailPath X t s :=
  fun i ↦ xs ⟨i.val, ⟨i.2.1, i.2.2.trans hs⟩⟩

theorem tailPrefixIoc_def {t s T : ℕ} (hs : s ≤ T) (xs : TailPath X t T) :
    tailPrefixIoc hs xs = fun i ↦ xs ⟨i.val, ⟨i.2.1, i.2.2.trans hs⟩⟩ := (rfl)

@[grind =] theorem tailPrefixIoc_apply {t s T : ℕ} (hs : s ≤ T) (xs : TailPath X t T)
    (i : Set.Ioc t s) : tailPrefixIoc hs xs i = xs ⟨i.val, ⟨i.2.1, i.2.2.trans hs⟩⟩ := (rfl)

@[simp, grind =] theorem headIoc_consIoc {t s : ℕ} (h : t < s) (x : X)
    (ys : TailPath X (t + 1) s) : headIoc h (consIoc x ys) = x := by
  rw [headIoc_def, consIoc_apply_of_eq _ _ rfl]

@[simp, grind =] theorem tailIoc_consIoc {t s : ℕ} (x : X) (ys : TailPath X (t + 1) s) :
    tailIoc (consIoc x ys) = ys := funext fun j ↦ consIoc_apply_gt x ys j

@[simp, grind =] theorem consIoc_headIoc_tailIoc {t s : ℕ} (h : t < s) (xs : TailPath X t s) :
    consIoc (headIoc h xs) (tailIoc xs) = xs := by
  funext i
  by_cases hk : i.val = t + 1
  · rw [consIoc_apply_of_eq _ _ hk, headIoc_def]
    exact congrArg xs (Subtype.ext hk.symm)
  · exact consIoc_apply_of_gt _ _ (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt i.2.1) (Ne.symm hk))

/-- Two tail paths on `Set.Ioc t s` with `t < s` agree iff their heads and tails agree. -/
theorem tailPath_ext_succ {t s : ℕ} (h : t < s) {xs₁ xs₂ : TailPath X t s}
    (hhead : headIoc h xs₁ = headIoc h xs₂) (htail : tailIoc xs₁ = tailIoc xs₂) : xs₁ = xs₂ := by
  rw [← consIoc_headIoc_tailIoc h xs₁, ← consIoc_headIoc_tailIoc h xs₂, hhead, htail]

@[simp, grind =] theorem consIoc_inj {t s : ℕ} (h : t < s) {x₁ x₂ : X}
    {ys₁ ys₂ : TailPath X (t + 1) s} :
    consIoc x₁ ys₁ = consIoc x₂ ys₂ ↔ x₁ = x₂ ∧ ys₁ = ys₂ :=
  ⟨fun heq ↦ ⟨by simpa using congrArg (headIoc h) heq, by simpa using congrArg tailIoc heq⟩,
   fun ⟨hx, hys⟩ ↦ by rw [hx, hys]⟩

@[simp, grind =] theorem tailPrefixIoc_consIoc {t s T : ℕ} (hs : s ≤ T) (x : X)
    (ys : TailPath X (t + 1) T) :
    tailPrefixIoc hs (consIoc x ys) = consIoc x (tailPrefixIoc hs ys) := by
  funext i
  let j : Set.Ioc t T := ⟨i.val, ⟨i.2.1, i.2.2.trans hs⟩⟩
  change consIoc x ys j = consIoc x (tailPrefixIoc hs ys) i
  by_cases hk : i.val = t + 1
  · rw [consIoc_apply_of_eq x ys (i := j) hk, consIoc_apply_of_eq x (tailPrefixIoc hs ys) hk]
  · have hgt : t + 1 < i.val := Nat.lt_of_le_of_ne (Nat.succ_le_of_lt i.2.1) (Ne.symm hk)
    rw [consIoc_apply_of_gt x ys (i := j) hgt, consIoc_apply_of_gt x (tailPrefixIoc hs ys) hgt,
      tailPrefixIoc_apply]

@[simp, grind =] theorem tailPrefixIoc_self {t T : ℕ} (h : T ≤ T) (xs : TailPath X t T) :
    tailPrefixIoc h xs = xs := (rfl)

@[simp, grind =] theorem tailPrefixIoc_tailPrefixIoc {t r s T : ℕ} (hrs : r ≤ s) (hsT : s ≤ T)
    (xs : TailPath X t T) :
    tailPrefixIoc hrs (tailPrefixIoc hsT xs) = tailPrefixIoc (hrs.trans hsT) xs := (rfl)

@[simp, grind =] theorem headIoc_tailPrefixIoc {t s T : ℕ} (hts : t < s) (hsT : s ≤ T)
    (xs : TailPath X t T) : headIoc hts (tailPrefixIoc hsT xs) = headIoc (hts.trans_le hsT) xs :=
  (rfl)

@[simp, grind =] theorem tailIoc_tailPrefixIoc {t s T : ℕ} (hsT : s ≤ T) (xs : TailPath X t T) :
    tailIoc (tailPrefixIoc hsT xs) = tailPrefixIoc hsT (tailIoc xs) := (rfl)

/-- Canonical decomposition of a nonempty tail path on `Set.Ioc t s` into its step `t + 1` state
and remaining tail on `Set.Ioc (t + 1) s`. -/
def tailPathSuccEquiv (X : Type*) {t s : ℕ} (h : t < s) :
    TailPath X t s ≃ X × TailPath X (t + 1) s where
  toFun xs := (headIoc h xs, tailIoc xs)
  invFun p := consIoc p.1 p.2
  left_inv xs := consIoc_headIoc_tailIoc h xs
  right_inv p := Prod.ext (headIoc_consIoc h p.1 p.2) (tailIoc_consIoc p.1 p.2)

@[simp, grind =] theorem tailPathSuccEquiv_apply (X : Type*) {t s : ℕ} (h : t < s)
    (xs : TailPath X t s) : tailPathSuccEquiv X h xs = (headIoc h xs, tailIoc xs) := (rfl)

@[simp, grind =] theorem tailPathSuccEquiv_symm_apply (X : Type*) {t s : ℕ} (h : t < s)
    (p : X × TailPath X (t + 1) s) : (tailPathSuccEquiv X h).symm p = consIoc p.1 p.2 := (rfl)

/-- Image of a tail event under `consIoc x` as a head-and-tail fiber condition. -/
theorem image_consIoc_eq {t s : ℕ} (h : t < s) (x : X) (A : Set (TailPath X (t + 1) s)) :
    consIoc x '' A = {xs : TailPath X t s | headIoc h xs = x ∧ tailIoc xs ∈ A} := by
  ext xs
  exact ⟨fun ⟨ys, hys, hxs⟩ ↦ hxs ▸ ⟨headIoc_consIoc h x ys, by simpa using hys⟩,
    fun ⟨hx, htail⟩ ↦ ⟨tailIoc xs, htail, hx ▸ consIoc_headIoc_tailIoc h xs⟩⟩

end TailPathCombinators

section HistoryAndPathCombinators

variable {X : Type*}

/-- Construct the length-1 state history `(x₁)` at stage `t = 1`. -/
def singletonHistory (x₁ : X) : StateHistory X 1 := fun _ ↦ x₁

theorem singletonHistory_def (x₁ : X) : singletonHistory x₁ = fun _ ↦ x₁ := (rfl)

@[simp, grind =] theorem singletonHistory_apply (x₁ : X) (i : Set.Icc 1 1) :
    singletonHistory x₁ i = x₁ := (rfl)

/-- Append a newly observed state `x` at stage `t + 1` to a state history of length `t`. -/
def snocHistory {t : ℕ} (h : StateHistory X t) (x : X) : StateHistory X (t + 1) :=
  fun i ↦ if hi : i.val ≤ t then h ⟨i.val, ⟨i.2.1, hi⟩⟩ else x

theorem snocHistory_def {t : ℕ} (h : StateHistory X t) (x : X) :
    snocHistory h x = fun i ↦ if hi : i.val ≤ t then h ⟨i.val, ⟨i.2.1, hi⟩⟩ else x := (rfl)

@[simp, grind =] theorem snocHistory_apply_of_le {t : ℕ} (h : StateHistory X t) (x : X)
    {i : Set.Icc 1 (t + 1)} (hi : i.val ≤ t) :
    snocHistory h x i = h ⟨i.val, ⟨i.2.1, hi⟩⟩ := dite_eq_left hi

@[simp, grind =] theorem snocHistory_apply_of_eq {t : ℕ} (h : StateHistory X t) (x : X)
    {i : Set.Icc 1 (t + 1)} (hi : i.val = t + 1) : snocHistory h x i = x :=
  dite_eq_right (by omega)

/-- Truncate a state history of length `s` to its prefix of length `t ≤ s`. -/
def prefixHistory {t s : ℕ} (hts : t ≤ s) (h : StateHistory X s) : StateHistory X t :=
  fun i ↦ h ⟨i.val, ⟨i.2.1, i.2.2.trans hts⟩⟩

theorem prefixHistory_def {t s : ℕ} (hts : t ≤ s) (h : StateHistory X s) :
    prefixHistory hts h = fun i ↦ h ⟨i.val, ⟨i.2.1, i.2.2.trans hts⟩⟩ := (rfl)

@[grind =] theorem prefixHistory_apply {t s : ℕ} (hts : t ≤ s) (h : StateHistory X s)
    (i : Set.Icc 1 t) : prefixHistory hts h i = h ⟨i.val, ⟨i.2.1, i.2.2.trans hts⟩⟩ := (rfl)

/-- Extract the current state `h(t)` from a state history of length `t ≥ 1`. -/
def currentState {t : ℕ} (ht : 1 ≤ t) (h : StateHistory X t) : X := h ⟨t, ⟨ht, le_rfl⟩⟩

theorem currentState_def {t : ℕ} (ht : 1 ≤ t) (h : StateHistory X t) :
    currentState ht h = h ⟨t, ⟨ht, le_rfl⟩⟩ := (rfl)

/-- Extract the initial state `h(1)` from a state history of length `t ≥ 1`. -/
def initialState {t : ℕ} (ht : 1 ≤ t) (h : StateHistory X t) : X := h ⟨1, ⟨le_rfl, ht⟩⟩

theorem initialState_def {t : ℕ} (ht : 1 ≤ t) (h : StateHistory X t) :
    initialState ht h = h ⟨1, ⟨le_rfl, ht⟩⟩ := (rfl)

@[simp, grind =] theorem currentState_singletonHistory (ht : 1 ≤ 1) (x₁ : X) :
    currentState ht (singletonHistory x₁) = x₁ := (rfl)

@[simp, grind =] theorem currentState_snocHistory {t : ℕ} (ht : 1 ≤ t + 1) (h : StateHistory X t)
    (x : X) : currentState ht (snocHistory h x) = x := by
  rw [currentState_def, snocHistory_apply_of_eq h x rfl]

@[simp, grind =] theorem prefixHistory_snocHistory {t : ℕ} (ht : t ≤ t + 1) (h : StateHistory X t)
    (x : X) : prefixHistory ht (snocHistory h x) = h :=
  funext fun i ↦ snocHistory_apply_of_le h x i.2.2

theorem prefixHistory_snocHistory_of_le {s t : ℕ} (hs : s ≤ t + 1) (hst : s ≤ t)
    (h : StateHistory X t) (x : X) : prefixHistory hs (snocHistory h x) = prefixHistory hst h :=
  funext fun i ↦ snocHistory_apply_of_le h x (i.2.2.trans hst)

@[simp, grind =] theorem prefixHistory_self {t : ℕ} (ht : t ≤ t) (h : StateHistory X t) :
    prefixHistory ht h = h := (rfl)

@[simp, grind =] theorem prefixHistory_prefixHistory {r t s : ℕ} (hrt : r ≤ t) (hts : t ≤ s)
    (h : StateHistory X s) :
    prefixHistory hrt (prefixHistory hts h) = prefixHistory (hrt.trans hts) h := (rfl)

@[simp, grind =] theorem snocHistory_prefixHistory_currentState {t : ℕ}
    (h : StateHistory X (t + 1)) :
    snocHistory (prefixHistory (Nat.le_succ t) h) (currentState (Nat.le_add_left 1 t) h) = h := by
  funext i
  by_cases hk : i.val ≤ t
  · exact snocHistory_apply_of_le _ _ hk
  · have heq : i.val = t + 1 := Nat.le_antisymm i.2.2 (Nat.succ_le_of_lt (Nat.lt_of_not_ge hk))
    rw [snocHistory_apply_of_eq _ _ heq, currentState_def]
    exact congrArg h (Subtype.ext heq.symm)

@[simp, grind =] theorem snocHistory_inj {t : ℕ} {h₁ h₂ : StateHistory X t} {x₁ x₂ : X} :
    snocHistory h₁ x₁ = snocHistory h₂ x₂ ↔ h₁ = h₂ ∧ x₁ = x₂ :=
  ⟨fun heq ↦ ⟨by simpa using congrArg (prefixHistory (Nat.le_succ t)) heq,
     by simpa using congrArg (currentState (Nat.le_add_left 1 t)) heq⟩,
   fun ⟨hh, hx⟩ ↦ by rw [hh, hx]⟩

@[simp, grind =] theorem singletonHistory_eq_of_len_one (h : StateHistory X 1) :
    singletonHistory (currentState le_rfl h) = h := by
  funext ⟨i, hi₁, hi₂⟩
  obtain rfl : i = 1 := le_antisymm hi₂ hi₁
  rfl

@[simp, grind =] theorem initialState_singletonHistory (ht : 1 ≤ 1) (x₁ : X) :
    initialState ht (singletonHistory x₁) = x₁ := (rfl)

@[simp, grind =] theorem initialState_snocHistory {t : ℕ} (ht : 1 ≤ t) (ht' : 1 ≤ t + 1)
    (h : StateHistory X t) (x : X) :
    initialState ht' (snocHistory h x) = initialState ht h := by
  rw [initialState_def, snocHistory_apply_of_le h x ht, initialState_def]

@[simp, grind =] theorem initialState_prefixHistory {t s : ℕ} (ht : 1 ≤ t) (hts : t ≤ s)
    (h : StateHistory X s) :
    initialState ht (prefixHistory hts h) = initialState (ht.trans hts) h := (rfl)

/-- Observed state history `(ω₁, …, ωₜ)` extracted from a full trajectory `ω : PathSpace X T`. -/
def pathHistory {t T : ℕ} (ht : t ≤ T) (ω : PathSpace X T) : StateHistory X t := prefixHistory ht ω

theorem pathHistory_def {t T : ℕ} (ht : t ≤ T) (ω : PathSpace X T) :
    pathHistory ht ω = prefixHistory ht ω := (rfl)

@[grind =] theorem pathHistory_apply {t T : ℕ} (ht : t ≤ T) (ω : PathSpace X T) (i : Set.Icc 1 t) :
    pathHistory ht ω i = ω ⟨i.val, ⟨i.2.1, i.2.2.trans ht⟩⟩ := (rfl)

/-- Future tail trajectory `(ω_{t+1}, …, ω_T)` extracted from a full path `ω : PathSpace X T`. -/
def pathTail {t T : ℕ} (ω : PathSpace X T) : TailPath X t T :=
  fun j ↦ ω ⟨j.val, ⟨Nat.one_le_of_lt j.2.1, j.2.2⟩⟩

theorem pathTail_def {t T : ℕ} (ω : PathSpace X T) :
    pathTail (t := t) ω = fun j ↦ ω ⟨j.val, ⟨Nat.one_le_of_lt j.2.1, j.2.2⟩⟩ := (rfl)

@[grind =] theorem pathTail_apply {t T : ℕ} (ω : PathSpace X T) (j : Set.Ioc t T) :
    pathTail ω j = ω ⟨j.val, ⟨Nat.one_le_of_lt j.2.1, j.2.2⟩⟩ := (rfl)

/-- Concatenate a length-`t` state history and a tail path on `Set.Ioc t T` into a full path on
`Set.Icc 1 T`. -/
def glueHistoryTail {t T : ℕ} (h : StateHistory X t) (ys : TailPath X t T) : PathSpace X T :=
  fun i ↦ if hi : i.val ≤ t then h ⟨i.val, ⟨i.2.1, hi⟩⟩
    else ys ⟨i.val, ⟨Nat.lt_of_not_ge hi, i.2.2⟩⟩

theorem glueHistoryTail_def {t T : ℕ} (h : StateHistory X t) (ys : TailPath X t T) :
    glueHistoryTail h ys = fun i ↦ if hi : i.val ≤ t then h ⟨i.val, ⟨i.2.1, hi⟩⟩
      else ys ⟨i.val, ⟨Nat.lt_of_not_ge hi, i.2.2⟩⟩ := (rfl)

theorem glueHistoryTail_apply_of_le {t T : ℕ} (h : StateHistory X t) (ys : TailPath X t T)
    {i : Set.Icc 1 T} (hi : i.val ≤ t) :
    glueHistoryTail h ys i = h ⟨i.val, ⟨i.2.1, hi⟩⟩ := dite_eq_left hi

theorem glueHistoryTail_apply_of_gt {t T : ℕ} (h : StateHistory X t) (ys : TailPath X t T)
    {i : Set.Icc 1 T} (hi : t < i.val) :
    glueHistoryTail h ys i = ys ⟨i.val, ⟨hi, i.2.2⟩⟩ := dite_eq_right (Nat.not_le.mpr hi)

@[simp, grind =] theorem pathHistory_glueHistoryTail {t T : ℕ} (ht : t ≤ T) (h : StateHistory X t)
    (ys : TailPath X t T) : pathHistory ht (glueHistoryTail h ys) = h :=
  funext fun i ↦ glueHistoryTail_apply_of_le h ys i.2.2

@[simp, grind =] theorem pathTail_glueHistoryTail {t T : ℕ} (h : StateHistory X t)
    (ys : TailPath X t T) : pathTail (glueHistoryTail h ys) = ys :=
  funext fun j ↦ glueHistoryTail_apply_of_gt h ys j.2.1

@[simp, grind =] theorem glueHistoryTail_pathHistory_pathTail {t T : ℕ} (ht : t ≤ T)
    (ω : PathSpace X T) : glueHistoryTail (pathHistory ht ω) (pathTail ω) = ω := by
  funext i
  by_cases hi : i.val ≤ t
  · exact glueHistoryTail_apply_of_le _ _ hi
  · exact glueHistoryTail_apply_of_gt _ _ (Nat.lt_of_not_ge hi)

@[simp, grind =] theorem glueHistoryTail_snocHistory_consIoc {t T : ℕ} (h : StateHistory X t)
    (x : X) (ys : TailPath X (t + 1) T) :
    glueHistoryTail (snocHistory h x) ys = glueHistoryTail h (consIoc x ys) := by
  funext i
  by_cases hk : i.val ≤ t
  · rw [glueHistoryTail_apply_of_le _ _ (hk.trans (Nat.le_succ t)), snocHistory_apply_of_le h x hk,
      glueHistoryTail_apply_of_le _ _ hk]
  · have hgt : t < i.val := Nat.lt_of_not_ge hk
    by_cases hkeq : i.val = t + 1
    · rw [glueHistoryTail_apply_of_le _ _ (Nat.le_of_eq hkeq), snocHistory_apply_of_eq h x hkeq,
        glueHistoryTail_apply_of_gt _ _ hgt, consIoc_apply_of_eq x ys hkeq]
    · have hgt' : t + 1 < i.val := Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hgt) (Ne.symm hkeq)
      rw [glueHistoryTail_apply_of_gt _ _ hgt', glueHistoryTail_apply_of_gt _ _ hgt,
        consIoc_apply_of_gt x ys hgt']

@[simp, grind =] theorem prefixHistory_pathHistory {s t T : ℕ} (hst : s ≤ t) (ht : t ≤ T)
    (ω : PathSpace X T) : prefixHistory hst (pathHistory ht ω) = pathHistory (hst.trans ht) ω :=
  (rfl)

theorem pathHistory_succ_eq_snocHistory {t T : ℕ} (ht : t < T) (ω : PathSpace X T) :
    pathHistory ht ω =
      snocHistory (pathHistory (Nat.le_of_lt ht) ω) (headIoc ht (pathTail ω)) := by
  funext i
  by_cases hk : i.val ≤ t
  · rw [snocHistory_apply_of_le _ _ hk]; rfl
  · have hkeq : i.val = t + 1 := Nat.le_antisymm i.2.2 (Nat.succ_le_of_lt (Nat.lt_of_not_ge hk))
    rw [snocHistory_apply_of_eq _ _ hkeq, pathHistory_apply, headIoc_def, pathTail_apply]
    exact congrArg ω (Subtype.ext hkeq)

theorem pathTail_eq_consIoc {t T : ℕ} (ht : t < T) (ω : PathSpace X T) :
    pathTail (t := t) ω =
      consIoc (currentState (Nat.le_add_left 1 t) (pathHistory ht ω)) (pathTail (t := t + 1) ω) :=
  (consIoc_headIoc_tailIoc ht (pathTail ω)).symm

/-- Canonical decomposition of a full horizon-`T` path into its length-`t` history and future tail
for `t ≤ T`. -/
def pathSplitEquiv (X : Type*) {t T : ℕ} (ht : t ≤ T) :
    PathSpace X T ≃ StateHistory X t × TailPath X t T where
  toFun ω := (pathHistory ht ω, pathTail ω)
  invFun p := glueHistoryTail p.1 p.2
  left_inv ω := glueHistoryTail_pathHistory_pathTail ht ω
  right_inv p :=
    Prod.ext (pathHistory_glueHistoryTail ht p.1 p.2) (pathTail_glueHistoryTail p.1 p.2)

@[simp, grind =] theorem pathSplitEquiv_apply (X : Type*) {t T : ℕ} (ht : t ≤ T)
    (ω : PathSpace X T) : pathSplitEquiv X ht ω = (pathHistory ht ω, pathTail ω) := (rfl)

@[simp, grind =] theorem pathSplitEquiv_symm_apply (X : Type*) {t T : ℕ} (ht : t ≤ T)
    (p : StateHistory X t × TailPath X t T) :
    (pathSplitEquiv X ht).symm p = glueHistoryTail p.1 p.2 := (rfl)

end HistoryAndPathCombinators

section PathMeasurability

variable {α X : Type*} [MeasurableSpace α] [MeasurableSpace X]

@[fun_prop] theorem measurable_consIoc {t s : ℕ} {f : α → X} {g : α → TailPath X (t + 1) s}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a ↦ consIoc (f a) (g a) := by
  rw [measurable_pi_iff]; intro i
  by_cases hi : i.val = t + 1
  · rwa [show (fun a ↦ consIoc (f a) (g a) i) = f from funext fun _ ↦ consIoc_apply_of_eq _ _ hi]
  · have hgt : t + 1 < i.val := Nat.lt_of_le_of_ne (Nat.succ_le_of_lt i.2.1) (Ne.symm hi)
    rw [show (fun a ↦ consIoc (f a) (g a) i) =
        (fun ys : TailPath X (t + 1) s ↦ ys ⟨i.val, ⟨hgt, i.2.2⟩⟩) ∘ g from
      funext fun _ ↦ consIoc_apply_of_gt _ _ hgt]
    exact (measurable_pi_apply _).comp hg

@[fun_prop] theorem measurable_headIoc {t s : ℕ} (h : t < s) :
    Measurable (headIoc h : TailPath X t s → X) := measurable_pi_apply _

@[fun_prop] theorem measurable_tailIoc {t s : ℕ} :
    Measurable (tailIoc : TailPath X t s → TailPath X (t + 1) s) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _

@[fun_prop] theorem measurable_tailPrefixIoc {t s T : ℕ} (hs : s ≤ T) :
    Measurable (tailPrefixIoc hs : TailPath X t T → TailPath X t s) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _

@[fun_prop] theorem measurable_singletonHistory :
    Measurable (singletonHistory : X → StateHistory X 1) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_id

@[fun_prop] theorem measurable_snocHistory {t : ℕ} {f : α → StateHistory X t} {g : α → X}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a ↦ snocHistory (f a) (g a) := by
  rw [measurable_pi_iff]; intro i
  by_cases hi : i.val ≤ t
  · rw [show (fun a ↦ snocHistory (f a) (g a) i) =
        (fun h : StateHistory X t ↦ h ⟨i.val, ⟨i.2.1, hi⟩⟩) ∘ f from
      funext fun _ ↦ snocHistory_apply_of_le _ _ hi]
    exact (measurable_pi_apply _).comp hf
  · have heq : i.val = t + 1 := Nat.le_antisymm i.2.2 (Nat.succ_le_of_lt (Nat.lt_of_not_ge hi))
    rwa [show (fun a ↦ snocHistory (f a) (g a) i) = g from
      funext fun _ ↦ snocHistory_apply_of_eq _ _ heq]

@[fun_prop] theorem measurable_prefixHistory {t s : ℕ} (hts : t ≤ s) :
    Measurable (prefixHistory hts : StateHistory X s → StateHistory X t) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _

@[fun_prop] theorem measurable_currentState {t : ℕ} (ht : 1 ≤ t) :
    Measurable (currentState ht : StateHistory X t → X) := measurable_pi_apply _

@[fun_prop] theorem measurable_initialState {t : ℕ} (ht : 1 ≤ t) :
    Measurable (initialState ht : StateHistory X t → X) := measurable_pi_apply _

@[fun_prop] theorem measurable_pathHistory {t T : ℕ} (ht : t ≤ T) :
    Measurable (pathHistory ht : PathSpace X T → StateHistory X t) := measurable_prefixHistory ht

@[fun_prop] theorem measurable_pathTail {t T : ℕ} :
    Measurable (pathTail : PathSpace X T → TailPath X t T) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _

@[fun_prop] theorem measurable_glueHistoryTail {t T : ℕ} {f : α → StateHistory X t}
    {g : α → TailPath X t T} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a ↦ glueHistoryTail (f a) (g a) := by
  rw [measurable_pi_iff]; intro i
  by_cases hi : i.val ≤ t
  · rw [show (fun a ↦ glueHistoryTail (f a) (g a) i) =
        (fun h : StateHistory X t ↦ h ⟨i.val, ⟨i.2.1, hi⟩⟩) ∘ f from
      funext fun _ ↦ glueHistoryTail_apply_of_le _ _ hi]
    exact (measurable_pi_apply _).comp hf
  · have hgt : t < i.val := Nat.lt_of_not_ge hi
    rw [show (fun a ↦ glueHistoryTail (f a) (g a) i) =
        (fun ys : TailPath X t T ↦ ys ⟨i.val, ⟨hgt, i.2.2⟩⟩) ∘ g from
      funext fun _ ↦ glueHistoryTail_apply_of_gt _ _ hgt]
    exact (measurable_pi_apply _).comp hg

end PathMeasurability

/-! ### 2. Conditional Cost Function Spaces and Slicing -/

/-- Stage-`s` conditional cost function space `(TailPath X t s × Θ) → ℝ` viewed from stage `t`. -/
abbrev StageCostFun (X Θ : Type*) (t s : ℕ) : Type _ := TailPath X t s × Θ → ℝ

/-- Sequence of conditional stage cost functions `(Z_{t,t}, Z_{t,t+1}, …, Z_{t,T})` over
`s ∈ Set.Icc t T`. -/
abbrev CondCostSeq (X Θ : Type*) (t T : ℕ) : Type _ :=
  ∀ s : Set.Icc t T, StageCostFun X Θ t s.val

section CondCostSeqCombinators

variable {X Θ : Type*}

/-- Extract the initial-stage parameter-dependent cost function `θ ↦ Z_{t,t}(default, θ)` when
`t ≤ T`. -/
def headCostFun {t T : ℕ} (ht : t ≤ T) (Z : CondCostSeq X Θ t T) : Θ → ℝ :=
  fun θ ↦ Z ⟨t, ⟨le_rfl, ht⟩⟩ (default, θ)

theorem headCostFun_def {t T : ℕ} (ht : t ≤ T) (Z : CondCostSeq X Θ t T) :
    headCostFun ht Z = fun θ ↦ Z ⟨t, ⟨le_rfl, ht⟩⟩ (default, θ) := (rfl)

@[grind =] theorem headCostFun_apply {t T : ℕ} (ht : t ≤ T) (Z : CondCostSeq X Θ t T) (θ : Θ) :
    headCostFun ht Z θ = Z ⟨t, ⟨le_rfl, ht⟩⟩ (default, θ) := (rfl)

/-- Embed an initial-stage parameter cost `U : Θ → ℝ` as `(U, 0, …, 0) : CondCostSeq X Θ t T`. -/
def liftInitCost (t T : ℕ) (U : Θ → ℝ) : CondCostSeq X Θ t T :=
  fun s p ↦ if s.val = t then U p.2 else 0

theorem liftInitCost_def (t T : ℕ) (U : Θ → ℝ) :
    liftInitCost (X := X) t T U = fun s p ↦ if s.val = t then U p.2 else 0 := (rfl)

@[simp, grind =] theorem liftInitCost_apply_self {t T : ℕ} (ht : t ≤ T) (U : Θ → ℝ)
    (p : TailPath X t t × Θ) : liftInitCost (X := X) t T U ⟨t, ⟨le_rfl, ht⟩⟩ p = U p.2 :=
  ite_eq_left rfl

@[simp, grind =] theorem liftInitCost_apply_of_ne {t T : ℕ} (U : Θ → ℝ) {s : Set.Icc t T}
    (hs : s.val ≠ t) (p : TailPath X t s.val × Θ) : liftInitCost (X := X) t T U s p = 0 :=
  ite_eq_right hs

/-- Add a deterministic constant `V : ℝ` to the initial-stage component of a conditional cost
sequence, producing `(V + Z_{t,t}, Z_{t,t+1}, …, Z_{t,T})`. -/
def addInitConst {t T : ℕ} (V : ℝ) (Z : CondCostSeq X Θ t T) : CondCostSeq X Θ t T :=
  fun s p ↦ if s.val = t then V + Z s p else Z s p

theorem addInitConst_def {t T : ℕ} (V : ℝ) (Z : CondCostSeq X Θ t T) :
    addInitConst V Z = fun s p ↦ if s.val = t then V + Z s p else Z s p := (rfl)

@[simp, grind =] theorem addInitConst_apply_self {t T : ℕ} (ht : t ≤ T) (V : ℝ)
    (Z : CondCostSeq X Θ t T) (p : TailPath X t t × Θ) :
    addInitConst V Z ⟨t, ⟨le_rfl, ht⟩⟩ p = V + Z ⟨t, ⟨le_rfl, ht⟩⟩ p := ite_eq_left rfl

@[simp, grind =] theorem addInitConst_apply_of_ne {t T : ℕ} (V : ℝ) (Z : CondCostSeq X Θ t T)
    {s : Set.Icc t T} (hs : s.val ≠ t) (p : TailPath X t s.val × Θ) :
    addInitConst V Z s p = Z s p := ite_eq_right hs

/-- Replace the initial-stage component of `Z : CondCostSeq X Θ t T` by `f : Θ → ℝ`, yielding
`(f, Z_{t,t+1}, …, Z_{t,T})`. -/
def replaceInitCost {t T : ℕ} (f : Θ → ℝ) (Z : CondCostSeq X Θ t T) : CondCostSeq X Θ t T :=
  fun s p ↦ if s.val = t then f p.2 else Z s p

theorem replaceInitCost_def {t T : ℕ} (f : Θ → ℝ) (Z : CondCostSeq X Θ t T) :
    replaceInitCost f Z = fun s p ↦ if s.val = t then f p.2 else Z s p := (rfl)

@[simp, grind =] theorem replaceInitCost_apply_self {t T : ℕ} (ht : t ≤ T) (f : Θ → ℝ)
    (Z : CondCostSeq X Θ t T) (p : TailPath X t t × Θ) :
    replaceInitCost f Z ⟨t, ⟨le_rfl, ht⟩⟩ p = f p.2 := ite_eq_left rfl

@[simp, grind =] theorem replaceInitCost_apply_of_ne {t T : ℕ} (f : Θ → ℝ)
    (Z : CondCostSeq X Θ t T) {s : Set.Icc t T} (hs : s.val ≠ t) (p : TailPath X t s.val × Θ) :
    replaceInitCost f Z s p = Z s p := ite_eq_right hs

/-- Embed a one-step function `w : X → Θ → ℝ` at stage `t + 1` as `(0, w, 0, …, 0)`. -/
def liftNextCost (t T : ℕ) (w : X → Θ → ℝ) : CondCostSeq X Θ t T :=
  fun s p ↦ if hs : s.val = t + 1 then w (headIoc (hs ▸ Nat.lt_succ_self t) p.1) p.2 else 0

theorem liftNextCost_def (t T : ℕ) (w : X → Θ → ℝ) :
    liftNextCost t T w = fun s p ↦
      if hs : s.val = t + 1 then w (headIoc (hs ▸ Nat.lt_succ_self t) p.1) p.2 else 0 := (rfl)

@[simp, grind =] theorem liftNextCost_apply_succ {t T : ℕ} (ht : t + 1 ≤ T) (w : X → Θ → ℝ)
    (p : TailPath X t (t + 1) × Θ) :
    liftNextCost t T w ⟨t + 1, ⟨Nat.le_succ t, ht⟩⟩ p =
      w (headIoc (Nat.lt_succ_self t) p.1) p.2 := dite_eq_left rfl

@[simp, grind =] theorem liftNextCost_apply_of_ne {t T : ℕ} (w : X → Θ → ℝ) {s : Set.Icc t T}
    (hs : s.val ≠ t + 1) (p : TailPath X t s.val × Θ) : liftNextCost t T w s p = 0 :=
  dite_eq_right hs

/-- Slice a conditional cost sequence `Z : CondCostSeq X Θ t T` by fixing the next state
`x_{t+1} = x`, yielding `(Z_{t,t+1}(x, ·), …, Z_{t,T}(x, ·)) : CondCostSeq X Θ (t + 1) T`. -/
def sliceCostSeq {t T : ℕ} (Z : CondCostSeq X Θ t T) (x : X) : CondCostSeq X Θ (t + 1) T :=
  fun s p ↦ Z ⟨s.val, ⟨(Nat.le_succ t).trans s.2.1, s.2.2⟩⟩ (consIoc x p.1, p.2)

theorem sliceCostSeq_def {t T : ℕ} (Z : CondCostSeq X Θ t T) (x : X) :
    sliceCostSeq Z x =
      fun s p ↦ Z ⟨s.val, ⟨(Nat.le_succ t).trans s.2.1, s.2.2⟩⟩ (consIoc x p.1, p.2) := (rfl)

@[grind =] theorem sliceCostSeq_apply {t T : ℕ} (Z : CondCostSeq X Θ t T) (x : X)
    (s : Set.Icc (t + 1) T) (p : TailPath X (t + 1) s.val × Θ) :
    sliceCostSeq Z x s p =
      Z ⟨s.val, ⟨(Nat.le_succ t).trans s.2.1, s.2.2⟩⟩ (consIoc x p.1, p.2) := (rfl)

@[simp, grind =] theorem headCostFun_zero {t T : ℕ} (ht : t ≤ T) :
    headCostFun ht (0 : CondCostSeq X Θ t T) = 0 := (rfl)

@[simp, grind =] theorem headCostFun_add {t T : ℕ} (ht : t ≤ T) (Z W : CondCostSeq X Θ t T) :
    headCostFun ht (Z + W) = headCostFun ht Z + headCostFun ht W := (rfl)

theorem headCostFun_mono {t T : ℕ} (ht : t ≤ T) {Z W : CondCostSeq X Θ t T} (hZW : Z ≤ W) :
    headCostFun ht Z ≤ headCostFun ht W := fun θ ↦ hZW ⟨t, ⟨le_rfl, ht⟩⟩ (default, θ)

@[simp, grind =] theorem headCostFun_liftInitCost {t T : ℕ} (ht : t ≤ T) (U : Θ → ℝ) :
    headCostFun ht (liftInitCost (X := X) t T U) = U :=
  funext fun θ ↦ by rw [headCostFun_apply, liftInitCost_apply_self ht]

@[simp, grind =] theorem headCostFun_addInitConst {t T : ℕ} (ht : t ≤ T) (V : ℝ)
    (Z : CondCostSeq X Θ t T) :
    headCostFun ht (addInitConst V Z) = fun θ ↦ V + headCostFun ht Z θ :=
  funext fun θ ↦ by rw [headCostFun_apply, addInitConst_apply_self ht, headCostFun_apply]

@[simp, grind =] theorem headCostFun_replaceInitCost {t T : ℕ} (ht : t ≤ T) (f : Θ → ℝ)
    (Z : CondCostSeq X Θ t T) : headCostFun ht (replaceInitCost f Z) = f :=
  funext fun θ ↦ by rw [headCostFun_apply, replaceInitCost_apply_self ht]

@[simp, grind =] theorem headCostFun_liftNextCost {t T : ℕ} (ht : t ≤ T) (w : X → Θ → ℝ) :
    headCostFun ht (liftNextCost t T w) = 0 :=
  funext fun θ ↦ by rw [headCostFun_apply, liftNextCost_apply_of_ne w (Nat.ne_add_one t)]; rfl

@[simp, grind =] theorem addInitConst_zero_left {t T : ℕ} (Z : CondCostSeq X Θ t T) :
    addInitConst 0 Z = Z := by
  funext s p; by_cases hs : s.val = t <;> simp [addInitConst_def, hs]

@[simp, grind =] theorem addInitConst_add {t T : ℕ} (V₁ V₂ : ℝ) (Z : CondCostSeq X Θ t T) :
    addInitConst V₁ (addInitConst V₂ Z) = addInitConst (V₁ + V₂) Z := by
  funext s p; by_cases hs : s.val = t <;> simp [addInitConst_def, hs, add_assoc]

@[simp, grind =] theorem addInitConst_liftInitCost {t T : ℕ} (V : ℝ) (U : Θ → ℝ) :
    addInitConst (X := X) V (liftInitCost t T U) = liftInitCost t T (fun θ ↦ V + U θ) := by
  funext s p; by_cases hs : s.val = t <;> simp [addInitConst_def, liftInitCost_def, hs]

@[simp, grind =] theorem liftInitCost_zero (t T : ℕ) : liftInitCost (X := X) (Θ := Θ) t T 0 = 0 :=
  funext fun _ ↦ funext fun _ ↦ by simp [liftInitCost_def]

@[simp, grind =] theorem liftInitCost_add (t T : ℕ) (U W : Θ → ℝ) :
    liftInitCost (X := X) t T (U + W) = liftInitCost t T U + liftInitCost t T W := by
  funext s p; by_cases hs : s.val = t <;> simp [liftInitCost_def, hs]

theorem liftInitCost_mono {t T : ℕ} {U W : Θ → ℝ} (hUW : U ≤ W) :
    liftInitCost (X := X) t T U ≤ liftInitCost (X := X) t T W := by
  intro s p
  by_cases hs : s.val = t
  · simp [liftInitCost_def, hs, hUW p.2]
  · simp [hs]

@[simp, grind =] theorem liftInitCost_headCostFun_terminal (T : ℕ) (Z : CondCostSeq X Θ T T) :
    liftInitCost (X := X) T T (headCostFun le_rfl Z) = Z := by
  funext ⟨s, hs₁, hs₂⟩ ⟨xs, θ⟩
  obtain rfl : s = T := le_antisymm hs₂ hs₁
  obtain rfl : xs = default := Subsingleton.elim _ _
  rw [liftInitCost_apply_self le_rfl, headCostFun_apply]

@[simp, grind =] theorem replaceInitCost_zero {t T : ℕ} (f : Θ → ℝ) :
    replaceInitCost f (0 : CondCostSeq X Θ t T) = liftInitCost t T f := (rfl)

@[simp, grind =] theorem replaceInitCost_replaceInitCost {t T : ℕ} (f g : Θ → ℝ)
    (Z : CondCostSeq X Θ t T) : replaceInitCost f (replaceInitCost g Z) = replaceInitCost f Z := by
  funext s p; by_cases hs : s.val = t <;> simp [replaceInitCost_def, hs]

@[simp, grind =] theorem replaceInitCost_headCostFun {t T : ℕ} (ht : t ≤ T)
    (Z : CondCostSeq X Θ t T) : replaceInitCost (headCostFun ht Z) Z = Z := by
  funext ⟨s, hs₁, hs₂⟩ ⟨xs, θ⟩
  by_cases hs : s = t
  · subst hs; obtain rfl : xs = default := Subsingleton.elim _ _
    rw [replaceInitCost_apply_self hs₂, headCostFun_apply]
  · simp [hs]

@[simp, grind =] theorem liftNextCost_zero (t T : ℕ) :
    liftNextCost (X := X) (Θ := Θ) t T 0 = 0 := by
  funext s p; by_cases hs : s.val = t + 1 <;> simp [liftNextCost_def, hs]

theorem liftNextCost_mono {t T : ℕ} {w₁ w₂ : X → Θ → ℝ} (hw : w₁ ≤ w₂) :
    liftNextCost t T w₁ ≤ liftNextCost t T w₂ := by
  intro s p
  by_cases hs : s.val = t + 1
  · simp only [liftNextCost_def, dite_eq_left hs]; exact hw _ _
  · simp [hs]

@[simp, grind =] theorem sliceCostSeq_zero {t T : ℕ} (x : X) :
    sliceCostSeq (0 : CondCostSeq X Θ t T) x = 0 := (rfl)

@[simp, grind =] theorem sliceCostSeq_add {t T : ℕ} (Z W : CondCostSeq X Θ t T) (x : X) :
    sliceCostSeq (Z + W) x = sliceCostSeq Z x + sliceCostSeq W x := (rfl)

theorem sliceCostSeq_mono {t T : ℕ} {Z W : CondCostSeq X Θ t T} (hZW : Z ≤ W) (x : X) :
    sliceCostSeq Z x ≤ sliceCostSeq W x :=
  fun s p ↦ hZW ⟨s.val, ⟨(Nat.le_succ t).trans s.2.1, s.2.2⟩⟩ (consIoc x p.1, p.2)

@[simp, grind =] theorem sliceCostSeq_addInitConst {t T : ℕ} (V : ℝ) (Z : CondCostSeq X Θ t T)
    (x : X) : sliceCostSeq (addInitConst V Z) x = sliceCostSeq Z x :=
  funext fun s ↦ funext fun _ ↦ by simp [sliceCostSeq_def, Nat.ne_of_gt s.2.1]

@[simp, grind =] theorem sliceCostSeq_replaceInitCost {t T : ℕ} (f : Θ → ℝ)
    (Z : CondCostSeq X Θ t T) (x : X) : sliceCostSeq (replaceInitCost f Z) x = sliceCostSeq Z x :=
  funext fun s ↦ funext fun _ ↦ by simp [sliceCostSeq_def, Nat.ne_of_gt s.2.1]

@[simp, grind =] theorem sliceCostSeq_liftInitCost {t T : ℕ} (U : Θ → ℝ) (x : X) :
    sliceCostSeq (liftInitCost t T U) x = 0 :=
  funext fun s ↦ funext fun _ ↦ by simp [sliceCostSeq_def, Nat.ne_of_gt s.2.1]

@[simp, grind =] theorem sliceCostSeq_liftNextCost {t T : ℕ} (w : X → Θ → ℝ) (x : X) :
    sliceCostSeq (liftNextCost t T w) x = liftInitCost (t + 1) T (w x) := by
  funext s p
  by_cases hs : s.val = t + 1
  · simp [sliceCostSeq_def, liftNextCost_def, liftInitCost_def, hs]
  · simp [sliceCostSeq_def, hs]

end CondCostSeqCombinators

end Papers.arxiv_2206_09235
