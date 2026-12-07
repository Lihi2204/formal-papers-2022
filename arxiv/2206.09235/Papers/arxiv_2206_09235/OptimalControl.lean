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

public import Papers.arxiv_2206_09235.FilterModels

/-!
# Quasi-Markov Policies and General Recursive Dynamic Programming

Formalization of quasi-Markov policies and recursive Bayesian dynamic programming for general
recursive dynamic risk filters (`arXiv:2206.09235v1`, Section 5 preamble and Section 5.4, under
standard Lean axioms).

## Main declarations

* `Papers.arxiv_2206_09235.QMPSelector`, `Papers.arxiv_2206_09235.IsQuasiMarkovPolicy`,
  `Papers.arxiv_2206_09235.IsReachableQuasiMarkovPolicy`, `Papers.arxiv_2206_09235.qmpBelief`,
  `Papers.arxiv_2206_09235.qmpPolicy`, `Papers.arxiv_2206_09235.globalQMPPolicy`: quasi-Markov
  decision selectors and canonically generated belief-feedback policies
  (`isReachableQuasiMarkovPolicy_qmpPolicy`, `isQuasiMarkovPolicy_globalQMPPolicy`).
* `Papers.arxiv_2206_09235.bellmanVal`, `Papers.arxiv_2206_09235.bellmanActionObj`,
  `Papers.arxiv_2206_09235.optQMPSelector`, `Papers.arxiv_2206_09235.optPolicy`,
  `Papers.arxiv_2206_09235.optGlobalPolicy`, `Papers.arxiv_2206_09235.mdpPolicyValue_ge_bellmanVal`,
  `Papers.arxiv_2206_09235.mdpPolicyValue_optPolicy_eq_bellmanVal`,
  `Papers.arxiv_2206_09235.mdpPolicyValue_optGlobalPolicy_eq_bellmanVal`,
  `Papers.arxiv_2206_09235.isLeast_mdpPolicyValue_of_isRecursiveWithOperators`,
  `Papers.arxiv_2206_09235.exists_bellman_solution_of_isRecursiveDynamicFilter`: general
  recursive risk-averse Bellman equations and optimality verification.

## Source correspondence

* Section 5 preamble: quasi-Markov policies and recursive belief feedback.
* Section 5.4: dynamic programming and optimal quasi-Markov control for general
  recursive dynamic risk filters.

## Formalization Notes

* Without the positivity assumption $P^\pi(\widehat H_t = h_t) > 0$ from Section 2,
  `posteriorBelief` agrees with `recBelief` on reachable histories (`historyProb ≠ 0`).
  `globalQMPPolicy` (and `optGlobalPolicy`) uses `posteriorBelief` recursively across all
  histories, satisfying `IsQuasiMarkovPolicy` globally while agreeing with `qmpPolicy`
  (`optPolicy`) on all reachable histories; under global positivity, `qmpPolicy` itself satisfies
  `IsQuasiMarkovPolicy` (`isQuasiMarkovPolicy_qmpPolicy_of_pos`).
* In Theorem 5.6, the display index range writes $t = T - 1, \dots, 1$ after setting
  $v^*_{T+1}(x) = V^*(x)$; extending the transition risk family by $\sigma_T = 0$ with $V^* = 0$
  unifies all stages $t = 1, \dots, T$ (`bellmanActionObj_eq_extTransitionMap`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2206_09235

/-! ### 1. Quasi-Markov Policies and Canonical Belief-Feedback Generation -/

/-- Stagewise decision-rule family `(φ_t)_{t=1}^T` mapping current state `x ∈ X` and parameter
belief `ξ ∈ ProbabilityMeasure Θ` to a control action `u ∈ U`. -/
abbrev QMPSelector (X U Θ : Type*) [MeasurableSpace Θ] (T : ℕ) : Type _ :=
  Set.Icc 1 T → X → ProbabilityMeasure Θ → U

section QuasiMarkovPolicies

variable {X U Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]

/-- Belief trajectory `ξ̂^{π*, h}_t` recursively generated along state history `h` from prior `ξ₁`
and decision selector `φ : QMPSelector X U Θ T`. -/
def qmpBelief {t T : ℕ} (K : TransitionLaw X U Θ) (φ : QMPSelector X U Θ T)
    (ξ₁ : ProbabilityMeasure Θ) (ht₁ : 1 ≤ t) (htT : t ≤ T)
    (h : StateHistory X t) : ProbabilityMeasure Θ :=
  match t with
  | 0 => nomatch ht₁
  | 1 => ξ₁
  | s + 2 =>
    let hs₁ := Nat.le_add_left 1 s
    let hsT := (Nat.le_succ (s + 1)).trans htT
    let hp := prefixHistory (Nat.le_succ (s + 1)) h
    let ξp := qmpBelief K φ ξ₁ hs₁ hsT hp
    bayesUpdate K (currentState hs₁ hp)
      (φ ⟨s + 1, Set.mem_Icc.mpr ⟨hs₁, hsT⟩⟩ (currentState hs₁ hp) ξp)
      (currentState (Nat.le_add_left 1 (s + 1)) h) ξp

/-- Canonical history policy `π^*` generated from `φ : QMPSelector X U Θ T` and prior `ξ₁` via
`π^*_t(h_t) = φ_t(x_t, ξ̂^{π*, h_t}_t)`. -/
def qmpPolicy {T : ℕ} (K : TransitionLaw X U Θ) (φ : QMPSelector X U Θ T)
    (ξ₁ : ProbabilityMeasure Θ) : Policy X U T :=
  fun t h ↦ φ t (currentState t.2.1 h) (qmpBelief K φ ξ₁ t.2.1 t.2.2 h)

theorem qmpPolicy_def {T : ℕ} (K : TransitionLaw X U Θ) (φ : QMPSelector X U Θ T)
    (ξ₁ : ProbabilityMeasure Θ) :
    qmpPolicy K φ ξ₁ = fun t h ↦ φ t (currentState t.2.1 h) (qmpBelief K φ ξ₁ t.2.1 t.2.2 h) :=
  (rfl)

@[simp, grind =] theorem qmpPolicy_apply {T : ℕ} (K : TransitionLaw X U Θ)
    (φ : QMPSelector X U Θ T) (ξ₁ : ProbabilityMeasure Θ) (t : Set.Icc 1 T)
    (h : StateHistory X t.val) :
    qmpPolicy K φ ξ₁ t h = φ t (currentState t.2.1 h) (qmpBelief K φ ξ₁ t.2.1 t.2.2 h) := (rfl)

@[simp, grind =] theorem qmpBelief_one {T : ℕ} (K : TransitionLaw X U Θ)
    (φ : QMPSelector X U Θ T) (ξ₁ : ProbabilityMeasure Θ) (hT : 1 ≤ T) (h : StateHistory X 1) :
    qmpBelief K φ ξ₁ le_rfl hT h = ξ₁ := (rfl)

@[grind =] theorem qmpPolicy_one {T : ℕ} (K : TransitionLaw X U Θ)
    (φ : QMPSelector X U Θ T) (ξ₁ : ProbabilityMeasure Θ) (hT : 1 ≤ T) (h : StateHistory X 1) :
    qmpPolicy K φ ξ₁ ⟨1, ⟨le_rfl, hT⟩⟩ h =
      φ ⟨1, ⟨le_rfl, hT⟩⟩ (currentState le_rfl h) ξ₁ := (rfl)

@[simp, grind =] theorem qmpBelief_snocHistory {t T : ℕ} (K : TransitionLaw X U Θ)
    (φ : QMPSelector X U Θ T) (ξ₁ : ProbabilityMeasure Θ) (ht₁ : 1 ≤ t) (ht : t < T)
    (h : StateHistory X t) (x' : X) :
    qmpBelief K φ ξ₁ (Nat.le_add_left 1 t) ht (snocHistory h x') =
      bayesUpdate K (currentState ht₁ h)
        (qmpPolicy K φ ξ₁ ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩ h) x'
        (qmpBelief K φ ξ₁ ht₁ ht.le h) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht₁
  simp [qmpBelief, qmpPolicy]

/-- Stagewise Bayes update identity for `qmpBelief` along arbitrary length-`(s + 1)` histories. -/
theorem qmpBelief_succ {s T : ℕ} (K : TransitionLaw X U Θ) (φ : QMPSelector X U Θ T)
    (ξ₁ : ProbabilityMeasure Θ) (hs₁ : 1 ≤ s) (hs : s < T) (h : StateHistory X (s + 1)) :
    qmpBelief K φ ξ₁ (Nat.le_add_left 1 s) hs h =
      let hp := prefixHistory (Nat.le_succ s) h
      bayesUpdate K (currentState hs₁ hp)
        (qmpPolicy K φ ξ₁ ⟨s, Set.mem_Icc.mpr ⟨hs₁, hs.le⟩⟩ hp)
        (currentState (Nat.le_add_left 1 s) h) (qmpBelief K φ ξ₁ hs₁ hs.le hp) := by
  conv_lhs => rw [← snocHistory_prefixHistory_currentState h, qmpBelief_snocHistory K φ ξ₁ hs₁ hs]

/-- The general recursive belief `recBelief` evaluated under `qmpPolicy K φ ξ₁` coincides with
`qmpBelief K φ ξ₁` at every stage and state history. -/
theorem recBelief_qmpPolicy {t T : ℕ} (K : TransitionLaw X U Θ) (φ : QMPSelector X U Θ T)
    (ξ₁ : ProbabilityMeasure Θ) (ht₁ : 1 ≤ t) (htT : t ≤ T) (h : StateHistory X t) :
    recBelief K (qmpPolicy K φ ξ₁) ξ₁ ht₁ htT h = qmpBelief K φ ξ₁ ht₁ htT h := by
  induction t, ht₁ using Nat.le_induction with
  | base => rw [recBelief_one, qmpBelief_one]
  | succ s hs₁ ih =>
    rw [← snocHistory_prefixHistory_currentState h, recBelief_snocHistory hs₁ htT,
      qmpBelief_snocHistory K φ ξ₁ hs₁ htT, ih (Nat.le_of_succ_le htT)]

/-- Function-level equality between `recBelief` under `qmpPolicy K φ ξ₁` and `qmpBelief`. -/
theorem recBelief_qmpPolicy_eq {t T : ℕ} (K : TransitionLaw X U Θ) (φ : QMPSelector X U Θ T)
    (ξ₁ : ProbabilityMeasure Θ) :
    recBelief (t := t) K (qmpPolicy K φ ξ₁) ξ₁ = qmpBelief (t := t) K φ ξ₁ := by
  funext ht₁ htT h
  exact recBelief_qmpPolicy K φ ξ₁ ht₁ htT h

/-- If the decision selector `φ` takes values in `U_adm t x` for all `(t, x, ξ)`, then the induced
policy `qmpPolicy K φ ξ₁` is admissible. -/
theorem isAdmissiblePolicy_qmpPolicy {T : ℕ} {U_adm : Set.Icc 1 T → X → Set U}
    (K : TransitionLaw X U Θ) {φ : QMPSelector X U Θ T} (ξ₁ : ProbabilityMeasure Θ)
    (hφ : ∀ (t : Set.Icc 1 T) (x : X) (ξ : ProbabilityMeasure Θ), φ t x ξ ∈ U_adm t x) :
    IsAdmissiblePolicy U_adm (qmpPolicy K φ ξ₁) :=
  (isAdmissiblePolicy_iff U_adm _).mpr fun t h ↦
    hφ t (currentState t.2.1 h) (qmpBelief K φ ξ₁ t.2.1 t.2.2 h)

variable [Countable X] [MeasurableSingletonClass X] [Nonempty X]
  [Countable Θ] [MeasurableSingletonClass Θ]

/-- Global quasi-Markov property requiring `π_t(h_t) = φ_t(x_t, ξ^{π, h_t}_t)` at all state
histories `h_t`. -/
def IsQuasiMarkovPolicy {T : ℕ} (K : TransitionLaw X U Θ) (hT : 1 ≤ T) (x₁ : X)
    (ξ₁ : ProbabilityMeasure Θ) (π : Policy X U T) : Prop :=
  ∃ φ : QMPSelector X U Θ T, ∀ (t : Set.Icc 1 T) (h : StateHistory X t.val),
    π t h = φ t (currentState (Set.mem_Icc.mp t.2).1 h)
      (posteriorBelief K π hT x₁ ξ₁ (Set.mem_Icc.mp t.2).2 h)

@[simp, grind =] theorem isQuasiMarkovPolicy_iff {T : ℕ} {K : TransitionLaw X U Θ} {hT : 1 ≤ T}
    {x₁ : X} {ξ₁ : ProbabilityMeasure Θ} {π : Policy X U T} :
    IsQuasiMarkovPolicy K hT x₁ ξ₁ π ↔
      ∃ φ : QMPSelector X U Θ T, ∀ (t : Set.Icc 1 T) (h : StateHistory X t.val),
        π t h = φ t (currentState (Set.mem_Icc.mp t.2).1 h)
          (posteriorBelief K π hT x₁ ξ₁ (Set.mem_Icc.mp t.2).2 h) := Iff.rfl

/-- Reachable-history quasi-Markov property requiring `π_t(h_t) = φ_t(x_t, ξ^{π, h_t}_t)` at all
histories `h_t` having nonzero probability `historyProb K π hT x₁ ξ₁ _ h_t ≠ 0`. -/
def IsReachableQuasiMarkovPolicy {T : ℕ} (K : TransitionLaw X U Θ) (hT : 1 ≤ T) (x₁ : X)
    (ξ₁ : ProbabilityMeasure Θ) (π : Policy X U T) : Prop :=
  ∃ φ : QMPSelector X U Θ T, ∀ (t : Set.Icc 1 T) (h : StateHistory X t.val),
    historyProb K π hT x₁ ξ₁ (Set.mem_Icc.mp t.2).2 h ≠ 0 →
      π t h = φ t (currentState (Set.mem_Icc.mp t.2).1 h)
        (posteriorBelief K π hT x₁ ξ₁ (Set.mem_Icc.mp t.2).2 h)

@[simp, grind =] theorem isReachableQuasiMarkovPolicy_iff {T : ℕ} {K : TransitionLaw X U Θ}
    {hT : 1 ≤ T} {x₁ : X} {ξ₁ : ProbabilityMeasure Θ} {π : Policy X U T} :
    IsReachableQuasiMarkovPolicy K hT x₁ ξ₁ π ↔
      ∃ φ : QMPSelector X U Θ T, ∀ (t : Set.Icc 1 T) (h : StateHistory X t.val),
        historyProb K π hT x₁ ξ₁ (Set.mem_Icc.mp t.2).2 h ≠ 0 →
          π t h = φ t (currentState (Set.mem_Icc.mp t.2).1 h)
            (posteriorBelief K π hT x₁ ξ₁ (Set.mem_Icc.mp t.2).2 h) := Iff.rfl

/-- Every globally quasi-Markov policy is quasi-Markov on reachable histories. -/
theorem IsQuasiMarkovPolicy.isReachableQuasiMarkovPolicy {T : ℕ} {K : TransitionLaw X U Θ}
    {hT : 1 ≤ T} {x₁ : X} {ξ₁ : ProbabilityMeasure Θ} {π : Policy X U T}
    (hπ : IsQuasiMarkovPolicy K hT x₁ ξ₁ π) :
    IsReachableQuasiMarkovPolicy K hT x₁ ξ₁ π :=
  let ⟨φ, hφ⟩ := hπ; ⟨φ, fun t h _ ↦ hφ t h⟩

/-- For any decision selector `φ`, `qmpPolicy K φ ξ₁` satisfies `IsReachableQuasiMarkovPolicy`
with witness `φ`. -/
theorem isReachableQuasiMarkovPolicy_qmpPolicy {T : ℕ} (K : TransitionLaw X U Θ)
    (φ : QMPSelector X U Θ T) (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) :
    IsReachableQuasiMarkovPolicy K hT x₁ ξ₁ (qmpPolicy K φ ξ₁) :=
  ⟨φ, fun t h hpos ↦ by
    rw [qmpPolicy_apply, posteriorBelief_eq_recBelief (Set.mem_Icc.mp t.2).1 hpos,
      recBelief_qmpPolicy]⟩

/-- Under the global positivity assumption `historyProb ≠ 0`, `qmpPolicy K φ ξ₁` satisfies
`IsQuasiMarkovPolicy`. -/
theorem isQuasiMarkovPolicy_qmpPolicy_of_pos {T : ℕ} (K : TransitionLaw X U Θ)
    (φ : QMPSelector X U Θ T) (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ)
    (hpos : ∀ (t : Set.Icc 1 T) (h : StateHistory X t.val),
      historyProb K (qmpPolicy K φ ξ₁) hT x₁ ξ₁ (Set.mem_Icc.mp t.2).2 h ≠ 0) :
    IsQuasiMarkovPolicy K hT x₁ ξ₁ (qmpPolicy K φ ξ₁) :=
  let ⟨φ', hφ'⟩ := isReachableQuasiMarkovPolicy_qmpPolicy K φ hT x₁ ξ₁
  ⟨φ', fun t h ↦ hφ' t h (hpos t h)⟩

private def globalQMPPrefix {T : ℕ} (K : TransitionLaw X U Θ) (φ : QMPSelector X U Θ T)
    (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) : ℕ → Policy X U T
  | 0 => fun t h ↦ φ t (currentState (Set.mem_Icc.mp t.2).1 h) ξ₁
  | n + 1 => fun t h ↦
      if t.val = n + 1 then
        φ t (currentState (Set.mem_Icc.mp t.2).1 h)
          (posteriorBelief K (globalQMPPrefix K φ hT x₁ ξ₁ n) hT x₁ ξ₁
            (Set.mem_Icc.mp t.2).2 h)
      else globalQMPPrefix K φ hT x₁ ξ₁ n t h

private theorem globalQMPPrefix_eq_of_le {T : ℕ} (K : TransitionLaw X U Θ)
    (φ : QMPSelector X U Θ T) (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ)
    {n m : ℕ} (hnm : n ≤ m) {t : Set.Icc 1 T} (htn : t.val ≤ n) (h : StateHistory X t.val) :
    globalQMPPrefix K φ hT x₁ ξ₁ m t h = globalQMPPrefix K φ hT x₁ ξ₁ n t h := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hne : t.val ≠ k + 1 := by omega
    dsimp only [globalQMPPrefix]
    rw [ite_eq_right hne, ih]

/-- Globally quasi-Markov policy `π^*` generated recursively from `φ : QMPSelector X U Θ T` and
prior `ξ₁` using `posteriorBelief` at every state history `h_t`, agreeing with `qmpPolicy K φ ξ₁`
on all reachable histories (`historyProb ≠ 0`). -/
def globalQMPPolicy {T : ℕ} (K : TransitionLaw X U Θ) (φ : QMPSelector X U Θ T)
    (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) : Policy X U T :=
  globalQMPPrefix K φ hT x₁ ξ₁ T

@[simp, grind =] theorem globalQMPPolicy_apply {T : ℕ} (K : TransitionLaw X U Θ)
    (φ : QMPSelector X U Θ T) (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ)
    (t : Set.Icc 1 T) (h : StateHistory X t.val) :
    globalQMPPolicy K φ hT x₁ ξ₁ t h =
      φ t (currentState (Set.mem_Icc.mp t.2).1 h)
        (posteriorBelief K (globalQMPPolicy K φ hT x₁ ξ₁) hT x₁ ξ₁
          (Set.mem_Icc.mp t.2).2 h) := by
  obtain ⟨ht₁, htT⟩ := Set.mem_Icc.mp t.2
  rw [globalQMPPolicy, globalQMPPrefix_eq_of_le K φ hT x₁ ξ₁ htT le_rfl h]
  have ht_pos : t.val = (t.val - 1) + 1 := by omega
  conv_lhs => rw [ht_pos]; dsimp only [globalQMPPrefix]; rw [ite_eq_left ht_pos]
  congr 1
  refine (posteriorBelief_congr ht₁ htT h fun s hs₁ hst ↦ ?_).symm
  exact globalQMPPrefix_eq_of_le K φ hT x₁ ξ₁ ((Nat.sub_le t.val 1).trans htT)
    (Nat.le_pred_of_lt hst) _

/-- For any decision selector `φ`, `globalQMPPolicy K φ hT x₁ ξ₁` satisfies global
`IsQuasiMarkovPolicy` with witness `φ`. -/
theorem isQuasiMarkovPolicy_globalQMPPolicy {T : ℕ} (K : TransitionLaw X U Θ)
    (φ : QMPSelector X U Θ T) (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) :
    IsQuasiMarkovPolicy K hT x₁ ξ₁ (globalQMPPolicy K φ hT x₁ ξ₁) :=
  ⟨φ, fun t h ↦ globalQMPPolicy_apply K φ hT x₁ ξ₁ t h⟩

/-- If `φ` takes values in `U_adm t x`, then `globalQMPPolicy K φ hT x₁ ξ₁` is admissible. -/
theorem isAdmissiblePolicy_globalQMPPolicy {T : ℕ} {U_adm : Set.Icc 1 T → X → Set U}
    (K : TransitionLaw X U Θ) {φ : QMPSelector X U Θ T} (hT : 1 ≤ T) (x₁ : X)
    (ξ₁ : ProbabilityMeasure Θ)
    (hφ : ∀ (t : Set.Icc 1 T) (x : X) (ξ : ProbabilityMeasure Θ), φ t x ξ ∈ U_adm t x) :
    IsAdmissiblePolicy U_adm (globalQMPPolicy K φ hT x₁ ξ₁) :=
  (isAdmissiblePolicy_iff U_adm _).mpr fun t h ↦ by
    rw [globalQMPPolicy_apply]; exact hφ t _ _

private theorem recBelief_globalQMPPolicy_eq_qmpBelief {t T : ℕ} (K : TransitionLaw X U Θ)
    (φ : QMPSelector X U Θ T) (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ)
    (ht₁ : 1 ≤ t) (htT : t ≤ T) (h : StateHistory X t)
    (hpos : historyProb K (globalQMPPolicy K φ hT x₁ ξ₁) hT x₁ ξ₁ htT h ≠ 0) :
    recBelief K (globalQMPPolicy K φ hT x₁ ξ₁) ξ₁ ht₁ htT h =
      qmpBelief K φ ξ₁ ht₁ htT h := by
  induction t, ht₁ using Nat.le_induction with
  | base => rw [recBelief_one, qmpBelief_one]
  | succ s hs₁ ih =>
    have hh : h = snocHistory (prefixHistory (Nat.le_succ s) h)
        (currentState (Nat.le_add_left 1 s) h) := (snocHistory_prefixHistory_currentState h).symm
    have hpos_snoc : historyProb K (globalQMPPolicy K φ hT x₁ ξ₁) hT x₁ ξ₁ htT
        (snocHistory (prefixHistory (Nat.le_succ s) h)
          (currentState (Nat.le_add_left 1 s) h)) ≠ 0 := hh ▸ hpos
    have hpos_p := (history_and_denom_ne_zero_of_snocHistory_ne_zero hs₁ htT hpos_snoc).1
    have ihp := ih (Nat.le_of_succ_le htT) (prefixHistory (Nat.le_succ s) h) hpos_p
    conv_lhs => rw [hh, recBelief_snocHistory hs₁ htT]
    conv_rhs => rw [hh, qmpBelief_snocHistory K φ ξ₁ hs₁ htT]
    rw [ihp, globalQMPPolicy_apply, posteriorBelief_eq_recBelief hs₁ hpos_p, ihp, qmpPolicy_apply]

/-- On every reachable history (`historyProb ≠ 0`), `globalQMPPolicy` agrees with `qmpPolicy`. -/
theorem globalQMPPolicy_eq_qmpPolicy_of_ne_zero {T : ℕ} (K : TransitionLaw X U Θ)
    (φ : QMPSelector X U Θ T) (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ)
    (t : Set.Icc 1 T) (h : StateHistory X t.val)
    (hpos : historyProb K (globalQMPPolicy K φ hT x₁ ξ₁) hT x₁ ξ₁
      (Set.mem_Icc.mp t.2).2 h ≠ 0) :
    globalQMPPolicy K φ hT x₁ ξ₁ t h = qmpPolicy K φ ξ₁ t h := by
  rw [globalQMPPolicy_apply, qmpPolicy_apply,
    posteriorBelief_eq_recBelief (Set.mem_Icc.mp t.2).1 hpos,
    recBelief_globalQMPPolicy_eq_qmpBelief K φ hT x₁ ξ₁ _ _ h hpos]

end QuasiMarkovPolicies

/-! ### 2. General Recursive Risk-Averse Dynamic Programming and Verification -/

section SupportMonotonicity

variable {α : Type*} [MeasurableSpace α]

/-- A risk map satisfying `HasSupportPropertyMap` depends on `f` only through its restriction to
`atomSupp μ`. -/
theorem congr_of_eq_on_atomSupp {r : (α → ℝ) → ProbabilityMeasure α → ℝ}
    (hsupp : HasSupportPropertyMap r) {f g : α → ℝ} {μ : ProbabilityMeasure α}
    (hfg : ∀ a ∈ atomSupp μ, f a = g a) : r f μ = r g μ := by
  rw [hasSupportPropertyMap_iff.mp hsupp f μ, hasSupportPropertyMap_iff.mp hsupp g μ]
  refine congrArg (fun h ↦ r h μ) (funext fun a ↦ ?_)
  by_cases ha : a ∈ atomSupp μ
  · simp [ha, hfg a ha]
  · simp [ha]

/-- A monotonic risk map satisfying `HasSupportPropertyMap` is monotonic with respect to pointwise
inequalities holding on `atomSupp μ`. -/
theorem mono_of_le_on_atomSupp {r : (α → ℝ) → ProbabilityMeasure α → ℝ}
    (hmono : IsMonotonicMap r) (hsupp : HasSupportPropertyMap r) {f g : α → ℝ}
    {μ : ProbabilityMeasure α} (hfg : ∀ a ∈ atomSupp μ, f a ≤ g a) : r f μ ≤ r g μ := by
  rw [hasSupportPropertyMap_iff.mp hsupp f μ, hasSupportPropertyMap_iff.mp hsupp g μ]
  refine isMonotonicMap_iff.mp hmono (fun a ↦ ?_) μ
  by_cases ha : a ∈ atomSupp μ
  · simp [ha, hfg a ha]
  · simp [ha]

end SupportMonotonicity

section GreedySelector

variable {X U Θ : Type*} [MeasurableSpace Θ] [Finite U]

/-- Greedy decision selector choosing an admissible control `u ∈ U_adm t x` minimizing a
stage-action objective `Q t x ξ`. -/
def greedyQMPSelector {T : ℕ} (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty)
    (Q : Set.Icc 1 T → X → ProbabilityMeasure Θ → U → ℝ) : QMPSelector X U Θ T :=
  fun t x ξ ↦
    let s := (Set.toFinite (U_adm t x)).toFinset
    let hs : s.Nonempty := (Set.Finite.toFinset_nonempty _).mpr (hU t x)
    Classical.choose (Finset.exists_mem_eq_inf' hs (Q t x ξ))

theorem greedyQMPSelector_mem {T : ℕ} (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty)
    (Q : Set.Icc 1 T → X → ProbabilityMeasure Θ → U → ℝ) (t : Set.Icc 1 T) (x : X)
    (ξ : ProbabilityMeasure Θ) :
    greedyQMPSelector U_adm hU Q t x ξ ∈ U_adm t x := by
  have hm := (Classical.choose_spec (Finset.exists_mem_eq_inf'
    ((Set.Finite.toFinset_nonempty (Set.toFinite (U_adm t x))).mpr (hU t x)) (Q t x ξ))).1
  exact (Set.Finite.mem_toFinset _).mp hm

theorem apply_greedyQMPSelector_eq_inf' {T : ℕ} (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty)
    (Q : Set.Icc 1 T → X → ProbabilityMeasure Θ → U → ℝ) (t : Set.Icc 1 T) (x : X)
    (ξ : ProbabilityMeasure Θ) :
    Q t x ξ (greedyQMPSelector U_adm hU Q t x ξ) =
      ((Set.toFinite (U_adm t x)).toFinset).inf'
        ((Set.Finite.toFinset_nonempty _).mpr (hU t x)) (Q t x ξ) :=
  (Classical.choose_spec (Finset.exists_mem_eq_inf'
    ((Set.Finite.toFinset_nonempty (Set.toFinite (U_adm t x))).mpr (hU t x)) (Q t x ξ))).2.symm

end GreedySelector

section ExtTransition

variable {X Θ : Type*} [MeasurableSpace X]

/-- Extension of `σ : Set.Ico 1 T → Θ → TransitionRiskMap X` to `Set.Icc 1 T` by setting the
terminal transition map `σ_T` to `0`. -/
def extTransitionMap {T : ℕ} (σ : Set.Ico 1 T → Θ → TransitionRiskMap X)
    (t : Set.Icc 1 T) (θ : Θ) : TransitionRiskMap X :=
  if ht : t.val < T then σ ⟨t.val, Set.mem_Ico.mpr ⟨(Set.mem_Icc.mp t.2).1, ht⟩⟩ θ else 0

@[simp, grind =] theorem extTransitionMap_of_lt {T : ℕ}
    (σ : Set.Ico 1 T → Θ → TransitionRiskMap X) {t : Set.Icc 1 T} (ht : t.val < T) (θ : Θ) :
    extTransitionMap σ t θ = σ ⟨t.val, Set.mem_Ico.mpr ⟨(Set.mem_Icc.mp t.2).1, ht⟩⟩ θ := by
  unfold extTransitionMap; exact dite_eq_left ht

@[simp, grind =] theorem extTransitionMap_terminal {T : ℕ}
    (σ : Set.Ico 1 T → Θ → TransitionRiskMap X) (hT : 1 ≤ T) (θ : Θ) :
    extTransitionMap σ ⟨T, Set.mem_Icc.mpr ⟨hT, le_rfl⟩⟩ θ = 0 := by
  unfold extTransitionMap; exact dite_eq_right (lt_irrefl T)

end ExtTransition

section GeneralBellmanRecursion

variable {X U Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] [Finite U]

/-- Optimal Bellman value function `v^*_t(x, ξ)` defined by backward recursion on `T - t.val` for
marginal operators `ρHat` and transition operators `σ`. -/
def bellmanVal {T : ℕ} (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (ρHat : Set.Icc 1 T → MarginalRiskMap Θ) (σ : Set.Ico 1 T → Θ → TransitionRiskMap X)
    (t : Set.Icc 1 T) (x : X) (ξ : ProbabilityMeasure Θ) : ℝ :=
  let s := (Set.toFinite (U_adm t x)).toFinset
  let hs : s.Nonempty := (Set.Finite.toFinset_nonempty _).mpr (hU t x)
  if ht : t.val < T then
    s.inf' hs fun u ↦ ρHat t (fun θ ↦ c t x u θ +
      σ ⟨t.val, Set.mem_Ico.mpr ⟨(Set.mem_Icc.mp t.2).1, ht⟩⟩ θ
        (fun x' ↦ bellmanVal K U_adm hU c ρHat σ
          ⟨t.val + 1, Set.mem_Icc.mpr ⟨Nat.le_add_left 1 t.val, ht⟩⟩
          x' (bayesUpdate K x u x' ξ)) (K θ x u)) ξ
  else
    s.inf' hs fun u ↦ ρHat t (fun θ ↦ c t x u θ) ξ
termination_by T - t.val

/-- Stage-`t` Bellman action objective evaluated at control `u ∈ U`. -/
def bellmanActionObj {T : ℕ} (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (ρHat : Set.Icc 1 T → MarginalRiskMap Θ) (σ : Set.Ico 1 T → Θ → TransitionRiskMap X)
    (t : Set.Icc 1 T) (x : X) (ξ : ProbabilityMeasure Θ) (u : U) : ℝ :=
  if ht : t.val < T then
    ρHat t (fun θ ↦ c t x u θ +
      σ ⟨t.val, Set.mem_Ico.mpr ⟨(Set.mem_Icc.mp t.2).1, ht⟩⟩ θ
        (fun x' ↦ bellmanVal K U_adm hU c ρHat σ
          ⟨t.val + 1, Set.mem_Icc.mpr ⟨Nat.le_add_left 1 t.val, ht⟩⟩
          x' (bayesUpdate K x u x' ξ)) (K θ x u)) ξ
  else
    ρHat t (fun θ ↦ c t x u θ) ξ

theorem bellmanActionObj_of_lt {T : ℕ} (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (ρHat : Set.Icc 1 T → MarginalRiskMap Θ) (σ : Set.Ico 1 T → Θ → TransitionRiskMap X)
    {t : Set.Icc 1 T} (ht : t.val < T) (x : X) (ξ : ProbabilityMeasure Θ) (u : U) :
    bellmanActionObj K U_adm hU c ρHat σ t x ξ u =
      ρHat t (fun θ ↦ c t x u θ +
        σ ⟨t.val, Set.mem_Ico.mpr ⟨(Set.mem_Icc.mp t.2).1, ht⟩⟩ θ
          (fun x' ↦ bellmanVal K U_adm hU c ρHat σ
            ⟨t.val + 1, Set.mem_Icc.mpr ⟨Nat.le_add_left 1 t.val, ht⟩⟩
            x' (bayesUpdate K x u x' ξ)) (K θ x u)) ξ := by
  unfold bellmanActionObj; exact dite_eq_left ht

@[simp, grind =] theorem bellmanActionObj_terminal {T : ℕ} (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (ρHat : Set.Icc 1 T → MarginalRiskMap Θ)
    (σ : Set.Ico 1 T → Θ → TransitionRiskMap X) (hT : 1 ≤ T) (x : X)
    (ξ : ProbabilityMeasure Θ) (u : U) :
    bellmanActionObj K U_adm hU c ρHat σ ⟨T, Set.mem_Icc.mpr ⟨hT, le_rfl⟩⟩ x ξ u =
      ρHat ⟨T, Set.mem_Icc.mpr ⟨hT, le_rfl⟩⟩
        (fun θ ↦ c ⟨T, Set.mem_Icc.mpr ⟨hT, le_rfl⟩⟩ x u θ) ξ := by
  unfold bellmanActionObj; exact dite_eq_right (lt_irrefl T)

theorem bellmanVal_eq_inf' {T : ℕ} (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (ρHat : Set.Icc 1 T → MarginalRiskMap Θ) (σ : Set.Ico 1 T → Θ → TransitionRiskMap X)
    (t : Set.Icc 1 T) (x : X) (ξ : ProbabilityMeasure Θ) :
    bellmanVal K U_adm hU c ρHat σ t x ξ =
      ((Set.toFinite (U_adm t x)).toFinset).inf'
        ((Set.Finite.toFinset_nonempty _).mpr (hU t x))
        (bellmanActionObj K U_adm hU c ρHat σ t x ξ) := by
  conv_lhs => rw [bellmanVal]
  by_cases ht : t.val < T
  · simp [ht, bellmanActionObj_of_lt _ _ _ _ _ _ ht]
  · rw [dite_eq_right ht]
    congr 1; ext u
    rw [bellmanActionObj, dite_eq_right ht]

theorem bellmanVal_le_bellmanActionObj {T : ℕ} (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (ρHat : Set.Icc 1 T → MarginalRiskMap Θ)
    (σ : Set.Ico 1 T → Θ → TransitionRiskMap X) (t : Set.Icc 1 T) (x : X)
    (ξ : ProbabilityMeasure Θ) {u : U} (hu : u ∈ U_adm t x) :
    bellmanVal K U_adm hU c ρHat σ t x ξ ≤ bellmanActionObj K U_adm hU c ρHat σ t x ξ u := by
  rw [bellmanVal_eq_inf']
  exact Finset.inf'_le _ ((Set.Finite.mem_toFinset _).mpr hu)

theorem le_bellmanVal_iff {T : ℕ} {K : TransitionLaw X U Θ} {U_adm : Set.Icc 1 T → X → Set U}
    {hU : ∀ t x, (U_adm t x).Nonempty} {c : Set.Icc 1 T → X → U → Θ → ℝ}
    {ρHat : Set.Icc 1 T → MarginalRiskMap Θ} {σ : Set.Ico 1 T → Θ → TransitionRiskMap X}
    {t : Set.Icc 1 T} {x : X} {ξ : ProbabilityMeasure Θ} {b : ℝ} :
    b ≤ bellmanVal K U_adm hU c ρHat σ t x ξ ↔
      ∀ u ∈ U_adm t x, b ≤ bellmanActionObj K U_adm hU c ρHat σ t x ξ u := by
  rw [bellmanVal_eq_inf', Finset.le_inf'_iff]
  simp only [Set.Finite.mem_toFinset]

/-- Greedy optimal quasi-Markov selector `φ_t(x, ξ)` attaining `bellmanVal` on `U_adm t x`. -/
def optQMPSelector {T : ℕ} (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (ρHat : Set.Icc 1 T → MarginalRiskMap Θ) (σ : Set.Ico 1 T → Θ → TransitionRiskMap X) :
    QMPSelector X U Θ T :=
  greedyQMPSelector U_adm hU (bellmanActionObj K U_adm hU c ρHat σ)

theorem optQMPSelector_def {T : ℕ} (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (ρHat : Set.Icc 1 T → MarginalRiskMap Θ) (σ : Set.Ico 1 T → Θ → TransitionRiskMap X) :
    optQMPSelector K U_adm hU c ρHat σ =
      greedyQMPSelector U_adm hU (bellmanActionObj K U_adm hU c ρHat σ) := (rfl)

theorem optQMPSelector_mem {T : ℕ} (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (ρHat : Set.Icc 1 T → MarginalRiskMap Θ) (σ : Set.Ico 1 T → Θ → TransitionRiskMap X)
    (t : Set.Icc 1 T) (x : X) (ξ : ProbabilityMeasure Θ) :
    optQMPSelector K U_adm hU c ρHat σ t x ξ ∈ U_adm t x :=
  greedyQMPSelector_mem U_adm hU _ t x ξ

@[simp, grind =] theorem bellmanActionObj_optQMPSelector {T : ℕ} (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (ρHat : Set.Icc 1 T → MarginalRiskMap Θ)
    (σ : Set.Ico 1 T → Θ → TransitionRiskMap X) (t : Set.Icc 1 T) (x : X)
    (ξ : ProbabilityMeasure Θ) :
    bellmanActionObj K U_adm hU c ρHat σ t x ξ (optQMPSelector K U_adm hU c ρHat σ t x ξ) =
      bellmanVal K U_adm hU c ρHat σ t x ξ := by
  rw [optQMPSelector,
    apply_greedyQMPSelector_eq_inf' U_adm hU (bellmanActionObj K U_adm hU c ρHat σ) t x ξ,
    ← bellmanVal_eq_inf']

/-- `bellmanVal` is the least element of the set of admissible action values `bellmanActionObj`
over `U_adm t x`. -/
theorem isLeast_bellmanVal {T : ℕ} (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (ρHat : Set.Icc 1 T → MarginalRiskMap Θ) (σ : Set.Ico 1 T → Θ → TransitionRiskMap X)
    (t : Set.Icc 1 T) (x : X) (ξ : ProbabilityMeasure Θ) :
    IsLeast (bellmanActionObj K U_adm hU c ρHat σ t x ξ '' U_adm t x)
      (bellmanVal K U_adm hU c ρHat σ t x ξ) :=
  ⟨⟨optQMPSelector K U_adm hU c ρHat σ t x ξ, optQMPSelector_mem _ _ _ _ _ _ t x ξ,
    bellmanActionObj_optQMPSelector _ _ _ _ _ _ t x ξ⟩,
   by rintro _ ⟨u, hu, rfl⟩; exact bellmanVal_le_bellmanActionObj _ _ _ _ _ _ t x ξ hu⟩

/-- Extension of `bellmanVal` to stages `1 ≤ t ≤ T + 1` with terminal value `V^* = 0` at stage
`T + 1`. -/
def extBellmanVal {T : ℕ} (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (ρHat : Set.Icc 1 T → MarginalRiskMap Θ) (σ : Set.Ico 1 T → Θ → TransitionRiskMap X)
    (t : Set.Icc 1 (T + 1)) (x : X) (ξ : ProbabilityMeasure Θ) : ℝ :=
  if ht : t.val ≤ T then
    bellmanVal K U_adm hU c ρHat σ ⟨t.val, Set.mem_Icc.mpr ⟨(Set.mem_Icc.mp t.2).1, ht⟩⟩ x ξ
  else 0

@[simp, grind =] theorem extBellmanVal_of_le {T : ℕ} (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (ρHat : Set.Icc 1 T → MarginalRiskMap Θ)
    (σ : Set.Ico 1 T → Θ → TransitionRiskMap X) {t : Set.Icc 1 (T + 1)} (ht : t.val ≤ T)
    (x : X) (ξ : ProbabilityMeasure Θ) :
    extBellmanVal K U_adm hU c ρHat σ t x ξ =
      bellmanVal K U_adm hU c ρHat σ ⟨t.val, Set.mem_Icc.mpr ⟨(Set.mem_Icc.mp t.2).1, ht⟩⟩ x ξ := by
  unfold extBellmanVal; exact dite_eq_left ht

@[simp, grind =] theorem extBellmanVal_succ_T {T : ℕ} (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (ρHat : Set.Icc 1 T → MarginalRiskMap Θ)
    (σ : Set.Ico 1 T → Θ → TransitionRiskMap X) (x : X) (ξ : ProbabilityMeasure Θ) :
    extBellmanVal K U_adm hU c ρHat σ
      ⟨T + 1, Set.mem_Icc.mpr ⟨Nat.le_add_left 1 T, le_rfl⟩⟩ x ξ = 0 := by
  unfold extBellmanVal; exact dite_eq_right (Nat.not_le_of_gt (Nat.lt_succ_self T))

/-- Unified stage-`t` Bellman action representation over all `t ∈ Set.Icc 1 T` using
`extTransitionMap σ` (`σ_T = 0`) and `extBellmanVal` (`v^*_{T+1} = 0`). -/
theorem bellmanActionObj_eq_extTransitionMap {T : ℕ} (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (ρHat : Set.Icc 1 T → MarginalRiskMap Θ)
    (σ : Set.Ico 1 T → Θ → TransitionRiskMap X) (t : Set.Icc 1 T) (x : X)
    (ξ : ProbabilityMeasure Θ) (u : U) :
    bellmanActionObj K U_adm hU c ρHat σ t x ξ u =
      ρHat t (fun θ ↦ c t x u θ + extTransitionMap σ t θ
        (fun x' ↦ extBellmanVal K U_adm hU c ρHat σ
          ⟨t.val + 1, Set.mem_Icc.mpr
            ⟨Nat.le_add_left 1 t.val, Nat.add_le_add_right (Set.mem_Icc.mp t.2).2 1⟩⟩
          x' (bayesUpdate K x u x' ξ)) (K θ x u)) ξ := by
  by_cases ht : t.val < T
  · rw [bellmanActionObj_of_lt _ _ _ _ _ _ ht]
    congr 1; ext θ; congr 1
    simp [extTransitionMap, extBellmanVal, ht, Nat.succ_le_of_lt ht]
  · simp [bellmanActionObj, extTransitionMap, ht]

/-- Canonical optimal quasi-Markov policy `π^*` generated from `optQMPSelector` and prior `ξ₁`. -/
def optPolicy {T : ℕ} (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (ρHat : Set.Icc 1 T → MarginalRiskMap Θ) (σ : Set.Ico 1 T → Θ → TransitionRiskMap X)
    (ξ₁ : ProbabilityMeasure Θ) : Policy X U T :=
  qmpPolicy K (optQMPSelector K U_adm hU c ρHat σ) ξ₁

theorem optPolicy_def {T : ℕ} (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (ρHat : Set.Icc 1 T → MarginalRiskMap Θ) (σ : Set.Ico 1 T → Θ → TransitionRiskMap X)
    (ξ₁ : ProbabilityMeasure Θ) :
    optPolicy K U_adm hU c ρHat σ ξ₁ = qmpPolicy K (optQMPSelector K U_adm hU c ρHat σ) ξ₁ :=
  (rfl)

/-- The Bellman greedy policy `optPolicy` is admissible with respect to `U_adm`. -/
theorem isAdmissiblePolicy_optPolicy {T : ℕ} (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (ρHat : Set.Icc 1 T → MarginalRiskMap Θ)
    (σ : Set.Ico 1 T → Θ → TransitionRiskMap X) (ξ₁ : ProbabilityMeasure Θ) :
    IsAdmissiblePolicy U_adm (optPolicy K U_adm hU c ρHat σ ξ₁) :=
  isAdmissiblePolicy_qmpPolicy K ξ₁ (optQMPSelector_mem K U_adm hU c ρHat σ)

variable [Countable X] [MeasurableSingletonClass X] [Nonempty X]
  [Countable Θ] [MeasurableSingletonClass Θ]

/-- `optPolicy` satisfies `IsReachableQuasiMarkovPolicy`. -/
theorem isReachableQuasiMarkovPolicy_optPolicy {T : ℕ} (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (ρHat : Set.Icc 1 T → MarginalRiskMap Θ)
    (σ : Set.Ico 1 T → Θ → TransitionRiskMap X) (hT : 1 ≤ T) (x₁ : X)
    (ξ₁ : ProbabilityMeasure Θ) :
    IsReachableQuasiMarkovPolicy K hT x₁ ξ₁ (optPolicy K U_adm hU c ρHat σ ξ₁) :=
  isReachableQuasiMarkovPolicy_qmpPolicy K (optQMPSelector K U_adm hU c ρHat σ) hT x₁ ξ₁

/-- Globally quasi-Markov optimal policy `π^*` generated from `optQMPSelector` using
`posteriorBelief` at every state history. -/
def optGlobalPolicy {T : ℕ} (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (ρHat : Set.Icc 1 T → MarginalRiskMap Θ) (σ : Set.Ico 1 T → Θ → TransitionRiskMap X)
    (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) : Policy X U T :=
  globalQMPPolicy K (optQMPSelector K U_adm hU c ρHat σ) hT x₁ ξ₁

theorem optGlobalPolicy_def {T : ℕ} (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (ρHat : Set.Icc 1 T → MarginalRiskMap Θ) (σ : Set.Ico 1 T → Θ → TransitionRiskMap X)
    (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) :
    optGlobalPolicy K U_adm hU c ρHat σ hT x₁ ξ₁ =
      globalQMPPolicy K (optQMPSelector K U_adm hU c ρHat σ) hT x₁ ξ₁ :=
  (rfl)

/-- The globally quasi-Markov Bellman greedy policy `optGlobalPolicy` is admissible. -/
theorem isAdmissiblePolicy_optGlobalPolicy {T : ℕ} (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (ρHat : Set.Icc 1 T → MarginalRiskMap Θ)
    (σ : Set.Ico 1 T → Θ → TransitionRiskMap X) (hT : 1 ≤ T) (x₁ : X)
    (ξ₁ : ProbabilityMeasure Θ) :
    IsAdmissiblePolicy U_adm (optGlobalPolicy K U_adm hU c ρHat σ hT x₁ ξ₁) :=
  isAdmissiblePolicy_globalQMPPolicy K hT x₁ ξ₁ (optQMPSelector_mem K U_adm hU c ρHat σ)

/-- `optGlobalPolicy` satisfies global `IsQuasiMarkovPolicy`. -/
theorem isQuasiMarkovPolicy_optGlobalPolicy {T : ℕ} (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (ρHat : Set.Icc 1 T → MarginalRiskMap Θ)
    (σ : Set.Ico 1 T → Θ → TransitionRiskMap X) (hT : 1 ≤ T) (x₁ : X)
    (ξ₁ : ProbabilityMeasure Θ) :
    IsQuasiMarkovPolicy K hT x₁ ξ₁ (optGlobalPolicy K U_adm hU c ρHat σ hT x₁ ξ₁) :=
  isQuasiMarkovPolicy_globalQMPPolicy K (optQMPSelector K U_adm hU c ρHat σ) hT x₁ ξ₁

private theorem bellmanVal_le_mdpPolicyValue_aux {T : ℕ} {ρ : DynamicRiskFilter X Θ T}
    {ρHat : Set.Icc 1 T → MarginalRiskMap Θ} {σ : Set.Ico 1 T → Θ → TransitionRiskMap X}
    {K : TransitionLaw X U Θ} {U_adm : Set.Icc 1 T → X → Set U}
    (hU : ∀ t x, (U_adm t x).Nonempty) {c : Set.Icc 1 T → X → U → Θ → ℝ}
    {hT : 1 ≤ T} {x₁ : X} {ξ₁ : ProbabilityMeasure Θ}
    (hρHat : ∀ i, IsMonotonicMap (ρHat i) ∧ HasSupportPropertyMap (ρHat i))
    (hσ : ∀ j θ, IsMonotonicMap (σ j θ) ∧ HasSupportPropertyMap (σ j θ))
    (hT_eq : ∀ (π : Policy X U T) (h : StateHistory X T),
      historyProb K π hT x₁ ξ₁ le_rfl h ≠ 0 →
      mdpPolicyValue ρ K c π hT x₁ ξ₁ ⟨T, Set.mem_Icc.mpr ⟨hT, le_rfl⟩⟩ h =
        ρHat ⟨T, Set.mem_Icc.mpr ⟨hT, le_rfl⟩⟩
          (fun θ ↦ c ⟨T, Set.mem_Icc.mpr ⟨hT, le_rfl⟩⟩ (currentState hT h)
            (π ⟨T, Set.mem_Icc.mpr ⟨hT, le_rfl⟩⟩ h) θ)
          (posteriorBelief K π hT x₁ ξ₁ le_rfl h))
    (hlt_eq : ∀ (π : Policy X U T) ⦃s : ℕ⦄ (hs₁ : 1 ≤ s) (hs : s < T) (h : StateHistory X s),
      historyProb K π hT x₁ ξ₁ hs.le h ≠ 0 →
      mdpPolicyValue ρ K c π hT x₁ ξ₁ ⟨s, Set.mem_Icc.mpr ⟨hs₁, hs.le⟩⟩ h =
        ρHat ⟨s, Set.mem_Icc.mpr ⟨hs₁, hs.le⟩⟩
          (fun θ ↦ c ⟨s, Set.mem_Icc.mpr ⟨hs₁, hs.le⟩⟩ (currentState hs₁ h)
              (π ⟨s, Set.mem_Icc.mpr ⟨hs₁, hs.le⟩⟩ h) θ +
            σ ⟨s, Set.mem_Ico.mpr ⟨hs₁, hs⟩⟩ θ
              (fun x' ↦ mdpPolicyValue ρ K c π hT x₁ ξ₁
                ⟨s + 1, Set.mem_Icc.mpr ⟨Nat.le_add_left 1 s, hs⟩⟩ (snocHistory h x'))
              (nextStepLawTheta K π hs θ h))
          (posteriorBelief K π hT x₁ ξ₁ hs.le h))
    {π : Policy X U T} (hπ : IsAdmissiblePolicy U_adm π) (t : Set.Icc 1 T)
    (h : StateHistory X t.val)
    (hpos : historyProb K π hT x₁ ξ₁ (Set.mem_Icc.mp t.2).2 h ≠ 0) :
    bellmanVal K U_adm hU c ρHat σ t (currentState (Set.mem_Icc.mp t.2).1 h)
      (posteriorBelief K π hT x₁ ξ₁ (Set.mem_Icc.mp t.2).2 h) ≤
      mdpPolicyValue ρ K c π hT x₁ ξ₁ t h := by
  have hπ_mem := (isAdmissiblePolicy_iff U_adm π).mp hπ
  rcases t with ⟨s, hs_mem⟩
  obtain ⟨hs₁, hsT⟩ := Set.mem_Icc.mp hs_mem
  induction hk : T - s generalizing s with
  | zero =>
    have hs_eq : s = T := le_antisymm hsT (Nat.sub_eq_zero_iff_le.mp hk)
    subst hs_eq
    rw [hT_eq π h hpos, ← bellmanActionObj_terminal K U_adm hU c ρHat σ hT]
    exact bellmanVal_le_bellmanActionObj K U_adm hU c ρHat σ _ _ _ (hπ_mem _ h)
  | succ k ih =>
    have hs : s < T := by omega
    have hmem_eq : hs_mem = Set.mem_Icc.mpr ⟨hs₁, hs.le⟩ := Subsingleton.elim _ _
    subst hmem_eq
    have hle := bellmanVal_le_bellmanActionObj K U_adm hU c ρHat σ
      ⟨s, Set.mem_Icc.mpr ⟨hs₁, hs.le⟩⟩ (currentState hs₁ h)
      (posteriorBelief K π hT x₁ ξ₁ hs.le h) (hπ_mem _ h)
    refine hle.trans ?_
    rw [bellmanActionObj_of_lt K U_adm hU c ρHat σ hs, hlt_eq π hs₁ hs h hpos]
    dsimp only
    refine mono_of_le_on_atomSupp (hρHat _).1 (hρHat _).2 fun θ hθ ↦ add_le_add_right ?_ _
    rw [nextStepLawTheta_eq_kernel hs₁ hs]
    refine mono_of_le_on_atomSupp (hσ _ θ).1 (hσ _ θ).2 fun x' hx' ↦ ?_
    have hpos' := (bayesianPathLaw_snocHistory_ne_zero hs₁ hs hpos hθ hx').1
    have hpost := posteriorBelief_snocHistory hs₁ hs hpos'
    have hcur : currentState (Nat.le_add_left 1 s) (snocHistory h x') = x' :=
      currentState_snocHistory _ h x'
    simpa only [hpost, hcur] using
      ih (s + 1) (Set.mem_Icc.mpr ⟨Nat.le_add_left 1 s, hs⟩)
        (snocHistory h x') hpos' (Nat.le_add_left 1 s) hs (by omega)

private theorem mdpPolicyValue_optPolicy_eq_aux {T : ℕ} {ρ : DynamicRiskFilter X Θ T}
    {ρHat : Set.Icc 1 T → MarginalRiskMap Θ} {σ : Set.Ico 1 T → Θ → TransitionRiskMap X}
    {K : TransitionLaw X U Θ} {U_adm : Set.Icc 1 T → X → Set U}
    (hU : ∀ t x, (U_adm t x).Nonempty) {c : Set.Icc 1 T → X → U → Θ → ℝ}
    {hT : 1 ≤ T} {x₁ : X} {ξ₁ : ProbabilityMeasure Θ}
    (hρHat : ∀ i, HasSupportPropertyMap (ρHat i))
    (hσ : ∀ j θ, HasSupportPropertyMap (σ j θ))
    (hT_eq : ∀ (π : Policy X U T) (h : StateHistory X T),
      historyProb K π hT x₁ ξ₁ le_rfl h ≠ 0 →
      mdpPolicyValue ρ K c π hT x₁ ξ₁ ⟨T, Set.mem_Icc.mpr ⟨hT, le_rfl⟩⟩ h =
        ρHat ⟨T, Set.mem_Icc.mpr ⟨hT, le_rfl⟩⟩
          (fun θ ↦ c ⟨T, Set.mem_Icc.mpr ⟨hT, le_rfl⟩⟩ (currentState hT h)
            (π ⟨T, Set.mem_Icc.mpr ⟨hT, le_rfl⟩⟩ h) θ)
          (posteriorBelief K π hT x₁ ξ₁ le_rfl h))
    (hlt_eq : ∀ (π : Policy X U T) ⦃s : ℕ⦄ (hs₁ : 1 ≤ s) (hs : s < T) (h : StateHistory X s),
      historyProb K π hT x₁ ξ₁ hs.le h ≠ 0 →
      mdpPolicyValue ρ K c π hT x₁ ξ₁ ⟨s, Set.mem_Icc.mpr ⟨hs₁, hs.le⟩⟩ h =
        ρHat ⟨s, Set.mem_Icc.mpr ⟨hs₁, hs.le⟩⟩
          (fun θ ↦ c ⟨s, Set.mem_Icc.mpr ⟨hs₁, hs.le⟩⟩ (currentState hs₁ h)
              (π ⟨s, Set.mem_Icc.mpr ⟨hs₁, hs.le⟩⟩ h) θ +
            σ ⟨s, Set.mem_Ico.mpr ⟨hs₁, hs⟩⟩ θ
              (fun x' ↦ mdpPolicyValue ρ K c π hT x₁ ξ₁
                ⟨s + 1, Set.mem_Icc.mpr ⟨Nat.le_add_left 1 s, hs⟩⟩ (snocHistory h x'))
              (nextStepLawTheta K π hs θ h))
          (posteriorBelief K π hT x₁ ξ₁ hs.le h))
    (πStar : Policy X U T)
    (hact_all : ∀ (t : Set.Icc 1 T) (h : StateHistory X t.val),
      historyProb K πStar hT x₁ ξ₁ (Set.mem_Icc.mp t.2).2 h ≠ 0 →
      πStar t h = optQMPSelector K U_adm hU c ρHat σ t
        (currentState (Set.mem_Icc.mp t.2).1 h)
        (posteriorBelief K πStar hT x₁ ξ₁ (Set.mem_Icc.mp t.2).2 h))
    (t : Set.Icc 1 T) (h : StateHistory X t.val)
    (hpos : historyProb K πStar hT x₁ ξ₁ (Set.mem_Icc.mp t.2).2 h ≠ 0) :
    mdpPolicyValue ρ K c πStar hT x₁ ξ₁ t h =
      bellmanVal K U_adm hU c ρHat σ t (currentState (Set.mem_Icc.mp t.2).1 h)
        (posteriorBelief K πStar hT x₁ ξ₁ (Set.mem_Icc.mp t.2).2 h) := by
  rcases t with ⟨s, hs_mem⟩
  obtain ⟨hs₁, hsT⟩ := Set.mem_Icc.mp hs_mem
  induction hk : T - s generalizing s with
  | zero =>
    have hs_eq : s = T := le_antisymm hsT (Nat.sub_eq_zero_iff_le.mp hk)
    subst hs_eq
    have hmem_eq : hs_mem = Set.mem_Icc.mpr ⟨hT, le_rfl⟩ := Subsingleton.elim _ _
    subst hmem_eq
    have hact := hact_all ⟨s, Set.mem_Icc.mpr ⟨hT, le_rfl⟩⟩ h hpos
    rw [hT_eq πStar h hpos, hact, ← bellmanActionObj_terminal K U_adm hU c ρHat σ hT,
      bellmanActionObj_optQMPSelector]
  | succ k ih =>
    have hs : s < T := by omega
    have hmem_eq : hs_mem = Set.mem_Icc.mpr ⟨hs₁, hs.le⟩ := Subsingleton.elim _ _
    subst hmem_eq
    have hact := hact_all ⟨s, Set.mem_Icc.mpr ⟨hs₁, hs.le⟩⟩ h hpos
    rw [hlt_eq πStar hs₁ hs h hpos,
      ← bellmanActionObj_optQMPSelector K U_adm hU c ρHat σ ⟨s, Set.mem_Icc.mpr ⟨hs₁, hs.le⟩⟩
        (currentState hs₁ h) (posteriorBelief K πStar hT x₁ ξ₁ hs.le h),
      ← hact, bellmanActionObj_of_lt K U_adm hU c ρHat σ hs]
    dsimp only
    refine congr_of_eq_on_atomSupp (hρHat _) fun θ hθ ↦ congrArg _ ?_
    rw [nextStepLawTheta_eq_kernel hs₁ hs]
    refine congr_of_eq_on_atomSupp (hσ _ θ) fun x' hx' ↦ ?_
    have hpos' := (bayesianPathLaw_snocHistory_ne_zero hs₁ hs hpos hθ hx').1
    rw [ih (s + 1) (Set.mem_Icc.mpr ⟨Nat.le_add_left 1 s, hs⟩)
      (snocHistory h x') hpos' (Nat.le_add_left 1 s) hs (by omega),
      posteriorBelief_snocHistory hs₁ hs hpos', currentState_snocHistory]

/-- Backward dynamic programming lower bound: under `IsRecursiveWithOperators`, every admissible
policy `π` and reachable history `h` satisfies `v^*_t(x_t, ξ^{π, h}_t) ≤ v_t^π(h)`. -/
theorem mdpPolicyValue_ge_bellmanVal {T : ℕ} {ρ : DynamicRiskFilter X Θ T}
    {ρHat : Set.Icc 1 T → MarginalRiskMap Θ} {σ : Set.Ico 1 T → Θ → TransitionRiskMap X}
    {K : TransitionLaw X U Θ} {U_adm : Set.Icc 1 T → X → Set U}
    (hU : ∀ t x, (U_adm t x).Nonempty) {c : Set.Icc 1 T → X → U → Θ → ℝ}
    {hT : 1 ≤ T} {x₁ : X} {ξ₁ : ProbabilityMeasure Θ}
    (hrec : IsRecursiveWithOperators ρ ρHat σ K c hT x₁ ξ₁)
    {π : Policy X U T} (hπ : IsAdmissiblePolicy U_adm π) (t : Set.Icc 1 T)
    (h : StateHistory X t.val)
    (hpos : historyProb K π hT x₁ ξ₁ (Set.mem_Icc.mp t.2).2 h ≠ 0) :
    bellmanVal K U_adm hU c ρHat σ t (currentState (Set.mem_Icc.mp t.2).1 h)
      (posteriorBelief K π hT x₁ ξ₁ (Set.mem_Icc.mp t.2).2 h) ≤
      mdpPolicyValue ρ K c π hT x₁ ξ₁ t h :=
  let ⟨hρHat, hσ, _, hT_eq, hlt_eq⟩ := isRecursiveWithOperators_iff.mp hrec
  bellmanVal_le_mdpPolicyValue_aux hU (fun i ↦ ⟨(hρHat i).2.1, (hρHat i).2.2.2⟩)
    (fun j θ ↦ ⟨(hσ j θ).2.1, (hσ j θ).2.2⟩) hT_eq hlt_eq hπ t h hpos

/-- Backward dynamic programming attainment: under `IsRecursiveWithOperators`, `optPolicy`
attains `bellmanVal` at every reachable history `h`. -/
theorem mdpPolicyValue_optPolicy_eq_bellmanVal {T : ℕ} {ρ : DynamicRiskFilter X Θ T}
    {ρHat : Set.Icc 1 T → MarginalRiskMap Θ} {σ : Set.Ico 1 T → Θ → TransitionRiskMap X}
    {K : TransitionLaw X U Θ} {U_adm : Set.Icc 1 T → X → Set U}
    (hU : ∀ t x, (U_adm t x).Nonempty) {c : Set.Icc 1 T → X → U → Θ → ℝ}
    {hT : 1 ≤ T} {x₁ : X} {ξ₁ : ProbabilityMeasure Θ}
    (hrec : IsRecursiveWithOperators ρ ρHat σ K c hT x₁ ξ₁) (t : Set.Icc 1 T)
    (h : StateHistory X t.val)
    (hpos : historyProb K (optPolicy K U_adm hU c ρHat σ ξ₁) hT x₁ ξ₁
      (Set.mem_Icc.mp t.2).2 h ≠ 0) :
    mdpPolicyValue ρ K c (optPolicy K U_adm hU c ρHat σ ξ₁) hT x₁ ξ₁ t h =
      bellmanVal K U_adm hU c ρHat σ t (currentState (Set.mem_Icc.mp t.2).1 h)
        (posteriorBelief K (optPolicy K U_adm hU c ρHat σ ξ₁) hT x₁ ξ₁
          (Set.mem_Icc.mp t.2).2 h) :=
  let ⟨hρHat, hσ, _, hT_eq, hlt_eq⟩ := isRecursiveWithOperators_iff.mp hrec
  mdpPolicyValue_optPolicy_eq_aux hU (fun i ↦ (hρHat i).2.2.2) (fun j θ ↦ (hσ j θ).2.2)
    hT_eq hlt_eq (optPolicy K U_adm hU c ρHat σ ξ₁)
    (fun s hs hp ↦ by
      rw [optPolicy_def] at hp ⊢
      rw [qmpPolicy_apply, posteriorBelief_eq_recBelief (Set.mem_Icc.mp s.2).1 hp,
        recBelief_qmpPolicy])
    t h hpos

/-- Backward dynamic programming attainment for `optGlobalPolicy`: under
`IsRecursiveWithOperators`, `optGlobalPolicy` attains `bellmanVal` at every reachable history
`h`. -/
theorem mdpPolicyValue_optGlobalPolicy_eq_bellmanVal {T : ℕ} {ρ : DynamicRiskFilter X Θ T}
    {ρHat : Set.Icc 1 T → MarginalRiskMap Θ} {σ : Set.Ico 1 T → Θ → TransitionRiskMap X}
    {K : TransitionLaw X U Θ} {U_adm : Set.Icc 1 T → X → Set U}
    (hU : ∀ t x, (U_adm t x).Nonempty) {c : Set.Icc 1 T → X → U → Θ → ℝ}
    {hT : 1 ≤ T} {x₁ : X} {ξ₁ : ProbabilityMeasure Θ}
    (hrec : IsRecursiveWithOperators ρ ρHat σ K c hT x₁ ξ₁) (t : Set.Icc 1 T)
    (h : StateHistory X t.val)
    (hpos : historyProb K (optGlobalPolicy K U_adm hU c ρHat σ hT x₁ ξ₁) hT x₁ ξ₁
      (Set.mem_Icc.mp t.2).2 h ≠ 0) :
    mdpPolicyValue ρ K c (optGlobalPolicy K U_adm hU c ρHat σ hT x₁ ξ₁) hT x₁ ξ₁ t h =
      bellmanVal K U_adm hU c ρHat σ t (currentState (Set.mem_Icc.mp t.2).1 h)
        (posteriorBelief K (optGlobalPolicy K U_adm hU c ρHat σ hT x₁ ξ₁) hT x₁ ξ₁
          (Set.mem_Icc.mp t.2).2 h) :=
  let ⟨hρHat, hσ, _, hT_eq, hlt_eq⟩ := isRecursiveWithOperators_iff.mp hrec
  mdpPolicyValue_optPolicy_eq_aux hU (fun i ↦ (hρHat i).2.2.2) (fun j θ ↦ (hσ j θ).2.2)
    hT_eq hlt_eq (optGlobalPolicy K U_adm hU c ρHat σ hT x₁ ξ₁)
    (fun s hs _ ↦ globalQMPPolicy_apply K _ hT x₁ ξ₁ s hs)
    t h hpos

/-- Operator-explicit optimality verification at stage `1`: `optPolicy` is admissible,
quasi-Markov on reachable histories, and minimizes `v_1^π(h_1)` over all admissible policies with
optimal value `bellmanVal ... 1 x₁ ξ₁`. -/
theorem isLeast_mdpPolicyValue_of_isRecursiveWithOperators {T : ℕ}
    {ρ : DynamicRiskFilter X Θ T} {ρHat : Set.Icc 1 T → MarginalRiskMap Θ}
    {σ : Set.Ico 1 T → Θ → TransitionRiskMap X} {K : TransitionLaw X U Θ}
    {U_adm : Set.Icc 1 T → X → Set U} (hU : ∀ t x, (U_adm t x).Nonempty)
    {c : Set.Icc 1 T → X → U → Θ → ℝ} {hT : 1 ≤ T} {x₁ : X} {ξ₁ : ProbabilityMeasure Θ}
    (hrec : IsRecursiveWithOperators ρ ρHat σ K c hT x₁ ξ₁) :
    let t₁ : Set.Icc 1 T := ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
    IsAdmissiblePolicy U_adm (optPolicy K U_adm hU c ρHat σ ξ₁) ∧
      (∀ π, IsAdmissiblePolicy U_adm π →
        bellmanVal K U_adm hU c ρHat σ t₁ x₁ ξ₁ ≤
          mdpPolicyValue ρ K c π hT x₁ ξ₁ t₁ (singletonHistory x₁)) ∧
      mdpPolicyValue ρ K c (optPolicy K U_adm hU c ρHat σ ξ₁) hT x₁ ξ₁ t₁
        (singletonHistory x₁) = bellmanVal K U_adm hU c ρHat σ t₁ x₁ ξ₁ ∧
      IsLeast ((fun π ↦ mdpPolicyValue ρ K c π hT x₁ ξ₁ t₁
          (singletonHistory x₁)) '' {π | IsAdmissiblePolicy U_adm π})
        (bellmanVal K U_adm hU c ρHat σ t₁ x₁ ξ₁) := by
  dsimp only
  let t₁ : Set.Icc 1 T := ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
  have hadm := isAdmissiblePolicy_optPolicy K U_adm hU c ρHat σ ξ₁
  have hlb : ∀ π, IsAdmissiblePolicy U_adm π →
      bellmanVal K U_adm hU c ρHat σ t₁ x₁ ξ₁ ≤
        mdpPolicyValue ρ K c π hT x₁ ξ₁ t₁ (singletonHistory x₁) := fun π hπ ↦ by
    have h1 : historyProb K π hT x₁ ξ₁ hT (singletonHistory x₁) ≠ 0 := by
      rw [bayesianPathLaw_singletonHistory]; exact one_ne_zero
    simpa only [currentState_singletonHistory, posteriorBelief_singletonHistory] using
      mdpPolicyValue_ge_bellmanVal hU hrec hπ t₁ (singletonHistory x₁) h1
  have heq : mdpPolicyValue ρ K c (optPolicy K U_adm hU c ρHat σ ξ₁) hT x₁ ξ₁
      t₁ (singletonHistory x₁) = bellmanVal K U_adm hU c ρHat σ t₁ x₁ ξ₁ := by
    have h1 : historyProb K (optPolicy K U_adm hU c ρHat σ ξ₁) hT x₁ ξ₁ hT
        (singletonHistory x₁) ≠ 0 := by
      rw [bayesianPathLaw_singletonHistory]; exact one_ne_zero
    simpa only [currentState_singletonHistory, posteriorBelief_singletonHistory] using
      mdpPolicyValue_optPolicy_eq_bellmanVal hU hrec t₁ (singletonHistory x₁) h1
  exact ⟨hadm, hlb, heq, ⟨⟨_, hadm, heq⟩, by rintro _ ⟨π, hπ, rfl⟩; exact hlb π hπ⟩⟩

/-- Operator-explicit optimality verification at stage `1` for `optGlobalPolicy`: admissible,
globally quasi-Markov, and minimizes `v_1^π(h_1)` over all admissible policies with optimal value
`bellmanVal ... 1 x₁ ξ₁`. -/
theorem isLeast_mdpPolicyValue_of_isRecursiveWithOperators_global {T : ℕ}
    {ρ : DynamicRiskFilter X Θ T} {ρHat : Set.Icc 1 T → MarginalRiskMap Θ}
    {σ : Set.Ico 1 T → Θ → TransitionRiskMap X} {K : TransitionLaw X U Θ}
    {U_adm : Set.Icc 1 T → X → Set U} (hU : ∀ t x, (U_adm t x).Nonempty)
    {c : Set.Icc 1 T → X → U → Θ → ℝ} {hT : 1 ≤ T} {x₁ : X} {ξ₁ : ProbabilityMeasure Θ}
    (hrec : IsRecursiveWithOperators ρ ρHat σ K c hT x₁ ξ₁) :
    let t₁ : Set.Icc 1 T := ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
    let π_star := optGlobalPolicy K U_adm hU c ρHat σ hT x₁ ξ₁
    IsAdmissiblePolicy U_adm π_star ∧
      IsQuasiMarkovPolicy K hT x₁ ξ₁ π_star ∧
      (∀ π, IsAdmissiblePolicy U_adm π →
        bellmanVal K U_adm hU c ρHat σ t₁ x₁ ξ₁ ≤
          mdpPolicyValue ρ K c π hT x₁ ξ₁ t₁ (singletonHistory x₁)) ∧
      mdpPolicyValue ρ K c π_star hT x₁ ξ₁ t₁
        (singletonHistory x₁) = bellmanVal K U_adm hU c ρHat σ t₁ x₁ ξ₁ ∧
      IsLeast ((fun π ↦ mdpPolicyValue ρ K c π hT x₁ ξ₁ t₁
          (singletonHistory x₁)) '' {π | IsAdmissiblePolicy U_adm π})
        (bellmanVal K U_adm hU c ρHat σ t₁ x₁ ξ₁) := by
  dsimp only
  let t₁ : Set.Icc 1 T := ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
  let π_star := optGlobalPolicy K U_adm hU c ρHat σ hT x₁ ξ₁
  have hadm := isAdmissiblePolicy_optGlobalPolicy K U_adm hU c ρHat σ hT x₁ ξ₁
  have hqmp := isQuasiMarkovPolicy_optGlobalPolicy K U_adm hU c ρHat σ hT x₁ ξ₁
  have hlb : ∀ π, IsAdmissiblePolicy U_adm π →
      bellmanVal K U_adm hU c ρHat σ t₁ x₁ ξ₁ ≤
        mdpPolicyValue ρ K c π hT x₁ ξ₁ t₁ (singletonHistory x₁) := fun π hπ ↦ by
    have h1 : historyProb K π hT x₁ ξ₁ hT (singletonHistory x₁) ≠ 0 := by
      rw [bayesianPathLaw_singletonHistory]; exact one_ne_zero
    simpa only [currentState_singletonHistory, posteriorBelief_singletonHistory] using
      mdpPolicyValue_ge_bellmanVal hU hrec hπ t₁ (singletonHistory x₁) h1
  have heq : mdpPolicyValue ρ K c π_star hT x₁ ξ₁ t₁ (singletonHistory x₁) =
      bellmanVal K U_adm hU c ρHat σ t₁ x₁ ξ₁ := by
    have h1 : historyProb K π_star hT x₁ ξ₁ hT (singletonHistory x₁) ≠ 0 := by
      rw [bayesianPathLaw_singletonHistory]; exact one_ne_zero
    simpa only [currentState_singletonHistory, posteriorBelief_singletonHistory] using
      mdpPolicyValue_optGlobalPolicy_eq_bellmanVal hU hrec t₁ (singletonHistory x₁) h1
  exact ⟨hadm, hqmp, hlb, heq, ⟨⟨_, hadm, heq⟩, by rintro _ ⟨π, hπ, rfl⟩; exact hlb π hπ⟩⟩

/-- General recursive risk-averse control solution: for any recursive dynamic risk filter `ρ`,
there exist marginal and transition risk operators `(ρHat, σ)` whose Bellman value `bellmanVal`
and greedy globally quasi-Markov policy `optGlobalPolicy` solve `min_{π ∈ Π} v_1^π(h_1)`. -/
theorem exists_bellman_solution_of_isRecursiveDynamicFilter {T : ℕ}
    {ρ : DynamicRiskFilter X Θ T} {K : TransitionLaw X U Θ}
    {U_adm : Set.Icc 1 T → X → Set U} (hU : ∀ t x, (U_adm t x).Nonempty)
    {c : Set.Icc 1 T → X → U → Θ → ℝ} {hT : 1 ≤ T} {x₁ : X} {ξ₁ : ProbabilityMeasure Θ}
    (hρ : IsRecursiveDynamicFilter ρ K c hT x₁ ξ₁) :
    let t₁ : Set.Icc 1 T := ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
    ∃ (ρHat : Set.Icc 1 T → MarginalRiskMap Θ) (σ : Set.Ico 1 T → Θ → TransitionRiskMap X),
      IsRecursiveWithOperators ρ ρHat σ K c hT x₁ ξ₁ ∧
      IsAdmissiblePolicy U_adm (optGlobalPolicy K U_adm hU c ρHat σ hT x₁ ξ₁) ∧
      IsQuasiMarkovPolicy K hT x₁ ξ₁ (optGlobalPolicy K U_adm hU c ρHat σ hT x₁ ξ₁) ∧
      mdpPolicyValue ρ K c (optGlobalPolicy K U_adm hU c ρHat σ hT x₁ ξ₁) hT x₁ ξ₁ t₁
        (singletonHistory x₁) = bellmanVal K U_adm hU c ρHat σ t₁ x₁ ξ₁ ∧
      IsLeast ((fun π ↦ mdpPolicyValue ρ K c π hT x₁ ξ₁ t₁
          (singletonHistory x₁)) '' {π | IsAdmissiblePolicy U_adm π})
        (bellmanVal K U_adm hU c ρHat σ t₁ x₁ ξ₁) := by
  obtain ⟨ρHat, σ, hrec⟩ := isRecursiveDynamicFilter_iff.mp hρ
  obtain ⟨hadm, hqmp, _, heq, hleast⟩ :=
    isLeast_mdpPolicyValue_of_isRecursiveWithOperators_global hU hrec
  exact ⟨ρHat, σ, hrec, hadm, hqmp, heq, hleast⟩

/-- Unconstrained specialization (`U_adm = fun _ _ ↦ Set.univ`, `[Nonempty U]`) of the general
recursive dynamic programming verification theorem over all policies `π : Policy X U T`. -/
theorem exists_unconstrained_bellman_solution_of_isRecursiveDynamicFilter [Nonempty U] {T : ℕ}
    {ρ : DynamicRiskFilter X Θ T} {K : TransitionLaw X U Θ}
    {c : Set.Icc 1 T → X → U → Θ → ℝ} {hT : 1 ≤ T} {x₁ : X} {ξ₁ : ProbabilityMeasure Θ}
    (hρ : IsRecursiveDynamicFilter ρ K c hT x₁ ξ₁) :
    let t₁ : Set.Icc 1 T := ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
    ∃ (ρHat : Set.Icc 1 T → MarginalRiskMap Θ) (σ : Set.Ico 1 T → Θ → TransitionRiskMap X),
      IsRecursiveWithOperators ρ ρHat σ K c hT x₁ ξ₁ ∧
      IsQuasiMarkovPolicy K hT x₁ ξ₁
        (optGlobalPolicy K (fun _ _ ↦ Set.univ) (fun _ _ ↦ Set.univ_nonempty)
          c ρHat σ hT x₁ ξ₁) ∧
      mdpPolicyValue ρ K c
        (optGlobalPolicy K (fun _ _ ↦ Set.univ) (fun _ _ ↦ Set.univ_nonempty)
          c ρHat σ hT x₁ ξ₁)
        hT x₁ ξ₁ t₁ (singletonHistory x₁) =
        bellmanVal K (fun _ _ ↦ Set.univ) (fun _ _ ↦ Set.univ_nonempty) c ρHat σ t₁ x₁ ξ₁ ∧
      IsLeast (Set.range fun π : Policy X U T ↦
          mdpPolicyValue ρ K c π hT x₁ ξ₁ t₁ (singletonHistory x₁))
        (bellmanVal K (fun _ _ ↦ Set.univ) (fun _ _ ↦ Set.univ_nonempty) c ρHat σ t₁ x₁ ξ₁) := by
  obtain ⟨ρHat, σ, hrec, _, hqmp, heq, hleast⟩ :=
    exists_bellman_solution_of_isRecursiveDynamicFilter
      (U_adm := fun _ _ ↦ Set.univ) (fun _ _ ↦ Set.univ_nonempty) hρ
  have hset : {π : Policy X U T | IsAdmissiblePolicy (fun _ _ ↦ Set.univ) π} = Set.univ :=
    Set.eq_univ_of_forall fun π ↦ (isAdmissiblePolicy_iff _ π).mpr fun _ _ ↦ Set.mem_univ _
  rw [hset, Set.image_univ] at hleast
  exact ⟨ρHat, σ, hrec, hqmp, heq, hleast⟩

end GeneralBellmanRecursion

end Papers.arxiv_2206_09235
