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

public import Papers.arxiv_2206_09235.ExamplesAndRecursive
public import Papers.arxiv_2206_09235.OptimalControl

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Additive Risk-Averse Control Verification and Optimal Investment–Consumption

Formalization of the additive expectation Bellman backward recursion, verification theorem, and
the investment–consumption model under Knightian asset uncertainty and unknown risk-aversion
parameters (`arXiv:2206.09235v1`, Section 5.2, under standard Lean axioms).

## Main declarations

* `Papers.arxiv_2206_09235.addBellmanV`, `Papers.arxiv_2206_09235.addActionObj`,
  `Papers.arxiv_2206_09235.addOptSelector`, `Papers.arxiv_2206_09235.addOptPolicy`,
  `Papers.arxiv_2206_09235.addGlobalOptPolicy`: backward-recursive additive Bellman value function
  $V_t(x, \xi)$ ($V_{T+1} \equiv 0$), greedy selector $\phi_t(x, \xi)$, and quasi-Markov policies.
* `Papers.arxiv_2206_09235.addBellmanV_eq_bellmanVal`,
  `Papers.arxiv_2206_09235.addOptPolicy_eq_optPolicy`,
  `Papers.arxiv_2206_09235.addGlobalOptPolicy_eq_optGlobalPolicy`: equivalence between the direct
  additive Bellman recursion and the general recursive Bellman framework instantiated at
  `expectationMap`.
* `Papers.arxiv_2206_09235.mdpPolicyValue_additive_ge_addBellmanV`,
  `Papers.arxiv_2206_09235.mdpPolicyValue_additive_addOptPolicy_eq`,
  `Papers.arxiv_2206_09235.mdpPolicyValue_additive_addGlobalOptPolicy_eq`,
  `Papers.arxiv_2206_09235.isLeast_mdpPolicyValue_additive`,
  `Papers.arxiv_2206_09235.isLeast_unconstrained_mdpPolicyValue_additive`: additive dynamic
  programming verification theorem with global quasi-Markov optimality.
* `Papers.arxiv_2206_09235.invConsKernel`, `Papers.arxiv_2206_09235.invConsCost`,
  `Papers.arxiv_2206_09235.invCons_optimal_control`,
  `Papers.arxiv_2206_09235.invCons_nonvacuous_witness`,
  `Papers.arxiv_2206_09235.nonvacuous_exists_bellman_solution_of_isRecursiveDynamicFilter`:
  optimal investment–consumption formulation on wealth–happiness states and risk-aversion/Knightian
  parameters together with standalone non-vacuity witnesses for Example 5.4 and Theorem 5.6.

## Source correspondence

* Section 5.2 (Eqs. (5.6)–(5.16)): additive Bellman backward recursion $V_t$, greedy
  quasi-Markov control $\phi_t$, generated policy $\pi^*$, and operator form via
  $\widehat{\rho}_t = E_\xi$, $\sigma_t = E_{K_\theta(x, u)}$.
* Section 5.2 (Theorem 5.3): optimality verification
  $\min_{\pi \in \Pi} v_1^\pi(h_1) = v_1^{\pi^*}(h_1) = V_1(x_1, \xi_1)$.
* Section 5.2 (Example 5.4): optimal investment–consumption under Knightian model uncertainty
  $\boldsymbol{\Lambda}$ and unknown risk-aversion parameters
  $(\beta, \gamma) \in \boldsymbol{\Gamma}$.

## Formalization notes

None (`addGlobalOptPolicy` satisfies global `IsQuasiMarkovPolicy` at all histories without
requiring positive reachability, agreeing with `addOptPolicy` on all positive-probability
histories; concrete non-vacuous two-stage witnesses are provided in `invCons_nonvacuous_witness`
and `nonvacuous_exists_bellman_solution_of_isRecursiveDynamicFilter`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2206_09235

/-! ### 1. Additive Bellman Recursion, Greedy Selector, and General Equivalence -/

section AdditiveBellman

variable {X U Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] [Finite U]

/-- Additive Bellman value function `V_t(x, ξ)` defined by backward recursion on `T + 1 - t` with
terminal boundary condition `V_{T+1} ≡ 0`. -/
def addBellmanV {T : ℕ} (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (t : ℕ) (x : X) (ξ : ProbabilityMeasure Θ) : ℝ :=
  if ht : 1 ≤ t ∧ t ≤ T then
    let ti : Set.Icc 1 T := ⟨t, Set.mem_Icc.mpr ht⟩
    let s := (Set.toFinite (U_adm ti x)).toFinset
    let hs : s.Nonempty := (Set.Finite.toFinset_nonempty _).mpr (hU ti x)
    s.inf' hs fun u ↦
      ∫ θ, (c ti x u θ +
        ∫ x', addBellmanV K U_adm hU c (t + 1) x' (bayesUpdate K x u x' ξ)
          ∂(K θ x u : Measure X)) ∂(ξ : Measure Θ)
  else 0
termination_by T + 1 - t

/-- Stage-`t` action objective minimized at `(x, ξ)` in the additive Bellman recursion. -/
def addActionObj {T : ℕ} (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (t : Set.Icc 1 T) (x : X) (ξ : ProbabilityMeasure Θ) (u : U) : ℝ :=
  ∫ θ, (c t x u θ +
    ∫ x', addBellmanV K U_adm hU c (t.val + 1) x' (bayesUpdate K x u x' ξ)
      ∂(K θ x u : Measure X)) ∂(ξ : Measure Θ)

@[simp, grind =] theorem addBellmanV_succ_horizon {T : ℕ} (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (x : X) (ξ : ProbabilityMeasure Θ) :
    addBellmanV K U_adm hU c (T + 1) x ξ = 0 := by
  rw [addBellmanV, dite_eq_right (by omega)]

theorem addBellmanV_eq_inf' {T : ℕ} (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (t : Set.Icc 1 T) (x : X) (ξ : ProbabilityMeasure Θ) :
    addBellmanV K U_adm hU c t.val x ξ =
      ((Set.toFinite (U_adm t x)).toFinset).inf'
        ((Set.Finite.toFinset_nonempty _).mpr (hU t x))
        (addActionObj K U_adm hU c t x ξ) := by
  rcases t with ⟨t, ht⟩
  obtain ⟨ht₁, htT⟩ := Set.mem_Icc.mp ht
  conv_lhs => rw [addBellmanV]
  rw [dite_eq_left ⟨ht₁, htT⟩]
  rfl

@[simp, grind =] theorem addActionObj_terminal {T : ℕ} (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (hT : 1 ≤ T) (x : X)
    (ξ : ProbabilityMeasure Θ) (u : U) :
    addActionObj K U_adm hU c ⟨T, Set.mem_Icc.mpr ⟨hT, le_rfl⟩⟩ x ξ u =
      ∫ θ, c ⟨T, Set.mem_Icc.mpr ⟨hT, le_rfl⟩⟩ x u θ ∂(ξ : Measure Θ) := by
  simp [addActionObj]

/-- Terminal-stage additive Bellman identity `V_T(x, ξ) = inf_{u ∈ U_adm(T, x)} ∫ c_T dξ`. -/
theorem addBellmanV_terminal {T : ℕ} (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ) (hT : 1 ≤ T)
    (x : X) (ξ : ProbabilityMeasure Θ) :
    addBellmanV K U_adm hU c T x ξ =
      ((Set.toFinite (U_adm ⟨T, Set.mem_Icc.mpr ⟨hT, le_rfl⟩⟩ x)).toFinset).inf'
        ((Set.Finite.toFinset_nonempty _).mpr (hU ⟨T, Set.mem_Icc.mpr ⟨hT, le_rfl⟩⟩ x))
        (fun u ↦ ∫ θ, c ⟨T, Set.mem_Icc.mpr ⟨hT, le_rfl⟩⟩ x u θ ∂(ξ : Measure Θ)) := by
  rw [addBellmanV_eq_inf' K U_adm hU c ⟨T, Set.mem_Icc.mpr ⟨hT, le_rfl⟩⟩ x ξ]
  congr 1; ext u; exact addActionObj_terminal K U_adm hU c hT x ξ u

/-- Equivalence between the explicit additive Bellman recursion `addBellmanV` and the general
`bellmanVal` instantiated with `expectationMap Θ` and `expectationMap X`. -/
theorem addBellmanV_eq_bellmanVal {T : ℕ} (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (t : Set.Icc 1 T) (x : X)
    (ξ : ProbabilityMeasure Θ) :
    addBellmanV K U_adm hU c t.val x ξ =
      bellmanVal K U_adm hU c (fun _ ↦ expectationMap Θ) (fun _ _ ↦ expectationMap X) t x ξ := by
  rcases t with ⟨s, hs_mem⟩
  induction hk : T - s generalizing s hs_mem x ξ with
  | zero =>
    obtain ⟨hs₁, hsT⟩ := Set.mem_Icc.mp hs_mem
    obtain rfl : s = T := le_antisymm hsT (Nat.sub_eq_zero_iff_le.mp hk)
    rw [addBellmanV_terminal K U_adm hU c hs₁ x ξ, bellmanVal_eq_inf']
    congr 1; ext u
    rw [bellmanActionObj_terminal _ _ _ _ _ _ hs₁, expectationMap_apply]
  | succ k ih =>
    obtain ⟨hs₁, hsT⟩ := Set.mem_Icc.mp hs_mem
    have hs : s < T := by omega
    rw [addBellmanV_eq_inf' K U_adm hU c ⟨s, hs_mem⟩ x ξ, bellmanVal_eq_inf']
    congr 1; ext u
    rw [bellmanActionObj_of_lt _ _ _ _ _ _ hs]
    simp_rw [expectationMap_apply]
    dsimp only [addActionObj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦
      congrArg (c ⟨s, hs_mem⟩ x u θ + ·)
        (integral_congr_ae (Filter.Eventually.of_forall fun x' ↦ ?_)))
    exact ih x' (bayesUpdate K x u x' ξ) (s + 1) (Set.mem_Icc.mpr ⟨Nat.le_add_left 1 s, hs⟩)
      (by omega)

/-- Equivalence between `addActionObj` and `bellmanActionObj` for `expectationMap`. -/
theorem addActionObj_eq_bellmanActionObj {T : ℕ} (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (t : Set.Icc 1 T) (x : X)
    (ξ : ProbabilityMeasure Θ) (u : U) :
    addActionObj K U_adm hU c t x ξ u =
      bellmanActionObj K U_adm hU c (fun _ ↦ expectationMap Θ)
        (fun _ _ ↦ expectationMap X) t x ξ u := by
  by_cases ht : t.val < T
  · rw [bellmanActionObj_of_lt _ _ _ _ _ _ ht]
    simp_rw [expectationMap_apply]
    dsimp only [addActionObj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ congrArg (c t x u θ + ·)
      (integral_congr_ae (Filter.Eventually.of_forall fun x' ↦ ?_)))
    exact addBellmanV_eq_bellmanVal K U_adm hU c
      ⟨t.val + 1, Set.mem_Icc.mpr ⟨Nat.le_add_left 1 t.val, ht⟩⟩ x' (bayesUpdate K x u x' ξ)
  · have ht_eq : t.val = T := le_antisymm (Set.mem_Icc.mp t.2).2 (Nat.not_lt.mp ht)
    have hT : 1 ≤ T := le_trans (Set.mem_Icc.mp t.2).1 t.2.2
    have hmem : t = ⟨T, Set.mem_Icc.mpr ⟨hT, le_rfl⟩⟩ := Subtype.ext ht_eq
    rw [hmem, addActionObj_terminal _ _ _ _ hT, bellmanActionObj_terminal _ _ _ _ _ _ hT,
      expectationMap_apply]

/-- Operator-form representation of the additive Bellman recursion `addBellmanV` with marginal
operator `expectationMap Θ` and extended transition operator `extTransitionMap` (`σ_T = 0`). -/
theorem addBellmanV_eq_inf'_expectationMap {T : ℕ} (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (t : Set.Icc 1 T) (x : X)
    (ξ : ProbabilityMeasure Θ) :
    addBellmanV K U_adm hU c t.val x ξ =
      ((Set.toFinite (U_adm t x)).toFinset).inf'
        ((Set.Finite.toFinset_nonempty _).mpr (hU t x))
        fun u ↦ expectationMap Θ (fun θ ↦ c t x u θ +
          extTransitionMap (fun _ (_ : Θ) ↦ expectationMap X) t θ
            (fun x' ↦ addBellmanV K U_adm hU c (t.val + 1) x' (bayesUpdate K x u x' ξ))
            (K θ x u)) ξ := by
  rw [addBellmanV_eq_inf']
  congr 1; ext u
  by_cases ht : t.val < T
  · simp_rw [extTransitionMap_of_lt _ ht, expectationMap_apply]
    rfl
  · have ht_eq : t.val = T := le_antisymm (Set.mem_Icc.mp t.2).2 (Nat.not_lt.mp ht)
    have hT : 1 ≤ T := le_trans (Set.mem_Icc.mp t.2).1 t.2.2
    have hmem : t = ⟨T, Set.mem_Icc.mpr ⟨hT, le_rfl⟩⟩ := Subtype.ext ht_eq
    rw [hmem, addActionObj_terminal _ _ _ _ hT]
    simp [extTransitionMap_terminal _ hT, expectationMap_apply]

/-- Greedy quasi-Markov control selector `φ_t(x, ξ)` attaining `addBellmanV` on `U_adm t x`. -/
def addOptSelector {T : ℕ} (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ) : QMPSelector X U Θ T :=
  greedyQMPSelector U_adm hU (addActionObj K U_adm hU c)

theorem addOptSelector_eq_optQMPSelector {T : ℕ} (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) :
    addOptSelector K U_adm hU c =
      optQMPSelector K U_adm hU c (fun _ ↦ expectationMap Θ) (fun _ _ ↦ expectationMap X) := by
  rw [addOptSelector, optQMPSelector_def]
  congr 1; ext t x ξ u
  exact addActionObj_eq_bellmanActionObj K U_adm hU c t x ξ u

theorem addOptSelector_mem {T : ℕ} (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (t : Set.Icc 1 T) (x : X) (ξ : ProbabilityMeasure Θ) :
    addOptSelector K U_adm hU c t x ξ ∈ U_adm t x :=
  greedyQMPSelector_mem U_adm hU _ t x ξ

@[simp, grind =] theorem addActionObj_addOptSelector {T : ℕ} (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (t : Set.Icc 1 T) (x : X)
    (ξ : ProbabilityMeasure Θ) :
    addActionObj K U_adm hU c t x ξ (addOptSelector K U_adm hU c t x ξ) =
      addBellmanV K U_adm hU c t.val x ξ := by
  rw [addOptSelector, apply_greedyQMPSelector_eq_inf' U_adm hU (addActionObj K U_adm hU c),
    ← addBellmanV_eq_inf']

theorem addBellmanV_le_addActionObj {T : ℕ} (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (t : Set.Icc 1 T) (x : X)
    (ξ : ProbabilityMeasure Θ) {u : U} (hu : u ∈ U_adm t x) :
    addBellmanV K U_adm hU c t.val x ξ ≤ addActionObj K U_adm hU c t x ξ u := by
  rw [addBellmanV_eq_inf']
  exact Finset.inf'_le _ ((Set.Finite.mem_toFinset _).mpr hu)

/-- `addBellmanV K U_adm hU c t.val x ξ` is the least admissible stage-`t` additive action value
over `U_adm t x`. -/
theorem isLeast_addBellmanV {T : ℕ} (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (t : Set.Icc 1 T) (x : X) (ξ : ProbabilityMeasure Θ) :
    IsLeast (addActionObj K U_adm hU c t x ξ '' U_adm t x)
      (addBellmanV K U_adm hU c t.val x ξ) :=
  ⟨⟨addOptSelector K U_adm hU c t x ξ, addOptSelector_mem _ _ _ _ t x ξ,
    addActionObj_addOptSelector _ _ _ _ t x ξ⟩,
   by rintro _ ⟨u, hu, rfl⟩; exact addBellmanV_le_addActionObj _ _ _ _ t x ξ hu⟩

/-- Optimal additive quasi-Markov policy `π^*` generated from `addOptSelector` and prior `ξ₁`. -/
def addOptPolicy {T : ℕ} (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (ξ₁ : ProbabilityMeasure Θ) : Policy X U T :=
  qmpPolicy K (addOptSelector K U_adm hU c) ξ₁

theorem addOptPolicy_def {T : ℕ} (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (ξ₁ : ProbabilityMeasure Θ) :
    addOptPolicy K U_adm hU c ξ₁ = qmpPolicy K (addOptSelector K U_adm hU c) ξ₁ := (rfl)

theorem addOptPolicy_eq_optPolicy {T : ℕ} (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (ξ₁ : ProbabilityMeasure Θ) :
    addOptPolicy K U_adm hU c ξ₁ =
      optPolicy K U_adm hU c (fun _ ↦ expectationMap Θ) (fun _ _ ↦ expectationMap X) ξ₁ := by
  rw [addOptPolicy_def, optPolicy_def, addOptSelector_eq_optQMPSelector]

/-- `addOptPolicy` satisfies the admissibility constraint `U_adm`. -/
theorem isAdmissiblePolicy_addOptPolicy {T : ℕ} (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (ξ₁ : ProbabilityMeasure Θ) :
    IsAdmissiblePolicy U_adm (addOptPolicy K U_adm hU c ξ₁) :=
  isAdmissiblePolicy_qmpPolicy K ξ₁ (addOptSelector_mem K U_adm hU c)

end AdditiveBellman

/-! ### 2. Additive Optimality Verification Theorem (Section 5.2, Theorem 5.3) -/

section AdditiveVerification

variable {X U Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  [Finite X] [MeasurableSingletonClass X] [Nonempty X]
  [Finite Θ] [MeasurableSingletonClass Θ] [Finite U]

/-- Globally quasi-Markov optimal additive policy `π^*` generated from `addOptSelector` using
`posteriorBelief` at every state history. -/
def addGlobalOptPolicy {T : ℕ} (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) : Policy X U T :=
  globalQMPPolicy K (addOptSelector K U_adm hU c) hT x₁ ξ₁

theorem addGlobalOptPolicy_def {T : ℕ} (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) :
    addGlobalOptPolicy K U_adm hU c hT x₁ ξ₁ =
      globalQMPPolicy K (addOptSelector K U_adm hU c) hT x₁ ξ₁ :=
  (rfl)

theorem addGlobalOptPolicy_eq_optGlobalPolicy {T : ℕ} (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) :
    addGlobalOptPolicy K U_adm hU c hT x₁ ξ₁ =
      optGlobalPolicy K U_adm hU c (fun _ ↦ expectationMap Θ)
        (fun _ _ ↦ expectationMap X) hT x₁ ξ₁ := by
  rw [addGlobalOptPolicy_def, optGlobalPolicy_def, addOptSelector_eq_optQMPSelector]

/-- `addGlobalOptPolicy` satisfies the admissibility constraint `U_adm`. -/
theorem isAdmissiblePolicy_addGlobalOptPolicy {T : ℕ} (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) :
    IsAdmissiblePolicy U_adm (addGlobalOptPolicy K U_adm hU c hT x₁ ξ₁) :=
  isAdmissiblePolicy_globalQMPPolicy K hT x₁ ξ₁ (addOptSelector_mem K U_adm hU c)

/-- `addOptPolicy` is quasi-Markov on all reachable histories. -/
theorem isReachableQuasiMarkovPolicy_addOptPolicy {T : ℕ} (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) :
    IsReachableQuasiMarkovPolicy K hT x₁ ξ₁ (addOptPolicy K U_adm hU c ξ₁) :=
  isReachableQuasiMarkovPolicy_qmpPolicy K (addOptSelector K U_adm hU c) hT x₁ ξ₁

/-- `addGlobalOptPolicy` satisfies global `IsQuasiMarkovPolicy`. -/
theorem isQuasiMarkovPolicy_addGlobalOptPolicy {T : ℕ} (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) :
    IsQuasiMarkovPolicy K hT x₁ ξ₁ (addGlobalOptPolicy K U_adm hU c hT x₁ ξ₁) := by
  rw [addGlobalOptPolicy_def]
  exact isQuasiMarkovPolicy_globalQMPPolicy K (addOptSelector K U_adm hU c) hT x₁ ξ₁

/-- Backward inequality for the additive criterion: for every admissible policy `π` and every
reachable history `h_t`, `V_t(x_t, ξ^{π, h_t}_t) ≤ v_t^π(h_t)`. -/
theorem mdpPolicyValue_additive_ge_addBellmanV {T : ℕ} (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) {hT : 1 ≤ T} {x₁ : X} {ξ₁ : ProbabilityMeasure Θ}
    {π : Policy X U T} (hπ : IsAdmissiblePolicy U_adm π) (t : Set.Icc 1 T)
    (h : StateHistory X t.val)
    (hpos : historyProb K π hT x₁ ξ₁ (Set.mem_Icc.mp t.2).2 h ≠ 0) :
    addBellmanV K U_adm hU c t.val (currentState (Set.mem_Icc.mp t.2).1 h)
        (posteriorBelief K π hT x₁ ξ₁ (Set.mem_Icc.mp t.2).2 h) ≤
      mdpPolicyValue (additiveDynamicRiskFilter X Θ T) K c π hT x₁ ξ₁ t h := by
  rw [addBellmanV_eq_bellmanVal]
  exact mdpPolicyValue_ge_bellmanVal hU
    (isRecursiveWithOperators_additiveDynamicRiskFilter K c hT x₁ ξ₁) hπ t h hpos

/-- Backward equality for `addOptPolicy`: at every reachable history `h_t`,
`v_t^{π^*}(h_t) = V_t(x_t, ξ^{π^*, h_t}_t)`. -/
theorem mdpPolicyValue_additive_addOptPolicy_eq {T : ℕ} (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) {hT : 1 ≤ T} {x₁ : X} {ξ₁ : ProbabilityMeasure Θ}
    (t : Set.Icc 1 T) (h : StateHistory X t.val)
    (hpos : historyProb K (addOptPolicy K U_adm hU c ξ₁) hT x₁ ξ₁
      (Set.mem_Icc.mp t.2).2 h ≠ 0) :
    mdpPolicyValue (additiveDynamicRiskFilter X Θ T) K c (addOptPolicy K U_adm hU c ξ₁)
        hT x₁ ξ₁ t h =
      addBellmanV K U_adm hU c t.val (currentState (Set.mem_Icc.mp t.2).1 h)
        (posteriorBelief K (addOptPolicy K U_adm hU c ξ₁) hT x₁ ξ₁
          (Set.mem_Icc.mp t.2).2 h) := by
  rw [addBellmanV_eq_bellmanVal, addOptPolicy_eq_optPolicy]
  have hpos' : historyProb K (optPolicy K U_adm hU c (fun _ ↦ expectationMap Θ)
      (fun _ _ ↦ expectationMap X) ξ₁) hT x₁ ξ₁ (Set.mem_Icc.mp t.2).2 h ≠ 0 := by
    rwa [← addOptPolicy_eq_optPolicy]
  exact mdpPolicyValue_optPolicy_eq_bellmanVal hU
    (isRecursiveWithOperators_additiveDynamicRiskFilter K c hT x₁ ξ₁) t h hpos'

/-- Backward equality for `addGlobalOptPolicy`: at every reachable history `h_t`,
`v_t^{π^*}(h_t) = V_t(x_t, ξ^{π^*, h_t}_t)`. -/
theorem mdpPolicyValue_additive_addGlobalOptPolicy_eq {T : ℕ} (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) {hT : 1 ≤ T} {x₁ : X} {ξ₁ : ProbabilityMeasure Θ}
    (t : Set.Icc 1 T) (h : StateHistory X t.val)
    (hpos : historyProb K (addGlobalOptPolicy K U_adm hU c hT x₁ ξ₁) hT x₁ ξ₁
      (Set.mem_Icc.mp t.2).2 h ≠ 0) :
    mdpPolicyValue (additiveDynamicRiskFilter X Θ T) K c
        (addGlobalOptPolicy K U_adm hU c hT x₁ ξ₁) hT x₁ ξ₁ t h =
      addBellmanV K U_adm hU c t.val (currentState (Set.mem_Icc.mp t.2).1 h)
        (posteriorBelief K (addGlobalOptPolicy K U_adm hU c hT x₁ ξ₁) hT x₁ ξ₁
          (Set.mem_Icc.mp t.2).2 h) := by
  rw [addBellmanV_eq_bellmanVal, addGlobalOptPolicy_eq_optGlobalPolicy]
  have hpos' : historyProb K (optGlobalPolicy K U_adm hU c (fun _ ↦ expectationMap Θ)
      (fun _ _ ↦ expectationMap X) hT x₁ ξ₁) hT x₁ ξ₁ (Set.mem_Icc.mp t.2).2 h ≠ 0 := by
    rwa [← addGlobalOptPolicy_eq_optGlobalPolicy]
  exact mdpPolicyValue_optGlobalPolicy_eq_bellmanVal hU
    (isRecursiveWithOperators_additiveDynamicRiskFilter K c hT x₁ ξ₁) t h hpos'

/-- Verification theorem for the constrained additive uncertain MDP:
`addGlobalOptPolicy` is admissible and globally quasi-Markov, and attains the minimum stage-1
expected total cost `V_1(x_1, ξ_1)` over all admissible policies. -/
theorem isLeast_mdpPolicyValue_additive {T : ℕ} (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) :
    let t₁ : Set.Icc 1 T := ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
    let π_star := addGlobalOptPolicy K U_adm hU c hT x₁ ξ₁
    IsAdmissiblePolicy U_adm π_star ∧
      IsQuasiMarkovPolicy K hT x₁ ξ₁ π_star ∧
      (∀ π, IsAdmissiblePolicy U_adm π →
        addBellmanV K U_adm hU c 1 x₁ ξ₁ ≤
          mdpPolicyValue (additiveDynamicRiskFilter X Θ T) K c π hT x₁ ξ₁ t₁
            (singletonHistory x₁)) ∧
      mdpPolicyValue (additiveDynamicRiskFilter X Θ T) K c π_star hT x₁ ξ₁ t₁
        (singletonHistory x₁) = addBellmanV K U_adm hU c 1 x₁ ξ₁ ∧
      IsLeast ((fun π ↦ mdpPolicyValue (additiveDynamicRiskFilter X Θ T) K c π hT x₁ ξ₁ t₁
          (singletonHistory x₁)) '' {π | IsAdmissiblePolicy U_adm π})
        (addBellmanV K U_adm hU c 1 x₁ ξ₁) := by
  dsimp only
  let t₁ : Set.Icc 1 T := ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
  have hmain := isLeast_mdpPolicyValue_of_isRecursiveWithOperators_global hU
    (isRecursiveWithOperators_additiveDynamicRiskFilter K c hT x₁ ξ₁)
  dsimp only at hmain
  obtain ⟨hadm, hqmp, hlb, heq, hleast⟩ := hmain
  rw [← addGlobalOptPolicy_eq_optGlobalPolicy] at hadm hqmp heq
  rw [← addBellmanV_eq_bellmanVal K U_adm hU c t₁ x₁ ξ₁] at hlb heq hleast
  exact ⟨hadm, hqmp, hlb, heq, hleast⟩

/-- Unconstrained specialization (`U_adm = fun _ _ ↦ Set.univ`, `[Nonempty U]`) of
`isLeast_mdpPolicyValue_additive`:
`min_{π ∈ Π} v_1^π(h_1) = v_1^{π^*}(h_1) = V_1(x_1, ξ_1)`. -/
theorem isLeast_unconstrained_mdpPolicyValue_additive [Nonempty U] {T : ℕ}
    (K : TransitionLaw X U Θ) (c : Set.Icc 1 T → X → U → Θ → ℝ) (hT : 1 ≤ T) (x₁ : X)
    (ξ₁ : ProbabilityMeasure Θ) :
    let U_adm : Set.Icc 1 T → X → Set U := fun _ _ ↦ Set.univ
    let hU : ∀ t x, (U_adm t x).Nonempty := fun _ _ ↦ Set.univ_nonempty
    let t₁ : Set.Icc 1 T := ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
    let π_star := addGlobalOptPolicy K U_adm hU c hT x₁ ξ₁
    IsQuasiMarkovPolicy K hT x₁ ξ₁ π_star ∧
      mdpPolicyValue (additiveDynamicRiskFilter X Θ T) K c π_star hT x₁ ξ₁ t₁
        (singletonHistory x₁) = addBellmanV K U_adm hU c 1 x₁ ξ₁ ∧
      IsLeast (Set.range fun π : Policy X U T ↦
          mdpPolicyValue (additiveDynamicRiskFilter X Θ T) K c π hT x₁ ξ₁ t₁
            (singletonHistory x₁))
        (addBellmanV K U_adm hU c 1 x₁ ξ₁) := by
  intro U_adm hU t₁ π_star
  obtain ⟨_, hqmp, _, heq, hleast⟩ :=
    isLeast_mdpPolicyValue_additive K U_adm hU c hT x₁ ξ₁
  have hset : {π : Policy X U T | IsAdmissiblePolicy U_adm π} = Set.univ :=
    Set.eq_univ_of_forall fun π ↦ (isAdmissiblePolicy_iff U_adm π).mpr fun _ _ ↦ Set.mem_univ _
  rw [hset, Set.image_univ] at hleast
  exact ⟨hqmp, heq, hleast⟩

end AdditiveVerification

/-! ### 3. Investment and Consumption Under Joint Model & Risk-Aversion Uncertainty -/

section InvestmentConsumption

/-- Product transition law on `(xBar, y) ∈ XBar × Y` indexed by parameter `(g, l) ∈ Γ × Λ`,
coupling Knightian asset-wealth transitions `K_asset l xBar u` with subjective happiness-report
transitions `K_happy g (xBar, y) u`. -/
def invConsKernel {XBar Y U Γ Λ : Type*} [MeasurableSpace XBar] [MeasurableSpace Y]
    (K_asset : TransitionLaw XBar U Λ) (K_happy : Γ → XBar × Y → U → ProbabilityMeasure Y) :
    TransitionLaw (XBar × Y) U (Γ × Λ) :=
  fun (g, l) x u ↦
    ⟨(K_asset l x.1 u : Measure XBar).prod (K_happy g x u : Measure Y), inferInstance⟩

@[simp, grind =] theorem invConsKernel_toMeasure {XBar Y U Γ Λ : Type*}
    [MeasurableSpace XBar] [MeasurableSpace Y]
    (K_asset : TransitionLaw XBar U Λ) (K_happy : Γ → XBar × Y → U → ProbabilityMeasure Y)
    (g : Γ) (l : Λ) (x : XBar × Y) (u : U) :
    (invConsKernel K_asset K_happy (g, l) x u : Measure (XBar × Y)) =
      (K_asset l x.1 u : Measure XBar).prod (K_happy g x u : Measure Y) := (rfl)

/-- Stagewise cost functional for the investment–consumption problem under unknown risk-aversion
parameters `(β, γ) = riskParams g` (`g ∈ Γ`) and Knightian asset dynamics (`l ∈ Λ`):
for `t < T`, `c_t = V^β(z_t(xBar, u)) + F(y, u, β, γ)`;
at terminal stage `t = T`, `c_T = V^β(z_T(xBar, u)) + U^γ(wealth xBar)`. -/
def invConsCost {XBar Y U Γ Λ : Type*} {T : ℕ}
    (riskParams : Γ → ℝ × ℝ) (wealth : XBar → ℝ)
    (V_cons : ℝ → ℝ → ℝ) (U_term : ℝ → ℝ → ℝ)
    (z : Set.Icc 1 T → XBar → U → ℝ) (F : Y → U → ℝ → ℝ → ℝ) :
    Set.Icc 1 T → XBar × Y → U → Γ × Λ → ℝ :=
  fun t (xBar, y) u (g, _) ↦
    let (β, γ) := riskParams g
    if t.val < T then V_cons β (z t xBar u) + F y u β γ
    else V_cons β (z t xBar u) + U_term γ (wealth xBar)

@[simp, grind =] theorem invConsCost_of_lt {XBar Y U Γ Λ : Type*} {T : ℕ}
    (riskParams : Γ → ℝ × ℝ) (wealth : XBar → ℝ)
    (V_cons : ℝ → ℝ → ℝ) (U_term : ℝ → ℝ → ℝ)
    (z : Set.Icc 1 T → XBar → U → ℝ) (F : Y → U → ℝ → ℝ → ℝ)
    {t : Set.Icc 1 T} (ht : t.val < T) (xBar : XBar) (y : Y) (u : U) (g : Γ) (l : Λ) :
    invConsCost riskParams wealth V_cons U_term z F t (xBar, y) u (g, l) =
      V_cons (riskParams g).1 (z t xBar u) +
        F y u (riskParams g).1 (riskParams g).2 := by
  simp [invConsCost, ht]

@[simp, grind =] theorem invConsCost_terminal {XBar Y U Γ Λ : Type*} {T : ℕ}
    (riskParams : Γ → ℝ × ℝ) (wealth : XBar → ℝ)
    (V_cons : ℝ → ℝ → ℝ) (U_term : ℝ → ℝ → ℝ)
    (z : Set.Icc 1 T → XBar → U → ℝ) (F : Y → U → ℝ → ℝ → ℝ)
    (hT : 1 ≤ T) (xBar : XBar) (y : Y) (u : U) (g : Γ) (l : Λ) :
    invConsCost riskParams wealth V_cons U_term z F
        ⟨T, Set.mem_Icc.mpr ⟨hT, le_rfl⟩⟩ (xBar, y) u (g, l) =
      V_cons (riskParams g).1 (z ⟨T, Set.mem_Icc.mpr ⟨hT, le_rfl⟩⟩ xBar u) +
        U_term (riskParams g).2 (wealth xBar) := by
  simp [invConsCost]

/-- Solution of the optimal investment–consumption problem via
`isLeast_mdpPolicyValue_additive`: `addGlobalOptPolicy` is admissible, globally quasi-Markov,
and minimizes the expected cumulative consumption/terminal-wealth/deviation objective over all
admissible trading–consumption strategies. -/
theorem invCons_optimal_control {XBar Y U Γ Λ : Type*} [MeasurableSpace XBar] [MeasurableSpace Y]
    [Finite XBar] [MeasurableSingletonClass XBar] [Nonempty XBar]
    [Finite Y] [MeasurableSingletonClass Y] [Nonempty Y]
    [MeasurableSpace Γ] [MeasurableSpace Λ] [Finite Γ] [MeasurableSingletonClass Γ]
    [Finite Λ] [MeasurableSingletonClass Λ] [Finite U] {T : ℕ}
    (K_asset : TransitionLaw XBar U Λ) (K_happy : Γ → XBar × Y → U → ProbabilityMeasure Y)
    (U_adm : Set.Icc 1 T → XBar × Y → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (riskParams : Γ → ℝ × ℝ) (wealth : XBar → ℝ)
    (V_cons : ℝ → ℝ → ℝ) (U_term : ℝ → ℝ → ℝ)
    (z : Set.Icc 1 T → XBar → U → ℝ) (F : Y → U → ℝ → ℝ → ℝ)
    (hT : 1 ≤ T) (xBar₁ : XBar) (y₁ : Y) (ξ₁ : ProbabilityMeasure (Γ × Λ)) :
    let K := invConsKernel K_asset K_happy
    let c := invConsCost riskParams wealth V_cons U_term z F
    let t₁ : Set.Icc 1 T := ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
    let π_star := addGlobalOptPolicy K U_adm hU c hT (xBar₁, y₁) ξ₁
    IsAdmissiblePolicy U_adm π_star ∧
      IsQuasiMarkovPolicy K hT (xBar₁, y₁) ξ₁ π_star ∧
      (∀ π, IsAdmissiblePolicy U_adm π →
        addBellmanV K U_adm hU c 1 (xBar₁, y₁) ξ₁ ≤
          mdpPolicyValue (additiveDynamicRiskFilter (XBar × Y) (Γ × Λ) T) K c π hT
            (xBar₁, y₁) ξ₁ t₁ (singletonHistory (xBar₁, y₁))) ∧
      mdpPolicyValue (additiveDynamicRiskFilter (XBar × Y) (Γ × Λ) T) K c π_star hT
        (xBar₁, y₁) ξ₁ t₁ (singletonHistory (xBar₁, y₁)) =
        addBellmanV K U_adm hU c 1 (xBar₁, y₁) ξ₁ ∧
      IsLeast ((fun π ↦ mdpPolicyValue (additiveDynamicRiskFilter (XBar × Y) (Γ × Λ) T) K c π hT
          (xBar₁, y₁) ξ₁ t₁ (singletonHistory (xBar₁, y₁))) '' {π | IsAdmissiblePolicy U_adm π})
        (addBellmanV K U_adm hU c 1 (xBar₁, y₁) ξ₁) :=
  isLeast_mdpPolicyValue_additive (invConsKernel K_asset K_happy) U_adm hU
    (invConsCost riskParams wealth V_cons U_term z F) hT (xBar₁, y₁) ξ₁

end InvestmentConsumption

/-! ### 4. Non-Vacuous Two-Stage Investment–Consumption Witness -/

section NonVacuousWitness

/-- Two-point probability measure on `Fin 2` assigning weight `p ∈ [0, 1]` to `1`. -/
def fin2Prob (p : ℝ) (hp : p ∈ Set.Icc 0 1) : ProbabilityMeasure (Fin 2) :=
  @Measure.toProbabilityMeasure _ _
    (ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac 1)
    ⟨by
      simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
        smul_eq_mul, mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hp.2) hp.1, sub_add_cancel,
        ENNReal.ofReal_one]⟩

private theorem fin2Prob_toMeasure (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    (fin2Prob p hp : Measure (Fin 2)) =
      ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac 1 := (rfl)

private theorem fin2Prob_singleton_zero {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (fin2Prob p hp : Measure (Fin 2)) {0} = ENNReal.ofReal (1 - p) := by
  rw [fin2Prob_toMeasure]; simp

private theorem fin2Prob_singleton_one {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (fin2Prob p hp : Measure (Fin 2)) {1} = ENNReal.ofReal p := by
  rw [fin2Prob_toMeasure]; simp

private theorem integral_fin2Prob (p : ℝ) (hp : p ∈ Set.Icc 0 1) (f : Fin 2 → ℝ) :
    ∫ i : Fin 2, f i ∂(fin2Prob p hp : Measure (Fin 2)) = (1 - p) * f 0 + p * f 1 := by
  rw [integral_fintype .of_finite, Fin.sum_univ_two, smul_eq_mul, smul_eq_mul,
    Measure.real, Measure.real, fin2Prob_singleton_zero hp, fin2Prob_singleton_one hp,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2), ENNReal.toReal_ofReal hp.1]

private theorem bernoulliProb_singleton_false' {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (bernoulliProb p hp : Measure Bool) {false} = ENNReal.ofReal (1 - p) := by
  rw [bernoulliProb_toMeasure]; simp

private theorem bernoulliProb_singleton_true' {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (bernoulliProb p hp : Measure Bool) {true} = ENNReal.ofReal p := by
  rw [bernoulliProb_toMeasure]; simp

/-- Independent product probability measure `μ ⊗ ν` on `α × β`. -/
def prodProb {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ProbabilityMeasure α) (ν : ProbabilityMeasure β) : ProbabilityMeasure (α × β) :=
  ⟨(μ : Measure α).prod (ν : Measure β), inferInstance⟩

private theorem prodProb_toMeasure {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ProbabilityMeasure α) (ν : ProbabilityMeasure β) :
    (prodProb μ ν : Measure (α × β)) = (μ : Measure α).prod (ν : Measure β) := (rfl)

private theorem prodProb_singleton_pos {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ProbabilityMeasure α) (ν : ProbabilityMeasure β) (a : α) (b : β)
    (ha : (μ : Measure α) {a} ≠ 0) (hb : (ν : Measure β) {b} ≠ 0) :
    (prodProb μ ν : Measure (α × β)) {(a, b)} ≠ 0 := by
  change ((μ : Measure α).prod (ν : Measure β)) {(a, b)} ≠ 0
  rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  exact mul_ne_zero ha hb

/-- Witness high-wealth transition probability `witnessAssetRate l u` under regime `l`. -/
def witnessAssetRate : Bool → Bool → ℝ
  | true, true => 3 / 4
  | false, true => 1 / 4
  | _, false => 1 / 2

/-- Witness asset transition rates lie in `[0, 1]`. -/
theorem witnessAssetRate_mem (l u : Bool) :
    witnessAssetRate l u ∈ Set.Icc (0 : ℝ) 1 := by
  cases l <;> cases u <;> exact Set.mem_Icc.mpr ⟨by norm_num [witnessAssetRate],
    by norm_num [witnessAssetRate]⟩

/-- Witness Bernoulli happiness probability `witnessHappyRate g` under risk parameter `g`. -/
def witnessHappyRate : Bool → ℝ
  | true => 3 / 4
  | false => 1 / 4

/-- Witness happiness transition rates lie in `[0, 1]`. -/
theorem witnessHappyRate_mem (g : Bool) :
    witnessHappyRate g ∈ Set.Icc (0 : ℝ) 1 := by
  cases g <;> exact Set.mem_Icc.mpr ⟨by norm_num [witnessHappyRate],
    by norm_num [witnessHappyRate]⟩

/-- Non-vacuous two-stage investment–consumption witness (`XBar = Fin 2`, `Y = Bool`,
`Γ = Bool`, `Λ = Bool`, `U = Bool`, `T = 2`): stage costs are nonnegative, consumption stays
within current wealth (`0 ≤ z_t ≤ xBar_t`), every initial-state-consistent history has strictly
positive probability, `addOptPolicy` is globally quasi-Markov, and `addOptPolicy` strictly
outperforms a suboptimal admissible strategy. -/
theorem invCons_nonvacuous_witness :
    let K_asset : TransitionLaw (Fin 2) Bool Bool :=
      fun l _ u ↦ fin2Prob (witnessAssetRate l u) (witnessAssetRate_mem l u)
    let K_happy : Bool → Fin 2 × Bool → Bool → ProbabilityMeasure Bool :=
      fun g _ _ ↦ bernoulliProb (witnessHappyRate g) (witnessHappyRate_mem g)
    let K := invConsKernel K_asset K_happy
    let U_adm : Set.Icc 1 2 → Fin 2 × Bool → Set Bool := fun _ _ ↦ Set.univ
    let hU : ∀ t x, (U_adm t x).Nonempty := fun _ _ ↦ Set.univ_nonempty
    let riskParams : Bool → ℝ × ℝ := fun g ↦ if g then (2, 2) else (1, 1)
    let wealth : Fin 2 → ℝ := fun xBar ↦ (xBar.val : ℝ) + 1
    let V_cons : ℝ → ℝ → ℝ := fun β c_val ↦ β * (1 - c_val)
    let U_term : ℝ → ℝ → ℝ := fun γ w ↦ γ * (2 - w)
    let z : Set.Icc 1 2 → Fin 2 → Bool → ℝ := fun _ _ u ↦ if u then 1 else 0
    let F : Bool → Bool → ℝ → ℝ → ℝ := fun y u β γ ↦ (if y = u then 0 else 1) * (β + γ)
    let c := invConsCost riskParams wealth V_cons U_term z F
    let hT : 1 ≤ 2 := by decide
    let x₀ : Fin 2 × Bool := (1, true)
    let hp_half : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩
    let ξ₁ : ProbabilityMeasure (Bool × Bool) :=
      prodProb (bernoulliProb (1 / 2) hp_half) (bernoulliProb (1 / 2) hp_half)
    let π_star := addOptPolicy K U_adm hU c ξ₁
    let π_sub : Policy (Fin 2 × Bool) Bool 2 := fun _ _ ↦ false
    (∀ t x u θ, 0 ≤ c t x u θ) ∧
      (∀ t xBar y u, u ∈ U_adm t (xBar, y) → 0 ≤ z t xBar u ∧ z t xBar u ≤ wealth xBar) ∧
      IsAdmissiblePolicy U_adm π_star ∧
      IsQuasiMarkovPolicy K hT x₀ ξ₁ π_star ∧
      (∀ (t : Set.Icc 1 2) (h : StateHistory (Fin 2 × Bool) t.val),
        initialState t.2.1 h = x₀ → historyProb K π_star hT x₀ ξ₁ t.2.2 h ≠ 0) ∧
      mdpPolicyValue (additiveDynamicRiskFilter (Fin 2 × Bool) (Bool × Bool) 2) K c π_star
          hT x₀ ξ₁ ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ (singletonHistory x₀) <
        mdpPolicyValue (additiveDynamicRiskFilter (Fin 2 × Bool) (Bool × Bool) 2) K c π_sub
          hT x₀ ξ₁ ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ (singletonHistory x₀) := by
  intro K_asset K_happy K U_adm hU riskParams wealth V_cons U_term z F c hT x₀ hp_half ξ₁
    π_star π_sub
  let t₁ : Set.Icc 1 2 := ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
  let t₂ : Set.Icc 1 2 := ⟨2, Set.mem_Icc.mpr ⟨hT, le_rfl⟩⟩
  have hc_nonneg : ∀ t x u θ, 0 ≤ c t x u θ := by
    rintro ⟨t, _⟩ ⟨xBar, y⟩ u ⟨g, l⟩
    dsimp only [c, invConsCost]
    split_ifs
    · cases g <;> cases y <;> cases u <;> norm_num [riskParams, V_cons, z, F]
    · fin_cases xBar <;> cases g <;> cases u <;>
        norm_num [riskParams, V_cons, U_term, wealth, z]
  have hbudget : ∀ t xBar y u, u ∈ U_adm t (xBar, y) →
      0 ≤ z t xBar u ∧ z t xBar u ≤ wealth xBar := by
    intro _ xBar _ u _
    fin_cases xBar <;> cases u <;> norm_num [z, wealth]
  have hK_pos : ∀ θ x u x', x' ∈ atomSupp (K θ x u) := by
    rintro ⟨g, l⟩ x u ⟨xBar', y'⟩
    rw [mem_atomSupp_iff]
    dsimp only [K]
    rw [invConsKernel_toMeasure, ← Set.singleton_prod_singleton, Measure.prod_prod]
    refine mul_ne_zero ?_ ?_
    · fin_cases xBar'
      · change (fin2Prob (witnessAssetRate l u) (witnessAssetRate_mem l u) :
          Measure (Fin 2)) {0} ≠ 0
        rw [fin2Prob_singleton_zero (witnessAssetRate_mem l u)]
        cases l <;> cases u <;> norm_num [witnessAssetRate]
      · change (fin2Prob (witnessAssetRate l u) (witnessAssetRate_mem l u) :
          Measure (Fin 2)) {1} ≠ 0
        rw [fin2Prob_singleton_one (witnessAssetRate_mem l u)]
        cases l <;> cases u <;> norm_num [witnessAssetRate]
    · cases y'
      · rw [bernoulliProb_singleton_false' (witnessHappyRate_mem g)]
        cases g <;> norm_num [witnessHappyRate]
      · rw [bernoulliProb_singleton_true' (witnessHappyRate_mem g)]
        cases g <;> norm_num [witnessHappyRate]
  have hξ₁_pos : ∀ θ, θ ∈ atomSupp ξ₁ := by
    rintro ⟨g, l⟩
    rw [mem_atomSupp_iff]
    refine prodProb_singleton_pos _ _ g l ?_ ?_
    · (cases g <;> simp [bernoulliProb_singleton_false', bernoulliProb_singleton_true']); norm_num
    · (cases l <;> simp [bernoulliProb_singleton_false', bernoulliProb_singleton_true']); norm_num
  have hprob_all : ∀ (π : Policy (Fin 2 × Bool) Bool 2) (t : Set.Icc 1 2)
      (h : StateHistory (Fin 2 × Bool) t.val),
      initialState t.2.1 h = x₀ → historyProb K π hT x₀ ξ₁ t.2.2 h ≠ 0 := by
    intro π ⟨t, ht⟩ h hinit
    obtain ⟨ht₁, htT⟩ := Set.mem_Icc.mp ht
    dsimp only at h
    have hcases : t = 1 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl
    · have hh : h = singletonHistory x₀ := by
        rw [← singletonHistory_eq_of_len_one h]
        congr 1
        simpa [currentState_def, initialState_def] using hinit
      rw [hh, bayesianPathLaw_singletonHistory]
      exact one_ne_zero
    · have hh : h = snocHistory (singletonHistory x₀)
          (currentState (Nat.le_add_left 1 1) h) := by
        conv_lhs => rw [← snocHistory_prefixHistory_currentState h]
        congr 1
        rw [← singletonHistory_eq_of_len_one (prefixHistory (by decide) h)]
        congr 1
        have hi : initialState le_rfl (prefixHistory (by decide) h) = x₀ := by
          rwa [initialState_prefixHistory]
        simpa [currentState_def, initialState_def] using hi
      rw [hh, bayesianPathLaw_snocHistory (t := 1) le_rfl (by decide)
        (by rw [bayesianPathLaw_singletonHistory]; exact one_ne_zero),
        bayesianPathLaw_singletonHistory, one_mul, posteriorBelief_singletonHistory]
      exact bayesUpdate_denom_ne_zero (hξ₁_pos (false, false)) (hK_pos _ _ _ _)
  have hopt := invCons_optimal_control K_asset K_happy U_adm hU riskParams wealth V_cons
    U_term z F hT x₀.1 x₀.2 ξ₁
  dsimp only at hopt
  obtain ⟨_, _, hlb_star, _, _⟩ := hopt
  have hadm_star : IsAdmissiblePolicy U_adm π_star :=
    isAdmissiblePolicy_addOptPolicy K U_adm hU c ξ₁
  have heq_star :
      mdpPolicyValue (additiveDynamicRiskFilter (Fin 2 × Bool) (Bool × Bool) 2) K c π_star
        hT x₀ ξ₁ t₁ (singletonHistory x₀) = addBellmanV K U_adm hU c 1 x₀ ξ₁ := by
    simpa only [currentState_singletonHistory, posteriorBelief_singletonHistory] using
      mdpPolicyValue_additive_addOptPolicy_eq K U_adm hU c (hT := hT) (x₁ := x₀) (ξ₁ := ξ₁)
        t₁ (singletonHistory x₀) (by rw [bayesianPathLaw_singletonHistory]; exact one_ne_zero)
  have hsel2 : ∀ (x : Fin 2 × Bool) (ξ : ProbabilityMeasure (Bool × Bool)),
      addOptSelector K U_adm hU c t₂ x ξ = true := by
    intro x ξ
    cases hsel : addOptSelector K U_adm hU c t₂ x ξ
    · exfalso
      have hle : addActionObj K U_adm hU c t₂ x ξ false ≤
          addActionObj K U_adm hU c t₂ x ξ true := by
        rw [← hsel, addActionObj_addOptSelector]
        exact addBellmanV_le_addActionObj K U_adm hU c t₂ x ξ (Set.mem_univ _)
      rw [addActionObj_terminal K U_adm hU c hT x ξ false,
        addActionObj_terminal K U_adm hU c hT x ξ true] at hle
      have hpt : ∀ θ : Bool × Bool, c t₂ x true θ + 1 ≤ c t₂ x false θ := by
        rintro ⟨g, l⟩
        cases g <;> simp [c, invConsCost, riskParams, V_cons, U_term, z, t₂] <;> linarith
      have hint : (∫ θ, c t₂ x true θ ∂(ξ : Measure (Bool × Bool))) + 1 ≤
          ∫ θ, c t₂ x false θ ∂(ξ : Measure (Bool × Bool)) := by
        have hmono := integral_mono (μ := (ξ : Measure (Bool × Bool))) .of_finite .of_finite hpt
        rwa [integral_add .of_finite (integrable_const _), integral_const,
          probReal_univ, one_smul] at hmono
      linarith
    · rfl
  have hqmp_star : IsQuasiMarkovPolicy K hT x₀ ξ₁ π_star := by
    rw [isQuasiMarkovPolicy_iff]
    refine ⟨addOptSelector K U_adm hU c, fun t h ↦ ?_⟩
    obtain ⟨tv, ht⟩ := t
    obtain ⟨ht₁, htT⟩ := Set.mem_Icc.mp ht
    have htv : tv = 1 ∨ tv = 2 := by omega
    rcases htv with rfl | rfl
    · dsimp only [π_star]
      rw [addOptPolicy_def, qmpPolicy_apply, qmpBelief_one, posteriorBelief_one]
    · dsimp only [π_star]
      rw [addOptPolicy_def, qmpPolicy_apply]
      exact (hsel2 _ _).trans (hsel2 _ _).symm
  have heval (u₀ : Bool) :
      mdpPolicyValue (additiveDynamicRiskFilter (Fin 2 × Bool) (Bool × Bool) 2) K c
          (fun _ _ ↦ u₀) hT x₀ ξ₁ t₁ (singletonHistory x₀) =
        ∫ θ : Bool × Bool, (c t₁ x₀ u₀ θ +
          ∫ x' : Fin 2 × Bool, c t₂ x' u₀ θ ∂(K θ x₀ u₀ : Measure (Fin 2 × Bool)))
          ∂(ξ₁ : Measure (Bool × Bool)) := by
    rw [mdpPolicyValue_def, additiveDynamicRiskFilter_apply, additiveCondRiskFilter_apply,
      tailJointLaw_def, integral_semidirectProb _ _ .of_finite,
      show posteriorBelief K (fun _ _ ↦ u₀) hT x₀ ξ₁ t₁.2.2 (singletonHistory x₀) = ξ₁ from
        posteriorBelief_singletonHistory]
    simp_rw [probKernel_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    dsimp only
    change ∫ xs : TailPath (Fin 2 × Bool) 1 2,
        totalTailCost
          (policyCostSeq c (fun (_ : Set.Icc 1 2) _ ↦ u₀) le_rfl hT (singletonHistory x₀))
          (xs, θ)
        ∂(tailLawTheta K (fun (_ : Set.Icc 1 2) _ ↦ u₀) θ (singletonHistory x₀) :
          Measure (TailPath (Fin 2 × Bool) 1 2)) =
      c t₁ x₀ u₀ θ + ∫ x' : Fin 2 × Bool, c t₂ x' u₀ θ ∂(K θ x₀ u₀ : Measure (Fin 2 × Bool))
    rw [integral_tailLawTheta_of_lt (t := 1) le_rfl (by decide) .of_finite]
    simp_rw [totalTailCost_consIoc (by decide : 1 < 2), totalTailCost_terminal,
      sliceCostSeq_policyCostSeq le_rfl (by decide : 1 < 2), headCostFun_policyCostSeq,
      currentState_singletonHistory, currentState_snocHistory]
    rw [integral_congr_ae (Filter.Eventually.of_forall fun x' ↦
        (integral_const _).trans (by rw [probReal_univ, one_smul])),
      stepKernel_def, currentState_singletonHistory,
      integral_add (integrable_const _) .of_finite, integral_const, probReal_univ, one_smul]
  have hinner (u₀ g l : Bool) :
      ∫ x' : Fin 2 × Bool, c t₂ x' u₀ (g, l) ∂(K (g, l) x₀ u₀ : Measure (Fin 2 × Bool)) =
        (1 - witnessAssetRate l u₀) * c t₂ (0, false) u₀ (g, l) +
          witnessAssetRate l u₀ * c t₂ (1, false) u₀ (g, l) := by
    dsimp only [K]
    rw [invConsKernel_toMeasure, integral_prod _ .of_finite]
    have hconst_y (xBar' : Fin 2) :
        ∫ y' : Bool, c t₂ (xBar', y') u₀ (g, l) ∂(K_happy g x₀ u₀ : Measure Bool) =
          c t₂ (xBar', false) u₀ (g, l) := by
      have hceq : (fun y' : Bool ↦ c t₂ (xBar', y') u₀ (g, l)) =
          fun _ ↦ c t₂ (xBar', false) u₀ (g, l) := by
        ext y'; rfl
      rw [hceq, integral_const, probReal_univ, one_smul]
    simp_rw [hconst_y]
    dsimp only [K_asset]
    exact integral_fin2Prob (witnessAssetRate l u₀) (witnessAssetRate_mem l u₀) _
  have hlt_const :
      mdpPolicyValue (additiveDynamicRiskFilter (Fin 2 × Bool) (Bool × Bool) 2) K c
          (fun _ _ ↦ true) hT x₀ ξ₁ t₁ (singletonHistory x₀) <
        mdpPolicyValue (additiveDynamicRiskFilter (Fin 2 × Bool) (Bool × Bool) 2) K c
          π_sub hT x₀ ξ₁ t₁ (singletonHistory x₀) := by
    change mdpPolicyValue (additiveDynamicRiskFilter (Fin 2 × Bool) (Bool × Bool) 2) K c
        (fun _ _ ↦ true) hT x₀ ξ₁ t₁ (singletonHistory x₀) <
      mdpPolicyValue (additiveDynamicRiskFilter (Fin 2 × Bool) (Bool × Bool) 2) K c
        (fun _ _ ↦ false) hT x₀ ξ₁ t₁ (singletonHistory x₀)
    rw [heval true, heval false]
    dsimp only [ξ₁]
    rw [prodProb_toMeasure, integral_prod _ .of_finite, integral_prod _ .of_finite]
    simp_rw [hinner, integral_bernoulliProb]
    norm_num [c, invConsCost, riskParams, V_cons, U_term, wealth, z, F, witnessAssetRate,
      t₁, t₂, x₀]
  have hstar_le :
      mdpPolicyValue (additiveDynamicRiskFilter (Fin 2 × Bool) (Bool × Bool) 2) K c π_star
          hT x₀ ξ₁ t₁ (singletonHistory x₀) ≤
        mdpPolicyValue (additiveDynamicRiskFilter (Fin 2 × Bool) (Bool × Bool) 2) K c
          (fun _ _ ↦ true) hT x₀ ξ₁ t₁ (singletonHistory x₀) := by
    rw [heq_star]
    exact hlb_star (fun _ _ ↦ true) ((isAdmissiblePolicy_iff U_adm _).mpr fun _ _ ↦ Set.mem_univ _)
  exact ⟨hc_nonneg, hbudget, hadm_star, hqmp_star, hprob_all π_star, hstar_le.trans_lt hlt_const⟩

/-- Standalone non-vacuity witness for Theorem 5.6
(`exists_bellman_solution_of_isRecursiveDynamicFilter`): on the non-degenerate two-stage
multi-action uncertain MDP of `invCons_nonvacuous_witness`, the additive dynamic risk filter
satisfies `IsRecursiveDynamicFilter`, and the optimal Bellman value strictly beats a competing
admissible policy. -/
theorem nonvacuous_exists_bellman_solution_of_isRecursiveDynamicFilter :
    let K_asset : TransitionLaw (Fin 2) Bool Bool :=
      fun l _ u ↦ fin2Prob (witnessAssetRate l u) (witnessAssetRate_mem l u)
    let K_happy : Bool → Fin 2 × Bool → Bool → ProbabilityMeasure Bool :=
      fun g _ _ ↦ bernoulliProb (witnessHappyRate g) (witnessHappyRate_mem g)
    let K := invConsKernel K_asset K_happy
    let U_adm : Set.Icc 1 2 → Fin 2 × Bool → Set Bool := fun _ _ ↦ Set.univ
    let hU : ∀ t x, (U_adm t x).Nonempty := fun _ _ ↦ Set.univ_nonempty
    let riskParams : Bool → ℝ × ℝ := fun g ↦ if g then (2, 2) else (1, 1)
    let wealth : Fin 2 → ℝ := fun xBar ↦ (xBar.val : ℝ) + 1
    let V_cons : ℝ → ℝ → ℝ := fun β c_val ↦ β * (1 - c_val)
    let U_term : ℝ → ℝ → ℝ := fun γ w ↦ γ * (2 - w)
    let z : Set.Icc 1 2 → Fin 2 → Bool → ℝ := fun _ _ u ↦ if u then 1 else 0
    let F : Bool → Bool → ℝ → ℝ → ℝ := fun y u β γ ↦ (if y = u then 0 else 1) * (β + γ)
    let c := invConsCost riskParams wealth V_cons U_term z F
    let hT : 1 ≤ 2 := by decide
    let t₁ : Set.Icc 1 2 := ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
    let x₀ : Fin 2 × Bool := (1, true)
    let hp_half : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩
    let ξ₁ : ProbabilityMeasure (Bool × Bool) :=
      prodProb (bernoulliProb (1 / 2) hp_half) (bernoulliProb (1 / 2) hp_half)
    let ρ := additiveDynamicRiskFilter (Fin 2 × Bool) (Bool × Bool) 2
    let π_sub : Policy (Fin 2 × Bool) Bool 2 := fun _ _ ↦ false
    IsRecursiveDynamicFilter ρ K c hT x₀ ξ₁ ∧
      ∃ (ρHat : Set.Icc 1 2 → MarginalRiskMap (Bool × Bool))
        (σ : Set.Ico 1 2 → (Bool × Bool) → TransitionRiskMap (Fin 2 × Bool)),
        IsRecursiveWithOperators ρ ρHat σ K c hT x₀ ξ₁ ∧
        IsAdmissiblePolicy U_adm (optGlobalPolicy K U_adm hU c ρHat σ hT x₀ ξ₁) ∧
        IsQuasiMarkovPolicy K hT x₀ ξ₁ (optGlobalPolicy K U_adm hU c ρHat σ hT x₀ ξ₁) ∧
        IsLeast ((fun π ↦ mdpPolicyValue ρ K c π hT x₀ ξ₁ t₁ (singletonHistory x₀)) ''
            {π | IsAdmissiblePolicy U_adm π})
          (bellmanVal K U_adm hU c ρHat σ t₁ x₀ ξ₁) ∧
        bellmanVal K U_adm hU c ρHat σ t₁ x₀ ξ₁ <
          mdpPolicyValue ρ K c π_sub hT x₀ ξ₁ t₁ (singletonHistory x₀) := by
  intro K_asset K_happy K U_adm hU riskParams wealth V_cons U_term z F c hT t₁ x₀ hp_half ξ₁
    ρ π_sub
  have hrec : IsRecursiveDynamicFilter ρ K c hT x₀ ξ₁ :=
    isRecursiveDynamicFilter_additiveDynamicRiskFilter K c hT x₀ ξ₁
  obtain ⟨ρHat, σ, hrecOp, hadm, hqmp, heq, hleast⟩ :=
    exists_bellman_solution_of_isRecursiveDynamicFilter hU hrec
  obtain ⟨_, _, hadm_add, _, _, hlt_add⟩ := invCons_nonvacuous_witness
  have hle : bellmanVal K U_adm hU c ρHat σ t₁ x₀ ξ₁ ≤
      mdpPolicyValue ρ K c (addOptPolicy K U_adm hU c ξ₁) hT x₀ ξ₁ t₁ (singletonHistory x₀) :=
    hleast.2 ⟨addOptPolicy K U_adm hU c ξ₁, hadm_add, rfl⟩
  exact ⟨hrec, ρHat, σ, hrecOp, hadm, hqmp, hleast, hle.trans_lt hlt_add⟩

end NonVacuousWitness

end Papers.arxiv_2206_09235
