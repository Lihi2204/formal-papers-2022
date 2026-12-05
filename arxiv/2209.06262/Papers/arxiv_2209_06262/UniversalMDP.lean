module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sridhar Mahadevan, "Unifying Causal
   Inference and Reinforcement Learning using Higher-Order Category Theory", arXiv:2209.06262
   (v1), https://arxiv.org/abs/2209.06262. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Universal Reinforcement Learning: UDM Category of Finite Markov Decision Processes

This module formalizes Section 4.1 ("UDMs based on Markov Decision Processes") of Sridhar
Mahadevan, "Unifying Causal Inference and Reinforcement Learning using Higher-Order Category
Theory", `arXiv:2209.06262v1` (`uci.tex`, lines 631–650).

## Main declarations

- **UDM category of finite MDPs** (`FiniteMDP`, `FinMDP`, `MDPHomMap`, `IsMDPHom`, `MDPHom`):
  finite Markov decision processes with state-dependent nonempty admissible action sets,
  surjective stochastic-substitution and reward-preserving homomorphisms, and categorical structure
  `instCategoryFiniteMDP` and `instSmallCategoryFinMDP`.
- **Bellman pullback theorems**: `bellmanActionVal_comp_mdpHom`, `optBellmanOp_comp_mdpHom`, and
  `optValue_comp_mdpHom`, proving preservation of Bellman operators and discounted optimal value
  functions along MDP homomorphisms.
- **Concrete witnesses**: `exampleMDP3`, `exampleMDP2`, `exampleMDPHom`,
  `exampleMDPHom_not_injective`, and `exampleMDPHom_optValue_eq`, exhibiting a non-degenerate
  3-state, 2-action MDP quotienting onto a 2-state MDP with preserved optimal values; plus
  `exampleProperAdmMDP` and `exampleProperAdmMDP_strict_admissible`, witnessing strictly proper
  state-dependent admissible action sets `Ψ ⊊ S × A`.

## Source correspondence

Corresponds to `uci.tex`, Section 4.1 (`arXiv:2209.06262v1`,
lines 631–650):
- Definition 21 (`uci.tex` lines 635–642): `FiniteMDP`, `FinMDP`, `MDPHomMap`, `IsMDPHom`,
  `isMDPHom_iff_pmf_map`, `MDPHom`.
- Theorem 2 (`uci.tex` lines 646–650): `instCategoryFiniteMDP`, `instSmallCategoryFinMDP`,
  `bellmanActionVal_comp_mdpHom`, `optBellmanOp_comp_mdpHom`, `optValue_comp_mdpHom`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2209_06262

universe u v

/-! ### 1. UDM Category of Finite Markov Decision Processes -/

section MDPCategory

/-- A finite Markov decision process `(S, A, Ψ, P, R)` with nonempty state-dependent admissible
action sets. -/
structure FiniteMDP : Type (u + 1) where
  /-- The finite state space `S`. -/
  State : Type u
  /-- Finiteness of `State`. -/
  [fintypeState : Fintype State]
  /-- Decidable equality on `State`. -/
  [decidableEqState : DecidableEq State]
  /-- The finite action space `A`. -/
  Action : Type u
  /-- Finiteness of `Action`. -/
  [fintypeAction : Fintype Action]
  /-- Decidable equality on `Action`. -/
  [decidableEqAction : DecidableEq Action]
  /-- Nonempty finite set of admissible actions at each state `s`. -/
  admissible : State → { A : Finset Action // A.Nonempty }
  /-- One-step transition distribution `P(s, a, ·)` for admissible state-action pairs. -/
  trans : ∀ s : State, { a : Action // a ∈ (admissible s).1 } → PMF State
  /-- Expected immediate reward `R(s, a)` for admissible state-action pairs. -/
  reward : ∀ s : State, { a : Action // a ∈ (admissible s).1 } → ℝ

attribute [scoped instance] FiniteMDP.fintypeState FiniteMDP.decidableEqState
  FiniteMDP.fintypeAction FiniteMDP.decidableEqAction

open scoped Papers.arxiv_2209_06262

/-- The subtype of admissible actions at state `s` in a finite MDP `M`. -/
abbrev FiniteMDP.Adm (M : FiniteMDP.{u}) (s : M.State) : Type u :=
  { a : M.Action // a ∈ (M.admissible s).1 }

/-- Nonemptiness of the admissible action subtype at every state of a `FiniteMDP`. -/
instance instNonemptyFiniteMDPAdm (M : FiniteMDP.{u}) (s : M.State) : Nonempty (M.Adm s) :=
  ⟨⟨(M.admissible s).2.choose, (M.admissible s).2.choose_spec⟩⟩

/-- A finite MDP carried by canonical finite ordinals `Fin numStates` and `Fin numActions`,
living in `Type 0`. -/
structure FinMDP : Type where
  /-- Number of states. -/
  numStates : ℕ
  /-- Number of actions. -/
  numActions : ℕ
  /-- Nonempty set of admissible actions at each state `s : Fin numStates`. -/
  admissible : Fin numStates → { A : Finset (Fin numActions) // A.Nonempty }
  /-- One-step transition distribution `P(s, a, ·)` on `Fin numStates`. -/
  trans : ∀ s : Fin numStates, { a : Fin numActions // a ∈ (admissible s).1 } → PMF (Fin numStates)
  /-- Expected immediate reward `R(s, a)`. -/
  reward : ∀ s : Fin numStates, { a : Fin numActions // a ∈ (admissible s).1 } → ℝ

/-- Forget a `FinMDP` to a general `FiniteMDP.{0}`. -/
def FinMDP.toFiniteMDP (M : FinMDP) : FiniteMDP.{0} where
  State := Fin M.numStates
  Action := Fin M.numActions
  admissible := M.admissible
  trans := M.trans
  reward := M.reward

/-- Underlying state and state-dependent action maps of an MDP homomorphism `M₁ → M₂`. -/
structure MDPHomMap (M₁ M₂ : FiniteMDP.{u}) : Type u where
  /-- State abstraction map `f : S₁ → S₂`. -/
  stateMap : M₁.State → M₂.State
  /-- State-dependent action abstraction `g_s : A₁(s) → A₂(f(s))`. -/
  actionMap : ∀ s : M₁.State, M₁.Adm s → M₂.Adm (stateMap s)

/-- Extensionality for `MDPHomMap` avoiding dependent equality over `stateMap`. -/
@[ext] lemma MDPHomMap.ext {M₁ M₂ : FiniteMDP.{u}} {h₁ h₂ : MDPHomMap M₁ M₂}
    (hs : ∀ s, h₁.stateMap s = h₂.stateMap s)
    (ha : ∀ s a, (h₁.actionMap s a).1 = (h₂.actionMap s a).1) : h₁ = h₂ := by
  rcases h₁ with ⟨f₁, g₁⟩; rcases h₂ with ⟨f₂, g₂⟩
  obtain rfl : f₁ = f₂ := funext hs
  obtain rfl : g₁ = g₂ := funext fun s ↦ funext fun a ↦ Subtype.ext (ha s a)
  rfl

/-- An `MDPHomMap` is a UDM MDP homomorphism when `stateMap` and every `actionMap s` are
surjective and preserve transition fiber probabilities (the stochastic substitution property) and
immediate rewards. -/
def IsMDPHom {M₁ M₂ : FiniteMDP.{u}} (h : MDPHomMap M₁ M₂) : Prop :=
  Function.Surjective h.stateMap ∧
    (∀ s : M₁.State, Function.Surjective (h.actionMap s)) ∧
    (∀ (s : M₁.State) (a : M₁.Adm s) (s' : M₁.State),
      (M₂.trans (h.stateMap s) (h.actionMap s a) (h.stateMap s')).toReal =
        ∑ s'' ∈ Finset.univ.filter (fun s'' ↦ h.stateMap s'' = h.stateMap s'),
          (M₁.trans s a s'').toReal) ∧
    (∀ (s : M₁.State) (a : M₁.Adm s), M₂.reward (h.stateMap s) (h.actionMap s a) = M₁.reward s a)

/-- Definitional unfolding of `IsMDPHom`. -/
lemma isMDPHom_def {M₁ M₂ : FiniteMDP.{u}} (h : MDPHomMap M₁ M₂) :
    IsMDPHom h = (Function.Surjective h.stateMap ∧
      (∀ s : M₁.State, Function.Surjective (h.actionMap s)) ∧
      (∀ (s : M₁.State) (a : M₁.Adm s) (s' : M₁.State),
        (M₂.trans (h.stateMap s) (h.actionMap s a) (h.stateMap s')).toReal =
          ∑ s'' ∈ Finset.univ.filter (fun s'' ↦ h.stateMap s'' = h.stateMap s'),
            (M₁.trans s a s'').toReal) ∧
      (∀ (s : M₁.State) (a : M₁.Adm s),
        M₂.reward (h.stateMap s) (h.actionMap s a) = M₁.reward s a)) := rfl

/-- Characterization of `IsMDPHom`. -/
@[simp, grind =] lemma isMDPHom_iff {M₁ M₂ : FiniteMDP.{u}} (h : MDPHomMap M₁ M₂) :
    IsMDPHom h ↔ Function.Surjective h.stateMap ∧
      (∀ s : M₁.State, Function.Surjective (h.actionMap s)) ∧
      (∀ (s : M₁.State) (a : M₁.Adm s) (s' : M₁.State),
        (M₂.trans (h.stateMap s) (h.actionMap s a) (h.stateMap s')).toReal =
          ∑ s'' ∈ Finset.univ.filter (fun s'' ↦ h.stateMap s'' = h.stateMap s'),
            (M₁.trans s a s'').toReal) ∧
      (∀ (s : M₁.State) (a : M₁.Adm s),
        M₂.reward (h.stateMap s) (h.actionMap s a) = M₁.reward s a) := Iff.rfl

private lemma mdp_pmf_map_toReal_eq_filter_sum {α : Type u} {β : Type v} [Fintype α] [DecidableEq β]
    (f : α → β) (μ : PMF α) (b : β) :
    ((μ.map f) b).toReal = ∑ a ∈ Finset.univ.filter (fun a ↦ f a = b), (μ a).toReal := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ by
    split_ifs <;> simp [μ.apply_ne_top]), Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 h1.symm)
  · exact False.elim (h1 h2.symm)
  · simp

private lemma mdp_pmf_eq_of_toReal_eq {α : Type u} {μ ν : PMF α}
    (h : ∀ a, (μ a).toReal = (ν a).toReal) : μ = ν := by
  ext a
  exact (ENNReal.toReal_eq_toReal_iff' (μ.apply_ne_top a) (ν.apply_ne_top a)).1 (h a)

/-- Pushforward characterization of `IsMDPHom`: the stochastic substitution property is equivalent
to `PMF.map h.stateMap (M₁.trans s a) = M₂.trans (h.stateMap s) (h.actionMap s a)`. -/
lemma isMDPHom_iff_pmf_map {M₁ M₂ : FiniteMDP.{u}} (h : MDPHomMap M₁ M₂) :
    IsMDPHom h ↔ Function.Surjective h.stateMap ∧
      (∀ s : M₁.State, Function.Surjective (h.actionMap s)) ∧
      (∀ (s : M₁.State) (a : M₁.Adm s),
        (M₁.trans s a).map h.stateMap = M₂.trans (h.stateMap s) (h.actionMap s a)) ∧
      (∀ (s : M₁.State) (a : M₁.Adm s),
        M₂.reward (h.stateMap s) (h.actionMap s a) = M₁.reward s a) := by
  rw [isMDPHom_iff]
  refine ⟨fun ⟨hfs, hgs, htr, hrew⟩ ↦
      ⟨hfs, hgs, fun s a ↦ mdp_pmf_eq_of_toReal_eq fun s₂' ↦ ?_, hrew⟩,
    fun ⟨hfs, hgs, hpmf, hrew⟩ ↦ ⟨hfs, hgs, fun s a s' ↦ ?_, hrew⟩⟩
  · obtain ⟨s', rfl⟩ := hfs s₂'
    rw [mdp_pmf_map_toReal_eq_filter_sum, htr s a s']
  · rw [← hpmf s a, mdp_pmf_map_toReal_eq_filter_sum]

/-- A bundled UDM MDP homomorphism `M₁ ↠ M₂`. -/
def MDPHom (M₁ M₂ : FiniteMDP.{u}) : Type u := { h : MDPHomMap M₁ M₂ // IsMDPHom h }

/-- Construct a bundled `MDPHom` from an `MDPHomMap` and a proof of `IsMDPHom`. -/
def MDPHom.mk {M₁ M₂ : FiniteMDP.{u}} (m : MDPHomMap M₁ M₂) (hm : IsMDPHom m) : MDPHom M₁ M₂ :=
  ⟨m, hm⟩

/-- Underlying `MDPHomMap` of a bundled `MDPHom`. -/
def MDPHom.toMap {M₁ M₂ : FiniteMDP.{u}} (h : MDPHom M₁ M₂) : MDPHomMap M₁ M₂ := h.1

/-- State map of an `MDPHom`. -/
def MDPHom.stateMap {M₁ M₂ : FiniteMDP.{u}} (h : MDPHom M₁ M₂) : M₁.State → M₂.State := h.1.stateMap

/-- Action map of an `MDPHom`. -/
def MDPHom.actionMap {M₁ M₂ : FiniteMDP.{u}} (h : MDPHom M₁ M₂) (s : M₁.State) :
    M₁.Adm s → M₂.Adm (h.stateMap s) := h.1.actionMap s

/-- Every bundled `MDPHom` satisfies `IsMDPHom`. -/
lemma MDPHom.isHom {M₁ M₂ : FiniteMDP.{u}} (h : MDPHom M₁ M₂) : IsMDPHom h.toMap := h.2

/-- Simplification of `stateMap` on `MDPHom.mk`. -/
@[simp] lemma MDPHom.stateMap_mk {M₁ M₂ : FiniteMDP.{u}} (m : MDPHomMap M₁ M₂) (hm : IsMDPHom m) :
    (MDPHom.mk m hm).stateMap = m.stateMap := rfl

/-- Simplification of `actionMap` on `MDPHom.mk`. -/
@[simp] lemma MDPHom.actionMap_mk {M₁ M₂ : FiniteMDP.{u}} (m : MDPHomMap M₁ M₂)
    (hm : IsMDPHom m) : (MDPHom.mk m hm).actionMap = m.actionMap := rfl

/-- Extensionality for bundled `MDPHom`s. -/
@[ext] lemma MDPHom.ext {M₁ M₂ : FiniteMDP.{u}} {h₁ h₂ : MDPHom M₁ M₂}
    (hs : ∀ s, h₁.stateMap s = h₂.stateMap s)
    (ha : ∀ s a, (h₁.actionMap s a).1 = (h₂.actionMap s a).1) : h₁ = h₂ :=
  Subtype.ext (MDPHomMap.ext hs ha)

/-- The state abstraction map of an `MDPHom` is surjective. -/
lemma MDPHom.stateMap_surjective {M₁ M₂ : FiniteMDP.{u}} (h : MDPHom M₁ M₂) :
    Function.Surjective h.stateMap := h.2.1

/-- Each state-fiber action abstraction map of an `MDPHom` is surjective. -/
lemma MDPHom.actionMap_surjective {M₁ M₂ : FiniteMDP.{u}} (h : MDPHom M₁ M₂) (s : M₁.State) :
    Function.Surjective (h.actionMap s) := h.2.2.1 s

/-- Stochastic substitution equality on image states for an `MDPHom`. -/
lemma MDPHom.trans_eq {M₁ M₂ : FiniteMDP.{u}} (h : MDPHom M₁ M₂) (s : M₁.State)
    (a : M₁.Adm s) (s' : M₁.State) :
    (M₂.trans (h.stateMap s) (h.actionMap s a) (h.stateMap s')).toReal =
      ∑ s'' ∈ Finset.univ.filter (fun s'' ↦ h.stateMap s'' = h.stateMap s'),
        (M₁.trans s a s'').toReal := h.2.2.2.1 s a s'

/-- Stochastic substitution equality on arbitrary target states `s₂' : M₂.State`. -/
lemma MDPHom.trans_target {M₁ M₂ : FiniteMDP.{u}} (h : MDPHom M₁ M₂) (s : M₁.State)
    (a : M₁.Adm s) (s₂' : M₂.State) :
    (M₂.trans (h.stateMap s) (h.actionMap s a) s₂').toReal =
      ∑ s'' ∈ Finset.univ.filter (fun s'' ↦ h.stateMap s'' = s₂'),
        (M₁.trans s a s'').toReal := by
  obtain ⟨s', rfl⟩ := h.stateMap_surjective s₂'; exact h.trans_eq s a s'

/-- Pushforward of `M₁.trans s a` along `h.stateMap` equals `M₂.trans (h.stateMap s) ...`. -/
lemma MDPHom.pmf_map_trans {M₁ M₂ : FiniteMDP.{u}} (h : MDPHom M₁ M₂) (s : M₁.State)
    (a : M₁.Adm s) : (M₁.trans s a).map h.stateMap = M₂.trans (h.stateMap s) (h.actionMap s a) :=
  ((isMDPHom_iff_pmf_map h.toMap).1 h.isHom).2.2.1 s a

/-- Immediate reward invariance along an `MDPHom`. -/
lemma MDPHom.reward_eq {M₁ M₂ : FiniteMDP.{u}} (h : MDPHom M₁ M₂) (s : M₁.State) (a : M₁.Adm s) :
    M₂.reward (h.stateMap s) (h.actionMap s a) = M₁.reward s a := h.2.2.2.2 s a

/-- Identity MDP homomorphism on `M`. -/
def MDPHom.id (M : FiniteMDP.{u}) : MDPHom M M :=
  MDPHom.mk ⟨_root_.id, fun _ a ↦ a⟩ <| (isMDPHom_iff_pmf_map _).2
    ⟨Function.surjective_id, fun _ ↦ Function.surjective_id,
      fun s a ↦ PMF.map_id (M.trans s a), fun _ _ ↦ rfl⟩

/-- Composition of two MDP homomorphisms `M₁ ↠ M₂ ↠ M₃`. -/
def MDPHom.comp {M₁ M₂ M₃ : FiniteMDP.{u}} (h₁ : MDPHom M₁ M₂) (h₂ : MDPHom M₂ M₃) :
    MDPHom M₁ M₃ :=
  MDPHom.mk ⟨h₂.stateMap ∘ h₁.stateMap, fun s a ↦ h₂.actionMap (h₁.stateMap s) (h₁.actionMap s a)⟩
    <| (isMDPHom_iff_pmf_map _).2
      ⟨h₂.stateMap_surjective.comp h₁.stateMap_surjective,
       fun s ↦ (h₂.actionMap_surjective (h₁.stateMap s)).comp (h₁.actionMap_surjective s),
       fun s a ↦ by dsimp; rw [← PMF.map_comp, h₁.pmf_map_trans s a, h₂.pmf_map_trans],
       fun s a ↦ by dsimp; rw [h₂.reward_eq, h₁.reward_eq]⟩

/-- The UDM category of finite MDPs and MDP homomorphisms. -/
instance instCategoryFiniteMDP : Category.{u, u + 1} FiniteMDP.{u} where
  Hom M₁ M₂ := MDPHom M₁ M₂
  id M := MDPHom.id M
  comp h₁ h₂ := MDPHom.comp h₁ h₂
  id_comp _ := MDPHom.ext (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  comp_id _ := MDPHom.ext (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  assoc _ _ _ := MDPHom.ext (fun _ ↦ rfl) (fun _ _ ↦ rfl)

/-- The UDM small category of `FinMDP` objects and MDP homomorphisms. -/
instance instSmallCategoryFinMDP : SmallCategory FinMDP where
  Hom M₁ M₂ := MDPHom M₁.toFiniteMDP M₂.toFiniteMDP
  id M := MDPHom.id M.toFiniteMDP
  comp h₁ h₂ := MDPHom.comp h₁ h₂
  id_comp _ := MDPHom.ext (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  comp_id _ := MDPHom.ext (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  assoc _ _ _ := MDPHom.ext (fun _ ↦ rfl) (fun _ _ ↦ rfl)

/-! #### Bridge to Bellman Evaluation and Optimal Values -/

/-- Transition kernel of a `FiniteMDP` when all actions are admissible at every state. -/
def FiniteMDP.fullTrans (M : FiniteMDP.{u}) (hAll : ∀ s a, a ∈ (M.admissible s).1)
    (s : M.State) (a : M.Action) : PMF M.State := M.trans s ⟨a, hAll s a⟩

/-- Reward function of a `FiniteMDP` when all actions are admissible at every state. -/
def FiniteMDP.fullReward (M : FiniteMDP.{u}) (hAll : ∀ s a, a ∈ (M.admissible s).1)
    (s : M.State) (a : M.Action) : ℝ := M.reward s ⟨a, hAll s a⟩

/-- Bellman state-action evaluation pulls back identically along an MDP homomorphism for value
functions invariant on state fibers (`v' ∘ h.stateMap`). -/
theorem bellmanActionVal_comp_mdpHom {M₁ M₂ : FiniteMDP.{u}}
    (hAll₁ : ∀ s a, a ∈ (M₁.admissible s).1) (hAll₂ : ∀ s a, a ∈ (M₂.admissible s).1)
    (h : MDPHom M₁ M₂) (γ : ℝ) (v' : M₂.State → ℝ) (s : M₁.State) (a : M₁.Action) :
    ProbabilityTheory.bellmanActionVal (M₂.fullTrans hAll₂) (M₂.fullReward hAll₂) γ v'
        (h.stateMap s) (h.actionMap s ⟨a, hAll₁ s a⟩).1 =
      ProbabilityTheory.bellmanActionVal (M₁.fullTrans hAll₁) (M₁.fullReward hAll₁) γ
        (v' ∘ h.stateMap) s a := by
  rw [ProbabilityTheory.bellmanActionVal_def, ProbabilityTheory.bellmanActionVal_def]
  have hr : M₂.fullReward hAll₂ (h.stateMap s) (h.actionMap s ⟨a, hAll₁ s a⟩).1 =
      M₁.fullReward hAll₁ s a := by simpa [FiniteMDP.fullReward] using h.reward_eq s ⟨a, hAll₁ s a⟩
  have hsum : ∑ s' : M₂.State,
      (M₂.fullTrans hAll₂ (h.stateMap s) (h.actionMap s ⟨a, hAll₁ s a⟩).1 s').toReal * v' s' =
      ∑ s'' : M₁.State, (M₁.fullTrans hAll₁ s a s'').toReal * (v' ∘ h.stateMap) s'' := by
    have htr : ∀ s' : M₂.State,
        (M₂.fullTrans hAll₂ (h.stateMap s) (h.actionMap s ⟨a, hAll₁ s a⟩).1 s').toReal =
          ∑ s'' ∈ Finset.univ.filter (fun s'' ↦ h.stateMap s'' = s'),
            (M₁.fullTrans hAll₁ s a s'').toReal := fun s' ↦ by
      simpa [FiniteMDP.fullTrans] using h.trans_target s ⟨a, hAll₁ s a⟩ s'
    calc
      ∑ s' : M₂.State,
          (M₂.fullTrans hAll₂ (h.stateMap s) (h.actionMap s ⟨a, hAll₁ s a⟩).1 s').toReal * v' s'
        = ∑ s' : M₂.State,
            (∑ s'' ∈ Finset.univ.filter (fun s'' ↦ h.stateMap s'' = s'),
              (M₁.fullTrans hAll₁ s a s'').toReal) * v' s' := by
          refine Finset.sum_congr rfl fun s' _ ↦ by rw [htr s']
      _ = ∑ s' : M₂.State, ∑ s'' ∈ Finset.univ.filter (fun s'' ↦ h.stateMap s'' = s'),
            (M₁.fullTrans hAll₁ s a s'').toReal * (v' ∘ h.stateMap) s'' := by
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s'' hs'' ↦ ?_
          rw [Finset.mem_filter] at hs''; simp [hs''.2]
      _ = ∑ s'' : M₁.State, (M₁.fullTrans hAll₁ s a s'').toReal * (v' ∘ h.stateMap) s'' :=
          Finset.sum_fiberwise Finset.univ h.stateMap _
  rw [hr, hsum]

/-- The optimal Bellman operator commutes with pullback along an MDP homomorphism. -/
theorem optBellmanOp_comp_mdpHom {M₁ M₂ : FiniteMDP.{u}} [Nonempty M₁.Action] [Nonempty M₂.Action]
    (hAll₁ : ∀ s a, a ∈ (M₁.admissible s).1) (hAll₂ : ∀ s a, a ∈ (M₂.admissible s).1)
    (h : MDPHom M₁ M₂) (γ : ℝ) (v' : M₂.State → ℝ) (s : M₁.State) :
    ProbabilityTheory.optBellmanOp (M₂.fullTrans hAll₂) (M₂.fullReward hAll₂) γ v'
        (h.stateMap s) =
      ProbabilityTheory.optBellmanOp (M₁.fullTrans hAll₁) (M₁.fullReward hAll₁) γ
        (v' ∘ h.stateMap) s := by
  rw [ProbabilityTheory.optBellmanOp_apply, ProbabilityTheory.optBellmanOp_apply]
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun a₂ _ ↦ ?_
    obtain ⟨⟨a₁, ha₁⟩, haeq⟩ := h.actionMap_surjective s ⟨a₂, hAll₂ (h.stateMap s) a₂⟩
    have ha₂ : a₂ = (h.actionMap s ⟨a₁, hAll₁ s a₁⟩).1 := by
      have hsub : (⟨a₁, ha₁⟩ : M₁.Adm s) = ⟨a₁, hAll₁ s a₁⟩ := rfl
      simpa [hsub] using congrArg Subtype.val haeq.symm
    rw [ha₂, bellmanActionVal_comp_mdpHom]
    exact Finset.le_sup' (fun b ↦ ProbabilityTheory.bellmanActionVal
      (M₁.fullTrans hAll₁) (M₁.fullReward hAll₁) γ (v' ∘ h.stateMap) s b) (Finset.mem_univ a₁)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun a₁ _ ↦ ?_
    rw [← bellmanActionVal_comp_mdpHom hAll₁ hAll₂ h γ v' s a₁]
    exact Finset.le_sup' (fun b ↦ ProbabilityTheory.bellmanActionVal
      (M₂.fullTrans hAll₂) (M₂.fullReward hAll₂) γ v' (h.stateMap s) b)
      (Finset.mem_univ (h.actionMap s ⟨a₁, hAll₁ s a₁⟩).1)

/-- Discounted optimal value functions are preserved under MDP homomorphisms:
`optValue(M₂)(h.stateMap s) = optValue(M₁)(s)`. -/
theorem optValue_comp_mdpHom {M₁ M₂ : FiniteMDP.{u}} [Nonempty M₁.Action] [Nonempty M₂.Action]
    (hAll₁ : ∀ s a, a ∈ (M₁.admissible s).1) (hAll₂ : ∀ s a, a ∈ (M₂.admissible s).1)
    (h : MDPHom M₁ M₂) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : M₁.State) :
    ProbabilityTheory.optValue (M₂.fullTrans hAll₂) (M₂.fullReward hAll₂) hγ₀ hγ₁
        (h.stateMap s) =
      ProbabilityTheory.optValue (M₁.fullTrans hAll₁) (M₁.fullReward hAll₁) hγ₀ hγ₁ s := by
  let v₂ := ProbabilityTheory.optValue (M₂.fullTrans hAll₂) (M₂.fullReward hAll₂) hγ₀ hγ₁
  have hfp : ProbabilityTheory.optBellmanOp (M₁.fullTrans hAll₁) (M₁.fullReward hAll₁) γ
      (v₂ ∘ h.stateMap) = v₂ ∘ h.stateMap := by
    ext s₁
    rw [← optBellmanOp_comp_mdpHom hAll₁ hAll₂ h γ v₂ s₁]
    exact congr_fun (ProbabilityTheory.optBellmanOp_optValue _ _ hγ₀ hγ₁) (h.stateMap s₁)
  simpa [v₂] using congr_fun (ProbabilityTheory.optValue_unique (M₁.fullTrans hAll₁)
    (M₁.fullReward hAll₁) hγ₀ hγ₁ hfp) s

end MDPCategory

end Papers.arxiv_2209_06262

end

end

public section

noncomputable section

open CategoryTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2209_06262

/-! #### Concrete Witnesses for `FinMDP` and `MDPHom` -/

section ConcreteMDPWitnesses

private lemma mdp_ofReal_add2_eq_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
  rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]

private lemma mdp_ofReal_add3_eq_one {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (habc : a + b + c = 1) : ENNReal.ofReal a + ENNReal.ofReal b + ENNReal.ofReal c = 1 := by
  rw [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_add (add_nonneg ha hb) hc, habc,
    ENNReal.ofReal_one]

/-- Two-element vector helper indexed by `Fin 2`. -/
private def mdpVec2 {α : Type*} (x₀ x₁ : α) (i : Fin 2) : α := if i.1 = 0 then x₀ else x₁

/-- Three-element vector helper indexed by `Fin 3`. -/
private def mdpVec3 {α : Type*} (x₀ x₁ x₂ : α) (i : Fin 3) : α :=
  if i.1 = 0 then x₀ else if i.1 = 1 then x₁ else x₂

private lemma mdpVec2_zero {α : Type*} (x₀ x₁ : α) : mdpVec2 x₀ x₁ 0 = x₀ := rfl
private lemma mdpVec2_one {α : Type*} (x₀ x₁ : α) : mdpVec2 x₀ x₁ 1 = x₁ := rfl
private lemma mdpVec3_zero {α : Type*} (x₀ x₁ x₂ : α) : mdpVec3 x₀ x₁ x₂ 0 = x₀ := rfl
private lemma mdpVec3_one {α : Type*} (x₀ x₁ x₂ : α) : mdpVec3 x₀ x₁ x₂ 1 = x₁ := rfl
private lemma mdpVec3_two {α : Type*} (x₀ x₁ x₂ : α) : mdpVec3 x₀ x₁ x₂ 2 = x₂ := rfl

/-- Explicit `PMF (Fin 2)` constructor from two nonnegative reals summing to `1`. -/
private def mdpPmfFin2 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : PMF (Fin 2) :=
  PMF.ofFintype (mdpVec2 (ENNReal.ofReal a) (ENNReal.ofReal b)) <| by
    simpa [Fin.sum_univ_two, mdpVec2] using mdp_ofReal_add2_eq_one ha hb hab

/-- Explicit `PMF (Fin 3)` constructor from three nonnegative reals summing to `1`. -/
private def mdpPmfFin3 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = 1) :
    PMF (Fin 3) :=
  PMF.ofFintype (mdpVec3 (ENNReal.ofReal a) (ENNReal.ofReal b) (ENNReal.ofReal c)) <| by
    simpa [Fin.sum_univ_three, mdpVec3, add_assoc] using
      (by rw [← add_assoc]; exact mdp_ofReal_add3_eq_one ha hb hc habc)

private lemma mdpPmfFin2_toReal (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (i : Fin 2) : (mdpPmfFin2 a b ha hb hab i).toReal = mdpVec2 a b i := by
  fin_cases i <;> simp [mdpPmfFin2, mdpVec2, ENNReal.toReal_ofReal, ha, hb]

private lemma mdpPmfFin3_toReal (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (habc : a + b + c = 1) (i : Fin 3) :
    (mdpPmfFin3 a b c ha hb hc habc i).toReal = mdpVec3 a b c i := by
  fin_cases i <;> simp [mdpPmfFin3, mdpVec3, ENNReal.toReal_ofReal, ha, hb, hc]

/-- Transition table for the 3-state, 2-action witness MDP `exampleMDP3`. -/
def mdp3Trans : Fin 3 → Fin 2 → PMF (Fin 3) :=
  mdpVec3
    (mdpVec2
      (mdpPmfFin3 (1 / 6) (1 / 6) (2 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (mdpPmfFin3 (1 / 4) (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
    (mdpVec2
      (mdpPmfFin3 (1 / 2) 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (mdpPmfFin3 (1 / 3) 0 (2 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
    (mdpVec2
      (mdpPmfFin3 (1 / 3) (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (mdpPmfFin3 0 (1 / 4) (3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)))

/-- Transition table for the reduced 2-state, 2-action witness MDP `exampleMDP2`. -/
def mdp2Trans : Fin 2 → Fin 2 → PMF (Fin 2) :=
  mdpVec2
    (mdpVec2 (mdpPmfFin2 (1 / 3) (2 / 3) (by norm_num) (by norm_num) (by norm_num))
      (mdpPmfFin2 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)))
    (mdpVec2 (mdpPmfFin2 (2 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num))
      (mdpPmfFin2 (1 / 4) (3 / 4) (by norm_num) (by norm_num) (by norm_num)))

/-- Non-degenerate 3-state, 2-action `FinMDP` whose states `{0, 1}` carry distinct transition
distributions and swapped action semantics while aggregating consistently to a 2-state MDP. -/
@[expose] def exampleMDP3 : FinMDP where
  numStates := 3
  numActions := 2
  admissible _ := ⟨Finset.univ, Finset.univ_nonempty⟩
  trans s a := mdp3Trans s a.1
  reward s a :=
    if s.1 = 0 then (if a.1.1 = 0 then 1 else 0)
    else if s.1 = 1 then (if a.1.1 = 0 then 0 else 1)
    else if a.1.1 = 0 then 2 else -1

/-- Reduced 2-state, 2-action quotient `FinMDP` for `exampleMDP3`. -/
@[expose] def exampleMDP2 : FinMDP where
  numStates := 2
  numActions := 2
  admissible _ := ⟨Finset.univ, Finset.univ_nonempty⟩
  trans s a := mdp2Trans s a.1
  reward s a :=
    if s.1 = 0 then (if a.1.1 = 0 then 1 else 0)
    else if a.1.1 = 0 then 2 else -1

/-- State quotient map `{0, 1} ↦ 0, 2 ↦ 1` for `exampleMDPHom`. -/
def exampleMDPStateMap : Fin 3 → Fin 2 := mdpVec3 0 0 1

/-- Raw state-dependent action relabeling for `exampleMDPHom`. -/
def exampleMDPActionRaw : Fin 3 → Fin 2 → Fin 2 :=
  mdpVec3 (mdpVec2 0 1) (mdpVec2 1 0) (mdpVec2 0 1)

/-- Admissible action map of `exampleMDPHom`. -/
def exampleMDPActionMap (s : Fin 3) (a : exampleMDP3.toFiniteMDP.Adm s) :
    exampleMDP2.toFiniteMDP.Adm (exampleMDPStateMap s) :=
  ⟨exampleMDPActionRaw s a.1,
    by dsimp [FinMDP.toFiniteMDP, exampleMDP2]; exact Finset.mem_univ _⟩

private lemma exampleMDPStateMap_surj : Function.Surjective exampleMDPStateMap := by
  intro y; fin_cases y; exacts [⟨0, rfl⟩, ⟨2, rfl⟩]

private lemma exampleMDPActionRaw_surj (s : Fin 3) :
    Function.Surjective (exampleMDPActionRaw s) := by
  intro a'; fin_cases s <;> fin_cases a'
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]

private lemma mdp_fiberSum_stateMap (f : Fin 3 → ℝ) (s' : Fin 2) :
    (∑ s'' ∈ Finset.univ.filter (fun s'' ↦ exampleMDPStateMap s'' = s'), f s'') =
      if s' = 0 then f 0 + f 1 else f 2 := by
  have hs' : s' = 0 ∨ s' = 1 := by fin_cases s' <;> simp
  rcases hs' with rfl | rfl <;>
    (rw [Finset.sum_filter, Fin.sum_univ_three]; simp [exampleMDPStateMap, mdpVec3])

private lemma exampleMDPHom_trans_aux (s : Fin 3) (a : Fin 2) (s' : Fin 3) :
    (mdp2Trans (exampleMDPStateMap s) (exampleMDPActionRaw s a) (exampleMDPStateMap s')).toReal =
      ∑ s'' ∈ Finset.univ.filter (fun s'' ↦ exampleMDPStateMap s'' = exampleMDPStateMap s'),
        (mdp3Trans s a s'').toReal := by
  rw [mdp_fiberSum_stateMap]
  have hs : s = 0 ∨ s = 1 ∨ s = 2 := by fin_cases s <;> simp
  have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  have hs' : s' = 0 ∨ s' = 1 ∨ s' = 2 := by fin_cases s' <;> simp
  rcases hs with rfl | rfl | rfl <;> rcases ha with rfl | rfl <;>
    rcases hs' with rfl | rfl | rfl <;>
    simp only [mdp2Trans, mdp3Trans, exampleMDPStateMap, exampleMDPActionRaw,
      mdpVec2_zero, mdpVec2_one, mdpVec3_zero, mdpVec3_one, mdpVec3_two,
      mdpPmfFin2_toReal, mdpPmfFin3_toReal, Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

private lemma exampleMDPHom_reward_aux (s : Fin 3) (a : Fin 2) :
    (if (exampleMDPStateMap s).1 = 0 then (if (exampleMDPActionRaw s a).1 = 0 then (1 : ℝ) else 0)
      else if (exampleMDPActionRaw s a).1 = 0 then 2 else -1) =
    (if s.1 = 0 then (if a.1 = 0 then (1 : ℝ) else 0)
      else if s.1 = 1 then (if a.1 = 0 then 0 else 1)
      else if a.1 = 0 then 2 else -1) := by
  fin_cases s <;> fin_cases a <;> rfl

/-- Surjective MDP homomorphism `exampleMDP3 ↠ exampleMDP2` collapsing `{0, 1} ↦ 0` and `2 ↦ 1`
while swapping actions `{0, 1}` on state `1`. -/
def exampleMDPHom : exampleMDP3 ⟶ exampleMDP2 :=
  MDPHom.mk ⟨exampleMDPStateMap, exampleMDPActionMap⟩ <| by
    rw [isMDPHom_iff]
    refine ⟨exampleMDPStateMap_surj, fun s a' ↦ ?_, fun s a s' ↦ exampleMDPHom_trans_aux s a.1 s',
      fun s a ↦ exampleMDPHom_reward_aux s a.1⟩
    obtain ⟨a₀, ha₀⟩ := exampleMDPActionRaw_surj s a'.1
    exact ⟨⟨a₀, by dsimp [FinMDP.toFiniteMDP, exampleMDP3]; exact Finset.mem_univ _⟩,
      Subtype.ext ha₀⟩

/-- `exampleMDPHom` is genuinely non-injective on states (`0 ≠ 1` map to `0`). -/
lemma exampleMDPHom_not_injective : ¬ Function.Injective exampleMDPHom.stateMap := by
  intro hinj
  have h : (0 : Fin 3) = 1 := hinj (by
    change exampleMDPStateMap 0 = exampleMDPStateMap 1
    rfl)
  exact absurd h (by decide)

/-- Nonemptiness of the action space of `exampleMDP3` (scoped locally to this witness section). -/
local instance instNonemptyExampleMDP3Action : Nonempty exampleMDP3.toFiniteMDP.Action :=
  ⟨(0 : Fin 2)⟩

/-- Nonemptiness of the action space of `exampleMDP2` (scoped locally to this witness section). -/
local instance instNonemptyExampleMDP2Action : Nonempty exampleMDP2.toFiniteMDP.Action :=
  ⟨(0 : Fin 2)⟩

/-- Optimal value invariance witnessed on the concrete non-injective quotient `exampleMDPHom`
at discount factor `γ = 1 / 2`. -/
theorem exampleMDPHom_optValue_eq (s : exampleMDP3.toFiniteMDP.State) :
    ProbabilityTheory.optValue (exampleMDP2.toFiniteMDP.fullTrans (fun _ _ ↦ Finset.mem_univ _))
        (exampleMDP2.toFiniteMDP.fullReward (fun _ _ ↦ Finset.mem_univ _))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
        (exampleMDPHom.stateMap s) =
      ProbabilityTheory.optValue (exampleMDP3.toFiniteMDP.fullTrans (fun _ _ ↦ Finset.mem_univ _))
        (exampleMDP3.toFiniteMDP.fullReward (fun _ _ ↦ Finset.mem_univ _))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) s :=
  optValue_comp_mdpHom (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    exampleMDPHom (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) s

/-- Concrete 2-state, 2-action `FinMDP` witnessing a strictly proper admissible action set
`Ψ ⊊ S × A`: state `0` admits only `{0}` while state `1` admits `{0, 1}`. -/
@[expose] def exampleProperAdmMDP : FinMDP where
  numStates := 2
  numActions := 2
  admissible s :=
    if s = 0 then ⟨{0}, Finset.singleton_nonempty 0⟩
    else ⟨Finset.univ, Finset.univ_nonempty⟩
  trans s a := mdp2Trans s a.1
  reward s a := if s.1 = 0 then 1 else if a.1.1 = 0 then 0 else 2

/-- `exampleProperAdmMDP` witnesses a strictly proper admissible action subset at state `0`
(`{0} ≠ Finset.univ` in `Fin 2`) and supports morphisms in `FinMDP`. -/
theorem exampleProperAdmMDP_strict_admissible :
    (exampleProperAdmMDP.admissible (0 : Fin 2)).1 ≠ Finset.univ ∧
      Nonempty (exampleProperAdmMDP ⟶ exampleProperAdmMDP) := by
  refine ⟨?_, ⟨𝟙 exampleProperAdmMDP⟩⟩
  intro h
  have hmem : (1 : Fin 2) ∈ (exampleProperAdmMDP.admissible (0 : Fin 2)).1 := by
    rw [h]
    exact Finset.mem_univ (1 : Fin 2)
  change (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) at hmem
  exact absurd (Finset.mem_singleton.mp hmem) (by decide)

end ConcreteMDPWitnesses

end Papers.arxiv_2209_06262

end

end
