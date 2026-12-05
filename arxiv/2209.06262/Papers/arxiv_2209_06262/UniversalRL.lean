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

public import PaperLib.AlgebraicTopology.Quasicategory.StrictSegal
public import PaperLib.AlgebraicTopology.SimplicialSet.RealizationCW
public import PaperLib.AlgebraicTopology.SingularHomology.EilenbergSteenrod
public import PaperLib.CategoryTheory.Enriched.Poset.Category
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.AlgebraicTopology.Quasicategory.Nerve
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.UnitInterval

import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible

/-!
# Universal Reinforcement Learning: PSR Category, Predictive Horns, and Singular Homology

This module formalizes Sections 4.2–4.4 ("UDM Category of Predictive State Representations",
"PSR Test Discovery as Horn Filling of a Simplicial Object", and "Singular Homology of a PSR")
of Sridhar Mahadevan, "Unifying Causal Inference and Reinforcement Learning using Higher-Order
Category Theory", `arXiv:2209.06262v1` (`uci.tex`, lines 652–777).

## Main declarations

- **UDM category of finite PSRs** (`FinitePSR`, `SmallPSR`, `PSRHomMap`, `IsPSRHom`, `PSRHom`):
  finite predictive state representations with core tests, observation probabilities, state updates,
  linear prediction property `HasLinearPrediction` (coupling `corePred` to `coreTests` and linear
  factorization `P(t | ψ) = ψ · m_t`), system dynamics matrix `FinitePSR.sysDynMatrix`, categorical
  structure `instCategoryFinitePSR` and `instSmallCategorySmallPSR`, and a non-degenerate 3-state,
  2-action, 2-observation linear PSR `examplePSR3` quotienting onto `examplePSR2` via
  `examplePSRHom`.
- **`[0, 1]`-enriched test-extension category**: `PSRTestCat`, `PSRTestCat.condProb`,
  `unitIntervalSymMonPoset`, `psrTestEnrichedCat`, `psrTestEnrichedCat_hom_eq_condProb`, and
  `psrTestEnrichedCategory`.
- **Predictive horns, outer-horn non-fillability, universal PSR theorem, and quasicategory**:
  `PredictiveHorn`, `PSRTestHorn`, `psrNerve`, `psrTestNerve`, `psrTestInnerHorn`,
  `psrTestInnerHorn_existsUnique_fill`, `outerHorn20Faces`, `outerHorn20_compatible`,
  `psrTestOuterHorn`, `psrTestOuterHorn_not_exists_fill`,
  `psrTestOuterHorn_examplePSR3_not_exists_fill`, `not_kanComplex_psrTestNerve_examplePSR3`,
  `universal_psr_theorem`, `universal_psr_theorem_bijective`, `universal_psr_test_theorem`,
  `universal_psr_test_theorem_bijective`, `psr_nerve_quasicategory`, `psr_test_nerve_quasicategory`,
  unique inner horn filling for composable tests and PSR homomorphisms, and classifying spaces
  `psrClassifyingSpace` and `psrTestClassifyingSpace`.
- **Singular homology of a PSR**: `psrTopologicalSimplex`, `psrSingularSimplex`,
  `psrSingularFace`, `psrSingularChainComplex`, `psrSingularHomology`, positive-degree vanishing
  `isZero_psrTest_singularHomology_int` / `isZero_psrTest_singularHomology_real` and degree-zero
  identification `psrTest_singularHomology_zero_iso_int` on `|nerve (PSRTestCat P)|`, and
  nontriviality `nontrivial_psrClassifyingSpace_singularHomology_zero_int`.

## Source correspondence

Corresponds to `uci.tex`, Sections 4.2–4.4 (`arXiv:2209.06262v1`):
- Section 4.2 (`uci.tex` lines 652–685, Figures `The-system-dynamics-matrix.png` and
  `psr-simplicial-object.pdf`): `FinitePSR`, `SmallPSR`, `FinitePSR.testProb`,
  `FinitePSR.transProb`, `FinitePSR.sysDynMatrix`, `HasLinearPrediction`, `PSRHomMap`, `IsPSRHom`,
  `PSRHom`, `instCategoryFinitePSR`, `instSmallCategorySmallPSR`, `unitIntervalSymMonPoset`,
  `psrTestEnrichedCat`, `psrTestEnrichedCat_hom_eq_condProb`, `psrTestEnrichedCategory`.
- Section 4.3 (`uci.tex` lines 686–753): `PSRTestCat`, `PredictiveHorn`, `PSRTestHorn`,
  `psrNerve`, `psrTestNerve`, `psrTestInnerHorn`, `psrTestInnerHorn_existsUnique_fill`,
  `outerHorn20Faces`, `outerHorn20_compatible`, `psrTestOuterHorn`,
  `psrTestOuterHorn_not_exists_fill`, `psrTestOuterHorn_examplePSR3_not_exists_fill`,
  `not_kanComplex_psrTestNerve_examplePSR3`, `universal_psr_theorem`,
  `universal_psr_theorem_bijective`, `universal_psr_test_theorem`,
  `universal_psr_test_theorem_bijective`, `psr_nerve_quasicategory`, `psr_test_nerve_quasicategory`,
  `psrClassifyingSpace`, `psrTestClassifyingSpace`.
- Section 4.4 (`uci.tex` lines 754–777): `psrTopologicalSimplex`, `psrSingularSimplex`,
  `psrSingularFace`, `psrSingularChainComplex`, `psrSingularHomology`,
  `psrSingularChainComplex_differential`.

## Formalization Notes

None.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Convexity Simplicial Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2209_06262

universe u v

/-! ### 1. UDM Category of Predictive State Representations -/

@[expose] public section PSRCategory

private lemma psr_pmf_map_toReal_eq_filter_sum {α : Type u} {β : Type v}
    [Fintype α] [DecidableEq β] (f : α → β) (μ : PMF α) (b : β) :
    ((μ.map f) b).toReal = ∑ a ∈ Finset.univ.filter (fun a ↦ f a = b), (μ a).toReal := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ by
    split_ifs <;> simp [μ.apply_ne_top]), Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 h1.symm)
  · exact False.elim (h1 h2.symm)
  · simp

private lemma psr_pmf_eq_of_toReal_eq {α : Type u} {μ ν : PMF α}
    (h : ∀ a, (μ a).toReal = (ν a).toReal) : μ = ν := by
  ext a
  exact (ENNReal.toReal_eq_toReal_iff' (μ.apply_ne_top a) (ν.apply_ne_top a)).1 (h a)

/-- A finite predictive state representation (PSR) with finite predictive states, actions,
observations, core tests, observation model, state update, core predictions, and test
projections. -/
structure FinitePSR : Type (u + 1) where
  /-- Finite set of predictive states `Ψ`. -/
  State : Type u
  /-- Finiteness of `State`. -/
  [fintypeState : Fintype State]
  /-- Decidable equality on `State`. -/
  [decidableEqState : DecidableEq State]
  /-- Finite set of actions `A`. -/
  Action : Type u
  /-- Finiteness of `Action`. -/
  [fintypeAction : Fintype Action]
  /-- Decidable equality on `Action`. -/
  [decidableEqAction : DecidableEq Action]
  /-- Finite set of observations `O`. -/
  Obs : Type u
  /-- Finiteness of `Obs`. -/
  [fintypeObs : Fintype Obs]
  /-- Decidable equality on `Obs`. -/
  [decidableEqObs : DecidableEq Obs]
  /-- Number of core tests `k`. -/
  coreDim : ℕ
  /-- Suite of core tests `{q₁, ..., q_k}`. -/
  coreTests : Fin coreDim → List (Action × Obs)
  /-- Single-step observation probability `P(o | ψ, a)`. -/
  obsProb : State → Action → PMF Obs
  /-- Deterministic predictive-state update `τ(ψ, a, o)`. -/
  update : State → Action → Obs → State
  /-- Core prediction vector `ψ_h` indexed by `Fin coreDim`. -/
  corePred : State → Fin coreDim → ℝ
  /-- Projection vector `m_t` for each test `t`. -/
  projVec : List (Action × Obs) → Fin coreDim → ℝ

attribute [scoped instance] FinitePSR.fintypeState FinitePSR.decidableEqState
  FinitePSR.fintypeAction FinitePSR.decidableEqAction
  FinitePSR.fintypeObs FinitePSR.decidableEqObs

open scoped Papers.arxiv_2209_06262

/-- A finite PSR carried by canonical finite ordinals `Fin numStates`, `Fin numActions`,
`Fin numObs`, living in `Type 0`. -/
structure SmallPSR : Type where
  /-- Number of predictive states. -/
  numStates : ℕ
  /-- Number of actions. -/
  numActions : ℕ
  /-- Number of observations. -/
  numObs : ℕ
  /-- Number of core tests. -/
  coreDim : ℕ
  /-- Suite of core tests. -/
  coreTests : Fin coreDim → List (Fin numActions × Fin numObs)
  /-- Single-step observation probability `P(o | ψ, a)`. -/
  obsProb : Fin numStates → Fin numActions → PMF (Fin numObs)
  /-- State update map `τ(ψ, a, o)`. -/
  update : Fin numStates → Fin numActions → Fin numObs → Fin numStates
  /-- Core prediction vector at each state. -/
  corePred : Fin numStates → Fin coreDim → ℝ
  /-- Test projection vector `m_t`. -/
  projVec : List (Fin numActions × Fin numObs) → Fin coreDim → ℝ

/-- Forget a `SmallPSR` to a general `FinitePSR.{0}`. -/
def SmallPSR.toFinitePSR (P : SmallPSR) : FinitePSR.{0} where
  State := Fin P.numStates
  Action := Fin P.numActions
  Obs := Fin P.numObs
  coreDim := P.coreDim
  coreTests := P.coreTests
  obsProb := P.obsProb
  update := P.update
  corePred := P.corePred
  projVec := P.projVec

/-- Iterated predictive-state update along a sequence of action-observation pairs. -/
def FinitePSR.updateSeq (P : FinitePSR.{u}) (ψ : P.State)
    (t : List (P.Action × P.Obs)) : P.State :=
  match t with
  | [] => ψ
  | (a, o) :: rest => P.updateSeq (P.update ψ a o) rest

/-- Empty-test update leaves the predictive state unchanged. -/
@[simp] lemma FinitePSR.updateSeq_nil (P : FinitePSR.{u}) (ψ : P.State) :
    P.updateSeq ψ [] = ψ := rfl

/-- One-step unfolding of `FinitePSR.updateSeq` on a cons test. -/
@[simp] lemma FinitePSR.updateSeq_cons (P : FinitePSR.{u}) (ψ : P.State) (a : P.Action)
    (o : P.Obs) (rest : List (P.Action × P.Obs)) :
    P.updateSeq ψ ((a, o) :: rest) = P.updateSeq (P.update ψ a o) rest := rfl

/-- Sequential composition of `FinitePSR.updateSeq` under test concatenation. -/
lemma FinitePSR.updateSeq_append (P : FinitePSR.{u}) (ψ : P.State)
    (t₁ t₂ : List (P.Action × P.Obs)) :
    P.updateSeq ψ (t₁ ++ t₂) = P.updateSeq (P.updateSeq ψ t₁) t₂ := by
  induction t₁ generalizing ψ with | nil => rfl | cons ao _ ih => exact ih (P.update ψ ao.1 ao.2)

/-- Predictive probability `P(t | ψ)` that test `t` succeeds starting from predictive state `ψ`. -/
def FinitePSR.testProb (P : FinitePSR.{u}) (ψ : P.State) (t : List (P.Action × P.Obs)) : ℝ :=
  match t with
  | [] => 1
  | (a, o) :: rest => (P.obsProb ψ a o).toReal * P.testProb (P.update ψ a o) rest

/-- The empty test succeeds with probability `1`. -/
@[simp] lemma FinitePSR.testProb_nil (P : FinitePSR.{u}) (ψ : P.State) : P.testProb ψ [] = 1 := rfl

/-- Recursive unfolding of `FinitePSR.testProb` on a nonempty test. -/
@[simp] lemma FinitePSR.testProb_cons (P : FinitePSR.{u}) (ψ : P.State) (a : P.Action)
    (o : P.Obs) (rest : List (P.Action × P.Obs)) :
    P.testProb ψ ((a, o) :: rest) =
      (P.obsProb ψ a o).toReal * P.testProb (P.update ψ a o) rest := rfl

/-- Test probabilities in a `FinitePSR` are nonnegative. -/
lemma FinitePSR.testProb_nonneg (P : FinitePSR.{u}) (ψ : P.State) (t : List (P.Action × P.Obs)) :
    0 ≤ P.testProb ψ t := by
  induction t generalizing ψ with
  | nil => norm_num | cons _ _ ih => exact mul_nonneg ENNReal.toReal_nonneg (ih _)

/-- Test probabilities in a `FinitePSR` are bounded above by `1`. -/
lemma FinitePSR.testProb_le_one (P : FinitePSR.{u}) (ψ : P.State) (t : List (P.Action × P.Obs)) :
    P.testProb ψ t ≤ 1 := by
  induction t generalizing ψ with
  | nil => norm_num
  | cons ao _ ih =>
    have hle : (P.obsProb ψ ao.1 ao.2).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)
    exact (mul_le_of_le_one_left (P.testProb_nonneg _ _) hle).trans (ih _)

/-- Multiplicative conditional probability law `P(t₁ t₂ | ψ) = P(t₁ | ψ) P(t₂ | τ(ψ, t₁))`. -/
lemma FinitePSR.testProb_append (P : FinitePSR.{u}) (ψ : P.State)
    (t₁ t₂ : List (P.Action × P.Obs)) :
    P.testProb ψ (t₁ ++ t₂) = P.testProb ψ t₁ * P.testProb (P.updateSeq ψ t₁) t₂ := by
  induction t₁ generalizing ψ with
  | nil => simp
  | cons ao rest ih =>
    rcases ao with ⟨a, o⟩
    simp only [List.cons_append, FinitePSR.testProb_cons, FinitePSR.updateSeq_cons,
      ih (P.update ψ a o), mul_assoc]

/-- Induced Markov transition kernel on predictive states under action `a`. -/
def FinitePSR.transProb (P : FinitePSR.{u}) (ψ : P.State) (a : P.Action) : PMF P.State :=
  (P.obsProb ψ a).map (P.update ψ a)

/-- Predictive state reached after executing history `h` from initial state `ψ₀`. -/
def FinitePSR.stateAt (P : FinitePSR.{u}) (ψ₀ : P.State) (h : List (P.Action × P.Obs)) :
    P.State := P.updateSeq ψ₀ h

/-- System dynamics matrix entry `P(t | h)` relative to initial state `ψ₀`. -/
def FinitePSR.sysDynMatrix (P : FinitePSR.{u}) (ψ₀ : P.State) (h t : List (P.Action × P.Obs)) :
    ℝ := P.testProb (P.stateAt ψ₀ h) t

/-- Linear prediction property of a PSR: core prediction vectors agree with core-test probabilities
`ψ_i = P(q_i | ψ)` and every test probability factors linearly as `P(t | ψ) = ψ · m_t`. -/
def HasLinearPrediction (P : FinitePSR.{u}) : Prop :=
  (∀ (ψ : P.State) (i : Fin P.coreDim), P.corePred ψ i = P.testProb ψ (P.coreTests i)) ∧
    (∀ (ψ : P.State) (t : List (P.Action × P.Obs)),
      P.testProb ψ t = ∑ i : Fin P.coreDim, P.corePred ψ i * P.projVec t i)

/-- Definitional unfolding of `HasLinearPrediction`. -/
lemma hasLinearPrediction_def (P : FinitePSR.{u}) :
    HasLinearPrediction P =
      ((∀ (ψ : P.State) (i : Fin P.coreDim), P.corePred ψ i = P.testProb ψ (P.coreTests i)) ∧
        (∀ (ψ : P.State) (t : List (P.Action × P.Obs)),
          P.testProb ψ t = ∑ i : Fin P.coreDim, P.corePred ψ i * P.projVec t i)) := rfl

/-- Characterization of `HasLinearPrediction`. -/
@[simp, grind =]
lemma hasLinearPrediction_iff (P : FinitePSR.{u}) :
    HasLinearPrediction P ↔
      (∀ (ψ : P.State) (i : Fin P.coreDim), P.corePred ψ i = P.testProb ψ (P.coreTests i)) ∧
        (∀ (ψ : P.State) (t : List (P.Action × P.Obs)),
          P.testProb ψ t = ∑ i : Fin P.coreDim, P.corePred ψ i * P.projVec t i) := Iff.rfl

/-- Factorization of the system dynamics matrix through core predictions and projection vectors. -/
lemma FinitePSR.sysDynMatrix_eq_corePred_dot_projVec {P : FinitePSR.{u}}
    (hLin : HasLinearPrediction P) (ψ₀ : P.State) (h t : List (P.Action × P.Obs)) :
    P.sysDynMatrix ψ₀ h t = ∑ i : Fin P.coreDim, P.corePred (P.stateAt ψ₀ h) i * P.projVec t i :=
  hLin.2 (P.stateAt ψ₀ h) t

/-- Underlying state and state-dependent action maps of a PSR homomorphism `P₁ → P₂`. -/
@[ext] structure PSRHomMap (P₁ P₂ : FinitePSR.{u}) : Type u where
  /-- State abstraction map `f : Ψ₁ → Ψ₂`. -/
  stateMap : P₁.State → P₂.State
  /-- State-dependent action abstraction `v_ψ : A₁ → A₂`. -/
  actionMap : P₁.State → P₁.Action → P₂.Action

/-- A `PSRHomMap` is a UDM PSR homomorphism when `stateMap` and every `actionMap ψ` are
surjective and satisfy predictive-state stochastic substitution `P(ψ' | f(ψ), v_ψ(a)) =
P(f⁻¹(ψ') | ψ, a)` for all `ψ' ∈ Ψ₂`, `ψ ∈ Ψ₁`, `a ∈ A₁`. -/
def IsPSRHom {P₁ P₂ : FinitePSR.{u}} (h : PSRHomMap P₁ P₂) : Prop :=
  Function.Surjective h.stateMap ∧
    (∀ ψ : P₁.State, Function.Surjective (h.actionMap ψ)) ∧
    (∀ (ψ : P₁.State) (a : P₁.Action) (ψ' : P₂.State),
      (P₂.transProb (h.stateMap ψ) (h.actionMap ψ a) ψ').toReal =
        ∑ ψ'' ∈ Finset.univ.filter (fun ψ'' ↦ h.stateMap ψ'' = ψ'),
          (P₁.transProb ψ a ψ'').toReal)

/-- Definitional unfolding of `IsPSRHom`. -/
lemma isPSRHom_def {P₁ P₂ : FinitePSR.{u}} (h : PSRHomMap P₁ P₂) :
    IsPSRHom h = (Function.Surjective h.stateMap ∧
      (∀ ψ : P₁.State, Function.Surjective (h.actionMap ψ)) ∧
      (∀ (ψ : P₁.State) (a : P₁.Action) (ψ' : P₂.State),
        (P₂.transProb (h.stateMap ψ) (h.actionMap ψ a) ψ').toReal =
          ∑ ψ'' ∈ Finset.univ.filter (fun ψ'' ↦ h.stateMap ψ'' = ψ'),
            (P₁.transProb ψ a ψ'').toReal)) := rfl

/-- Characterization of `IsPSRHom`. -/
@[simp, grind =]
lemma isPSRHom_iff {P₁ P₂ : FinitePSR.{u}} (h : PSRHomMap P₁ P₂) :
    IsPSRHom h ↔ Function.Surjective h.stateMap ∧
      (∀ ψ : P₁.State, Function.Surjective (h.actionMap ψ)) ∧
      (∀ (ψ : P₁.State) (a : P₁.Action) (ψ' : P₂.State),
        (P₂.transProb (h.stateMap ψ) (h.actionMap ψ a) ψ').toReal =
          ∑ ψ'' ∈ Finset.univ.filter (fun ψ'' ↦ h.stateMap ψ'' = ψ'),
            (P₁.transProb ψ a ψ'').toReal) := Iff.rfl

/-- Pushforward characterization of `IsPSRHom`. -/
lemma isPSRHom_iff_pmf_map {P₁ P₂ : FinitePSR.{u}} (h : PSRHomMap P₁ P₂) :
    IsPSRHom h ↔ Function.Surjective h.stateMap ∧
      (∀ ψ : P₁.State, Function.Surjective (h.actionMap ψ)) ∧
      (∀ (ψ : P₁.State) (a : P₁.Action),
        (P₁.transProb ψ a).map h.stateMap = P₂.transProb (h.stateMap ψ) (h.actionMap ψ a)) := by
  rw [isPSRHom_iff]
  refine ⟨fun ⟨hfs, hgs, htr⟩ ↦ ⟨hfs, hgs, fun ψ a ↦ psr_pmf_eq_of_toReal_eq fun ψ' ↦ ?_⟩,
    fun ⟨hfs, hgs, hpmf⟩ ↦ ⟨hfs, hgs, fun ψ a ψ' ↦ ?_⟩⟩
  · rw [psr_pmf_map_toReal_eq_filter_sum, htr ψ a ψ']
  · rw [← hpmf ψ a, psr_pmf_map_toReal_eq_filter_sum]

/-- A bundled UDM PSR homomorphism `P₁ ↠ P₂`. -/
def PSRHom (P₁ P₂ : FinitePSR.{u}) : Type u := { h : PSRHomMap P₁ P₂ // IsPSRHom h }

/-- Construct a bundled `PSRHom` from a `PSRHomMap` and a proof of `IsPSRHom`. -/
def PSRHom.mk {P₁ P₂ : FinitePSR.{u}} (m : PSRHomMap P₁ P₂) (hm : IsPSRHom m) : PSRHom P₁ P₂ :=
  ⟨m, hm⟩

/-- Underlying `PSRHomMap` of a bundled `PSRHom`. -/
def PSRHom.toMap {P₁ P₂ : FinitePSR.{u}} (h : PSRHom P₁ P₂) : PSRHomMap P₁ P₂ := h.1

/-- State abstraction map of a `PSRHom`. -/
def PSRHom.stateMap {P₁ P₂ : FinitePSR.{u}} (h : PSRHom P₁ P₂) : P₁.State → P₂.State := h.1.stateMap

/-- Action abstraction map of a `PSRHom`. -/
def PSRHom.actionMap {P₁ P₂ : FinitePSR.{u}} (h : PSRHom P₁ P₂) :
    P₁.State → P₁.Action → P₂.Action := h.1.actionMap

/-- Every bundled `PSRHom` satisfies `IsPSRHom`. -/
lemma PSRHom.isHom {P₁ P₂ : FinitePSR.{u}} (h : PSRHom P₁ P₂) : IsPSRHom h.toMap := h.2

/-- Extensionality for bundled `PSRHom`s. -/
@[ext] lemma PSRHom.ext {P₁ P₂ : FinitePSR.{u}} {h₁ h₂ : PSRHom P₁ P₂}
    (hs : ∀ ψ, h₁.stateMap ψ = h₂.stateMap ψ)
    (ha : ∀ ψ a, h₁.actionMap ψ a = h₂.actionMap ψ a) : h₁ = h₂ :=
  Subtype.ext (PSRHomMap.ext (funext hs) (funext fun ψ ↦ funext (ha ψ)))

/-- The state abstraction map of a `PSRHom` is surjective. -/
lemma PSRHom.stateMap_surjective {P₁ P₂ : FinitePSR.{u}} (h : PSRHom P₁ P₂) :
    Function.Surjective h.stateMap := h.2.1

/-- Each state-fiber action abstraction map of a `PSRHom` is surjective. -/
lemma PSRHom.actionMap_surjective {P₁ P₂ : FinitePSR.{u}} (h : PSRHom P₁ P₂) (ψ : P₁.State) :
    Function.Surjective (h.actionMap ψ) := h.2.2.1 ψ

/-- Pushforward of `P₁.transProb ψ a` along `h.stateMap` equals `P₂.transProb ...`. -/
lemma PSRHom.pmf_map_transProb {P₁ P₂ : FinitePSR.{u}} (h : PSRHom P₁ P₂) (ψ : P₁.State)
    (a : P₁.Action) :
    (P₁.transProb ψ a).map h.stateMap = P₂.transProb (h.stateMap ψ) (h.actionMap ψ a) :=
  ((isPSRHom_iff_pmf_map h.toMap).1 h.isHom).2.2 ψ a

/-- Identity PSR homomorphism on `P`. -/
def PSRHom.id (P : FinitePSR.{u}) : PSRHom P P :=
  PSRHom.mk ⟨_root_.id, fun _ a ↦ a⟩ <| (isPSRHom_iff_pmf_map _).2
    ⟨Function.surjective_id, fun _ ↦ Function.surjective_id,
      fun ψ a ↦ PMF.map_id (P.transProb ψ a)⟩

/-- Composition of two PSR homomorphisms `P₁ ↠ P₂ ↠ P₃`. -/
def PSRHom.comp {P₁ P₂ P₃ : FinitePSR.{u}} (h₁ : PSRHom P₁ P₂) (h₂ : PSRHom P₂ P₃) :
    PSRHom P₁ P₃ :=
  PSRHom.mk ⟨h₂.stateMap ∘ h₁.stateMap, fun ψ a ↦ h₂.actionMap (h₁.stateMap ψ) (h₁.actionMap ψ a)⟩
    <| (isPSRHom_iff_pmf_map _).2
      ⟨h₂.stateMap_surjective.comp h₁.stateMap_surjective,
       fun ψ ↦ (h₂.actionMap_surjective (h₁.stateMap ψ)).comp (h₁.actionMap_surjective ψ),
       fun ψ a ↦ by dsimp; rw [← PMF.map_comp, h₁.pmf_map_transProb ψ a, h₂.pmf_map_transProb]⟩

/-- The UDM category of finite PSRs and PSR homomorphisms. -/
instance instCategoryFinitePSR : Category.{u, u + 1} FinitePSR.{u} where
  Hom P₁ P₂ := PSRHom P₁ P₂
  id P := PSRHom.id P
  comp h₁ h₂ := PSRHom.comp h₁ h₂
  id_comp _ := PSRHom.ext (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  comp_id _ := PSRHom.ext (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  assoc _ _ _ := PSRHom.ext (fun _ ↦ rfl) (fun _ _ ↦ rfl)

/-- The UDM small category of `SmallPSR` objects and PSR homomorphisms. -/
instance instSmallCategorySmallPSR : SmallCategory SmallPSR where
  Hom P₁ P₂ := PSRHom P₁.toFinitePSR P₂.toFinitePSR
  id P := PSRHom.id P.toFinitePSR
  comp h₁ h₂ := PSRHom.comp h₁ h₂
  id_comp _ := PSRHom.ext (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  comp_id _ := PSRHom.ext (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  assoc _ _ _ := PSRHom.ext (fun _ ↦ rfl) (fun _ _ ↦ rfl)

end PSRCategory

/-! #### Concrete 3-State, 2-Action, 2-Observation Linear PSR and Homomorphism -/

public section PSRWitnesses

private lemma psr_ofReal_add2_eq_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
  rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]

private def psrVec2 {α : Type*} (x₀ x₁ : α) (i : Fin 2) : α := if i.1 = 0 then x₀ else x₁

private def psrVec3 {α : Type*} (x₀ x₁ x₂ : α) (i : Fin 3) : α :=
  if i.1 = 0 then x₀ else if i.1 = 1 then x₁ else x₂

private lemma psrVec2_zero {α : Type*} (x₀ x₁ : α) : psrVec2 x₀ x₁ 0 = x₀ := rfl
private lemma psrVec2_one {α : Type*} (x₀ x₁ : α) : psrVec2 x₀ x₁ 1 = x₁ := rfl
private lemma psrVec3_zero {α : Type*} (x₀ x₁ x₂ : α) : psrVec3 x₀ x₁ x₂ 0 = x₀ := rfl
private lemma psrVec3_one {α : Type*} (x₀ x₁ x₂ : α) : psrVec3 x₀ x₁ x₂ 1 = x₁ := rfl
private lemma psrVec3_two {α : Type*} (x₀ x₁ x₂ : α) : psrVec3 x₀ x₁ x₂ 2 = x₂ := rfl

private def psrPmfFin2 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : PMF (Fin 2) :=
  PMF.ofFintype (psrVec2 (ENNReal.ofReal a) (ENNReal.ofReal b)) <| by
    simpa [Fin.sum_univ_two, psrVec2] using psr_ofReal_add2_eq_one ha hb hab

private lemma psrPmfFin2_toReal (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (i : Fin 2) : (psrPmfFin2 a b ha hb hab i).toReal = psrVec2 a b i := by
  fin_cases i <;> simp [psrPmfFin2, psrVec2, ENNReal.toReal_ofReal, ha, hb]

/-- Observation probability table for the 3-state witness PSR `examplePSR3`. -/
def psr3ObsProb : Fin 3 → Fin 2 → PMF (Fin 2) :=
  psrVec3
    (psrVec2 (psrPmfFin2 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num))
      (psrPmfFin2 (1 / 3) (2 / 3) (by norm_num) (by norm_num) (by norm_num)))
    (psrVec2 (psrPmfFin2 (1 / 3) (2 / 3) (by norm_num) (by norm_num) (by norm_num))
      (psrPmfFin2 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)))
    (psrVec2 (psrPmfFin2 (2 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num))
      (psrPmfFin2 (1 / 3) (2 / 3) (by norm_num) (by norm_num) (by norm_num)))

/-- Deterministic predictive-state update for `examplePSR3`. -/
def psr3Update : Fin 3 → Fin 2 → Fin 2 → Fin 3 :=
  fun _ ↦ psrVec2 (psrVec2 0 2) (psrVec2 1 2)

/-- Three length-1 core tests for `examplePSR3`. -/
def psr3CoreTests : Fin 3 → List (Fin 2 × Fin 2) :=
  psrVec3 [(0, 1)] [(0, 0)] [(1, 0)]

/-- Exact test success probability function for `examplePSR3`. -/
def psr3TestProb (ψ : Fin 3) (t : List (Fin 2 × Fin 2)) : ℝ :=
  match t with
  | [] => 1
  | (a, o) :: rest => (psr3ObsProb ψ a o).toReal * psr3TestProb (psr3Update ψ a o) rest

private lemma psr3TestProb_nil (ψ : Fin 3) : psr3TestProb ψ [] = 1 := rfl
private lemma psr3TestProb_cons (ψ : Fin 3) (a o : Fin 2) (r : List (Fin 2 × Fin 2)) :
    psr3TestProb ψ ((a, o) :: r) = (psr3ObsProb ψ a o).toReal * psr3TestProb (psr3Update ψ a o) r :=
  rfl

/-- Linear projection vector `m_t` realizing `P(t | ψ) = ψ · m_t` for `examplePSR3`. -/
def psr3ProjVec (t : List (Fin 2 × Fin 2)) : Fin 3 → ℝ :=
  psrVec3
    (8 * psr3TestProb 0 t - 2 * psr3TestProb 1 t - 5 * psr3TestProb 2 t)
    (2 * psr3TestProb 0 t - 2 * psr3TestProb 1 t + psr3TestProb 2 t)
    (6 * (psr3TestProb 1 t + psr3TestProb 2 t - 2 * psr3TestProb 0 t))

/-- Concrete non-degenerate 3-state, 2-action, 2-observation `SmallPSR` with 3 length-1 core
tests, genuine core predictions `P(q_i | ψ)`, and full linear projection vectors. -/
@[expose] def examplePSR3 : SmallPSR where
  numStates := 3
  numActions := 2
  numObs := 2
  coreDim := 3
  coreTests := psr3CoreTests
  obsProb := psr3ObsProb
  update := psr3Update
  corePred ψ i := psr3TestProb ψ (psr3CoreTests i)
  projVec := psr3ProjVec

private lemma examplePSR3_testProb_eq (ψ : Fin 3) (t : List (Fin 2 × Fin 2)) :
    examplePSR3.toFinitePSR.testProb ψ t = psr3TestProb ψ t := by
  induction t generalizing ψ with
  | nil => rfl
  | cons ao rest ih =>
    rcases ao with ⟨a, o⟩
    change (psr3ObsProb ψ a o).toReal * examplePSR3.toFinitePSR.testProb (psr3Update ψ a o) rest =
      (psr3ObsProb ψ a o).toReal * psr3TestProb (psr3Update ψ a o) rest
    rw [ih]

/-- `examplePSR3` uses true core-test probabilities as its core prediction vectors. -/
lemma examplePSR3_corePred_eq_testProb (ψ : Fin 3) (i : Fin 3) :
    examplePSR3.corePred ψ i = examplePSR3.toFinitePSR.testProb ψ (examplePSR3.coreTests i) :=
  (examplePSR3_testProb_eq ψ (examplePSR3.coreTests i)).symm

private lemma examplePSR3_hasLinearPrediction_aux (ψ : Fin 3) (t : List (Fin 2 × Fin 2)) :
    psr3TestProb ψ t = ∑ i : Fin 3, psr3TestProb ψ (psr3CoreTests i) * psr3ProjVec t i := by
  rw [Fin.sum_univ_three]
  have hψ : ψ = 0 ∨ ψ = 1 ∨ ψ = 2 := by fin_cases ψ <;> simp
  rcases hψ with rfl | rfl | rfl <;>
    (simp only [psr3CoreTests, psr3ObsProb, psr3ProjVec, psr3TestProb_nil, psr3TestProb_cons,
      psrVec2_zero, psrVec2_one, psrVec3_zero, psrVec3_one, psrVec3_two, psrPmfFin2_toReal]; ring)

/-- `examplePSR3` satisfies `HasLinearPrediction` identically for every predictive state and
arbitrary test sequence `t`. -/
theorem examplePSR3_hasLinearPrediction : HasLinearPrediction examplePSR3.toFinitePSR :=
  ⟨examplePSR3_corePred_eq_testProb, fun ψ t ↦ by
    rw [examplePSR3_testProb_eq ψ t]
    exact examplePSR3_hasLinearPrediction_aux ψ t⟩

/-- Observation probability table for the reduced 2-state witness PSR `examplePSR2`. -/
def psr2ObsProb : Fin 2 → Fin 2 → PMF (Fin 2) :=
  psrVec2
    (psrVec2 (psrPmfFin2 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num))
      (psrPmfFin2 (1 / 3) (2 / 3) (by norm_num) (by norm_num) (by norm_num)))
    (psrVec2 (psrPmfFin2 (2 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num))
      (psrPmfFin2 (1 / 3) (2 / 3) (by norm_num) (by norm_num) (by norm_num)))

/-- Deterministic predictive-state update for `examplePSR2`. -/
def psr2Update : Fin 2 → Fin 2 → Fin 2 → Fin 2 :=
  fun _ _ ↦ psrVec2 0 1

/-- Two length-1 core tests for `examplePSR2`. -/
def psr2CoreTests : Fin 2 → List (Fin 2 × Fin 2) :=
  psrVec2 [(0, 1)] [(0, 0)]

/-- Exact test success probability function for `examplePSR2`. -/
def psr2TestProb (ψ : Fin 2) (t : List (Fin 2 × Fin 2)) : ℝ :=
  match t with
  | [] => 1
  | (a, o) :: rest => (psr2ObsProb ψ a o).toReal * psr2TestProb (psr2Update ψ a o) rest

private lemma psr2TestProb_nil (ψ : Fin 2) : psr2TestProb ψ [] = 1 := rfl
private lemma psr2TestProb_cons (ψ : Fin 2) (a o : Fin 2) (r : List (Fin 2 × Fin 2)) :
    psr2TestProb ψ ((a, o) :: r) = (psr2ObsProb ψ a o).toReal * psr2TestProb (psr2Update ψ a o) r :=
  rfl

/-- Linear projection vector `m_t` realizing `P(t | ψ) = ψ · m_t` for `examplePSR2`. -/
def psr2ProjVec (t : List (Fin 2 × Fin 2)) : Fin 2 → ℝ :=
  psrVec2 (4 * psr2TestProb 0 t - 3 * psr2TestProb 1 t)
    (3 * psr2TestProb 1 t - 2 * psr2TestProb 0 t)

/-- Reduced 2-state, 2-action, 2-observation linear PSR quotienting `examplePSR3`. -/
@[expose] def examplePSR2 : SmallPSR where
  numStates := 2
  numActions := 2
  numObs := 2
  coreDim := 2
  coreTests := psr2CoreTests
  obsProb := psr2ObsProb
  update := psr2Update
  corePred ψ i := psr2TestProb ψ (psr2CoreTests i)
  projVec := psr2ProjVec

private lemma examplePSR2_testProb_eq (ψ : Fin 2) (t : List (Fin 2 × Fin 2)) :
    examplePSR2.toFinitePSR.testProb ψ t = psr2TestProb ψ t := by
  induction t generalizing ψ with
  | nil => rfl
  | cons ao rest ih =>
    rcases ao with ⟨a, o⟩
    change (psr2ObsProb ψ a o).toReal * examplePSR2.toFinitePSR.testProb (psr2Update ψ a o) rest =
      (psr2ObsProb ψ a o).toReal * psr2TestProb (psr2Update ψ a o) rest
    rw [ih]

/-- `examplePSR2` uses true core-test probabilities as its core prediction vectors. -/
lemma examplePSR2_corePred_eq_testProb (ψ : Fin 2) (i : Fin 2) :
    examplePSR2.corePred ψ i = examplePSR2.toFinitePSR.testProb ψ (examplePSR2.coreTests i) :=
  (examplePSR2_testProb_eq ψ (examplePSR2.coreTests i)).symm

private lemma examplePSR2_hasLinearPrediction_aux (ψ : Fin 2) (t : List (Fin 2 × Fin 2)) :
    psr2TestProb ψ t = ∑ i : Fin 2, psr2TestProb ψ (psr2CoreTests i) * psr2ProjVec t i := by
  rw [Fin.sum_univ_two]
  have hψ : ψ = 0 ∨ ψ = 1 := by fin_cases ψ <;> simp
  rcases hψ with rfl | rfl <;>
    (simp only [psr2CoreTests, psr2ObsProb, psr2ProjVec, psr2TestProb_nil, psr2TestProb_cons,
      psrVec2_zero, psrVec2_one, psrPmfFin2_toReal]; ring)

/-- `examplePSR2` satisfies `HasLinearPrediction` identically. -/
theorem examplePSR2_hasLinearPrediction : HasLinearPrediction examplePSR2.toFinitePSR :=
  ⟨examplePSR2_corePred_eq_testProb, fun ψ t ↦ by
    rw [examplePSR2_testProb_eq ψ t]
    exact examplePSR2_hasLinearPrediction_aux ψ t⟩

/-- Predictive-state quotient map `{0, 1} ↦ 0, 2 ↦ 1` for `examplePSRHom`. -/
def examplePSRStateMap : Fin 3 → Fin 2 := psrVec3 0 0 1

/-- State-dependent action relabeling for `examplePSRHom`. -/
def examplePSRActionMap : Fin 3 → Fin 2 → Fin 2 :=
  psrVec3 (psrVec2 0 1) (psrVec2 1 0) (psrVec2 0 1)

private lemma examplePSRStateMap_surj : Function.Surjective examplePSRStateMap := by
  intro y; fin_cases y; exacts [⟨0, rfl⟩, ⟨2, rfl⟩]

private lemma psr_fiberSum_stateMap (f : Fin 3 → ℝ) (ψ' : Fin 2) :
    (∑ ψ'' ∈ Finset.univ.filter (fun ψ'' ↦ examplePSRStateMap ψ'' = ψ'), f ψ'') =
      if ψ' = 0 then f 0 + f 1 else f 2 := by
  have hψ' : ψ' = 0 ∨ ψ' = 1 := by fin_cases ψ' <;> simp
  rcases hψ' with rfl | rfl <;>
    (rw [Finset.sum_filter, Fin.sum_univ_three]; simp [examplePSRStateMap, psrVec3])

private lemma pmfMap_fin2_toReal {α : Type*} [DecidableEq α] (f : Fin 2 → α)
    (μ : PMF (Fin 2)) (b : α) :
    ((μ.map f) b).toReal = (if f 0 = b then (μ 0).toReal else 0) +
      (if f 1 = b then (μ 1).toReal else 0) := by
  rw [psr_pmf_map_toReal_eq_filter_sum, Finset.sum_filter, Fin.sum_univ_two]

private lemma examplePSRHom_trans_aux (ψ : Fin 3) (a : Fin 2) (ψ' : Fin 2) :
    (((psr2ObsProb (examplePSRStateMap ψ) (examplePSRActionMap ψ a)).map
        (psr2Update (examplePSRStateMap ψ) (examplePSRActionMap ψ a))) ψ').toReal =
      ∑ ψ'' ∈ Finset.univ.filter (fun ψ'' ↦ examplePSRStateMap ψ'' = ψ'),
        (((psr3ObsProb ψ a).map (psr3Update ψ a)) ψ'').toReal := by
  rw [psr_fiberSum_stateMap]
  have hψ : ψ = 0 ∨ ψ = 1 ∨ ψ = 2 := by fin_cases ψ <;> simp
  have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  have hψ' : ψ' = 0 ∨ ψ' = 1 := by fin_cases ψ' <;> simp
  rcases hψ with rfl | rfl | rfl <;> rcases ha with rfl | rfl <;> rcases hψ' with rfl | rfl <;>
    simp only [examplePSRStateMap, examplePSRActionMap, psr3ObsProb, psr3Update, psr2ObsProb,
      psr2Update, pmfMap_fin2_toReal, psrVec2_zero, psrVec2_one, psrVec3_zero, psrVec3_one,
      psrVec3_two, psrPmfFin2_toReal, Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

private lemma examplePSRActionMap_surj (ψ : Fin 3) :
    Function.Surjective (examplePSRActionMap ψ) := by
  intro a'; fin_cases ψ <;> fin_cases a'
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]

/-- Surjective PSR homomorphism `examplePSR3 ↠ examplePSR2` collapsing predictive states
`{0, 1} ↦ 0` and swapping actions `{0, 1}` at state `1`. -/
def examplePSRHom : examplePSR3 ⟶ examplePSR2 :=
  PSRHom.mk ⟨examplePSRStateMap, examplePSRActionMap⟩ <| by
    rw [isPSRHom_iff]
    exact ⟨examplePSRStateMap_surj, examplePSRActionMap_surj, examplePSRHom_trans_aux⟩

/-- `examplePSRHom` is genuinely non-injective on predictive states (`0 ≠ 1` map to `0`). -/
lemma examplePSRHom_not_injective : ¬ Function.Injective examplePSRHom.stateMap := by
  intro hinj
  have h : (0 : Fin 3) = 1 := hinj (by
    change examplePSRStateMap 0 = examplePSRStateMap 1
    rfl)
  exact absurd h (by decide)

end PSRWitnesses

/-! ### 2. Test-Extension Category, Predictive Horns, Universal PSR Theorem, and Quasicategory -/

@[expose] public section PSRHornsAndNerve

/-- The test-extension category `PSRTestCat P` of a finite PSR `P`: objects are histories
`h : List (P.Action × P.Obs)` and morphisms `h₁ ⟶ h₂` are test extensions `t` satisfying
`h₁ ++ t = h₂`. -/
@[ext]
structure PSRTestCat (P : FinitePSR.{u}) : Type u where
  /-- History sequence of action-observation pairs. -/
  history : List (P.Action × P.Obs)

/-- Categorical structure on `PSRTestCat P` by test concatenation (`SmallCategory` when
`P : FinitePSR.{0}`). -/
instance instCategoryPSRTestCat (P : FinitePSR.{u}) : Category.{u, u} (PSRTestCat P) where
  Hom h₁ h₂ := { t : List (P.Action × P.Obs) // h₁.history ++ t = h₂.history }
  id h := ⟨[], List.append_nil h.history⟩
  comp f g := ⟨f.1 ++ g.1, by rw [← List.append_assoc, f.2, g.2]⟩
  id_comp f := Subtype.ext (List.nil_append f.1)
  comp_id f := Subtype.ext (List.append_nil f.1)
  assoc f g h := Subtype.ext (List.append_assoc f.1 g.1 h.1)

/-- Extensionality for morphisms in `PSRTestCat P` (which is thin). -/
@[ext]
lemma PSRTestCat.hom_ext {P : FinitePSR.{u}} {h₁ h₂ : PSRTestCat P} {f g : h₁ ⟶ h₂}
    (h : f.1 = g.1) : f = g := Subtype.ext h

/-- `PSRTestCat P` is a thin category (at most one extension between two histories). -/
instance instIsThinPSRTestCat (P : FinitePSR.{u}) : Quiver.IsThin (PSRTestCat P) := fun _ _ ↦
  ⟨fun f g ↦ PSRTestCat.hom_ext (List.append_cancel_left (f.2.trans g.2.symm))⟩

/-- The empty history object `[]` in `PSRTestCat P`. -/
def PSRTestCat.empty (P : FinitePSR.{u}) : PSRTestCat P := ⟨[]⟩

/-- The empty history `[]` is an initial object in `PSRTestCat P`. -/
def PSRTestCat.isInitialEmpty (P : FinitePSR.{u}) : IsInitial (PSRTestCat.empty P) :=
  IsInitial.ofUniqueHom (fun h ↦ ⟨h.history, rfl⟩)
    (fun _ m ↦ PSRTestCat.hom_ext (by simpa [PSRTestCat.empty] using m.2))

/-- Conditional probability `P(t | h)` associated to a test-extension morphism `f : h₁ ⟶ h₂`
starting from initial predictive state `ψ₀`. -/
def PSRTestCat.condProb {P : FinitePSR.{u}} (ψ₀ : P.State) {h₁ h₂ : PSRTestCat P}
    (f : h₁ ⟶ h₂) : ℝ := P.testProb (P.stateAt ψ₀ h₁.history) f.1

/-- Identity extension in `PSRTestCat P` has conditional probability `1`. -/
@[simp] lemma PSRTestCat.condProb_id {P : FinitePSR.{u}} (ψ₀ : P.State) (h : PSRTestCat P) :
    PSRTestCat.condProb ψ₀ (𝟙 h) = 1 := P.testProb_nil _

/-- Conditional probability on `PSRTestCat P` morphisms is nonnegative. -/
lemma PSRTestCat.condProb_nonneg {P : FinitePSR.{u}} (ψ₀ : P.State) {h₁ h₂ : PSRTestCat P}
    (f : h₁ ⟶ h₂) : 0 ≤ PSRTestCat.condProb ψ₀ f := P.testProb_nonneg _ _

/-- Conditional probability on `PSRTestCat P` morphisms is bounded above by `1`. -/
lemma PSRTestCat.condProb_le_one {P : FinitePSR.{u}} (ψ₀ : P.State) {h₁ h₂ : PSRTestCat P}
    (f : h₁ ⟶ h₂) : PSRTestCat.condProb ψ₀ f ≤ 1 := P.testProb_le_one _ _

/-- Multiplicative conditional probability along composable extensions in `PSRTestCat P`. -/
theorem PSRTestCat.condProb_comp {P : FinitePSR.{u}} (ψ₀ : P.State)
    {h₁ h₂ h₃ : PSRTestCat P} (f₁ : h₁ ⟶ h₂) (f₂ : h₂ ⟶ h₃) :
    PSRTestCat.condProb ψ₀ (f₁ ≫ f₂) = PSRTestCat.condProb ψ₀ f₁ * PSRTestCat.condProb ψ₀ f₂ := by
  change P.testProb (P.stateAt ψ₀ h₁.history) (f₁.1 ++ f₂.1) = _
  rw [P.testProb_append]
  have hst : P.updateSeq (P.stateAt ψ₀ h₁.history) f₁.1 = P.stateAt ψ₀ h₂.history := by
    rw [FinitePSR.stateAt, FinitePSR.stateAt, ← P.updateSeq_append, f₁.2]
  rw [hst]; rfl

/-- The unit interval `[0, 1]` with ordinary multiplication as a symmetric monoidal poset. -/
def unitIntervalSymMonPoset :
    CategoryTheory.PosetEnriched.SymMonPoset unitInterval where
  tensor a b := ⟨a.1 * b.1, unitInterval.mul_mem a.2 b.2⟩
  unit := 1
  tensor_mono {_ _ _ _} hx hy := mul_le_mul hx hy (unitInterval.nonneg _) (unitInterval.nonneg _)
  tensor_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1).symm
  unit_tensor a := Subtype.ext (one_mul a.1)
  tensor_unit a := Subtype.ext (mul_one a.1)
  tensor_comm a b := Subtype.ext (mul_comm a.1 b.1)

/-- The `[0, 1]`-enriched poset category on `PSRTestCat P` relative to initial predictive state
`ψ₀`: hom-values are conditional test probabilities `P(t | h₁)` when `h₁ ++ t = h₂` and `0`
otherwise. -/
def psrTestEnrichedCat (P : FinitePSR.{u}) (ψ₀ : P.State) :
    CategoryTheory.PosetEnriched.PCat.{0, u} unitIntervalSymMonPoset where
  Ob := PSRTestCat P
  hom h₁ h₂ :=
    @dite _ (Nonempty (h₁ ⟶ h₂)) (Classical.propDecidable _)
      (fun hf ↦ ⟨PSRTestCat.condProb ψ₀ hf.some,
        PSRTestCat.condProb_nonneg ψ₀ hf.some, PSRTestCat.condProb_le_one ψ₀ hf.some⟩)
      (fun _ ↦ 0)
  id_le h := by
    have hne : Nonempty (h ⟶ h) := ⟨𝟙 h⟩
    dsimp only [unitIntervalSymMonPoset]
    simp only [hne, ↓reduceDIte]
    have heq : hne.some = 𝟙 h := Subsingleton.elim _ _
    change (1 : ℝ) ≤ PSRTestCat.condProb ψ₀ hne.some
    rw [heq, PSRTestCat.condProb_id]
  comp_le h₁ h₂ h₃ := by
    dsimp only [unitIntervalSymMonPoset]
    by_cases h12 : Nonempty (h₁ ⟶ h₂)
    · by_cases h23 : Nonempty (h₂ ⟶ h₃)
      · have h13 : Nonempty (h₁ ⟶ h₃) := ⟨h12.some ≫ h23.some⟩
        simp only [h12, h23, h13, ↓reduceDIte]
        have heq : h13.some = h12.some ≫ h23.some := Subsingleton.elim _ _
        change PSRTestCat.condProb ψ₀ h12.some * PSRTestCat.condProb ψ₀ h23.some ≤
          PSRTestCat.condProb ψ₀ h13.some
        rw [heq, PSRTestCat.condProb_comp]
      · simp only [h23, ↓reduceDIte]
        change (_ : ℝ) * (0 : ℝ) ≤ _
        rw [mul_zero]
        exact unitInterval.nonneg _
    · simp only [h12, ↓reduceDIte]
      change (0 : ℝ) * (_ : ℝ) ≤ _
      rw [zero_mul]
      exact unitInterval.nonneg _

/-- For any morphism `f : h₁ ⟶ h₂` in `PSRTestCat P`, the `[0, 1]`-enriched hom-value of
`psrTestEnrichedCat P ψ₀` equals the conditional test probability `P(t | h₁)`. -/
theorem psrTestEnrichedCat_hom_eq_condProb {P : FinitePSR.{u}} (ψ₀ : P.State)
    {h₁ h₂ : PSRTestCat P} (f : h₁ ⟶ h₂) :
    ((psrTestEnrichedCat P ψ₀).hom h₁ h₂ : ℝ) = PSRTestCat.condProb ψ₀ f := by
  have hne : Nonempty (h₁ ⟶ h₂) := ⟨f⟩
  dsimp only [psrTestEnrichedCat]
  simp only [hne, ↓reduceDIte]
  exact congrArg (PSRTestCat.condProb ψ₀) (Subsingleton.elim hne.some f)

/-- The Mathlib `EnrichedCategory unitInterval (PSRTestCat P)` structure induced by
`psrTestEnrichedCat P ψ₀`. -/
@[instance_reducible] def psrTestEnrichedCategory (P : FinitePSR.{u}) (ψ₀ : P.State) :
    let _ := unitIntervalSymMonPoset.toMonoidalCategory
    EnrichedCategory unitInterval (PSRTestCat P) :=
  (psrTestEnrichedCat P ψ₀).toEnrichedCategory

/-- A predictive `(n, i)`-horn in the UDM category of small PSRs. -/
abbrev PredictiveHorn (n : ℕ) (i : Fin (n + 1)) : Type := (Λ[n, i] : SSet.{0}) ⟶ nerve SmallPSR

/-- A predictive `(n, i)`-horn in the test-extension category `PSRTestCat P`. -/
abbrev PSRTestHorn (P : FinitePSR.{u}) (n : ℕ) (i : Fin (n + 1)) : Type u :=
  (Λ[n, i] : SSet.{u}) ⟶ nerve (PSRTestCat P)

/-- The nerve of the UDM category of small PSRs. -/
abbrev psrNerve : SSet.{0} := nerve SmallPSR

/-- The nerve of the test-extension category `PSRTestCat P`. -/
abbrev psrTestNerve (P : FinitePSR.{u}) : SSet.{u} := nerve (PSRTestCat P)

/-- Face family defining the inner `2`-horn `Λ[2, 1]` from two composable arrows `f₀₁`, `f₁₂`. -/
def innerHorn21Faces {C : Type u} [Category.{u} C] {x₀ x₁ x₂ : C}
    (f₀₁ : x₀ ⟶ x₁) (f₁₂ : x₁ ⟶ x₂) (j : Fin 3) (hj : j ≠ 1) : (Δ[1] : SSet.{u}) ⟶ nerve C :=
  if hj0 : j = 0 then SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f₁₂)
  else if hj2 : j = 2 then SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f₀₁)
  else False.elim (by fin_cases j <;> simp_all)

/-- Compatibility of `innerHorn21Faces` on the shared `x₁` vertex for `Λ[2, 1]`. -/
lemma innerHorn21_compatible {C : Type u} [Category.{u} C] {x₀ x₁ x₂ : C}
    (f₀₁ : x₀ ⟶ x₁) (f₁₂ : x₁ ⟶ x₂) : SSet.horn.IsCompatible (innerHorn21Faces f₀₁ f₁₂) := by
  rw [SSet.horn.isCompatible_iff]
  intro j k hj hk hjk
  obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 2 := by revert j k hj hk hjk; decide
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
  exact ComposableArrows.ext₀ rfl

/-- Predictive inner `2`-horn `Λ[2, 1]` constructed from two composable tests `t₀₁` and `t₁₂`
at history `h₀` in `PSRTestCat P`. -/
def psrTestInnerHorn {P : FinitePSR.{u}} (h₀ t₀₁ t₁₂ : List (P.Action × P.Obs)) :
    PSRTestHorn P 2 1 :=
  (innerHorn21_compatible (C := PSRTestCat P)
    (⟨t₀₁, rfl⟩ : (⟨h₀⟩ : PSRTestCat P) ⟶ ⟨h₀ ++ t₀₁⟩)
    (⟨t₁₂, rfl⟩ : (⟨h₀ ++ t₀₁⟩ : PSRTestCat P) ⟶ ⟨h₀ ++ t₀₁ ++ t₁₂⟩)).desc

/-- Unique inner horn `Λ[2, 1]` filling for composable tests `t₀₁` and `t₁₂`, producing the
concatenated test `t₀₁ ++ t₁₂` on the missing face `d₁`. -/
theorem psrTestInnerHorn_existsUnique_fill {P : FinitePSR.{u}}
    (h₀ t₀₁ t₁₂ : List (P.Action × P.Obs)) :
    ∃! σ : (Δ[2] : SSet.{u}) ⟶ psrTestNerve P,
      Λ[2, 1].ι ≫ σ = psrTestInnerHorn h₀ t₀₁ t₁₂ ∧
      SSet.stdSimplex.δ 1 ≫ σ =
        SSet.yonedaEquiv.symm (ComposableArrows.mk₁
          (⟨t₀₁ ++ t₁₂, (List.append_assoc h₀ t₀₁ t₁₂).symm⟩ :
            (⟨h₀⟩ : PSRTestCat P) ⟶ ⟨h₀ ++ t₀₁ ++ t₁₂⟩)) := by
  let x₀ : PSRTestCat P := ⟨h₀⟩; let x₁ : PSRTestCat P := ⟨h₀ ++ t₀₁⟩
  let x₂ : PSRTestCat P := ⟨h₀ ++ t₀₁ ++ t₁₂⟩
  let f₀₁ : x₀ ⟶ x₁ := ⟨t₀₁, rfl⟩; let f₁₂ : x₁ ⟶ x₂ := ⟨t₁₂, rfl⟩
  let σ₀ : Δ[2] ⟶ nerve (PSRTestCat P) := SSet.yonedaEquiv.symm (ComposableArrows.mk₂ f₀₁ f₁₂)
  have hσ : SSet.yonedaEquiv σ₀ = ComposableArrows.mk₂ f₀₁ f₁₂ :=
    SSet.yonedaEquiv.apply_symm_apply _
  have hcomp : Λ[2, 1].ι ≫ σ₀ = psrTestInnerHorn h₀ t₀₁ t₁₂ := by
    apply SSet.horn.hom_ext'; intro j hj
    rw [SSet.horn.ι_ι_assoc]; dsimp [psrTestInnerHorn]; rw [SSet.horn.IsCompatible.ι_desc]
    apply SSet.yonedaEquiv.injective
    have hL : SSet.yonedaEquiv (SSet.stdSimplex.δ j ≫ σ₀) =
        (nerve (PSRTestCat P)).δ j (ComposableArrows.mk₂ f₀₁ f₁₂) :=
      (SSet.stdSimplex.yonedaEquiv_δ_comp σ₀ j).trans (congrArg _ hσ)
    fin_cases j
    · refine hL.trans ((CategoryTheory.nerve.δ₀_mk₂_eq f₀₁ f₁₂).trans ?_)
      symm; simpa [innerHorn21Faces] using
        (SSet.yonedaEquiv (X := nerve (PSRTestCat P))).apply_symm_apply (ComposableArrows.mk₁ f₁₂)
    · exact absurd rfl hj
    · refine hL.trans ((CategoryTheory.nerve.δ₂_mk₂_eq f₀₁ f₁₂).trans ?_)
      symm; simpa [innerHorn21Faces] using
        (SSet.yonedaEquiv (X := nerve (PSRTestCat P))).apply_symm_apply (ComposableArrows.mk₁ f₀₁)
  have hd1 : SSet.stdSimplex.δ 1 ≫ σ₀ = SSet.yonedaEquiv.symm (ComposableArrows.mk₁
      (⟨t₀₁ ++ t₁₂, (List.append_assoc h₀ t₀₁ t₁₂).symm⟩ : x₀ ⟶ x₂)) := by
    apply SSet.yonedaEquiv.injective
    have h1 : SSet.yonedaEquiv (SSet.stdSimplex.δ 1 ≫ σ₀) = ComposableArrows.mk₁ (f₀₁ ≫ f₁₂) :=
      (SSet.stdSimplex.yonedaEquiv_δ_comp σ₀ 1).trans
        ((congrArg _ hσ).trans (CategoryTheory.nerve.δ₁_mk₂_eq f₀₁ f₁₂))
    have h2 : SSet.yonedaEquiv ((SSet.yonedaEquiv (X := nerve (PSRTestCat P))).symm
        (ComposableArrows.mk₁
          (⟨t₀₁ ++ t₁₂, (List.append_assoc h₀ t₀₁ t₁₂).symm⟩ : x₀ ⟶ x₂))) =
        ComposableArrows.mk₁ (f₀₁ ≫ f₁₂) :=
      ((SSet.yonedaEquiv (X := nerve (PSRTestCat P))).apply_symm_apply _).trans (by congr 1)
    exact h1.trans h2.symm
  refine ⟨σ₀, ⟨hcomp, hd1⟩, fun τ ⟨hτ, _⟩ ↦ ?_⟩
  exact SSet.IsStrictSegal.hom_ext_of_innerHorn (X := psrTestNerve P)
    (Fin.lt_def.mpr (by decide)) (Fin.lt_def.mpr (by decide)) (hτ.trans hcomp.symm)

/-- Predictive inner `2`-horn `Λ[2, 1]` constructed from composable PSR homomorphisms `f₀₁, f₁₂`. -/
def psrInnerHorn {P₀ P₁ P₂ : SmallPSR} (f₀₁ : P₀ ⟶ P₁) (f₁₂ : P₁ ⟶ P₂) : PredictiveHorn 2 1 :=
  (innerHorn21_compatible (C := SmallPSR) f₀₁ f₁₂).desc

/-- Unique inner horn `Λ[2, 1]` filling for composable PSR homomorphisms, producing `f₀₁ ≫ f₁₂`. -/
theorem psrInnerHorn_existsUnique_fill {P₀ P₁ P₂ : SmallPSR}
    (f₀₁ : P₀ ⟶ P₁) (f₁₂ : P₁ ⟶ P₂) :
    ∃! σ : (Δ[2] : SSet.{0}) ⟶ psrNerve,
      Λ[2, 1].ι ≫ σ = psrInnerHorn f₀₁ f₁₂ ∧
      SSet.stdSimplex.δ 1 ≫ σ = SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (f₀₁ ≫ f₁₂)) := by
  let σ₀ : Δ[2] ⟶ nerve SmallPSR := SSet.yonedaEquiv.symm (ComposableArrows.mk₂ f₀₁ f₁₂)
  have hσ : SSet.yonedaEquiv σ₀ = ComposableArrows.mk₂ f₀₁ f₁₂ :=
    SSet.yonedaEquiv.apply_symm_apply _
  have hcomp : Λ[2, 1].ι ≫ σ₀ = psrInnerHorn f₀₁ f₁₂ := by
    apply SSet.horn.hom_ext'; intro j hj
    rw [SSet.horn.ι_ι_assoc]; dsimp [psrInnerHorn]; rw [SSet.horn.IsCompatible.ι_desc]
    apply SSet.yonedaEquiv.injective
    have hL : SSet.yonedaEquiv (SSet.stdSimplex.δ j ≫ σ₀) =
        (nerve SmallPSR).δ j (ComposableArrows.mk₂ f₀₁ f₁₂) :=
      (SSet.stdSimplex.yonedaEquiv_δ_comp σ₀ j).trans (congrArg _ hσ)
    fin_cases j
    · refine hL.trans ((CategoryTheory.nerve.δ₀_mk₂_eq f₀₁ f₁₂).trans ?_)
      symm; simpa [innerHorn21Faces] using
        (SSet.yonedaEquiv (X := nerve SmallPSR)).apply_symm_apply (ComposableArrows.mk₁ f₁₂)
    · exact absurd rfl hj
    · refine hL.trans ((CategoryTheory.nerve.δ₂_mk₂_eq f₀₁ f₁₂).trans ?_)
      symm; simpa [innerHorn21Faces] using
        (SSet.yonedaEquiv (X := nerve SmallPSR)).apply_symm_apply (ComposableArrows.mk₁ f₀₁)
  have hd1 : SSet.stdSimplex.δ 1 ≫ σ₀ =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (f₀₁ ≫ f₁₂)) := by
    apply SSet.yonedaEquiv.injective
    have h1 : SSet.yonedaEquiv (SSet.stdSimplex.δ 1 ≫ σ₀) = ComposableArrows.mk₁ (f₀₁ ≫ f₁₂) :=
      (SSet.stdSimplex.yonedaEquiv_δ_comp σ₀ 1).trans
        ((congrArg _ hσ).trans (CategoryTheory.nerve.δ₁_mk₂_eq f₀₁ f₁₂))
    have h2 : SSet.yonedaEquiv ((SSet.yonedaEquiv (X := nerve SmallPSR)).symm
        (ComposableArrows.mk₁ (f₀₁ ≫ f₁₂))) = ComposableArrows.mk₁ (f₀₁ ≫ f₁₂) :=
      (SSet.yonedaEquiv (X := nerve SmallPSR)).apply_symm_apply _
    exact h1.trans h2.symm
  refine ⟨σ₀, ⟨hcomp, hd1⟩, fun τ ⟨hτ, _⟩ ↦ ?_⟩
  exact SSet.IsStrictSegal.hom_ext_of_innerHorn (X := psrNerve)
    (Fin.lt_def.mpr (by decide)) (Fin.lt_def.mpr (by decide)) (hτ.trans hcomp.symm)

/-- Face family defining the outer `2`-horn `Λ[2, 0]` from a span `f₀₁ : x₀ ⟶ x₁`,
`f₀₂ : x₀ ⟶ x₂`. -/
def outerHorn20Faces {C : Type u} [Category.{u} C] {x₀ x₁ x₂ : C}
    (f₀₁ : x₀ ⟶ x₁) (f₀₂ : x₀ ⟶ x₂) (j : Fin 3) (hj : j ≠ 0) : (Δ[1] : SSet.{u}) ⟶ nerve C :=
  if hj1 : j = 1 then SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f₀₂)
  else if hj2 : j = 2 then SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f₀₁)
  else False.elim (by fin_cases j <;> simp_all)

/-- Compatibility of `outerHorn20Faces` on the shared `x₀` vertex for `Λ[2, 0]`. -/
lemma outerHorn20_compatible {C : Type u} [Category.{u} C] {x₀ x₁ x₂ : C}
    (f₀₁ : x₀ ⟶ x₁) (f₀₂ : x₀ ⟶ x₂) : SSet.horn.IsCompatible (outerHorn20Faces f₀₁ f₀₂) := by
  rw [SSet.horn.isCompatible_iff]
  intro j k hj hk hjk
  obtain ⟨rfl, rfl⟩ : j = 1 ∧ k = 2 := by revert j k hj hk hjk; decide
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
  exact ComposableArrows.ext₀ rfl

/-- Predictive outer `2`-horn `Λ[2, 0]` constructed from two divergent tests `t₀₁` and `t₀₂`
starting from history `h₀` in `PSRTestCat P`. -/
def psrTestOuterHorn {P : FinitePSR.{u}} (h₀ t₀₁ t₀₂ : List (P.Action × P.Obs)) :
    PSRTestHorn P 2 0 :=
  (outerHorn20_compatible (C := PSRTestCat P)
    (⟨t₀₁, rfl⟩ : (⟨h₀⟩ : PSRTestCat P) ⟶ ⟨h₀ ++ t₀₁⟩)
    (⟨t₀₂, rfl⟩ : (⟨h₀⟩ : PSRTestCat P) ⟶ ⟨h₀ ++ t₀₂⟩)).desc

/-- If `t₀₁` is not a prefix of `t₀₂`, then the outer horn `psrTestOuterHorn h₀ t₀₁ t₀₂` in
`psrTestNerve P` admits no `2`-simplex filler. -/
theorem psrTestOuterHorn_not_exists_fill {P : FinitePSR.{u}}
    {h₀ t₀₁ t₀₂ : List (P.Action × P.Obs)} (hnp : ¬ t₀₁ <+: t₀₂) :
    ¬ ∃ σ : (Δ[2] : SSet.{u}) ⟶ psrTestNerve P, Λ[2, 0].ι ≫ σ = psrTestOuterHorn h₀ t₀₁ t₀₂ := by
  rintro ⟨σ, hσ⟩
  let x₀ : PSRTestCat P := ⟨h₀⟩; let x₁ : PSRTestCat P := ⟨h₀ ++ t₀₁⟩
  let x₂ : PSRTestCat P := ⟨h₀ ++ t₀₂⟩
  let f₀₁ : x₀ ⟶ x₁ := ⟨t₀₁, rfl⟩; let f₀₂ : x₀ ⟶ x₂ := ⟨t₀₂, rfl⟩
  let α : ComposableArrows (PSRTestCat P) 2 := SSet.yonedaEquiv σ
  have hface : ∀ (j : Fin 3) (hj : j ≠ 0),
      (nerve (PSRTestCat P)).δ j α = SSet.yonedaEquiv (outerHorn20Faces f₀₁ f₀₂ j hj) := by
    intro j hj
    have hcomp : SSet.stdSimplex.δ j ≫ σ = outerHorn20Faces f₀₁ f₀₂ j hj := by
      have h1 := congrArg (SSet.horn.ι 0 j hj ≫ ·) hσ
      rw [SSet.horn.ι_ι_assoc] at h1
      simpa [psrTestOuterHorn, SSet.horn.IsCompatible.ι_desc] using h1
    exact (SSet.stdSimplex.yonedaEquiv_δ_comp σ j).symm.trans (congrArg SSet.yonedaEquiv hcomp)
  have hd2 : (nerve (PSRTestCat P)).δ 2 α = ComposableArrows.mk₁ f₀₁ :=
    (hface 2 (by decide)).trans <| by
      simpa [outerHorn20Faces] using
        (SSet.yonedaEquiv (X := nerve (PSRTestCat P))).apply_symm_apply (ComposableArrows.mk₁ f₀₁)
  have hd1 : (nerve (PSRTestCat P)).δ 1 α = ComposableArrows.mk₁ f₀₂ :=
    (hface 1 (by decide)).trans <| by
      simpa [outerHorn20Faces] using
        (SSet.yonedaEquiv (X := nerve (PSRTestCat P))).apply_symm_apply (ComposableArrows.mk₁ f₀₂)
  have h1 : α.obj 1 = x₁ := congrArg (fun g : ComposableArrows (PSRTestCat P) 1 ↦ g.obj 1) hd2
  have h2 : α.obj 2 = x₂ := congrArg (fun g : ComposableArrows (PSRTestCat P) 1 ↦ g.obj 1) hd1
  let f : x₁ ⟶ x₂ := eqToHom h1.symm ≫ α.map' 1 2 ≫ eqToHom h2
  have hpre : t₀₁ ++ f.1 = t₀₂ := by
    have hcat : h₀ ++ (t₀₁ ++ f.1) = h₀ ++ t₀₂ := by rw [← List.append_assoc]; exact f.2
    exact List.append_cancel_left hcat
  exact hnp ⟨f.1, hpre⟩

/-- Explicit unfillable outer `Λ[2, 0]` horn in `psrTestNerve examplePSR3.toFinitePSR` built from
the divergent one-step tests `[(0, 0)]` and `[(0, 1)]` at the empty history `[]`. -/
theorem psrTestOuterHorn_examplePSR3_not_exists_fill :
    ¬ ∃ σ : (Δ[2] : SSet.{0}) ⟶ psrTestNerve examplePSR3.toFinitePSR,
      Λ[2, 0].ι ≫ σ =
        psrTestOuterHorn (P := examplePSR3.toFinitePSR) []
          [((0 : Fin 2), (0 : Fin 2))] [((0 : Fin 2), (1 : Fin 2))] :=
  psrTestOuterHorn_not_exists_fill (by decide)

/-- The test-extension nerve `psrTestNerve examplePSR3.toFinitePSR` is a quasicategory that is not
a Kan complex, since outer `Λ[2, 0]` horns of divergent tests do not admit fillers. -/
theorem not_kanComplex_psrTestNerve_examplePSR3 :
    ¬ SSet.KanComplex (psrTestNerve examplePSR3.toFinitePSR) := by
  intro hKan
  have ⟨σ, hσ⟩ := SSet.KanComplex.hornFilling (S := psrTestNerve examplePSR3.toFinitePSR)
    (n := 1) (i := 0) (psrTestOuterHorn (P := examplePSR3.toFinitePSR) []
      [((0 : Fin 2), (0 : Fin 2))] [((0 : Fin 2), (1 : Fin 2))])
  exact psrTestOuterHorn_examplePSR3_not_exists_fill ⟨σ, hσ.symm⟩

/-- **Universal PSR Theorem** (`Cat` form): the nerve functor yields a bijection between
functors out of the UDM PSR category `SmallPSR` and morphisms of simplicial sets out of
`psrNerve`. -/
def universal_psr_theorem (D : Cat.{0, 0}) :
    (Cat.of SmallPSR ⟶ D) ≃ (psrNerve ⟶ nerveFunctor.obj D) :=
  nerveFunctor.fullyfaithful.homEquiv

/-- Bijectivity of `universal_psr_theorem`. -/
lemma universal_psr_theorem_bijective (D : Cat.{0, 0}) :
    Function.Bijective (universal_psr_theorem D) := (universal_psr_theorem D).bijective

/-- Evaluation of `universal_psr_theorem` recovers `nerveFunctor.map`. -/
@[simp, grind =] lemma universal_psr_theorem_apply (D : Cat.{0, 0}) (F : Cat.of SmallPSR ⟶ D) :
    universal_psr_theorem D F = nerveFunctor.map F := rfl

/-- **Universal PSR Theorem** for test-extension categories: functors `PSRTestCat P ⥤ PSRTestCat Q`
correspond bijectively to simplicial morphisms `psrTestNerve P ⟶ psrTestNerve Q`. -/
def universal_psr_test_theorem (P Q : FinitePSR.{u}) :
    (Cat.of (PSRTestCat P) ⟶ Cat.of (PSRTestCat Q)) ≃ (psrTestNerve P ⟶ psrTestNerve Q) :=
  nerveFunctor.fullyfaithful.homEquiv

/-- Bijectivity of `universal_psr_test_theorem`. -/
lemma universal_psr_test_theorem_bijective (P Q : FinitePSR.{u}) :
    Function.Bijective (universal_psr_test_theorem P Q) :=
  (universal_psr_test_theorem P Q).bijective

/-- Functor-level Universal PSR equivalence `(SmallPSR ⥤ D) ≃ (psrNerve ⟶ nerve D)`. -/
def universal_psr_functor_equiv (D : Type) [SmallCategory D] :
    (SmallPSR ⥤ D) ≃ (psrNerve ⟶ nerve D) :=
  (Functor.equivCatHom SmallPSR D).trans (universal_psr_theorem (Cat.of D))

/-- The nerve `psrNerve` of the UDM category of small PSRs is a quasicategory. -/
instance instQuasicategoryPsrNerve : SSet.Quasicategory psrNerve :=
  CategoryTheory.Nerve.quasicategory

/-- The nerve `psrTestNerve P` of the test-extension category of a finite PSR is a quasicategory. -/
instance instQuasicategoryPsrTestNerve (P : FinitePSR.{u}) :
    SSet.Quasicategory (psrTestNerve P) := CategoryTheory.Nerve.quasicategory

/-- **PSRs form a quasicategory**: `psrNerve` satisfies the inner horn-filling condition. -/
theorem psr_nerve_quasicategory : SSet.Quasicategory psrNerve := instQuasicategoryPsrNerve

/-- The nerve `psrTestNerve P` of the test-extension category of `P` is a quasicategory. -/
theorem psr_test_nerve_quasicategory (P : FinitePSR.{u}) :
    SSet.Quasicategory (psrTestNerve P) := instQuasicategoryPsrTestNerve P

/-- Every inner horn in `psrNerve` admits a unique extension to a simplex. -/
theorem psr_nerve_existsUnique_innerHorn {n : ℕ} (i : Fin (n + 1)) (h0 : 0 < i)
    (hl : i < Fin.last n) (σ₀ : PredictiveHorn n i) :
    ∃! σ : (Δ[n] : SSet.{0}) ⟶ psrNerve, Λ[n, i].ι ≫ σ = σ₀ :=
  (SSet.isStrictSegal_iff_existsUnique_innerHorn psrNerve).1 inferInstance i h0 hl σ₀

/-- Every inner horn in `psrTestNerve P` admits a unique extension to a simplex. -/
theorem psr_test_nerve_existsUnique_innerHorn (P : FinitePSR.{u}) {n : ℕ} (i : Fin (n + 1))
    (h0 : 0 < i) (hl : i < Fin.last n) (σ₀ : PSRTestHorn P n i) :
    ∃! σ : (Δ[n] : SSet.{u}) ⟶ psrTestNerve P, Λ[n, i].ι ≫ σ = σ₀ :=
  (SSet.isStrictSegal_iff_existsUnique_innerHorn (psrTestNerve P)).1 inferInstance i h0 hl σ₀

/-- The classifying space `|N_\bullet(\mathcal{C}_{\mathrm{PSR}})|` of the UDM PSR category. -/
abbrev psrClassifyingSpace : TopCat.{0} := |psrNerve|

/-- The classifying space `|N_\bullet(\mathcal{C}_{\mathrm{test}}(P))|` of the test-extension
category of `P`. -/
abbrev psrTestClassifyingSpace (P : FinitePSR.{u}) : TopCat.{u} := |psrTestNerve P|

end PSRHornsAndNerve

/-! ### 3. Singular Homology of a PSR -/

@[expose] public section PSRSingularHomology

/-- The standard topological `n`-simplex `|\Delta_n|` with coordinates `0 ≤ t_i` and
`\sum t_i = 1`. -/
abbrev psrTopologicalSimplex (n : ℕ) : TopCat.{u} := SimplexCategory.toTop.obj ⦋n⦌

/-- A singular `n`-simplex in a topological space `X` (such as `psrClassifyingSpace`). -/
abbrev psrSingularSimplex (X : TopCat.{u}) (n : ℕ) : Type u := psrTopologicalSimplex.{u} n ⟶ X

/-- The `i`-th face operator `d_i` on singular `(n + 1)`-simplices of `X`, precomposing with
the standard `i`-th coface embedding `(t_0, ..., t_{n-1}) ↦ (t_0, ..., 0, ..., t_{n-1})`. -/
def psrSingularFace {X : TopCat.{u}} {n : ℕ} (i : Fin (n + 2))
    (σ : psrSingularSimplex X (n + 1)) : psrSingularSimplex X n :=
  SimplexCategory.toTop.map (SimplexCategory.δ i) ≫ σ

/-- Coordinate formula for `psrSingularFace`: evaluating `d_i σ` at barycentric coordinates `t`
inserts `0` at index `i` via `StdSimplex.map i.succAbove`. -/
theorem psrSingularFace_apply {X : TopCat.{u}} {n : ℕ} (i : Fin (n + 2))
    (σ : psrSingularSimplex X (n + 1)) (t : StdSimplex ℝ (Fin (n + 1))) :
    psrSingularFace i σ (ULift.up t) = σ (ULift.up (StdSimplex.map i.succAbove t)) := rfl

/-- The singular chain complex of a topological space `X` with `R`-module coefficients. -/
abbrev psrSingularChainComplex (R : Type) [Ring R] (X : TopCat.{u}) :
    ChainComplex (ModuleCat.{u} R) ℕ :=
  ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} R)).obj
    (ModuleCat.of R (ULift.{u} R))).obj X

/-- The `k`-th singular homology module `H_k(X; R)` of a topological space `X`. -/
abbrev psrSingularHomology (R : Type) [Ring R] (X : TopCat.{u}) (k : ℕ) : ModuleCat.{u} R :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) k).obj
    (ModuleCat.of R (ULift.{u} R))).obj X

/-- Integral singular homology `H_k(|N_\bullet(\mathcal{C}_{\mathrm{PSR}})|; \mathbb{Z})`
of the PSR classifying space. -/
abbrev psrClassifyingSpaceHomologyInt (k : ℕ) : ModuleCat.{0} ℤ :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
    (ModuleCat.of ℤ ℤ)).obj psrClassifyingSpace

/-- Real singular homology `H_k(|N_\bullet(\mathcal{C}_{\mathrm{PSR}})|; \mathbb{R})`
of the PSR classifying space. -/
abbrev psrClassifyingSpaceHomologyReal (k : ℕ) : ModuleCat.{0} ℝ :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj
    (ModuleCat.of ℝ ℝ)).obj psrClassifyingSpace

/-- Alternating-sum boundary formula `\partial(\sigma) = \sum_i (-1)^i d_i \sigma` on the
singular chain complex generators of `X`. -/
theorem psrSingularChainComplex_differential (R : Type) [Ring R] (X : TopCat.{u})
    {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ (psrSingularChainComplex R X).d (n + 1) n =
      ∑ i : Fin (n + 2),
        (-1 : ℤ) ^ i.val • (TopCat.toSSet.obj X).ιChainComplex ((TopCat.toSSet.obj X).δ i σ) :=
  SSet.ιChainComplex_d (TopCat.toSSet.obj X) (ModuleCat.of R (ULift.{u} R)) σ

private def initialProdFunctor {C : Type u} [Category.{u} C] {x₀ : C} (hx₀ : IsInitial x₀) :
    C × Fin 2 ⥤ C where
  obj p := match p.2 with
    | 0 => x₀
    | 1 => p.1
  map {p q} f := match p, q, f with
    | (_, 0), (_, 0), _ => 𝟙 x₀
    | (_, 0), (y, 1), _ => hx₀.to y
    | (_, 1), (_, 1), (f₁, _) => f₁
    | (_, 1), (_, 0), (_, h) => False.elim (Nat.not_succ_le_zero 0 (leOfHom h))
  map_id p := by rcases p with ⟨_, i⟩; fin_cases i <;> rfl
  map_comp {p q r} f g := by
    rcases p with ⟨_, i⟩; rcases q with ⟨_, j⟩; rcases r with ⟨_, k⟩
    rcases f with ⟨f₁, f₂⟩; rcases g with ⟨g₁, g₂⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first
      | exact (Category.id_comp _).symm
      | exact hx₀.hom_ext _ _
      | exact False.elim (Nat.not_succ_le_zero 0 (leOfHom f₂))
      | exact False.elim (Nat.not_succ_le_zero 0 (leOfHom g₂))
      | rfl

private lemma eq_eqToHom_comp_comp_eqToHom {E : Type u} [Category.{u} E] {X Y : E}
    {f g : X ⟶ Y} {hX : X = X} {hY : Y = Y} (h : f = g) :
    f = eqToHom hX ≫ g ≫ eqToHom hY := by simp [h]

private lemma initialProdFunctor_obj_zero {C : Type u} [Category.{u} C] {x₀ : C}
    (hx₀ : IsInitial x₀) (p : C × Fin 2) (hp : p.2 = 0) :
    (initialProdFunctor hx₀).obj p = x₀ := by rcases p with ⟨_, k⟩; cases hp; rfl

private lemma initialProdFunctor_obj_one {C : Type u} [Category.{u} C] {x₀ : C}
    (hx₀ : IsInitial x₀) (p : C × Fin 2) (hp : p.2 = 1) :
    (initialProdFunctor hx₀).obj p = p.1 := by rcases p with ⟨_, k⟩; cases hp; rfl

private lemma initialProdFunctor_map_zero {C : Type u} [Category.{u} C] {x₀ : C}
    (hx₀ : IsInitial x₀) {p q : C × Fin 2} (f : p ⟶ q) (hp : p.2 = 0) (hq : q.2 = 0) :
    (initialProdFunctor hx₀).map f =
      eqToHom (initialProdFunctor_obj_zero hx₀ p hp) ≫ 𝟙 x₀ ≫
        eqToHom (initialProdFunctor_obj_zero hx₀ q hq).symm := by
  rcases p with ⟨x, a⟩; rcases q with ⟨y, b⟩; rcases f with ⟨f₁, f₂⟩
  obtain rfl : a = 0 := hp; obtain rfl : b = 0 := hq
  change 𝟙 x₀ = eqToHom (rfl : x₀ = x₀) ≫ 𝟙 x₀ ≫ eqToHom (rfl : x₀ = x₀); simp

private lemma initialProdFunctor_map_one {C : Type u} [Category.{u} C] {x₀ : C}
    (hx₀ : IsInitial x₀) {p q : C × Fin 2} (f : p ⟶ q) (hp : p.2 = 1) (hq : q.2 = 1) :
    (initialProdFunctor hx₀).map f =
      eqToHom (initialProdFunctor_obj_one hx₀ p hp) ≫ f.1 ≫
        eqToHom (initialProdFunctor_obj_one hx₀ q hq).symm := by
  rcases p with ⟨x, a⟩; rcases q with ⟨y, b⟩; rcases f with ⟨f₁, f₂⟩
  obtain rfl : a = 1 := hp; obtain rfl : b = 1 := hq
  change f₁ = eqToHom (rfl : x = x) ≫ f₁ ≫ eqToHom (rfl : y = y); simp

private def initialContraction {C : Type u} [Category.{u} C] {x₀ : C} (hx₀ : IsInitial x₀) :
    SSet.Homotopy (SSet.const (ComposableArrows.mk₀ x₀ : (nerve C) _⦋0⦌)) (𝟙 (nerve C)) :=
  SSet.Homotopy.mk'
    { app := fun _ ↦ ↾fun p ↦
        p.1.prod' (SSet.stdSimplex.asOrderHom p.2).monotone.functor ⋙ initialProdFunctor hx₀
      naturality := fun _ _ _ ↦ by
        ext _
        exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
          eq_eqToHom_comp_comp_eqToHom rfl }
    (by
      ext ⟨Δ⟩ σ
      induction Δ using SimplexCategory.rec with | _ m
      change ((SSet.ι₀.app (op ⦋m⦌) σ).1.prod'
          (SSet.stdSimplex.asOrderHom (SSet.ι₀.app (op ⦋m⦌) σ).2).monotone.functor ⋙
        initialProdFunctor hx₀) = _
      refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun i j hij ↦ ?_)
      · dsimp [Functor.prod']
        exact (initialProdFunctor_obj_zero hx₀ _ (SSet.ι₀_app_snd_apply σ k)).trans rfl
      · dsimp [Functor.prod']
        change _ = eqToHom _ ≫ 𝟙 x₀ ≫ eqToHom _
        exact initialProdFunctor_map_zero hx₀ _
          (SSet.ι₀_app_snd_apply σ i) (SSet.ι₀_app_snd_apply σ j))
    (by
      ext ⟨Δ⟩ σ
      induction Δ using SimplexCategory.rec with | _ m
      change ((SSet.ι₁.app (op ⦋m⦌) σ).1.prod'
          (SSet.stdSimplex.asOrderHom (SSet.ι₁.app (op ⦋m⦌) σ).2).monotone.functor ⋙
        initialProdFunctor hx₀) = σ
      refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun i j hij ↦ ?_)
      · dsimp [Functor.prod']
        exact (initialProdFunctor_obj_one hx₀ _ (SSet.ι₁_app_snd_apply σ k)).trans rfl
      · dsimp [Functor.prod']
        simpa [SSet.ι₁_app_fst] using initialProdFunctor_map_one hx₀ _
          (SSet.ι₁_app_snd_apply σ i) (SSet.ι₁_app_snd_apply σ j))

/-- The nerve of the test-extension category `PSRTestCat P` is weakly contractible because `[]` is
initial. -/
instance instIsWeaklyContractiblePsrTestNerve (P : FinitePSR.{u}) :
    SSet.IsWeaklyContractible (psrTestNerve P) :=
  SSet.IsWeaklyContractible.of_homotopy (initialContraction (PSRTestCat.isInitialEmpty P))

/-- The classifying space `|N_\bullet(\mathcal{C}_{\mathrm{test}}(P))|` is contractible. -/
theorem contractibleSpace_psrTestClassifyingSpace (P : FinitePSR.{u}) :
    ContractibleSpace (psrTestClassifyingSpace P) :=
  (SSet.homotopyEquivOfIsWeakHomotopyEquivalence
    (SSet.stdSimplex.isTerminalObj₀.from (psrTestNerve P))).contractibleSpace

/-- All positive-degree singular homology modules of `|N_\bullet(\mathcal{C}_{\mathrm{test}}(P))|`
over any coefficient ring `R` vanish: `H_k(|N_\bullet(\mathcal{C}_{\mathrm{test}}(P))|; R) ≅ 0`
for `k > 0`. -/
theorem isZero_psrTest_singularHomology (R : Type) [Ring R] (P : FinitePSR.{u})
    {k : ℕ} (hk : 0 < k) : IsZero (psrSingularHomology R (psrTestClassifyingSpace P) k) := by
  have : ContractibleSpace (psrTestClassifyingSpace P) :=
    contractibleSpace_psrTestClassifyingSpace P
  exact TopPair.HomologyPretheory.isZero_H_of_contractibleSpace
    (TopPair.singularHomologyPretheory.{u} (ModuleCat.of R (ULift.{u} R)))
    (psrTestClassifyingSpace P) hk.ne'

/-- Positive-degree integral singular homology of `|N_\bullet(\mathcal{C}_{\mathrm{test}}(P))|`
vanishes for `k > 0`. -/
theorem isZero_psrTest_singularHomology_int (P : FinitePSR.{u}) {k : ℕ} (hk : 0 < k) :
    IsZero (psrSingularHomology ℤ (psrTestClassifyingSpace P) k) :=
  isZero_psrTest_singularHomology ℤ P hk

/-- Positive-degree real singular homology of `|N_\bullet(\mathcal{C}_{\mathrm{test}}(P))|`
vanishes for `k > 0`. -/
theorem isZero_psrTest_singularHomology_real (P : FinitePSR.{u}) {k : ℕ} (hk : 0 < k) :
    IsZero (psrSingularHomology ℝ (psrTestClassifyingSpace P) k) :=
  isZero_psrTest_singularHomology ℝ P hk

/-- Degree-zero integral singular homology of `|N_\bullet(\mathcal{C}_{\mathrm{test}}(P))|` is
isomorphic to `ℤ`. -/
def psrTest_singularHomology_zero_iso_int (P : FinitePSR.{0}) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
      (ModuleCat.of ℤ ℤ)).obj (psrTestClassifyingSpace P) ≅ ModuleCat.of ℤ ℤ :=
  have : ContractibleSpace (psrTestClassifyingSpace P) :=
    contractibleSpace_psrTestClassifyingSpace P
  have : PathConnectedSpace (psrTestClassifyingSpace P) := inferInstance
  asIso (TopCat.singularHomology₀ε (psrTestClassifyingSpace P) (ModuleCat.of ℤ ℤ))

/-- The degree-zero integral singular homology of `psrClassifyingSpace` is nontrivial, witnessed by
the concrete linear PSR `examplePSR3`. -/
theorem nontrivial_psrClassifyingSpace_singularHomology_zero_int :
    Nontrivial ↥(psrClassifyingSpaceHomologyInt 0) := by
  let v₀ : (psrNerve : SSet.{0}) _⦋0⦌ := ComposableArrows.mk₀ examplePSR3
  let X : SSet.{0} := TopCat.toSSet.obj psrClassifyingSpace
  let x₀ : X _⦋0⦌ := (sSetTopAdj.unit.app psrNerve).app (op ⦋0⦌) v₀
  let M : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let z : psrClassifyingSpaceHomologyInt 0 :=
    ((X.chainComplex M).liftCycles (X.ιChainComplex x₀) 0 (by simp) (by simp) ≫
      (X.chainComplex M).homologyπ 0) (1 : ℤ)
  refine ⟨z, 0, fun hz ↦ ?_⟩
  have hε := congrArg (TopCat.singularHomology₀ε psrClassifyingSpace M) hz
  have h1 : TopCat.singularHomology₀ε psrClassifyingSpace M z = (1 : ℤ) := by
    change ((X.chainComplex M).liftCycles (X.ιChainComplex x₀) 0 (by simp) (by simp) ≫
      (X.chainComplex M).homologyπ 0 ≫ X.homology₀ε M) (1 : ℤ) = (1 : ℤ)
    rw [SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε]; rfl
  rw [h1, map_zero] at hε; exact one_ne_zero hε

end PSRSingularHomology
end Papers.arxiv_2209_06262

end
