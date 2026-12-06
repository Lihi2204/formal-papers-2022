module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarath Pattathil, Kaiqing Zhang, Asuman
   Ozdaglar, "Symmetric (Optimistic) Natural Policy Gradient for Multi-agent Learning with
   Parameter Convergence", arXiv:2210.12812v1, https://arxiv.org/abs/2210.12812v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12812.MarkovGamesFAHetNash

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Active-State Function-Approximation Algorithm 7 and Q-Contraction

Formalization of Algorithm 7 running inner FA ONPG exclusively on
active states `{s : S | Nonempty (D₁ s) ∨ Nonempty (D₂ s)}` (`Appendix.tex` lines 1536–1611),
the inductive Q-box invariant and contraction (`faHetMGONPG_Q_bound_and_err`), and the state-varying
parameter error decomposition (`faHetMGONPG_param_decomp`) from Pattathil, Zhang, and Ozdaglar,
*Symmetric (Optimistic) Natural Policy Gradient for Multi-agent Learning with Parameter Convergence*
(`arXiv:2210.12812v1`).

## Main declarations

* `faHetActiveCount`, `one_le_faHetActiveCount`, `faHetActiveCount_eq_card`,
  `faHetActiveCount_le_card`, `card_filter_active_le_faHetActiveCount`: active-state count `D`.
* `FAHetMGONPGState`, `faHetMGONPGStep`, `faHetMGONPGIter`, `faHetMGONPGTheta`, `faHetMGONPGNu`:
  Algorithm 7 (`alg:markov_game_func`).
* `faHetMGONPG_Q_bound_and_err`: inductive Q-box invariance and outer-loop contraction.
* `faHetMGONPG_param_decomp`: per-state parameter error decomposition with `1 / τ²` and feature
  left-inverse `F` sensitivity.
-/

public section

open Filter Set Topology MeasureTheory InformationTheory GameTheory
open ProbabilityTheory (IsProbDist isProbDist_iff)
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2210_12812

/-! ### 1. Active-state Algorithm 7 (`alg:markov_game_func`) -/

section ActiveStateAlgorithm

/-- Active-state count `D = max 1 |{s : S | Nonempty (D₁ s) ∨ Nonempty (D₂ s)}|`
(`Appendix.tex` line 1536). Taking `max 1` keeps iteration denominators positive even when every
state is inactive while coinciding with the exact active-state count whenever any state is active.
-/
@[expose] noncomputable def faHetActiveCount (S : Type*) (D₁ D₂ : S → Type*) : ℕ :=
  max 1 (Nat.card {s : S // Nonempty (D₁ s) ∨ Nonempty (D₂ s)})

/-- Lower bound `1 ≤ faHetActiveCount S D₁ D₂`. -/
theorem one_le_faHetActiveCount (S : Type*) (D₁ D₂ : S → Type*) :
    1 ≤ faHetActiveCount S D₁ D₂ :=
  le_max_left _ _

/-- Exact equality `faHetActiveCount S D₁ D₂ = Nat.card {s // Nonempty (D₁ s) ∨ Nonempty (D₂ s)}`
whenever at least one active state exists. -/
theorem faHetActiveCount_eq_card {S : Type*} [Finite S] (D₁ D₂ : S → Type*)
    (hact : ∃ s : S, Nonempty (D₁ s) ∨ Nonempty (D₂ s)) :
    faHetActiveCount S D₁ D₂ = Nat.card {s : S // Nonempty (D₁ s) ∨ Nonempty (D₂ s)} := by
  rcases hact with ⟨s₀, hs₀⟩
  have hpos : 0 < Nat.card {s : S // Nonempty (D₁ s) ∨ Nonempty (D₂ s)} :=
    @Nat.card_pos _ ⟨⟨s₀, hs₀⟩⟩ Subtype.finite
  exact max_eq_right hpos

/-- Upper bound `faHetActiveCount S D₁ D₂ ≤ Fintype.card S` when `S` is nonempty. -/
theorem faHetActiveCount_le_card {S : Type*} [Fintype S] [Nonempty S] (D₁ D₂ : S → Type*) :
    faHetActiveCount S D₁ D₂ ≤ Fintype.card S := by
  classical
  refine max_le Fintype.card_pos ?_
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_le _

/-- Active-filter cardinality upper bound `S_act.card ≤ faHetActiveCount S D₁ D₂`. -/
theorem card_filter_active_le_faHetActiveCount {S : Type*} [Fintype S] (D₁ D₂ : S → Type*)
    [DecidablePred (fun s : S ↦ Nonempty (D₁ s) ∨ Nonempty (D₂ s))] :
    (Finset.univ.filter (fun s : S ↦ Nonempty (D₁ s) ∨ Nonempty (D₂ s))).card ≤
      faHetActiveCount S D₁ D₂ := by
  calc (Finset.univ.filter (fun s : S ↦ Nonempty (D₁ s) ∨ Nonempty (D₂ s))).card
      = Fintype.card {s : S // Nonempty (D₁ s) ∨ Nonempty (D₂ s)} :=
        (Fintype.card_subtype _).symm
    _ = Nat.card {s : S // Nonempty (D₁ s) ∨ Nonempty (D₂ s)} := Nat.card_eq_fintype_card.symm
    _ ≤ faHetActiveCount S D₁ D₂ := le_max_right _ _

/-- Outer-loop state `(Q, θ, ν, V)` of Algorithm 7 (`alg:markov_game_func`, `Appendix.tex` lines
1596–1611) under state-varying active/redundant action decompositions. -/
structure FAHetMGONPGState (S A B : Type*) (D₁ D₂ : S → Type*) where
  /-- Current state-action Q-value matrix table `Q_t : S → Matrix A B ℝ`. -/
  Q : S → Matrix A B ℝ
  /-- Latest inner-loop Player 1 parameters `θ : ∀ s, D₁ s → ℝ`. -/
  θ : ∀ s, D₁ s → ℝ
  /-- Latest inner-loop Player 2 parameters `ν : ∀ s, D₂ s → ℝ`. -/
  ν : ∀ s, D₂ s → ℝ
  /-- Latest inner-loop state-value estimate `V : S → ℝ`. -/
  V : S → ℝ

/-- One outer iteration of Algorithm 7 (`alg:markov_game_func`, `Appendix.tex` lines 1539 and
1596–1611): run `T_inner` steps of Algorithm 2 (`onpgFAIter`) initialized at `(0, 0)` on each
active state `Nonempty (D₁ s) ∨ Nonempty (D₂ s)`, set parameters to `0` on inactive states (where
policies collapse to uniform), evaluate `V' s`, and update `Q' = mgQMat G V'`. -/
@[expose] noncomputable def faHetMGONPGStep {S A B : Type*} {D₁ R₁ D₂ R₂ : S → Type*}
    [Fintype S] [Fintype A] [Fintype B]
    [∀ s, Fintype (D₁ s)] [∀ s, Fintype (R₁ s)] [∀ s, DecidableEq (D₁ s)]
    [∀ s, Fintype (D₂ s)] [∀ s, Fintype (R₂ s)] [∀ s, DecidableEq (D₂ s)]
    (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    (M₁ : ∀ s, Matrix (D₁ s) (D₁ s) ℝ) (M₂ : ∀ s, Matrix (D₂ s) (D₂ s) ℝ)
    (G : ZeroSumMarkovGame S A B) (τ η : ℝ) (T_inner : ℕ)
    (st : FAHetMGONPGState S A B D₁ D₂) : FAHetMGONPGState S A B D₁ D₂ :=
  let θ' : ∀ s, D₁ s → ℝ := fun s ↦
    @ite _ (Nonempty (D₁ s) ∨ Nonempty (D₂ s)) (Classical.propDecidable _)
      (onpgFAIter (R₁ := R₁ s) (R₂ := R₂ s) (M₁ s) (M₂ s)
        (splitMat (e₁ s) (e₂ s) (st.Q s)) η τ 0 0 T_inner).θ 0
  let ν' : ∀ s, D₂ s → ℝ := fun s ↦
    @ite _ (Nonempty (D₁ s) ∨ Nonempty (D₂ s)) (Classical.propDecidable _)
      (onpgFAIter (R₁ := R₁ s) (R₂ := R₂ s) (M₁ s) (M₂ s)
        (splitMat (e₁ s) (e₂ s) (st.Q s)) η τ 0 0 T_inner).ν 0
  let V' : S → ℝ := fun s ↦
    entrRegMatrixPayoff (st.Q s) τ (hetPolicyG e₁ M₁ θ' s) (hetPolicyH e₂ M₂ ν' s)
  ⟨mgQMat G V', θ', ν', V'⟩

/-- Definitional equality for `faHetMGONPGStep`. -/
theorem faHetMGONPGStep_def {S A B : Type*} {D₁ R₁ D₂ R₂ : S → Type*}
    [Fintype S] [Fintype A] [Fintype B]
    [∀ s, Fintype (D₁ s)] [∀ s, Fintype (R₁ s)] [∀ s, DecidableEq (D₁ s)]
    [∀ s, Fintype (D₂ s)] [∀ s, Fintype (R₂ s)] [∀ s, DecidableEq (D₂ s)]
    (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    (M₁ : ∀ s, Matrix (D₁ s) (D₁ s) ℝ) (M₂ : ∀ s, Matrix (D₂ s) (D₂ s) ℝ)
    (G : ZeroSumMarkovGame S A B) (τ η : ℝ) (T_inner : ℕ)
    (st : FAHetMGONPGState S A B D₁ D₂) :
    faHetMGONPGStep e₁ e₂ M₁ M₂ G τ η T_inner st =
      let θ' : ∀ s, D₁ s → ℝ := fun s ↦
        @ite _ (Nonempty (D₁ s) ∨ Nonempty (D₂ s)) (Classical.propDecidable _)
          (onpgFAIter (R₁ := R₁ s) (R₂ := R₂ s) (M₁ s) (M₂ s)
            (splitMat (e₁ s) (e₂ s) (st.Q s)) η τ 0 0 T_inner).θ 0
      let ν' : ∀ s, D₂ s → ℝ := fun s ↦
        @ite _ (Nonempty (D₁ s) ∨ Nonempty (D₂ s)) (Classical.propDecidable _)
          (onpgFAIter (R₁ := R₁ s) (R₂ := R₂ s) (M₁ s) (M₂ s)
            (splitMat (e₁ s) (e₂ s) (st.Q s)) η τ 0 0 T_inner).ν 0
      let V' : S → ℝ := fun s ↦
        entrRegMatrixPayoff (st.Q s) τ (hetPolicyG e₁ M₁ θ' s) (hetPolicyH e₂ M₂ ν' s)
      ⟨mgQMat G V', θ', ν', V'⟩ := rfl

/-- Outer-loop iterates of Algorithm 7 (`alg:markov_game_func`), initialized at `Q_0 = 0`. -/
@[expose] noncomputable def faHetMGONPGIter {S A B : Type*} {D₁ R₁ D₂ R₂ : S → Type*}
    [Fintype S] [Fintype A] [Fintype B]
    [∀ s, Fintype (D₁ s)] [∀ s, Fintype (R₁ s)] [∀ s, DecidableEq (D₁ s)]
    [∀ s, Fintype (D₂ s)] [∀ s, Fintype (R₂ s)] [∀ s, DecidableEq (D₂ s)]
    (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    (M₁ : ∀ s, Matrix (D₁ s) (D₁ s) ℝ) (M₂ : ∀ s, Matrix (D₂ s) (D₂ s) ℝ)
    (G : ZeroSumMarkovGame S A B) (τ η : ℝ) (T_inner : ℕ) :
    ℕ → FAHetMGONPGState S A B D₁ D₂
  | 0 => ⟨0, 0, 0, 0⟩
  | t + 1 => faHetMGONPGStep e₁ e₂ M₁ M₂ G τ η T_inner
      (faHetMGONPGIter e₁ e₂ M₁ M₂ G τ η T_inner t)

/-- Player 1 parameter iterate output after outer step `t` (`T_inner` inner steps on `Q_t`). -/
@[expose] noncomputable def faHetMGONPGTheta {S A B : Type*} {D₁ R₁ D₂ R₂ : S → Type*}
    [Fintype S] [Fintype A] [Fintype B]
    [∀ s, Fintype (D₁ s)] [∀ s, Fintype (R₁ s)] [∀ s, DecidableEq (D₁ s)]
    [∀ s, Fintype (D₂ s)] [∀ s, Fintype (R₂ s)] [∀ s, DecidableEq (D₂ s)]
    (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    (M₁ : ∀ s, Matrix (D₁ s) (D₁ s) ℝ) (M₂ : ∀ s, Matrix (D₂ s) (D₂ s) ℝ)
    (G : ZeroSumMarkovGame S A B) (τ η : ℝ) (T_inner t : ℕ) (s : S) : D₁ s → ℝ :=
  (faHetMGONPGIter e₁ e₂ M₁ M₂ G τ η T_inner (t + 1)).θ s

/-- Player 2 parameter iterate output after outer step `t` (`T_inner` inner steps on `Q_t`). -/
@[expose] noncomputable def faHetMGONPGNu {S A B : Type*} {D₁ R₁ D₂ R₂ : S → Type*}
    [Fintype S] [Fintype A] [Fintype B]
    [∀ s, Fintype (D₁ s)] [∀ s, Fintype (R₁ s)] [∀ s, DecidableEq (D₁ s)]
    [∀ s, Fintype (D₂ s)] [∀ s, Fintype (R₂ s)] [∀ s, DecidableEq (D₂ s)]
    (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    (M₁ : ∀ s, Matrix (D₁ s) (D₁ s) ℝ) (M₂ : ∀ s, Matrix (D₂ s) (D₂ s) ℝ)
    (G : ZeroSumMarkovGame S A B) (τ η : ℝ) (T_inner t : ℕ) (s : S) : D₂ s → ℝ :=
  (faHetMGONPGIter e₁ e₂ M₁ M₂ G τ η T_inner (t + 1)).ν s

/-- Initial state of `faHetMGONPGIter`. -/
@[simp] theorem faHetMGONPGIter_zero {S A B : Type*} {D₁ R₁ D₂ R₂ : S → Type*}
    [Fintype S] [Fintype A] [Fintype B]
    [∀ s, Fintype (D₁ s)] [∀ s, Fintype (R₁ s)] [∀ s, DecidableEq (D₁ s)]
    [∀ s, Fintype (D₂ s)] [∀ s, Fintype (R₂ s)] [∀ s, DecidableEq (D₂ s)]
    (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    (M₁ : ∀ s, Matrix (D₁ s) (D₁ s) ℝ) (M₂ : ∀ s, Matrix (D₂ s) (D₂ s) ℝ)
    (G : ZeroSumMarkovGame S A B) (τ η : ℝ) (T_inner : ℕ) :
    faHetMGONPGIter e₁ e₂ M₁ M₂ G τ η T_inner 0 = ⟨0, 0, 0, 0⟩ := rfl

/-- Step relation for `faHetMGONPGIter`. -/
theorem faHetMGONPGIter_succ {S A B : Type*} {D₁ R₁ D₂ R₂ : S → Type*}
    [Fintype S] [Fintype A] [Fintype B]
    [∀ s, Fintype (D₁ s)] [∀ s, Fintype (R₁ s)] [∀ s, DecidableEq (D₁ s)]
    [∀ s, Fintype (D₂ s)] [∀ s, Fintype (R₂ s)] [∀ s, DecidableEq (D₂ s)]
    (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    (M₁ : ∀ s, Matrix (D₁ s) (D₁ s) ℝ) (M₂ : ∀ s, Matrix (D₂ s) (D₂ s) ℝ)
    (G : ZeroSumMarkovGame S A B) (τ η : ℝ) (T_inner k : ℕ) :
    faHetMGONPGIter e₁ e₂ M₁ M₂ G τ η T_inner (k + 1) =
      faHetMGONPGStep e₁ e₂ M₁ M₂ G τ η T_inner
        (faHetMGONPGIter e₁ e₂ M₁ M₂ G τ η T_inner k) := rfl

/-- Evaluation of `faHetMGONPGTheta` at an active state. -/
theorem faHetMGONPGTheta_apply_active {S A B : Type*} {D₁ R₁ D₂ R₂ : S → Type*}
    [Fintype S] [Fintype A] [Fintype B]
    [∀ s, Fintype (D₁ s)] [∀ s, Fintype (R₁ s)] [∀ s, DecidableEq (D₁ s)]
    [∀ s, Fintype (D₂ s)] [∀ s, Fintype (R₂ s)] [∀ s, DecidableEq (D₂ s)]
    (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    (M₁ : ∀ s, Matrix (D₁ s) (D₁ s) ℝ) (M₂ : ∀ s, Matrix (D₂ s) (D₂ s) ℝ)
    (G : ZeroSumMarkovGame S A B) (τ η : ℝ) (T_inner t : ℕ) {s : S}
    (hs : Nonempty (D₁ s) ∨ Nonempty (D₂ s)) :
    faHetMGONPGTheta e₁ e₂ M₁ M₂ G τ η T_inner t s =
      (onpgFAIter (R₁ := R₁ s) (R₂ := R₂ s) (M₁ s) (M₂ s)
        (splitMat (e₁ s) (e₂ s) ((faHetMGONPGIter e₁ e₂ M₁ M₂ G τ η T_inner t).Q s))
        η τ 0 0 T_inner).θ := by
  rw [faHetMGONPGTheta, faHetMGONPGIter_succ, faHetMGONPGStep_def]
  dsimp only
  simp only [hs, ↓reduceIte]

/-- Evaluation of `faHetMGONPGTheta` at an inactive state. -/
theorem faHetMGONPGTheta_apply_inactive {S A B : Type*} {D₁ R₁ D₂ R₂ : S → Type*}
    [Fintype S] [Fintype A] [Fintype B]
    [∀ s, Fintype (D₁ s)] [∀ s, Fintype (R₁ s)] [∀ s, DecidableEq (D₁ s)]
    [∀ s, Fintype (D₂ s)] [∀ s, Fintype (R₂ s)] [∀ s, DecidableEq (D₂ s)]
    (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    (M₁ : ∀ s, Matrix (D₁ s) (D₁ s) ℝ) (M₂ : ∀ s, Matrix (D₂ s) (D₂ s) ℝ)
    (G : ZeroSumMarkovGame S A B) (τ η : ℝ) (T_inner t : ℕ) {s : S}
    (hs : ¬(Nonempty (D₁ s) ∨ Nonempty (D₂ s))) :
    faHetMGONPGTheta e₁ e₂ M₁ M₂ G τ η T_inner t s = 0 := by
  rw [faHetMGONPGTheta, faHetMGONPGIter_succ (G := G), faHetMGONPGStep_def]
  dsimp only
  simp only [hs, ↓reduceIte]

/-- Evaluation of `faHetMGONPGNu` at an active state. -/
theorem faHetMGONPGNu_apply_active {S A B : Type*} {D₁ R₁ D₂ R₂ : S → Type*}
    [Fintype S] [Fintype A] [Fintype B]
    [∀ s, Fintype (D₁ s)] [∀ s, Fintype (R₁ s)] [∀ s, DecidableEq (D₁ s)]
    [∀ s, Fintype (D₂ s)] [∀ s, Fintype (R₂ s)] [∀ s, DecidableEq (D₂ s)]
    (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    (M₁ : ∀ s, Matrix (D₁ s) (D₁ s) ℝ) (M₂ : ∀ s, Matrix (D₂ s) (D₂ s) ℝ)
    (G : ZeroSumMarkovGame S A B) (τ η : ℝ) (T_inner t : ℕ) {s : S}
    (hs : Nonempty (D₁ s) ∨ Nonempty (D₂ s)) :
    faHetMGONPGNu e₁ e₂ M₁ M₂ G τ η T_inner t s =
      (onpgFAIter (R₁ := R₁ s) (R₂ := R₂ s) (M₁ s) (M₂ s)
        (splitMat (e₁ s) (e₂ s) ((faHetMGONPGIter e₁ e₂ M₁ M₂ G τ η T_inner t).Q s))
        η τ 0 0 T_inner).ν := by
  rw [faHetMGONPGNu, faHetMGONPGIter_succ, faHetMGONPGStep_def]
  dsimp only
  simp only [hs, ↓reduceIte]

/-- Evaluation of `faHetMGONPGNu` at an inactive state. -/
theorem faHetMGONPGNu_apply_inactive {S A B : Type*} {D₁ R₁ D₂ R₂ : S → Type*}
    [Fintype S] [Fintype A] [Fintype B]
    [∀ s, Fintype (D₁ s)] [∀ s, Fintype (R₁ s)] [∀ s, DecidableEq (D₁ s)]
    [∀ s, Fintype (D₂ s)] [∀ s, Fintype (R₂ s)] [∀ s, DecidableEq (D₂ s)]
    (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    (M₁ : ∀ s, Matrix (D₁ s) (D₁ s) ℝ) (M₂ : ∀ s, Matrix (D₂ s) (D₂ s) ℝ)
    (G : ZeroSumMarkovGame S A B) (τ η : ℝ) (T_inner t : ℕ) {s : S}
    (hs : ¬(Nonempty (D₁ s) ∨ Nonempty (D₂ s))) :
    faHetMGONPGNu e₁ e₂ M₁ M₂ G τ η T_inner t s = 0 := by
  rw [faHetMGONPGNu, faHetMGONPGIter_succ (G := G), faHetMGONPGStep_def]
  dsimp only
  simp only [hs, ↓reduceIte]

/-- Evaluation formula for the `V` field of `faHetMGONPGIter` at step `k + 1`. -/
theorem faHetMGONPGIter_succ_V {S A B : Type*} {D₁ R₁ D₂ R₂ : S → Type*}
    [Fintype S] [Fintype A] [Fintype B]
    [∀ s, Fintype (D₁ s)] [∀ s, Fintype (R₁ s)] [∀ s, DecidableEq (D₁ s)]
    [∀ s, Fintype (D₂ s)] [∀ s, Fintype (R₂ s)] [∀ s, DecidableEq (D₂ s)]
    (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    (M₁ : ∀ s, Matrix (D₁ s) (D₁ s) ℝ) (M₂ : ∀ s, Matrix (D₂ s) (D₂ s) ℝ)
    (G : ZeroSumMarkovGame S A B) (τ η : ℝ) (T_inner k : ℕ) (s : S) :
    (faHetMGONPGIter e₁ e₂ M₁ M₂ G τ η T_inner (k + 1)).V s =
      entrRegMatrixPayoff ((faHetMGONPGIter e₁ e₂ M₁ M₂ G τ η T_inner k).Q s) τ
        (hetPolicyG e₁ M₁ (faHetMGONPGTheta e₁ e₂ M₁ M₂ G τ η T_inner k) s)
        (hetPolicyH e₂ M₂ (faHetMGONPGNu e₁ e₂ M₁ M₂ G τ η T_inner k) s) := by
  rw [faHetMGONPGIter_succ (G := G), faHetMGONPGStep_def]
  rfl

/-- Evaluation formula for the `Q` field of `faHetMGONPGIter` at step `k + 1`. -/
theorem faHetMGONPGIter_succ_Q {S A B : Type*} {D₁ R₁ D₂ R₂ : S → Type*}
    [Fintype S] [Fintype A] [Fintype B]
    [∀ s, Fintype (D₁ s)] [∀ s, Fintype (R₁ s)] [∀ s, DecidableEq (D₁ s)]
    [∀ s, Fintype (D₂ s)] [∀ s, Fintype (R₂ s)] [∀ s, DecidableEq (D₂ s)]
    (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    (M₁ : ∀ s, Matrix (D₁ s) (D₁ s) ℝ) (M₂ : ∀ s, Matrix (D₂ s) (D₂ s) ℝ)
    (G : ZeroSumMarkovGame S A B) (τ η : ℝ) (T_inner k : ℕ) :
    (faHetMGONPGIter e₁ e₂ M₁ M₂ G τ η T_inner (k + 1)).Q =
      mgQMat G (faHetMGONPGIter e₁ e₂ M₁ M₂ G τ η T_inner (k + 1)).V := by
  rw [faHetMGONPGIter_succ (G := G), faHetMGONPGStep_def]

end ActiveStateAlgorithm

/-! ### 2. Q-box contraction and parameter error decomposition -/

section ContractionAndDecomp

/-- **Inductive Q-box invariant and contraction for Algorithm 7**: assuming inner FA ONPG solves
only the active states (`Nonempty (D₁ s) ∨ Nonempty (D₂ s)`) within `ε_v ≤ (1 - γ) * δ` (inactive
states automatically have zero stage-value error), every outer iterate `Q_t` stays in the shifted
box and satisfies `‖Q_t s - Q*_τ s‖ ≤ γ^t * U_opt + γ * ε_v / (1 - γ)` at all states `s`. -/
theorem faHetMGONPG_Q_bound_and_err {S A B : Type*} {D₁ R₁ D₂ R₂ : S → Type*}
    [Fintype S] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    [∀ s, Fintype (D₁ s)] [∀ s, Fintype (R₁ s)] [∀ s, DecidableEq (D₁ s)]
    [∀ s, Fintype (D₂ s)] [∀ s, Fintype (R₂ s)] [∀ s, DecidableEq (D₂ s)]
    (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    (M₁ : ∀ s, Matrix (D₁ s) (D₁ s) ℝ) (M₂ : ∀ s, Matrix (D₂ s) (D₂ s) ℝ)
    (G : ZeroSumMarkovGame S A B) {τ η δ ε_v : ℝ} (hτ0 : 0 < τ)
    (hδ0 : 0 ≤ δ) (hεv0 : 0 ≤ ε_v) (hεv_le : ε_v ≤ (1 - G.γ) * δ)
    (n : ℕ) (hA : Fintype.card A ≤ n) (hB : Fintype.card B ≤ n) (T_inner : ℕ)
    (hinner : ∀ (s : S), Nonempty (D₁ s) ∨ Nonempty (D₂ s) →
      ∀ (Q : Matrix A B ℝ),
      let shiftAB := τ * (Real.log (Fintype.card B) - Real.log (Fintype.card A))
      let a0 := min 0 (shiftAB / (1 - G.γ))
      let b0 := max 0 (shiftAB / (1 - G.γ))
      (∀ a b, G.γ * a0 - δ ≤ Q a b ∧ Q a b ≤ 1 / (1 - G.γ) + G.γ * b0 + δ) →
      let Qs := splitMat (e₁ s) (e₂ s) Q
      let sT := onpgFAIter (R₁ := R₁ s) (R₂ := R₂ s) (M₁ s) (M₂ s) Qs η τ 0 0 T_inner
      |entrRegMatrixPayoff Q τ (unsplitVec (e₁ s) (logLinearPolicy (R := R₁ s) (M₁ s) sT.θ))
          (unsplitVec (e₂ s) (logLinearPolicy (R := R₂ s) (M₂ s) sT.ν)) -
        entrRegMatrixValue (hetFAProjQ (e₁ s) (e₂ s) Q) τ| ≤ ε_v)
    (t : ℕ) (s : S) :
    let shiftAB := τ * (Real.log (Fintype.card B) - Real.log (Fintype.card A))
    let a0 := min 0 (shiftAB / (1 - G.γ))
    let b0 := max 0 (shiftAB / (1 - G.γ))
    let U_opt := (1 + τ * Real.log (n : ℝ)) / (1 - G.γ)
    (∀ a b, G.γ * a0 - δ ≤ (faHetMGONPGIter e₁ e₂ M₁ M₂ G τ η T_inner t).Q s a b ∧
        (faHetMGONPGIter e₁ e₂ M₁ M₂ G τ η T_inner t).Q s a b ≤
          1 / (1 - G.γ) + G.γ * b0 + δ) ∧
      ‖(faHetMGONPGIter e₁ e₂ M₁ M₂ G τ η T_inner t).Q s - mgFAHetOptQ e₁ e₂ G τ s‖ ≤
        G.γ ^ t * U_opt + G.γ * ε_v / (1 - G.γ) := by
  intro shiftAB a0 b0 U_opt
  have h1γ := G.one_sub_gamma_pos
  obtain ⟨ha0, hb0, _, _, ha_step, hb_step, _⟩ :=
    mgHetShift_bounds (A := A) (B := B) G.hγ_lt_one hτ0.le n hA hB
  suffices h : ∀ k : ℕ,
      (∀ s' a b, G.γ * a0 - δ ≤ (faHetMGONPGIter e₁ e₂ M₁ M₂ G τ η T_inner k).Q s' a b ∧
          (faHetMGONPGIter e₁ e₂ M₁ M₂ G τ η T_inner k).Q s' a b ≤
            1 / (1 - G.γ) + G.γ * b0 + δ) ∧
        (∀ s', ‖(faHetMGONPGIter e₁ e₂ M₁ M₂ G τ η T_inner k).Q s' - mgFAHetOptQ e₁ e₂ G τ s'‖ ≤
          G.γ ^ k * U_opt + G.γ * ε_v / (1 - G.γ)) from
    ⟨(h t).1 s, (h t).2 s⟩
  intro k
  induction k with
  | zero =>
    refine ⟨fun s' a b ↦ ?_, fun s' ↦ ?_⟩
    · simp only [faHetMGONPGIter_zero, Pi.zero_apply, Matrix.zero_apply]
      have hga0 : G.γ * a0 ≤ 0 := by nlinarith only [G.hγ_nonneg, ha0]
      have hgb0 : 0 ≤ G.γ * b0 := by nlinarith only [G.hγ_nonneg, hb0]
      exact ⟨by linarith only [hga0, hδ0],
        add_nonneg (add_nonneg (div_nonneg zero_le_one h1γ.le) hgb0) hδ0⟩
    · simp only [faHetMGONPGIter_zero, Pi.zero_apply, zero_sub, norm_neg, pow_zero, one_mul]
      have hQopt := (mgFAHetOptQ_mem_Icc e₁ e₂ G hτ0.le n hA hB s').2
      have hnn : 0 ≤ G.γ * ε_v / (1 - G.γ) := div_nonneg (mul_nonneg G.hγ_nonneg hεv0) h1γ.le
      linarith only [hQopt, hnn]
  | succ k ih =>
    obtain ⟨hQ_box, hQ_err⟩ := ih
    set st := faHetMGONPGIter e₁ e₂ M₁ M₂ G τ η T_inner k
    set V' : S → ℝ := (faHetMGONPGIter e₁ e₂ M₁ M₂ G τ η T_inner (k + 1)).V
    have hV'_err : ∀ s',
        |V' s' - entrRegMatrixValue (hetFAProjQ (e₁ s') (e₂ s') (st.Q s')) τ| ≤ ε_v :=
      fun s' ↦ by
        rw [show V' s' = entrRegMatrixPayoff (st.Q s') τ
            (hetPolicyG e₁ M₁ (faHetMGONPGTheta e₁ e₂ M₁ M₂ G τ η T_inner k) s')
            (hetPolicyH e₂ M₂ (faHetMGONPGNu e₁ e₂ M₁ M₂ G τ η T_inner k) s') from
          faHetMGONPGIter_succ_V e₁ e₂ M₁ M₂ G τ η T_inner k s']
        by_cases hs : Nonempty (D₁ s') ∨ Nonempty (D₂ s')
        · rw [hetPolicyG_def, hetPolicyH_def,
            faHetMGONPGTheta_apply_active e₁ e₂ M₁ M₂ G τ η T_inner k hs,
            faHetMGONPGNu_apply_active e₁ e₂ M₁ M₂ G τ η T_inner k hs]
          exact hinner s' hs (st.Q s') (hQ_box s')
        · have hD₁ : IsEmpty (D₁ s') := not_nonempty_iff.mp fun h ↦ hs (Or.inl h)
          have hD₂ : IsEmpty (D₂ s') := not_nonempty_iff.mp fun h ↦ hs (Or.inr h)
          have hR₁ : Nonempty (R₁ s') := by
            rcases e₁ s' (Classical.arbitrary A) with d | r
            · exact False.elim (hD₁.false d)
            · exact ⟨r⟩
          have hR₂ : Nonempty (R₂ s') := by
            rcases e₂ s' (Classical.arbitrary B) with d | r
            · exact False.elim (hD₂.false d)
            · exact ⟨r⟩
          rw [hetPolicyG_empty e₁ M₁ _ hD₁, hetPolicyH_empty e₂ M₂ _ hD₂,
            entrRegMatrixValue_hetFAProjQ_eq (e₁ s') (e₂ s') (st.Q s') hτ0.le,
            (mgFAProjQ_empty_spec (splitMat (e₁ s') (e₂ s') (st.Q s')) hτ0.le).2.2.1]
          have hcardA : Fintype.card (D₁ s' ⊕ R₁ s') = Fintype.card A :=
            (Fintype.card_congr (e₁ s')).symm
          have hcardB : Fintype.card (D₂ s' ⊕ R₂ s') = Fintype.card B :=
            (Fintype.card_congr (e₂ s')).symm
          rw [show (fun _ : D₁ s' ⊕ R₁ s' ↦ (Fintype.card (D₁ s' ⊕ R₁ s') : ℝ)⁻¹) =
              splitVec (e₁ s') (fun _ : A ↦ (Fintype.card A : ℝ)⁻¹) by
              ext; simp [hcardA],
            show (fun _ : D₂ s' ⊕ R₂ s' ↦ (Fintype.card (D₂ s' ⊕ R₂ s') : ℝ)⁻¹) =
              splitVec (e₂ s') (fun _ : B ↦ (Fintype.card B : ℝ)⁻¹) by
              ext; simp [hcardB],
            entrRegMatrixPayoff_splitMat, sub_self, abs_zero]
          exact hεv0
    have hV'_box : ∀ s', G.γ * a0 - δ + shiftAB - ε_v ≤ V' s' ∧
        V' s' ≤ 1 / (1 - G.γ) + G.γ * b0 + δ + shiftAB + ε_v := fun s' ↦ by
      have hP : ∀ a b, G.γ * a0 - δ ≤ hetFAProjQ (e₁ s') (e₂ s') (st.Q s') a b ∧
          hetFAProjQ (e₁ s') (e₂ s') (st.Q s') a b ≤ 1 / (1 - G.γ) + G.γ * b0 + δ := fun a b ↦
        hetFAProjQ_mem_Icc (e₁ s') (e₂ s') (fun a' b' ↦ (hQ_box s' a' b').1)
          (fun a' b' ↦ (hQ_box s' a' b').2) a b
      have hval := entrRegMatrixValue_mem_Icc_het (hetFAProjQ (e₁ s') (e₂ s') (st.Q s')) hτ0.le
        (fun a b ↦ (hP a b).1) (fun a b ↦ (hP a b).2)
      have habs := abs_le.mp (hV'_err s')
      exact ⟨by linarith only [hval.1, habs.1], by linarith only [hval.2, habs.2]⟩
    rw [faHetMGONPGIter_succ_Q]
    refine ⟨fun s' a b ↦ mgQMat_mem_shifted_box G hεv0 hεv_le ha_step hb_step hV'_box s' a b,
      fun s' ↦ ?_⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) :=
      by exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := A))).trans hA
    have hUopt_nn : 0 ≤ U_opt := by
      have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
      dsimp only [U_opt]; positivity
    have hεQ_nn : 0 ≤ G.γ ^ k * U_opt + G.γ * ε_v / (1 - G.γ) :=
      add_nonneg (mul_nonneg (pow_nonneg G.hγ_nonneg k) hUopt_nn)
        (div_nonneg (mul_nonneg G.hγ_nonneg hεv0) h1γ.le)
    have hcon := norm_mgQMat_sub_mgFAHetOptQ_le e₁ e₂ G hτ0.le st.Q V' hεv0 hεQ_nn hV'_err
      hQ_err s'
    exact hcon.trans_eq (by rw [pow_succ]; field_simp [h1γ.ne']; ring)

/-- **State-varying FA parameter error decomposition (repaired `1 / τ²` and feature-inverse `F`
scaling)**: splits per-state parameter error into the inner FA optimization error and the
`F / τ²`-scaled equilibrium sensitivity term. -/
theorem faHetMGONPG_param_decomp {S A B : Type*} {D₁ R₁ D₂ R₂ : S → Type*}
    [Fintype S] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    [∀ s, Fintype (D₁ s)] [∀ s, Fintype (R₁ s)] [∀ s, DecidableEq (D₁ s)]
    [∀ s, Fintype (D₂ s)] [∀ s, Fintype (R₂ s)] [∀ s, DecidableEq (D₂ s)]
    (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    (M₁ : ∀ s, Matrix (D₁ s) (D₁ s) ℝ) (M₂ : ∀ s, Matrix (D₂ s) (D₂ s) ℝ)
    (G : ZeroSumMarkovGame S A B) {τ F : ℝ} (hτ : 0 < τ)
    (hF₁ : ∀ s, matrixFrobSq (leftInvBlock (R := R₁ s) (M₁ s) * pTildeMatrix (D₁ s) (R₁ s)) ≤ F)
    (hF₂ : ∀ s, matrixFrobSq (leftInvBlock (R := R₂ s) (M₂ s) * pTildeMatrix (D₂ s) (R₂ s)) ≤ F)
    (Q : S → Matrix A B ℝ) (θ : ∀ s, D₁ s → ℝ) (ν : ∀ s, D₂ s → ℝ) (s : S) :
    let Qs := splitMat (e₁ s) (e₂ s) (Q s)
    let zS := entrRegMatrixSaddle (mgFAProjQ Qs) τ
    l2NormSq (θ s - mgFAHetOptTheta e₁ e₂ M₁ G τ s) ≤
        2 * l2NormSq (θ s - onpgFALimitTheta (R₁ := R₁ s) (R₂ := R₂ s) (M₁ s) Qs τ zS.2) +
          (4 / τ ^ 2) * (F + (4 / τ ^ 2) * F * matrixFrobSq (mgFAHetOptQ e₁ e₂ G τ s)) *
            matrixFrobSq (Q s - mgFAHetOptQ e₁ e₂ G τ s) ∧
      l2NormSq (ν s - mgFAHetOptNu e₁ e₂ M₂ G τ s) ≤
        2 * l2NormSq (ν s - onpgFALimitNu (R₁ := R₁ s) (R₂ := R₂ s) (M₂ s) Qs τ zS.1) +
          (4 / τ ^ 2) * (F + (4 / τ ^ 2) * F * matrixFrobSq (mgFAHetOptQ e₁ e₂ G τ s)) *
            matrixFrobSq (Q s - mgFAHetOptQ e₁ e₂ G τ s) := by
  have : Nonempty (D₁ s ⊕ R₁ s) := ⟨e₁ s (Classical.arbitrary A)⟩
  have : Nonempty (D₂ s ⊕ R₂ s) := ⟨e₂ s (Classical.arbitrary B)⟩
  intro Qs zS
  set Qopt := splitMat (e₁ s) (e₂ s) (mgFAHetOptQ e₁ e₂ G τ s)
  set zOpt := entrRegMatrixSaddle (mgFAProjQ Qopt) τ
  let L₁ := leftInvBlock (R := R₁ s) (M₁ s) * pTildeMatrix (D₁ s) (R₁ s)
  let L₂ := leftInvBlock (R := R₂ s) (M₂ s) * pTildeMatrix (D₂ s) (R₂ s)
  obtain ⟨hsθ, hsν⟩ := l2NormSq_onpgFALimit_sub_le_gen (R₁ := R₁ s) (R₂ := R₂ s)
    (M₁ s) (M₂ s) Qs Qopt hτ
  have hdiff_eq : Qs - Qopt = splitMat (e₁ s) (e₂ s) (Q s - mgFAHetOptQ e₁ e₂ G τ s) :=
    (splitMat_sub (e₁ s) (e₂ s) (Q s) (mgFAHetOptQ e₁ e₂ G τ s)).symm
  have hF_diff : matrixFrobSq (Qs - Qopt) = matrixFrobSq (Q s - mgFAHetOptQ e₁ e₂ G τ s) := by
    rw [hdiff_eq, matrixFrobSq_splitMat]
  have hF_opt : matrixFrobSq Qopt = matrixFrobSq (mgFAHetOptQ e₁ e₂ G τ s) :=
    matrixFrobSq_splitMat (e₁ s) (e₂ s) (mgFAHetOptQ e₁ e₂ G τ s)
  have hoptθ : mgFAHetOptTheta e₁ e₂ M₁ G τ s =
      onpgFALimitTheta (R₁ := R₁ s) (R₂ := R₂ s) (M₁ s) Qopt τ zOpt.2 := by
    rw [mgFAHetOptTheta_def, (mgFAHetOptPolicy_eq_saddle e₁ e₂ G hτ s).2.1]
  have hoptν : mgFAHetOptNu e₁ e₂ M₂ G τ s =
      onpgFALimitNu (R₁ := R₁ s) (R₂ := R₂ s) (M₂ s) Qopt τ zOpt.1 := by
    rw [mgFAHetOptNu_def, (mgFAHetOptPolicy_eq_saddle e₁ e₂ G hτ s).1]
  have hL₁_diff : matrixFrobSq (L₁ * (Qs - Qopt)) ≤
      F * matrixFrobSq (Q s - mgFAHetOptQ e₁ e₂ G τ s) := by
    rw [← hF_diff]
    exact (matrixFrobSq_mul_le L₁ _).trans (mul_le_mul_of_nonneg_right (hF₁ s)
      (matrixFrobSq_nonneg _))
  have hL₁_opt : matrixFrobSq (L₁ * Qopt) ≤ F * matrixFrobSq (mgFAHetOptQ e₁ e₂ G τ s) := by
    rw [← hF_opt]
    exact (matrixFrobSq_mul_le L₁ _).trans (mul_le_mul_of_nonneg_right (hF₁ s)
      (matrixFrobSq_nonneg _))
  have hL₂_diff : matrixFrobSq (L₂ * (Qs - Qopt)ᵀ) ≤
      F * matrixFrobSq (Q s - mgFAHetOptQ e₁ e₂ G τ s) := by
    have h := (matrixFrobSq_mul_le L₂ (Qs - Qopt)ᵀ).trans
      (mul_le_mul_of_nonneg_right (hF₂ s) (matrixFrobSq_nonneg _))
    rwa [matrixFrobSq_transpose, hF_diff] at h
  have hL₂_opt : matrixFrobSq (L₂ * Qoptᵀ) ≤ F * matrixFrobSq (mgFAHetOptQ e₁ e₂ G τ s) := by
    have h := (matrixFrobSq_mul_le L₂ Qoptᵀ).trans
      (mul_le_mul_of_nonneg_right (hF₂ s) (matrixFrobSq_nonneg _))
    rwa [matrixFrobSq_transpose, hF_opt] at h
  have hsθ' : l2NormSq (onpgFALimitTheta (R₁ := R₁ s) (R₂ := R₂ s) (M₁ s) Qs τ zS.2 -
        mgFAHetOptTheta e₁ e₂ M₁ G τ s) ≤
      (2 / τ ^ 2) * (F + (4 / τ ^ 2) * F * matrixFrobSq (mgFAHetOptQ e₁ e₂ G τ s)) *
        matrixFrobSq (Q s - mgFAHetOptQ e₁ e₂ G τ s) := by
    rw [hoptθ]
    refine hsθ.trans ?_
    rw [hF_diff]
    have h1 : matrixFrobSq (L₁ * (Qs - Qopt)) +
          (4 / τ ^ 2) * matrixFrobSq (L₁ * Qopt) * matrixFrobSq (Q s - mgFAHetOptQ e₁ e₂ G τ s) ≤
        F * matrixFrobSq (Q s - mgFAHetOptQ e₁ e₂ G τ s) +
          (4 / τ ^ 2) * (F * matrixFrobSq (mgFAHetOptQ e₁ e₂ G τ s)) *
            matrixFrobSq (Q s - mgFAHetOptQ e₁ e₂ G τ s) :=
      add_le_add hL₁_diff (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hL₁_opt (by positivity)) (matrixFrobSq_nonneg _))
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
  have hsν' : l2NormSq (onpgFALimitNu (R₁ := R₁ s) (R₂ := R₂ s) (M₂ s) Qs τ zS.1 -
        mgFAHetOptNu e₁ e₂ M₂ G τ s) ≤
      (2 / τ ^ 2) * (F + (4 / τ ^ 2) * F * matrixFrobSq (mgFAHetOptQ e₁ e₂ G τ s)) *
        matrixFrobSq (Q s - mgFAHetOptQ e₁ e₂ G τ s) := by
    rw [hoptν]
    refine hsν.trans ?_
    rw [hF_diff]
    have h1 : matrixFrobSq (L₂ * (Qs - Qopt)ᵀ) +
          (4 / τ ^ 2) * matrixFrobSq (L₂ * Qoptᵀ) * matrixFrobSq (Q s - mgFAHetOptQ e₁ e₂ G τ s) ≤
        F * matrixFrobSq (Q s - mgFAHetOptQ e₁ e₂ G τ s) +
          (4 / τ ^ 2) * (F * matrixFrobSq (mgFAHetOptQ e₁ e₂ G τ s)) *
            matrixFrobSq (Q s - mgFAHetOptQ e₁ e₂ G τ s) :=
      add_le_add hL₂_diff (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hL₂_opt (by positivity)) (matrixFrobSq_nonneg _))
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
  refine ⟨?_, ?_⟩
  · have hsp : θ s - mgFAHetOptTheta e₁ e₂ M₁ G τ s =
        (θ s - onpgFALimitTheta (R₁ := R₁ s) (R₂ := R₂ s) (M₁ s) Qs τ zS.2) +
          (onpgFALimitTheta (R₁ := R₁ s) (R₂ := R₂ s) (M₁ s) Qs τ zS.2 -
            mgFAHetOptTheta e₁ e₂ M₁ G τ s) := by abel
    rw [hsp]
    have htri := l2NormSq_add_le_two
      (θ s - onpgFALimitTheta (R₁ := R₁ s) (R₂ := R₂ s) (M₁ s) Qs τ zS.2)
      (onpgFALimitTheta (R₁ := R₁ s) (R₂ := R₂ s) (M₁ s) Qs τ zS.2 -
        mgFAHetOptTheta e₁ e₂ M₁ G τ s)
    have hmul : 2 * l2NormSq (onpgFALimitTheta (R₁ := R₁ s) (R₂ := R₂ s) (M₁ s) Qs τ zS.2 -
          mgFAHetOptTheta e₁ e₂ M₁ G τ s) ≤
        (4 / τ ^ 2) * (F + (4 / τ ^ 2) * F * matrixFrobSq (mgFAHetOptQ e₁ e₂ G τ s)) *
          matrixFrobSq (Q s - mgFAHetOptQ e₁ e₂ G τ s) :=
      (mul_le_mul_of_nonneg_left hsθ' zero_le_two).trans_eq (by ring)
    linarith only [htri, hmul]
  · have hsp : ν s - mgFAHetOptNu e₁ e₂ M₂ G τ s =
        (ν s - onpgFALimitNu (R₁ := R₁ s) (R₂ := R₂ s) (M₂ s) Qs τ zS.1) +
          (onpgFALimitNu (R₁ := R₁ s) (R₂ := R₂ s) (M₂ s) Qs τ zS.1 -
            mgFAHetOptNu e₁ e₂ M₂ G τ s) := by abel
    rw [hsp]
    have htri := l2NormSq_add_le_two
      (ν s - onpgFALimitNu (R₁ := R₁ s) (R₂ := R₂ s) (M₂ s) Qs τ zS.1)
      (onpgFALimitNu (R₁ := R₁ s) (R₂ := R₂ s) (M₂ s) Qs τ zS.1 -
        mgFAHetOptNu e₁ e₂ M₂ G τ s)
    have hmul : 2 * l2NormSq (onpgFALimitNu (R₁ := R₁ s) (R₂ := R₂ s) (M₂ s) Qs τ zS.1 -
          mgFAHetOptNu e₁ e₂ M₂ G τ s) ≤
        (4 / τ ^ 2) * (F + (4 / τ ^ 2) * F * matrixFrobSq (mgFAHetOptQ e₁ e₂ G τ s)) *
          matrixFrobSq (Q s - mgFAHetOptQ e₁ e₂ G τ s) :=
      (mul_le_mul_of_nonneg_left hsν' zero_le_two).trans_eq (by ring)
    linarith only [htri, hmul]

end ContractionAndDecomp

end Papers.arxiv_2210_12812
