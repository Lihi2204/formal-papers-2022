module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Bhasin, Sayar Karmakar, Moumanti
   Podder, Souvik Roy, "Ergodicity of a generalized probabilistic cellular automaton with
   parity-based neighbourhoods", arXiv:2212.01753, https://arxiv.org/abs/2212.01753. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01753.Basic
public import Papers.arxiv_2212_01753.OrderCoupling

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Two-Player Percolation Game and Finite-Horizon Backward Induction

Formalization of the two-player combinatorial percolation game on `ℤ²` with trap/target/open
labellings (`boardMeasure`), pure history-dependent strategies (`Strategy`), winning and draw events
(`HasWinningStrategyP1`, `HasWinningStrategyP2`, `GameIsDraw`), finite-horizon backward induction
(`gameState`), and the distributional coupling showing that `gameState` at row `y` has law
`Ê_{p,q}^N δ_?` (`map_gameState_boardMeasure`).

## Main declarations

- `Papers.arxiv_2212_01753.Board`, `Papers.arxiv_2212_01753.boardMeasure`,
  `Papers.arxiv_2212_01753.nextPos`: lattice configuration, i.i.d. product measure, and parity
  move rule.
- `Papers.arxiv_2212_01753.Strategy`, `Papers.arxiv_2212_01753.playChoices`,
  `Papers.arxiv_2212_01753.playPos`, `Papers.arxiv_2212_01753.stepWinner`,
  `Papers.arxiv_2212_01753.HasWinningStrategyP1`,
  `Papers.arxiv_2212_01753.HasWinningStrategyP2`, `Papers.arxiv_2212_01753.GameIsDraw`:
  game play dynamics, winning conditions, and draw event.
- `Papers.arxiv_2212_01753.gameState`,
  `Papers.arxiv_2212_01753.gameIsDraw_iff_forall_gameState_qmark`,
  `Papers.arxiv_2212_01753.map_gameState_boardMeasure`: finite-horizon backward induction,
  characterization of draws as perpetual `?`, and distributional identity with `Ê_{p,q}^N δ_?`.

## Source correspondence

- `mainTCS.tex` (`arXiv:2212.01753`, Section 2.1 and Section 2.4):
  - Game rules and winning/draw sets `W`, `L`, `D`: `Board`, `boardMeasure`, `nextPos`, `Strategy`,
    `HasWinningStrategyP1`, `HasWinningStrategyP2`, `GameIsDraw`.
  - Horizontal-line recursion `H_{k+1} ↦ H_k` via `Ê_{p,q}`: `gameState`,
    `map_gameState_boardMeasure`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2212_01753

/-! ### Percolation Game and Finite-Horizon Backward Induction -/

section PercolationGame

/-- Configuration of site labels on the two-dimensional integer lattice `ℤ²`. -/
abbrev Board : Type := (ℤ × ℤ) → SiteLabel

/-- Product probability measure on `Board` assigning `trap` (`p`), `target` (`q`), and
`open_` (`1 - p - q`). -/
noncomputable def boardMeasure (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    Measure Board :=
  Measure.infinitePi fun _ ↦ (siteLabelPMF p q hp hq hpq).toMeasure

theorem boardMeasure_def (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    boardMeasure p q hp hq hpq =
      Measure.infinitePi fun _ ↦ (siteLabelPMF p q hp hq hpq).toMeasure := rfl

instance (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    IsProbabilityMeasure (boardMeasure p q hp hq hpq) := by
  rw [boardMeasure_def]; infer_instance

/-- Horizontal coordinate after one move from `x` with binary choice `choice : Fin 2`. -/
def nextPos (x : ℤ) (choice : Fin 2) : ℤ :=
  if choice = 0 then (nbrPair x).1 else (nbrPair x).2

theorem nextPos_def (x : ℤ) (choice : Fin 2) :
    nextPos x choice = if choice = 0 then (nbrPair x).1 else (nbrPair x).2 := rfl

@[simp]
theorem nextPos_zero (x : ℤ) : nextPos x 0 = (nbrPair x).1 := rfl

@[simp]
theorem nextPos_one (x : ℤ) : nextPos x 1 = (nbrPair x).2 := rfl

theorem nextPos_eq_nbrPair (x : ℤ) (c : Fin 2) :
    nextPos x c = (nbrPair x).1 ∨ nextPos x c = (nbrPair x).2 := by
  fin_cases c <;> simp

/-- Pure deterministic game strategy choosing a move from the history of previous moves. -/
def Strategy : Type := ∀ n : ℕ, (Fin n → Fin 2) → Fin 2

/-- Sequence of binary choices when P1 plays `σ₁` on even turns and P2 plays `σ₂` on odd turns. -/
def playChoices (σ₁ σ₂ : Strategy) : ℕ → Fin 2 := Nat.lt_wfRel.wf.fix fun n f ↦
  if Even n then σ₁ n (fun i : Fin n ↦ f i.1 i.isLt) else σ₂ n (fun i : Fin n ↦ f i.1 i.isLt)

theorem playChoices_eq (σ₁ σ₂ : Strategy) (n : ℕ) : playChoices σ₁ σ₂ n =
    if Even n then σ₁ n (fun i : Fin n ↦ playChoices σ₁ σ₂ i.1)
    else σ₂ n (fun i : Fin n ↦ playChoices σ₁ σ₂ i.1) :=
  Nat.lt_wfRel.wf.fix_eq _ n

@[simp]
theorem playChoices_even {σ₁ σ₂ : Strategy} {n : ℕ} (hn : Even n) :
    playChoices σ₁ σ₂ n = σ₁ n (fun i : Fin n ↦ playChoices σ₁ σ₂ i.1) := by
  rw [playChoices_eq, ite_eq_left hn]

@[simp]
theorem playChoices_odd {σ₁ σ₂ : Strategy} {n : ℕ} (hn : ¬ Even n) :
    playChoices σ₁ σ₂ n = σ₂ n (fun i : Fin n ↦ playChoices σ₁ σ₂ i.1) := by
  rw [playChoices_eq, ite_eq_right fun h ↦ absurd h hn]

/-- Sequence of vertices visited in `ℤ²` starting at `(x₀, y₀)` under move sequence `c`. -/
def playPos (x₀ y₀ : ℤ) (c : ℕ → Fin 2) : ℕ → ℤ × ℤ
  | 0 => (x₀, y₀)
  | n + 1 => (nextPos (playPos x₀ y₀ c n).1 (c n), (playPos x₀ y₀ c n).2 + 1)

theorem playPos_def (x₀ y₀ : ℤ) (c : ℕ → Fin 2) (n : ℕ) : playPos x₀ y₀ c n = match n with
    | 0 => (x₀, y₀)
    | m + 1 => (nextPos (playPos x₀ y₀ c m).1 (c m), (playPos x₀ y₀ c m).2 + 1) := by
  cases n <;> rfl

@[simp]
theorem playPos_zero (x₀ y₀ : ℤ) (c : ℕ → Fin 2) : playPos x₀ y₀ c 0 = (x₀, y₀) := rfl

@[simp]
theorem playPos_succ (x₀ y₀ : ℤ) (c : ℕ → Fin 2) (n : ℕ) :
    playPos x₀ y₀ c (n + 1) =
      (nextPos (playPos x₀ y₀ c n).1 (c n), (playPos x₀ y₀ c n).2 + 1) := rfl

/-- Step-by-step outcome indicator (`some true` if P1 wins, `some false` if P2 wins,
`none` if open). -/
def stepWinner (ω : Board) (x₀ y₀ : ℤ) (c : ℕ → Fin 2) : ℕ → Option Bool
  | 0 => match ω (x₀, y₀) with
    | SiteLabel.trap => some true
    | SiteLabel.target => some false
    | SiteLabel.open_ => none
  | n + 1 => if Even n then match ω (playPos x₀ y₀ c (n + 1)) with
      | SiteLabel.target => some true
      | SiteLabel.trap => some false
      | SiteLabel.open_ => none
    else match ω (playPos x₀ y₀ c (n + 1)) with
      | SiteLabel.target => some false
      | SiteLabel.trap => some true
      | SiteLabel.open_ => none

theorem stepWinner_def (ω : Board) (x₀ y₀ : ℤ) (c : ℕ → Fin 2) (n : ℕ) :
    stepWinner ω x₀ y₀ c n = match n with
      | 0 => match ω (x₀, y₀) with
        | SiteLabel.trap => some true
        | SiteLabel.target => some false
        | SiteLabel.open_ => none
      | m + 1 => if Even m then match ω (playPos x₀ y₀ c (m + 1)) with
          | SiteLabel.target => some true
          | SiteLabel.trap => some false
          | SiteLabel.open_ => none
        else match ω (playPos x₀ y₀ c (m + 1)) with
          | SiteLabel.target => some false
          | SiteLabel.trap => some true
          | SiteLabel.open_ => none := by
  cases n <;> rfl

@[simp]
theorem stepWinner_zero (ω : Board) (x₀ y₀ : ℤ) (c : ℕ → Fin 2) :
    stepWinner ω x₀ y₀ c 0 = match ω (x₀, y₀) with
      | SiteLabel.trap => some true
      | SiteLabel.target => some false
      | SiteLabel.open_ => none := rfl

theorem stepWinner_succ (ω : Board) (x₀ y₀ : ℤ) (c : ℕ → Fin 2) (n : ℕ) :
    stepWinner ω x₀ y₀ c (n + 1) = if Even n then match ω (playPos x₀ y₀ c (n + 1)) with
        | SiteLabel.target => some true
        | SiteLabel.trap => some false
        | SiteLabel.open_ => none
      else match ω (playPos x₀ y₀ c (n + 1)) with
        | SiteLabel.target => some false
        | SiteLabel.trap => some true
        | SiteLabel.open_ => none := rfl

/-- Player 1 wins the play `c` starting at `(x₀, y₀)` on board `ω`. -/
def P1WinsPlay (ω : Board) (x₀ y₀ : ℤ) (c : ℕ → Fin 2) : Prop :=
  ∃ k : ℕ, stepWinner ω x₀ y₀ c k = some true ∧ ∀ j < k, stepWinner ω x₀ y₀ c j = none

theorem p1WinsPlay_def (ω : Board) (x₀ y₀ : ℤ) (c : ℕ → Fin 2) : P1WinsPlay ω x₀ y₀ c =
    (∃ k : ℕ, stepWinner ω x₀ y₀ c k = some true ∧ ∀ j < k, stepWinner ω x₀ y₀ c j = none) := rfl

@[simp]
theorem p1WinsPlay_iff {ω : Board} {x₀ y₀ : ℤ} {c : ℕ → Fin 2} : P1WinsPlay ω x₀ y₀ c ↔
    ∃ k : ℕ, stepWinner ω x₀ y₀ c k = some true ∧ ∀ j < k, stepWinner ω x₀ y₀ c j = none :=
  Iff.rfl

/-- Player 2 wins the play `c` starting at `(x₀, y₀)` on board `ω`. -/
def P2WinsPlay (ω : Board) (x₀ y₀ : ℤ) (c : ℕ → Fin 2) : Prop :=
  ∃ k : ℕ, stepWinner ω x₀ y₀ c k = some false ∧ ∀ j < k, stepWinner ω x₀ y₀ c j = none

theorem p2WinsPlay_def (ω : Board) (x₀ y₀ : ℤ) (c : ℕ → Fin 2) : P2WinsPlay ω x₀ y₀ c =
    (∃ k : ℕ, stepWinner ω x₀ y₀ c k = some false ∧ ∀ j < k, stepWinner ω x₀ y₀ c j = none) := rfl

@[simp]
theorem p2WinsPlay_iff {ω : Board} {x₀ y₀ : ℤ} {c : ℕ → Fin 2} : P2WinsPlay ω x₀ y₀ c ↔
    ∃ k : ℕ, stepWinner ω x₀ y₀ c k = some false ∧ ∀ j < k, stepWinner ω x₀ y₀ c j = none :=
  Iff.rfl

/-- Player 1 has a winning strategy starting from `(x₀, y₀)` on board `ω`. -/
def HasWinningStrategyP1 (ω : Board) (x₀ y₀ : ℤ) : Prop :=
  ∃ σ₁ : Strategy, ∀ σ₂ : Strategy, P1WinsPlay ω x₀ y₀ (playChoices σ₁ σ₂)

theorem hasWinningStrategyP1_def (ω : Board) (x₀ y₀ : ℤ) : HasWinningStrategyP1 ω x₀ y₀ =
    (∃ σ₁ : Strategy, ∀ σ₂ : Strategy, P1WinsPlay ω x₀ y₀ (playChoices σ₁ σ₂)) := rfl

@[simp]
theorem hasWinningStrategyP1_iff {ω : Board} {x₀ y₀ : ℤ} : HasWinningStrategyP1 ω x₀ y₀ ↔
    ∃ σ₁ : Strategy, ∀ σ₂ : Strategy, P1WinsPlay ω x₀ y₀ (playChoices σ₁ σ₂) := Iff.rfl

/-- Player 2 has a winning strategy starting from `(x₀, y₀)` on board `ω`. -/
def HasWinningStrategyP2 (ω : Board) (x₀ y₀ : ℤ) : Prop :=
  ∃ σ₂ : Strategy, ∀ σ₁ : Strategy, P2WinsPlay ω x₀ y₀ (playChoices σ₁ σ₂)

theorem hasWinningStrategyP2_def (ω : Board) (x₀ y₀ : ℤ) : HasWinningStrategyP2 ω x₀ y₀ =
    (∃ σ₂ : Strategy, ∀ σ₁ : Strategy, P2WinsPlay ω x₀ y₀ (playChoices σ₁ σ₂)) := rfl

@[simp]
theorem hasWinningStrategyP2_iff {ω : Board} {x₀ y₀ : ℤ} : HasWinningStrategyP2 ω x₀ y₀ ↔
    ∃ σ₂ : Strategy, ∀ σ₁ : Strategy, P2WinsPlay ω x₀ y₀ (playChoices σ₁ σ₂) := Iff.rfl

/-- The percolation game starting from `(x₀, y₀)` ends in a draw when neither player wins. -/
def GameIsDraw (ω : Board) (x₀ y₀ : ℤ) : Prop :=
  ¬ HasWinningStrategyP1 ω x₀ y₀ ∧ ¬ HasWinningStrategyP2 ω x₀ y₀

theorem gameIsDraw_def (ω : Board) (x₀ y₀ : ℤ) : GameIsDraw ω x₀ y₀ =
    (¬ HasWinningStrategyP1 ω x₀ y₀ ∧ ¬ HasWinningStrategyP2 ω x₀ y₀) := rfl

@[simp]
theorem gameIsDraw_iff {ω : Board} {x₀ y₀ : ℤ} : GameIsDraw ω x₀ y₀ ↔
    ¬ HasWinningStrategyP1 ω x₀ y₀ ∧ ¬ HasWinningStrategyP2 ω x₀ y₀ := Iff.rfl

private def headStrategy (c₀ : Fin 2) (τ : Strategy) : Strategy
  | 0, _ => c₀
  | n + 1, h => τ n (Fin.tail h)

private def tailStrategy (c₀ : Fin 2) (σ : Strategy) : Strategy :=
  fun n h ↦ σ (n + 1) (Fin.cons c₀ h)

private lemma playChoices_head_left (c₀ : Fin 2) (τ₂ σ₂ : Strategy) :
    ∀ n : ℕ, playChoices (headStrategy c₀ τ₂) σ₂ (n + 1) =
      playChoices (tailStrategy c₀ σ₂) τ₂ n := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd n with hn | hn
    · rw [playChoices_odd (by simpa [Nat.even_add_one] using hn), playChoices_even hn, tailStrategy]
      congr 1; funext j; rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
      · simp [headStrategy]
      · exact ih i.1 i.isLt
    · have hn' : ¬ Even n := Nat.not_even_iff_odd.2 hn
      rw [playChoices_even (Nat.even_add_one.2 hn'), playChoices_odd hn', headStrategy]
      congr 1; funext i; exact ih i.1 i.isLt

private lemma playChoices_branch (τ₀ τ₁ σ₁ : Strategy) :
    let σ₂ : Strategy := fun n h ↦ match n with
      | 0 => 0
      | m + 1 => if h 0 = 0 then τ₀ m (Fin.tail h) else τ₁ m (Fin.tail h)
    let c₀ := σ₁ 0 Fin.elim0
    ∀ n : ℕ, playChoices σ₁ σ₂ (n + 1) =
      playChoices (if c₀ = 0 then τ₀ else τ₁) (tailStrategy c₀ σ₁) n := by
  intro σ₂ c₀ n
  have hp0 : playChoices σ₁ σ₂ 0 = c₀ := by
    rw [playChoices_even Even.zero]; congr 1; exact Subsingleton.elim _ _
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd n with hn | hn
    · rw [playChoices_odd (by simpa [Nat.even_add_one] using hn), playChoices_even hn]
      dsimp only [σ₂]
      have harg0 : (fun i : Fin (n + 1) ↦ playChoices σ₁ σ₂ i.1) 0 = c₀ := hp0
      by_cases hc : c₀ = 0
      · have h0 : (fun i : Fin (n + 1) ↦ playChoices σ₁ σ₂ i.1) 0 = 0 := harg0.trans hc
        rw [ite_eq_left h0, ite_eq_left hc]; simp only [hc]
        congr 1; funext i; dsimp only [Fin.tail]; simpa [hc] using ih i.1 i.isLt
      · rw [ite_eq_right (fun h ↦ absurd (harg0.symm.trans h) hc), ite_eq_right hc]
        congr 1; funext i; have hih := ih i.1 i.isLt; simp only [hc, ↓reduceIte] at hih; exact hih
    · have hn' : ¬ Even n := Nat.not_even_iff_odd.2 hn
      rw [playChoices_even (Nat.even_add_one.2 hn'), playChoices_odd hn', tailStrategy]
      congr 1; funext j; rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
      · simpa using hp0
      · exact ih i.1 i.isLt

private lemma playPos_shift (x₀ y₀ : ℤ) (c : ℕ → Fin 2) :
    ∀ n : ℕ, playPos (nextPos x₀ (c 0)) (y₀ + 1) (fun m ↦ c (m + 1)) n =
      playPos x₀ y₀ c (n + 1)
  | 0 => rfl
  | n + 1 => by rw [playPos_succ, playPos_succ, playPos_shift x₀ y₀ c n]

private lemma stepWinner_shift (ω : Board) (x₀ y₀ : ℤ) (c : ℕ → Fin 2) (n : ℕ) :
    stepWinner ω x₀ y₀ c (n + 1) =
      (stepWinner ω (nextPos x₀ (c 0)) (y₀ + 1) (fun m ↦ c (m + 1)) n).map Bool.not := by
  cases n with
  | zero =>
    simp only [stepWinner_succ, stepWinner_zero, Even.zero, ↓reduceIte, playPos_succ, playPos_zero]
    cases ω (nextPos x₀ (c 0), y₀ + 1) <;> rfl
  | succ m =>
    rw [stepWinner_succ, stepWinner_succ, playPos_shift]; by_cases hm : Even m
    · rw [ite_eq_left hm, ite_eq_right (fun h ↦ absurd h (Nat.even_add_one.not.2 (not_not.2 hm)))]
      cases ω (playPos x₀ y₀ c (m + 2)) <;> rfl
    · rw [ite_eq_right (fun h ↦ absurd h hm), ite_eq_left (Nat.even_add_one.2 hm)]
      cases ω (playPos x₀ y₀ c (m + 2)) <;> rfl

private lemma winsPlay_shift {ω : Board} {x₀ y₀ : ℤ} {c : ℕ → Fin 2} (b : Bool)
    (hopen : ω (x₀, y₀) = SiteLabel.open_) :
    (∃ k : ℕ, stepWinner ω x₀ y₀ c k = some b ∧ ∀ j < k, stepWinner ω x₀ y₀ c j = none) ↔
      (∃ m : ℕ, stepWinner ω (nextPos x₀ (c 0)) (y₀ + 1) (fun n ↦ c (n + 1)) m = some (!b) ∧
        ∀ j < m, stepWinner ω (nextPos x₀ (c 0)) (y₀ + 1) (fun n ↦ c (n + 1)) j = none) := by
  have h0 : stepWinner ω x₀ y₀ c 0 = none := by simp [stepWinner_zero, hopen]
  constructor
  · rintro ⟨k, hk, hprev⟩; cases k with
    | zero => simp [h0] at hk
    | succ m =>
      rw [stepWinner_shift] at hk; refine ⟨m, ?_, fun j hj ↦ ?_⟩
      · cases h : stepWinner ω (nextPos x₀ (c 0)) (y₀ + 1) (fun n ↦ c (n + 1)) m with
        | none => simp [h] at hk
        | some b' => cases b <;> cases b' <;> simp_all
      · have hj1 := hprev (j + 1) (Nat.succ_lt_succ hj); rw [stepWinner_shift] at hj1
        cases h : stepWinner ω (nextPos x₀ (c 0)) (y₀ + 1) (fun n ↦ c (n + 1)) j <;> simp_all
  · rintro ⟨m, hm, hprev⟩; refine ⟨m + 1, ?_, fun j hj ↦ ?_⟩
    · rw [stepWinner_shift, hm]; cases b <;> rfl
    · cases j with
      | zero => exact h0
      | succ j => rw [stepWinner_shift, hprev j (Nat.lt_of_succ_lt_succ hj)]; rfl

/-- Finite-horizon backward-induction value `gameState ω N (x, y) ∈ {0, ?, 1}` starting
from `?`. -/
def gameState (ω : Board) : ℕ → (ℤ × ℤ) → EnvSymbol
  | 0, _ => EnvSymbol.qmark
  | N + 1, (x, y) => localUpdate (ω (x, y))
      (gameState ω N ((nbrPair x).1, y + 1)) (gameState ω N ((nbrPair x).2, y + 1))

theorem gameState_def (ω : Board) (N : ℕ) (v : ℤ × ℤ) : gameState ω N v = match N with
    | 0 => EnvSymbol.qmark
    | M + 1 => localUpdate (ω v)
      (gameState ω M ((nbrPair v.1).1, v.2 + 1)) (gameState ω M ((nbrPair v.1).2, v.2 + 1)) := by
  cases N <;> rfl

@[simp]
theorem gameState_zero (ω : Board) (v : ℤ × ℤ) : gameState ω 0 v = EnvSymbol.qmark := rfl

@[simp]
theorem gameState_succ (ω : Board) (N : ℕ) (x y : ℤ) :
    gameState ω (N + 1) (x, y) = localUpdate (ω (x, y))
      (gameState ω N ((nbrPair x).1, y + 1)) (gameState ω N ((nbrPair x).2, y + 1)) := rfl

private def localUpdate3 : (SiteLabel × EnvSymbol) × EnvSymbol → EnvSymbol :=
  fun q ↦ localUpdate q.1.1 q.1.2 q.2

@[fun_prop]
theorem measurable_gameState (N : ℕ) (v : ℤ × ℤ) :
    Measurable fun ω : Board ↦ gameState ω N v := by
  induction N generalizing v with
  | zero => exact measurable_const
  | succ N ih =>
    rcases v with ⟨x, y⟩
    exact (Measurable.of_discrete : Measurable localUpdate3).comp
      (((measurable_pi_apply (x, y)).prodMk (ih ((nbrPair x).1, y + 1))).prodMk
        (ih ((nbrPair x).2, y + 1)))

theorem gameState_diamond_antitone (ω : Board) (N : ℕ) (v : ℤ × ℤ) :
    DiamondEnv.ofEnv (gameState ω (N + 1) v) ≤ DiamondEnv.ofEnv (gameState ω N v) := by
  induction N generalizing v with
  | zero => exact le_top
  | succ N ih =>
    rcases v with ⟨x, y⟩
    exact localUpdate_diamond_mono (ω (x, y))
      (ih ((nbrPair x).1, y + 1)) (ih ((nbrPair x).2, y + 1))

private lemma diamond_le_zero_eq {a : EnvSymbol}
    (h : DiamondEnv.ofEnv a ≤ DiamondEnv.ofEnv EnvSymbol.zero) : a = EnvSymbol.zero := by
  cases a <;> revert h <;> decide

private lemma diamond_le_one_eq {a : EnvSymbol}
    (h : DiamondEnv.ofEnv a ≤ DiamondEnv.ofEnv EnvSymbol.one) : a = EnvSymbol.one := by
  cases a <;> revert h <;> decide

private lemma diamond_qmark_le_eq {a : EnvSymbol}
    (h : DiamondEnv.ofEnv EnvSymbol.qmark ≤ DiamondEnv.ofEnv a) : a = EnvSymbol.qmark := by
  cases a <;> revert h <;> decide

theorem gameState_eq_zero_of_le (ω : Board) {M N : ℕ} (hMN : M ≤ N) (v : ℤ × ℤ)
    (hM : gameState ω M v = EnvSymbol.zero) : gameState ω N v = EnvSymbol.zero := by
  induction hMN with
  | refl => exact hM
  | @step k _ ih => exact diamond_le_zero_eq ((gameState_diamond_antitone ω k v).trans_eq ih)

theorem gameState_eq_one_of_le (ω : Board) {M N : ℕ} (hMN : M ≤ N) (v : ℤ × ℤ)
    (hM : gameState ω M v = EnvSymbol.one) : gameState ω N v = EnvSymbol.one := by
  induction hMN with
  | refl => exact hM
  | @step k _ ih => exact diamond_le_one_eq ((gameState_diamond_antitone ω k v).trans_eq ih)

theorem gameState_eq_qmark_of_le (ω : Board) {M N : ℕ} (hMN : M ≤ N) (v : ℤ × ℤ)
    (hN : gameState ω N v = EnvSymbol.qmark) : gameState ω M v = EnvSymbol.qmark := by
  induction hMN with
  | refl => exact hN
  | @step k _ ih =>
    exact ih (diamond_qmark_le_eq ((gameState_diamond_antitone ω k v).trans_eq' hN))

private lemma hasWinningStrategy_of_gameState (ω : Board) (N : ℕ) : ∀ x y : ℤ,
    (gameState ω N (x, y) = EnvSymbol.zero → HasWinningStrategyP1 ω x y) ∧
    (gameState ω N (x, y) = EnvSymbol.one → HasWinningStrategyP2 ω x y) := by
  induction N with
  | zero => intro x y; simp [gameState_zero]
  | succ N ih =>
    intro x y; rw [gameState_succ]; cases hω : ω (x, y)
    · rw [hasWinningStrategyP1_iff, hasWinningStrategyP2_iff]
      simp only [localUpdate_trap, true_implies]
      exact ⟨⟨fun _ _ ↦ 0, fun σ₂ ↦ ⟨0, by simp [stepWinner_zero, hω], fun j hj ↦ by omega⟩⟩,
        fun h ↦ absurd h (by decide)⟩
    · rw [hasWinningStrategyP1_iff, hasWinningStrategyP2_iff]
      simp only [localUpdate_target, true_implies]
      exact ⟨fun h ↦ absurd h (by decide),
        ⟨fun _ _ ↦ 0, fun σ₁ ↦ ⟨0, by simp [stepWinner_zero, hω], fun j hj ↦ by omega⟩⟩⟩
    · constructor
      · intro hzero
        have hor : gameState ω N ((nbrPair x).1, y + 1) = EnvSymbol.one ∨
            gameState ω N ((nbrPair x).2, y + 1) = EnvSymbol.one := by
          cases h1 : gameState ω N ((nbrPair x).1, y + 1) <;>
            cases h2 : gameState ω N ((nbrPair x).2, y + 1) <;> simp_all [localUpdate_open]
        rcases hor with h1 | h2
        · obtain ⟨τ₂, hτ₂⟩ := (ih (nbrPair x).1 (y + 1)).2 h1
          refine ⟨headStrategy 0 τ₂, fun σ₂ ↦ ?_⟩
          have hc0 : playChoices (headStrategy 0 τ₂) σ₂ 0 = 0 := by simp [headStrategy]
          have hsh := (winsPlay_shift (c := playChoices (headStrategy 0 τ₂) σ₂) true hω).2
          rw [hc0, nextPos_zero] at hsh; apply hsh
          rw [show (fun m ↦ playChoices (headStrategy 0 τ₂) σ₂ (m + 1)) =
            playChoices (tailStrategy 0 σ₂) τ₂ from funext (playChoices_head_left 0 τ₂ σ₂)]
          exact hτ₂ (tailStrategy 0 σ₂)
        · obtain ⟨τ₂, hτ₂⟩ := (ih (nbrPair x).2 (y + 1)).2 h2
          refine ⟨headStrategy 1 τ₂, fun σ₂ ↦ ?_⟩
          have hc0 : playChoices (headStrategy 1 τ₂) σ₂ 0 = 1 := by simp [headStrategy]
          have hsh := (winsPlay_shift (c := playChoices (headStrategy 1 τ₂) σ₂) true hω).2
          rw [hc0, nextPos_one] at hsh; apply hsh
          rw [show (fun m ↦ playChoices (headStrategy 1 τ₂) σ₂ (m + 1)) =
            playChoices (tailStrategy 1 σ₂) τ₂ from funext (playChoices_head_left 1 τ₂ σ₂)]
          exact hτ₂ (tailStrategy 1 σ₂)
      · intro hone
        have hand : gameState ω N ((nbrPair x).1, y + 1) = EnvSymbol.zero ∧
            gameState ω N ((nbrPair x).2, y + 1) = EnvSymbol.zero := by
          cases h1 : gameState ω N ((nbrPair x).1, y + 1) <;>
            cases h2 : gameState ω N ((nbrPair x).2, y + 1) <;> simp_all [localUpdate_open]
        obtain ⟨τ₁0, hτ₁0⟩ := (ih (nbrPair x).1 (y + 1)).1 hand.1
        obtain ⟨τ₁1, hτ₁1⟩ := (ih (nbrPair x).2 (y + 1)).1 hand.2
        let σ₂ : Strategy := fun n h ↦ match n with
          | 0 => 0
          | m + 1 => if h 0 = 0 then τ₁0 m (Fin.tail h) else τ₁1 m (Fin.tail h)
        refine ⟨σ₂, fun σ₁ ↦ ?_⟩; apply (winsPlay_shift false hω).2
        have hbr := funext (playChoices_branch τ₁0 τ₁1 σ₁)
        have hp0 : playChoices σ₁ σ₂ 0 = σ₁ 0 Fin.elim0 := by
          rw [playChoices_even Even.zero]; congr 1; exact Subsingleton.elim _ _
        rw [hp0, hbr, nextPos]; by_cases hc : σ₁ 0 Fin.elim0 = 0
        · simp only [hc, ↓reduceIte]; exact hτ₁0 (tailStrategy 0 σ₁)
        · simp only [hc, ↓reduceIte]; exact hτ₁1 (tailStrategy (σ₁ 0 Fin.elim0) σ₁)

private def histPos (x₀ y₀ : ℤ) : ∀ n : ℕ, (Fin n → Fin 2) → ℤ × ℤ
  | 0, _ => (x₀, y₀)
  | n + 1, h =>
    let p := histPos x₀ y₀ n (Fin.init h); (nextPos p.1 (h ⟨n, Nat.lt_succ_self n⟩), p.2 + 1)

private lemma histPos_eq_playPos (x₀ y₀ : ℤ) (c : ℕ → Fin 2) :
    ∀ n : ℕ, histPos x₀ y₀ n (fun i : Fin n ↦ c i.1) = playPos x₀ y₀ c n
  | 0 => rfl
  | n + 1 => by rw [histPos, playPos_succ, ← histPos_eq_playPos x₀ y₀ c n]; rfl

private noncomputable def greedyDraw (ω : Board) (x₀ y₀ : ℤ) : Strategy := by
  classical
  exact fun n h ↦ let p := histPos x₀ y₀ n h
    if ∀ N : ℕ, gameState ω N ((nbrPair p.1).1, p.2 + 1) ≠ EnvSymbol.zero then 0 else 1

private lemma ne_one_of_open_ne_zero {ω : Board} {x y : ℤ} (hopen : ω (x, y) = SiteLabel.open_)
    (hne : ∀ N : ℕ, gameState ω N (x, y) ≠ EnvSymbol.zero) (d : Fin 2) :
    ∀ N : ℕ, gameState ω N (nextPos x d, y + 1) ≠ EnvSymbol.one := by
  intro N; have hN1 := hne (N + 1); rw [gameState_succ, hopen, localUpdate_open] at hN1
  have hnot1 : gameState ω N ((nbrPair x).1, y + 1) ≠ EnvSymbol.one ∧
      gameState ω N ((nbrPair x).2, y + 1) ≠ EnvSymbol.one := by
    by_contra hcon; rw [not_and_or, not_ne_iff, not_ne_iff] at hcon
    rcases hcon with ha | hb <;>
      cases hA : gameState ω N ((nbrPair x).1, y + 1) <;>
      cases hB : gameState ω N ((nbrPair x).2, y + 1) <;> simp_all
  rcases nextPos_eq_nbrPair x d with h0 | h1 <;> [rw [h0]; rw [h1]] <;>
    [exact hnot1.1; exact hnot1.2]

private lemma ne_zero_greedy_of_open_ne_one {ω : Board} {x y : ℤ}
    (hopen : ω (x, y) = SiteLabel.open_)
    (hne : ∀ N : ℕ, gameState ω N (x, y) ≠ EnvSymbol.one) :
    let d : Fin 2 := by
      classical
      exact if ∀ N : ℕ, gameState ω N ((nbrPair x).1, y + 1) ≠ EnvSymbol.zero then 0 else 1
    ∀ N : ℕ, gameState ω N (nextPos x d, y + 1) ≠ EnvSymbol.zero := by
  classical
  intro d
  have hnotboth : (∀ N, gameState ω N ((nbrPair x).1, y + 1) ≠ EnvSymbol.zero) ∨
      (∀ N, gameState ω N ((nbrPair x).2, y + 1) ≠ EnvSymbol.zero) := by
    by_contra hcon; push Not at hcon; obtain ⟨⟨N₁, hN₁⟩, ⟨N₂, hN₂⟩⟩ := hcon
    have hM1 := gameState_eq_zero_of_le ω (le_max_left N₁ N₂) _ hN₁
    have hM2 := gameState_eq_zero_of_le ω (le_max_right N₁ N₂) _ hN₂
    have hbad := hne (max N₁ N₂ + 1)
    rw [gameState_succ, hopen, localUpdate_open, hM1, hM2] at hbad; simp at hbad
  dsimp only [d]
  split_ifs with hleft <;> [simpa using hleft; simpa using hnotboth.resolve_left hleft]

private lemma open_of_stepWinner_none {ω : Board} {x₀ y₀ : ℤ} {c : ℕ → Fin 2} {k : ℕ}
    (hk : stepWinner ω x₀ y₀ c k = none) : ω (playPos x₀ y₀ c k) = SiteLabel.open_ := by
  cases k with
  | zero => rw [playPos_zero]; rw [stepWinner_zero] at hk; cases h : ω (x₀, y₀) <;> simp_all
  | succ m =>
    rw [stepWinner_succ] at hk
    by_cases hm : Even m <;> cases h : ω (playPos x₀ y₀ c (m + 1)) <;> simp_all

private lemma not_hasWinningStrategyP1_of_forall_ne_zero (ω : Board) (x₀ y₀ : ℤ)
    (hne : ∀ N : ℕ, gameState ω N (x₀, y₀) ≠ EnvSymbol.zero) :
    ¬ HasWinningStrategyP1 ω x₀ y₀ := by
  classical
  rintro ⟨σ₁, hσ₁⟩; let c := playChoices σ₁ (greedyDraw ω x₀ y₀)
  have hinv : ∀ k : ℕ, (∀ j < k, stepWinner ω x₀ y₀ c j = none) →
      (Even k → ∀ N : ℕ, gameState ω N (playPos x₀ y₀ c k) ≠ EnvSymbol.zero) ∧
      (¬ Even k → ∀ N : ℕ, gameState ω N (playPos x₀ y₀ c k) ≠ EnvSymbol.one) := by
    intro k; induction k with
    | zero => exact fun _ ↦ ⟨fun _ ↦ hne, fun h ↦ absurd Even.zero h⟩
    | succ k ih =>
      intro hprev; obtain ⟨ih_e, ih_o⟩ := ih fun j hj ↦ hprev j (Nat.lt_succ_of_lt hj)
      have hopen := open_of_stepWinner_none (hprev k (Nat.lt_succ_self k))
      rcases hpos : playPos x₀ y₀ c k with ⟨x, y⟩; rw [hpos] at hopen
      rcases Nat.even_or_odd k with hk | hk
      · refine ⟨fun h ↦ absurd h (by simpa [Nat.even_add_one] using hk), fun _ ↦ ?_⟩
        rw [playPos_succ, hpos]; exact ne_one_of_open_ne_zero hopen (hpos ▸ ih_e hk) (c k)
      · have hk' : ¬ Even k := Nat.not_even_iff_odd.2 hk
        refine ⟨fun _ ↦ ?_, fun h ↦ absurd (Nat.even_add_one.2 hk') h⟩
        have hck : c k = if ∀ N : ℕ, gameState ω N ((nbrPair x).1, y + 1) ≠ EnvSymbol.zero
            then 0 else 1 := by simp [c, playChoices_odd hk', greedyDraw, histPos_eq_playPos, hpos]
        rw [playPos_succ, hpos, hck]; exact ne_zero_greedy_of_open_ne_one hopen (hpos ▸ ih_o hk')
  obtain ⟨k, hk, hprev⟩ := hσ₁ (greedyDraw ω x₀ y₀); obtain ⟨he, ho⟩ := hinv k hprev
  change stepWinner ω x₀ y₀ c k = some true at hk
  cases k with
  | zero =>
    have h1 := he Even.zero 1; rw [playPos_zero] at *; rw [stepWinner_zero] at hk
    rw [gameState_succ] at h1; cases hω : ω (x₀, y₀) <;> simp_all
  | succ m =>
    rw [stepWinner_succ] at hk; by_cases hm : Even m
    · have h1 := ho (by simpa [Nat.even_add_one] using hm) 1
      rw [gameState_succ] at h1; cases hω : ω (playPos x₀ y₀ c (m + 1)) <;> simp_all
    · have h1 := he (Nat.even_add_one.2 hm) 1
      rw [gameState_succ] at h1; cases hω : ω (playPos x₀ y₀ c (m + 1)) <;> simp_all

private lemma not_hasWinningStrategyP2_of_forall_ne_one (ω : Board) (x₀ y₀ : ℤ)
    (hne : ∀ N : ℕ, gameState ω N (x₀, y₀) ≠ EnvSymbol.one) :
    ¬ HasWinningStrategyP2 ω x₀ y₀ := by
  classical
  rintro ⟨σ₂, hσ₂⟩; let c := playChoices (greedyDraw ω x₀ y₀) σ₂
  have hinv : ∀ k : ℕ, (∀ j < k, stepWinner ω x₀ y₀ c j = none) →
      (Even k → ∀ N : ℕ, gameState ω N (playPos x₀ y₀ c k) ≠ EnvSymbol.one) ∧
      (¬ Even k → ∀ N : ℕ, gameState ω N (playPos x₀ y₀ c k) ≠ EnvSymbol.zero) := by
    intro k; induction k with
    | zero => exact fun _ ↦ ⟨fun _ ↦ hne, fun h ↦ absurd Even.zero h⟩
    | succ k ih =>
      intro hprev; obtain ⟨ih_e, ih_o⟩ := ih fun j hj ↦ hprev j (Nat.lt_succ_of_lt hj)
      have hopen := open_of_stepWinner_none (hprev k (Nat.lt_succ_self k))
      rcases hpos : playPos x₀ y₀ c k with ⟨x, y⟩; rw [hpos] at hopen
      rcases Nat.even_or_odd k with hk | hk
      · refine ⟨fun h ↦ absurd h (by simpa [Nat.even_add_one] using hk), fun _ ↦ ?_⟩
        have hck : c k = if ∀ N : ℕ, gameState ω N ((nbrPair x).1, y + 1) ≠ EnvSymbol.zero
            then 0 else 1 := by simp [c, playChoices_even hk, greedyDraw, histPos_eq_playPos, hpos]
        rw [playPos_succ, hpos, hck]; exact ne_zero_greedy_of_open_ne_one hopen (hpos ▸ ih_e hk)
      · have hk' : ¬ Even k := Nat.not_even_iff_odd.2 hk
        refine ⟨fun _ ↦ ?_, fun h ↦ absurd (Nat.even_add_one.2 hk') h⟩
        rw [playPos_succ, hpos]; exact ne_one_of_open_ne_zero hopen (hpos ▸ ih_o hk') (c k)
  obtain ⟨k, hk, hprev⟩ := hσ₂ (greedyDraw ω x₀ y₀); obtain ⟨he, ho⟩ := hinv k hprev
  change stepWinner ω x₀ y₀ c k = some false at hk
  cases k with
  | zero =>
    have h1 := he Even.zero 1; rw [playPos_zero] at *; rw [stepWinner_zero] at hk
    rw [gameState_succ] at h1; cases hω : ω (x₀, y₀) <;> simp_all
  | succ m =>
    rw [stepWinner_succ] at hk; by_cases hm : Even m
    · have h1 := ho (by simpa [Nat.even_add_one] using hm) 1
      rw [gameState_succ] at h1; cases hω : ω (playPos x₀ y₀ c (m + 1)) <;> simp_all
    · have h1 := he (Nat.even_add_one.2 hm) 1
      rw [gameState_succ] at h1; cases hω : ω (playPos x₀ y₀ c (m + 1)) <;> simp_all

theorem exists_gameState_zero_iff (ω : Board) (x y : ℤ) :
    (∃ N : ℕ, gameState ω N (x, y) = EnvSymbol.zero) ↔ HasWinningStrategyP1 ω x y :=
  ⟨fun ⟨N, hN⟩ ↦ (hasWinningStrategy_of_gameState ω N x y).1 hN, fun h ↦ by
    by_contra hnot; push Not at hnot; exact not_hasWinningStrategyP1_of_forall_ne_zero ω x y hnot h⟩

theorem exists_gameState_one_iff (ω : Board) (x y : ℤ) :
    (∃ N : ℕ, gameState ω N (x, y) = EnvSymbol.one) ↔ HasWinningStrategyP2 ω x y :=
  ⟨fun ⟨N, hN⟩ ↦ (hasWinningStrategy_of_gameState ω N x y).2 hN, fun h ↦ by
    by_contra hnot; push Not at hnot; exact not_hasWinningStrategyP2_of_forall_ne_one ω x y hnot h⟩

theorem gameIsDraw_iff_forall_gameState_qmark (ω : Board) (x y : ℤ) :
    GameIsDraw ω x y ↔ ∀ N : ℕ, gameState ω N (x, y) = EnvSymbol.qmark := by
  rw [gameIsDraw_iff, ← exists_gameState_zero_iff, ← exists_gameState_one_iff]; push Not
  exact ⟨fun ⟨h0, h1⟩ N ↦ by cases hN : gameState ω N (x, y) <;> simp_all,
    fun hq ↦ ⟨fun N ↦ by rw [hq N]; decide, fun N ↦ by rw [hq N]; decide⟩⟩

theorem measurableSet_gameIsDraw (x y : ℤ) : MeasurableSet {ω : Board | GameIsDraw ω x y} := by
  have heq : {ω : Board | GameIsDraw ω x y} =
      ⋂ N : ℕ, (fun ω : Board ↦ gameState ω N (x, y)) ⁻¹' {EnvSymbol.qmark} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
      gameIsDraw_iff_forall_gameState_qmark]
  rw [heq]; exact MeasurableSet.iInter fun N ↦ (measurable_gameState N (x, y)) .of_discrete

private lemma gameState_blockSigma_measurable (N : ℕ) (x z : ℤ) :
    Measurable[TauCeti.Probability.blockSigma (fun v (ω : Board) ↦ ω v)
      {v : ℤ × ℤ | z ≤ v.2}] (fun ω ↦ gameState ω N (x, z)) := by
  induction N generalizing x z with
  | zero => exact measurable_const
  | succ N ih =>
    simp only [gameState_succ]
    have h0 := TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun v (ω : Board) ↦ ω v) (S := {v : ℤ × ℤ | z ≤ v.2}) (i := (x, z)) (le_rfl : z ≤ z)
    have hmono : TauCeti.Probability.blockSigma (fun v (ω : Board) ↦ ω v)
          {v : ℤ × ℤ | z + 1 ≤ v.2} ≤
        TauCeti.Probability.blockSigma (fun v (ω : Board) ↦ ω v) {v : ℤ × ℤ | z ≤ v.2} :=
      TauCeti.Probability.blockSigma_mono fun v hv ↦ by
        simp only [Set.mem_ofPred_eq] at hv ⊢; omega
    exact (Measurable.of_discrete : Measurable localUpdate3).comp
      ((h0.prodMk ((ih (nbrPair x).1 (z + 1)).mono hmono le_rfl)).prodMk
        ((ih (nbrPair x).2 (z + 1)).mono hmono le_rfl))

private lemma indepFun_row_gameState {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (N : ℕ) (y : ℤ) :
    IndepFun (fun (ω : Board) (x : ℤ) ↦ ω (x, y))
      (fun (ω : Board) (x : ℤ) ↦ gameState ω N (x, y + 1)) (boardMeasure p q hp hq hpq) := by
  let S : Set (ℤ × ℤ) := {v : ℤ × ℤ | v.2 = y}
  let T : Set (ℤ × ℤ) := {v : ℤ × ℤ | y + 1 ≤ v.2}
  have hdisj : Disjoint S T := Set.disjoint_left.2 fun v hS hT ↦ by
    change v.2 = y at hS; change y + 1 ≤ v.2 at hT; omega
  have hrow : Measurable[TauCeti.Probability.blockSigma (fun v (ω : Board) ↦ ω v) S]
      (fun (ω : Board) (x : ℤ) ↦ ω (x, y)) :=
    @Measurable.of_eval _ _ _ (TauCeti.Probability.blockSigma (fun v (ω : Board) ↦ ω v) S) _ _
      fun x ↦ TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := fun v (ω : Board) ↦ ω v) (i := (x, y)) (rfl : y = y)
  have hgame : Measurable[TauCeti.Probability.blockSigma (fun v (ω : Board) ↦ ω v) T]
      (fun (ω : Board) (x : ℤ) ↦ gameState ω N (x, y + 1)) :=
    @Measurable.of_eval _ _ _ (TauCeti.Probability.blockSigma (fun v (ω : Board) ↦ ω v) T) _ _
      fun x ↦ gameState_blockSigma_measurable N x (y + 1)
  have hind := iIndepFun_infinitePi
    (P := fun _ : ℤ × ℤ ↦ (siteLabelPMF p q hp hq hpq).toMeasure) fun _ ↦ measurable_id
  exact TauCeti.Probability.indepFun_of_measurable_blockSigma
    (hind.precomp Subtype.val_injective) (fun v _ ↦ measurable_pi_apply v) hdisj hrow hgame

/-- Pushing `boardMeasure` forward along depth-`N` backward induction at row `y` equals
`envKernel^N δ_?`. -/
theorem map_gameState_boardMeasure {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (N : ℕ) (y : ℤ) :
    (boardMeasure p q hp hq hpq).map (fun ω x ↦ gameState ω N (x, y)) =
      (kernelIter (envKernel p q hp hq hpq) N (diracPM (fun _ ↦ EnvSymbol.qmark)) :
        Measure (ℤ → EnvSymbol)) := by
  induction N generalizing y with
  | zero =>
    simp only [gameState_zero, kernelIter_zero, coe_diracPM]
    exact (Measure.map_const (boardMeasure p q hp hq hpq)
      (fun _ : ℤ ↦ EnvSymbol.qmark)).trans (by simp)
  | succ N ih =>
    have hstep : (fun (ω : Board) (x : ℤ) ↦ gameState ω (N + 1) (x, y)) =
        fun ω ↦ rowStep (fun x ↦ ω (x, y)) (fun x ↦ gameState ω N (x, y + 1)) := by
      ext ω x; rfl
    rw [hstep, kernelIter_succ, coe_kernelPush]
    have hrow_meas : Measurable (fun (ω : Board) (x : ℤ) ↦ ω (x, y)) :=
      measurable_pi_iff.mpr fun x ↦ measurable_pi_apply (x, y)
    have hgame_meas : Measurable (fun (ω : Board) (x : ℤ) ↦ gameState ω N (x, y + 1)) :=
      measurable_pi_iff.mpr fun x ↦ measurable_gameState N (x, y + 1)
    have hmap_comp : (boardMeasure p q hp hq hpq).map
        (fun ω ↦ rowStep (fun x ↦ ω (x, y)) (fun x ↦ gameState ω N (x, y + 1))) =
        ((boardMeasure p q hp hq hpq).map
          (fun ω ↦ (fun x ↦ ω (x, y), fun x ↦ gameState ω N (x, y + 1)))).map
          (Function.uncurry rowStep) :=
      (Measure.map_map measurable_uncurry_rowStep (hrow_meas.prodMk hgame_meas)).symm
    rw [hmap_comp, (indepFun_row_gameState hp hq hpq N y).map_prod_eq_prod_map_map
      hrow_meas.aemeasurable hgame_meas.aemeasurable, ih (y + 1)]
    have hrow_law : (boardMeasure p q hp hq hpq).map (fun (ω : Board) (x : ℤ) ↦ ω (x, y)) =
        rowLaw p q hp hq hpq := by
      rw [boardMeasure_def, rowLaw_def]
      exact Measure.map_infinitePi_infinitePi_of_inj fun x₁ x₂ h ↦ (Prod.mk.inj h).1
    rw [hrow_law]; ext s hs
    rw [Measure.map_apply measurable_uncurry_rowStep hs,
      Measure.prod_apply_symm (measurable_uncurry_rowStep hs),
      Measure.bind_apply hs (Kernel.aemeasurable _)]
    refine lintegral_congr fun η ↦ ?_
    rw [← map_rowStep_rowLaw hp hq hpq η, Measure.map_apply (measurable_rowStep η) hs]; rfl

end PercolationGame

end Papers.arxiv_2212_01753
