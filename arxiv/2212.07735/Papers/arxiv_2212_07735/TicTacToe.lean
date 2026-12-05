module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Martín Escardó and Paulo Oliva, "Higher-order Games with Dependent Types", arXiv:2212.07735 (v1),
https://arxiv.org/abs/2212.07735. Original paper copyright (c) 2022–2023 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.CompleteLattice.Finset
public import Papers.arxiv_2212_07735.SelectionFunctions

import Mathlib.Tactic.FinCases

/-!
# Order Quantifiers, Selection Functions, and Tic-Tac-Toe / Anti-Tic-Tac-Toe

This module formalizes the order quantifier/selection examples and the Tic-Tac-Toe and
Anti-Tic-Tac-Toe dependent-type-tree games from Sections 2, 3, and 4 of Martín Escardó and Paulo
Oliva, *"Higher-order Games with Dependent Types"* (`arXiv:2212.07735v1`):

- `minQuantifier`, `maxQuantifier`, `quantProd_minQuantifier_maxQuantifier`: minimum and maximum
  quantifiers on finite nonempty move types with linearly ordered outcomes, and their binary
  dependent product.
- `argminSelection`, `argmaxSelection`, `argminSelection_attains_minQuantifier`,
  `argmaxSelection_attains_maxQuantifier`: selection functions attaining `minQuantifier` and
  `maxQuantifier`.
- `ThreeVal`, `threeValOrderIsoSubtypeInt`, `Player`, `TicTacToeState`, `ticTacToeTree`,
  `ticTacToeOutcome`, `ticTacToeQTree`, `antiTicTacToeQTree`, `ticTacToeSTree`,
  `antiTicTacToeSTree`, `ticTacToeGame`, `antiTicTacToeGame`, `ticTacToe_strategy_isOptimal`,
  `antiTicTacToe_strategy_isOptimal`: dependent-type-tree formalization of Tic-Tac-Toe and
  Anti-Tic-Tac-Toe, branching-cardinality and fuel-independence theorems, path termination,
  quantifier-tree attainability, and optimal strategies via `SelectionTree.strategy`.

## Source correspondence

- `DTT.tex`:
  - Section 2 (`\label{sec:dtt}`):
    - Example (`\label{ttt-tree}`, Tic-Tac-Toe type tree):
      `Papers.«arxiv-2212.07735».TicTacToeState`, `Papers.«arxiv-2212.07735».ticTacToeTree`,
      `Papers.«arxiv-2212.07735».ticTacToeTree_root_card`,
      `Papers.«arxiv-2212.07735».ticTacToeTree_second_card`,
      `Papers.«arxiv-2212.07735».ticTacToeTreeAt_fuel_independent`,
      `Papers.«arxiv-2212.07735».ticTacToeTree_eq_ticTacToeTreeAt_add`
    - Example (Tic-Tac-Toe paths):
      `Papers.«arxiv-2212.07735».ticTacToeFinalStateAt`,
      `Papers.«arxiv-2212.07735».ticTacToeFinalState`,
      `Papers.«arxiv-2212.07735».ticTacToe_path_terminates`
  - Section 3 (`\label{sec:games-standard}`):
    - Example (min and max): `Papers.«arxiv-2212.07735».minQuantifier`,
      `Papers.«arxiv-2212.07735».maxQuantifier`, `Papers.«arxiv-2212.07735».ThreeVal`,
      `Papers.«arxiv-2212.07735».threeValOrderIsoSubtypeInt`
    - Example (`\label{ttt-q-tree}`, Tic-Tac-Toe quantifier tree):
      `Papers.«arxiv-2212.07735».ticTacToeQTree`
    - Example (Product of min and max):
      `Papers.«arxiv-2212.07735».quantProd_minQuantifier_maxQuantifier`
    - Example (`\label{def:ttt-game}`, Tic-Tac-Toe): `Papers.«arxiv-2212.07735».ticTacToeGame`
    - Example (`\label{def:anti-ttt-game}`, Anti-Tic-Tac-Toe):
      `Papers.«arxiv-2212.07735».antiTicTacToeGame`
  - Section 4 (`\label{sec:strategies-standard}`):
    - Example (argmin and argmax): `Papers.«arxiv-2212.07735».argminSelection`,
      `Papers.«arxiv-2212.07735».argmaxSelection`,
      `Papers.«arxiv-2212.07735».argminSelection_attains_minQuantifier`,
      `Papers.«arxiv-2212.07735».argmaxSelection_attains_maxQuantifier`
    - Example (`\label{ttt-s-tree}`, Tic-Tac-Toe selection function tree):
      `Papers.«arxiv-2212.07735».ticTacToeSTree`,
      `Papers.«arxiv-2212.07735».ticTacToeSTree_attains`,
      `Papers.«arxiv-2212.07735».toQuantifierTree_ticTacToeSTree`
    - Example (Tic-Tac-Toe optimal strategy):
      `Papers.«arxiv-2212.07735».ticTacToe_strategy_isOptimal`,
      `Papers.«arxiv-2212.07735».antiTicTacToe_strategy_isOptimal`

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_07735

universe u v r

section MinMaxAndArgMinMax

/-- Minimum quantifier `(X → R) → R` for a finite nonempty move type `X` and linearly ordered
outcome type `R`. -/
def minQuantifier {R : Type r} [LinearOrder R] {X : Type u} [Fintype X] [Nonempty X] :
    Quantifier R X :=
  fun p ↦ Finset.univ.inf' Finset.univ_nonempty p

/-- Unfolding lemma for `minQuantifier`. -/
theorem minQuantifier_def {R : Type r} [LinearOrder R] {X : Type u} [Fintype X] [Nonempty X] :
    (minQuantifier : Quantifier R X) = fun p ↦ Finset.univ.inf' Finset.univ_nonempty p :=
  rfl

/-- Evaluation formula for `minQuantifier`. -/
@[simp, grind =]
theorem minQuantifier_apply {R : Type r} [LinearOrder R] {X : Type u} [Fintype X] [Nonempty X]
    (p : X → R) :
    minQuantifier p = Finset.univ.inf' Finset.univ_nonempty p :=
  rfl

/-- Maximum quantifier `(X → R) → R` for a finite nonempty move type `X` and linearly ordered
outcome type `R`. -/
def maxQuantifier {R : Type r} [LinearOrder R] {X : Type u} [Fintype X] [Nonempty X] :
    Quantifier R X :=
  fun p ↦ Finset.univ.sup' Finset.univ_nonempty p

/-- Unfolding lemma for `maxQuantifier`. -/
theorem maxQuantifier_def {R : Type r} [LinearOrder R] {X : Type u} [Fintype X] [Nonempty X] :
    (maxQuantifier : Quantifier R X) = fun p ↦ Finset.univ.sup' Finset.univ_nonempty p :=
  rfl

/-- Evaluation formula for `maxQuantifier`. -/
@[simp, grind =]
theorem maxQuantifier_apply {R : Type r} [LinearOrder R] {X : Type u} [Fintype X] [Nonempty X]
    (p : X → R) :
    maxQuantifier p = Finset.univ.sup' Finset.univ_nonempty p :=
  rfl

/-- `minQuantifier p` is a lower bound for `p`. -/
theorem minQuantifier_le {R : Type r} [LinearOrder R] {X : Type u} [Fintype X] [Nonempty X]
    (p : X → R) (x : X) : minQuantifier p ≤ p x :=
  Finset.inf'_le p (Finset.mem_univ x)

/-- Greatest-lower-bound property for `minQuantifier`. -/
theorem le_minQuantifier {R : Type r} [LinearOrder R] {X : Type u} [Fintype X] [Nonempty X]
    (p : X → R) {a : R} (h : ∀ x : X, a ≤ p x) : a ≤ minQuantifier p :=
  Finset.le_inf' Finset.univ_nonempty p fun x _ ↦ h x

/-- `maxQuantifier p` is an upper bound for `p`. -/
theorem le_maxQuantifier {R : Type r} [LinearOrder R] {X : Type u} [Fintype X] [Nonempty X]
    (p : X → R) (x : X) : p x ≤ maxQuantifier p :=
  Finset.le_sup' p (Finset.mem_univ x)

/-- Least-upper-bound property for `maxQuantifier`. -/
theorem maxQuantifier_le {R : Type r} [LinearOrder R] {X : Type u} [Fintype X] [Nonempty X]
    (p : X → R) {a : R} (h : ∀ x : X, p x ≤ a) : maxQuantifier p ≤ a :=
  Finset.sup'_le Finset.univ_nonempty p fun x _ ↦ h x

/-- Every `p : X → R` on a finite nonempty domain attains `minQuantifier p`. -/
theorem exists_eq_minQuantifier {R : Type r} [LinearOrder R] {X : Type u} [Fintype X] [Nonempty X]
    (p : X → R) : ∃ x : X, p x = minQuantifier p := by
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty p
  exact ⟨x, hx.symm⟩

/-- Every `p : X → R` on a finite nonempty domain attains `maxQuantifier p`. -/
theorem exists_eq_maxQuantifier {R : Type r} [LinearOrder R] {X : Type u} [Fintype X] [Nonempty X]
    (p : X → R) : ∃ x : X, p x = maxQuantifier p := by
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty p
  exact ⟨x, hx.symm⟩

/-- Dependent product of `minQuantifier` and `maxQuantifier` (`min ⊗^K max` in
`arXiv:2212.07735v1`). -/
theorem quantProd_minQuantifier_maxQuantifier {R : Type r} [LinearOrder R]
    {X : Type u} [Fintype X] [Nonempty X]
    {Y : X → Type v} [∀ x : X, Fintype (Y x)] [∀ x : X, Nonempty (Y x)]
    (q : (Σ x : X, Y x) → R) :
    quantProd minQuantifier (fun x ↦ maxQuantifier (R := R) (X := Y x)) q =
      minQuantifier fun x ↦ maxQuantifier fun y ↦ q ⟨x, y⟩ :=
  rfl

/-- Selection function `argmin : (X → R) → X` picking a move attaining `minQuantifier`. -/
noncomputable def argminSelection {R : Type r} [LinearOrder R]
    {X : Type u} [Fintype X] [Nonempty X] : Selection R X :=
  fun p ↦ Classical.choose (exists_eq_minQuantifier p)

/-- Unfolding lemma for `argminSelection`. -/
theorem argminSelection_def {R : Type r} [LinearOrder R] {X : Type u} [Fintype X] [Nonempty X] :
    (argminSelection : Selection R X) = fun p ↦ Classical.choose (exists_eq_minQuantifier p) :=
  rfl

/-- Selection function `argmax : (X → R) → X` picking a move attaining `maxQuantifier`. -/
noncomputable def argmaxSelection {R : Type r} [LinearOrder R]
    {X : Type u} [Fintype X] [Nonempty X] : Selection R X :=
  fun p ↦ Classical.choose (exists_eq_maxQuantifier p)

/-- Unfolding lemma for `argmaxSelection`. -/
theorem argmaxSelection_def {R : Type r} [LinearOrder R] {X : Type u} [Fintype X] [Nonempty X] :
    (argmaxSelection : Selection R X) = fun p ↦ Classical.choose (exists_eq_maxQuantifier p) :=
  rfl

/-- `argminSelection` attains `minQuantifier`. -/
theorem argminSelection_attains_minQuantifier {R : Type r} [LinearOrder R]
    {X : Type u} [Fintype X] [Nonempty X] :
    Selection.Attains (argminSelection (R := R) (X := X)) minQuantifier :=
  fun p ↦ Classical.choose_spec (exists_eq_minQuantifier p)

/-- `argmaxSelection` attains `maxQuantifier`. -/
theorem argmaxSelection_attains_maxQuantifier {R : Type r} [LinearOrder R]
    {X : Type u} [Fintype X] [Nonempty X] :
    Selection.Attains (argmaxSelection (R := R) (X := X)) maxQuantifier :=
  fun p ↦ Classical.choose_spec (exists_eq_maxQuantifier p)

end MinMaxAndArgMinMax

section ThreeValSection

/-- Three-valued outcome type `{-1 < 0 < 1}` for Tic-Tac-Toe and Anti-Tic-Tac-Toe:
`xWin` (`-1`, X three-in-a-row), `draw` (`0`), `oWin` (`1`, O three-in-a-row). -/
inductive ThreeVal : Type
  | xWin
  | draw
  | oWin
  deriving DecidableEq, Repr, Inhabited

namespace ThreeVal

/-- Integer representation `xWin ↦ -1`, `draw ↦ 0`, `oWin ↦ 1`. -/
def toInt : ThreeVal → Int
  | .xWin => -1
  | .draw => 0
  | .oWin => 1

/-- Integer representation of `ThreeVal.xWin`. -/
@[simp, grind =]
theorem toInt_xWin : ThreeVal.xWin.toInt = -1 :=
  rfl

/-- Integer representation of `ThreeVal.draw`. -/
@[simp, grind =]
theorem toInt_draw : ThreeVal.draw.toInt = 0 :=
  rfl

/-- Integer representation of `ThreeVal.oWin`. -/
@[simp, grind =]
theorem toInt_oWin : ThreeVal.oWin.toInt = 1 :=
  rfl

/-- `ThreeVal.toInt` injects `ThreeVal` into `Int`. -/
theorem toInt_injective : Function.Injective toInt
  | .xWin, .xWin, _ => rfl
  | .draw, .draw, _ => rfl
  | .oWin, .oWin, _ => rfl

/-- Linear order on `ThreeVal` satisfying `xWin < draw < oWin`. -/
instance instLinearOrder : LinearOrder ThreeVal :=
  LinearOrder.lift' toInt toInt_injective

/-- Order characterization on `ThreeVal` via `ThreeVal.toInt`. -/
@[simp, grind =]
theorem le_def (a b : ThreeVal) : (a ≤ b) ↔ a.toInt ≤ b.toInt :=
  Iff.rfl

/-- Strict order characterization on `ThreeVal` via `ThreeVal.toInt`. -/
@[simp, grind =]
theorem lt_def (a b : ThreeVal) : (a < b) ↔ a.toInt < b.toInt :=
  Iff.rfl

/-- `xWin < draw` in `ThreeVal`. -/
theorem xWin_lt_draw : ThreeVal.xWin < ThreeVal.draw := by decide

/-- `draw < oWin` in `ThreeVal`. -/
theorem draw_lt_oWin : ThreeVal.draw < ThreeVal.oWin := by decide

end ThreeVal

/-- Order isomorphism identifying `ThreeVal` with the three-element integer subtype
`{-1 < 0 < 1}`. -/
def threeValOrderIsoSubtypeInt : ThreeVal ≃o { x : Int // x = -1 ∨ x = 0 ∨ x = 1 } where
  toFun v := ⟨v.toInt, by cases v <;> simp⟩
  invFun x := if x.1 = -1 then .xWin else if x.1 = 0 then .draw else .oWin
  left_inv v := by cases v <;> rfl
  right_inv x := by
    rcases x with ⟨x, hx⟩
    rcases hx with rfl | rfl | rfl <;> rfl
  map_rel_iff' {a b} := by
    change (a.toInt ≤ b.toInt) ↔ a ≤ b
    rfl

/-- Coercion to `Int` of `threeValOrderIsoSubtypeInt v`. -/
@[simp, grind =]
theorem threeValOrderIsoSubtypeInt_coe (v : ThreeVal) :
    (threeValOrderIsoSubtypeInt v : Int) = v.toInt :=
  rfl

/-- Inverse of `threeValOrderIsoSubtypeInt` on `-1`. -/
@[simp, grind =]
theorem threeValOrderIsoSubtypeInt_symm_neg_one (h : (-1 : Int) = -1 ∨ (-1 : Int) = 0 ∨
    (-1 : Int) = 1) :
    threeValOrderIsoSubtypeInt.symm ⟨-1, h⟩ = .xWin :=
  rfl

/-- Inverse of `threeValOrderIsoSubtypeInt` on `0`. -/
@[simp, grind =]
theorem threeValOrderIsoSubtypeInt_symm_zero (h : (0 : Int) = -1 ∨ (0 : Int) = 0 ∨ (0 : Int) = 1) :
    threeValOrderIsoSubtypeInt.symm ⟨0, h⟩ = .draw :=
  rfl

/-- Inverse of `threeValOrderIsoSubtypeInt` on `1`. -/
@[simp, grind =]
theorem threeValOrderIsoSubtypeInt_symm_one (h : (1 : Int) = -1 ∨ (1 : Int) = 0 ∨ (1 : Int) = 1) :
    threeValOrderIsoSubtypeInt.symm ⟨1, h⟩ = .oWin :=
  rfl

end ThreeValSection

section TicTacToeSection

/-- Players in Tic-Tac-Toe and Anti-Tic-Tac-Toe. -/
inductive Player : Type
  | x
  | o
  deriving DecidableEq, Repr, Inhabited

namespace Player

/-- Alternate between players `x` and `o`. -/
def swap : Player → Player
  | .x => .o
  | .o => .x

/-- Swapping player `x` yields player `o`. -/
@[simp, grind =]
theorem swap_x : Player.x.swap = Player.o :=
  rfl

/-- Swapping player `o` yields player `x`. -/
@[simp, grind =]
theorem swap_o : Player.o.swap = Player.x :=
  rfl

/-- Check whether player `p` has three-in-a-row on a `3 × 3` board `b : Fin 9 → Option Player`. -/
def hasWon (b : Fin 9 → Option Player) (p : Player) : Bool :=
  (b 0 == some p && b 1 == some p && b 2 == some p) ||
  (b 3 == some p && b 4 == some p && b 5 == some p) ||
  (b 6 == some p && b 7 == some p && b 8 == some p) ||
  (b 0 == some p && b 3 == some p && b 6 == some p) ||
  (b 1 == some p && b 4 == some p && b 7 == some p) ||
  (b 2 == some p && b 5 == some p && b 8 == some p) ||
  (b 0 == some p && b 4 == some p && b 8 == some p) ||
  (b 2 == some p && b 4 == some p && b 6 == some p)

/-- Unfolding lemma for `Player.hasWon`. -/
theorem hasWon_def :
    hasWon = fun (b : Fin 9 → Option Player) (p : Player) ↦
      (b 0 == some p && b 1 == some p && b 2 == some p) ||
      (b 3 == some p && b 4 == some p && b 5 == some p) ||
      (b 6 == some p && b 7 == some p && b 8 == some p) ||
      (b 0 == some p && b 3 == some p && b 6 == some p) ||
      (b 1 == some p && b 4 == some p && b 7 == some p) ||
      (b 2 == some p && b 5 == some p && b 8 == some p) ||
      (b 0 == some p && b 4 == some p && b 8 == some p) ||
      (b 2 == some p && b 4 == some p && b 6 == some p) :=
  rfl

end Player

/-- Position state in Tic-Tac-Toe / Anti-Tic-Tac-Toe: a `3 × 3` board and the current player to
move. -/
@[ext]
structure TicTacToeState : Type where
  /-- Assignment of squares `0..8` to `none` (empty), `some .x`, or `some .o`. -/
  board : Fin 9 → Option Player
  /-- Player whose turn it is to play next. -/
  turn : Player

namespace TicTacToeState

/-- Initial empty Tic-Tac-Toe board with player X moving first. -/
def initial : TicTacToeState where
  board := fun _ ↦ none
  turn := .x

/-- Board of the initial state `TicTacToeState.initial`. -/
@[simp, grind =]
theorem initial_board : initial.board = fun _ ↦ none :=
  rfl

/-- Turn of the initial state `TicTacToeState.initial`. -/
@[simp, grind =]
theorem initial_turn : initial.turn = .x :=
  rfl

/-- Check whether at least one cell on the `3 × 3` board is empty. -/
def hasFree (s : TicTacToeState) : Bool :=
  (s.board 0 == none) || (s.board 1 == none) || (s.board 2 == none) ||
  (s.board 3 == none) || (s.board 4 == none) || (s.board 5 == none) ||
  (s.board 6 == none) || (s.board 7 == none) || (s.board 8 == none)

/-- Unfolding lemma for `TicTacToeState.hasFree`. -/
theorem hasFree_def (s : TicTacToeState) :
    s.hasFree =
      ((s.board 0 == none) || (s.board 1 == none) || (s.board 2 == none) ||
       (s.board 3 == none) || (s.board 4 == none) || (s.board 5 == none) ||
       (s.board 6 == none) || (s.board 7 == none) || (s.board 8 == none)) :=
  rfl

/-- Terminal condition: either X won, O won, or no empty cell remains. -/
def isTerminal (s : TicTacToeState) : Bool :=
  Player.hasWon s.board .x || Player.hasWon s.board .o || !s.hasFree

/-- Unfolding lemma for `TicTacToeState.isTerminal`. -/
theorem isTerminal_def (s : TicTacToeState) :
    s.isTerminal = (Player.hasWon s.board .x || Player.hasWon s.board .o || !s.hasFree) :=
  rfl

/-- Characterization of `TicTacToeState.isTerminal = true`. -/
theorem isTerminal_iff (s : TicTacToeState) :
    s.isTerminal = true ↔
      Player.hasWon s.board .x = true ∨ Player.hasWon s.board .o = true ∨ s.hasFree = false := by
  simp only [isTerminal_def, Bool.or_eq_true, Bool.not_eq_true', or_assoc]

/-- Board payoff: `xWin` (`-1`) if X has 3-in-a-row, `oWin` (`1`) if O has 3-in-a-row, and
`draw` (`0`) otherwise. -/
def boardOutcome (s : TicTacToeState) : ThreeVal :=
  if Player.hasWon s.board .x then .xWin
  else if Player.hasWon s.board .o then .oWin
  else .draw

/-- Unfolding lemma for `TicTacToeState.boardOutcome`. -/
theorem boardOutcome_def (s : TicTacToeState) :
    s.boardOutcome =
      (if Player.hasWon s.board .x then .xWin
       else if Player.hasWon s.board .o then .oWin
       else .draw) :=
  rfl

/-- Play move `i : Fin 9` for the current player and pass the turn to the opponent. -/
def play (s : TicTacToeState) (i : Fin 9) : TicTacToeState where
  board := Function.update s.board i (some s.turn)
  turn := s.turn.swap

/-- Board after playing move `i` from state `s`. -/
@[simp, grind =]
theorem play_board (s : TicTacToeState) (i : Fin 9) :
    (s.play i).board = Function.update s.board i (some s.turn) :=
  rfl

/-- Turn after playing move `i` from state `s`. -/
@[simp, grind =]
theorem play_turn (s : TicTacToeState) (i : Fin 9) :
    (s.play i).turn = s.turn.swap :=
  rfl

/-- Unfolding lemma for `TicTacToeState.play`. -/
theorem play_def (s : TicTacToeState) (i : Fin 9) :
    s.play i = ⟨Function.update s.board i (some s.turn), s.turn.swap⟩ :=
  rfl

/-- Type of available empty grid cells at state `s`. -/
def Move (s : TicTacToeState) : Type :=
  { i : Fin 9 // s.board i = none }

/-- Unfolding lemma for `TicTacToeState.Move`. -/
theorem Move_def (s : TicTacToeState) :
    Move s = { i : Fin 9 // s.board i = none } :=
  rfl

/-- Finite type instance for available legal moves `TicTacToeState.Move s`. -/
instance instFintypeMove (s : TicTacToeState) : Fintype (Move s) :=
  inferInstanceAs (Fintype { i : Fin 9 // s.board i = none })

private theorem hasFree_eq_true_iff (s : TicTacToeState) :
    s.hasFree = true ↔ ∃ i : Fin 9, s.board i = none := by
  constructor
  · intro h
    simp only [hasFree, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
    · exact ⟨4, h4⟩
    · exact ⟨5, h5⟩
    · exact ⟨6, h6⟩
    · exact ⟨7, h7⟩
    · exact ⟨8, h8⟩
  · rintro ⟨i, hi⟩
    fin_cases i <;> simp_all [hasFree]

/-- Any non-terminal Tic-Tac-Toe state has at least one available legal move. -/
theorem nonempty_move_of_isTerminal_false {s : TicTacToeState} (h : s.isTerminal = false) :
    Nonempty (Move s) := by
  simp only [isTerminal, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
  obtain ⟨i, hi⟩ := (hasFree_eq_true_iff s).mp h.2
  exact ⟨⟨i, hi⟩⟩

end TicTacToeState

/-- Auxiliary dependent type tree for Tic-Tac-Toe with at most `rem` remaining plies from state
`s`, stopping immediately when `s.isTerminal = true`. -/
def ticTacToeTreeAt : Nat → TicTacToeState → TypeTree.{0}
  | 0, _ => .empty
  | rem + 1, s =>
    match s.isTerminal with
    | true => .empty
    | false => .branch s.Move fun i ↦ ticTacToeTreeAt rem (s.play i.1)

/-- Base case of `ticTacToeTreeAt` at `0` remaining plies. -/
@[simp, grind =]
theorem ticTacToeTreeAt_zero (s : TicTacToeState) :
    ticTacToeTreeAt 0 s = .empty :=
  rfl

/-- General recursive step of `ticTacToeTreeAt` at `rem + 1` remaining plies. -/
theorem ticTacToeTreeAt_succ (rem : Nat) (s : TicTacToeState) :
    ticTacToeTreeAt (rem + 1) s =
      if s.isTerminal then .empty else .branch s.Move fun i ↦ ticTacToeTreeAt rem (s.play i.1) := by
  dsimp only [ticTacToeTreeAt]
  cases s.isTerminal <;> rfl

/-- Recursive step of `ticTacToeTreeAt` at a terminal state. -/
@[simp, grind =]
theorem ticTacToeTreeAt_succ_of_isTerminal (rem : Nat) {s : TicTacToeState}
    (hT : s.isTerminal = true) :
    ticTacToeTreeAt (rem + 1) s = .empty := by
  rw [ticTacToeTreeAt_succ]
  simp [hT]

/-- Recursive step of `ticTacToeTreeAt` at a non-terminal state. -/
@[simp, grind =]
theorem ticTacToeTreeAt_succ_of_not_isTerminal (rem : Nat) {s : TicTacToeState}
    (hT : s.isTerminal = false) :
    ticTacToeTreeAt (rem + 1) s = .branch s.Move fun i ↦ ticTacToeTreeAt rem (s.play i.1) := by
  rw [ticTacToeTreeAt_succ]
  simp [hT]

/-- Tic-Tac-Toe (and Anti-Tic-Tac-Toe) dependent type tree (`arXiv:2212.07735v1`,
Example `\label{ttt-tree}`). -/
def ticTacToeTree : TypeTree.{0} :=
  ticTacToeTreeAt 9 TicTacToeState.initial

/-- Unfolding lemma for `ticTacToeTree`. -/
theorem ticTacToeTree_def :
    ticTacToeTree = ticTacToeTreeAt 9 TicTacToeState.initial :=
  rfl

private theorem card_move_play (s : TicTacToeState) (j : s.Move) :
    Fintype.card (s.play j.1).Move = Fintype.card s.Move - 1 := by
  let _ : DecidableEq s.Move :=
    fun a b ↦ decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm
  have eMove : (s.play j.1).Move ≃ { i : s.Move // i ≠ j } :=
    { toFun := fun i ↦
        have hne : i.1 ≠ j.1 := fun h ↦ by have hi := i.2; simp [TicTacToeState.play, h] at hi
        have hi : s.board i.1 = none := by
          simpa [TicTacToeState.play, Function.update_of_ne hne] using i.2
        ⟨⟨i.1, hi⟩, fun h ↦ hne (congrArg Subtype.val h)⟩
      invFun := fun i ↦
        have hne : i.1.1 ≠ j.1 := fun h ↦ i.2 (Subtype.ext h)
        ⟨i.1.1, by simp [TicTacToeState.play, Function.update_of_ne hne, i.1.2]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have eEq : { i : s.Move // i = j } ≃ PUnit.{1} :=
    { toFun := fun _ ↦ PUnit.unit
      invFun := fun _ ↦ ⟨j, rfl⟩
      left_inv := fun ⟨_, h⟩ ↦ Subtype.ext h.symm
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr eMove, Fintype.card_subtype_compl (fun i : s.Move ↦ i = j),
    Fintype.card_congr eEq, Fintype.card_punit]

/-- At the initial board state `TicTacToeState.initial`, all `9` grid cells are available. -/
theorem ticTacToeTree_root_card : Fintype.card TicTacToeState.initial.Move = 9 := by
  have e : TicTacToeState.initial.Move ≃ Fin 9 :=
    { toFun := fun i ↦ i.1
      invFun := fun i ↦ ⟨i, rfl⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- After any legal opening move from `TicTacToeState.initial`, the second player has `8`
available moves. -/
theorem ticTacToeTree_second_card (i : TicTacToeState.initial.Move) :
    Fintype.card (TicTacToeState.initial.play i.1).Move = 8 := by
  rw [card_move_play TicTacToeState.initial i, ticTacToeTree_root_card]

private theorem isTerminal_of_card_move_eq_zero {s : TicTacToeState}
    (hFree : Fintype.card s.Move ≤ 0) : s.isTerminal = true := by
  have hEmpty : IsEmpty s.Move := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hFree)
  cases h : s.isTerminal
  · exact False.elim (hEmpty.false (Classical.choice
      (TicTacToeState.nonempty_move_of_isTerminal_false h)))
  · rfl

/-- Adding extra ply fuel `k` beyond `Fintype.card s.Move` leaves `ticTacToeTreeAt`
unchanged. -/
theorem ticTacToeTreeAt_fuel_independent (rem k : Nat) (s : TicTacToeState)
    (hFree : Fintype.card s.Move ≤ rem) :
    ticTacToeTreeAt (rem + k) s = ticTacToeTreeAt rem s := by
  induction rem generalizing s with
  | zero =>
    have hTerm := isTerminal_of_card_move_eq_zero hFree
    cases k with
    | zero => rfl
    | succ k' => simp [ticTacToeTreeAt, hTerm]
  | succ rem ih =>
    rw [Nat.succ_add]
    dsimp only [ticTacToeTreeAt]
    cases s.isTerminal
    · simp only
      congr 1
      funext i
      apply ih
      rw [card_move_play s i]
      exact Nat.sub_le_of_le_add hFree
    · rfl

/-- Extra ply fuel beyond `9` plies from `TicTacToeState.initial` does not alter `ticTacToeTree`,
proving the `9`-ply tree never truncates before a terminal state. -/
theorem ticTacToeTree_eq_ticTacToeTreeAt_add (k : Nat) :
    ticTacToeTreeAt (9 + k) TicTacToeState.initial = ticTacToeTree :=
  ticTacToeTreeAt_fuel_independent 9 k TicTacToeState.initial (le_of_eq ticTacToeTree_root_card)

/-- Outcome function defined recursively on remaining plies and game state. -/
def ticTacToeOutcomeAt : ∀ (rem : Nat) (s : TicTacToeState), Path (ticTacToeTreeAt rem s) → ThreeVal
  | 0, s, _ => s.boardOutcome
  | rem + 1, s, xs =>
    match hT : s.isTerminal with
    | true => s.boardOutcome
    | false =>
      let xs' : Path (.branch s.Move fun i ↦ ticTacToeTreeAt rem (s.play i.1)) :=
        Eq.mp (congrArg Path (by simp [ticTacToeTreeAt, hT])) xs
      ticTacToeOutcomeAt rem (s.play xs'.head.1) xs'.tail

/-- Base case of `ticTacToeOutcomeAt` at `0` remaining plies. -/
@[simp, grind =]
theorem ticTacToeOutcomeAt_zero (s : TicTacToeState) (xs : Path (ticTacToeTreeAt 0 s)) :
    ticTacToeOutcomeAt 0 s xs = s.boardOutcome :=
  rfl

/-- Recursive step of `ticTacToeOutcomeAt` at a terminal state. -/
@[simp, grind =]
theorem ticTacToeOutcomeAt_succ_of_isTerminal (rem : Nat) {s : TicTacToeState}
    (hT : s.isTerminal = true) (xs : Path (ticTacToeTreeAt (rem + 1) s)) :
    ticTacToeOutcomeAt (rem + 1) s xs = s.boardOutcome := by
  dsimp only [ticTacToeOutcomeAt]
  split
  · rfl
  · case h_2 hT' => exact absurd hT (by simp [hT'])

/-- Recursive step of `ticTacToeOutcomeAt` at a non-terminal state. -/
theorem ticTacToeOutcomeAt_succ_of_not_isTerminal (rem : Nat) {s : TicTacToeState}
    (hT : s.isTerminal = false) (xs : Path (ticTacToeTreeAt (rem + 1) s)) :
    ticTacToeOutcomeAt (rem + 1) s xs =
      let xs' : Path (.branch s.Move fun i ↦ ticTacToeTreeAt rem (s.play i.1)) :=
        Eq.mp (congrArg Path (ticTacToeTreeAt_succ_of_not_isTerminal rem hT)) xs
      ticTacToeOutcomeAt rem (s.play xs'.head.1) xs'.tail := by
  dsimp only [ticTacToeOutcomeAt]
  split
  · case h_1 hT' => exact absurd hT (by simp [hT'])
  · case h_2 hT' => rfl

/-- Outcome function `Path ticTacToeTree → ThreeVal` (`-1`, `0`, `1`). -/
def ticTacToeOutcome : Path ticTacToeTree → ThreeVal :=
  ticTacToeOutcomeAt 9 TicTacToeState.initial

/-- Unfolding lemma for `ticTacToeOutcome`. -/
theorem ticTacToeOutcome_def :
    ticTacToeOutcome = ticTacToeOutcomeAt 9 TicTacToeState.initial :=
  rfl

/-- Final board state reached by following a path in `ticTacToeTreeAt rem s`. -/
def ticTacToeFinalStateAt :
    ∀ (rem : Nat) (s : TicTacToeState), Path (ticTacToeTreeAt rem s) → TicTacToeState
  | 0, s, _ => s
  | rem + 1, s, xs =>
    match hT : s.isTerminal with
    | true => s
    | false =>
      let xs' : Path (.branch s.Move fun i ↦ ticTacToeTreeAt rem (s.play i.1)) :=
        Eq.mp (congrArg Path (by simp [ticTacToeTreeAt, hT])) xs
      ticTacToeFinalStateAt rem (s.play xs'.head.1) xs'.tail

/-- Base case of `ticTacToeFinalStateAt` at `0` remaining plies. -/
@[simp, grind =]
theorem ticTacToeFinalStateAt_zero (s : TicTacToeState) (xs : Path (ticTacToeTreeAt 0 s)) :
    ticTacToeFinalStateAt 0 s xs = s :=
  rfl

/-- Recursive step of `ticTacToeFinalStateAt` at a terminal state. -/
@[simp, grind =]
theorem ticTacToeFinalStateAt_succ_of_isTerminal (rem : Nat) {s : TicTacToeState}
    (hT : s.isTerminal = true) (xs : Path (ticTacToeTreeAt (rem + 1) s)) :
    ticTacToeFinalStateAt (rem + 1) s xs = s := by
  dsimp only [ticTacToeFinalStateAt]
  split
  · rfl
  · case h_2 hT' => exact absurd hT (by simp [hT'])

/-- Recursive step of `ticTacToeFinalStateAt` at a non-terminal state. -/
theorem ticTacToeFinalStateAt_succ_of_not_isTerminal (rem : Nat) {s : TicTacToeState}
    (hT : s.isTerminal = false) (xs : Path (ticTacToeTreeAt (rem + 1) s)) :
    ticTacToeFinalStateAt (rem + 1) s xs =
      let xs' : Path (.branch s.Move fun i ↦ ticTacToeTreeAt rem (s.play i.1)) :=
        Eq.mp (congrArg Path (ticTacToeTreeAt_succ_of_not_isTerminal rem hT)) xs
      ticTacToeFinalStateAt rem (s.play xs'.head.1) xs'.tail := by
  dsimp only [ticTacToeFinalStateAt]
  split
  · case h_1 hT' => exact absurd hT (by simp [hT'])
  · case h_2 hT' => rfl

/-- Final board state reached at the end of a path in `ticTacToeTree`. -/
def ticTacToeFinalState : Path ticTacToeTree → TicTacToeState :=
  ticTacToeFinalStateAt 9 TicTacToeState.initial

/-- Unfolding lemma for `ticTacToeFinalState`. -/
theorem ticTacToeFinalState_def :
    ticTacToeFinalState = ticTacToeFinalStateAt 9 TicTacToeState.initial :=
  rfl

private theorem ticTacToeFinalStateAt_spec :
    ∀ (rem : Nat) (s : TicTacToeState),
      Fintype.card s.Move ≤ rem →
      ∀ xs : Path (ticTacToeTreeAt rem s),
        (ticTacToeFinalStateAt rem s xs).isTerminal = true ∧
          ticTacToeOutcomeAt rem s xs = (ticTacToeFinalStateAt rem s xs).boardOutcome
  | 0, s, hFree, _ => ⟨isTerminal_of_card_move_eq_zero hFree, rfl⟩
  | rem + 1, s, hFree, xs => by
    unfold ticTacToeFinalStateAt ticTacToeOutcomeAt
    split
    · case h_1 hT => exact ⟨hT, rfl⟩
    · case h_2 hT =>
      dsimp only
      set xs' : Path (.branch s.Move fun i ↦ ticTacToeTreeAt rem (s.play i.1)) :=
        Eq.mp (congrArg Path (by simp [ticTacToeTreeAt, hT])) xs
      have hFree' : Fintype.card (s.play xs'.head.1).Move ≤ rem := by
        rw [card_move_play s xs'.head]
        exact Nat.sub_le_of_le_add hFree
      exact ticTacToeFinalStateAt_spec rem (s.play xs'.head.1) hFree' xs'.tail

/-- Every path in `ticTacToeTree` ends at a terminal board state whose `boardOutcome` agrees
with `ticTacToeOutcome`. -/
theorem ticTacToe_path_terminates :
    ∀ xs : Path ticTacToeTree,
      (ticTacToeFinalState xs).isTerminal = true ∧
        ticTacToeOutcome xs = (ticTacToeFinalState xs).boardOutcome :=
  fun xs ↦ ticTacToeFinalStateAt_spec 9 TicTacToeState.initial
    (le_of_eq ticTacToeTree_root_card) xs

/-- Alternating `min`/`max` quantifier tree over `ticTacToeTreeAt rem s`: when `anti = false`
(Tic-Tac-Toe), player X uses `minQuantifier` and player O uses `maxQuantifier`; when `anti = true`
(Anti-Tic-Tac-Toe), their quantifiers are swapped. -/
noncomputable def ticTacToeQTreeAt (anti : Bool) :
    ∀ (rem : Nat) (s : TicTacToeState), QuantifierTree ThreeVal (ticTacToeTreeAt rem s)
  | 0, _ => Structure.empty _
  | rem + 1, s =>
    match hT : s.isTerminal with
    | true =>
      Eq.mp (congrArg (QuantifierTree ThreeVal) (by simp [ticTacToeTreeAt, hT]))
        (Structure.empty _)
    | false =>
      have : Nonempty s.Move := TicTacToeState.nonempty_move_of_isTerminal_false hT
      let rootQ : Quantifier ThreeVal s.Move :=
        if (s.turn == .x) != anti then minQuantifier else maxQuantifier
      let qt : QuantifierTree ThreeVal
          (.branch s.Move fun i ↦ ticTacToeTreeAt rem (s.play i.1)) :=
        Structure.cons rootQ fun i ↦ ticTacToeQTreeAt anti rem (s.play i.1)
      Eq.mp (congrArg (QuantifierTree ThreeVal) (by simp [ticTacToeTreeAt, hT])) qt

/-- Base case of `ticTacToeQTreeAt` at `0` remaining plies. -/
@[simp, grind =]
theorem ticTacToeQTreeAt_zero (anti : Bool) (s : TicTacToeState) :
    ticTacToeQTreeAt anti 0 s = Structure.empty _ :=
  rfl

/-- Recursive step of `ticTacToeQTreeAt` at a terminal state. -/
theorem ticTacToeQTreeAt_succ_of_isTerminal (anti : Bool) (rem : Nat) {s : TicTacToeState}
    (hT : s.isTerminal = true) :
    ticTacToeQTreeAt anti (rem + 1) s =
      Eq.mp (congrArg (QuantifierTree ThreeVal)
        (ticTacToeTreeAt_succ_of_isTerminal rem hT).symm) (Structure.empty _) := by
  dsimp only [ticTacToeQTreeAt]
  split
  · rfl
  · case h_2 hT' => exact absurd hT (by simp [hT'])

/-- Recursive step of `ticTacToeQTreeAt` at a non-terminal state. -/
theorem ticTacToeQTreeAt_succ_of_not_isTerminal (anti : Bool) (rem : Nat) {s : TicTacToeState}
    (hT : s.isTerminal = false) :
    ticTacToeQTreeAt anti (rem + 1) s =
      (have : Nonempty s.Move := TicTacToeState.nonempty_move_of_isTerminal_false hT
      let rootQ : Quantifier ThreeVal s.Move :=
        if (s.turn == .x) != anti then minQuantifier else maxQuantifier
      let qt : QuantifierTree ThreeVal
          (.branch s.Move fun i ↦ ticTacToeTreeAt rem (s.play i.1)) :=
        Structure.cons rootQ fun i ↦ ticTacToeQTreeAt anti rem (s.play i.1)
      Eq.mp (congrArg (QuantifierTree ThreeVal)
        (ticTacToeTreeAt_succ_of_not_isTerminal rem hT).symm) qt) := by
  dsimp only [ticTacToeQTreeAt]
  split
  · case h_1 hT' => exact absurd hT (by simp [hT'])
  · rfl

/-- Tic-Tac-Toe quantifier tree (`arXiv:2212.07735v1`, Example `\label{ttt-q-tree}`): alternating
`min` and `max` starting with `min` at the root. -/
noncomputable def ticTacToeQTree : QuantifierTree ThreeVal ticTacToeTree :=
  ticTacToeQTreeAt false 9 TicTacToeState.initial

/-- Unfolding lemma for `ticTacToeQTree`. -/
theorem ticTacToeQTree_def :
    ticTacToeQTree = ticTacToeQTreeAt false 9 TicTacToeState.initial :=
  rfl

/-- Anti-Tic-Tac-Toe quantifier tree (`arXiv:2212.07735v1`, Example `\label{def:anti-ttt-game}`):
alternating `max` and `min` starting with `max` at the root. -/
noncomputable def antiTicTacToeQTree : QuantifierTree ThreeVal ticTacToeTree :=
  ticTacToeQTreeAt true 9 TicTacToeState.initial

/-- Unfolding lemma for `antiTicTacToeQTree`. -/
theorem antiTicTacToeQTree_def :
    antiTicTacToeQTree = ticTacToeQTreeAt true 9 TicTacToeState.initial :=
  rfl

/-- Alternating `argmin`/`argmax` selection function tree over `ticTacToeTreeAt rem s`. -/
noncomputable def ticTacToeSTreeAt (anti : Bool) :
    ∀ (rem : Nat) (s : TicTacToeState), SelectionTree ThreeVal (ticTacToeTreeAt rem s)
  | 0, _ => Structure.empty _
  | rem + 1, s =>
    match hT : s.isTerminal with
    | true =>
      Eq.mp (congrArg (SelectionTree ThreeVal) (by simp [ticTacToeTreeAt, hT]))
        (Structure.empty _)
    | false =>
      have : Nonempty s.Move := TicTacToeState.nonempty_move_of_isTerminal_false hT
      let rootS : Selection ThreeVal s.Move :=
        if (s.turn == .x) != anti then argminSelection else argmaxSelection
      let st : SelectionTree ThreeVal
          (.branch s.Move fun i ↦ ticTacToeTreeAt rem (s.play i.1)) :=
        Structure.cons rootS fun i ↦ ticTacToeSTreeAt anti rem (s.play i.1)
      Eq.mp (congrArg (SelectionTree ThreeVal) (by simp [ticTacToeTreeAt, hT])) st

/-- Base case of `ticTacToeSTreeAt` at `0` remaining plies. -/
@[simp, grind =]
theorem ticTacToeSTreeAt_zero (anti : Bool) (s : TicTacToeState) :
    ticTacToeSTreeAt anti 0 s = Structure.empty _ :=
  rfl

/-- Recursive step of `ticTacToeSTreeAt` at a terminal state. -/
theorem ticTacToeSTreeAt_succ_of_isTerminal (anti : Bool) (rem : Nat) {s : TicTacToeState}
    (hT : s.isTerminal = true) :
    ticTacToeSTreeAt anti (rem + 1) s =
      Eq.mp (congrArg (SelectionTree ThreeVal)
        (ticTacToeTreeAt_succ_of_isTerminal rem hT).symm) (Structure.empty _) := by
  dsimp only [ticTacToeSTreeAt]
  split
  · rfl
  · case h_2 hT' => exact absurd hT (by simp [hT'])

/-- Recursive step of `ticTacToeSTreeAt` at a non-terminal state. -/
theorem ticTacToeSTreeAt_succ_of_not_isTerminal (anti : Bool) (rem : Nat) {s : TicTacToeState}
    (hT : s.isTerminal = false) :
    ticTacToeSTreeAt anti (rem + 1) s =
      (have : Nonempty s.Move := TicTacToeState.nonempty_move_of_isTerminal_false hT
      let rootS : Selection ThreeVal s.Move :=
        if (s.turn == .x) != anti then argminSelection else argmaxSelection
      let st : SelectionTree ThreeVal
          (.branch s.Move fun i ↦ ticTacToeTreeAt rem (s.play i.1)) :=
        Structure.cons rootS fun i ↦ ticTacToeSTreeAt anti rem (s.play i.1)
      Eq.mp (congrArg (SelectionTree ThreeVal)
        (ticTacToeTreeAt_succ_of_not_isTerminal rem hT).symm) st) := by
  dsimp only [ticTacToeSTreeAt]
  split
  · case h_1 hT' => exact absurd hT (by simp [hT'])
  · rfl

/-- Tic-Tac-Toe selection function tree (`arXiv:2212.07735v1`, Example `\label{ttt-s-tree}`). -/
noncomputable def ticTacToeSTree : SelectionTree ThreeVal ticTacToeTree :=
  ticTacToeSTreeAt false 9 TicTacToeState.initial

/-- Unfolding lemma for `ticTacToeSTree`. -/
theorem ticTacToeSTree_def :
    ticTacToeSTree = ticTacToeSTreeAt false 9 TicTacToeState.initial :=
  rfl

/-- Anti-Tic-Tac-Toe selection function tree. -/
noncomputable def antiTicTacToeSTree : SelectionTree ThreeVal ticTacToeTree :=
  ticTacToeSTreeAt true 9 TicTacToeState.initial

/-- Unfolding lemma for `antiTicTacToeSTree`. -/
theorem antiTicTacToeSTree_def :
    antiTicTacToeSTree = ticTacToeSTreeAt true 9 TicTacToeState.initial :=
  rfl

private theorem attains_eq_mp {t₁ t₂ : TypeTree.{0}} {h₁ h₂ : t₁ = t₂}
    {εt : SelectionTree ThreeVal t₁} {φt : QuantifierTree ThreeVal t₁}
    (hAtt : SelectionTree.Attains εt φt) :
    SelectionTree.Attains
      (Eq.mp (congrArg (SelectionTree ThreeVal) h₁) εt)
      (Eq.mp (congrArg (QuantifierTree ThreeVal) h₂) φt) := by
  subst h₁
  exact hAtt

private theorem ticTacToeSTreeAt_attains (anti : Bool) :
    ∀ (rem : Nat) (s : TicTacToeState),
      SelectionTree.Attains (ticTacToeSTreeAt anti rem s) (ticTacToeQTreeAt anti rem s)
  | 0, _ => trivial
  | rem + 1, s => by
    dsimp only [ticTacToeSTreeAt, ticTacToeQTreeAt]
    split
    · case h_1 hT =>
        exact attains_eq_mp (h₁ := by simp [ticTacToeTreeAt, hT])
          (h₂ := by simp [ticTacToeTreeAt, hT]) trivial
    · case h_2 hT =>
        have : Nonempty s.Move := TicTacToeState.nonempty_move_of_isTerminal_false hT
        refine attains_eq_mp (h₁ := by simp [ticTacToeTreeAt, hT])
          (h₂ := by simp [ticTacToeTreeAt, hT]) ?_
        rw [SelectionTree.attains_cons_iff]
        refine ⟨?_, fun i ↦ ticTacToeSTreeAt_attains anti rem (s.play i.1)⟩
        by_cases hc : ((s.turn == .x) != anti) = true
        · simp only [hc, ↓reduceIte]
          exact argminSelection_attains_minQuantifier
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          exact argmaxSelection_attains_maxQuantifier

/-- The Tic-Tac-Toe selection function tree attains the Tic-Tac-Toe quantifier tree
(`arXiv:2212.07735v1`). -/
theorem ticTacToeSTree_attains :
    SelectionTree.Attains ticTacToeSTree ticTacToeQTree :=
  ticTacToeSTreeAt_attains false 9 TicTacToeState.initial

/-- The Anti-Tic-Tac-Toe selection function tree attains the Anti-Tic-Tac-Toe quantifier tree. -/
theorem antiTicTacToeSTree_attains :
    SelectionTree.Attains antiTicTacToeSTree antiTicTacToeQTree :=
  ticTacToeSTreeAt_attains true 9 TicTacToeState.initial

/-- Converting `ticTacToeSTree` to a quantifier tree recovers `ticTacToeQTree`. -/
theorem toQuantifierTree_ticTacToeSTree :
    SelectionTree.toQuantifierTree ticTacToeSTree = ticTacToeQTree :=
  (SelectionTree.attains_iff_toQuantifierTree_eq ticTacToeSTree ticTacToeQTree).mp
    ticTacToeSTree_attains

/-- Converting `antiTicTacToeSTree` to a quantifier tree recovers `antiTicTacToeQTree`. -/
theorem toQuantifierTree_antiTicTacToeSTree :
    SelectionTree.toQuantifierTree antiTicTacToeSTree = antiTicTacToeQTree :=
  (SelectionTree.attains_iff_toQuantifierTree_eq antiTicTacToeSTree antiTicTacToeQTree).mp
    antiTicTacToeSTree_attains

/-- Higher-order game of Tic-Tac-Toe (`arXiv:2212.07735v1`, Example `\label{def:ttt-game}`). -/
noncomputable def ticTacToeGame : Game ticTacToeTree ThreeVal where
  outcome := ticTacToeOutcome
  quantifiers := ticTacToeQTree

/-- Outcome function of `ticTacToeGame`. -/
@[simp, grind =]
theorem ticTacToeGame_outcome : ticTacToeGame.outcome = ticTacToeOutcome :=
  rfl

/-- Quantifier tree of `ticTacToeGame`. -/
@[simp, grind =]
theorem ticTacToeGame_quantifiers : ticTacToeGame.quantifiers = ticTacToeQTree :=
  rfl

/-- Higher-order game of Anti-Tic-Tac-Toe (`arXiv:2212.07735v1`,
Example `\label{def:anti-ttt-game}`). -/
noncomputable def antiTicTacToeGame : Game ticTacToeTree ThreeVal where
  outcome := ticTacToeOutcome
  quantifiers := antiTicTacToeQTree

/-- Outcome function of `antiTicTacToeGame`. -/
@[simp, grind =]
theorem antiTicTacToeGame_outcome : antiTicTacToeGame.outcome = ticTacToeOutcome :=
  rfl

/-- Quantifier tree of `antiTicTacToeGame`. -/
@[simp, grind =]
theorem antiTicTacToeGame_quantifiers : antiTicTacToeGame.quantifiers = antiTicTacToeQTree :=
  rfl

/-- Optimal strategy for Tic-Tac-Toe computed from `ticTacToeSTree` (`arXiv:2212.07735v1`). -/
theorem ticTacToe_strategy_isOptimal :
    ticTacToeGame.IsOptimal (SelectionTree.strategy ticTacToeSTree ticTacToeOutcome) :=
  Game.isOptimal_strategy_of_attains ticTacToeSTree_attains

/-- Optimal strategy for Anti-Tic-Tac-Toe computed from `antiTicTacToeSTree`. -/
theorem antiTicTacToe_strategy_isOptimal :
    antiTicTacToeGame.IsOptimal (SelectionTree.strategy antiTicTacToeSTree ticTacToeOutcome) :=
  Game.isOptimal_strategy_of_attains antiTicTacToeSTree_attains

end TicTacToeSection

end Papers.arxiv_2212_07735
