module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Gurvich, Mariya Naumova, "On
   Nash-Solvability of Finite Two-Person Tight Vector Game Forms", arXiv:2204.10241 (v1),
   https://arxiv.org/abs/2204.10241. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.ZeroSum

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Section 1: Nash-Solvability of Tight Game Forms

This module formalizes Section 1 (Subsections 1.1, 1.2, 1.4, 1.5, and 1.6, together with the
injectivity characterization of Remark 4) of Vladimir Gurvich and Mariya Naumova, *On
Nash-Solvability of Finite Two-Person Tight Vector Game Forms* (`arXiv:2204.10241v1`):

- **Subsections 1.1 & 1.2 (Game forms, rewards, Nash equilibria, and solvability classes)**:
  two-player normal-form game forms `g : X → Y → O`, induced strategic-form payoff profile
  `gameFormPayoff`, pure-strategy Nash equilibria `IsNashEquilibrium` (bridged directly to
  `GameTheory.IsNashEquilibrium` and `GameTheory.IsBestResponse` on `GameTheory.twoPlayerProfile`),
  zero-sum saddle points `IsZeroSumSaddlePoint` (bridged to Mathlib's `IsSaddlePointOn` and
  `GameTheory.zeroSumPayoff`), win-lose rewards `IsWinLoseReward`, and the three solvability
  predicates `IsNashSolvable`, `IsZeroSumSolvable`, and `IsWinLoseSolvable`, with immediate
  implications `(i) → (ii) → (iii)`.
- **Subsection 1.4 (Basic strategies, simple situations, and rectangular game forms)**:
  strategy supports `rowSupport` and `colSupport`, pairwise support intersection
  `rowSupport_inter_colSupport_nonempty`, basic (inclusion-minimal) strategies `IsBasicRow` and
  `IsBasicCol` (together with literal inclusion-maximal predicates `IsMaximalSupportRow` and
  `IsMaximalSupportCol` for the Section 1.4 wording comparison), simple situations
  `IsSimpleSituation`, rectangular game forms `IsRectangular`, box-filling fibers `FillsBox`, and
  the equivalence `isRectangular_iff_forall_fillsBox`.
- **Subsection 1.5 (Tight game forms and hypergraph duality)**:
  response-strategy graph images `bobGraphImg` and `aliceGraphImg`, tightness condition `(j)`
  (`IsTight`), constant-response conditions `(jjA)` (`IsTightJJA`) and `(jjB)` (`IsTightJJB`),
  hypergraph-transversal conditions `(jjjA)` (`IsTightJJJA`), `(jjjB)` (`IsTightJJJB`), and `(jjj)`
  (`IsHypergraphDual`), and their complete 6-way equivalence.
- **Subsection 1.6 (Equivalence of tightness and solvability, and lexicographically safe NE)**:
  the implication `(iii) → (iv)` (`IsWinLoseSolvable.isTight`), `(iv) → (ii)`
  (`IsTight.isZeroSumSolvable`), the strengthened Gurvich–Naumova lexicographically safe simple
  basic Nash equilibrium theorem (`IsTight.exists_lexSafe_simple_basic_isNashEquilibrium`,
  `IsTight.exists_simple_basic_isNashEquilibrium`, `IsTight.isNashSolvable`), the full 4-way
  equivalence `(i) ↔ (ii) ↔ (iii) ↔ (iv)`, and the injectivity characterization from Remark 4
  (`isTight_of_injective_iff_subsingleton`).

## Main declarations

- `Papers.«arxiv-2204.10241».gameFormPayoff`, `Papers.«arxiv-2204.10241».IsNashEquilibrium`,
  `Papers.«arxiv-2204.10241».IsNashSolvable`, `Papers.«arxiv-2204.10241».IsZeroSumSolvable`,
  `Papers.«arxiv-2204.10241».IsWinLoseSolvable`
- `Papers.«arxiv-2204.10241».rowSupport`, `Papers.«arxiv-2204.10241».colSupport`,
  `Papers.«arxiv-2204.10241».IsBasicRow`, `Papers.«arxiv-2204.10241».IsBasicCol`,
  `Papers.«arxiv-2204.10241».IsSimpleSituation`, `Papers.«arxiv-2204.10241».IsRectangular`,
  `Papers.«arxiv-2204.10241».FillsBox`,
  `Papers.«arxiv-2204.10241».isRectangular_iff_forall_fillsBox`
- `Papers.«arxiv-2204.10241».IsTight`, `Papers.«arxiv-2204.10241».IsTightJJA`,
  `Papers.«arxiv-2204.10241».IsTightJJB`, `Papers.«arxiv-2204.10241».IsTightJJJA`,
  `Papers.«arxiv-2204.10241».IsTightJJJB`, `Papers.«arxiv-2204.10241».IsHypergraphDual`
- `Papers.«arxiv-2204.10241».IsTight.exists_lexSafe_simple_basic_isNashEquilibrium`,
  `Papers.«arxiv-2204.10241».isNashSolvable_iff_isTight`,
  `Papers.«arxiv-2204.10241».isTight_of_injective_iff_subsingleton`
-/

@[expose] public section

namespace Papers.arxiv_2204_10241

open Finset Function GameTheory

/-! ### Subsections 1.1 & 1.2: Game Forms, Rewards, Nash Equilibria, and Solvability -/

section GameFormsAndSolvability

universe u
variable {X Y O : Type*}

/-- Two-player strategic-form payoff profile on `GameTheory.twoPlayerSpace X' Y'` induced by a game
form `g : X' → Y' → O` and reward functions `rA rB : O → ℝ` for Alice (player `0`) and Bob
(player `1`). -/
def gameFormPayoff {X' Y' : Type u} (g : X' → Y' → O) (rA rB : O → ℝ) :
    Fin 2 → (∀ j, twoPlayerSpace X' Y' j) → ℝ :=
  Fin.cases (fun p ↦ rA (g (p 0) (p 1))) (fun _ p ↦ rB (g (p 0) (p 1)))

theorem gameFormPayoff_def {X' Y' : Type u} (g : X' → Y' → O) (rA rB : O → ℝ) :
    gameFormPayoff g rA rB =
      Fin.cases (fun p ↦ rA (g (p 0) (p 1))) (fun _ p ↦ rB (g (p 0) (p 1))) :=
  rfl

@[simp, grind =]
theorem gameFormPayoff_zero {X' Y' : Type u} (g : X' → Y' → O) (rA rB : O → ℝ)
    (p : ∀ j, twoPlayerSpace X' Y' j) :
    gameFormPayoff g rA rB 0 p = rA (g (p 0) (p 1)) :=
  rfl

@[simp, grind =]
theorem gameFormPayoff_one {X' Y' : Type u} (g : X' → Y' → O) (rA rB : O → ℝ)
    (p : ∀ j, twoPlayerSpace X' Y' j) :
    gameFormPayoff g rA rB 1 p = rB (g (p 0) (p 1)) :=
  rfl

/-- Strategy `x ∈ X` of Alice is a best response to Bob's strategy `y ∈ Y` in game `(g, rA, rB)` if
`rA (g x' y) ≤ rA (g x y)` for all `x' ∈ X`. -/
def IsAliceBestResponse (g : X → Y → O) (rA : O → ℝ) (y : Y) (x : X) : Prop :=
  ∀ x' : X, rA (g x' y) ≤ rA (g x y)

theorem isAliceBestResponse_def (g : X → Y → O) (rA : O → ℝ) (y : Y) (x : X) :
    IsAliceBestResponse g rA y x = (∀ x' : X, rA (g x' y) ≤ rA (g x y)) :=
  rfl

@[simp, grind =]
theorem isAliceBestResponse_iff {g : X → Y → O} {rA : O → ℝ} {y : Y} {x : X} :
    IsAliceBestResponse g rA y x ↔ ∀ x' : X, rA (g x' y) ≤ rA (g x y) :=
  Iff.rfl

/-- Strategy `y ∈ Y` of Bob is a best response to Alice's strategy `x ∈ X` in game `(g, rA, rB)` if
`rB (g x y') ≤ rB (g x y)` for all `y' ∈ Y`. -/
def IsBobBestResponse (g : X → Y → O) (rB : O → ℝ) (x : X) (y : Y) : Prop :=
  ∀ y' : Y, rB (g x y') ≤ rB (g x y)

theorem isBobBestResponse_def (g : X → Y → O) (rB : O → ℝ) (x : X) (y : Y) :
    IsBobBestResponse g rB x y = (∀ y' : Y, rB (g x y') ≤ rB (g x y)) :=
  rfl

@[simp, grind =]
theorem isBobBestResponse_iff {g : X → Y → O} {rB : O → ℝ} {x : X} {y : Y} :
    IsBobBestResponse g rB x y ↔ ∀ y' : Y, rB (g x y') ≤ rB (g x y) :=
  Iff.rfl

/-- A situation `(x, y) ∈ X × Y` is a pure-strategy **Nash equilibrium** (NE) of the finite
two-person normal-form game `(g, rA, rB)` if `rA (g x' y) ≤ rA (g x y)` for all `x' ∈ X` and
`rB (g x y') ≤ rB (g x y)` for all `y' ∈ Y` (Section 1.2, lines 216–221). -/
def IsNashEquilibrium (g : X → Y → O) (rA rB : O → ℝ) (x : X) (y : Y) : Prop :=
  (∀ x' : X, rA (g x' y) ≤ rA (g x y)) ∧ ∀ y' : Y, rB (g x y') ≤ rB (g x y)

theorem isNashEquilibrium_def (g : X → Y → O) (rA rB : O → ℝ) (x : X) (y : Y) :
    IsNashEquilibrium g rA rB x y =
      ((∀ x' : X, rA (g x' y) ≤ rA (g x y)) ∧ ∀ y' : Y, rB (g x y') ≤ rB (g x y)) :=
  rfl

@[simp, grind =]
theorem isNashEquilibrium_iff {g : X → Y → O} {rA rB : O → ℝ} {x : X} {y : Y} :
    IsNashEquilibrium g rA rB x y ↔
      (∀ x' : X, rA (g x' y) ≤ rA (g x y)) ∧ ∀ y' : Y, rB (g x y') ≤ rB (g x y) :=
  Iff.rfl

/-- Equivalent reformulation of Nash equilibrium via mutual best responses: `(x, y)` is a NE if and
only if `y` is a best response for `x` and `x` is a best response for `y` (Section 1.2,
line 230). -/
theorem isNashEquilibrium_iff_bestResponse {g : X → Y → O} {rA rB : O → ℝ} {x : X} {y : Y} :
    IsNashEquilibrium g rA rB x y ↔
      IsBobBestResponse g rB x y ∧ IsAliceBestResponse g rA y x :=
  and_comm

/-- Bridge between `IsNashEquilibrium g rA rB x y` and `GameTheory.IsNashEquilibrium` on
`GameTheory.twoPlayerProfile x y`. -/
theorem isNashEquilibrium_iff_gameTheory {X' Y' : Type u} {g : X' → Y' → O} {rA rB : O → ℝ}
    {x : X'} {y : Y'} :
    IsNashEquilibrium g rA rB x y ↔
      GameTheory.IsNashEquilibrium (gameFormPayoff g rA rB) (twoPlayerProfile x y) := by
  rw [GameTheory.isNashEquilibrium_iff, Fin.forall_fin_two]
  simp only [IsNashEquilibrium, gameFormPayoff_zero, gameFormPayoff_one, twoPlayerProfile_zero,
    twoPlayerProfile_one, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  rfl

/-- A situation `(x, y) ∈ X × Y` is a **saddle point** of the zero-sum game `(g, r, -r)` (where
Alice maximizes `r` and Bob minimizes `r`, equivalently maximizes `-r`) if
`r (g x' y) ≤ r (g x y) ≤ r (g x y')` for all `x' ∈ X` and `y' ∈ Y` (Section 1.2,
lines 244–250). -/
def IsZeroSumSaddlePoint (g : X → Y → O) (r : O → ℝ) (x : X) (y : Y) : Prop :=
  (∀ x' : X, r (g x' y) ≤ r (g x y)) ∧ ∀ y' : Y, r (g x y) ≤ r (g x y')

theorem isZeroSumSaddlePoint_def (g : X → Y → O) (r : O → ℝ) (x : X) (y : Y) :
    IsZeroSumSaddlePoint g r x y =
      ((∀ x' : X, r (g x' y) ≤ r (g x y)) ∧ ∀ y' : Y, r (g x y) ≤ r (g x y')) :=
  rfl

@[simp, grind =]
theorem isZeroSumSaddlePoint_iff {g : X → Y → O} {r : O → ℝ} {x : X} {y : Y} :
    IsZeroSumSaddlePoint g r x y ↔
      (∀ x' : X, r (g x' y) ≤ r (g x y)) ∧ ∀ y' : Y, r (g x y) ≤ r (g x y') :=
  Iff.rfl

/-- A situation `(x, y)` is a zero-sum saddle point of `(g, r)` if and only if it is a Nash
equilibrium of `(g, r, -r)`. -/
theorem isZeroSumSaddlePoint_iff_isNashEquilibrium {g : X → Y → O} {r : O → ℝ} {x : X} {y : Y} :
    IsZeroSumSaddlePoint g r x y ↔ IsNashEquilibrium g r (fun o ↦ -r o) x y := by
  simp [IsZeroSumSaddlePoint, IsNashEquilibrium, neg_le_neg_iff]

/-- Bridge between `IsZeroSumSaddlePoint g r x y` and Mathlib's `IsSaddlePointOn` (with Bob as the
minimizer of `(y, x) ↦ r (g x y)` and Alice as the maximizer). -/
theorem isZeroSumSaddlePoint_iff_isSaddlePointOn {g : X → Y → O} {r : O → ℝ} {x : X} {y : Y} :
    IsZeroSumSaddlePoint g r x y ↔
      IsSaddlePointOn Set.univ Set.univ (fun y' x' ↦ r (g x' y')) y x := by
  rw [isZeroSumSaddlePoint_iff]
  refine ⟨fun ⟨hA, hB⟩ y' _ x' _ ↦ (hA x').trans (hB y'),
    fun hs ↦ ⟨fun x' ↦ hs y trivial x' trivial, fun y' ↦ hs y' trivial x trivial⟩⟩

/-- A reward function `r : O → ℝ` is a **win-lose reward** if it takes only the values `1` and `-1`
(Section 1.2, lines 247–248). -/
def IsWinLoseReward (r : O → ℝ) : Prop :=
  ∀ o : O, r o = 1 ∨ r o = -1

theorem isWinLoseReward_def (r : O → ℝ) :
    IsWinLoseReward r = (∀ o : O, r o = 1 ∨ r o = -1) :=
  rfl

@[simp, grind =]
theorem isWinLoseReward_iff {r : O → ℝ} :
    IsWinLoseReward r ↔ ∀ o : O, r o = 1 ∨ r o = -1 :=
  Iff.rfl

/-- Property `(i)`: A game form `g : X → Y → O` is **Nash-solvable** (NS) if the game `(g, rA, rB)`
has a pure-strategy Nash equilibrium for every pair of reward functions `rA rB : O → ℝ`
(Section 1.2, lines 238–240). -/
def IsNashSolvable (g : X → Y → O) : Prop :=
  ∀ rA rB : O → ℝ, ∃ x : X, ∃ y : Y, IsNashEquilibrium g rA rB x y

theorem isNashSolvable_def (g : X → Y → O) :
    IsNashSolvable g = ∀ rA rB : O → ℝ, ∃ x : X, ∃ y : Y, IsNashEquilibrium g rA rB x y :=
  rfl

@[simp, grind =]
theorem isNashSolvable_iff {g : X → Y → O} :
    IsNashSolvable g ↔ ∀ rA rB : O → ℝ, ∃ x : X, ∃ y : Y, IsNashEquilibrium g rA rB x y :=
  Iff.rfl

/-- Property `(ii)`: A game form `g : X → Y → O` is **zero-sum-solvable** if the zero-sum game
`(g, r, -r)` has a saddle point for every reward function `r : O → ℝ` (Section 1.2,
lines 241–246). -/
def IsZeroSumSolvable (g : X → Y → O) : Prop :=
  ∀ r : O → ℝ, ∃ x : X, ∃ y : Y, IsZeroSumSaddlePoint g r x y

theorem isZeroSumSolvable_def (g : X → Y → O) :
    IsZeroSumSolvable g = ∀ r : O → ℝ, ∃ x : X, ∃ y : Y, IsZeroSumSaddlePoint g r x y :=
  rfl

@[simp, grind =]
theorem isZeroSumSolvable_iff {g : X → Y → O} :
    IsZeroSumSolvable g ↔ ∀ r : O → ℝ, ∃ x : X, ∃ y : Y, IsZeroSumSaddlePoint g r x y :=
  Iff.rfl

/-- Equivalent formulation of `IsZeroSumSolvable g` over all reward pairs `(rA, rB)` satisfying
`rA + rB ≡ 0` (Section 1.2, lines 244–246). -/
theorem isZeroSumSolvable_iff_forall_add_eq_zero {g : X → Y → O} :
    IsZeroSumSolvable g ↔
      ∀ rA rB : O → ℝ, (∀ o, rA o + rB o = 0) →
        ∃ x : X, ∃ y : Y, IsNashEquilibrium g rA rB x y := by
  constructor
  · intro h rA rB hzero
    obtain ⟨x, y, hxy⟩ := h rA
    refine ⟨x, y, ?_⟩
    have hrB : rB = fun o ↦ -rA o := funext fun o ↦ eq_neg_of_add_eq_zero_right (hzero o)
    rwa [hrB, ← isZeroSumSaddlePoint_iff_isNashEquilibrium]
  · intro h r
    obtain ⟨x, y, hxy⟩ := h r (fun o ↦ -r o) (fun o ↦ add_neg_cancel (r o))
    exact ⟨x, y, isZeroSumSaddlePoint_iff_isNashEquilibrium.mpr hxy⟩

/-- Property `(iii)`: A game form `g : X → Y → O` is **win-lose-solvable** if the win-lose game
`(g, r, -r)` has a saddle point for every win-lose reward `r : O → ℝ` taking values in `{-1, 1}`
(Section 1.2, lines 243–248). -/
def IsWinLoseSolvable (g : X → Y → O) : Prop :=
  ∀ r : O → ℝ, IsWinLoseReward r → ∃ x : X, ∃ y : Y, IsZeroSumSaddlePoint g r x y

theorem isWinLoseSolvable_def (g : X → Y → O) :
    IsWinLoseSolvable g =
      ∀ r : O → ℝ, IsWinLoseReward r → ∃ x : X, ∃ y : Y, IsZeroSumSaddlePoint g r x y :=
  rfl

@[simp, grind =]
theorem isWinLoseSolvable_iff {g : X → Y → O} :
    IsWinLoseSolvable g ↔
      ∀ r : O → ℝ, IsWinLoseReward r → ∃ x : X, ∃ y : Y, IsZeroSumSaddlePoint g r x y :=
  Iff.rfl

/-- Implication `(i) ⇒ (ii)`: Nash-solvability implies zero-sum-solvability (Section 1.2, line 254,
and Section 1.6, line 518). -/
theorem IsNashSolvable.isZeroSumSolvable {g : X → Y → O} (h : IsNashSolvable g) :
    IsZeroSumSolvable g := fun r ↦ by
  obtain ⟨x, y, hxy⟩ := h r (fun o ↦ -r o)
  exact ⟨x, y, isZeroSumSaddlePoint_iff_isNashEquilibrium.mpr hxy⟩

/-- Implication `(ii) ⇒ (iii)`: zero-sum-solvability implies win-lose-solvability (Section 1.2,
line 254, and Section 1.6, line 518). -/
theorem IsZeroSumSolvable.isWinLoseSolvable {g : X → Y → O} (h : IsZeroSumSolvable g) :
    IsWinLoseSolvable g := fun r _ ↦ h r

end GameFormsAndSolvability

/-! ### Subsection 1.4: Basic Strategies, Simple Situations, and Rectangular Game Forms -/

section SupportsAndRectangularity

variable {X Y O : Type*}

/-- The **support** `g(x) = {g(x, y) | y ∈ Y}` of Alice's strategy `x ∈ X` (Section 1.4,
line 393). -/
def rowSupport (g : X → Y → O) (x : X) : Set O :=
  Set.range (g x)

theorem rowSupport_def (g : X → Y → O) (x : X) :
    rowSupport g x = Set.range (g x) :=
  rfl

@[simp, grind =]
theorem mem_rowSupport_iff {g : X → Y → O} {x : X} {o : O} :
    o ∈ rowSupport g x ↔ ∃ y : Y, g x y = o :=
  Iff.rfl

/-- The **support** `g(y) = {g(x, y) | x ∈ X}` of Bob's strategy `y ∈ Y` (Section 1.4,
line 393). -/
def colSupport (g : X → Y → O) (y : Y) : Set O :=
  Set.range (fun x ↦ g x y)

theorem colSupport_def (g : X → Y → O) (y : Y) :
    colSupport g y = Set.range (fun x ↦ g x y) :=
  rfl

@[simp, grind =]
theorem mem_colSupport_iff {g : X → Y → O} {y : Y} {o : O} :
    o ∈ colSupport g y ↔ ∃ x : X, g x y = o :=
  Iff.rfl

/-- For every situation `(x, y)`, the outcome `g x y` belongs to `g(x) ∩ g(y)` (Section 1.5,
line 492). -/
theorem apply_mem_rowSupport_inter_colSupport (g : X → Y → O) (x : X) (y : Y) :
    g x y ∈ rowSupport g x ∩ colSupport g y :=
  ⟨⟨y, rfl⟩, ⟨x, rfl⟩⟩

/-- The supports of any two strategies `x ∈ X` and `y ∈ Y` intersect: `g(x) ∩ g(y) ≠ ∅`
(Section 1.5, line 492). -/
theorem rowSupport_inter_colSupport_nonempty (g : X → Y → O) (x : X) (y : Y) :
    (rowSupport g x ∩ colSupport g y).Nonempty :=
  ⟨g x y, apply_mem_rowSupport_inter_colSupport g x y⟩

/-- Strategy `x ∈ X` of Alice is **basic** (or **minimal**) if its support `g(x)` does not contain
the support `g(x')` of any strategy `x' ∈ X` as a proper subset: `¬ ∃ x', g(x') ⊂ g(x)`
(Section 1.4, line 396; see `README.md#formalization-notes` for the subset/superset phrasing on line
396 vs. the example
`g_6` on line 397 and Section 1.6, line 556). -/
def IsBasicRow (g : X → Y → O) (x : X) : Prop :=
  ¬ ∃ x' : X, rowSupport g x' ⊂ rowSupport g x

theorem isBasicRow_def (g : X → Y → O) (x : X) :
    IsBasicRow g x = ¬ ∃ x' : X, rowSupport g x' ⊂ rowSupport g x :=
  rfl

@[simp, grind =]
theorem isBasicRow_iff {g : X → Y → O} {x : X} :
    IsBasicRow g x ↔ ∀ x' : X, ¬ (rowSupport g x' ⊂ rowSupport g x) :=
  not_exists

/-- Strategy `y ∈ Y` of Bob is **basic** (or **minimal**) if its support `g(y)` does not contain
the support `g(y')` of any strategy `y' ∈ Y` as a proper subset: `¬ ∃ y', g(y') ⊂ g(y)`
(Section 1.4, line 396). -/
def IsBasicCol (g : X → Y → O) (y : Y) : Prop :=
  ¬ ∃ y' : Y, colSupport g y' ⊂ colSupport g y

theorem isBasicCol_def (g : X → Y → O) (y : Y) :
    IsBasicCol g y = ¬ ∃ y' : Y, colSupport g y' ⊂ colSupport g y :=
  rfl

@[simp, grind =]
theorem isBasicCol_iff {g : X → Y → O} {y : Y} :
    IsBasicCol g y ↔ ∀ y' : Y, ¬ (colSupport g y' ⊂ colSupport g y) :=
  not_exists

/-- Literal inclusion-maximal row support predicate (`¬ ∃ x', g(x) ⊂ g(x')`), recorded to verify the
subset vs. superset wording comparison on `g_6` in Section 1.4, lines 396–398
(`README.md#formalization-notes`). -/
def IsMaximalSupportRow (g : X → Y → O) (x : X) : Prop :=
  ¬ ∃ x' : X, rowSupport g x ⊂ rowSupport g x'

theorem isMaximalSupportRow_def (g : X → Y → O) (x : X) :
    IsMaximalSupportRow g x = ¬ ∃ x' : X, rowSupport g x ⊂ rowSupport g x' :=
  rfl

@[simp, grind =]
theorem isMaximalSupportRow_iff {g : X → Y → O} {x : X} :
    IsMaximalSupportRow g x ↔ ∀ x' : X, ¬ (rowSupport g x ⊂ rowSupport g x') :=
  not_exists

/-- Literal inclusion-maximal column support predicate (`¬ ∃ y', g(y) ⊂ g(y')`). -/
def IsMaximalSupportCol (g : X → Y → O) (y : Y) : Prop :=
  ¬ ∃ y' : Y, colSupport g y ⊂ colSupport g y'

theorem isMaximalSupportCol_def (g : X → Y → O) (y : Y) :
    IsMaximalSupportCol g y = ¬ ∃ y' : Y, colSupport g y ⊂ colSupport g y' :=
  rfl

@[simp, grind =]
theorem isMaximalSupportCol_iff {g : X → Y → O} {y : Y} :
    IsMaximalSupportCol g y ↔ ∀ y' : Y, ¬ (colSupport g y ⊂ colSupport g y') :=
  not_exists

/-- A situation `(x, y) ∈ X × Y` is **simple** if `g(x) ∩ g(y) = {g(x, y)}` (Section 1.4,
line 401). -/
def IsSimpleSituation (g : X → Y → O) (x : X) (y : Y) : Prop :=
  rowSupport g x ∩ colSupport g y = {g x y}

theorem isSimpleSituation_def (g : X → Y → O) (x : X) (y : Y) :
    IsSimpleSituation g x y = (rowSupport g x ∩ colSupport g y = {g x y}) :=
  rfl

@[simp, grind =]
theorem isSimpleSituation_iff {g : X → Y → O} {x : X} {y : Y} :
    IsSimpleSituation g x y ↔ rowSupport g x ∩ colSupport g y = {g x y} :=
  Iff.rfl

/-- Characterization of a simple situation `(x, y)`: every outcome `o ∈ g(x) ∩ g(y)` equals
`g x y`. -/
theorem isSimpleSituation_iff_forall_eq {g : X → Y → O} {x : X} {y : Y} :
    IsSimpleSituation g x y ↔
      ∀ (x' : X) (y' : Y), g x y' = g x' y → g x y' = g x y := by
  rw [isSimpleSituation_iff, Set.eq_singleton_iff_unique_mem]
  refine ⟨fun ⟨_, h⟩ x' y' hxy ↦ h (g x y') ⟨⟨y', rfl⟩, ⟨x', hxy.symm⟩⟩,
    fun h ↦ ⟨apply_mem_rowSupport_inter_colSupport g x y, ?_⟩⟩
  rintro o ⟨⟨y', rfl⟩, ⟨x', hx'⟩⟩
  exact h x' y' hx'.symm

/-- A game form `g : X → Y → O` is **rectangular** if all its situations are simple (Section 1.4,
lines 412–413). -/
def IsRectangular (g : X → Y → O) : Prop :=
  ∀ (x : X) (y : Y), IsSimpleSituation g x y

theorem isRectangular_def (g : X → Y → O) :
    IsRectangular g = ∀ (x : X) (y : Y), IsSimpleSituation g x y :=
  rfl

@[simp, grind =]
theorem isRectangular_iff {g : X → Y → O} :
    IsRectangular g ↔ ∀ (x : X) (y : Y), IsSimpleSituation g x y :=
  Iff.rfl

/-- An outcome `o ∈ O` **fills a box** in `X × Y` under `g` if its fiber
`g⁻¹(o) = {(x, y) | g x y = o}` is a Cartesian product `X' ×ˢ Y'` for some `X' ⊆ X` and `Y' ⊆ Y`
(Section 1.4, lines 414–418). -/
def FillsBox (g : X → Y → O) (o : O) : Prop :=
  ∃ (X' : Set X) (Y' : Set Y), {p : X × Y | g p.1 p.2 = o} = X' ×ˢ Y'

theorem fillsBox_def (g : X → Y → O) (o : O) :
    FillsBox g o = ∃ (X' : Set X) (Y' : Set Y), {p : X × Y | g p.1 p.2 = o} = X' ×ˢ Y' :=
  rfl

@[simp, grind =]
theorem fillsBox_iff {g : X → Y → O} {o : O} :
    FillsBox g o ↔ ∃ (X' : Set X) (Y' : Set Y), {p : X × Y | g p.1 p.2 = o} = X' ×ˢ Y' :=
  Iff.rfl

/-- Corner-closure characterization of `FillsBox g o`: `g⁻¹(o)` is a box `X' ×ˢ Y'` if and only if
whenever `g x₁ y₁ = o` and `g x₂ y₂ = o`, we also have `g x₁ y₂ = o`. -/
theorem fillsBox_iff_corner {g : X → Y → O} {o : O} :
    FillsBox g o ↔
      ∀ (x₁ x₂ : X) (y₁ y₂ : Y), g x₁ y₁ = o → g x₂ y₂ = o → g x₁ y₂ = o := by
  constructor
  · rintro ⟨X', Y', hbox⟩ x₁ x₂ y₁ y₂ h₁ h₂
    have hp₁ : (x₁, y₁) ∈ X' ×ˢ Y' := hbox ▸ h₁
    have hp₂ : (x₂, y₂) ∈ X' ×ˢ Y' := hbox ▸ h₂
    have hp₁₂ : (x₁, y₂) ∈ {p : X × Y | g p.1 p.2 = o} := by
      rw [hbox]
      exact ⟨hp₁.1, hp₂.2⟩
    exact hp₁₂
  · intro hcorner
    refine ⟨{x : X | ∃ y : Y, g x y = o}, {y : Y | ∃ x : X, g x y = o}, ?_⟩
    ext ⟨x, y⟩
    exact ⟨fun hxy ↦ ⟨⟨y, hxy⟩, ⟨x, hxy⟩⟩,
      fun ⟨⟨y₁, hy₁⟩, ⟨x₂, hx₂⟩⟩ ↦ hcorner x x₂ y₁ y hy₁ hx₂⟩

/-- **Equivalence of simple situations and box-filling outcomes** (Section 1.4, lines 412–418):
a game form `g` is rectangular (all its situations are simple) if and only if every outcome
`o ∈ O` fills a box `g⁻¹(o) = X' ×ˢ Y'`. -/
theorem isRectangular_iff_forall_fillsBox {g : X → Y → O} :
    IsRectangular g ↔ ∀ o : O, FillsBox g o := by
  simp_rw [isRectangular_iff, isSimpleSituation_iff_forall_eq, fillsBox_iff_corner]
  constructor
  · intro hrect o x₁ x₂ y₁ y₂ h₁ h₂
    have h := hrect x₁ y₂ x₂ y₁ (h₁.trans h₂.symm)
    exact h.symm.trans h₁
  · intro hbox x y x' y' hxy
    exact (hbox (g x y') x x' y' y rfl hxy.symm).symm

end SupportsAndRectangularity

/-! ### Subsection 1.5: Tight Game Forms and Hypergraph Duality -/

section TightnessAndDuality

variable {X Y O : Type*}

/-- Outcomes on the graph `gr(φ) = {(x, φ(x)) | x ∈ X}` of Bob's response strategy `φ : X → Y`:
`g(gr(φ)) = {g(x, φ(x)) | x ∈ X}` (Section 1.5, lines 439–445). -/
def bobGraphImg (g : X → Y → O) (φ : X → Y) : Set O :=
  Set.range (fun x ↦ g x (φ x))

theorem bobGraphImg_def (g : X → Y → O) (φ : X → Y) :
    bobGraphImg g φ = Set.range (fun x ↦ g x (φ x)) :=
  rfl

@[simp, grind =]
theorem mem_bobGraphImg_iff {g : X → Y → O} {φ : X → Y} {o : O} :
    o ∈ bobGraphImg g φ ↔ ∃ x : X, g x (φ x) = o :=
  Iff.rfl

/-- Outcomes on the graph `gr(ψ) = {(ψ(y), y) | y ∈ Y}` of Alice's response strategy `ψ : Y → X`:
`g(gr(ψ)) = {g(ψ(y), y) | y ∈ Y}` (Section 1.5, lines 439–445). -/
def aliceGraphImg (g : X → Y → O) (ψ : Y → X) : Set O :=
  Set.range (fun y ↦ g (ψ y) y)

theorem aliceGraphImg_def (g : X → Y → O) (ψ : Y → X) :
    aliceGraphImg g ψ = Set.range (fun y ↦ g (ψ y) y) :=
  rfl

@[simp, grind =]
theorem mem_aliceGraphImg_iff {g : X → Y → O} {ψ : Y → X} {o : O} :
    o ∈ aliceGraphImg g ψ ↔ ∃ y : Y, g (ψ y) y = o :=
  Iff.rfl

/-- Property `(j)` / `(iv)`: Game form `g : X → Y → O` is **tight** if
`g(gr(φ)) ∩ g(gr(ψ)) ≠ ∅` for every pair of response strategies `φ : X → Y` and `ψ : Y → X`
(Section 1.5, lines 441–446). -/
def IsTight (g : X → Y → O) : Prop :=
  ∀ (φ : X → Y) (ψ : Y → X), (bobGraphImg g φ ∩ aliceGraphImg g ψ).Nonempty

theorem isTight_def (g : X → Y → O) :
    IsTight g = ∀ (φ : X → Y) (ψ : Y → X), (bobGraphImg g φ ∩ aliceGraphImg g ψ).Nonempty :=
  rfl

@[simp, grind =]
theorem isTight_iff {g : X → Y → O} :
    IsTight g ↔ ∀ (φ : X → Y) (ψ : Y → X), (bobGraphImg g φ ∩ aliceGraphImg g ψ).Nonempty :=
  Iff.rfl

/-- Property `(jjA)`: For every response strategy `φ : X → Y` of Bob there exists a constant
strategy `y ∈ Y` such that `g(y) ⊆ g(gr(φ))` (Section 1.5, lines 462–463). -/
def IsTightJJA (g : X → Y → O) : Prop :=
  ∀ φ : X → Y, ∃ y : Y, colSupport g y ⊆ bobGraphImg g φ

theorem isTightJJA_def (g : X → Y → O) :
    IsTightJJA g = ∀ φ : X → Y, ∃ y : Y, colSupport g y ⊆ bobGraphImg g φ :=
  rfl

@[simp, grind =]
theorem isTightJJA_iff {g : X → Y → O} :
    IsTightJJA g ↔ ∀ φ : X → Y, ∃ y : Y, colSupport g y ⊆ bobGraphImg g φ :=
  Iff.rfl

/-- Property `(jjB)`: For every response strategy `ψ : Y → X` of Alice there exists a constant
strategy `x ∈ X` such that `g(x) ⊆ g(gr(ψ))` (Section 1.5, lines 467–468). -/
def IsTightJJB (g : X → Y → O) : Prop :=
  ∀ ψ : Y → X, ∃ x : X, rowSupport g x ⊆ aliceGraphImg g ψ

theorem isTightJJB_def (g : X → Y → O) :
    IsTightJJB g = ∀ ψ : Y → X, ∃ x : X, rowSupport g x ⊆ aliceGraphImg g ψ :=
  rfl

@[simp, grind =]
theorem isTightJJB_iff {g : X → Y → O} :
    IsTightJJB g ↔ ∀ ψ : Y → X, ∃ x : X, rowSupport g x ⊆ aliceGraphImg g ψ :=
  Iff.rfl

/-- Multi-hypergraph `A(g) = {g(x) | x ∈ X}` of supports of Alice's strategies on ground set `O`
(Section 1.5, lines 487–489). -/
def aliceHypergraph (g : X → Y → O) : Set (Set O) :=
  Set.range (rowSupport g)

theorem aliceHypergraph_def (g : X → Y → O) :
    aliceHypergraph g = Set.range (rowSupport g) :=
  rfl

/-- Multi-hypergraph `B(g) = {g(y) | y ∈ Y}` of supports of Bob's strategies on ground set `O`
(Section 1.5, lines 487–489). -/
def bobHypergraph (g : X → Y → O) : Set (Set O) :=
  Set.range (colSupport g)

theorem bobHypergraph_def (g : X → Y → O) :
    bobHypergraph g = Set.range (colSupport g) :=
  rfl

/-- Property `(jjjA)`: For every subset `O_A ⊆ O` intersecting `g(y)` for all `y ∈ Y`, there exists
`x ∈ X` such that `g(x) ⊆ O_A` (Section 1.5, lines 500–502). -/
def IsTightJJJA (g : X → Y → O) : Prop :=
  ∀ OA : Set O, (∀ y : Y, (OA ∩ colSupport g y).Nonempty) → ∃ x : X, rowSupport g x ⊆ OA

theorem isTightJJJA_def (g : X → Y → O) :
    IsTightJJJA g =
      ∀ OA : Set O, (∀ y : Y, (OA ∩ colSupport g y).Nonempty) → ∃ x : X, rowSupport g x ⊆ OA :=
  rfl

@[simp, grind =]
theorem isTightJJJA_iff {g : X → Y → O} :
    IsTightJJJA g ↔
      ∀ OA : Set O, (∀ y : Y, (OA ∩ colSupport g y).Nonempty) → ∃ x : X, rowSupport g x ⊆ OA :=
  Iff.rfl

/-- Property `(jjjB)`: For every subset `O_B ⊆ O` intersecting `g(x)` for all `x ∈ X`, there exists
`y ∈ Y` such that `g(y) ⊆ O_B` (Section 1.5, lines 503–505). -/
def IsTightJJJB (g : X → Y → O) : Prop :=
  ∀ OB : Set O, (∀ x : X, (OB ∩ rowSupport g x).Nonempty) → ∃ y : Y, colSupport g y ⊆ OB

theorem isTightJJJB_def (g : X → Y → O) :
    IsTightJJJB g =
      ∀ OB : Set O, (∀ x : X, (OB ∩ rowSupport g x).Nonempty) → ∃ y : Y, colSupport g y ⊆ OB :=
  rfl

@[simp, grind =]
theorem isTightJJJB_iff {g : X → Y → O} :
    IsTightJJJB g ↔
      ∀ OB : Set O, (∀ x : X, (OB ∩ rowSupport g x).Nonempty) → ∃ y : Y, colSupport g y ⊆ OB :=
  Iff.rfl

/-- Property `(jjj)`: Hypergraphs `A(g)` and `B(g)` are **dual**, i.e., satisfy both `(jjjA)` and
`(jjjB)` (Section 1.5, lines 497–506). -/
def IsHypergraphDual (g : X → Y → O) : Prop :=
  IsTightJJJA g ∧ IsTightJJJB g

theorem isHypergraphDual_def (g : X → Y → O) :
    IsHypergraphDual g = (IsTightJJJA g ∧ IsTightJJJB g) :=
  rfl

@[simp, grind =]
theorem isHypergraphDual_iff {g : X → Y → O} :
    IsHypergraphDual g ↔ IsTightJJJA g ∧ IsTightJJJB g :=
  Iff.rfl

/-- Equivalence `(j) ↔ (jjA)` (Section 1.5, lines 472–473). -/
theorem isTight_iff_isTightJJA {g : X → Y → O} :
    IsTight g ↔ IsTightJJA g := by
  constructor
  · intro htight φ
    by_contra! hno
    have hex : ∀ y : Y, ∃ x : X, g x y ∉ bobGraphImg g φ := by
      intro y
      obtain ⟨o, ⟨x, rfl⟩, ho⟩ := Set.not_subset.mp (hno y)
      exact ⟨x, ho⟩
    choose ψ hψ using hex
    obtain ⟨o, hoφ, ⟨y, rfl⟩⟩ := htight φ ψ
    exact hψ y hoφ
  · intro hjjA φ ψ
    obtain ⟨y, hy⟩ := hjjA φ
    exact ⟨g (ψ y) y, hy ⟨ψ y, rfl⟩, ⟨y, rfl⟩⟩

/-- Equivalence `(j) ↔ (jjB)` (Section 1.5, lines 472–473). -/
theorem isTight_iff_isTightJJB {g : X → Y → O} :
    IsTight g ↔ IsTightJJB g := by
  constructor
  · intro htight ψ
    by_contra! hno
    have hex : ∀ x : X, ∃ y : Y, g x y ∉ aliceGraphImg g ψ := by
      intro x
      obtain ⟨o, ⟨y, rfl⟩, ho⟩ := Set.not_subset.mp (hno x)
      exact ⟨y, ho⟩
    choose φ hφ using hex
    obtain ⟨o, ⟨x, rfl⟩, hoψ⟩ := htight φ ψ
    exact hφ x hoψ
  · intro hjjB φ ψ
    obtain ⟨x, hx⟩ := hjjB ψ
    exact ⟨g x (φ x), ⟨x, rfl⟩, hx ⟨φ x, rfl⟩⟩

/-- Equivalence `(jjB) ↔ (jjjA)` (Section 1.5, lines 493–506). -/
theorem isTightJJB_iff_isTightJJJA {g : X → Y → O} :
    IsTightJJB g ↔ IsTightJJJA g := by
  constructor
  · intro hjjB OA hOA
    have hex : ∀ y : Y, ∃ x : X, g x y ∈ OA := by
      intro y
      obtain ⟨o, hoOA, ⟨x, rfl⟩⟩ := hOA y
      exact ⟨x, hoOA⟩
    choose ψ hψ using hex
    obtain ⟨x, hx⟩ := hjjB ψ
    refine ⟨x, hx.trans ?_⟩
    rintro o ⟨y, rfl⟩
    exact hψ y
  · intro hjjjA ψ
    refine hjjjA (aliceGraphImg g ψ) fun y ↦ ?_
    exact ⟨g (ψ y) y, ⟨y, rfl⟩, ⟨ψ y, rfl⟩⟩

/-- Equivalence `(jjA) ↔ (jjjB)` (Section 1.5, lines 493–506). -/
theorem isTightJJA_iff_isTightJJJB {g : X → Y → O} :
    IsTightJJA g ↔ IsTightJJJB g := by
  constructor
  · intro hjjA OB hOB
    have hex : ∀ x : X, ∃ y : Y, g x y ∈ OB := by
      intro x
      obtain ⟨o, hoOB, ⟨y, rfl⟩⟩ := hOB x
      exact ⟨y, hoOB⟩
    choose φ hφ using hex
    obtain ⟨y, hy⟩ := hjjA φ
    refine ⟨y, hy.trans ?_⟩
    rintro o ⟨x, rfl⟩
    exact hφ x
  · intro hjjjB φ
    refine hjjjB (bobGraphImg g φ) fun x ↦ ?_
    exact ⟨g x (φ x), ⟨x, rfl⟩, ⟨φ x, rfl⟩⟩

/-- Equivalence `(j) ↔ (jjjA)` (Section 1.5, lines 493–506). -/
theorem isTight_iff_isTightJJJA {g : X → Y → O} :
    IsTight g ↔ IsTightJJJA g :=
  isTight_iff_isTightJJB.trans isTightJJB_iff_isTightJJJA

/-- Equivalence `(j) ↔ (jjjB)` (Section 1.5, lines 493–506). -/
theorem isTight_iff_isTightJJJB {g : X → Y → O} :
    IsTight g ↔ IsTightJJJB g :=
  isTight_iff_isTightJJA.trans isTightJJA_iff_isTightJJJB

/-- Equivalence `(j) ↔ (jjj)`: `g` is tight if and only if the support hypergraphs `A(g)` and `B(g)`
are dual (Section 1.5, lines 493–506). -/
theorem isTight_iff_isHypergraphDual {g : X → Y → O} :
    IsTight g ↔ IsHypergraphDual g :=
  ⟨fun h ↦ ⟨isTight_iff_isTightJJJA.mp h, isTight_iff_isTightJJJB.mp h⟩,
    fun h ↦ isTight_iff_isTightJJJA.mpr h.1⟩

end TightnessAndDuality

/-! ### Subsection 1.6: Tightness, Solvability, and Lexicographically Safe Simple Basic NE -/

section TightnessAndSolvability

variable {X Y O : Type*}

/-- Implication `(iii) ⇒ (iv)` (Section 1.6, lines 521–532): every win-lose-solvable game form is
tight. If `g` is not tight, choosing `r(o) = -1` for `o ∈ g(gr(φ))` and `r(o) = 1` otherwise yields
a win-lose game with `-1 = min max < max min = 1` and hence no saddle point. -/
theorem IsWinLoseSolvable.isTight {g : X → Y → O} (h : IsWinLoseSolvable g) :
    IsTight g := by
  classical
  intro φ ψ
  by_contra hnot
  let r : O → ℝ := fun o ↦ if o ∈ bobGraphImg g φ then -1 else 1
  have hr_wl : IsWinLoseReward r := fun o ↦ by
    dsimp only [r]
    split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  obtain ⟨x, y, hA, hB⟩ := h r hr_wl
  have hφ_mem : g x (φ x) ∈ bobGraphImg g φ := ⟨x, rfl⟩
  have hφ : r (g x (φ x)) = -1 := by dsimp only [r]; split_ifs; rfl
  have hψ_not : g (ψ y) y ∉ bobGraphImg g φ := fun hmem ↦
    hnot ⟨g (ψ y) y, hmem, ⟨y, rfl⟩⟩
  have hψ : r (g (ψ y) y) = 1 := by dsimp only [r]; split_ifs; rfl
  have hle1 : (1 : ℝ) ≤ r (g x y) := hψ ▸ hA (ψ y)
  have hle2 : r (g x y) ≤ -1 := hφ ▸ hB (φ x)
  linarith

/-- Implication `(iv) ⇒ (ii)` (Section 1.6, lines 536–537): every tight game form on finite
nonempty strategy sets `X, Y` is zero-sum-solvable. -/
theorem IsTight.isZeroSumSolvable [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {g : X → Y → O} (htight : IsTight g) :
    IsZeroSumSolvable g := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  intro r
  have hφ_ex : ∀ x : X, ∃ y : Y, ∀ y' : Y, r (g x y) ≤ r (g x y') := fun x ↦ by
    obtain ⟨y, _, hy⟩ := Finset.exists_min_image Finset.univ (fun y ↦ r (g x y))
      Finset.univ_nonempty
    exact ⟨y, fun y' ↦ hy y' (Finset.mem_univ y')⟩
  choose φ hφ using hφ_ex
  have hψ_ex : ∀ y : Y, ∃ x : X, ∀ x' : X, r (g x' y) ≤ r (g x y) := fun y ↦ by
    obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ (fun x ↦ r (g x y))
      Finset.univ_nonempty
    exact ⟨x, fun x' ↦ hx x' (Finset.mem_univ x')⟩
  choose ψ hψ using hψ_ex
  obtain ⟨xstar, _, hxstar⟩ := Finset.exists_max_image Finset.univ (fun x ↦ r (g x (φ x)))
    Finset.univ_nonempty
  obtain ⟨ystar, _, hystar⟩ := Finset.exists_min_image Finset.univ (fun y ↦ r (g (ψ y) y))
    Finset.univ_nonempty
  obtain ⟨o, ⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩ := htight φ ψ
  change g x₀ (φ x₀) = o at hx₀
  change g (ψ y₀) y₀ = o at hy₀
  have hval_le : r (g (ψ ystar) ystar) ≤ r (g xstar (φ xstar)) := by
    calc
      r (g (ψ ystar) ystar) ≤ r (g (ψ y₀) y₀) := hystar y₀ (Finset.mem_univ y₀)
      _ = r (g x₀ (φ x₀)) := by rw [hy₀, hx₀]
      _ ≤ r (g xstar (φ xstar)) := hxstar x₀ (Finset.mem_univ x₀)
  refine ⟨xstar, ystar, fun x' ↦ ?_, fun y' ↦ ?_⟩
  · calc
      r (g x' ystar) ≤ r (g (ψ ystar) ystar) := hψ ystar x'
      _ ≤ r (g xstar (φ xstar)) := hval_le
      _ ≤ r (g xstar ystar) := hφ xstar ystar
  · calc
      r (g xstar ystar) ≤ r (g (ψ ystar) ystar) := hψ ystar xstar
      _ ≤ r (g xstar (φ xstar)) := hval_le
      _ ≤ r (g xstar y') := hφ xstar y'

private lemma sum_two_pow_lt (m : ℕ) : ∑ j ∈ Finset.range m, 2 ^ j < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma exists_sorted_outcome_enum [Finite X] [Finite Y] (g : X → Y → O) (rA : O → ℝ) :
    ∃ (n : ℕ) (val : Fin n → O),
      Function.Injective val ∧
      (∀ (x : X) (y : Y), ∃ k : Fin n, val k = g x y) ∧
      Antitone (fun k : Fin n ↦ rA (val k)) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  let O' : Finset O := Finset.univ.image (fun p : X × Y ↦ g p.1 p.2)
  let e₀ : Fin (Fintype.card ↥O') ≃ ↥O' := (Fintype.equivFin ↥O').symm
  let σ : Equiv.Perm (Fin (Fintype.card ↥O')) := Tuple.sortDesc (fun i ↦ rA (e₀ i).1)
  let e : Fin (Fintype.card ↥O') ≃ ↥O' := σ.trans e₀
  refine ⟨Fintype.card ↥O', fun k ↦ (e k).1,
    Subtype.val_injective.comp e.injective, fun x y ↦ ?_,
    Tuple.antitone_sortDesc (fun i ↦ rA (e₀ i).1)⟩
  have hmem : g x y ∈ O' := Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩
  refine ⟨e.symm ⟨g x y, hmem⟩, ?_⟩
  change (e (e.symm ⟨g x y, hmem⟩)).1 = g x y
  rw [Equiv.apply_symm_apply]

/-- **Gurvich–Naumova lexicographically safe simple basic Nash equilibrium theorem (NE-A)**
(Section 1.6, lines 550–566): given a tight game form `g : X → Y → O` on finite nonempty strategy
sets `X, Y` and any reward function `rA : O → ℝ` for Alice, there exists a lexicographically safe
basic strategy `x₀ ∈ X` of Alice — depending only on `g` and `rA` — such that for **any** reward
function `rB : O → ℝ` of Bob, there exists a basic strategy `ystar ∈ Y` of Bob maximizing `rB` over
the support `g(x₀)` for which `(x₀, ystar)` is a simple Nash equilibrium of `(g, rA, rB)`. -/
theorem IsTight.exists_lexSafe_simple_basic_isNashEquilibrium
    [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {g : X → Y → O} (htight : IsTight g) (rA : O → ℝ) :
    ∃ x₀ : X, IsBasicRow g x₀ ∧
      ∀ rB : O → ℝ, ∃ ystar : Y,
        IsBasicCol g ystar ∧
        IsSimpleSituation g x₀ ystar ∧
        (∀ y : Y, rB (g x₀ y) ≤ rB (g x₀ ystar)) ∧
        IsNashEquilibrium g rA rB x₀ ystar := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  obtain ⟨n, val, _, hsurj, hanti⟩ := exists_sorted_outcome_enum g rA
  let rowSet (x : X) : Finset (Fin n) :=
    Finset.univ.filter (fun k ↦ val k ∈ rowSupport g x)
  have hmem_rowSet : ∀ (x : X) (k : Fin n), k ∈ rowSet x ↔ val k ∈ rowSupport g x := by
    intro x k
    simp [rowSet]
  let penalty (x : X) : ℕ := ∑ k ∈ rowSet x, 2 ^ (k : ℕ)
  obtain ⟨x₀, _, hx₀_min⟩ := Finset.exists_min_image Finset.univ penalty Finset.univ_nonempty
  have hmin : ∀ x : X, penalty x₀ ≤ penalty x := fun x ↦ hx₀_min x (Finset.mem_univ x)
  have hrowSet_sub : ∀ {x₁ x₂ : X}, rowSupport g x₁ ⊆ rowSupport g x₂ →
      rowSet x₁ ⊆ rowSet x₂ := by
    intro x₁ x₂ hsub k hk
    rw [hmem_rowSet] at hk ⊢
    exact hsub hk
  have hbasic_x₀ : IsBasicRow g x₀ := by
    rw [isBasicRow_iff]
    rintro x ⟨hsub, hnot⟩
    obtain ⟨o, ⟨y, rfl⟩, ho_not⟩ := Set.not_subset.mp hnot
    obtain ⟨k₀, hk₀_val⟩ := hsurj x₀ y
    have hk₀_x₀ : k₀ ∈ rowSet x₀ := by
      rw [hmem_rowSet, hk₀_val]
      exact ⟨y, rfl⟩
    have hk₀_not_x : k₀ ∉ rowSet x := by
      rw [hmem_rowSet, hk₀_val]
      exact ho_not
    have hlt : penalty x < penalty x₀ := by
      dsimp only [penalty]
      have hle_sum : ∑ k ∈ rowSet x, 2 ^ (k : ℕ) ≤ ∑ k ∈ (rowSet x₀).erase k₀, 2 ^ (k : ℕ) := by
        refine Finset.sum_le_sum_of_subset fun k hk ↦ ?_
        exact Finset.mem_erase.mpr ⟨fun hkeq ↦ hk₀_not_x (hkeq ▸ hk), hrowSet_sub hsub hk⟩
      have hadd := Finset.add_sum_erase (rowSet x₀) (fun k ↦ 2 ^ (k : ℕ)) hk₀_x₀
      have hpos : 0 < 2 ^ (k₀ : ℕ) := Nat.two_pow_pos (k₀ : ℕ)
      omega
    exact (not_lt_of_ge (hmin x)) hlt
  refine ⟨x₀, hbasic_x₀, fun rB ↦ ?_⟩
  have hrow_ne : (rowSet x₀).Nonempty := by
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    obtain ⟨k₀, hk₀⟩ := hsurj x₀ y₀
    exact ⟨k₀, (hmem_rowSet x₀ k₀).mpr ⟨y₀, hk₀.symm⟩⟩
  obtain ⟨kstar, hkstar_mem, hkstar_max⟩ :=
    Finset.exists_max_image (rowSet x₀) (fun k ↦ rB (val k)) hrow_ne
  let ostar : O := val kstar
  let OB : Set O :=
    {ostar} ∪ {o : O | ∃ k, kstar < k ∧ val k = o ∧ o ∉ rowSupport g x₀}
  have hOB_hit : ∀ x : X, (OB ∩ rowSupport g x).Nonempty := by
    intro x
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    have hnot_in : ∀ o ∈ rowSupport g x, o ∉ OB := fun o hoX hoOB ↦ by
      have hmem : o ∈ (∅ : Set O) := hEmpty ▸ ⟨hoOB, hoX⟩
      exact Set.notMem_empty o hmem
    have hostar_not : ostar ∉ rowSupport g x := fun h ↦ hnot_in ostar h (Or.inl rfl)
    have hkstar_not_x : kstar ∉ rowSet x := by
      rw [hmem_rowSet]
      exact hostar_not
    have hgt_sub : ∀ k ∈ rowSet x, kstar < k → k ∈ rowSet x₀ := by
      intro k hk hlt
      have hkx : val k ∈ rowSupport g x := (hmem_rowSet x k).mp hk
      by_contra hnot₀
      have hknot : val k ∉ rowSupport g x₀ := fun h ↦ hnot₀ ((hmem_rowSet x₀ k).mpr h)
      exact hnot_in (val k) hkx (Or.inr ⟨k, hlt, rfl, hknot⟩)
    let S_lt := (rowSet x).filter (fun k ↦ k < kstar)
    let S_gt := (rowSet x).filter (fun k ↦ kstar < k)
    have hpart_x : rowSet x = S_lt ∪ S_gt := by
      ext k
      simp only [S_lt, S_gt, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun hk ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      rcases lt_trichotomy k kstar with hlt | rfl | hgt
      · exact Or.inl ⟨hk, hlt⟩
      · exact (hkstar_not_x hk).elim
      · exact Or.inr ⟨hk, hgt⟩
    have hdisj_x : Disjoint S_lt S_gt := by
      rw [Finset.disjoint_filter]
      intro k _ h1 h2
      exact lt_asymm h1 h2
    have hsum_lt : ∑ k ∈ S_lt, 2 ^ (k : ℕ) < 2 ^ (kstar : ℕ) := by
      have hmap : ∑ k ∈ S_lt, 2 ^ (k : ℕ) ≤ ∑ j ∈ Finset.range (kstar : ℕ), 2 ^ j := by
        rw [← Finset.sum_image (f := fun j : ℕ ↦ 2 ^ j) (g := Fin.val)
          (fun a _ b _ h ↦ Fin.ext h)]
        refine Finset.sum_le_sum_of_subset fun j hj ↦ ?_
        rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
      exact lt_of_le_of_lt hmap (sum_two_pow_lt (kstar : ℕ))
    have hsub_x₀ : S_gt ⊆ (rowSet x₀).erase kstar := by
      intro k hk
      rw [Finset.mem_filter] at hk
      exact Finset.mem_erase.mpr ⟨ne_of_gt hk.2, hgt_sub k hk.1 hk.2⟩
    have hle_gt : ∑ k ∈ S_gt, 2 ^ (k : ℕ) ≤ ∑ k ∈ (rowSet x₀).erase kstar, 2 ^ (k : ℕ) :=
      Finset.sum_le_sum_of_subset hsub_x₀
    have hsplit_x₀ := Finset.add_sum_erase (rowSet x₀) (fun k ↦ 2 ^ (k : ℕ)) hkstar_mem
    have hsplit_x : penalty x = (∑ k ∈ S_lt, 2 ^ (k : ℕ)) + ∑ k ∈ S_gt, 2 ^ (k : ℕ) := by
      dsimp only [penalty]
      rw [hpart_x, Finset.sum_union hdisj_x]
    have hpen_lt : penalty x < penalty x₀ := by
      dsimp only [penalty] at hmin hsplit_x₀ hsplit_x ⊢
      omega
    exact (not_lt_of_ge (hmin x)) hpen_lt
  obtain ⟨y₀, hy₀⟩ := isTight_iff_isTightJJJB.mp htight OB hOB_hit
  let colSet (y : Y) : Finset (Fin n) :=
    Finset.univ.filter (fun k ↦ val k ∈ colSupport g y)
  have hmem_colSet : ∀ (y : Y) (k : Fin n), k ∈ colSet y ↔ val k ∈ colSupport g y := by
    intro y k
    simp [colSet]
  let colCard (y : Y) : ℕ := (colSet y).card
  let candY : Finset Y := Finset.univ.filter (fun y : Y ↦ colSupport g y ⊆ OB)
  have hcand_ne : candY.Nonempty := ⟨y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ y₀, hy₀⟩⟩
  obtain ⟨ystar, hystar_mem, hystar_min⟩ :=
    Finset.exists_min_image candY colCard hcand_ne
  have hystar_OB : colSupport g ystar ⊆ OB := (Finset.mem_filter.mp hystar_mem).2
  have hbasic_y : IsBasicCol g ystar := by
    rw [isBasicCol_iff]
    rintro y ⟨hsub, hnot⟩
    have hy_cand : y ∈ candY :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, hsub.trans hystar_OB⟩
    obtain ⟨o, ⟨x, rfl⟩, ho_not⟩ := Set.not_subset.mp hnot
    obtain ⟨k₀, hk₀⟩ := hsurj x ystar
    have hssub : colSet y ⊂ colSet ystar := by
      refine ⟨fun k hk ↦ (hmem_colSet ystar k).mpr (hsub ((hmem_colSet y k).mp hk)), ?_⟩
      intro h
      have hk₀_ystar : k₀ ∈ colSet ystar := (hmem_colSet ystar k₀).mpr ⟨x, hk₀.symm⟩
      have hk₀_y : val k₀ ∈ colSupport g y := (hmem_colSet y k₀).mp (h hk₀_ystar)
      rw [hk₀] at hk₀_y
      exact ho_not hk₀_y
    exact not_lt_of_ge (hystar_min y hy_cand) (Finset.card_lt_card hssub)
  have hinter_sub : rowSupport g x₀ ∩ colSupport g ystar ⊆ {ostar} := by
    rintro o ⟨ho_row, ho_col⟩
    rcases hystar_OB ho_col with h_eq | ⟨k, _, _, hnot_row⟩
    · exact h_eq
    · exact (hnot_row ho_row).elim
  have hgx₀ystar : g x₀ ystar = ostar :=
    Set.mem_singleton_iff.mp (hinter_sub (apply_mem_rowSupport_inter_colSupport g x₀ ystar))
  have hsimple : IsSimpleSituation g x₀ ystar := by
    rw [isSimpleSituation_iff, hgx₀ystar]
    refine Set.Subset.antisymm hinter_sub ?_
    rw [Set.singleton_subset_iff, ← hgx₀ystar]
    exact apply_mem_rowSupport_inter_colSupport g x₀ ystar
  have hrB_max : ∀ y : Y, rB (g x₀ y) ≤ rB (g x₀ ystar) := by
    intro y
    rw [hgx₀ystar]
    obtain ⟨ky, hky_val⟩ := hsurj x₀ y
    have hky_mem : ky ∈ rowSet x₀ := by
      rw [hmem_rowSet, hky_val]
      exact ⟨y, rfl⟩
    have hle := hkstar_max ky hky_mem
    rwa [hky_val] at hle
  have hrA_max : ∀ x : X, rA (g x ystar) ≤ rA (g x₀ ystar) := by
    intro x
    rw [hgx₀ystar]
    rcases hystar_OB ⟨x, rfl⟩ with h_eq | ⟨k, hlt, hkeq, _⟩
    · dsimp only at h_eq
      rw [Set.mem_singleton_iff.mp h_eq]
    · dsimp only at hkeq
      rw [← hkeq]
      exact hanti hlt.le
  exact ⟨ystar, hbasic_y, hsimple, hrB_max, hrA_max, hrB_max⟩

/-- Symmetric **Gurvich–Naumova lexicographically safe simple basic Nash equilibrium theorem
(NE-B)** (Section 1.6, lines 565–566): swapping Alice and Bob yields a lexicographically safe basic
strategy `y₀ ∈ Y` of Bob depending only on `g` and `rB`, and for any `rA` a basic strategy
`xstar ∈ X` of Alice maximizing `rA` on `g(y₀)` such that `(xstar, y₀)` is a simple Nash
equilibrium of `(g, rA, rB)`. -/
theorem IsTight.exists_lexSafe_simple_basic_isNashEquilibrium_bob
    [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {g : X → Y → O} (htight : IsTight g) (rB : O → ℝ) :
    ∃ y₀ : Y, IsBasicCol g y₀ ∧
      ∀ rA : O → ℝ, ∃ xstar : X,
        IsBasicRow g xstar ∧
        IsSimpleSituation g xstar y₀ ∧
        (∀ x : X, rA (g x y₀) ≤ rA (g xstar y₀)) ∧
        IsNashEquilibrium g rA rB xstar y₀ := by
  have htight_swap : IsTight (fun y x ↦ g x y) := fun ψ φ ↦ by
    rw [Set.inter_comm]
    exact htight φ ψ
  obtain ⟨y₀, hbasic_y₀, hrest⟩ :=
    htight_swap.exists_lexSafe_simple_basic_isNashEquilibrium rB
  refine ⟨y₀, hbasic_y₀, fun rA ↦ ?_⟩
  obtain ⟨xstar, hbasic_x, hsimple, hrA_max, hNE⟩ := hrest rA
  refine ⟨xstar, hbasic_x, ?_, hrA_max, hNE.2, hNE.1⟩
  rw [IsSimpleSituation, Set.inter_comm]
  exact hsimple

/-- Every game `(g, rA, rB)` with a tight game form `g` on finite nonempty strategy sets admits a
simple Nash equilibrium in basic strategies (Section 1.6, lines 553–557). -/
theorem IsTight.exists_simple_basic_isNashEquilibrium
    [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {g : X → Y → O} (htight : IsTight g) (rA rB : O → ℝ) :
    ∃ (x : X) (y : Y),
      IsBasicRow g x ∧ IsBasicCol g y ∧
        IsSimpleSituation g x y ∧ IsNashEquilibrium g rA rB x y := by
  obtain ⟨x₀, hx₀, hB⟩ := htight.exists_lexSafe_simple_basic_isNashEquilibrium rA
  obtain ⟨ystar, hystar, hsimple, _, hNE⟩ := hB rB
  exact ⟨x₀, ystar, hx₀, hystar, hsimple, hNE⟩

/-- Implication `(iv) ⇒ (i)` (Section 1.6, lines 538–540): every tight game form on finite nonempty
strategy sets is Nash-solvable. -/
theorem IsTight.isNashSolvable [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {g : X → Y → O} (htight : IsTight g) :
    IsNashSolvable g := fun rA rB ↦ by
  obtain ⟨x, y, _, _, _, hNE⟩ := htight.exists_simple_basic_isNashEquilibrium rA rB
  exact ⟨x, y, hNE⟩

/-- Equivalence `(i) ↔ (iv)` (Section 1.6, line 540): on finite nonempty strategy sets, a game form
is Nash-solvable if and only if it is tight. -/
theorem isNashSolvable_iff_isTight [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {g : X → Y → O} :
    IsNashSolvable g ↔ IsTight g :=
  ⟨fun h ↦ h.isZeroSumSolvable.isWinLoseSolvable.isTight, fun h ↦ h.isNashSolvable⟩

/-- Equivalence `(ii) ↔ (iv)` (Section 1.6, line 540): on finite nonempty strategy sets, a game form
is zero-sum-solvable if and only if it is tight. -/
theorem isZeroSumSolvable_iff_isTight [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {g : X → Y → O} :
    IsZeroSumSolvable g ↔ IsTight g :=
  ⟨fun h ↦ h.isWinLoseSolvable.isTight, fun h ↦ h.isZeroSumSolvable⟩

/-- Equivalence `(iii) ↔ (iv)` (Section 1.6, line 540): on finite nonempty strategy sets, a game
form is win-lose-solvable if and only if it is tight. -/
theorem isWinLoseSolvable_iff_isTight [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {g : X → Y → O} :
    IsWinLoseSolvable g ↔ IsTight g :=
  ⟨fun h ↦ h.isTight, fun h ↦ h.isZeroSumSolvable.isWinLoseSolvable⟩

/-- Equivalence `(i) ↔ (ii)` (Section 1.6, line 540): on finite nonempty strategy sets,
Nash-solvability and zero-sum-solvability of game forms are equivalent. -/
theorem isNashSolvable_iff_isZeroSumSolvable [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {g : X → Y → O} :
    IsNashSolvable g ↔ IsZeroSumSolvable g :=
  isNashSolvable_iff_isTight.trans isZeroSumSolvable_iff_isTight.symm

/-- Equivalence `(ii) ↔ (iii)` (Section 1.6, line 540): on finite nonempty strategy sets,
zero-sum-solvability and win-lose-solvability of game forms are equivalent. -/
theorem isZeroSumSolvable_iff_isWinLoseSolvable [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {g : X → Y → O} :
    IsZeroSumSolvable g ↔ IsWinLoseSolvable g :=
  isZeroSumSolvable_iff_isTight.trans isWinLoseSolvable_iff_isTight.symm

/-- Any game form `g : X → Y → O` on nonempty `X, Y` with `Subsingleton X` or `Subsingleton Y` is
tight (Section 2.1, Remark 4, line 801). -/
theorem isTight_of_subsingleton [Nonempty X] [Nonempty Y] (g : X → Y → O)
    (h : Subsingleton X ∨ Subsingleton Y) :
    IsTight g := by
  intro φ ψ
  rcases h with hX | hY
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    refine ⟨g x₀ (φ x₀), ⟨x₀, rfl⟩, ⟨φ x₀, ?_⟩⟩
    change g (ψ (φ x₀)) (φ x₀) = g x₀ (φ x₀)
    rw [Subsingleton.elim (ψ (φ x₀)) x₀]
  · obtain ⟨y₀⟩ := ‹Nonempty Y›
    refine ⟨g (ψ y₀) y₀, ⟨ψ y₀, ?_⟩, ⟨y₀, rfl⟩⟩
    change g (ψ y₀) (φ (ψ y₀)) = g (ψ y₀) y₀
    rw [Subsingleton.elim (φ (ψ y₀)) y₀]

/-- **Remark 4, Part 1** (Section 2.1, line 801): an injective game form `g : X → Y → O` on
nonempty strategy sets `X, Y` is tight if and only if `|X| = 1` or `|Y| = 1` (i.e.,
`Subsingleton X ∨ Subsingleton Y`). -/
theorem isTight_of_injective_iff_subsingleton [Nonempty X] [Nonempty Y] {g : X → Y → O}
    (hinj : Function.Injective (Function.uncurry g)) :
    IsTight g ↔ Subsingleton X ∨ Subsingleton Y := by
  refine ⟨fun htight ↦ ?_, isTight_of_subsingleton g⟩
  classical
  by_contra hnot
  rw [not_or, not_subsingleton_iff_nontrivial, not_subsingleton_iff_nontrivial] at hnot
  rcases hnot with ⟨⟨x₁, x₂, hx₁₂⟩, ⟨y₁, y₂, hy₁₂⟩⟩
  let φ : X → Y := fun x ↦ if x = x₁ then y₁ else y₂
  let ψ : Y → X := fun y ↦ if y = y₁ then x₂ else x₁
  obtain ⟨o, ⟨x, hx⟩, ⟨y, hy⟩⟩ := htight φ ψ
  have hpair : (x, φ x) = (ψ y, y) := hinj (hx.trans hy.symm)
  have hxy : x = ψ y ∧ φ x = y := Prod.ext_iff.mp hpair
  by_cases hx₁ : x = x₁
  · have hφx : y = y₁ := by simpa [φ, hx₁] using hxy.2.symm
    have hψy : x = x₂ := by simpa [ψ, hφx] using hxy.1
    exact hx₁₂ (hx₁.symm.trans hψy)
  · have hφx : y = y₂ := by simpa [φ, hx₁] using hxy.2.symm
    have hψy : x = x₁ := by simpa [ψ, hφx, hy₁₂.symm] using hxy.1
    exact hx₁ hψy

end TightnessAndSolvability

end Papers.arxiv_2204_10241
