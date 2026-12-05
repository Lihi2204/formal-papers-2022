module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Martín Escardó and Paulo Oliva, "Higher-order Games with Dependent Types", arXiv:2212.07735 (v1),
https://arxiv.org/abs/2212.07735. Original paper copyright (c) 2022–2023 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2212_07735.TypeTrees

/-!
# Higher-Order Games, Optimal Outcomes, and Optimal Strategies

This module formalizes Section 3 (`\label{sec:games-standard}`) and the first part of
Section 4 (`\label{sec:strategies-standard}`) of Martín Escardó and Paulo Oliva,
*"Higher-order Games with Dependent Types"* (`arXiv:2212.07735v1`), up to the Optimality
Theorem.

## Main declarations

- `Papers.«arxiv-2212.07735».Quantifier`: generalized quantifier type `K X = (X → R) → R`.
- `Papers.«arxiv-2212.07735».QuantifierTree`: quantifier trees `Structure (Quantifier R) Xt`.
- `Papers.«arxiv-2212.07735».quantProd`: binary dependent product of quantifiers `φ ⊗^K γ`.
- `Papers.«arxiv-2212.07735».kSequence`: iterated dependent quantifier product along a quantifier
  tree.
- `Papers.«arxiv-2212.07735».Game`: dependent higher-order game `(Xt, R, q, φt)` with subgame
  restriction `Game.subgame` and optimal outcome `Game.optimalOutcome`.
- `Papers.«arxiv-2212.07735».Strategy`, `Papers.«arxiv-2212.07735».Strategy.spath`: strategy trees
  and strategic paths.
- `Papers.«arxiv-2212.07735».IsOptimalStrategy`, `Papers.«arxiv-2212.07735».Game.IsOptimal`:
  generalized subgame perfect equilibrium predicate on strategies.
- `Papers.«arxiv-2212.07735».outcome_spath_eq_kSequence`,
  `Papers.«arxiv-2212.07735».Game.IsOptimal.outcome_spath_eq_optimalOutcome`: Optimality Theorem
  showing that the outcome along any optimal strategy's strategic path equals the game's optimal
  outcome.

## Source correspondence

- `DTT.tex`:
  - Section 3.1 (`\label{subsec:quantifiers}`):
    - Definition (`\label{def:quantifier}`, Quantifiers): `Papers.«arxiv-2212.07735».Quantifier`
    - Definition (Quantifier tree): `Papers.«arxiv-2212.07735».QuantifierTree`
    - Definition (`\label{def-quant-prod}`, Binary dependent product of quantifiers):
      `Papers.«arxiv-2212.07735».quantProd`
    - Definition (`\label{def-K-sequence}`, K-sequence): `Papers.«arxiv-2212.07735».kSequence`
  - Section 3.2:
    - Definition (`\label{def:game}`, Dependent higher-order game):
      `Papers.«arxiv-2212.07735».Game`
    - Definition (Optimal outcome): `Papers.«arxiv-2212.07735».Game.optimalOutcome`
  - Section 4 (`\label{sec:strategies-standard}`):
    - Definition (Type of strategies): `Papers.«arxiv-2212.07735».Strategy`
    - Definition (Strategic path): `Papers.«arxiv-2212.07735».Strategy.spath`
    - Definition (`\label{def:strategy}`, Optimal strategies):
      `Papers.«arxiv-2212.07735».IsOptimalStrategy`, `Papers.«arxiv-2212.07735».Game.IsOptimal`
    - Theorem (Optimality theorem): `Papers.«arxiv-2212.07735».outcome_spath_eq_kSequence`,
      `Papers.«arxiv-2212.07735».Game.IsOptimal.outcome_spath_eq_optimalOutcome`

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_07735

universe u v r

/-- Generalized quantifiers over a move type `X : Type u` with outcomes in `R : Type r`
(`K X = (X → R) → R` in `arXiv:2212.07735v1`). -/
abbrev Quantifier (R : Type r) (X : Type u) : Type (max u r) :=
  (X → R) → R

/-- Quantifier trees over a dependent type tree `Xt : TypeTree.{u}` (`𝒦 Xt` in
`arXiv:2212.07735v1`). -/
abbrev QuantifierTree (R : Type r) (Xt : TypeTree.{u}) : Type (max u r) :=
  Structure (Quantifier R) Xt

/-- Binary dependent product of quantifiers (`φ ⊗^K γ` in `arXiv:2212.07735v1`): given
`φ : Quantifier R X` and `γ : ∀ x : X, Quantifier R (Y x)`, combines them into a quantifier
on `Σ x : X, Y x`. -/
def quantProd {R : Type r} {X : Type u} {Y : X → Type v}
    (φ : Quantifier R X) (γ : ∀ x : X, Quantifier R (Y x)) :
    Quantifier R (Σ x : X, Y x) :=
  fun q ↦ φ fun x ↦ γ x fun y ↦ q ⟨x, y⟩

/-- Definitional evaluation formula for `quantProd`. -/
@[simp, grind =]
theorem quantProd_apply {R : Type r} {X : Type u} {Y : X → Type v}
    (φ : Quantifier R X) (γ : ∀ x : X, Quantifier R (Y x)) (q : (Σ x : X, Y x) → R) :
    quantProd φ γ q = φ fun x ↦ γ x fun y ↦ q ⟨x, y⟩ :=
  rfl

/-- Iterated product of quantifiers along a quantifier tree (`K-sequence` in
`arXiv:2212.07735v1`), producing a single quantifier on `Path Xt`. -/
def kSequence {R : Type r} :
    ∀ {Xt : TypeTree.{u}}, QuantifierTree R Xt → Quantifier R (Path Xt)
  | .empty, _ => fun q ↦ q Path.empty
  | .branch _ _, (φ, φf) => quantProd φ fun x ↦ kSequence (φf x)

/-- Evaluation of `kSequence` on the canonical empty quantifier tree. -/
@[simp, grind =]
theorem kSequence_empty {R : Type r} (q : Path (.empty : TypeTree.{u}) → R) :
    kSequence (Structure.empty (Quantifier R)) q = q Path.empty :=
  rfl

/-- Evaluation of `kSequence` on any quantifier tree over the empty type tree. -/
theorem kSequence_empty' {R : Type r} (φt : QuantifierTree R (.empty : TypeTree.{u}))
    (q : Path (.empty : TypeTree.{u}) → R) :
    kSequence φt q = q Path.empty :=
  rfl

/-- Recursive unfolding of `kSequence` on a branching quantifier tree `Structure.cons φ φf`. -/
@[simp, grind =]
theorem kSequence_cons {R : Type r} {X : Type u} {Xf : X → TypeTree.{u}}
    (φ : Quantifier R X) (φf : ∀ x : X, QuantifierTree R (Xf x)) :
    kSequence (Structure.cons φ φf) = quantProd φ fun x ↦ kSequence (φf x) :=
  rfl

/-- Pointwise evaluation of `kSequence` on a branching quantifier tree `Structure.cons φ φf`. -/
theorem kSequence_cons_apply {R : Type r} {X : Type u} {Xf : X → TypeTree.{u}}
    (φ : Quantifier R X) (φf : ∀ x : X, QuantifierTree R (Xf x))
    (q : Path (.branch X Xf) → R) :
    kSequence (Structure.cons φ φf) q =
      φ fun x ↦ kSequence (φf x) fun ys ↦ q (Path.cons x ys) :=
  rfl

/-- A finite dependent higher-order game `(Xt, R, q, φt)` over a dependent type tree
`Xt : TypeTree.{u}` and outcome type `R : Type r`. -/
@[ext]
structure Game (Xt : TypeTree.{u}) (R : Type r) : Type (max u r) where
  /-- Outcome function assigning a payoff in `R` to each complete path of moves. -/
  outcome : Path Xt → R
  /-- Quantifier tree specifying the objective at each internal game position. -/
  quantifiers : QuantifierTree R Xt

namespace Game

/-- Restriction of a game on `branch X Xf` to the subgame reached after initial move `x : X`. -/
def subgame {X : Type u} {Xf : X → TypeTree.{u}} {R : Type r}
    (g : Game (.branch X Xf) R) (x : X) : Game (Xf x) R where
  outcome ys := g.outcome (Path.cons x ys)
  quantifiers := g.quantifiers.forest x

/-- Outcome function of a subgame after initial move `x`. -/
@[simp, grind =]
theorem subgame_outcome {X : Type u} {Xf : X → TypeTree.{u}} {R : Type r}
    (g : Game (.branch X Xf) R) (x : X) (ys : Path (Xf x)) :
    (g.subgame x).outcome ys = g.outcome (Path.cons x ys) :=
  rfl

/-- Quantifier tree of a subgame after initial move `x`. -/
@[simp, grind =]
theorem subgame_quantifiers {X : Type u} {Xf : X → TypeTree.{u}} {R : Type r}
    (g : Game (.branch X Xf) R) (x : X) :
    (g.subgame x).quantifiers = g.quantifiers.forest x :=
  rfl

/-- The optimal outcome `K-sequence(φt)(q)` of a dependent higher-order game. -/
def optimalOutcome {Xt : TypeTree.{u}} {R : Type r} (g : Game Xt R) : R :=
  kSequence g.quantifiers g.outcome

/-- Unfolding identity for `Game.optimalOutcome`. -/
theorem optimalOutcome_def {Xt : TypeTree.{u}} {R : Type r} (g : Game Xt R) :
    g.optimalOutcome = kSequence g.quantifiers g.outcome :=
  rfl

/-- Evaluation of `Game.optimalOutcome` on an explicitly constructed game `⟨q, φt⟩`. -/
@[simp, grind =]
theorem optimalOutcome_mk {Xt : TypeTree.{u}} {R : Type r}
    (q : Path Xt → R) (φt : QuantifierTree R Xt) :
    (⟨q, φt⟩ : Game Xt R).optimalOutcome = kSequence φt q :=
  rfl

end Game

/-- The type of strategies over a type tree `Xt : TypeTree.{u}` (`Strategy Xt = structure id Xt`
in `arXiv:2212.07735v1`). -/
abbrev Strategy (Xt : TypeTree.{u}) : Type u :=
  Structure (fun X ↦ X) Xt

namespace Strategy

/-- Structural identification `Strategy .empty = PUnit.{u + 1}`. -/
theorem empty_type_def : Strategy (.empty : TypeTree.{u}) = PUnit.{u + 1} :=
  rfl

/-- Structural identification `Strategy (X :: Xf) = X × ((x : X) → Strategy (Xf x))`. -/
theorem branch_type_def (X : Type u) (Xf : X → TypeTree.{u}) :
    Strategy (.branch X Xf) = (X × ((x : X) → Strategy (Xf x))) :=
  rfl

/-- The strategic path `spath σ : Path Xt` traced by executing a strategy `σ : Strategy Xt`. -/
def spath : ∀ {Xt : TypeTree.{u}}, Strategy Xt → Path Xt
  | .empty, _ => Path.empty
  | .branch _ _, (x, σf) => Path.cons x (spath (σf x))

/-- Strategic path of the canonical empty strategy. -/
@[simp, grind =]
theorem spath_empty : spath (Structure.empty (fun X : Type u ↦ X)) = Path.empty :=
  rfl

/-- Strategic path of any strategy over the empty type tree. -/
theorem spath_empty' (σ : Strategy (.empty : TypeTree.{u})) : spath σ = Path.empty :=
  rfl

/-- Recursive unfolding of `Strategy.spath` on a branching strategy `Structure.cons x₀ σf`. -/
@[simp, grind =]
theorem spath_cons {X : Type u} {Xf : X → TypeTree.{u}}
    (x₀ : X) (σf : ∀ x : X, Strategy (Xf x)) :
    spath (Structure.cons x₀ σf) = Path.cons x₀ (spath (σf x₀)) :=
  rfl

end Strategy

/-- Generalized subgame perfect equilibrium predicate (`Optimal` strategy in
`arXiv:2212.07735v1`): a strategy `σ` on `Xt` is optimal with respect to outcome function `q`
and quantifier tree `φt` if at every branching node `x₀ :: σf`, `x₀` matches `φ` on the outcomes
of playing `σf x` from every response `x`, and every subtree strategy `σf x` is optimal in the
corresponding subgame. -/
def IsOptimalStrategy {R : Type r} :
    ∀ {Xt : TypeTree.{u}}, (Path Xt → R) → QuantifierTree R Xt → Strategy Xt → Prop
  | .empty, _, _, _ => True
  | .branch _ _, q, (φ, φf), (x₀, σf) =>
    let qSub := fun x ys ↦ q (Path.cons x ys)
    qSub x₀ (Strategy.spath (σf x₀)) = φ (fun x ↦ qSub x (Strategy.spath (σf x))) ∧
      ∀ x, IsOptimalStrategy (qSub x) (φf x) (σf x)

/-- Every strategy over the empty type tree is optimal. -/
@[simp, grind =]
theorem isOptimalStrategy_empty {R : Type r} (q : Path (.empty : TypeTree.{u}) → R)
    (φt : QuantifierTree R (.empty : TypeTree.{u})) (σ : Strategy (.empty : TypeTree.{u})) :
    IsOptimalStrategy q φt σ ↔ True :=
  Iff.rfl

/-- Characterization of `IsOptimalStrategy` on a branching strategy `Structure.cons x₀ σf`. -/
theorem isOptimalStrategy_cons_iff {R : Type r} {X : Type u} {Xf : X → TypeTree.{u}}
    (q : Path (.branch X Xf) → R) (φ : Quantifier R X) (φf : ∀ x : X, QuantifierTree R (Xf x))
    (x₀ : X) (σf : ∀ x : X, Strategy (Xf x)) :
    IsOptimalStrategy q (Structure.cons φ φf) (Structure.cons x₀ σf) ↔
      q (Path.cons x₀ (Strategy.spath (σf x₀))) =
        φ (fun x ↦ q (Path.cons x (Strategy.spath (σf x)))) ∧
      ∀ x : X, IsOptimalStrategy (fun ys ↦ q (Path.cons x ys)) (φf x) (σf x) :=
  Iff.rfl

namespace Game

/-- Optimality of a strategy `σ : Strategy Xt` for a bundled game `g : Game Xt R`. -/
def IsOptimal {Xt : TypeTree.{u}} {R : Type r} (g : Game Xt R) (σ : Strategy Xt) : Prop :=
  IsOptimalStrategy g.outcome g.quantifiers σ

/-- Unfolding equivalence for `Game.IsOptimal`. -/
theorem isOptimal_def {Xt : TypeTree.{u}} {R : Type r} (g : Game Xt R) (σ : Strategy Xt) :
    g.IsOptimal σ ↔ IsOptimalStrategy g.outcome g.quantifiers σ :=
  Iff.rfl

/-- Characterization of `Game.IsOptimal` on a branching strategy `Structure.cons x₀ σf`. -/
theorem isOptimal_cons_iff {X : Type u} {Xf : X → TypeTree.{u}} {R : Type r}
    (g : Game (.branch X Xf) R) (x₀ : X) (σf : ∀ x : X, Strategy (Xf x)) :
    g.IsOptimal (Structure.cons x₀ σf) ↔
      (g.subgame x₀).outcome (Strategy.spath (σf x₀)) =
        g.quantifiers.head (fun x ↦ (g.subgame x).outcome (Strategy.spath (σf x))) ∧
      ∀ x : X, (g.subgame x).IsOptimal (σf x) := by
  have hEq := isOptimalStrategy_cons_iff g.outcome g.quantifiers.head g.quantifiers.forest x₀ σf
  simp only [Structure.cons_head_forest] at hEq
  exact hEq

/-- Restricting an optimal strategy `σ` for `g` to any initial move `x` yields an optimal
strategy for the subgame `g.subgame x`. -/
theorem IsOptimal.subgame {X : Type u} {Xf : X → TypeTree.{u}} {R : Type r}
    {g : Game (.branch X Xf) R} {σ : Strategy (.branch X Xf)} (hσ : g.IsOptimal σ) (x : X) :
    (g.subgame x).IsOptimal (σ.forest x) := by
  have hσ' : g.IsOptimal (Structure.cons σ.head σ.forest) := by
    simpa only [Structure.cons_head_forest] using hσ
  exact ((isOptimal_cons_iff g σ.head σ.forest).mp hσ').2 x

end Game

/-- **Optimality Theorem** (`arXiv:2212.07735v1`, Section 4): if `σ : Strategy Xt` is an
optimal strategy for `(Xt, R, q, φt)`, then the outcome along the strategic path `spath σ`
equals the optimal outcome `kSequence φt q`. -/
theorem outcome_spath_eq_kSequence {R : Type r} :
    ∀ {Xt : TypeTree.{u}} {q : Path Xt → R} {φt : QuantifierTree R Xt} {σ : Strategy Xt},
      IsOptimalStrategy q φt σ → q (Strategy.spath σ) = kSequence φt q
  | .empty, q, _, _, _ => by
    simp only [Strategy.spath_empty', kSequence_empty']
  | .branch X Xf, q, φt, σ, hOpt => by
    have hOpt' : IsOptimalStrategy q (Structure.cons φt.head φt.forest)
        (Structure.cons σ.head σ.forest) := by
      simpa only [Structure.cons_head_forest] using hOpt
    obtain ⟨hHead, hSub⟩ :=
      (isOptimalStrategy_cons_iff q φt.head φt.forest σ.head σ.forest).mp hOpt'
    have hIH : ∀ x : X,
        q (Path.cons x (Strategy.spath (σ.forest x))) =
          kSequence (φt.forest x) fun ys ↦ q (Path.cons x ys) :=
      fun x ↦ outcome_spath_eq_kSequence (hSub x)
    calc
      q (Strategy.spath σ)
          = q (Strategy.spath (Structure.cons σ.head σ.forest)) := by
            simp only [Structure.cons_head_forest]
      _ = q (Path.cons σ.head (Strategy.spath (σ.forest σ.head))) := by
            simp only [Strategy.spath_cons]
      _ = φt.head (fun x ↦ q (Path.cons x (Strategy.spath (σ.forest x)))) := hHead
      _ = φt.head (fun x ↦ kSequence (φt.forest x) fun ys ↦ q (Path.cons x ys)) :=
            congrArg φt.head (funext hIH)
      _ = kSequence (Structure.cons φt.head φt.forest) q := by
            rw [kSequence_cons_apply]
      _ = kSequence φt q := by
            simp only [Structure.cons_head_forest]

/-- **Optimality Theorem** (bundled `Game` form): for any game `g` and optimal strategy `σ`,
the outcome along `spath σ` equals `g.optimalOutcome`. -/
theorem Game.IsOptimal.outcome_spath_eq_optimalOutcome {Xt : TypeTree.{u}} {R : Type r}
    {g : Game Xt R} {σ : Strategy Xt} (hσ : g.IsOptimal σ) :
    g.outcome (Strategy.spath σ) = g.optimalOutcome :=
  outcome_spath_eq_kSequence hσ

/-! ### Concrete two-level dependent game non-vacuity and optimality benchmarks -/

/-- Concrete integer payoff function on paths of `twoLevelTree`: assigns payoffs `5, 2` on the
`false` (`Fin 2`) branch and `6, 3, 4` on the `true` (`Fin 3`) branch. -/
def twoLevelOutcome : Path twoLevelTree → Int
  | ⟨false, ⟨(y : Fin 2), _⟩⟩ => if y = 0 then 5 else 2
  | ⟨true, ⟨(y : Fin 3), _⟩⟩ => if y = 0 then 6 else if y = 1 then 3 else 4

/-- Unfolding lemma for `twoLevelOutcome`. -/
theorem twoLevelOutcome_def :
    twoLevelOutcome = fun
      | ⟨false, ⟨(y : Fin 2), _⟩⟩ => if y = 0 then 5 else 2
      | ⟨true, ⟨(y : Fin 3), _⟩⟩ => if y = 0 then 6 else if y = 1 then 3 else 4 := by
  funext p
  rcases p with ⟨b, ⟨y, u⟩⟩
  cases b <;> rfl

/-- Concrete two-ply dependent max-min game on `twoLevelTree` with root maximizer on `Bool`
and second-ply minimizers on `Fin 2` (after `false`) and `Fin 3` (after `true`). -/
def twoLevelGame : Game twoLevelTree Int where
  outcome := twoLevelOutcome
  quantifiers :=
    Structure.cons (fun p : Bool → Int ↦ max (p false) (p true)) fun
      | false =>
        Structure.cons (fun p : Fin 2 → Int ↦ min (p 0) (p 1)) fun _ ↦
          Structure.empty (Quantifier Int)
      | true =>
        Structure.cons (fun p : Fin 3 → Int ↦ min (p 0) (min (p 1) (p 2))) fun _ ↦
          Structure.empty (Quantifier Int)

/-- Outcome function of `twoLevelGame`. -/
@[simp, grind =]
theorem twoLevelGame_outcome : twoLevelGame.outcome = twoLevelOutcome :=
  rfl

/-- Quantifier tree of `twoLevelGame`. -/
@[simp, grind =]
theorem twoLevelGame_quantifiers :
    twoLevelGame.quantifiers =
      Structure.cons (fun p : Bool → Int ↦ max (p false) (p true)) fun
        | false =>
          Structure.cons (fun p : Fin 2 → Int ↦ min (p 0) (p 1)) fun _ ↦
            Structure.empty (Quantifier Int)
        | true =>
          Structure.cons (fun p : Fin 3 → Int ↦ min (p 0) (min (p 1) (p 2))) fun _ ↦
            Structure.empty (Quantifier Int) :=
  rfl

/-- Explicit optimal strategy for `twoLevelGame`, choosing `true` at the root and minimizing
responses `(1 : Fin 2)` and `(1 : Fin 3)` in the two subgames. -/
def twoLevelOptimalStrategy : Strategy twoLevelTree :=
  Structure.cons true fun
    | false => Structure.cons (1 : Fin 2) fun _ ↦ Structure.empty (fun X ↦ X)
    | true => Structure.cons (1 : Fin 3) fun _ ↦ Structure.empty (fun X ↦ X)

/-- Unfolding lemma for `twoLevelOptimalStrategy`. -/
theorem twoLevelOptimalStrategy_def :
    twoLevelOptimalStrategy =
      Structure.cons true fun
        | false => Structure.cons (1 : Fin 2) fun _ ↦ Structure.empty (fun X ↦ X)
        | true => Structure.cons (1 : Fin 3) fun _ ↦ Structure.empty (fun X ↦ X) :=
  rfl

/-- Non-vacuity witness proving that `twoLevelOptimalStrategy` is optimal for `twoLevelGame`. -/
theorem twoLevelOptimalStrategy_isOptimal : twoLevelGame.IsOptimal twoLevelOptimalStrategy := by
  let g : Game (TypeTree.branch Bool fun b ↦
      TypeTree.branch (twoLevelSecondMove b) fun _ ↦ TypeTree.empty) Int := twoLevelGame
  change g.IsOptimal (Structure.cons true fun
    | false => Structure.cons (1 : Fin 2) fun _ ↦ Structure.empty (fun X ↦ X)
    | true => Structure.cons (1 : Fin 3) fun _ ↦ Structure.empty (fun X ↦ X))
  rw [Game.isOptimal_cons_iff]
  refine ⟨rfl, fun b ↦ ?_⟩
  cases b with
  | false =>
    let gf : Game (TypeTree.branch (Fin 2) fun _ ↦ TypeTree.empty) Int := g.subgame false
    change gf.IsOptimal (Structure.cons (1 : Fin 2) fun _ ↦ Structure.empty (fun X ↦ X))
    rw [Game.isOptimal_cons_iff]
    exact ⟨rfl, fun _ ↦ trivial⟩
  | true =>
    let gt : Game (TypeTree.branch (Fin 3) fun _ ↦ TypeTree.empty) Int := g.subgame true
    change gt.IsOptimal (Structure.cons (1 : Fin 3) fun _ ↦ Structure.empty (fun X ↦ X))
    rw [Game.isOptimal_cons_iff]
    exact ⟨rfl, fun _ ↦ trivial⟩

/-- Verification via the Optimality Theorem that the outcome along `twoLevelOptimalStrategy`'s
strategic path and `twoLevelGame.optimalOutcome` both equal `3`. -/
theorem twoLevelOptimalStrategy_outcome :
    twoLevelGame.outcome (Strategy.spath twoLevelOptimalStrategy) = 3 ∧
      twoLevelGame.optimalOutcome = 3 := by
  have hOpt : twoLevelGame.optimalOutcome = 3 := rfl
  refine ⟨?_, hOpt⟩
  rw [twoLevelOptimalStrategy_isOptimal.outcome_spath_eq_optimalOutcome]
  exact hOpt

/-- Explicit suboptimal strategy for `twoLevelGame`, selecting `false` at the root instead of
the maximizing move `true`. -/
def twoLevelSuboptimalStrategy : Strategy twoLevelTree :=
  Structure.cons false fun
    | false => Structure.cons (1 : Fin 2) fun _ ↦ Structure.empty (fun X ↦ X)
    | true => Structure.cons (1 : Fin 3) fun _ ↦ Structure.empty (fun X ↦ X)

/-- Unfolding lemma for `twoLevelSuboptimalStrategy`. -/
theorem twoLevelSuboptimalStrategy_def :
    twoLevelSuboptimalStrategy =
      Structure.cons false fun
        | false => Structure.cons (1 : Fin 2) fun _ ↦ Structure.empty (fun X ↦ X)
        | true => Structure.cons (1 : Fin 3) fun _ ↦ Structure.empty (fun X ↦ X) :=
  rfl

/-- Negative optimality benchmark proving that `twoLevelSuboptimalStrategy` is not optimal for
`twoLevelGame`. -/
theorem twoLevelSuboptimalStrategy_not_isOptimal :
    ¬ twoLevelGame.IsOptimal twoLevelSuboptimalStrategy := by
  let g : Game (TypeTree.branch Bool fun b ↦
      TypeTree.branch (twoLevelSecondMove b) fun _ ↦ TypeTree.empty) Int := twoLevelGame
  change ¬ g.IsOptimal (Structure.cons false fun
    | false => Structure.cons (1 : Fin 2) fun _ ↦ Structure.empty (fun X ↦ X)
    | true => Structure.cons (1 : Fin 3) fun _ ↦ Structure.empty (fun X ↦ X))
  rw [Game.isOptimal_cons_iff]
  rintro ⟨hHead, _⟩
  exact absurd hHead (by decide)

end Papers.arxiv_2212_07735
