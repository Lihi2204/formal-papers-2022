module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Martín Escardó and Paulo Oliva, "Higher-order Games with Dependent Types", arXiv:2212.07735 (v2),
https://arxiv.org/abs/2212.07735. Original paper copyright (c) 2022–2023 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2212_07735.TicTacToe
public import Papers.arxiv_2212_07735.TicTacToeOutcome

/-!
# Running Examples: Existential Quantifiers and the Eight Queens Game

This module re-exports the order-quantifier and Tic-Tac-Toe / Anti-Tic-Tac-Toe formalization
from `Papers.«arxiv-2212.07735».TicTacToe` and formalizes the existential quantifier, existential
selection function, and Eight Queens higher-order game from Sections 3 and 4 of Martín Escardó
and Paulo Oliva, *"Higher-order Games with Dependent Types"* (`arXiv:2212.07735v2`):

## Main declarations

- `existsQuantifier`, `existsQuantifier_eq_true_iff`, `existsSelection`,
  `existsSelection_attains_existsQuantifier`: Boolean existential quantifier `(X → Bool) → Bool`
  on finite move types, its witnessing selection function, and proof of attainability.
- `IsExistsQuantifierTree`, `kSequence_eq_true_iff_exists_of_isExists`: characterization of
  iterated existential quantifier product `kSequence` in terms of path existence.
- `queensAttack`, `queensAttack_symm`, `queensAttack_eq_true_iff`, `nonAttackingList`,
  `nonAttackingList_eq_true_iff`, `eightQueensTree`, `eightQueensPositionsAt`,
  `eightQueensPositions`, `eightQueensPositions_length`, `eightQueensPositions_nodup`,
  `eightQueensOutcome`, `eightQueensOutcome_eq_true_iff`, `eightQueensQTree`,
  `eightQueensSTree`, `eightQueensSTree_attains`, `eightQueensGame`,
  `eightQueensSolutionPath`, `eightQueensOutcome_solutionPath`,
  `eightQueensGame_optimalOutcome`, `eightQueens_strategy_isOptimal`,
  `eightQueens_strategy_outcome`: dependent-type-tree formalization of the Eight Queens puzzle,
  extracted queen coordinates and pairwise non-attack characterization, attainability of its
  existential quantifier tree, optimal strategy via `SelectionTree.strategy`, and verified optimal
  outcome `true`.

## Source correspondence

- `DTT.tex`:
  - Section 3 (`\label{sec:games-standard}`):
    - Example (`\label{def:eight-queens-game}`, Eight Queens):
      `Papers.«arxiv-2212.07735».existsQuantifier`, `Papers.«arxiv-2212.07735».eightQueensTree`,
      `Papers.«arxiv-2212.07735».eightQueensPositions`,
      `Papers.«arxiv-2212.07735».eightQueensOutcome`,
      `Papers.«arxiv-2212.07735».eightQueensOutcome_eq_true_iff`,
      `Papers.«arxiv-2212.07735».eightQueensQTree`,
      `Papers.«arxiv-2212.07735».eightQueensGame`,
      `Papers.«arxiv-2212.07735».eightQueensGame_optimalOutcome`
  - Section 4 (`\label{sec:strategies-standard}`):
    - Selection function and optimal strategy for Eight Queens:
      `Papers.«arxiv-2212.07735».existsSelection`,
      `Papers.«arxiv-2212.07735».existsSelection_attains_existsQuantifier`,
      `Papers.«arxiv-2212.07735».eightQueensSTree`,
      `Papers.«arxiv-2212.07735».eightQueensSTree_attains`,
      `Papers.«arxiv-2212.07735».eightQueens_strategy_isOptimal`,
      `Papers.«arxiv-2212.07735».eightQueens_strategy_outcome`

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_07735

universe u

section EightQueensSection

/-- Boolean existential quantifier `(X → Bool) → Bool` over a finite move type `X`. -/
def existsQuantifier {X : Type u} [Fintype X] : Quantifier Bool X :=
  fun p ↦ decide (∃ x : X, p x = true)

/-- Characterization of `existsQuantifier p = true` as existence of a satisfying move. -/
theorem existsQuantifier_eq_true_iff {X : Type u} [Fintype X] (p : X → Bool) :
    existsQuantifier p = true ↔ ∃ x : X, p x = true :=
  decide_eq_true_iff

/-- Boolean existential selection function `(X → Bool) → X` over a finite nonempty move type `X`,
choosing a witness `x` with `p x = true` when one exists (`arXiv:2212.07735v2`). -/
noncomputable def existsSelection {X : Type u} [Fintype X] [Nonempty X] : Selection Bool X :=
  fun p ↦ if h : ∃ x : X, p x = true then Classical.choose h else Classical.arbitrary X

/-- `existsSelection` attains `existsQuantifier` over any finite nonempty move type `X`. -/
theorem existsSelection_attains_existsQuantifier {X : Type u} [Fintype X] [Nonempty X] :
    Selection.Attains (existsSelection (X := X)) existsQuantifier := by
  intro p
  dsimp only [existsSelection, existsQuantifier]
  split_ifs with h
  · rw [Classical.choose_spec h, decide_eq_true h]
  · simp only [decide_eq_false h, Bool.eq_false_iff, ne_eq]
    intro hp
    exact h ⟨_, hp⟩

/-- Predicate expressing that every internal node quantifier in `φt : QuantifierTree Bool Xt`
characterizes existential quantification. -/
def IsExistsQuantifierTree : ∀ {Xt : TypeTree.{u}}, QuantifierTree Bool Xt → Prop
  | .empty, _ => True
  | .branch X _, (φ, φf) =>
    (∀ p : X → Bool, φ p = true ↔ ∃ x : X, p x = true) ∧ ∀ x : X, IsExistsQuantifierTree (φf x)

/-- For any tree of existential quantifiers `φt`, `kSequence φt q = true` holds if and only if
there exists a winning path `xs : Path Xt` with `q xs = true`. -/
theorem kSequence_eq_true_iff_exists_of_isExists :
    ∀ {Xt : TypeTree.{u}} {φt : QuantifierTree Bool Xt},
      IsExistsQuantifierTree φt → ∀ q : Path Xt → Bool, kSequence φt q = true ↔ ∃ xs, q xs = true
  | .empty, _, _, q => by
    constructor
    · intro hq
      exact ⟨Path.empty, hq⟩
    · rintro ⟨xs, hq⟩
      simpa only [Path.eq_empty xs, kSequence_empty'] using hq
  | .branch X _, (φ, φf), ⟨hRoot, hSub⟩, q => by
    change kSequence (Structure.cons φ φf) q = true ↔ ∃ xs : Path (.branch X _), q xs = true
    rw [kSequence_cons_apply, hRoot]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨ys, hys⟩ := (kSequence_eq_true_iff_exists_of_isExists (hSub x) _).mp hx
      exact ⟨Path.cons x ys, hys⟩
    · rintro ⟨⟨x, ys⟩, hq⟩
      exact ⟨x, (kSequence_eq_true_iff_exists_of_isExists (hSub x) _).mpr ⟨ys, hq⟩⟩

/-- Two chessboard coordinates `(r₁, c₁), (r₂, c₂) : Fin 8 × Fin 8` attack each other as queens
if they share a row, column, or diagonal. -/
def queensAttack (p₁ p₂ : Fin 8 × Fin 8) : Bool :=
  p₁.1 == p₂.1 || p₁.2 == p₂.2 ||
    Int.natAbs ((p₁.1 : Int) - p₂.1) == Int.natAbs ((p₁.2 : Int) - p₂.2)

/-- Characterization of `queensAttack p₁ p₂ = true` in terms of row, column, or diagonal
equality. -/
theorem queensAttack_eq_true_iff (p₁ p₂ : Fin 8 × Fin 8) :
    queensAttack p₁ p₂ = true ↔
      p₁.1 = p₂.1 ∨ p₁.2 = p₂.2 ∨
        Int.natAbs ((p₁.1 : Int) - p₂.1) = Int.natAbs ((p₁.2 : Int) - p₂.2) := by
  simp only [queensAttack, Bool.or_eq_true, beq_iff_eq, or_assoc]

/-- Symmetry of the queen-attack relation `queensAttack`. -/
theorem queensAttack_symm (p₁ p₂ : Fin 8 × Fin 8) :
    queensAttack p₁ p₂ = queensAttack p₂ p₁ := by
  rw [Bool.eq_iff_iff, queensAttack_eq_true_iff, queensAttack_eq_true_iff]
  have hAbs (a b : Fin 8) : Int.natAbs ((a : Int) - b) = Int.natAbs ((b : Int) - a) := by
    rw [← Int.neg_sub (a : Int) (b : Int), Int.natAbs_neg]
  rw [hAbs p₁.1 p₂.1, hAbs p₁.2 p₂.2]
  constructor <;> rintro (h | h | h)
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr h)
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr h)

/-- Check that no two queens in a placement list attack one another. -/
def nonAttackingList : List (Fin 8 × Fin 8) → Bool
  | [] => true
  | p :: ps => ps.all (fun q ↦ !queensAttack p q) && nonAttackingList ps

/-- Characterization of `nonAttackingList ps = true` as pairwise non-attack along `ps`. -/
theorem nonAttackingList_eq_true_iff (ps : List (Fin 8 × Fin 8)) :
    nonAttackingList ps = true ↔ ps.Pairwise (fun p₁ p₂ ↦ queensAttack p₁ p₂ = false) := by
  induction ps with
  | nil => exact ⟨fun _ ↦ List.Pairwise.nil, fun _ ↦ rfl⟩
  | cons p ps ih =>
    simp only [nonAttackingList, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      List.pairwise_cons, ih]

/-- Dependent type tree of remaining depth `rem` over unused chessboard squares `Fin 8 × Fin 8`
(`arXiv:2212.07735v2`, Example `\label{def:eight-queens-game}`). -/
def eightQueensTreeAt : Nat → List (Fin 8 × Fin 8) → TypeTree.{0}
  | 0, _ => .empty
  | rem + 1, used =>
    .branch { p : Fin 8 × Fin 8 // p ∉ used } fun p ↦ eightQueensTreeAt rem (p.1 :: used)

/-- Eight Queens type tree of depth 8 starting from the empty chessboard. -/
def eightQueensTree : TypeTree.{0} :=
  eightQueensTreeAt 8 []

/-- Unfolding lemma for `eightQueensTree`. -/
theorem eightQueensTree_def :
    eightQueensTree = eightQueensTreeAt 8 [] :=
  rfl

/-- Extract the list of placed queen coordinates along a path in `eightQueensTreeAt rem used`. -/
def eightQueensPositionsAt :
    ∀ (rem : Nat) (used : List (Fin 8 × Fin 8)),
      Path (eightQueensTreeAt rem used) → List (Fin 8 × Fin 8)
  | 0, _, _ => []
  | rem + 1, used, ⟨p, xs⟩ => p.1 :: eightQueensPositionsAt rem (p.1 :: used) xs

/-- Extract the list of 8 placed queen coordinates along a path in `eightQueensTree`. -/
def eightQueensPositions : Path eightQueensTree → List (Fin 8 × Fin 8) :=
  eightQueensPositionsAt 8 []

/-- Unfolding lemma for `eightQueensPositions`. -/
theorem eightQueensPositions_def :
    eightQueensPositions = eightQueensPositionsAt 8 [] :=
  rfl

private theorem eightQueensPositionsAt_length :
    ∀ (rem : Nat) (used : List (Fin 8 × Fin 8)) (xs : Path (eightQueensTreeAt rem used)),
      (eightQueensPositionsAt rem used xs).length = rem
  | 0, _, _ => rfl
  | rem + 1, used, ⟨p, xs⟩ => by
    simp only [eightQueensPositionsAt, List.length_cons,
      eightQueensPositionsAt_length rem (p.1 :: used) xs]

/-- Every path in `eightQueensTree` places `8` queens. -/
theorem eightQueensPositions_length (xs : Path eightQueensTree) :
    (eightQueensPositions xs).length = 8 :=
  eightQueensPositionsAt_length 8 [] xs

private theorem eightQueensPositionsAt_nodup_and_disjoint :
    ∀ (rem : Nat) (used : List (Fin 8 × Fin 8)) (xs : Path (eightQueensTreeAt rem used)),
      (eightQueensPositionsAt rem used xs).Nodup ∧
        ∀ q ∈ eightQueensPositionsAt rem used xs, q ∉ used
  | 0, _, _ => ⟨List.nodup_nil, fun _ h ↦ absurd h List.not_mem_nil⟩
  | rem + 1, used, ⟨p, xs⟩ => by
    obtain ⟨hNodup, hDisj⟩ := eightQueensPositionsAt_nodup_and_disjoint rem (p.1 :: used) xs
    refine ⟨?_, ?_⟩
    · dsimp only [eightQueensPositionsAt]
      rw [List.nodup_cons]
      exact ⟨fun hMem ↦ hDisj p.1 hMem List.mem_cons_self, hNodup⟩
    · intro q hq
      dsimp only [eightQueensPositionsAt] at hq
      rw [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact p.2
      · exact fun hMem ↦ hDisj q hq (List.mem_cons_of_mem p.1 hMem)

/-- Every path in `eightQueensTree` places queens on pairwise distinct coordinates. -/
theorem eightQueensPositions_nodup (xs : Path eightQueensTree) :
    (eightQueensPositions xs).Nodup :=
  (eightQueensPositionsAt_nodup_and_disjoint 8 [] xs).1

/-- Outcome function checking whether the 8 placed queens are mutually non-attacking. -/
def eightQueensOutcomeAt :
    ∀ (rem : Nat) (used : List (Fin 8 × Fin 8)), Path (eightQueensTreeAt rem used) → Bool
  | 0, used, _ => nonAttackingList used
  | rem + 1, used, ⟨p, xs⟩ => eightQueensOutcomeAt rem (p.1 :: used) xs

/-- Outcome function `Path eightQueensTree → Bool` for Eight Queens. -/
def eightQueensOutcome : Path eightQueensTree → Bool :=
  eightQueensOutcomeAt 8 []

/-- Unfolding lemma for `eightQueensOutcome`. -/
theorem eightQueensOutcome_def :
    eightQueensOutcome = eightQueensOutcomeAt 8 [] :=
  rfl

private theorem eightQueensOutcomeAt_eq_nonAttackingList :
    ∀ (rem : Nat) (used : List (Fin 8 × Fin 8)) (xs : Path (eightQueensTreeAt rem used)),
      eightQueensOutcomeAt rem used xs =
        nonAttackingList ((eightQueensPositionsAt rem used xs).reverse ++ used)
  | 0, used, _ => rfl
  | rem + 1, used, ⟨p, xs⟩ => by
    calc
      eightQueensOutcomeAt (rem + 1) used ⟨p, xs⟩
          = eightQueensOutcomeAt rem (p.1 :: used) xs := rfl
      _ = nonAttackingList
            ((eightQueensPositionsAt rem (p.1 :: used) xs).reverse ++ (p.1 :: used)) :=
        eightQueensOutcomeAt_eq_nonAttackingList rem (p.1 :: used) xs
      _ = nonAttackingList ((eightQueensPositionsAt (rem + 1) used ⟨p, xs⟩).reverse ++ used) := by
        dsimp only [eightQueensPositionsAt]
        rw [List.reverse_cons, List.append_assoc, List.singleton_append]

/-- Characterization of `eightQueensOutcome xs = true` as pairwise non-attack of all 8 placed
queens in `eightQueensPositions xs`. -/
theorem eightQueensOutcome_eq_true_iff (xs : Path eightQueensTree) :
    eightQueensOutcome xs = true ↔
      (eightQueensPositions xs).Pairwise (fun p₁ p₂ ↦ queensAttack p₁ p₂ = false) := by
  have hOut : eightQueensOutcome xs = nonAttackingList (eightQueensPositions xs).reverse := by
    rw [eightQueensOutcome_def, eightQueensPositions_def,
      eightQueensOutcomeAt_eq_nonAttackingList 8 [] xs, List.append_nil]
  rw [hOut, nonAttackingList_eq_true_iff, List.pairwise_reverse]
  constructor
  · exact List.Pairwise.imp fun h ↦ by rwa [queensAttack_symm]
  · exact List.Pairwise.imp fun h ↦ by rwa [queensAttack_symm]

/-- Quantifier tree attaching `existsQuantifier` to every internal node of
`eightQueensTreeAt rem used`. -/
def eightQueensQTreeAt :
    ∀ (rem : Nat) (used : List (Fin 8 × Fin 8)), QuantifierTree Bool (eightQueensTreeAt rem used)
  | 0, _ => Structure.empty _
  | rem + 1, used =>
    Structure.cons (existsQuantifier (X := { p : Fin 8 × Fin 8 // p ∉ used }))
      fun p ↦ eightQueensQTreeAt rem (p.1 :: used)

/-- Existential quantifier tree for Eight Queens. -/
def eightQueensQTree : QuantifierTree Bool eightQueensTree :=
  eightQueensQTreeAt 8 []

/-- Unfolding lemma for `eightQueensQTree`. -/
theorem eightQueensQTree_def :
    eightQueensQTree = eightQueensQTreeAt 8 [] :=
  rfl

/-- Selection function tree attaching `existsSelection` to every internal node of
`eightQueensTreeAt rem used` whenever `rem + used.length ≤ 64`. -/
noncomputable def eightQueensSTreeAt :
    ∀ (rem : Nat) (used : List (Fin 8 × Fin 8)),
      rem + used.length ≤ 64 → SelectionTree Bool (eightQueensTreeAt rem used)
  | 0, _, _ => Structure.empty _
  | rem + 1, used, hLen =>
    have : Nonempty { p : Fin 8 × Fin 8 // p ∉ used } := by
      classical
      have hCard : used.toFinset.card < Fintype.card (Fin 8 × Fin 8) := by
        calc
          used.toFinset.card ≤ used.length := List.toFinset_card_le used
          _ < 64 := by omega
          _ = Fintype.card (Fin 8 × Fin 8) := by decide
      have hNe : used.toFinset ≠ Finset.univ := by
        intro hEq
        rw [hEq, Finset.card_univ] at hCard
        exact lt_irrefl _ hCard
      obtain ⟨p, hp⟩ :=
        Finset.not_subset.mp fun hSub ↦ hNe (Finset.Subset.antisymm (Finset.subset_univ _) hSub)
      exact ⟨⟨p, fun hMem ↦ hp.2 (List.mem_toFinset.mpr hMem)⟩⟩
    Structure.cons (existsSelection (X := { p : Fin 8 × Fin 8 // p ∉ used }))
      fun p ↦ eightQueensSTreeAt rem (p.1 :: used) (by simp only [List.length_cons]; omega)

/-- Existential selection function tree for Eight Queens (`arXiv:2212.07735v2`). -/
noncomputable def eightQueensSTree : SelectionTree Bool eightQueensTree :=
  eightQueensSTreeAt 8 [] (by decide)

/-- Unfolding lemma for `eightQueensSTree`. -/
theorem eightQueensSTree_def :
    eightQueensSTree = eightQueensSTreeAt 8 [] (by decide) :=
  rfl

private theorem eightQueensSTreeAt_attains :
    ∀ (rem : Nat) (used : List (Fin 8 × Fin 8)) (hLen : rem + used.length ≤ 64),
      SelectionTree.Attains (eightQueensSTreeAt rem used hLen) (eightQueensQTreeAt rem used)
  | 0, _, _ => trivial
  | rem + 1, used, hLen => by
    dsimp only [eightQueensSTreeAt, eightQueensQTreeAt, eightQueensTreeAt]
    rw [SelectionTree.attains_cons_iff]
    have : Nonempty { p : Fin 8 × Fin 8 // p ∉ used } := by
      classical
      have hCard : used.toFinset.card < Fintype.card (Fin 8 × Fin 8) := by
        calc
          used.toFinset.card ≤ used.length := List.toFinset_card_le used
          _ < 64 := by omega
          _ = Fintype.card (Fin 8 × Fin 8) := by decide
      have hNe : used.toFinset ≠ Finset.univ := by
        intro hEq
        rw [hEq, Finset.card_univ] at hCard
        exact lt_irrefl _ hCard
      obtain ⟨p, hp⟩ :=
        Finset.not_subset.mp fun hSub ↦ hNe (Finset.Subset.antisymm (Finset.subset_univ _) hSub)
      exact ⟨⟨p, fun hMem ↦ hp.2 (List.mem_toFinset.mpr hMem)⟩⟩
    refine ⟨existsSelection_attains_existsQuantifier, fun p ↦ ?_⟩
    exact eightQueensSTreeAt_attains rem (p.1 :: used) (by simp only [List.length_cons]; omega)

/-- The Eight Queens selection function tree attains the Eight Queens quantifier tree. -/
theorem eightQueensSTree_attains :
    SelectionTree.Attains eightQueensSTree eightQueensQTree :=
  eightQueensSTreeAt_attains 8 [] (by decide)

private theorem isExists_eightQueensQTreeAt :
    ∀ (rem : Nat) (used : List (Fin 8 × Fin 8)),
      IsExistsQuantifierTree (eightQueensQTreeAt rem used)
  | 0, _ => trivial
  | rem + 1, used =>
    ⟨fun _ ↦ existsQuantifier_eq_true_iff _, fun p ↦ isExists_eightQueensQTreeAt rem (p.1 :: used)⟩

/-- Higher-order game of Eight Queens (`arXiv:2212.07735v2`,
Example `\label{def:eight-queens-game}`). -/
def eightQueensGame : Game eightQueensTree Bool where
  outcome := eightQueensOutcome
  quantifiers := eightQueensQTree

/-- Outcome function of `eightQueensGame`. -/
@[simp, grind =]
theorem eightQueensGame_outcome : eightQueensGame.outcome = eightQueensOutcome :=
  rfl

/-- Quantifier tree of `eightQueensGame`. -/
@[simp, grind =]
theorem eightQueensGame_quantifiers : eightQueensGame.quantifiers = eightQueensQTree :=
  rfl

/-- Explicit valid placement path in `eightQueensTree`:
`(0,0), (1,4), (2,7), (3,5), (4,2), (5,6), (6,1), (7,3)`. -/
def eightQueensSolutionPath : Path eightQueensTree :=
  Path.cons ⟨(0, 0), by decide⟩ <|
  Path.cons ⟨(1, 4), by decide⟩ <|
  Path.cons ⟨(2, 7), by decide⟩ <|
  Path.cons ⟨(3, 5), by decide⟩ <|
  Path.cons ⟨(4, 2), by decide⟩ <|
  Path.cons ⟨(5, 6), by decide⟩ <|
  Path.cons ⟨(6, 1), by decide⟩ <|
  Path.cons ⟨(7, 3), by decide⟩ Path.empty

/-- Verification that `eightQueensSolutionPath` is non-attacking (`outcome = true`). -/
theorem eightQueensOutcome_solutionPath :
    eightQueensOutcome eightQueensSolutionPath = true := by
  decide

/-- The optimal outcome of the Eight Queens higher-order game is `true`. -/
theorem eightQueensGame_optimalOutcome : eightQueensGame.optimalOutcome = true :=
  (kSequence_eq_true_iff_exists_of_isExists (isExists_eightQueensQTreeAt 8 [])
    eightQueensOutcome).mpr ⟨eightQueensSolutionPath, eightQueensOutcome_solutionPath⟩

/-- Optimal strategy for Eight Queens computed from `eightQueensSTree`
(`arXiv:2212.07735v2`). -/
theorem eightQueens_strategy_isOptimal :
    eightQueensGame.IsOptimal (SelectionTree.strategy eightQueensSTree eightQueensOutcome) :=
  Game.isOptimal_strategy_of_attains eightQueensSTree_attains

/-- The strategic path of the Eight Queens selection-tree strategy achieves outcome `true`. -/
theorem eightQueens_strategy_outcome :
    eightQueensGame.outcome
      (Strategy.spath (SelectionTree.strategy eightQueensSTree eightQueensOutcome)) = true :=
  (Game.outcome_spath_strategy_of_attains eightQueensSTree_attains).trans
    eightQueensGame_optimalOutcome

end EightQueensSection

end Papers.arxiv_2212_07735
