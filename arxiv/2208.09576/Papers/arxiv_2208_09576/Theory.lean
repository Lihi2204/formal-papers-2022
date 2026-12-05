module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harold R. Parks, Dean C. Wills, "Two eggs
   any style -- generalizing egg-drop experiments", arXiv:2208.09576,
   https://arxiv.org/abs/2208.09576, DOI: https://doi.org/10.2478/rmm-2025-0001. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Tree.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Normal Decision Problems, Ordered Tables, and Full Binary Decision Trees

Formalization of Sections 1 and 2 (part I: normal binary decision problems, hybrid ordered
tables, full binary tree indexing and inorder neighbors, Knuth's symmetric-order labeling, and
Theorem 2.7 with Figure 1) of Harold R. Parks and Dean C. Wills, "Two eggs any style --
generalizing egg-drop experiments" (`arXiv:2208.09576v1`), in Lean with standard axioms.

## Main declarations

- `BinaryDecisionProblem`, `IsNormalProblem`, `IsSolution`, `canonicalProblem`: normal binary
  decision problems over `[0, N]` and uniqueness of solutions.
- `TableEntry`, `orderedTable`: hybrid ordered table of `.circled x` and `.boxed x` entries.
- `NodePos`, `FullBinTree`, `FullBinTree.inorderPositions`, `FullBinTree.inorderSucc?`,
  `FullBinTree.inorderPred?`: node addressing, inorder neighbors of inner nodes, and leaf
  ancestor characterization.
- `DecisionTree`, `DecisionAlg`, `knuthLabel`, `knuthLabel_solvesProblem`,
  `knuthLabel_isNonRedundant`, `nonRedundant_eq_knuthLabel`,
  `exists_normal_nonRedundant_witness`, `truncateShape`, `figEightTwo`: binary decision trees,
  Knuth symmetric-order labeling, representation theorem, joint-hypothesis witness, and Figure 1
  (`N = 10`).

## Source correspondence

- Figure 1 (`\label{eight.two}`): `figEightTwo`, `figEightTwo_height`, `figEightTwo_numInner`,
  `figEightTwo_solvesProblem`, `figEightTwo_truncateShape_three`.
- Definition 2.1 (`\label{def.normal}`): `IsNormalProblem`.
- Definition 2.2 (`\label{solution}`): `IsSolution`, `isSolution_iff_eq_target`.
- Definitions 2.3 and 2.4 (`\label{def.non.redundant}`): `DecisionAlg`, `SolvesProblem`,
  `IsNonRedundant`.
- Lemma 2.5 (`\label{lemma.successor}`): `FullBinTree.inorderSucc?_inner_eq_head_right`,
  `FullBinTree.inorderPred?_inner_eq_getLast_left`.
- Corollary 2.6 (`\label{corollary.ancestor}`): `FullBinTree.inorderSucc?_leaf_ancestor_left`,
  `FullBinTree.inorderPred?_leaf_ancestor_right`.
- Theorem 2.7 (`\label{the-tree-result}`): `knuthLabel_solvesProblem`,
  `knuthLabel_isNonRedundant`, `nonRedundant_eq_knuthLabel`,
  `exists_normal_nonRedundant_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2208_09576

/-! ### Section 1: Normal Binary Decision Problems and Solutions -/

/-- A binary decision problem over solutions in `{0, ..., N}`. -/
structure BinaryDecisionProblem (N : ℕ) where
  /-- Type of problem instances. -/
  Inst : Type*
  /-- Experiment oracle at integer `x` (`true` = success, `false` = failure). -/
  experiment : Inst → ℕ → Bool
  /-- True integer target of instance `ω`. -/
  target : Inst → ℕ

/-- A binary decision problem over `[0, N]` is normal if every target in `[0, N]` is realized and
every experiment `x : ℕ` partitions targets into `[x, N]` (success) and `[0, x - 1]` (failure). -/
structure IsNormalProblem {N : ℕ} (P : BinaryDecisionProblem N) : Prop where
  /-- Every instance target lies in `[0, N]`. -/
  target_le : ∀ ω : P.Inst, P.target ω ≤ N
  /-- Every integer in `[0, N]` is attained as the target of some instance. -/
  complete : ∀ s ≤ N, ∃ ω : P.Inst, P.target ω = s
  /-- Success at `x : ℕ` places the target at or above `x` (hence in `[x, N]`). -/
  partition_true : ∀ ω : P.Inst, ∀ x : ℕ, P.experiment ω x = true → x ≤ P.target ω
  /-- Failure at `x : ℕ` places the target strictly below `x` (hence in `[0, x - 1]`). -/
  partition_false : ∀ ω : P.Inst, ∀ x : ℕ, P.experiment ω x = false → P.target ω < x

lemma isNormalProblem_def {N : ℕ} (P : BinaryDecisionProblem N) :
    IsNormalProblem P ↔
      (∀ ω : P.Inst, P.target ω ≤ N) ∧ (∀ s ≤ N, ∃ ω : P.Inst, P.target ω = s) ∧
      (∀ ω : P.Inst, ∀ x : ℕ, P.experiment ω x = true → x ≤ P.target ω) ∧
      (∀ ω : P.Inst, ∀ x : ℕ, P.experiment ω x = false → P.target ω < x) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

theorem IsNormalProblem.partition_true_Icc {N : ℕ} {P : BinaryDecisionProblem N}
    (hP : IsNormalProblem P) (ω : P.Inst) {x : ℕ} (h : P.experiment ω x = true) :
    P.target ω ∈ Finset.Icc x N :=
  Finset.mem_Icc.mpr ⟨hP.partition_true ω x h, hP.target_le ω⟩

theorem IsNormalProblem.partition_false_Icc {N : ℕ} {P : BinaryDecisionProblem N}
    (hP : IsNormalProblem P) (ω : P.Inst) {x : ℕ} (hx1 : 1 ≤ x)
    (h : P.experiment ω x = false) :
    P.target ω ∈ Finset.Icc 0 (x - 1) :=
  Finset.mem_Icc.mpr ⟨Nat.zero_le _, by have := hP.partition_false ω x h; omega⟩

@[simp, grind =] theorem IsNormalProblem.experiment_eq_decide {N : ℕ} {P : BinaryDecisionProblem N}
    (hP : IsNormalProblem P) (ω : P.Inst) (x : ℕ) :
    P.experiment ω x = decide (x ≤ P.target ω) := by
  cases h : P.experiment ω x
  · simp [Nat.not_le.mpr (hP.partition_false ω x h)]
  · simp [hP.partition_true ω x h]

/-- `xStar` is a solution of `P` on `ω` if `xStar ≤ N`, `xStar = 0` or `xStar` succeeds, and
`xStar = N` or `xStar + 1` fails. -/
def IsSolution {N : ℕ} (P : BinaryDecisionProblem N) (ω : P.Inst) (xStar : ℕ) : Prop :=
  xStar ≤ N ∧ (xStar = 0 ∨ P.experiment ω xStar = true) ∧
    (xStar = N ∨ P.experiment ω (xStar + 1) = false)

lemma isSolution_def {N : ℕ} (P : BinaryDecisionProblem N) (ω : P.Inst) (xStar : ℕ) :
    IsSolution P ω xStar = (xStar ≤ N ∧ (xStar = 0 ∨ P.experiment ω xStar = true) ∧
      (xStar = N ∨ P.experiment ω (xStar + 1) = false)) := rfl

@[simp, grind =] theorem isSolution_iff {N : ℕ} (P : BinaryDecisionProblem N) (ω : P.Inst)
    (xStar : ℕ) : IsSolution P ω xStar ↔ xStar ≤ N ∧ (xStar = 0 ∨ P.experiment ω xStar = true) ∧
      (xStar = N ∨ P.experiment ω (xStar + 1) = false) := Iff.rfl

/-- In any normal problem, `xStar` is a solution for `ω` iff `xStar = P.target ω`. -/
@[grind =] theorem isSolution_iff_eq_target {N : ℕ} {P : BinaryDecisionProblem N}
    (hP : IsNormalProblem P) (ω : P.Inst) (xStar : ℕ) :
    IsSolution P ω xStar ↔ xStar = P.target ω := by
  constructor
  · rintro ⟨_, hleft, hright⟩
    have hlo : xStar ≤ P.target ω := by
      rcases hleft with rfl | hsucc
      · exact Nat.zero_le _
      · exact hP.partition_true ω xStar hsucc
    have hhi : P.target ω ≤ xStar := by
      rcases hright with rfl | hfail
      · exact hP.target_le ω
      · have := hP.partition_false ω (xStar + 1) hfail; omega
    exact Nat.le_antisymm hlo hhi
  · rintro rfl
    refine ⟨hP.target_le ω, ?_, ?_⟩
    · right; rw [hP.experiment_eq_decide]; simp
    · right; rw [hP.experiment_eq_decide]; simp

theorem target_unique_solution {N : ℕ} {P : BinaryDecisionProblem N}
    (hP : IsNormalProblem P) (ω : P.Inst) {x₁ x₂ : ℕ}
    (h₁ : IsSolution P ω x₁) (h₂ : IsSolution P ω x₂) : x₁ = x₂ :=
  ((isSolution_iff_eq_target hP ω x₁).mp h₁).trans ((isSolution_iff_eq_target hP ω x₂).mp h₂).symm

/-- Canonical threshold problem over `{s : ℕ // s ≤ N}` where experiment `x` succeeds iff
`x ≤ s`. -/
def canonicalProblem (N : ℕ) : BinaryDecisionProblem N where
  Inst := {s : ℕ // s ≤ N}
  experiment s x := decide (x ≤ s.1)
  target s := s.1

theorem isNormalProblem_canonicalProblem (N : ℕ) : IsNormalProblem (canonicalProblem N) where
  target_le s := s.2
  complete s hs := ⟨⟨s, hs⟩, rfl⟩
  partition_true s x h := by simpa [canonicalProblem] using h
  partition_false s x h := by
    simp only [canonicalProblem, decide_eq_false_iff_not] at h
    exact Nat.lt_of_not_ge h

@[simp, grind =] theorem canonicalProblem_experiment (N : ℕ) (s : {s : ℕ // s ≤ N}) (x : ℕ) :
    (canonicalProblem N).experiment s x = decide (x ≤ s.1) := rfl
@[simp, grind =] theorem canonicalProblem_target (N : ℕ) (s : {s : ℕ // s ≤ N}) :
    (canonicalProblem N).target s = s.1 := rfl

/-! ### Section 2: Ordered Hybrid Table -/

/-- Hybrid table entry: `.circled x` denotes an experiment at `x`, `.boxed x` a conclusion `x`. -/
inductive TableEntry : Type | circled (x : ℕ) | boxed (x : ℕ) deriving DecidableEq, Repr

/-- Order key encoding the hybrid order: first by integer label, then `circled x < boxed x`. -/
def TableEntry.toOrderKey : TableEntry → ℕ
  | .circled x => 2 * x
  | .boxed x => 2 * x + 1

theorem TableEntry.toOrderKey_injective : Function.Injective TableEntry.toOrderKey := by
  intro a b h; cases a <;> cases b <;> simp only [TableEntry.toOrderKey] at h <;> congr 1 <;> omega

instance : LinearOrder TableEntry where
  le a b := a.toOrderKey ≤ b.toOrderKey
  lt a b := a.toOrderKey < b.toOrderKey
  le_refl a := Nat.le_refl _
  le_trans _ _ _ := Nat.le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := TableEntry.toOrderKey_injective (Nat.le_antisymm h₁ h₂)
  le_total a b := Nat.le_total a.toOrderKey b.toOrderKey
  toDecidableLE a b := inferInstanceAs (Decidable (a.toOrderKey ≤ b.toOrderKey))
  toDecidableEq := inferInstance
  toDecidableLT a b := inferInstanceAs (Decidable (a.toOrderKey < b.toOrderKey))

@[simp, grind =] theorem TableEntry.lt_iff (a b : TableEntry) :
    a < b ↔ a.toOrderKey < b.toOrderKey := Iff.rfl
@[simp, grind =] theorem TableEntry.le_iff (a b : TableEntry) :
    a ≤ b ↔ a.toOrderKey ≤ b.toOrderKey := Iff.rfl
theorem TableEntry.circled_lt_boxed_self (x : ℕ) :
    TableEntry.circled x < TableEntry.boxed x := by
  rw [TableEntry.lt_iff]; dsimp [TableEntry.toOrderKey]; omega

/-- Shifted ordered hybrid table `[boxed off, circled (off + 1), ..., boxed (off + n)]`. -/
def orderedTableFrom (off : ℕ) : ℕ → List TableEntry
  | 0 => [.boxed off]
  | n + 1 => orderedTableFrom off n ++ [.circled (off + n + 1), .boxed (off + n + 1)]

/-- Ordered hybrid table `[boxed 0, circled 1, boxed 1, ..., circled N, boxed N]`. -/
def orderedTable (N : ℕ) : List TableEntry := orderedTableFrom 0 N

theorem orderedTableFrom_append (off a b : ℕ) :
    orderedTableFrom off a ++ [.circled (off + a + 1)] ++
      orderedTableFrom (off + a + 1) b = orderedTableFrom off (a + b + 1) := by
  induction b with
  | zero => simp [orderedTableFrom]
  | succ b ih =>
      have h1 : off + a + 1 + b + 1 = off + (a + b + 1) + 1 := by omega
      have h2 : a + (b + 1) + 1 = (a + b + 1) + 1 := by omega
      rw [show orderedTableFrom (off + a + 1) (b + 1) = orderedTableFrom (off + a + 1) b ++
          [.circled (off + a + 1 + b + 1), .boxed (off + a + 1 + b + 1)] from rfl, h2]
      rw [show orderedTableFrom off (a + b + 1 + 1) = orderedTableFrom off (a + b + 1) ++
          [.circled (off + (a + b + 1) + 1), .boxed (off + (a + b + 1) + 1)] from rfl]
      rw [← List.append_assoc, ← ih, h1, List.append_assoc, List.append_assoc]

@[simp, grind =] theorem orderedTableFrom_length (off n : ℕ) :
    (orderedTableFrom off n).length = 2 * n + 1 := by
  induction n with | zero => rfl | succ n ih => simp [orderedTableFrom, ih]; omega

@[simp, grind =] theorem orderedTable_length (N : ℕ) : (orderedTable N).length = 2 * N + 1 :=
  orderedTableFrom_length 0 N

theorem mem_orderedTableFrom_iff (off n : ℕ) (e : TableEntry) :
    e ∈ orderedTableFrom off n ↔
      (∃ x, off + 1 ≤ x ∧ x ≤ off + n ∧ e = .circled x) ∨
      (∃ x, off ≤ x ∧ x ≤ off + n ∧ e = .boxed x) := by
  induction n with
  | zero =>
      simp only [orderedTableFrom, List.mem_singleton, Nat.add_zero]
      constructor
      · intro h; exact Or.inr ⟨off, le_rfl, le_rfl, h⟩
      · rintro (⟨_, h1, h2, _⟩ | ⟨x, h1, h2, he⟩)
        · omega
        · have hx : x = off := by omega
          subst hx; exact he
  | succ n ih =>
      simp only [orderedTableFrom, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, ih]
      constructor
      · rintro ((⟨x, h1, h2, he⟩ | ⟨x, h1, h2, he⟩) | (he | he))
        · exact Or.inl ⟨x, h1, by omega, he⟩
        · exact Or.inr ⟨x, h1, by omega, he⟩
        · exact Or.inl ⟨off + n + 1, by omega, by omega, he⟩
        · exact Or.inr ⟨off + n + 1, by omega, by omega, he⟩
      · rintro (⟨x, h1, h2, he⟩ | ⟨x, h1, h2, he⟩)
        · by_cases hx : x = off + n + 1
          · exact Or.inr (Or.inl (hx ▸ he))
          · exact Or.inl (Or.inl ⟨x, h1, by omega, he⟩)
        · by_cases hx : x = off + n + 1
          · exact Or.inr (Or.inr (hx ▸ he))
          · exact Or.inl (Or.inr ⟨x, h1, by omega, he⟩)

theorem mem_orderedTable_iff (N : ℕ) (e : TableEntry) :
    e ∈ orderedTable N ↔
      (∃ x, 1 ≤ x ∧ x ≤ N ∧ e = .circled x) ∨ (∃ x, x ≤ N ∧ e = .boxed x) := by
  rw [orderedTable, mem_orderedTableFrom_iff]; simp

theorem pairwise_lt_orderedTableFrom (off n : ℕ) : (orderedTableFrom off n).Pairwise (· < ·) := by
  induction n with
  | zero => simp [orderedTableFrom]
  | succ n ih =>
      rw [orderedTableFrom, List.pairwise_append]
      refine ⟨ih, by simp [TableEntry.lt_iff, TableEntry.toOrderKey], fun a ha b hb ↦ ?_⟩
      rw [mem_orderedTableFrom_iff] at ha
      have ha_lt : a.toOrderKey < 2 * (off + n + 1) := by
        rcases ha with ⟨x, _, hx, rfl⟩ | ⟨x, _, hx, rfl⟩ <;>
          simp only [TableEntry.toOrderKey] <;> omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> rw [TableEntry.lt_iff]
      · exact lt_of_lt_of_le ha_lt (by simp [TableEntry.toOrderKey])
      · exact lt_of_lt_of_le ha_lt (by simp [TableEntry.toOrderKey])

theorem pairwise_lt_orderedTable (N : ℕ) : (orderedTable N).Pairwise (· < ·) :=
  pairwise_lt_orderedTableFrom 0 N

theorem nodup_orderedTable (N : ℕ) : (orderedTable N).Nodup :=
  (pairwise_lt_orderedTable N).imp ne_of_lt

/-! ### Section 3: Full Binary Trees, Node Addresses, and Inorder Neighbors -/

/-- Node address in a binary tree (`false` = left child, `true` = right child). -/
abbrev NodePos := List Bool

/-- A non-empty full binary tree with internal nodes labeled in `α` and leaves labeled in `β`. -/
inductive FullBinTree (α β : Type*) : Type _
  | leaf (val : β) : FullBinTree α β
  | branch (val : α) (left right : FullBinTree α β) : FullBinTree α β
  deriving DecidableEq, Repr

namespace FullBinTree

section Basic
variable {α β : Type*}

/-- Underlying unlabeled `BinaryTree Unit` shape of a full binary tree. -/
def shape : FullBinTree α β → BinaryTree Unit
  | .leaf _ => .nil
  | .branch _ l r => .node () l.shape r.shape

/-- Number of internal branching nodes of a full binary tree. -/
def numInner : FullBinTree α β → ℕ
  | .leaf _ => 0
  | .branch _ l r => l.numInner + r.numInner + 1

/-- Number of leaves of a full binary tree. -/
def numLeaves : FullBinTree α β → ℕ
  | .leaf _ => 1
  | .branch _ l r => l.numLeaves + r.numLeaves

/-- Height (maximum root-to-leaf path length) of a full binary tree. -/
def height : FullBinTree α β → ℕ
  | .leaf _ => 0
  | .branch _ l r => max l.height r.height + 1

@[simp, grind =] theorem shape_leaf (b : β) :
    (FullBinTree.leaf b : FullBinTree α β).shape = .nil := rfl
@[simp, grind =] theorem shape_branch (a : α) (l r : FullBinTree α β) :
    (FullBinTree.branch a l r).shape = .node () l.shape r.shape := rfl
@[simp, grind =] theorem numInner_leaf (b : β) :
    (FullBinTree.leaf b : FullBinTree α β).numInner = 0 := rfl
@[simp, grind =] theorem numInner_branch (a : α) (l r : FullBinTree α β) :
    (FullBinTree.branch a l r).numInner = l.numInner + r.numInner + 1 := rfl
@[simp, grind =] theorem numLeaves_leaf (b : β) :
    (FullBinTree.leaf b : FullBinTree α β).numLeaves = 1 := rfl
@[simp, grind =] theorem numLeaves_branch (a : α) (l r : FullBinTree α β) :
    (FullBinTree.branch a l r).numLeaves = l.numLeaves + r.numLeaves := rfl
@[simp, grind =] theorem height_leaf (b : β) :
    (FullBinTree.leaf b : FullBinTree α β).height = 0 := rfl
@[simp, grind =] theorem height_branch (a : α) (l r : FullBinTree α β) :
    (FullBinTree.branch a l r).height = max l.height r.height + 1 := rfl
@[simp, grind =] theorem numInner_eq_shape (t : FullBinTree α β) :
    t.numInner = t.shape.numNodes := by induction t <;> simp [*]
@[simp, grind =] theorem numLeaves_eq_shape (t : FullBinTree α β) :
    t.numLeaves = t.shape.numLeaves := by induction t <;> simp [*]
@[simp, grind =] theorem height_eq_shape (t : FullBinTree α β) :
    t.height = t.shape.height := by induction t <;> simp [*]

theorem numLeaves_eq_numInner_succ (t : FullBinTree α β) : t.numLeaves = t.numInner + 1 := by
  rw [numLeaves_eq_shape, numInner_eq_shape, BinaryTree.numLeaves_eq_numNodes_succ]

/-- Subtree rooted at path `p : NodePos` (`false` = left, `true` = right), if valid. -/
def subtreeAt? : FullBinTree α β → NodePos → Option (FullBinTree α β)
  | t, [] => some t
  | .leaf _, _ :: _ => none
  | .branch _ l r, d :: ps => if d then r.subtreeAt? ps else l.subtreeAt? ps

@[simp, grind =] theorem subtreeAt?_nil (t : FullBinTree α β) : t.subtreeAt? [] = some t := by
  cases t <;> rfl
@[simp, grind =] theorem subtreeAt?_leaf_cons (b : β) (d : Bool) (ps : NodePos) :
    (FullBinTree.leaf b : FullBinTree α β).subtreeAt? (d :: ps) = none := rfl
@[simp, grind =] theorem subtreeAt?_branch_false (a : α) (l r : FullBinTree α β) (ps : NodePos) :
    (FullBinTree.branch a l r).subtreeAt? (false :: ps) = l.subtreeAt? ps := rfl
@[simp, grind =] theorem subtreeAt?_branch_true (a : α) (l r : FullBinTree α β) (ps : NodePos) :
    (FullBinTree.branch a l r).subtreeAt? (true :: ps) = r.subtreeAt? ps := rfl

/-- Predicate asserting that `p` addresses a valid node in `t`. -/
def IsPos (t : FullBinTree α β) (p : NodePos) : Prop := (t.subtreeAt? p).isSome
lemma isPos_def (t : FullBinTree α β) (p : NodePos) : t.IsPos p = (t.subtreeAt? p).isSome := rfl
@[simp, grind =] theorem isPos_iff (t : FullBinTree α β) (p : NodePos) :
    t.IsPos p ↔ (t.subtreeAt? p).isSome := Iff.rfl
theorem isPos_nil (t : FullBinTree α β) : t.IsPos [] := by simp [IsPos]
theorem isPos_leaf_cons (b : β) (d : Bool) (ps : NodePos) :
    ¬ (FullBinTree.leaf b : FullBinTree α β).IsPos (d :: ps) := by simp [IsPos]
@[grind =] theorem isPos_branch_false (a : α) (l r : FullBinTree α β) (ps : NodePos) :
    (FullBinTree.branch a l r).IsPos (false :: ps) ↔ l.IsPos ps := by simp [IsPos]
@[grind =] theorem isPos_branch_true (a : α) (l r : FullBinTree α β) (ps : NodePos) :
    (FullBinTree.branch a l r).IsPos (true :: ps) ↔ r.IsPos ps := by simp [IsPos]
/-- Predicate asserting that `p` addresses an internal node in `t`. -/
def IsInnerPos (t : FullBinTree α β) (p : NodePos) : Prop :=
  ∃ a l r, t.subtreeAt? p = some (.branch a l r)
/-- Predicate asserting that `p` addresses a leaf node in `t`. -/
def IsLeafPos (t : FullBinTree α β) (p : NodePos) : Prop :=
  ∃ b, t.subtreeAt? p = some (.leaf b)

/-- All node addresses of `t` listed in symmetric (inorder) traversal order. -/
def inorderPositions : FullBinTree α β → List NodePos
  | .leaf _ => [[]]
  | .branch _ l r =>
      l.inorderPositions.map (false :: ·) ++ [[]] ++ r.inorderPositions.map (true :: ·)

@[simp, grind =] theorem inorderPositions_leaf (b : β) :
    (FullBinTree.leaf b : FullBinTree α β).inorderPositions = [[]] := rfl
@[simp, grind =] theorem inorderPositions_branch (a : α) (l r : FullBinTree α β) :
    (FullBinTree.branch a l r).inorderPositions =
      l.inorderPositions.map (false :: ·) ++ [[]] ++ r.inorderPositions.map (true :: ·) := rfl

theorem inorderPositions_ne_nil (t : FullBinTree α β) : t.inorderPositions ≠ [] := by
  cases t <;> simp

theorem mem_inorderPositions_iff (t : FullBinTree α β) (p : NodePos) :
    p ∈ t.inorderPositions ↔ t.IsPos p := by
  induction t generalizing p with
  | leaf _ => cases p <;> simp [IsPos]
  | branch _ _ _ ihl ihr => cases p with | nil => simp [IsPos] | cons d _ =>
      cases d <;> simp [IsPos, ihl, ihr]

theorem nodup_inorderPositions (t : FullBinTree α β) : t.inorderPositions.Nodup := by
  induction t with
  | leaf _ => simp
  | branch _ _ _ ihl ihr =>
      rw [inorderPositions_branch, List.append_assoc, List.singleton_append, List.nodup_append]
      refine ⟨ihl.map (fun _ _ h ↦ (List.cons.inj h).2),
        List.nodup_cons.mpr ⟨by simp, ihr.map (fun _ _ h ↦ (List.cons.inj h).2)⟩, ?_⟩
      intro p hp1 q hp2 hne
      simp only [List.mem_map] at hp1
      rcases hp1 with ⟨_, _, rfl⟩
      rcases List.mem_cons.mp hp2 with rfl | h'
      · simp at hne
      · rcases List.mem_map.mp h' with ⟨_, _, rfl⟩; simp at hne

end Basic

/-- Immediate successor / predecessor of `p` in a list `L`. -/
def listSucc? {γ : Type*} [DecidableEq γ] : List γ → γ → Option γ
  | [], _ | [_], _ => none
  | x :: y :: rest, p => if p = x then some y else listSucc? (y :: rest) p

/-- Immediate predecessor of `p` in a list `L`, if `p` appears after the head. -/
def listPred? {γ : Type*} [DecidableEq γ] : List γ → γ → Option γ
  | [], _ | [_], _ => none
  | x :: y :: rest, p => if p = y then some x else listPred? (y :: rest) p

@[simp] theorem listSucc?_nil {γ : Type*} [DecidableEq γ] (p : γ) :
    listSucc? ([] : List γ) p = none := rfl
@[simp] theorem listSucc?_singleton {γ : Type*} [DecidableEq γ] (x p : γ) :
    listSucc? [x] p = none := rfl

private theorem listSucc?_cons_of_ne {γ : Type*} [DecidableEq γ] {x : γ} {xs : List γ}
    {p : γ} (h : p ≠ x) : listSucc? (x :: xs) p = listSucc? xs p := by
  cases xs <;> simp [listSucc?, h]

private theorem listSucc?_cons_self {γ : Type*} [DecidableEq γ] (x : γ) (xs : List γ) :
    listSucc? (x :: xs) x = xs.head? := by cases xs <;> simp [listSucc?]

private theorem listSucc?_not_mem {γ : Type*} [DecidableEq γ] {L : List γ} {p : γ}
    (hp : p ∉ L) : listSucc? L p = none := by
  induction L with | nil => rfl | cons _ _ ih =>
    rw [listSucc?_cons_of_ne (fun h ↦ hp (by simp [h])), ih (fun h ↦ hp (by simp [h]))]

private theorem listSucc?_append_left {γ : Type*} [DecidableEq γ] {L₁ L₂ : List γ} {p : γ}
    (hp : p ∈ L₁) : listSucc? (L₁ ++ L₂) p = (listSucc? L₁ p).or L₂.head? := by
  induction L₁ with
  | nil => simp at hp
  | cons x xs ih =>
      by_cases hpx : p = x
      · subst hpx; rw [List.cons_append, listSucc?_cons_self, listSucc?_cons_self]
        cases xs <;> simp
      · rw [List.cons_append, listSucc?_cons_of_ne hpx, listSucc?_cons_of_ne hpx]
        exact ih (by simpa [hpx] using hp)

private theorem listSucc?_append_not_mem_left {γ : Type*} [DecidableEq γ] {L₁ L₂ : List γ}
    {p : γ} (hp : p ∉ L₁) : listSucc? (L₁ ++ L₂) p = listSucc? L₂ p := by
  induction L₁ with | nil => rfl | cons _ _ ih =>
    rw [List.cons_append, listSucc?_cons_of_ne (fun h ↦ hp (by simp [h])),
      ih (fun h ↦ hp (by simp [h]))]

private theorem listSucc?_map_of_nodup {γ δ : Type*} [DecidableEq γ] [DecidableEq δ]
    {f : γ → δ} {L : List γ} (hnd : (L.map f).Nodup) {p : γ} (hp : p ∈ L) :
    listSucc? (L.map f) (f p) = (listSucc? L p).map f := by
  induction L with | nil => simp at hp | cons x xs ih => cases xs with
    | nil => simp [listSucc?]
    | cons y rest =>
        have hndc := List.nodup_cons.mp (by simpa only [List.map_cons] using hnd)
        simp only [List.map_cons, listSucc?]
        by_cases hpx : p = x
        · subst hpx; simp
        · have hmem : p ∈ y :: rest := by simpa [hpx] using hp
          have hfx : f p ≠ f x := fun h ↦ hndc.1 (by simpa [← h] using List.mem_map_of_mem hmem)
          simp only [hpx, ↓reduceIte, hfx]
          rw [← List.map_cons, ih hndc.2 hmem]

private theorem listSucc?_map {γ δ : Type*} [DecidableEq γ] [DecidableEq δ]
    {f : γ → δ} (hf : Function.Injective f) (L : List γ) (p : γ) :
    listSucc? (L.map f) (f p) = (listSucc? L p).map f := by
  induction L with
  | nil => rfl
  | cons x xs ih => cases xs with
    | nil => simp [listSucc?]
    | cons _ _ =>
        simp only [List.map_cons, listSucc?]
        by_cases hpx : p = x
        · subst hpx; simp
        · simp only [hpx, ↓reduceIte, show f p ≠ f x from fun h ↦ hpx (hf h)]
          rw [← List.map_cons, ih]

private theorem listPred?_eq_listSucc?_reverse {γ : Type*} [DecidableEq γ] :
    ∀ {L : List γ}, L.Nodup → ∀ p, listPred? L p = listSucc? L.reverse p := by
  intro L hnd p
  induction L with | nil => rfl | cons x xs ih => cases xs with | nil => rfl | cons y rest =>
    have hnd' : (y :: rest).Nodup := (List.nodup_cons.mp hnd).2
    rw [List.reverse_cons]
    by_cases hmem : p ∈ (y :: rest).reverse
    · have hmem' : p ∈ y :: rest := List.mem_reverse.mp hmem
      rw [listSucc?_append_left hmem]
      by_cases hpy : p = y
      · subst hpy
        have hy_not : p ∉ rest := (List.nodup_cons.mp hnd').1
        have hp_rev : p ∉ rest.reverse := by simpa using hy_not
        simp only [listPred?, ↓reduceIte, List.reverse_cons, List.head?_cons]
        rw [listSucc?_append_not_mem_left hp_rev, listSucc?_singleton]; rfl
      · simp only [listPred?, hpy, ↓reduceIte, ih hnd']
        have hpr : p ∈ rest := (List.mem_cons.mp hmem').resolve_left hpy
        rw [List.reverse_cons, listSucc?_append_left (by simpa using hpr)]
        cases listSucc? rest.reverse p <;> rfl
    · have hnone : listPred? (y :: rest) p = none := (ih hnd').trans (listSucc?_not_mem hmem)
      simp only [listPred?, show p ≠ y from fun h ↦ hmem (by simp [h]), ↓reduceIte, hnone]
      rw [listSucc?_append_not_mem_left hmem, listSucc?_singleton]

private theorem listPred?_append_left {γ : Type*} [DecidableEq γ] {L₁ L₂ : List γ} {p : γ}
    (hnd : (L₁ ++ L₂).Nodup) (hp : p ∈ L₁) : listPred? (L₁ ++ L₂) p = listPred? L₁ p := by
  rw [listPred?_eq_listSucc?_reverse hnd,
    listPred?_eq_listSucc?_reverse (List.nodup_append.mp hnd).1, List.reverse_append]
  exact listSucc?_append_not_mem_left (fun h ↦
    (List.nodup_append.mp hnd).2.2 p hp p (List.mem_reverse.mp h) rfl)

private theorem listPred?_append_right {γ : Type*} [DecidableEq γ] {L₁ L₂ : List γ} {p : γ}
    (hnd : (L₁ ++ L₂).Nodup) (hp : p ∈ L₂) :
    listPred? (L₁ ++ L₂) p = (listPred? L₂ p).or L₁.getLast? := by
  rw [listPred?_eq_listSucc?_reverse hnd,
    listPred?_eq_listSucc?_reverse (List.nodup_append.mp hnd).2.1, List.reverse_append,
    listSucc?_append_left (by simpa using hp), List.head?_reverse]

private theorem listPred?_map_of_nodup {γ δ : Type*} [DecidableEq γ] [DecidableEq δ]
    {f : γ → δ} {L : List γ} (hnd : (L.map f).Nodup) {p : γ} (hp : p ∈ L) :
    listPred? (L.map f) (f p) = (listPred? L p).map f := by
  rw [listPred?_eq_listSucc?_reverse hnd, listPred?_eq_listSucc?_reverse (hnd.of_map f),
    ← List.map_reverse]
  exact listSucc?_map_of_nodup (by simpa [List.map_reverse] using List.nodup_reverse.mpr hnd)
    (by simpa using hp)

private theorem listPred?_map {γ δ : Type*} [DecidableEq γ] [DecidableEq δ]
    {f : γ → δ} (hf : Function.Injective f) {L : List γ} (hnd : L.Nodup) (p : γ) :
    listPred? (L.map f) (f p) = (listPred? L p).map f := by
  rw [listPred?_eq_listSucc?_reverse (hnd.map hf), listPred?_eq_listSucc?_reverse hnd,
    ← List.map_reverse]
  exact listSucc?_map hf _ p

/-- Immediate successor of position `p` in the inorder traversal of `t`. -/
def inorderSucc? {α β : Type*} (t : FullBinTree α β) (p : NodePos) : Option NodePos :=
  listSucc? t.inorderPositions p
/-- Immediate predecessor of position `p` in the inorder traversal of `t`. -/
def inorderPred? {α β : Type*} (t : FullBinTree α β) (p : NodePos) : Option NodePos :=
  listPred? t.inorderPositions p

lemma inorderSucc?_def {α β : Type*} (t : FullBinTree α β) (p : NodePos) :
    t.inorderSucc? p = listSucc? t.inorderPositions p := rfl
lemma inorderPred?_def {α β : Type*} (t : FullBinTree α β) (p : NodePos) :
    t.inorderPred? p = listPred? t.inorderPositions p := rfl

/-- Lemma 2.5 (successor): the inorder successor of an internal node `p` is the first element of
the inorder traversal of `p`'s right child subtree. -/
theorem inorderSucc?_inner_eq_head_right {α β : Type*} (t : FullBinTree α β) {p : NodePos}
    {a : α} {l r : FullBinTree α β} (hp : t.subtreeAt? p = some (.branch a l r)) :
    t.inorderSucc? p = (r.inorderPositions.map (fun q ↦ p ++ true :: q)).head? := by
  induction t generalizing p with
  | leaf _ => cases p <;> simp at hp
  | branch a' l' r' ihl ihr => cases p with
    | nil =>
        simp only [subtreeAt?_nil, Option.some.injEq, FullBinTree.branch.injEq] at hp
        rcases hp with ⟨rfl, rfl, rfl⟩
        rw [inorderSucc?, inorderPositions_branch, List.append_assoc,
          listSucc?_append_not_mem_left (by simp), List.singleton_append, listSucc?_cons_self]; simp
    | cons d ps => cases d with
      | false =>
          simp only [subtreeAt?_branch_false] at hp
          have hmem : false :: ps ∈ l'.inorderPositions.map (false :: ·) :=
            List.mem_map_of_mem ((mem_inorderPositions_iff l' ps).mpr (by simp [IsPos, hp]))
          rw [inorderSucc?, inorderPositions_branch, List.append_assoc, listSucc?_append_left hmem,
            listSucc?_map (fun _ _ h ↦ (List.cons.inj h).2)]
          change ((l'.inorderSucc? ps).map (false :: ·)).or
            ([[]] ++ r'.inorderPositions.map (true :: ·)).head? = _
          rw [ihl hp]; cases hr : r.inorderPositions with
          | nil => exact absurd hr (inorderPositions_ne_nil r) | cons _ _ => simp
      | true =>
          simp only [subtreeAt?_branch_true] at hp
          rw [inorderSucc?, inorderPositions_branch, listSucc?_append_not_mem_left (by simp),
            listSucc?_map (fun _ _ h ↦ (List.cons.inj h).2)]
          change (r'.inorderSucc? ps).map (true :: ·) = _
          rw [ihr hp]; cases r.inorderPositions <;> rfl

/-- Lemma 2.5 (predecessor): the inorder predecessor of an internal node `p` is the last element
of the inorder traversal of `p`'s left child subtree. -/
theorem inorderPred?_inner_eq_getLast_left {α β : Type*} (t : FullBinTree α β) {p : NodePos}
    {a : α} {l r : FullBinTree α β} (hp : t.subtreeAt? p = some (.branch a l r)) :
    t.inorderPred? p = (l.inorderPositions.map (fun q ↦ p ++ false :: q)).getLast? := by
  induction t generalizing p with
  | leaf _ => cases p <;> simp at hp
  | branch a' l' r' ihl ihr => cases p with
    | nil =>
        simp only [subtreeAt?_nil, Option.some.injEq, FullBinTree.branch.injEq] at hp
        rcases hp with ⟨rfl, rfl, rfl⟩
        have hnd : (l'.inorderPositions.map (false :: ·) ++
            ([] :: r'.inorderPositions.map (true :: ·))).Nodup := by
          simpa [List.append_assoc] using (FullBinTree.branch a' l' r').nodup_inorderPositions
        rw [inorderPred?, inorderPositions_branch, List.append_assoc, List.singleton_append,
          listPred?_append_right hnd (by simp),
          listPred?_eq_listSucc?_reverse (List.nodup_append.mp hnd).2.1, List.reverse_cons,
          listSucc?_append_not_mem_left (by simp), listSucc?_singleton]; simp
    | cons d ps => cases d with
      | false =>
          simp only [subtreeAt?_branch_false] at hp
          have hnd : (l'.inorderPositions.map (false :: ·) ++
              ([] :: r'.inorderPositions.map (true :: ·))).Nodup := by
            simpa [List.append_assoc] using (FullBinTree.branch a' l' r').nodup_inorderPositions
          have hmem : false :: ps ∈ l'.inorderPositions.map (false :: ·) :=
            List.mem_map_of_mem ((mem_inorderPositions_iff l' ps).mpr (by simp [IsPos, hp]))
          rw [inorderPred?, inorderPositions_branch, List.append_assoc, List.singleton_append,
            listPred?_append_left hnd hmem,
            listPred?_map (fun _ _ h ↦ (List.cons.inj h).2) l'.nodup_inorderPositions]
          change (l'.inorderPred? ps).map (false :: ·) = _
          rw [ihl hp]; cases hl : l.inorderPositions using List.reverseRecOn with
          | nil => exact absurd hl (inorderPositions_ne_nil l) | append_singleton _ _ => simp
      | true =>
          simp only [subtreeAt?_branch_true] at hp
          have hndAll : ((l'.inorderPositions.map (false :: ·) ++ [[]]) ++
              r'.inorderPositions.map (true :: ·)).Nodup := by
            simpa [inorderPositions_branch] using
              (FullBinTree.branch a' l' r').nodup_inorderPositions
          have hmem : true :: ps ∈ r'.inorderPositions.map (true :: ·) :=
            List.mem_map_of_mem ((mem_inorderPositions_iff r' ps).mpr (by simp [IsPos, hp]))
          rw [inorderPred?, inorderPositions_branch, listPred?_append_right hndAll hmem,
            listPred?_map (fun _ _ h ↦ (List.cons.inj h).2) r'.nodup_inorderPositions]
          change ((r'.inorderPred? ps).map (true :: ·)).or
            (l'.inorderPositions.map (false :: ·) ++ [[]]).getLast? = _
          rw [ihr hp]; cases hl : l.inorderPositions using List.reverseRecOn with
          | nil => exact absurd hl (inorderPositions_ne_nil l) | append_singleton _ _ => simp

/-- Corollary 2.6 (successor): the inorder successor of a leaf `p` is `none` or `some a` for an
internal ancestor `a` whose left child subtree contains `p`. -/
theorem inorderSucc?_leaf_ancestor_left {α β : Type*} (t : FullBinTree α β) {p : NodePos}
    (hp : t.IsLeafPos p) :
    t.inorderSucc? p = none ∨
      ∃ a, t.IsInnerPos a ∧ (a ++ [false]) <+: p ∧ t.inorderSucc? p = some a := by
  induction t generalizing p with
  | leaf _ =>
      rcases hp with ⟨_, hb'⟩
      cases p with | nil => exact Or.inl rfl | cons _ _ => simp at hb'
  | branch a' l' r' ihl ihr => rcases hp with ⟨b', hb'⟩; cases p with
    | nil => simp at hb'
    | cons d ps => cases d with
      | false =>
          simp only [subtreeAt?_branch_false] at hb'
          have hmem : false :: ps ∈ l'.inorderPositions.map (false :: ·) :=
            List.mem_map_of_mem ((mem_inorderPositions_iff l' ps).mpr (by simp [IsPos, hb']))
          have hsuc : (FullBinTree.branch a' l' r').inorderSucc? (false :: ps) =
              ((l'.inorderSucc? ps).map (false :: ·)).or (some []) := by
            rw [inorderSucc?, inorderPositions_branch, List.append_assoc,
              listSucc?_append_left hmem, listSucc?_map (fun _ _ h ↦ (List.cons.inj h).2)]; rfl
          rcases ihl ⟨b', hb'⟩ with hnone | ⟨a, ⟨x, lx, rx, hax⟩, ⟨suf, hsuf⟩, ha_eq⟩
          · exact Or.inr ⟨[], ⟨a', l', r', rfl⟩, ⟨ps, rfl⟩, by rw [hsuc, hnone]; rfl⟩
          · exact Or.inr ⟨false :: a, ⟨x, lx, rx, by simpa using hax⟩,
              ⟨suf, by simpa [List.cons_append] using congrArg (false :: ·) hsuf⟩,
              by rw [hsuc, ha_eq]; rfl⟩
      | true =>
          simp only [subtreeAt?_branch_true] at hb'
          have hsuc : (FullBinTree.branch a' l' r').inorderSucc? (true :: ps) =
              (r'.inorderSucc? ps).map (true :: ·) := by
            rw [inorderSucc?, inorderPositions_branch, listSucc?_append_not_mem_left (by simp),
              listSucc?_map (fun _ _ h ↦ (List.cons.inj h).2)]; rfl
          rcases ihr ⟨b', hb'⟩ with hnone | ⟨a, ⟨x, lx, rx, hax⟩, ⟨suf, hsuf⟩, ha_eq⟩
          · exact Or.inl (by rw [hsuc, hnone]; rfl)
          · exact Or.inr ⟨true :: a, ⟨x, lx, rx, by simpa using hax⟩,
              ⟨suf, by simpa [List.cons_append] using congrArg (true :: ·) hsuf⟩,
              by rw [hsuc, ha_eq]; rfl⟩

/-- Corollary 2.6 (predecessor): the inorder predecessor of a leaf `p` is `none` or `some a` for
an internal ancestor `a` whose right child subtree contains `p`. -/
theorem inorderPred?_leaf_ancestor_right {α β : Type*} (t : FullBinTree α β) {p : NodePos}
    (hp : t.IsLeafPos p) :
    t.inorderPred? p = none ∨
      ∃ a, t.IsInnerPos a ∧ (a ++ [true]) <+: p ∧ t.inorderPred? p = some a := by
  induction t generalizing p with
  | leaf _ =>
      rcases hp with ⟨_, hb'⟩
      cases p with | nil => exact Or.inl rfl | cons _ _ => simp at hb'
  | branch a' l' r' ihl ihr => rcases hp with ⟨b', hb'⟩; cases p with
    | nil => simp at hb'
    | cons d ps => cases d with
      | false =>
          simp only [subtreeAt?_branch_false] at hb'
          have hnd : (l'.inorderPositions.map (false :: ·) ++
              ([] :: r'.inorderPositions.map (true :: ·))).Nodup := by
            simpa [List.append_assoc] using (FullBinTree.branch a' l' r').nodup_inorderPositions
          have hmem : false :: ps ∈ l'.inorderPositions.map (false :: ·) :=
            List.mem_map_of_mem ((mem_inorderPositions_iff l' ps).mpr (by simp [IsPos, hb']))
          have hpred : (FullBinTree.branch a' l' r').inorderPred? (false :: ps) =
              (l'.inorderPred? ps).map (false :: ·) := by
            rw [inorderPred?, inorderPositions_branch, List.append_assoc, List.singleton_append,
              listPred?_append_left hnd hmem,
              listPred?_map (fun _ _ h ↦ (List.cons.inj h).2) l'.nodup_inorderPositions]; rfl
          rcases ihl ⟨b', hb'⟩ with hnone | ⟨a, ⟨x, lx, rx, hax⟩, ⟨suf, hsuf⟩, ha_eq⟩
          · exact Or.inl (by rw [hpred, hnone]; rfl)
          · exact Or.inr ⟨false :: a, ⟨x, lx, rx, by simpa using hax⟩,
              ⟨suf, by simpa [List.cons_append] using congrArg (false :: ·) hsuf⟩,
              by rw [hpred, ha_eq]; rfl⟩
      | true =>
          simp only [subtreeAt?_branch_true] at hb'
          have hnd : ((l'.inorderPositions.map (false :: ·) ++ [[]]) ++
              r'.inorderPositions.map (true :: ·)).Nodup := by
            simpa [inorderPositions_branch] using
              (FullBinTree.branch a' l' r').nodup_inorderPositions
          have hmem : true :: ps ∈ r'.inorderPositions.map (true :: ·) :=
            List.mem_map_of_mem ((mem_inorderPositions_iff r' ps).mpr (by simp [IsPos, hb']))
          have hpred : (FullBinTree.branch a' l' r').inorderPred? (true :: ps) =
              ((r'.inorderPred? ps).map (true :: ·)).or (some []) := by
            rw [inorderPred?, inorderPositions_branch, listPred?_append_right hnd hmem,
              listPred?_map (fun _ _ h ↦ (List.cons.inj h).2) r'.nodup_inorderPositions]
            simp [inorderPred?]
          rcases ihr ⟨b', hb'⟩ with hnone | ⟨a, ⟨x, lx, rx, hax⟩, ⟨suf, hsuf⟩, ha_eq⟩
          · exact Or.inr ⟨[], ⟨a', l', r', rfl⟩, ⟨ps, rfl⟩, by rw [hpred, hnone]; rfl⟩
          · exact Or.inr ⟨true :: a, ⟨x, lx, rx, by simpa using hax⟩,
              ⟨suf, by simpa [List.cons_append] using congrArg (true :: ·) hsuf⟩,
              by rw [hpred, ha_eq]; rfl⟩

end FullBinTree

/-! ### Section 4: Decision Trees, Knuth Labeling, and Representation Theorem -/

/-- Binary decision tree with integer experiments at internal nodes and conclusions at leaves. -/
abbrev DecisionTree := FullBinTree ℕ ℕ
/-- Finite deterministic binary decision algorithm represented as a `DecisionTree`. -/
abbrev DecisionAlg := DecisionTree

namespace FullBinTree

/-- Hybrid table entry (`.circled x` or `.boxed s`) at node position `p` in `t`. -/
def entryAt? (t : DecisionTree) (p : NodePos) : Option TableEntry :=
  match t.subtreeAt? p with
  | none => none
  | some (.leaf s) => some (.boxed s)
  | some (.branch x _ _) => some (.circled x)

/-- Hybrid table entries of `t` listed in symmetric (inorder) traversal order. -/
def inorderEntries : DecisionTree → List TableEntry
  | .leaf s => [.boxed s]
  | .branch x l r => l.inorderEntries ++ [.circled x] ++ r.inorderEntries

@[simp, grind =] theorem inorderEntries_leaf (s : ℕ) :
    (FullBinTree.leaf s : DecisionTree).inorderEntries = [.boxed s] := rfl
@[simp, grind =] theorem inorderEntries_branch (x : ℕ) (l r : DecisionTree) :
    (FullBinTree.branch x l r).inorderEntries =
      l.inorderEntries ++ [.circled x] ++ r.inorderEntries := rfl

theorem inorderPositions_map_entryAt? (t : DecisionTree) :
    t.inorderPositions.map t.entryAt? = t.inorderEntries.map some := by
  induction t with
  | leaf _ => rfl
  | branch x l r ihl ihr =>
      rw [inorderPositions_branch, inorderEntries_branch, List.map_append, List.map_append,
        List.map_map, List.map_map]
      have hl : (FullBinTree.branch x l r).entryAt? ∘ (false :: ·) = l.entryAt? := by
        ext q; simp [entryAt?]
      have hr : (FullBinTree.branch x l r).entryAt? ∘ (true :: ·) = r.entryAt? := by
        ext q; simp [entryAt?]
      rw [hl, hr, ihl, ihr]; simp [entryAt?]

/-- Leaf output returned by decision tree `t` on experiment oracle `exp`. -/
def eval : DecisionTree → (ℕ → Bool) → ℕ
  | .leaf s, _ => s
  | .branch x l r, exp => if exp x then r.eval exp else l.eval exp

@[simp, grind =] theorem eval_leaf (s : ℕ) (exp : ℕ → Bool) :
    (FullBinTree.leaf s : DecisionTree).eval exp = s := rfl
@[simp, grind =] theorem eval_branch (x : ℕ) (l r : DecisionTree) (exp : ℕ → Bool) :
    (FullBinTree.branch x l r).eval exp = if exp x then r.eval exp else l.eval exp := rfl

/-- Number of experiments performed by `t` on oracle `exp` before reaching a leaf. -/
def dropsUsed : DecisionTree → (ℕ → Bool) → ℕ
  | .leaf _, _ => 0
  | .branch x l r, exp => 1 + if exp x then r.dropsUsed exp else l.dropsUsed exp

@[simp, grind =] theorem dropsUsed_leaf (s : ℕ) (exp : ℕ → Bool) :
    (FullBinTree.leaf s : DecisionTree).dropsUsed exp = 0 := rfl
@[simp, grind =] theorem dropsUsed_branch (x : ℕ) (l r : DecisionTree) (exp : ℕ → Bool) :
    (FullBinTree.branch x l r).dropsUsed exp =
      1 + if exp x then r.dropsUsed exp else l.dropsUsed exp := rfl

theorem dropsUsed_le_height (t : DecisionTree) (exp : ℕ → Bool) : t.dropsUsed exp ≤ t.height := by
  induction t with | leaf _ => simp | branch _ _ _ _ _ =>
    dsimp [dropsUsed, height]; split_ifs <;> omega

/-- Whether the execution path of `t` on `exp` visits node position `p`. -/
def reachesPos : DecisionTree → (ℕ → Bool) → NodePos → Bool
  | _, _, [] => true
  | .leaf _, _, _ :: _ => false
  | .branch x l r, exp, d :: ps =>
      if d then exp x && r.reachesPos exp ps else !exp x && l.reachesPos exp ps

@[simp, grind =] theorem reachesPos_nil (t : DecisionTree) (exp : ℕ → Bool) :
    t.reachesPos exp [] = true := by cases t <;> rfl
@[simp, grind =] theorem reachesPos_leaf_cons (s : ℕ) (exp : ℕ → Bool) (d : Bool) (ps : NodePos) :
    (FullBinTree.leaf s : DecisionTree).reachesPos exp (d :: ps) = false := rfl
@[simp, grind =] theorem reachesPos_branch_false (x : ℕ) (l r : DecisionTree) (exp : ℕ → Bool)
    (ps : NodePos) :
    (FullBinTree.branch x l r).reachesPos exp (false :: ps) =
      (!exp x && l.reachesPos exp ps) := rfl
@[simp, grind =] theorem reachesPos_branch_true (x : ℕ) (l r : DecisionTree) (exp : ℕ → Bool)
    (ps : NodePos) :
    (FullBinTree.branch x l r).reachesPos exp (true :: ps) =
      (exp x && r.reachesPos exp ps) := rfl

/-- Leaf position reached by decision tree `t` on experiment oracle `exp`. -/
def reachesLeafPos : DecisionTree → (ℕ → Bool) → NodePos
  | .leaf _, _ => []
  | .branch x l r, exp =>
      if exp x then true :: r.reachesLeafPos exp else false :: l.reachesLeafPos exp

@[simp, grind =] theorem reachesLeafPos_leaf (s : ℕ) (exp : ℕ → Bool) :
    (FullBinTree.leaf s : DecisionTree).reachesLeafPos exp = [] := rfl
@[simp, grind =] theorem reachesLeafPos_branch (x : ℕ) (l r : DecisionTree) (exp : ℕ → Bool) :
    (FullBinTree.branch x l r).reachesLeafPos exp =
      if exp x then true :: r.reachesLeafPos exp else false :: l.reachesLeafPos exp := rfl

theorem reachesPos_reachesLeafPos (t : DecisionTree) (exp : ℕ → Bool) :
    t.reachesPos exp (t.reachesLeafPos exp) = true := by
  induction t with
  | leaf _ => rfl
  | branch x _ _ ihl ihr =>
      dsimp [reachesLeafPos]
      cases h : exp x
      · simp [h, ihl]
      · simp [h, ihr]

theorem subtreeAt?_reachesLeafPos (t : DecisionTree) (exp : ℕ → Bool) :
    t.subtreeAt? (t.reachesLeafPos exp) = some (.leaf (t.eval exp)) := by
  induction t with
  | leaf _ => rfl
  | branch x _ _ ihl ihr =>
      dsimp [reachesLeafPos, eval]
      cases h : exp x
      · simp [ihl]
      · simp [ihr]

theorem reachesPos_append_singleton (t : DecisionTree) (exp : ℕ → Bool) {p : NodePos}
    {x : ℕ} {l r : DecisionTree} (hp : t.subtreeAt? p = some (.branch x l r)) (d : Bool) :
    t.reachesPos exp (p ++ [d]) = true ↔ t.reachesPos exp p = true ∧ exp x = d := by
  induction t generalizing p with
  | leaf _ => cases p <;> simp at hp
  | branch _ _ _ ihl ihr => cases p with
    | nil =>
        simp only [subtreeAt?_nil, Option.some.injEq, FullBinTree.branch.injEq] at hp
        rcases hp with ⟨rfl, rfl, rfl⟩; cases d <;> simp
    | cons b _ => cases b with
      | false => simp only [subtreeAt?_branch_false] at hp; simp [ihl hp]; tauto
      | true => simp only [subtreeAt?_branch_true] at hp; simp [ihr hp]; tauto

theorem reachesPos_prefix_child (t : DecisionTree) (exp : ℕ → Bool) {a q : NodePos}
    {x : ℕ} {l r : DecisionTree} (ha : t.subtreeAt? a = some (.branch x l r)) (d : Bool)
    (hpre : (a ++ [d]) <+: q) (hq : t.reachesPos exp q = true) : exp x = d := by
  induction t generalizing a q with
  | leaf _ => cases a <;> simp at ha
  | branch _ _ _ ihl ihr =>
      rcases hpre with ⟨suf, rfl⟩
      cases a with
      | nil =>
          simp only [subtreeAt?_nil, Option.some.injEq, FullBinTree.branch.injEq] at ha
          rcases ha with ⟨rfl, rfl, rfl⟩
          cases d
          · simp only [List.nil_append, List.singleton_append, reachesPos_branch_false,
              Bool.and_eq_true, Bool.not_eq_true'] at hq; exact hq.1
          · simp only [List.nil_append, List.singleton_append, reachesPos_branch_true,
              Bool.and_eq_true] at hq; exact hq.1
      | cons b _ => cases b with
        | false =>
            rw [List.cons_append, List.cons_append, reachesPos_branch_false, Bool.and_eq_true] at hq
            exact ihl ha ⟨suf, rfl⟩ hq.2
        | true =>
            rw [List.cons_append, List.cons_append, reachesPos_branch_true, Bool.and_eq_true] at hq
            exact ihr ha ⟨suf, rfl⟩ hq.2

theorem subtreeAt?_append_child {α β : Type*} (t : FullBinTree α β) {p : NodePos}
    {a : α} {l r : FullBinTree α β} (hp : t.subtreeAt? p = some (.branch a l r)) (d : Bool) :
    t.subtreeAt? (p ++ [d]) = some (if d then r else l) := by
  induction t generalizing p with
  | leaf _ => cases p <;> simp at hp
  | branch _ _ _ ihl ihr => cases p with
    | nil =>
        simp only [subtreeAt?_nil, Option.some.injEq, FullBinTree.branch.injEq] at hp
        rcases hp with ⟨rfl, rfl, rfl⟩
        cases d <;> simp
    | cons b _ => cases b with | false => simpa using ihl hp | true => simpa using ihr hp

theorem eval_eq_of_reachesPos_leaf (t : DecisionTree) (exp : ℕ → Bool) {p : NodePos} {s : ℕ}
    (hp : t.subtreeAt? p = some (.leaf s)) (hr : t.reachesPos exp p = true) : t.eval exp = s := by
  induction t generalizing p with
  | leaf _ => cases p with | nil => simpa using hp | cons _ _ => simp at hp
  | branch x _ _ ihl ihr => cases p with | nil => simp at hp | cons d _ => cases d with
    | false =>
        simp only [reachesPos_branch_false, Bool.and_eq_true, Bool.not_eq_true'] at hr
        simp [hr.1, ihl hp hr.2]
    | true => simp only [reachesPos_branch_true, Bool.and_eq_true] at hr; simp [hr.1, ihr hp hr.2]

/-- Maximum number of left (`false`) edges along any root-to-leaf path in `t`. -/
def maxLeftBranches {α β : Type*} : FullBinTree α β → ℕ
  | .leaf _ => 0
  | .branch _ l r => max (l.maxLeftBranches + 1) r.maxLeftBranches

@[simp, grind =] theorem maxLeftBranches_leaf {α β : Type*} (b : β) :
    (FullBinTree.leaf b : FullBinTree α β).maxLeftBranches = 0 := rfl
@[simp, grind =] theorem maxLeftBranches_branch {α β : Type*} (a : α) (l r : FullBinTree α β) :
    (FullBinTree.branch a l r).maxLeftBranches =
      max (l.maxLeftBranches + 1) r.maxLeftBranches := rfl

/-- Predicate asserting that all internal experiment labels in `t` lie in `[1, N]`. -/
def ValidExperiments (N : ℕ) : DecisionTree → Prop
  | .leaf _ => True
  | .branch x l r => (1 ≤ x ∧ x ≤ N) ∧ l.ValidExperiments N ∧ r.ValidExperiments N

@[simp, grind =] theorem validExperiments_leaf (N s : ℕ) :
    (FullBinTree.leaf s : DecisionTree).ValidExperiments N = True := rfl
@[simp, grind =] theorem validExperiments_branch (N x : ℕ) (l r : DecisionTree) :
    (FullBinTree.branch x l r).ValidExperiments N =
      ((1 ≤ x ∧ x ≤ N) ∧ l.ValidExperiments N ∧ r.ValidExperiments N) := rfl

theorem eval_congr_validExperiments {N : ℕ} {t : DecisionTree} (ht : t.ValidExperiments N)
    {e₁ e₂ : ℕ → Bool} (he : ∀ x, 1 ≤ x → x ≤ N → e₁ x = e₂ x) : t.eval e₁ = t.eval e₂ := by
  induction t with | leaf _ => rfl | branch x _ _ ihl ihr =>
    rcases ht with ⟨⟨h1, hN⟩, hl, hr⟩; simp [he x h1 hN, ihl hl, ihr hr]

theorem dropsUsed_congr_validExperiments {N : ℕ} {t : DecisionTree} (ht : t.ValidExperiments N)
    {e₁ e₂ : ℕ → Bool} (he : ∀ x, 1 ≤ x → x ≤ N → e₁ x = e₂ x) :
    t.dropsUsed e₁ = t.dropsUsed e₂ := by
  induction t with | leaf _ => rfl | branch x _ _ ihl ihr =>
    rcases ht with ⟨⟨h1, hN⟩, hl, hr⟩; simp [he x h1 hN, ihl hl, ihr hr]

theorem reachesPos_congr_validExperiments {N : ℕ} {t : DecisionTree} (ht : t.ValidExperiments N)
    {e₁ e₂ : ℕ → Bool} (he : ∀ x, 1 ≤ x → x ≤ N → e₁ x = e₂ x) (p : NodePos) :
    t.reachesPos e₁ p = t.reachesPos e₂ p := by
  induction t generalizing p with | leaf _ => cases p <;> rfl | branch x _ _ ihl ihr =>
    rcases ht with ⟨⟨h1, hN⟩, hl, hr⟩
    cases p with | nil => rfl | cons d _ => cases d <;> simp [he x h1 hN, ihl hl, ihr hr]

end FullBinTree

/-- Definition 2.3 (part 1): `t` solves `P` if `t.eval (P.experiment ω)` is a solution for
every instance `ω`. -/
def SolvesProblem {N : ℕ} (P : BinaryDecisionProblem N) (t : DecisionAlg) : Prop :=
  ∀ ω : P.Inst, IsSolution P ω (t.eval (P.experiment ω))

lemma solvesProblem_def {N : ℕ} (P : BinaryDecisionProblem N) (t : DecisionAlg) :
    SolvesProblem P t = ∀ ω : P.Inst, IsSolution P ω (t.eval (P.experiment ω)) := rfl
@[simp, grind =] theorem solvesProblem_iff {N : ℕ} (P : BinaryDecisionProblem N) (t : DecisionAlg) :
    SolvesProblem P t ↔ ∀ ω : P.Inst, IsSolution P ω (t.eval (P.experiment ω)) := Iff.rfl

/-- Definition 2.4: `t` is non-redundant for `P` if every reachable internal node has both
a reachable failing instance and a reachable succeeding instance. -/
def IsNonRedundant {N : ℕ} (P : BinaryDecisionProblem N) (t : DecisionAlg) : Prop :=
  ∀ p x l r, t.subtreeAt? p = some (.branch x l r) →
    (∃ ω : P.Inst, t.reachesPos (P.experiment ω) p = true) →
    (∃ ω₀ : P.Inst, t.reachesPos (P.experiment ω₀) p = true ∧ P.experiment ω₀ x = false) ∧
    (∃ ω₁ : P.Inst, t.reachesPos (P.experiment ω₁) p = true ∧ P.experiment ω₁ x = true)

/-! #### Knuth's Symmetric-Order Labeling and Theorem 2.7 -/

/-- Knuth symmetric-order labeling of a binary tree shape with leaf offset `off`. -/
def knuthLabelFrom (off : ℕ) : BinaryTree Unit → DecisionTree
  | .nil => .leaf off
  | .node _ l r => .branch (off + l.numNodes + 1)
      (knuthLabelFrom off l) (knuthLabelFrom (off + l.numNodes + 1) r)

/-- Knuth symmetric-order labeling of `S` over `[0, S.numNodes]`. -/
def knuthLabel (S : BinaryTree Unit) : DecisionTree := knuthLabelFrom 0 S

@[simp, grind =] theorem knuthLabelFrom_shape (off : ℕ) (S : BinaryTree Unit) :
    (knuthLabelFrom off S).shape = S := by
  induction S generalizing off with | nil => rfl | node u _ _ ihl ihr =>
    cases u; simp [knuthLabelFrom, ihl, ihr]

@[simp, grind =] theorem knuthLabel_shape (S : BinaryTree Unit) : (knuthLabel S).shape = S :=
  knuthLabelFrom_shape 0 S
@[grind =] theorem knuthLabel_numInner (S : BinaryTree Unit) :
    (knuthLabel S).numInner = S.numNodes := by rw [FullBinTree.numInner_eq_shape, knuthLabel_shape]
@[grind =] theorem knuthLabel_numLeaves (S : BinaryTree Unit) :
    (knuthLabel S).numLeaves = S.numNodes + 1 := by
  rw [FullBinTree.numLeaves_eq_numInner_succ, knuthLabel_numInner]
@[grind =] theorem knuthLabel_height (S : BinaryTree Unit) :
    (knuthLabel S).height = S.height := by rw [FullBinTree.height_eq_shape, knuthLabel_shape]

theorem knuthLabelFrom_inorderEntries (off : ℕ) (S : BinaryTree Unit) :
    (knuthLabelFrom off S).inorderEntries = orderedTableFrom off S.numNodes := by
  induction S generalizing off with
  | nil => rfl
  | node _ l r ihl ihr =>
      simp only [knuthLabelFrom, FullBinTree.inorderEntries_branch, ihl, ihr, BinaryTree.numNodes]
      simpa [Nat.add_assoc] using orderedTableFrom_append off l.numNodes r.numNodes

@[simp, grind =] theorem knuthLabel_inorderEntries (S : BinaryTree Unit) :
    (knuthLabel S).inorderEntries = orderedTable S.numNodes := knuthLabelFrom_inorderEntries 0 S

theorem knuthLabel_validExperiments (S : BinaryTree Unit) :
    (knuthLabel S).ValidExperiments S.numNodes := by
  suffices ∀ off N, off + S.numNodes ≤ N → (knuthLabelFrom off S).ValidExperiments N from
    this 0 S.numNodes (by simp)
  intro off N hoff
  induction S generalizing off with | nil => simp [knuthLabelFrom] | node _ l _ ihl ihr =>
    simp only [BinaryTree.numNodes] at hoff
    exact ⟨⟨by omega, by omega⟩, ihl off (by omega), ihr (off + l.numNodes + 1) (by omega)⟩

private theorem listPred?_orderedTable_boxed (N s : ℕ) (hs1 : 1 ≤ s) (hsN : s ≤ N) :
    FullBinTree.listPred? (orderedTable N) (.boxed s) = some (.circled s) := by
  induction N with
  | zero => omega
  | succ n ih =>
      rw [orderedTable, orderedTableFrom, Nat.zero_add]
      have hnd :
          (orderedTable n ++ [TableEntry.circled (n + 1), TableEntry.boxed (n + 1)]).Nodup := by
        simpa [orderedTable, orderedTableFrom] using nodup_orderedTable (n + 1)
      by_cases hsn : s = n + 1
      · subst hsn
        have hmemR : TableEntry.boxed (n + 1) ∈
            [TableEntry.circled (n + 1), TableEntry.boxed (n + 1)] := by simp
        rw [show orderedTableFrom 0 n = orderedTable n from rfl,
          FullBinTree.listPred?_append_right hnd hmemR]
        simp [FullBinTree.listPred?]
      · have hmem : TableEntry.boxed s ∈ orderedTable n := by
          rw [mem_orderedTable_iff]; exact Or.inr ⟨s, by omega, rfl⟩
        rw [show orderedTableFrom 0 n = orderedTable n from rfl,
          FullBinTree.listPred?_append_left hnd hmem]
        exact ih (by omega)

private theorem listSucc?_orderedTable_boxed (N s : ℕ) (hsN : s < N) :
    FullBinTree.listSucc? (orderedTable N) (.boxed s) = some (.circled (s + 1)) := by
  induction N with
  | zero => omega
  | succ n ih =>
      rw [orderedTable, orderedTableFrom, Nat.zero_add]
      have hmem : TableEntry.boxed s ∈ orderedTable n := by
        rw [mem_orderedTable_iff]; exact Or.inr ⟨s, by omega, rfl⟩
      rw [show orderedTableFrom 0 n = orderedTable n from rfl,
        FullBinTree.listSucc?_append_left hmem]
      by_cases hsn : s = n
      · subst hsn
        have htop : FullBinTree.listSucc? (orderedTable s) (.boxed s) = none := by
          suffices ∀ L : List TableEntry, L.Pairwise (· < ·) → (∀ y ∈ L, y ≤ .boxed s) →
              FullBinTree.listSucc? L (.boxed s) = none from
            this _ (pairwise_lt_orderedTable s) (fun y hy ↦ by
              rw [mem_orderedTable_iff] at hy
              rcases hy with ⟨x, _, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;>
                simp only [TableEntry.le_iff, TableEntry.toOrderKey] <;> omega)
          intro L hp hmax
          induction L with | nil => rfl | cons a xs ihl => cases xs with | nil => rfl | cons b _ =>
            rw [FullBinTree.listSucc?_cons_of_ne (ne_of_gt (lt_of_lt_of_le
              ((List.pairwise_cons.mp hp).1 b (by simp)) (hmax b (by simp))))]
            exact ihl (List.pairwise_cons.mp hp).2 (fun y hy ↦ hmax y (by simp [hy]))
        rw [htop]; rfl
      · rw [ih (by omega)]; rfl

/-- Theorem 2.7 (forward direction): `knuthLabel S` solves any normal problem on
`N = S.numNodes`. -/
theorem knuthLabel_solvesProblem {N : ℕ} (S : BinaryTree Unit) (hS : S.numNodes = N)
    {P : BinaryDecisionProblem N} (hP : IsNormalProblem P) :
    SolvesProblem P (knuthLabel S) := by
  subst hS; intro ω
  set T := knuthLabel S; set p := T.reachesLeafPos (P.experiment ω)
  set xStar := T.eval (P.experiment ω)
  have hp_sub : T.subtreeAt? p = some (.leaf xStar) := T.subtreeAt?_reachesLeafPos (P.experiment ω)
  have hp_reach : T.reachesPos (P.experiment ω) p = true :=
    T.reachesPos_reachesLeafPos (P.experiment ω)
  have hp_mem : p ∈ T.inorderPositions :=
    (T.mem_inorderPositions_iff p).mpr (by simp [FullBinTree.IsPos, hp_sub])
  have hp_entry : T.entryAt? p = some (.boxed xStar) := by simp [FullBinTree.entryAt?, hp_sub]
  have hmap : T.inorderPositions.map T.entryAt? = (orderedTable S.numNodes).map some := by
    rw [T.inorderPositions_map_entryAt?, knuthLabel_inorderEntries]
  have hnd_map : (T.inorderPositions.map T.entryAt?).Nodup :=
    hmap ▸ (nodup_orderedTable S.numNodes).map (fun _ _ h ↦ Option.some.inj h)
  have hxN : xStar ≤ S.numNodes := by
    have h1 : some (TableEntry.boxed xStar) ∈ (orderedTable S.numNodes).map some := by
      rw [← hmap, ← hp_entry]; exact List.mem_map_of_mem hp_mem
    rcases List.mem_map.mp h1 with ⟨e, he, hsome⟩
    cases hsome; rw [mem_orderedTable_iff] at he
    rcases he with ⟨_, _, _, h⟩ | ⟨x, hx, h⟩
    · cases h
    · cases h; exact hx
  refine ⟨hxN, ?_, ?_⟩
  · by_cases hx0 : xStar = 0
    · exact Or.inl hx0
    · right
      have hpred : (T.inorderPred? p).map T.entryAt? = some (some (.circled xStar)) := by
        rw [T.inorderPred?_def, ← FullBinTree.listPred?_map_of_nodup hnd_map hp_mem, hmap, hp_entry,
          FullBinTree.listPred?_map (fun _ _ h ↦ Option.some.inj h) (nodup_orderedTable _),
          listPred?_orderedTable_boxed S.numNodes xStar (Nat.pos_of_ne_zero hx0) hxN]; rfl
      rcases T.inorderPred?_leaf_ancestor_right ⟨xStar, hp_sub⟩ with
        hnone | ⟨a, ⟨ax, al, ar, hasub⟩, ha_pre, ha_eq⟩
      · simp [hnone] at hpred
      · rw [ha_eq] at hpred
        have hax : ax = xStar := by
          simp only [FullBinTree.entryAt?, hasub, Option.map_some, Option.some.injEq] at hpred
          cases hpred; rfl
        exact hax ▸ T.reachesPos_prefix_child (P.experiment ω) hasub true ha_pre hp_reach
  · by_cases hxtop : xStar = S.numNodes
    · exact Or.inl hxtop
    · right
      have hsuc : (T.inorderSucc? p).map T.entryAt? = some (some (.circled (xStar + 1))) := by
        rw [T.inorderSucc?_def, ← FullBinTree.listSucc?_map_of_nodup hnd_map hp_mem, hmap,
          hp_entry, FullBinTree.listSucc?_map (fun _ _ h ↦ Option.some.inj h),
          listSucc?_orderedTable_boxed S.numNodes xStar (lt_of_le_of_ne hxN hxtop)]; rfl
      rcases T.inorderSucc?_leaf_ancestor_left ⟨xStar, hp_sub⟩ with
        hnone | ⟨a, ⟨ax, al, ar, hasub⟩, ha_pre, ha_eq⟩
      · simp [hnone] at hsuc
      · rw [ha_eq] at hsuc
        have hax : ax = xStar + 1 := by
          simp only [FullBinTree.entryAt?, hasub, Option.map_some, Option.some.injEq] at hsuc
          cases hsuc; rfl
        exact hax ▸ T.reachesPos_prefix_child (P.experiment ω) hasub false ha_pre hp_reach

private theorem knuthLabelFrom_reachesPos_iff {off N : ℕ} (S : BinaryTree Unit)
    {P : BinaryDecisionProblem N} (hP : IsNormalProblem P)
    (ω : P.Inst) (hω : off ≤ P.target ω ∧ P.target ω ≤ off + S.numNodes) (p : NodePos)
    {x : ℕ} {l r : DecisionTree} (hp : (knuthLabelFrom off S).subtreeAt? p = some (.branch x l r)) :
    (knuthLabelFrom off S).reachesPos (P.experiment ω) p = true →
      ∃ lo hi, off ≤ lo ∧ lo < x ∧ x ≤ hi ∧ hi ≤ off + S.numNodes ∧
        (∀ s, lo ≤ s → s ≤ hi → ∀ ω', P.target ω' = s →
          (knuthLabelFrom off S).reachesPos (P.experiment ω') p = true) := by
  induction S generalizing off p with
  | nil => cases p <;> simp [knuthLabelFrom] at hp
  | node u lS rS ihl ihr =>
      have hnum : (BinaryTree.node u lS rS).numNodes = lS.numNodes + rS.numNodes + 1 := by
        simp [BinaryTree.numNodes]
      rw [hnum] at hω ⊢
      cases p with
      | nil =>
          simp only [knuthLabelFrom, FullBinTree.subtreeAt?_nil, Option.some.injEq,
            FullBinTree.branch.injEq] at hp
          rcases hp with ⟨rfl, rfl, rfl⟩; intro _
          exact ⟨off, off + lS.numNodes + rS.numNodes + 1, le_rfl,
            by omega, by omega, by omega, fun _ _ _ _ _ ↦ rfl⟩
      | cons d ps =>
          cases d with
          | false =>
              simp only [knuthLabelFrom, FullBinTree.subtreeAt?_branch_false,
                FullBinTree.reachesPos_branch_false, Bool.and_eq_true, Bool.not_eq_true'] at hp ⊢
              intro ⟨hfail, hreach⟩
              rw [hP.experiment_eq_decide ω, decide_eq_false_iff_not] at hfail
              rcases ihl (by omega) ps hp hreach with ⟨lo, hi, h1, h2, h3, h4, hreach'⟩
              refine ⟨lo, hi, h1, h2, h3, by omega, fun s hs1 hs2 ω' hω' ↦
                ⟨?_, hreach' s hs1 hs2 ω' hω'⟩⟩
              rw [hP.experiment_eq_decide ω', decide_eq_false_iff_not, hω']; omega
          | true =>
              simp only [knuthLabelFrom, FullBinTree.subtreeAt?_branch_true,
                FullBinTree.reachesPos_branch_true, Bool.and_eq_true] at hp ⊢
              intro ⟨hsucc, hreach⟩
              rw [hP.experiment_eq_decide ω, decide_eq_true_eq] at hsucc
              rcases ihr (by omega) ps hp hreach with ⟨lo, hi, h1, h2, h3, h4, hreach'⟩
              refine ⟨lo, hi, by omega, h2, h3, by omega, fun s hs1 hs2 ω' hω' ↦
                ⟨?_, hreach' s hs1 hs2 ω' hω'⟩⟩
              rw [hP.experiment_eq_decide ω', decide_eq_true_eq, hω']; omega

/-- `knuthLabel S` is non-redundant for any normal problem on `N = S.numNodes`. -/
theorem knuthLabel_isNonRedundant {N : ℕ} (S : BinaryTree Unit) (hS : S.numNodes = N)
    {P : BinaryDecisionProblem N} (hP : IsNormalProblem P) :
    IsNonRedundant P (knuthLabel S) := by
  subst hS; intro p x l r hp ⟨ω, hreach⟩
  rcases knuthLabelFrom_reachesPos_iff S hP ω
      ⟨Nat.zero_le _, by simpa using hP.target_le ω⟩ p hp hreach with
    ⟨lo, hi, _, hlo, hhi, hiN, hreach'⟩
  rcases hP.complete lo (by omega) with ⟨ω₀, hω₀⟩
  rcases hP.complete hi (by omega) with ⟨ω₁, hω₁⟩
  refine ⟨⟨ω₀, hreach' lo le_rfl (by omega) ω₀ hω₀, ?_⟩,
    ⟨ω₁, hreach' hi (by omega) le_rfl ω₁ hω₁, ?_⟩⟩
  · rw [hP.experiment_eq_decide ω₀ x, hω₀, decide_eq_false_iff_not]; omega
  · rw [hP.experiment_eq_decide ω₁ x, hω₁, decide_eq_true_eq]; omega

private theorem nonRedundant_subtree_eq_knuthLabelFrom {N : ℕ} {P : BinaryDecisionProblem N}
    (hP : IsNormalProblem P) {T : DecisionTree} (hsol : SolvesProblem P T)
    (hnr : IsNonRedundant P T) (U : DecisionTree) (p : NodePos) (y z : ℕ)
    (hyz : y ≤ z) (hzN : z ≤ N) (hsub : T.subtreeAt? p = some U)
    (hreach : ∀ ω : P.Inst, T.reachesPos (P.experiment ω) p = true ↔
      y ≤ P.target ω ∧ P.target ω ≤ z) :
    U = knuthLabelFrom y U.shape ∧ z - y = U.shape.numNodes := by
  induction U generalizing p y z with
  | leaf s =>
      rcases hP.complete y (by omega) with ⟨ωy, hωy⟩
      rcases hP.complete z (by omega) with ⟨ωz, hωz⟩
      have hsy : s = y := (T.eval_eq_of_reachesPos_leaf _ hsub ((hreach ωy).mpr (by omega))) ▸
        hωy ▸ (isSolution_iff_eq_target hP ωy _).mp (hsol ωy)
      have hsz : s = z := (T.eval_eq_of_reachesPos_leaf _ hsub ((hreach ωz).mpr (by omega))) ▸
        hωz ▸ (isSolution_iff_eq_target hP ωz _).mp (hsol ωz)
      obtain rfl : y = z := hsy.symm.trans hsz; subst hsy; simp [knuthLabelFrom]
  | branch x l r ihl ihr =>
      rcases hP.complete y (by omega) with ⟨ωy, hωy⟩
      rcases hnr p x l r hsub ⟨ωy, (hreach ωy).mpr (by omega)⟩ with
        ⟨⟨ωL, hreachL, hfailL⟩, ⟨ωR, hreachR, hsuccR⟩⟩
      have hbL := (hreach ωL).mp hreachL; have hbR := (hreach ωR).mp hreachR
      have hx_gt : P.target ωL < x := hP.partition_false ωL x hfailL
      have hx_le : x ≤ P.target ωR := hP.partition_true ωR x hsuccR
      have hreachL' : ∀ ω : P.Inst, T.reachesPos (P.experiment ω) (p ++ [false]) = true ↔
          y ≤ P.target ω ∧ P.target ω ≤ x - 1 := fun ω ↦ by
        rw [T.reachesPos_append_singleton _ hsub false, hreach ω,
          hP.experiment_eq_decide ω x, decide_eq_false_iff_not]; omega
      have hreachR' : ∀ ω : P.Inst, T.reachesPos (P.experiment ω) (p ++ [true]) = true ↔
          x ≤ P.target ω ∧ P.target ω ≤ z := fun ω ↦ by
        rw [T.reachesPos_append_singleton _ hsub true, hreach ω,
          hP.experiment_eq_decide ω x, decide_eq_true_eq]; omega
      rcases ihl (p ++ [false]) y (x - 1) (by omega) (by omega)
        (by simpa using T.subtreeAt?_append_child hsub false) hreachL' with ⟨hl_eq, hl_num⟩
      rcases ihr (p ++ [true]) x z (by omega) hzN
        (by simpa using T.subtreeAt?_append_child hsub true) hreachR' with ⟨hr_eq, hr_num⟩
      have hx_eq : x = y + l.shape.numNodes + 1 := by omega
      exact ⟨by
          simp only [FullBinTree.shape_branch, knuthLabelFrom]
          rw [← hx_eq, ← hl_eq, ← hr_eq],
        by simp only [FullBinTree.shape_branch, BinaryTree.numNodes]; omega⟩

/-- Any non-redundant `DecisionTree` solving a normal problem `P` over `[0, N]` equals
`knuthLabel T.shape`, has `N` internal nodes and `N + 1` leaves, traverses `orderedTable N`,
and uses only experiments in `[1, N]`. -/
theorem nonRedundant_eq_knuthLabel {N : ℕ} {P : BinaryDecisionProblem N} (hP : IsNormalProblem P)
    {T : DecisionTree} (hsol : SolvesProblem P T) (hnr : IsNonRedundant P T) :
    T = knuthLabel T.shape ∧ T.numInner = N ∧ T.numLeaves = N + 1 ∧
      T.inorderEntries = orderedTable N ∧ T.ValidExperiments N := by
  rcases nonRedundant_subtree_eq_knuthLabelFrom hP hsol hnr T [] 0 N (Nat.zero_le N) le_rfl
    (T.subtreeAt?_nil) (fun ω ↦ by simp [hP.target_le ω]) with ⟨hTeq, hnum⟩
  have hinner : T.numInner = N := by rw [FullBinTree.numInner_eq_shape]; omega
  have hshape : T.shape.numNodes = N := by omega
  refine ⟨hTeq, hinner, by rw [FullBinTree.numLeaves_eq_numInner_succ, hinner], ?_, ?_⟩
  · conv_lhs => rw [hTeq]
    change (knuthLabel T.shape).inorderEntries = orderedTable N
    rw [knuthLabel_inorderEntries, hshape]
  · rw [hTeq, ← hshape]
    exact knuthLabel_validExperiments T.shape

/-! #### Figure 1: Two Standard Eggs on 10 Floors -/

/-- Figure 1 decision tree solving the 2-egg, 10-floor problem in at most 4 drops. -/
def figEightTwo : DecisionTree :=
  .branch 4
    (.branch 1 (.leaf 0) (.branch 2 (.leaf 1) (.branch 3 (.leaf 2) (.leaf 3))))
    (.branch 7 (.branch 5 (.leaf 4) (.branch 6 (.leaf 5) (.leaf 6)))
      (.branch 9 (.branch 8 (.leaf 7) (.leaf 8)) (.branch 10 (.leaf 9) (.leaf 10))))

theorem figEightTwo_height : figEightTwo.height = 4 := by decide
theorem figEightTwo_numInner : figEightTwo.numInner = 10 := by decide
theorem figEightTwo_numLeaves : figEightTwo.numLeaves = 11 := by decide
theorem figEightTwo_maxLeftBranches : figEightTwo.maxLeftBranches = 2 := by decide
theorem figEightTwo_inorderEntries : figEightTwo.inorderEntries = orderedTable 10 := by decide
theorem figEightTwo_eq_knuthLabel : figEightTwo = knuthLabel figEightTwo.shape := by decide

theorem figEightTwo_solvesProblem {P : BinaryDecisionProblem 10} (hP : IsNormalProblem P) :
    SolvesProblem P figEightTwo ∧ ∀ ω : P.Inst, figEightTwo.dropsUsed (P.experiment ω) ≤ 4 :=
  ⟨figEightTwo_eq_knuthLabel ▸ knuthLabel_solvesProblem figEightTwo.shape figEightTwo_numInner hP,
    fun ω ↦ (figEightTwo.dropsUsed_le_height (P.experiment ω)).trans_eq figEightTwo_height⟩

/-- Joint-hypothesis non-vacuity witness showing that the canonical 10-floor problem and
`figEightTwo` simultaneously satisfy normality, solvability, and non-redundancy. -/
theorem exists_normal_nonRedundant_witness :
    ∃ (P : BinaryDecisionProblem 10) (T : DecisionTree),
      IsNormalProblem P ∧ SolvesProblem P T ∧ IsNonRedundant P T ∧
      T.numInner = 10 ∧ T.height = 4 := by
  let P : BinaryDecisionProblem 10 :=
    { Inst := ULift (canonicalProblem 10).Inst
      experiment := fun ω x ↦ (canonicalProblem 10).experiment ω.down x
      target := fun ω ↦ (canonicalProblem 10).target ω.down }
  have hP : IsNormalProblem P :=
    { target_le := fun ω ↦ (isNormalProblem_canonicalProblem 10).target_le ω.down
      complete := fun s hs ↦
        let ⟨ω, hω⟩ := (isNormalProblem_canonicalProblem 10).complete s hs
        ⟨ULift.up ω, hω⟩
      partition_true := fun ω x h ↦
        (isNormalProblem_canonicalProblem 10).partition_true ω.down x h
      partition_false := fun ω x h ↦
        (isNormalProblem_canonicalProblem 10).partition_false ω.down x h }
  refine ⟨P, figEightTwo, hP, (figEightTwo_solvesProblem hP).1, ?_,
    figEightTwo_numInner, figEightTwo_height⟩
  rw [figEightTwo_eq_knuthLabel]
  exact knuthLabel_isNonRedundant figEightTwo.shape figEightTwo_numInner hP

/-- Truncate a binary tree shape to depth at most `d`, replacing every subtree at depth `≥ d`
with a leaf `.nil`. -/
def truncateShape : ℕ → BinaryTree Unit → BinaryTree Unit
  | 0, _ => .nil
  | _, .nil => .nil
  | d + 1, .node u l r => .node u (truncateShape d l) (truncateShape d r)

@[simp, grind =] theorem truncateShape_zero (S : BinaryTree Unit) :
    truncateShape 0 S = .nil := rfl
@[simp, grind =] theorem truncateShape_nil (d : ℕ) :
    truncateShape d .nil = .nil := by cases d <;> rfl
@[simp, grind =] theorem truncateShape_succ_node (d : ℕ) (u : Unit) (l r : BinaryTree Unit) :
    truncateShape (d + 1) (.node u l r) = .node u (truncateShape d l) (truncateShape d r) := rfl

theorem truncateShape_height_le (d : ℕ) (S : BinaryTree Unit) :
    (truncateShape d S).height ≤ d := by
  induction d generalizing S with
  | zero => simp [BinaryTree.height]
  | succ d ih =>
      cases S with
      | nil => simp [BinaryTree.height]
      | node u l r =>
          simp only [truncateShape_succ_node, BinaryTree.height]
          have hl := ih l
          have hr := ih r
          omega

/-- Removing the depth-4 nodes of `figEightTwo` leaves a depth-3 tree shape with 7 leaves and
6 internal nodes (corresponding to a 6-story building). -/
theorem figEightTwo_truncateShape_three :
    (truncateShape 3 figEightTwo.shape).numLeaves = 7 ∧
      (truncateShape 3 figEightTwo.shape).numNodes = 6 := by
  decide

end Papers.arxiv_2208_09576
