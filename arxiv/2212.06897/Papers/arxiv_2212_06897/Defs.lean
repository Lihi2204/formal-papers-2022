module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr Kostochka, Ruth Luo, Grace
   McCourt, "On a property of $2$-connected graphs and Dirac's Theorem", arXiv:2212.06897 (v2),
   https://arxiv.org/abs/2212.06897. Original paper copyright (c) 2022-2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.AlignedPaths
public import PaperLib.Combinatorics.SimpleGraph.LollipopCycles
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Shared Definitions and Graph Constructions for `arxiv-2212.06897`

This module re-exports the paper-independent aligned-path and lollipop definitions from
`PaperLib` into `Papers.arxiv_2212_06897` and defines the finite graphs and spanning paths
used in the sharpness and counterexample constructions of Kostochka, Luo, and McCourt
(`arXiv:2212.06897v2`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_06897.IsAlignedWith`, `Papers.arxiv_2212_06897.AreInternallyDisjoint`:
  walk alignment and internal disjointness predicates recalled from `SimpleGraph.Walk`.
* `Papers.arxiv_2212_06897.IsLollipop`, `Papers.arxiv_2212_06897.Lollipop`,
  `Papers.arxiv_2212_06897.Lollipop.BetterThan`: unrooted and rooted lollipop subgraphs and
  their strict lexicographic preorder recalled from `SimpleGraph`.
* `Papers.arxiv_2212_06897.kostochkaThreeConnGraph`,
  `Papers.arxiv_2212_06897.kostochkaSpinePath`: the `8`-vertex `3`-connected graph formed from
  two `K₄` cliques joined by a `3`-edge matching, together with its spanning `0`–`7` path.
* `Papers.arxiv_2212_06897.cycleSpanningPath`: the canonical spanning path `0 → 1 → ⋯ → n - 1`
  in `SimpleGraph.cycleGraph n`.
* `Papers.arxiv_2212_06897.bowtieFiveGraph`: the `5`-vertex bowtie graph formed by two
  triangles sharing cut-vertex `0`.
-/

public section

namespace Papers.arxiv_2212_06897

open SimpleGraph
open scoped List

/-! ### Shared walk alignment and lollipop recalls -/

/-- Walk alignment predicate recalled from `SimpleGraph.Walk.IsAlignedWith`. -/
abbrev IsAlignedWith := @SimpleGraph.Walk.IsAlignedWith

/-- Definitional characterization of `IsAlignedWith`. -/
theorem isAlignedWith_def {V : Type*} {G : SimpleGraph V} {x y z : V}
    {P' : G.Walk x z} {P : G.Walk x y} :
    IsAlignedWith P' P ↔ ∀ ⦃u v : V⦄, u ∈ P'.support → v ∈ P'.support →
      [u, v] <+ P.support → [u, v] <+ P'.support :=
  SimpleGraph.Walk.isAlignedWith_def

/-- On paths, alignment is equivalent to preservation of `List.idxOf` order on common vertices. -/
theorem isAlignedWith_iff_idxOf {V : Type*} [DecidableEq V] {G : SimpleGraph V} {x y z : V}
    {P' : G.Walk x z} {P : G.Walk x y} (hP : P.IsPath) (hP' : P'.IsPath) :
    IsAlignedWith P' P ↔ ∀ ⦃u v : V⦄, u ∈ P.support → u ∈ P'.support → v ∈ P.support →
      v ∈ P'.support → P.support.idxOf u < P.support.idxOf v →
        P'.support.idxOf u < P'.support.idxOf v :=
  hP.isAlignedWith_iff_idxOf hP'

/-- Internal disjointness of walks recalled from `SimpleGraph.Walk.AreInternallyDisjoint`. -/
abbrev AreInternallyDisjoint := @SimpleGraph.Walk.AreInternallyDisjoint

/-- Definitional characterization of `AreInternallyDisjoint`. -/
theorem areInternallyDisjoint_def {V : Type*} {G : SimpleGraph V} {u₁ v₁ u₂ v₂ : V}
    {p : G.Walk u₁ v₁} {q : G.Walk u₂ v₂} :
    AreInternallyDisjoint p q ↔ p.edges.Disjoint q.edges ∧
      ∀ ⦃w : V⦄, w ∈ p.support → w ∈ q.support → (w = u₁ ∨ w = v₁) ∧ (w = u₂ ∨ w = v₂) :=
  SimpleGraph.Walk.areInternallyDisjoint_def

/-- Two walks from a common origin `x` to distinct endpoints `z ≠ y` are internally disjoint if and
only if `x` is their sole common vertex. -/
theorem areInternallyDisjoint_of_ne_iff {V : Type*} {G : SimpleGraph V} {x y z : V}
    {p : G.Walk x z} {q : G.Walk x y} (hzy : z ≠ y) :
    AreInternallyDisjoint p q ↔ ∀ ⦃w : V⦄, w ∈ p.support → w ∈ q.support → w = x :=
  SimpleGraph.Walk.areInternallyDisjoint_of_ne_iff hzy

/-- Two paths between distinct vertices `x ≠ y` are internally disjoint in the edge-and-vertex
sense if and only if they are distinct and share no internal vertex. -/
theorem areInternallyDisjoint_iff {V : Type*} {G : SimpleGraph V} {x y : V}
    {p q : G.Walk x y} (hp : p.IsPath) (hq : q.IsPath) (hxy : x ≠ y) :
    AreInternallyDisjoint p q ↔ p ≠ q ∧ p.InternallyDisjoint q :=
  hp.areInternallyDisjoint_iff hq hxy

/-- Unrooted lollipop predicate recalled from `SimpleGraph.Walk.IsLollipop`. -/
abbrev IsLollipop := @SimpleGraph.Walk.IsLollipop

/-- Definitional characterization of `IsLollipop`. -/
theorem isLollipop_def {V : Type*} {G : SimpleGraph V} {u v w : V}
    {C : G.Walk u u} {P : G.Walk v w} :
    IsLollipop C P ↔ C.IsCycle ∧ P.IsPath ∧
      ((v ∈ C.support ∧ ∀ ⦃x : V⦄, x ∈ C.support → x ∈ P.support → x = v) ∨
        (w ∈ C.support ∧ ∀ ⦃x : V⦄, x ∈ C.support → x ∈ P.support → x = w)) :=
  SimpleGraph.Walk.isLollipop_def

/-- Bundled rooted lollipop subgraph recalled from `SimpleGraph.Lollipop`. -/
abbrev Lollipop := @SimpleGraph.Lollipop

/-- Strict lexicographic preorder on bundled lollipops recalled from
`SimpleGraph.Lollipop.BetterThan`. -/
abbrev Lollipop.BetterThan := @SimpleGraph.Lollipop.BetterThan

/-- Definitional characterization of `Lollipop.BetterThan`. -/
theorem Lollipop.betterThan_def {V : Type*} {G : SimpleGraph V} {L L' : Lollipop G} :
    Lollipop.BetterThan L L' ↔ L'.cycle.length < L.cycle.length ∨
      (L.cycle.length = L'.cycle.length ∧ L'.stem.support.length < L.stem.support.length) :=
  SimpleGraph.Lollipop.betterThan_def

/-- Lexicographic lollipop comparison expressed via vertex cardinalities of cycle and stem. -/
theorem Lollipop.betterThan_iff_ncard {V : Type*} {G : SimpleGraph V} {L L' : Lollipop G} :
    Lollipop.BetterThan L L' ↔
      {x : V | x ∈ L'.cycle.support}.ncard < {x : V | x ∈ L.cycle.support}.ncard ∨
        ({x : V | x ∈ L.cycle.support}.ncard = {x : V | x ∈ L'.cycle.support}.ncard ∧
          {x : V | x ∈ L'.stem.support}.ncard < {x : V | x ∈ L.stem.support}.ncard) :=
  SimpleGraph.Lollipop.betterThan_iff_ncard

/-! ### Finite graph constructions -/

/-- The `8`-vertex `3`-connected graph formed from two `K₄` cliques `{0, 1, 4, 5}` and
`{2, 3, 6, 7}` joined by the matching `{1, 2}`, `{3, 4}`, `{5, 6}`. -/
def kostochkaThreeConnGraph : SimpleGraph (Fin 8) where
  Adj u v := u ≠ v ∧
    ((u ∈ ({0, 1, 4, 5} : Finset (Fin 8)) ∧ v ∈ ({0, 1, 4, 5} : Finset (Fin 8))) ∨
     (u ∈ ({2, 3, 6, 7} : Finset (Fin 8)) ∧ v ∈ ({2, 3, 6, 7} : Finset (Fin 8))) ∨
     (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
     (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
     (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 5))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨hv, hu⟩
    · exact .inr (.inl ⟨hv, hu⟩)
    all_goals simp⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `kostochkaThreeConnGraph`. -/
@[simp, grind =] theorem kostochkaThreeConnGraph_adj (u v : Fin 8) :
    kostochkaThreeConnGraph.Adj u v ↔ u ≠ v ∧
      ((u ∈ ({0, 1, 4, 5} : Finset (Fin 8)) ∧ v ∈ ({0, 1, 4, 5} : Finset (Fin 8))) ∨
       (u ∈ ({2, 3, 6, 7} : Finset (Fin 8)) ∧ v ∈ ({2, 3, 6, 7} : Finset (Fin 8))) ∨
       (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
       (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
       (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 5)) := Iff.rfl

/-- Decidability of adjacency in `kostochkaThreeConnGraph`. -/
instance instDecidableRelKostochkaThreeConnGraphAdj :
    DecidableRel kostochkaThreeConnGraph.Adj := fun u v ↦
  decidable_of_iff _ (kostochkaThreeConnGraph_adj u v).symm

/-- The spanning `0`–`7` path `[0, 1, 2, 3, 4, 5, 6, 7]` in `kostochkaThreeConnGraph`. -/
def kostochkaSpinePath : kostochkaThreeConnGraph.Walk 0 7 :=
  Walk.cons (by decide : kostochkaThreeConnGraph.Adj 0 1) <|
    Walk.cons (by decide : kostochkaThreeConnGraph.Adj 1 2) <|
      Walk.cons (by decide : kostochkaThreeConnGraph.Adj 2 3) <|
        Walk.cons (by decide : kostochkaThreeConnGraph.Adj 3 4) <|
          Walk.cons (by decide : kostochkaThreeConnGraph.Adj 4 5) <|
            Walk.cons (by decide : kostochkaThreeConnGraph.Adj 5 6) <|
              Walk.cons (by decide : kostochkaThreeConnGraph.Adj 6 7) .nil

/-- Definitional unfolding of `kostochkaSpinePath`. -/
theorem kostochkaSpinePath_def :
    kostochkaSpinePath =
      Walk.cons (by decide : kostochkaThreeConnGraph.Adj 0 1)
        (Walk.cons (by decide : kostochkaThreeConnGraph.Adj 1 2)
          (Walk.cons (by decide : kostochkaThreeConnGraph.Adj 2 3)
            (Walk.cons (by decide : kostochkaThreeConnGraph.Adj 3 4)
              (Walk.cons (by decide : kostochkaThreeConnGraph.Adj 4 5)
                (Walk.cons (by decide : kostochkaThreeConnGraph.Adj 5 6)
                  (Walk.cons (by decide : kostochkaThreeConnGraph.Adj 6 7) .nil)))))) := by
  unfold kostochkaSpinePath
  rfl

/-- Vertex support of `kostochkaSpinePath`. -/
@[simp] theorem support_kostochkaSpinePath :
    kostochkaSpinePath.support = [0, 1, 2, 3, 4, 5, 6, 7] := by
  unfold kostochkaSpinePath
  rfl

/-- The spanning walk `kostochkaSpinePath` is a simple path. -/
theorem kostochkaSpinePath_isPath : kostochkaSpinePath.IsPath := by
  rw [Walk.isPath_def, support_kostochkaSpinePath]
  decide

private lemma cycleGraph_adj_succ {n m : ℕ} (hm : m + 1 < n) :
    (cycleGraph n).Adj ⟨m + 1, hm⟩ ⟨m, Nat.lt_of_succ_lt hm⟩ := by
  rw [cycleGraph_adj']
  left
  rw [Fin.sub_val_of_le (Fin.le_def.mpr (Nat.le_succ m))]
  simp

private def cycleDown (n : ℕ) :
    ∀ m : ℕ, (hm : m < n) → (cycleGraph n).Walk ⟨m, hm⟩ ⟨0, Nat.zero_lt_of_lt hm⟩
  | 0, _ => Walk.nil
  | m + 1, hm => Walk.cons (cycleGraph_adj_succ hm) (cycleDown n m (Nat.lt_of_succ_lt hm))

private lemma map_val_support_reverse_cycleDown (n m : ℕ) (hm : m < n) :
    (cycleDown n m hm).support.reverse.map Fin.val = List.range (m + 1) := by
  induction m with
  | zero => simp [cycleDown]
  | succ m ih => simp [cycleDown, List.range_succ, ih (Nat.lt_of_succ_lt hm)]

/-- The canonical spanning path `0 → 1 → ⋯ → n - 1` in `cycleGraph n` for `1 ≤ n`. -/
def cycleSpanningPath (n : ℕ) (hn : 1 ≤ n) :
    (cycleGraph n).Walk ⟨0, hn⟩ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
  (cycleDown n (n - 1) (Nat.sub_lt hn Nat.one_pos)).reverse

/-- Vertex support of `cycleSpanningPath`. -/
@[simp] theorem support_cycleSpanningPath (n : ℕ) (hn : 1 ≤ n) :
    (cycleSpanningPath n hn).support = List.finRange n := by
  apply List.map_injective_iff.mpr Fin.val_injective
  have hlen : n - 1 + 1 = n := Nat.sub_add_cancel hn
  simpa [cycleSpanningPath, Walk.support_reverse, hlen] using
    map_val_support_reverse_cycleDown n (n - 1) (Nat.sub_lt hn Nat.one_pos)

/-- The canonical spanning walk `cycleSpanningPath n hn` is a simple path. -/
theorem cycleSpanningPath_isPath (n : ℕ) (hn : 1 ≤ n) : (cycleSpanningPath n hn).IsPath := by
  rw [Walk.isPath_def, support_cycleSpanningPath]
  exact List.nodup_finRange n

/-- The `5`-vertex bowtie graph on `Fin 5`, formed by two triangles `{0, 1, 2}` and `{0, 3, 4}`
sharing the single cut-vertex `0`. -/
def bowtieFiveGraph : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧
    ((u ∈ ({0, 1, 2} : Finset (Fin 5)) ∧ v ∈ ({0, 1, 2} : Finset (Fin 5))) ∨
     (u ∈ ({0, 3, 4} : Finset (Fin 5)) ∧ v ∈ ({0, 3, 4} : Finset (Fin 5))))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.imp And.symm And.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `bowtieFiveGraph`. -/
@[simp, grind =] theorem bowtieFiveGraph_adj (u v : Fin 5) :
    bowtieFiveGraph.Adj u v ↔ u ≠ v ∧
      ((u ∈ ({0, 1, 2} : Finset (Fin 5)) ∧ v ∈ ({0, 1, 2} : Finset (Fin 5))) ∨
       (u ∈ ({0, 3, 4} : Finset (Fin 5)) ∧ v ∈ ({0, 3, 4} : Finset (Fin 5)))) := Iff.rfl

/-- Decidability of adjacency in `bowtieFiveGraph`. -/
instance instDecidableRelBowtieFiveGraphAdj : DecidableRel bowtieFiveGraph.Adj := fun u v ↦
  decidable_of_iff _ (bowtieFiveGraph_adj u v).symm

end Papers.arxiv_2212_06897
