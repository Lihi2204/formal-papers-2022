module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bing Yao, Mingjun Zhang, Sihua Yang,
   Guoxing Wang, "New Techniques Based On Odd-Edge Total Colorings In Topological Cryptosystem",
   arXiv:2205.02477, https://arxiv.org/abs/2205.02477. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02477.Defs
public import Papers.arxiv_2205_02477.Examples

import Mathlib.Tactic.FinCases

/-!
# Total-Coloring Classifications (`TCL-1`–`TCL-33`), Strongly Total Witnesses, and `Remark 1`

Formalization of Definition 7's 33 $W$-type total colorings `TCL-1` through `TCL-33` (`L445–481`),
concrete even-order perfect-matching inhabitants for all five `IsStrongly*` predicates of
Definitions 5 and 10 (`pathGraph 2` and `pathGraph 4`), and `Remark 1` (`L743–745`,
`IsMTupleOddEdgeWMagic.take`) from `arXiv:2205.02477`.

## Main declarations

* **33 $W$-type total colorings (`TCL-1`–`TCL-33`, `L445–481`)**: `SatisfiesTotalConditions`,
  `IsTCL1` through `IsTCL33` (including the tree-double-use clause in `IsTCL13`), plus the
  concrete witness `path6Tcl6Counter_isTCL6`.
* **Perfect-matching strongly total witnesses (`Defs 5 & 10`)**:
  `path2_all_stronglyGraceful_witnesses`, `path2_isStronglyTotalLabeling_both`,
  `path4_isSetOrderedStronglyGracefulLabeling`, and `not_isStronglyGracefulLabeling_path3`.
* **`Remark 1` & Definition 13 (`L735–745`)**: `IsMTupleOddEdgeWMagic.take` (`n ≤ m`, `0 < n`),
  and concrete inhabitant `example_twoTupleOddEdgeWMagic`.

## Source correspondence

* Definition 7 (`defn:new-graceful-strongly-colorings`, `L445–481`, `TCL-1`–`TCL-33`).
* Definition 5 (`L389–404`) and Definition 10 (`L595–623`).
* Definition 13 & Remark 1 (`defn:111111` & `rem:333333`, `L735–745`).
-/

@[expose] public section

namespace Papers.arxiv_2205_02477

open SimpleGraph

/-! ### 1. The 33 $W$-Type Total Colorings `TCL-1` through `TCL-33` (`Definition 7`, `L445–481`) -/

section TCLConditions

variable {V : Type*}

/-- Conjunction of a list of Definition 7 constraint conditions on `G` and `f : TotalColoring G`.
-/
def SatisfiesTotalConditions (G : SimpleGraph V) (f : TotalColoring G)
    (conds : List (TotalColoringCondition V)) : Prop :=
  ∀ c ∈ conds, SatisfiesTotalCondition G f c

lemma satisfiesTotalConditions_def (G : SimpleGraph V) (f : TotalColoring G)
    (conds : List (TotalColoringCondition V)) :
    SatisfiesTotalConditions G f conds ↔ ∀ c ∈ conds, SatisfiesTotalCondition G f c :=
  Iff.rfl

/-- `TCL-1`: edge-gracefully total coloring (`(1*)`, `(2*)`, `(5*)`). -/
def IsTCL1 (G : SimpleGraph V) (f : TotalColoring G) : Prop :=
  SatisfiesTotalConditions G f [.properVertexLt, .properEdgeInjective, .edgeRangeGraceful]

/-- `TCL-2`: set-ordered edge-gracefully total coloring (`(1*)`, `(2*)`, `(5*)`, `(20*)`). -/
def IsTCL2 (G : SimpleGraph V) (X Y : Set V) (f : TotalColoring G) : Prop :=
  SatisfiesTotalConditions G f
    [.properVertexLt, .properEdgeInjective, .edgeRangeGraceful, .setOrdered X Y]

/-- `TCL-3`: edge-odd-gracefully total coloring (`(1*)`, `(4*)`, `(7*)`). -/
def IsTCL3 (G : SimpleGraph V) (f : TotalColoring G) : Prop :=
  SatisfiesTotalConditions G f [.properVertexLt, .vertexOddRange, .edgeRangeOddGraceful]

/-- `TCL-4`: set-ordered edge-odd-gracefully total coloring (`(1*)`, `(4*)`, `(7*)`, `(20*)`). -/
def IsTCL4 (G : SimpleGraph V) (X Y : Set V) (f : TotalColoring G) : Prop :=
  SatisfiesTotalConditions G f
    [.properVertexLt, .vertexOddRange, .edgeRangeOddGraceful, .setOrdered X Y]

/-- `TCL-5`: gracefully total coloring (`(1*)`, `(3*)`, `(5*)`, `(10*)`). -/
def IsTCL5 (G : SimpleGraph V) (M : ℕ) (f : TotalColoring G) : Prop :=
  SatisfiesTotalConditions G f
    [.properVertexLt, .vertexRangeIcc M, .edgeRangeGraceful, .eqEdgeGraceful]

/-- `TCL-6`: set-ordered gracefully total coloring (`(1*)`, `(3*)`, `(5*)`, `(10*)`, `(20*)`). -/
def IsTCL6 (G : SimpleGraph V) (X Y : Set V) (M : ℕ) (f : TotalColoring G) : Prop :=
  SatisfiesTotalConditions G f
    [.properVertexLt, .vertexRangeIcc M, .edgeRangeGraceful, .eqEdgeGraceful, .setOrdered X Y]

/-- `TCL-7`: odd-gracefully total coloring (`(1*)`, `(4*)`, `(7*)`, `(10*)`). -/
def IsTCL7 (G : SimpleGraph V) (f : TotalColoring G) : Prop :=
  SatisfiesTotalConditions G f
    [.properVertexLt, .vertexOddRange, .edgeRangeOddGraceful, .eqEdgeGraceful]

/-- `TCL-8`: set-ordered odd-gracefully total coloring (`(1*)`, `(4*)`, `(7*)`, `(10*)`, `(20*)`).
-/
def IsTCL8 (G : SimpleGraph V) (X Y : Set V) (f : TotalColoring G) : Prop :=
  SatisfiesTotalConditions G f
    [.properVertexLt, .vertexOddRange, .edgeRangeOddGraceful, .eqEdgeGraceful,
      .setOrdered X Y]

/-- `TCL-9`: felicitous total coloring (`(3*)`, `(13*)`, `(6*)`). -/
def IsTCL9 (G : SimpleGraph V) (M : ℕ) (f : TotalColoring G) : Prop :=
  SatisfiesTotalConditions G f [.vertexRangeIcc M, .eqEdgeModuloQ, .edgeRangeModuloZero]

/-- `TCL-10`: set-ordered felicitous total coloring (`(3*)`, `(13*)`, `(6*)`, `(20*)`). -/
def IsTCL10 (G : SimpleGraph V) (X Y : Set V) (M : ℕ) (f : TotalColoring G) : Prop :=
  SatisfiesTotalConditions G f
    [.vertexRangeIcc M, .eqEdgeModuloQ, .edgeRangeModuloZero, .setOrdered X Y]

/-- `TCL-11`: odd-elegant total coloring (`(4*)`, `(14*)`, `(7*)`). -/
def IsTCL11 (G : SimpleGraph V) (f : TotalColoring G) : Prop :=
  SatisfiesTotalConditions G f [.vertexOddRange, .eqEdgeModuloTwoQ, .edgeRangeOddGraceful]

/-- `TCL-12`: set-ordered odd-elegant total coloring (`(4*)`, `(14*)`, `(7*)`, `(20*)`). -/
def IsTCL12 (G : SimpleGraph V) (X Y : Set V) (f : TotalColoring G) : Prop :=
  SatisfiesTotalConditions G f
    [.vertexOddRange, .eqEdgeModuloTwoQ, .edgeRangeOddGraceful, .setOrdered X Y]

/-- `TCL-13`: harmonious total coloring (`(3*)`, `(13*)`, `(6*)`, and on trees an optional single
vertex-label repetition on two vertices sharing an edge color `L460`). -/
def IsTCL13 (G : SimpleGraph V) (M : ℕ) (f : TotalColoring G) : Prop :=
  SatisfiesTotalConditions G f [.vertexRangeIcc M, .eqEdgeModuloQ, .edgeRangeModuloZero] ∧
    (G.IsTree → Function.Injective f.vertex ∨
      ∃ c ∈ Set.range f.edge, ∃ u v : V, u ≠ v ∧ f.vertex u = c ∧ f.vertex v = c ∧
        ∀ x y : V, f.vertex x = f.vertex y → x ≠ y →
          (x = u ∧ y = v) ∨ (x = v ∧ y = u))

/-- `TCL-14`: set-ordered harmonious total coloring (`(3*)`, `(13*)`, `(6*)`, `(20*)`). -/
def IsTCL14 (G : SimpleGraph V) (X Y : Set V) (M : ℕ) (f : TotalColoring G) : Prop :=
  SatisfiesTotalConditions G f
    [.vertexRangeIcc M, .eqEdgeModuloQ, .edgeRangeModuloZero, .setOrdered X Y]

/-- `TCL-15`: strongly harmonious total coloring (`(3*)`, `(13*)`, `(6*)`, `(19*)`). -/
def IsTCL15 (G : SimpleGraph V) (M : ℕ) (f : TotalColoring G) : Prop :=
  SatisfiesTotalConditions G f
    [.vertexRangeIcc M, .eqEdgeModuloQ, .edgeRangeModuloZero, .moduloOrdered]

/-- `TCL-16`: properly even harmonious total coloring (`(4*)`, `(8*)`, `(14*)`). -/
def IsTCL16 (G : SimpleGraph V) (f : TotalColoring G) : Prop :=
  SatisfiesTotalConditions G f [.vertexOddRange, .edgeRangeEven, .eqEdgeModuloTwoQ]

/-- `TCL-17`: `c`-harmonious total coloring (`(3*)`, `(11*)`, `(9*)`). -/
def IsTCL17 (G : SimpleGraph V) (M c : ℕ) (f : TotalColoring G) : Prop :=
  SatisfiesTotalConditions G f [.vertexRangeIcc M, .eqEdgeFelicitous, .edgeRangeSequential c]

/-- `TCL-18`: even sequential harmonious total coloring (`(4*)`, `(12*)`, `(8*)`). -/
def IsTCL18 (G : SimpleGraph V) (f : TotalColoring G) : Prop :=
  SatisfiesTotalConditions G f [.vertexOddRange, .eqEdgeEvenOdd, .edgeRangeEven]

/-- `TCL-19`: pan-harmonious total coloring (`(2*)`, `(11*)`). -/
def IsTCL19 (G : SimpleGraph V) (f : TotalColoring G) : Prop :=
  SatisfiesTotalConditions G f [.properEdgeInjective, .eqEdgeFelicitous]

/-- `TCL-20`: edge-magic total coloring (`(18*)`). -/
def IsTCL20 (G : SimpleGraph V) (k : ℕ) (f : TotalColoring G) : Prop :=
  SatisfiesTotalConditions G f [.eqEdgeMagic k]

/-- `TCL-21`: set-ordered edge-magic total coloring (`(18*)`, `(20*)`). -/
def IsTCL21 (G : SimpleGraph V) (X Y : Set V) (k : ℕ) (f : TotalColoring G) : Prop :=
  SatisfiesTotalConditions G f [.eqEdgeMagic k, .setOrdered X Y]

/-- `TCL-22`: gracefully edge-magic total coloring (`(5*)`, `(18*)`). -/
def IsTCL22 (G : SimpleGraph V) (k : ℕ) (f : TotalColoring G) : Prop :=
  SatisfiesTotalConditions G f [.edgeRangeGraceful, .eqEdgeMagic k]

/-- `TCL-23`: set-ordered graceful edge-magic total coloring (`(5*)`, `(18*)`, `(20*)`). -/
def IsTCL23 (G : SimpleGraph V) (X Y : Set V) (k : ℕ) (f : TotalColoring G) : Prop :=
  SatisfiesTotalConditions G f [.edgeRangeGraceful, .eqEdgeMagic k, .setOrdered X Y]

/-- `TCL-24`: edge-difference total coloring (`(15*)`). -/
def IsTCL24 (G : SimpleGraph V) (k : ℕ) (f : TotalColoring G) : Prop :=
  SatisfiesTotalConditions G f [.eqEdgeDifference k]

/-- `TCL-25`: set-ordered edge-difference total coloring (`(15*)`, `(20*)`). -/
def IsTCL25 (G : SimpleGraph V) (X Y : Set V) (k : ℕ) (f : TotalColoring G) : Prop :=
  SatisfiesTotalConditions G f [.eqEdgeDifference k, .setOrdered X Y]

/-- `TCL-26`: graceful edge-difference total coloring (`(5*)`, `(15*)`). -/
def IsTCL26 (G : SimpleGraph V) (k : ℕ) (f : TotalColoring G) : Prop :=
  SatisfiesTotalConditions G f [.edgeRangeGraceful, .eqEdgeDifference k]

/-- `TCL-27`: set-ordered graceful edge-difference total coloring (`(5*)`, `(15*)`, `(20*)`). -/
def IsTCL27 (G : SimpleGraph V) (X Y : Set V) (k : ℕ) (f : TotalColoring G) : Prop :=
  SatisfiesTotalConditions G f [.edgeRangeGraceful, .eqEdgeDifference k, .setOrdered X Y]

/-- `TCL-28`: felicitous-difference total coloring (`(1*)`, `(2*)`, `(17*)`). -/
def IsTCL28 (G : SimpleGraph V) (k : ℕ) (f : TotalColoring G) : Prop :=
  SatisfiesTotalConditions G f
    [.properVertexLt, .properEdgeInjective, .eqFelicitousDifference k]

/-- `TCL-29`: set-ordered felicitous-difference total coloring (`(1*)`, `(2*)`, `(17*)`, `(20*)`).
-/
def IsTCL29 (G : SimpleGraph V) (X Y : Set V) (k : ℕ) (f : TotalColoring G) : Prop :=
  SatisfiesTotalConditions G f
    [.properVertexLt, .properEdgeInjective, .eqFelicitousDifference k, .setOrdered X Y]

/-- `TCL-30`: graceful-difference total coloring (`(16*)`). -/
def IsTCL30 (G : SimpleGraph V) (k : ℕ) (f : TotalColoring G) : Prop :=
  SatisfiesTotalConditions G f [.eqGracefulDifference k]

/-- `TCL-31`: set-ordered graceful-difference total coloring (`(16*)`, `(20*)`). -/
def IsTCL31 (G : SimpleGraph V) (X Y : Set V) (k : ℕ) (f : TotalColoring G) : Prop :=
  SatisfiesTotalConditions G f [.eqGracefulDifference k, .setOrdered X Y]

/-- `TCL-32`: edge-graceful graceful-difference total coloring (`(5*)`, `(16*)`). -/
def IsTCL32 (G : SimpleGraph V) (k : ℕ) (f : TotalColoring G) : Prop :=
  SatisfiesTotalConditions G f [.edgeRangeGraceful, .eqGracefulDifference k]

/-- `TCL-33`: set-ordered edge-graceful graceful-difference total coloring
(`(5*)`, `(16*)`, `(20*)`). -/
def IsTCL33 (G : SimpleGraph V) (X Y : Set V) (k : ℕ) (f : TotalColoring G) : Prop :=
  SatisfiesTotalConditions G f [.edgeRangeGraceful, .eqGracefulDifference k, .setOrdered X Y]

/-- Concrete inhabitant of `IsTCL6` on `pathGraph 6` with `M = 7` (`path6Tcl6Counter`). -/
theorem path6Tcl6Counter_isTCL6 :
    IsTCL6 (pathGraph 6) {0, 2, 4} {1, 3, 5} 7
      (TotalColoring.ofVertex (pathGraph 6) ![1, 6, 3, 7, 5, 6]) := by
  let X : Set (Fin 6) := {0, 2, 4}
  let Y : Set (Fin 6) := {1, 3, 5}
  let f : TotalColoring (pathGraph 6) :=
    TotalColoring.ofVertex (pathGraph 6) ![1, 6, 3, 7, 5, 6]
  have hq : (pathGraph 6).edgeSet.ncard = 5 := by
    rw [edgeSet_ncard_eq_card_edgeFinset]
    simpa using (isTree_pathGraph.mpr (by decide : (6 : ℕ) ≠ 0)).card_edgeFinset
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · rw [satisfiesTotalCondition_properVertexLt]
    intro hinj
    have h15 : (1 : Fin 6) = 5 := hinj rfl
    simp at h15
  · rw [satisfiesTotalCondition_vertexRangeIcc]
    exact ⟨fun v ↦ by fin_cases v <;> decide, ⟨0, rfl⟩⟩
  · rw [satisfiesTotalCondition_edgeRangeGraceful, hq]
    ext n
    simp only [Set.mem_Icc]
    constructor
    · rintro ⟨⟨e, he⟩, rfl⟩
      induction e using Sym2.inductionOn with | _ u v =>
      have hadj : (pathGraph 6).Adj u v := by simpa using he
      change f.edgeVal u v hadj ∈ Set.Icc 1 5
      rw [TotalColoring.ofVertex_edgeVal, pathGraph_adj] at *
      fin_cases u <;> fin_cases v <;> first | exact absurd hadj (by decide) | decide
    · rintro ⟨h1, h5⟩
      interval_cases n
      · exact ⟨⟨s(4, 5), by decide⟩, by change f.edgeVal 4 5 (by decide) = 1; simp [f]⟩
      · exact ⟨⟨s(3, 4), by decide⟩, by change f.edgeVal 3 4 (by decide) = 2; simp [f]⟩
      · exact ⟨⟨s(1, 2), by decide⟩, by change f.edgeVal 1 2 (by decide) = 3; simp [f]⟩
      · exact ⟨⟨s(2, 3), by decide⟩, by change f.edgeVal 2 3 (by decide) = 4; simp [f]⟩
      · exact ⟨⟨s(0, 1), by decide⟩, by change f.edgeVal 0 1 (by decide) = 5; simp [f]⟩
  · rw [satisfiesTotalCondition_eqEdgeGraceful]
    intro u v h
    rfl
  · rw [satisfiesTotalCondition_setOrdered]
    refine ⟨⟨⟨Set.disjoint_left.mpr ?_, fun u v huv ↦ ?_⟩, ?_⟩, ?_⟩
    · intro x hx hy
      change x ∈ X at hx; change x ∈ Y at hy
      fin_cases x <;> simp_all [X, Y]
    · rw [pathGraph_adj] at huv
      fin_cases u <;> fin_cases v <;>
        first | exact absurd huv (by decide) | (left; decide) | (right; decide)
    · ext v
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      fin_cases v <;> dsimp only [X, Y] <;> decide
    · intro x hx y hy
      change x ∈ X at hx; change y ∈ Y at hy
      simp only [X, Y, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide

end TCLConditions

/-! ### 2. Concrete Even-Order Witnesses for All Five `IsStrongly*` Predicates -/

section StronglyTotalWitnesses

private lemma path2_isBipartitePartition :
    IsBipartitePartition (pathGraph 2) path2X path2Y where
  bipartite :=
    { disjoint := Set.disjoint_left.mpr fun x hx hy ↦ by
        simp only [mem_path2X_iff, mem_path2Y_iff] at hx hy; omega
      mem_of_adj := fun u v huv ↦ by
        rw [pathGraph_adj] at huv
        fin_cases u <;> fin_cases v <;> simp_all [mem_path2X_iff, mem_path2Y_iff] }
  union_univ := by ext v; fin_cases v <;> simp

private lemma top_isPerfectMatching_path2 : (⊤ : (pathGraph 2).Subgraph).IsPerfectMatching :=
  ⟨fun v _ ↦ by
    fin_cases v
    · exact ⟨1, by simp [pathGraph_adj], fun w hw ↦ by fin_cases w <;> simp_all [pathGraph_adj]⟩
    · exact ⟨0, by simp [pathGraph_adj], fun w hw ↦ by fin_cases w <;> simp_all [pathGraph_adj]⟩,
   fun _ ↦ trivial⟩

private lemma path2_ncard_edgeSet : (pathGraph 2).edgeSet.ncard = 1 := by
  rw [edgeSet_ncard_eq_card_edgeFinset]
  simpa using (isTree_pathGraph.mpr (by decide : (2 : ℕ) ≠ 0)).card_edgeFinset

/-- Concrete even-order witness (`pathGraph 2`): `Fin.val` satisfies all four strongly
graceful / odd-graceful labeling predicates (`IsStronglyGracefulLabeling`,
`IsSetOrderedStronglyGracefulLabeling`, `IsStronglyOddGracefulLabeling`,
`IsSetOrderedStronglyOddGracefulLabeling`). -/
theorem path2_all_stronglyGraceful_witnesses :
    IsStronglyGracefulLabeling (pathGraph 2) Fin.val ∧
    IsSetOrderedStronglyGracefulLabeling (pathGraph 2) path2X path2Y Fin.val ∧
    IsStronglyOddGracefulLabeling (pathGraph 2) Fin.val ∧
    IsSetOrderedStronglyOddGracefulLabeling (pathGraph 2) path2X path2Y Fin.val := by
  have hTree : (pathGraph 2).IsTree := isTree_pathGraph.mpr (by decide)
  have hOdd := pathGraph_two_setOrderedOddGracefulLabeling
  have hGraceful : IsGracefulLabeling (pathGraph 2) Fin.val := by
    refine ⟨Fin.val_injective, fun v ↦ by rw [path2_ncard_edgeSet]; omega, ⟨0, rfl⟩, ?_⟩
    rw [path2_ncard_edgeSet]
    ext n; simp only [Set.mem_Icc]
    constructor
    · rintro ⟨⟨e, he⟩, rfl⟩; induction e using Sym2.inductionOn with | _ u v =>
      have hadj : (pathGraph 2).Adj u v := he
      change (edgeDiffLabeling (pathGraph 2) Fin.val).get u v hadj ∈ Set.Icc 1 1
      rw [edgeDiffLabeling_get]
      rw [pathGraph_adj] at hadj
      fin_cases u <;> fin_cases v <;> first | exact absurd hadj (by decide) | decide
    · rintro ⟨h1, h2⟩; obtain rfl : n = 1 := by omega
      exact ⟨⟨s(0, 1), by simp [pathGraph_adj]⟩, by decide⟩
  have hSG : IsStronglyGracefulLabeling (pathGraph 2) Fin.val :=
    ⟨hTree, hGraceful, ⊤, top_isPerfectMatching_path2, fun u v huv ↦ by
      rw [path2_ncard_edgeSet]
      have h' : (pathGraph 2).Adj u v := huv
      rw [pathGraph_adj] at h'
      fin_cases u <;> fin_cases v <;> first | exact absurd h' (by decide) | decide⟩
  have hSO : IsStronglyOddGracefulLabeling (pathGraph 2) Fin.val :=
    ⟨hTree, hOdd.2.1, ⊤, top_isPerfectMatching_path2, fun u v huv ↦ by
      rw [path2_ncard_edgeSet]
      have h' : (pathGraph 2).Adj u v := huv
      rw [pathGraph_adj] at h'
      fin_cases u <;> fin_cases v <;> first | exact absurd h' (by decide) | decide⟩
  exact ⟨hSG, ⟨path2_isBipartitePartition, hSG, hOdd.2.2⟩, hSO,
    ⟨path2_isBipartitePartition, hSO, hOdd.2.2⟩⟩

/-- Concrete even-order witness (`pathGraph 2`) for `IsStronglyTotalLabeling` in both standard
(`odd = false`) and odd-edge (`odd = true`) modes. -/
theorem path2_isStronglyTotalLabeling_both :
    IsStronglyTotalLabeling false .gracefulDifference (pathGraph 2) path2X path2Y
      (TotalColoring.mk' ![0, 1] (fun _ _ _ ↦ 1) (fun _ _ _ ↦ rfl)) 0 1 ∧
    IsStronglyTotalLabeling true .gracefulDifference (pathGraph 2) path2X path2Y
      (TotalColoring.mk' ![0, 1] (fun _ _ _ ↦ 1) (fun _ _ _ ↦ rfl)) 0 1 := by
  have hTree : (pathGraph 2).IsTree := isTree_pathGraph.mpr (by decide)
  let f : TotalColoring (pathGraph 2) :=
    TotalColoring.mk' ![0, 1] (fun _ _ _ ↦ 1) (fun _ _ _ ↦ rfl)
  have hEdgeIcc : Set.range f.edge = Set.Icc 1 (pathGraph 2).edgeSet.ncard := by
    rw [path2_ncard_edgeSet]; ext n; simp only [Set.mem_Icc]; constructor
    · rintro ⟨⟨e, he⟩, rfl⟩; induction e using Sym2.inductionOn with | _ u v =>
      change f.edgeVal u v he ∈ Set.Icc 1 1
      change (1 : ℕ) ∈ Set.Icc 1 1; decide
    · rintro ⟨h1, h2⟩; obtain rfl : n = 1 := by omega
      exact ⟨⟨s(0, 1), by simp [pathGraph_adj]⟩, rfl⟩
  have hEdgeOdd : Set.range f.edge = oddInterval (pathGraph 2).edgeSet.ncard := by
    rw [path2_ncard_edgeSet]; ext n; simp only [mem_oddInterval_iff]; constructor
    · rintro ⟨⟨e, he⟩, rfl⟩; induction e using Sym2.inductionOn with | _ u v =>
      change f.edgeVal u v he ∈ oddInterval 1
      change (1 : ℕ) ∈ oddInterval 1; simp
    · rintro ⟨⟨k, rfl⟩, hlt⟩; have : k = 0 := by omega
      subst this; exact ⟨⟨s(0, 1), by simp [pathGraph_adj]⟩, rfl⟩
  have hW : ∀ u v (h : (pathGraph 2).Adj u v),
      WMagicEq .gracefulDifference 0 (f.vertex u) (f.vertex v) (f.edgeVal u v h) := by
    intro u v huv; rw [pathGraph_adj] at huv
    fin_cases u <;> fin_cases v <;>
      first | exact absurd huv (by decide) | (rw [wMagicEq_gracefulDifference]; simp [f])
  have hSetOrd : IsSetOrdered path2X path2Y f.vertex := by
    intro x hx y hy
    simp only [mem_path2X_iff, mem_path2Y_iff] at hx hy
    subst hx hy; decide
  have hInj : Function.Injective f.vertex := fun u v huv ↦ by
    fin_cases u <;> fin_cases v <;> simp_all [f]
  have hStd : IsSetOrderedWMagicTotalLabeling .gracefulDifference (pathGraph 2) path2X path2Y f 0 :=
    ⟨path2_isBipartitePartition, ⟨⟨fun v ↦ by rw [path2_ncard_edgeSet]; fin_cases v <;> decide,
      hEdgeIcc, hW⟩, hInj⟩, hSetOrd⟩
  have hOddSpec :
      IsSetOrderedOddEdgeWMagicTotalLabeling .gracefulDifference
        (pathGraph 2) path2X path2Y f 0 :=
    ⟨⟨path2_isBipartitePartition, ⟨fun v ↦ by rw [path2_ncard_edgeSet]; fin_cases v <;> decide,
      hEdgeOdd, hW⟩, hSetOrd⟩, hInj⟩
  have hMatch : ∃ M : (pathGraph 2).Subgraph, M.IsPerfectMatching ∧
      ∀ ⦃u v : Fin 2⦄, M.Adj u v → f.vertex u + f.vertex v = 1 :=
    ⟨⊤, top_isPerfectMatching_path2, fun u v huv ↦ by
      have h' : (pathGraph 2).Adj u v := huv
      rw [pathGraph_adj] at h'
      fin_cases u <;> fin_cases v <;> first | exact absurd h' (by decide) | decide⟩
  exact ⟨⟨hTree, by simpa using hStd, ⟨0, rfl⟩, hMatch⟩,
    ⟨hTree, by simpa using hOddSpec, ⟨0, rfl⟩, hMatch⟩⟩

/-- Non-trivial 4-vertex witness (`pathGraph 4` with vertex labeling `![0, 3, 1, 2]` and matching
`{0~1, 2~3}` where `0+3 = 1+2 = 3 = q`): certifies `IsSetOrderedStronglyGracefulLabeling` on a
path with 2 matching edges. -/
theorem path4_isSetOrderedStronglyGracefulLabeling :
    IsSetOrderedStronglyGracefulLabeling (pathGraph 4) {0, 2} {1, 3} ![0, 3, 1, 2] := by
  have hTree : (pathGraph 4).IsTree := isTree_pathGraph.mpr (by decide)
  have hq : (pathGraph 4).edgeSet.ncard = 3 := by
    rw [edgeSet_ncard_eq_card_edgeFinset]
    simpa using hTree.card_edgeFinset
  let X : Set (Fin 4) := {0, 2}
  let Y : Set (Fin 4) := {1, 3}
  let θ : Fin 4 → ℕ := ![0, 3, 1, 2]
  have hPart : IsBipartitePartition (pathGraph 4) X Y := by
    refine ⟨⟨Set.disjoint_left.mpr fun x hx hy ↦ ?_, fun u v huv ↦ ?_⟩, ?_⟩
    · fin_cases x <;> simp_all [X, Y]
    · rw [pathGraph_adj] at huv; fin_cases u <;> fin_cases v <;> simp_all [X, Y]
    · ext v; fin_cases v <;> simp [X, Y]
  have hGraceful : IsGracefulLabeling (pathGraph 4) θ := by
    refine ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all [θ],
      fun v ↦ by rw [hq]; fin_cases v <;> decide, ⟨0, rfl⟩, ?_⟩
    rw [hq]; ext n; simp only [Set.mem_Icc]; constructor
    · rintro ⟨⟨e, he⟩, rfl⟩; induction e using Sym2.inductionOn with | _ u v =>
      have hadj : (pathGraph 4).Adj u v := he
      change (edgeDiffLabeling (pathGraph 4) θ).get u v hadj ∈ Set.Icc 1 3
      rw [edgeDiffLabeling_get]
      rw [pathGraph_adj] at hadj
      fin_cases u <;> fin_cases v <;> first | exact absurd hadj (by decide) | decide
    · rintro ⟨h1, h3⟩; interval_cases n
      · exact ⟨⟨s(2, 3), by simp [pathGraph_adj]⟩, by decide⟩
      · exact ⟨⟨s(1, 2), by simp [pathGraph_adj]⟩, by decide⟩
      · exact ⟨⟨s(0, 1), by simp [pathGraph_adj]⟩, by decide⟩
  let M : (pathGraph 4).Subgraph :=
    { verts := Set.univ
      Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
      adj_sub := fun {u v} h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [pathGraph_adj]
      edge_vert := fun _ ↦ trivial
      symm := ⟨fun {u v} h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩ }
  have hPM : M.IsPerfectMatching :=
    ⟨fun v _ ↦ by
      fin_cases v
      · exact ⟨1, by simp [M], fun w hw ↦ by fin_cases w <;> simp_all [M]⟩
      · exact ⟨0, by simp [M], fun w hw ↦ by fin_cases w <;> simp_all [M]⟩
      · exact ⟨3, by simp [M], fun w hw ↦ by fin_cases w <;> simp_all [M]⟩
      · exact ⟨2, by simp [M], fun w hw ↦ by fin_cases w <;> simp_all [M]⟩,
     fun _ ↦ trivial⟩
  have hStrong : IsStronglyGracefulLabeling (pathGraph 4) θ :=
    ⟨hTree, hGraceful, M, hPM, fun u v huv ↦ by
      rw [hq]
      change (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) at huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide⟩
  have hSO : IsSetOrdered X Y θ := fun x hx y hy ↦ by
    simp only [X, Y, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  exact ⟨hPart, hStrong, hSO⟩

/-- Negative witness verifying non-vacuity of `IsPerfectMatching`: odd-order `pathGraph 3` admits
no strongly graceful labeling for any `θ`. -/
theorem not_isStronglyGracefulLabeling_path3 (θ : Fin 3 → ℕ) :
    ¬ IsStronglyGracefulLabeling (pathGraph 3) θ := by
  rintro ⟨_, _, M, hPM, _⟩
  have h0 : ∃! w, M.Adj 0 w := hPM.1 (hPM.2 0)
  have h1 : ∃! w, M.Adj 1 w := hPM.1 (hPM.2 1)
  have h2 : ∃! w, M.Adj 2 w := hPM.1 (hPM.2 2)
  rcases h0 with ⟨w0, hw0, -⟩
  rcases h1 with ⟨w1, -, hw1u⟩
  rcases h2 with ⟨w2, hw2, -⟩
  have h0a := M.adj_sub hw0; have h2a := M.adj_sub hw2
  rw [pathGraph_adj] at h0a h2a
  have hw01 : w0 = 1 := by fin_cases w0 <;> first | rfl | simp at h0a
  have hw21 : w2 = 1 := by fin_cases w2 <;> first | rfl | simp at h2a
  subst hw01; subst hw21
  have h02 : (0 : Fin 3) = 2 := (hw1u 0 hw0.symm).trans (hw1u 2 hw2.symm).symm
  simp at h02

end StronglyTotalWitnesses

/-! ### 3. `Remark 1` (`L743–745`): Sub-Tuple Restriction for `IsMTupleOddEdgeWMagic` -/

section RemarkOne

/-- `Remark 1` (`L743–745`): any `m`-tuple odd-edge $W$-magic family restricts to an `n`-tuple
odd-edge $W$-magic family for every `0 < n ≤ m`. -/
theorem IsMTupleOddEdgeWMagic.take {m n : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    {Vi : Fin m → Type*} {Gi : ∀ i, SimpleGraph (Vi i)} {kind : Fin m → WMagicKind}
    {q M : ℕ} {Fi : ∀ i, TotalColoring (Gi i)} {c : Fin m → ℕ}
    (h : IsMTupleOddEdgeWMagic (Nat.lt_of_lt_of_le hn hnm) Gi kind q M Fi c) :
    IsMTupleOddEdgeWMagic hn (fun j ↦ Gi (Fin.castLE hnm j))
      (fun j ↦ kind (Fin.castLE hnm j)) q M
      (fun j ↦ Fi (Fin.castLE hnm j)) (fun j ↦ c (Fin.castLE hnm j)) :=
  ⟨h.1, fun _ ↦ h.2.1 _, fun _ ↦ h.2.2.1 _, fun _ ↦ h.2.2.2.1 _, fun _ ↦ h.2.2.2.2 _⟩

/-- Concrete 2-tuple inhabitant of `IsMTupleOddEdgeWMagic` (`starDiffLabeling 1` and
`starMagicLabeling 1` on `starGraph (0 : Fin 2)` with `q = 1, M = 2`). -/
theorem example_twoTupleOddEdgeWMagic :
    let Gi : Fin 2 → SimpleGraph (Fin 2) := fun _ ↦ starGraph (0 : Fin 2)
    let Fi : Fin 2 → TotalColoring (starGraph (0 : Fin 2)) :=
      ![starDiffLabeling 1, starMagicLabeling 1]
    IsMTupleOddEdgeWMagic (m := 2) (by decide) Gi
      ![.gracefulDifference, .edgeMagic] 1 2 Fi ![0, 2] := by
  have hq : (starGraph (0 : Fin 2)).edgeSet.ncard = 1 := ncard_edgeSet_starGraph 1
  have hDiff := (starDiffLabeling_gracefulDifference 1 le_rfl).1.2.1
  have hMag := (starMagicLabeling_edgeMagic 1 le_rfl).1.2.1
  refine ⟨hDiff, fun i ↦ by fin_cases i <;> exact hq, fun i ↦ ?_, fun i u v huv ↦ ?_,
    fun i v ↦ ?_⟩
  · fin_cases i
    · simpa [hq] using hDiff.2.1
    · simpa [hq] using hMag.2.1
  · fin_cases i
    · exact hDiff.2.2 u v huv
    · exact hMag.2.2 u v huv
  · fin_cases i <;> fin_cases v <;> decide

end RemarkOne

end Papers.arxiv_2205_02477
