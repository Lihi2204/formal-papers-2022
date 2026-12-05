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

public import Papers.arxiv_2205_02477.Equivalence
public import Papers.arxiv_2205_02477.Errata
public import Papers.arxiv_2205_02477.RLA

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases

/-!
# Formalization Notes and Formal Counterexamples for `arXiv:2205.02477` (Part II)

Formalized counterexamples and formula bounds witnessing mathematical discrepancies in Sections 2.3,
3, and 4.1.3 of `arXiv-odd-edge-4-magic-new.tex`:
* `Matching-3` and `Matching-4` (L925–928) swapped pairs on `pathGraph 3`.
* Codomain, `ℕ`-subtraction underflow, unshifted-edge collision, and printed range endpoints in
  `RLA-algorithm-A` through `RLA-algorithm-H`.
* Integer-permutation formula `A_{leaf}(G,m)` (`Problem 4(i)`, L1046).
* Derived-coloring count `(p!)^2 (q!)^2` (`Remark 2(2)`, L1093).
* Vertex-codomain scope of `thmc:more-total-colorings` under `TCL-6` (`L453`, `L1967`) on
  `pathGraph 6`.

## Main declarations

* **Set-dual matching swap**: `errataPath3X`, `errataPath3Y`,
  `pathGraph_three_setOrderedGracefulLabeling`, `path3HSetX`, `path3HStarSetX`, `path3HSetY`,
  `path3HStarSetY`, `pathGraph_three_hSetX_not_edgeMagic`,
  `pathGraph_three_hStarSetY_not_edgeMagic`, `pathGraph_three_hStarSetX_not_felicitousDifference`,
  `pathGraph_three_hSetY_not_felicitousDifference`.
* **RLA algorithm counterexamples**: `rlaACounterColoring`, `rlaA_codomain_violation`,
  `rlaBCounterColoring`, `rlaB_codomain_violation`, `rlaCCounterColoring`,
  `rlaC_codomain_violation`, `rlaDCounterColoring`, `rlaD_integer_negative_leaf`,
  `rlaD_nat_truncated_eq_failure`, `rlaECounterColoring`, `rlaE_edge_range_collision`,
  `oddInterval_ne_oddLe_add`.
* **Combinatorial & `TCL-6` scope bounds**: `problem_four_leaf_count_counterexample`,
  `descFactorial_mul_factorial_eq_factorial_iff`, `veDerivedFromQuad`,
  `remark_two_veDerived_strictly_lt`, `path6Tcl6Counter`, `path6Tcl6Counter_satisfies_tcl6`,
  `path6Tcl6Counter_oddGracefulShift_exceeds`.

## Source correspondence

* `Matching-3` and `Matching-4` (L925–928), `RLA-algorithm-A`–`RLA-algorithm-E` (L940–1496),
  printed edge ranges `[1, |E(G)| + ∑ n_k]^o` (L1467, L1583, L1693, L1796),
  `Problem 4(i)` (L1046), `Remark 2(2)` (L1093), and `TCL-6` / `thmc:more-total-colorings`
  (L453, L1967).
-/

@[expose] public section

namespace Papers.arxiv_2205_02477

open SimpleGraph

/-! ### 1. Counterexample to `Matching-3` and `Matching-4` on `pathGraph 3` -/

section MatchingThreeFourCounterexample

/-- First bipartite class `{0, 2}` of `pathGraph 3` for the `Matching-3`/`Matching-4` example. -/
def errataPath3X : Set (Fin 3) := {0, 2}

/-- Second bipartite class `{1}` of `pathGraph 3` for the `Matching-3`/`Matching-4` example. -/
def errataPath3Y : Set (Fin 3) := {1}

/-- `(errataPath3X, errataPath3Y)` is a full vertex bipartition of `pathGraph 3`. -/
theorem isBipartitePartition_errataPath3 :
    IsBipartitePartition (pathGraph 3) errataPath3X errataPath3Y where
  bipartite :=
    { disjoint := Set.disjoint_left.mpr fun x hx hy ↦ by
        fin_cases x <;> simp_all [errataPath3X, errataPath3Y]
      mem_of_adj := fun u v huv ↦ by
        rw [pathGraph_adj] at huv
        fin_cases u <;> fin_cases v <;>
          first | exact absurd huv (by decide) | simp [errataPath3X, errataPath3Y] }
  union_univ := by
    ext v; fin_cases v <;> simp [errataPath3X, errataPath3Y]

/-- `pathGraph 3` has `2` edges. -/
theorem ncard_edgeSet_errataPath3 : (pathGraph 3).edgeSet.ncard = 2 := by
  rw [edgeSet_ncard_eq_card_edgeFinset]
  have h := (isTree_pathGraph.mpr (by decide : (3 : ℕ) ≠ 0)).card_edgeFinset
  simpa using h

/-- Base set-ordered graceful labeling `![0, 2, 1]` on `pathGraph 3`. -/
def path3GracefulBase : Fin 3 → ℕ :=
  ![0, 2, 1]

/-- `path3GracefulBase` is a set-ordered graceful labeling of `pathGraph 3`. -/
theorem pathGraph_three_setOrderedGracefulLabeling :
    IsSetOrderedGracefulLabeling (pathGraph 3) errataPath3X errataPath3Y path3GracefulBase := by
  refine ⟨isBipartitePartition_errataPath3, ⟨?_, ?_, ⟨0, rfl⟩, ?_⟩, ?_⟩
  · intro u v h
    fin_cases u <;> fin_cases v <;> simp_all [path3GracefulBase]
  · intro v
    rw [ncard_edgeSet_errataPath3]
    fin_cases v <;> decide
  · rw [ncard_edgeSet_errataPath3]
    ext n
    simp only [Set.mem_Icc]
    constructor
    · rintro ⟨⟨e, he⟩, rfl⟩
      induction e using Sym2.inductionOn with | _ u v =>
      have hadj : (pathGraph 3).Adj u v := by simpa using he
      change (edgeDiffLabeling (pathGraph 3) path3GracefulBase).get u v hadj ∈ Set.Icc 1 2
      rw [edgeDiffLabeling_get, pathGraph_adj] at *
      fin_cases u <;> fin_cases v <;>
        first | exact absurd hadj (by decide) | decide
    · rintro ⟨h1, h2⟩
      interval_cases n
      · exact ⟨⟨s(1, 2), by decide⟩, by
          change (edgeDiffLabeling (pathGraph 3) path3GracefulBase).get 1 2 (by decide) = 1
          rw [edgeDiffLabeling_get]; decide⟩
      · exact ⟨⟨s(0, 1), by decide⟩, by
          change (edgeDiffLabeling (pathGraph 3) path3GracefulBase).get 0 1 (by decide) = 2
          rw [edgeDiffLabeling_get]; decide⟩
  · intro x hx y hy
    change x ∈ ({0, 2} : Set (Fin 3)) at hx
    change y ∈ ({1} : Set (Fin 3)) at hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rw [hy] <;> decide

/-- Dual edge lookup `q + 1 - f(e)` on `pathGraph 3` (`0~1 ↦ 1`, `1~2 ↦ 2`). -/
def path3DualEdgeVal (u v : Fin 3) : ℕ :=
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 1 else 2

lemma path3DualEdgeVal_symm (u v : Fin 3) (_ : (pathGraph 3).Adj u v) :
    path3DualEdgeVal v u = path3DualEdgeVal u v := by
  fin_cases u <;> fin_cases v <;> rfl

/-- Shared dual edge labeling on `pathGraph 3` (`0~1 ↦ 1`, `1~2 ↦ 2`). -/
def path3DualEdgeLabeling : (pathGraph 3).EdgeLabeling ℕ :=
  EdgeLabeling.mk (fun u v _ ↦ path3DualEdgeVal u v) path3DualEdgeVal_symm

/-- The `X`-set-dual labeling `h_{setX}` of `path3GracefulBase` (`max f(X) = 1`, `min f(X) = 0`). -/
def path3HSetX : TotalColoring (pathGraph 3) where
  vertex := ![1, 2, 0]
  edge := edgeDiffLabeling (pathGraph 3) path3GracefulBase

/-- The star `X`-set-dual labeling `h^*_{setX}` of `path3GracefulBase` (`q + 1 - f(e)`). -/
def path3HStarSetX : TotalColoring (pathGraph 3) where
  vertex := ![1, 2, 0]
  edge := path3DualEdgeLabeling

/-- The `Y`-set-dual labeling `h_{setY}` of `path3GracefulBase`. -/
def path3HSetY : TotalColoring (pathGraph 3) where
  vertex := path3GracefulBase
  edge := edgeDiffLabeling (pathGraph 3) path3GracefulBase

/-- The star `Y`-set-dual labeling `h^*_{setY}` of `path3GracefulBase`. -/
def path3HStarSetY : TotalColoring (pathGraph 3) where
  vertex := path3GracefulBase
  edge := path3DualEdgeLabeling

private lemma range_edge_path3_base :
    Set.range (edgeDiffLabeling (pathGraph 3) path3GracefulBase) = Set.Icc 1 2 :=
  pathGraph_three_setOrderedGracefulLabeling.2.1.2.2.2.trans (by rw [ncard_edgeSet_errataPath3])

private lemma range_edge_path3_dual :
    Set.range path3DualEdgeLabeling = Set.Icc 1 2 := by
  ext n
  simp only [Set.mem_Icc]
  constructor
  · rintro ⟨⟨e, he⟩, rfl⟩
    induction e using Sym2.inductionOn with | _ u v =>
    have hadj : (pathGraph 3).Adj u v := by simpa using he
    change path3DualEdgeLabeling.get u v hadj ∈ Set.Icc 1 2
    rw [path3DualEdgeLabeling, EdgeLabeling.get_mk, pathGraph_adj] at *
    fin_cases u <;> fin_cases v <;>
      first | exact absurd hadj (by decide) | decide
  · rintro ⟨h1, h2⟩
    interval_cases n
    · exact ⟨⟨s(0, 1), by decide⟩, by
        change path3DualEdgeLabeling.get 0 1 (by decide) = 1
        rw [path3DualEdgeLabeling, EdgeLabeling.get_mk]; decide⟩
    · exact ⟨⟨s(1, 2), by decide⟩, by
        change path3DualEdgeLabeling.get 1 2 (by decide) = 2
        rw [path3DualEdgeLabeling, EdgeLabeling.get_mk]; decide⟩

private lemma isSetOrderedWMagic_path3_helper {kind : WMagicKind}
    {f : TotalColoring (pathGraph 3)} {k : ℕ}
    (hbnd : ∀ v : Fin 3, f.vertex v ≤ 2)
    (hrange : Set.range f.edge = Set.Icc 1 2)
    (hmag : ∀ (u v : Fin 3) (h : (pathGraph 3).Adj u v),
      WMagicEq kind k (f.vertex u) (f.vertex v) (f.edgeVal u v h))
    (hinj : Function.Injective f.vertex)
    (hord : ∀ x ∈ errataPath3X, ∀ y ∈ errataPath3Y, f.vertex x < f.vertex y) :
    IsSetOrderedWMagicTotalLabeling kind (pathGraph 3) errataPath3X errataPath3Y f k :=
  ⟨isBipartitePartition_errataPath3,
    ⟨⟨fun v ↦ by rw [ncard_edgeSet_errataPath3]; exact hbnd v,
      by rw [ncard_edgeSet_errataPath3]; exact hrange,
      hmag⟩, hinj⟩,
    hord⟩

private lemma errataPath3_setOrdered_of_vals {v : Fin 3 → ℕ} (h0 : v 0 < v 1) (h2 : v 2 < v 1) :
    ∀ x ∈ errataPath3X, ∀ y ∈ errataPath3Y, v x < v y := by
  intro x hx y hy
  change x ∈ ({0, 2} : Set (Fin 3)) at hx
  change y ∈ ({1} : Set (Fin 3)) at hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rw [hy]
  · exact h0
  · exact h2

/-- `path3HSetX` is a set-ordered felicitous-difference total labeling (constant `1`). -/
theorem pathGraph_three_hSetX_felicitousDifference :
    IsSetOrderedWMagicTotalLabeling .felicitousDifference
      (pathGraph 3) errataPath3X errataPath3Y path3HSetX 1 :=
  isSetOrderedWMagic_path3_helper (fun v ↦ by fin_cases v <;> decide) range_edge_path3_base
    (fun u v huv ↦ by
      rw [wMagicEq_felicitousDifference]
      simp only [path3HSetX, TotalColoring.edgeVal_def, edgeDiffLabeling_get]
      fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide)
    (fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all [path3HSetX])
    (errataPath3_setOrdered_of_vals (by decide) (by decide))

/-- `path3HStarSetY` is a set-ordered felicitous-difference total labeling (constant `1`). -/
theorem pathGraph_three_hStarSetY_felicitousDifference :
    IsSetOrderedWMagicTotalLabeling .felicitousDifference
      (pathGraph 3) errataPath3X errataPath3Y path3HStarSetY 1 :=
  isSetOrderedWMagic_path3_helper (fun v ↦ by fin_cases v <;> decide) range_edge_path3_dual
    (fun u v huv ↦ by
      rw [wMagicEq_felicitousDifference]
      simp only [path3HStarSetY, TotalColoring.edgeVal_def, path3DualEdgeLabeling,
        EdgeLabeling.get_mk]
      fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide)
    (fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all [path3HStarSetY, path3GracefulBase])
    (errataPath3_setOrdered_of_vals (by decide) (by decide))

/-- `path3HStarSetX` is a set-ordered edge-magic total labeling (constant `4`). -/
theorem pathGraph_three_hStarSetX_edgeMagic :
    IsSetOrderedWMagicTotalLabeling .edgeMagic
      (pathGraph 3) errataPath3X errataPath3Y path3HStarSetX 4 :=
  isSetOrderedWMagic_path3_helper (fun v ↦ by fin_cases v <;> decide) range_edge_path3_dual
    (fun u v huv ↦ by
      rw [wMagicEq_edgeMagic]
      simp only [path3HStarSetX, TotalColoring.edgeVal_def, path3DualEdgeLabeling,
        EdgeLabeling.get_mk]
      fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide)
    (fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all [path3HStarSetX])
    (errataPath3_setOrdered_of_vals (by decide) (by decide))

/-- `path3HSetY` is a set-ordered edge-magic total labeling (constant `4`). -/
theorem pathGraph_three_hSetY_edgeMagic :
    IsSetOrderedWMagicTotalLabeling .edgeMagic
      (pathGraph 3) errataPath3X errataPath3Y path3HSetY 4 :=
  isSetOrderedWMagic_path3_helper (fun v ↦ by fin_cases v <;> decide) range_edge_path3_base
    (fun u v huv ↦ by
      rw [wMagicEq_edgeMagic]
      simp only [path3HSetY, TotalColoring.edgeVal_def, edgeDiffLabeling_get]
      fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide)
    (fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all [path3HSetY, path3GracefulBase])
    (errataPath3_setOrdered_of_vals (by decide) (by decide))

/-- `path3HSetX` fails to be an edge-magic total labeling for any `k`. -/
theorem pathGraph_three_hSetX_not_edgeMagic (k : ℕ) :
    ¬ IsWMagicTotalLabeling .edgeMagic (pathGraph 3) path3HSetX k := by
  rintro ⟨⟨_, _, hmag⟩, _⟩
  have h01 := (hmag 0 1 (by decide)).2
  have h12 := (hmag 1 2 (by decide)).2
  have hv01 : path3HSetX.vertex 0 + path3HSetX.edgeVal 0 1 (by decide) + path3HSetX.vertex 1 = 5 :=
    by decide
  have hv12 : path3HSetX.vertex 1 + path3HSetX.edgeVal 1 2 (by decide) + path3HSetX.vertex 2 = 3 :=
    by decide
  omega

/-- `path3HStarSetY` fails to be an edge-magic total labeling for any `k`. -/
theorem pathGraph_three_hStarSetY_not_edgeMagic (k : ℕ) :
    ¬ IsWMagicTotalLabeling .edgeMagic (pathGraph 3) path3HStarSetY k := by
  rintro ⟨⟨_, _, hmag⟩, _⟩
  have h01 := (hmag 0 1 (by decide)).2
  have h12 := (hmag 1 2 (by decide)).2
  have hv01 :
      path3HStarSetY.vertex 0 + path3HStarSetY.edgeVal 0 1 (by decide) +
        path3HStarSetY.vertex 1 = 3 := by decide
  have hv12 :
      path3HStarSetY.vertex 1 + path3HStarSetY.edgeVal 1 2 (by decide) +
        path3HStarSetY.vertex 2 = 5 := by decide
  omega

/-- `path3HStarSetX` fails to be a felicitous-difference total labeling for any `k`. -/
theorem pathGraph_three_hStarSetX_not_felicitousDifference (k : ℕ) :
    ¬ IsWMagicTotalLabeling .felicitousDifference (pathGraph 3) path3HStarSetX k := by
  rintro ⟨⟨_, _, hmag⟩, _⟩
  have h01 := hmag 0 1 (by decide)
  have h12 := hmag 1 2 (by decide)
  rw [wMagicEq_felicitousDifference] at h01 h12
  have hv01 : Int.natAbs ((path3HStarSetX.vertex 0 + path3HStarSetX.vertex 1 : ℤ) -
      path3HStarSetX.edgeVal 0 1 (by decide)) = 2 := by decide
  have hv12 : Int.natAbs ((path3HStarSetX.vertex 1 + path3HStarSetX.vertex 2 : ℤ) -
      path3HStarSetX.edgeVal 1 2 (by decide)) = 0 := by decide
  omega

/-- `path3HSetY` fails to be a felicitous-difference total labeling for any `k`. -/
theorem pathGraph_three_hSetY_not_felicitousDifference (k : ℕ) :
    ¬ IsWMagicTotalLabeling .felicitousDifference (pathGraph 3) path3HSetY k := by
  rintro ⟨⟨_, _, hmag⟩, _⟩
  have h01 := hmag 0 1 (by decide)
  have h12 := hmag 1 2 (by decide)
  rw [wMagicEq_felicitousDifference] at h01 h12
  have hv01 : Int.natAbs ((path3HSetY.vertex 0 + path3HSetY.vertex 1 : ℤ) -
      path3HSetY.edgeVal 0 1 (by decide)) = 0 := by decide
  have hv12 : Int.natAbs ((path3HSetY.vertex 1 + path3HSetY.vertex 2 : ℤ) -
      path3HSetY.edgeVal 1 2 (by decide)) = 2 := by decide
  omega

end MatchingThreeFourCounterexample

/-! ### 2. Counterexamples for RLA-Algorithms A–E and Edge-Color Set Formulas -/

section RLAErrata

private lemma ncard_edgeSet_path2 : (pathGraph 2).edgeSet.ncard = 1 := by
  rw [edgeSet_ncard_eq_card_edgeFinset]
  have h := (isTree_pathGraph.mpr (by decide : (2 : ℕ) ≠ 0)).card_edgeFinset
  simpa using h

/-- The canonical set-ordered odd-edge labeling of `pathGraph 2` (`0 ↦ 0, 1 ↦ 1, e ↦ 1`). -/
def path2OddEdgeBase : TotalColoring (pathGraph 2) :=
  TotalColoring.mk' Fin.val (fun _ _ _ ↦ 1) (fun _ _ _ ↦ rfl)

private lemma range_edge_path2OddEdgeBase :
    Set.range path2OddEdgeBase.edge = oddInterval 1 := by
  ext n
  simp only [mem_oddInterval_iff]
  constructor
  · rintro ⟨⟨e, he⟩, rfl⟩
    induction e using Sym2.inductionOn with | _ u v =>
    have hadj : (pathGraph 2).Adj u v := by simpa using he
    change path2OddEdgeBase.edgeVal u v hadj ∈ oddInterval 1
    simp [path2OddEdgeBase]
  · rintro ⟨⟨k, rfl⟩, hlt⟩
    have hk : k = 0 := by omega
    subst hk
    exact ⟨⟨s(0, 1), by decide⟩, by
      change path2OddEdgeBase.edgeVal 0 1 (by decide) = 1
      simp [path2OddEdgeBase]⟩

/-- `path2OddEdgeBase` is a valid set-ordered odd-edge graceful-difference (`N_A = 0`),
edge-difference (`N_B = 2`), edge-magic (`N_C = 2`), and felicitous-difference (`N_D = 0`) total
labeling on `pathGraph 2`. -/
theorem path2OddEdgeBase_valid (kind : WMagicKind) :
    IsSetOrderedOddEdgeWMagicTotalLabeling kind (pathGraph 2) path2X path2Y path2OddEdgeBase
      (match kind with | .edgeMagic => 2 | .edgeDifference => 2 | _ => 0) := by
  have hbp : IsBipartitePartition (pathGraph 2) path2X path2Y := by
    refine ⟨⟨Set.disjoint_left.mpr fun x hx hy ↦ ?_, fun u v huv ↦ ?_⟩, ?_⟩
    · change x ∈ ({0} : Set (Fin 2)) at hx
      change x ∈ ({1} : Set (Fin 2)) at hy
      fin_cases x <;> simp at hx hy
    · rw [pathGraph_adj] at huv
      change (u ∈ ({0} : Set (Fin 2)) ∧ v ∈ ({1} : Set (Fin 2))) ∨
        (u ∈ ({1} : Set (Fin 2)) ∧ v ∈ ({0} : Set (Fin 2)))
      fin_cases u <;> fin_cases v <;>
        first | exact absurd huv (by decide) | simp
    · ext v
      change (v ∈ ({0} : Set (Fin 2)) ∨ v ∈ ({1} : Set (Fin 2))) ↔ v ∈ Set.univ
      fin_cases v <;> simp
  refine ⟨⟨hbp, ⟨?_, ?_, ?_⟩, ?_⟩, Fin.val_injective⟩
  · intro v; rw [ncard_edgeSet_path2]; fin_cases v <;> decide
  · rw [ncard_edgeSet_path2]; exact range_edge_path2OddEdgeBase
  · intro u v huv
    simp only [path2OddEdgeBase, TotalColoring.mk'_vertex, TotalColoring.mk'_edgeVal]
    rw [pathGraph_adj] at huv
    fin_cases u <;> fin_cases v <;> cases kind <;>
      first
      | exact absurd huv (by decide)
      | (rw [wMagicEq_edgeMagic]; decide)
      | (rw [wMagicEq_edgeDifference]; decide)
      | (rw [wMagicEq_felicitousDifference]; decide)
      | (rw [wMagicEq_gracefulDifference]; decide)
  · intro x hx y hy
    change x ∈ ({0} : Set (Fin 2)) at hx
    change y ∈ ({1} : Set (Fin 2)) at hy
    rw [hx, hy]
    decide

/-- Vertex type for `pathGraph 2` with one leaf attached at vertex `1`. -/
abbrev path2PlusOneY : Type :=
  Fin 2 ⊕ Σ w : Fin 2, Fin ((![0, 1] : Fin 2 → ℕ) w)

/-- Vertex coloring produced by the graceful-difference and edge-difference leaf-adding
algorithms on `path2PlusOneY` (`m = 1` leaf attached at `y_1 = 1`). -/
def rlaABLeafVertex : path2PlusOneY → ℕ
  | .inl 0 => 0
  | .inl 1 => 1
  | .inr ⟨0, k⟩ => k.elim0
  | .inr ⟨1, _⟩ => 4

/-- Edge coloring on `path2PlusOneY` assigning `3` to the shifted base edge and `1` to the leaf
edge. -/
def rlaABEdgeVal : path2PlusOneY → path2PlusOneY → ℕ
  | .inl _, .inl _ => 3
  | _, _ => 1

lemma rlaABEdgeVal_symm (u v : path2PlusOneY)
    (_ : ((pathGraph 2).attachPendants ![0, 1]).Adj u v) :
    rlaABEdgeVal v u = rlaABEdgeVal u v := by
  rcases u with u | ⟨u, ku⟩ <;> rcases v with v | ⟨v, kv⟩ <;> rfl

/-- Total coloring produced by the graceful-difference leaf-adding algorithm (`N_A = 0`, `m = 1`,
leaf attached at `y_1 = 1`): leaf vertex gets `|0 - 2| + 1 + 1 = 4 ≥ 2 * (1 + 1)`. -/
def rlaACounterColoring : TotalColoring ((pathGraph 2).attachPendants ![0, 1]) :=
  TotalColoring.mk' rlaABLeafVertex (fun u v _ ↦ rlaABEdgeVal u v) rlaABEdgeVal_symm

/-- Total coloring produced by the edge-difference leaf-adding algorithm (`N_B = 2`, `m = 1`,
leaf attached at `y_1 = 1`): leaf vertex gets `(2 + 2) + 1 - 1 = 4 ≥ 2 * (1 + 1)`. -/
def rlaBCounterColoring : TotalColoring ((pathGraph 2).attachPendants ![0, 1]) :=
  rlaACounterColoring

private lemma ncard_edgeSet_path2_attachPendants_one :
    ((pathGraph 2).attachPendants ![0, 1]).edgeSet.ncard = 2 := by
  rw [edgeSet_ncard_eq_card_edgeFinset, card_edgeFinset_attachPendants,
    ← edgeSet_ncard_eq_card_edgeFinset, ncard_edgeSet_path2]
  decide

/-- Graceful-difference leaf addition produces a vertex color `4 ≥ 2 * qNew` on
`(pathGraph 2).attachPendants ![0, 1]`, violating the odd-edge codomain `[0, 2qNew - 1]`. -/
theorem rlaA_codomain_violation :
    ((pathGraph 2).attachPendants ![0, 1]).edgeSet.ncard = 2 ∧
      rlaACounterColoring.vertex (.inr ⟨1, ⟨0, by decide⟩⟩) = 4 ∧
      4 ≥ 2 * ((pathGraph 2).attachPendants ![0, 1]).edgeSet.ncard ∧
      ¬ ∃ k, IsOddEdgeWMagicTotalSpec .gracefulDifference
        ((pathGraph 2).attachPendants ![0, 1]) rlaACounterColoring k := by
  refine ⟨ncard_edgeSet_path2_attachPendants_one, rfl, ?_, ?_⟩
  · rw [ncard_edgeSet_path2_attachPendants_one]
  · rintro ⟨k, hspec⟩
    have hlt := hspec.1 (.inr ⟨1, ⟨0, by decide⟩⟩)
    rw [ncard_edgeSet_path2_attachPendants_one] at hlt
    change (4 : ℕ) < 4 at hlt
    omega

/-- Edge-difference leaf addition produces a vertex color `4 ≥ 2 * qNew` on
`(pathGraph 2).attachPendants ![0, 1]`, violating the odd-edge codomain `[0, 2qNew - 1]`. -/
theorem rlaB_codomain_violation :
    ((pathGraph 2).attachPendants ![0, 1]).edgeSet.ncard = 2 ∧
      rlaBCounterColoring.vertex (.inr ⟨1, ⟨0, by decide⟩⟩) = 4 ∧
      4 ≥ 2 * ((pathGraph 2).attachPendants ![0, 1]).edgeSet.ncard ∧
      ¬ ∃ k, IsOddEdgeWMagicTotalSpec .edgeDifference
        ((pathGraph 2).attachPendants ![0, 1]) rlaBCounterColoring k := by
  refine ⟨ncard_edgeSet_path2_attachPendants_one, rfl, ?_, ?_⟩
  · rw [ncard_edgeSet_path2_attachPendants_one]
  · rintro ⟨k, hspec⟩
    have hlt := hspec.1 (.inr ⟨1, ⟨0, by decide⟩⟩)
    rw [ncard_edgeSet_path2_attachPendants_one] at hlt
    change (4 : ℕ) < 4 at hlt
    omega

/-- Edge label lookup on `pathGraph 3` assigning `0~1 ↦ 3`, `1~2 ↦ 1`. -/
def path3EdgeMagicEdgeVal (u v : Fin 3) : ℕ :=
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 3 else 1

lemma path3EdgeMagicEdgeVal_symm (u v : Fin 3) (_ : (pathGraph 3).Adj u v) :
    path3EdgeMagicEdgeVal v u = path3EdgeMagicEdgeVal u v := by
  fin_cases u <;> fin_cases v <;> rfl

/-- Valid set-ordered odd-edge edge-magic total labeling on `pathGraph 3` (`0 ↦ 0, 1 ↦ 3, 2 ↦ 2`,
edges `0~1 ↦ 3, 1~2 ↦ 1`) with magic constant `N_C = 6`. -/
def path3EdgeMagicBase : TotalColoring (pathGraph 3) :=
  TotalColoring.mk' ![0, 3, 2] (fun u v _ ↦ path3EdgeMagicEdgeVal u v) path3EdgeMagicEdgeVal_symm

/-- `path3EdgeMagicBase` is a set-ordered odd-edge edge-magic total labeling with constant `6`. -/
theorem path3EdgeMagicBase_valid :
    IsSetOrderedOddEdgeWMagicTotalLabeling .edgeMagic
      (pathGraph 3) errataPath3X errataPath3Y path3EdgeMagicBase 6 := by
  refine ⟨⟨isBipartitePartition_errataPath3, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro v; rw [ncard_edgeSet_errataPath3]; fin_cases v <;> decide
  · rw [ncard_edgeSet_errataPath3]
    ext n; simp only [mem_oddInterval_iff]
    constructor
    · rintro ⟨⟨e, he⟩, rfl⟩
      induction e using Sym2.inductionOn with | _ u v =>
      have hadj : (pathGraph 3).Adj u v := by simpa using he
      change path3EdgeMagicBase.edgeVal u v hadj ∈ oddInterval 2
      rw [path3EdgeMagicBase, TotalColoring.mk'_edgeVal, mem_oddInterval_iff]
      rw [pathGraph_adj] at hadj
      fin_cases u <;> fin_cases v <;>
        first | exact absurd hadj (by decide) | decide
    · rintro ⟨⟨k, rfl⟩, hlt⟩
      have hk : k < 2 := by omega
      interval_cases k
      · exact ⟨⟨s(1, 2), by decide⟩, by
          change path3EdgeMagicBase.edgeVal 1 2 (by decide) = 1
          simp [path3EdgeMagicBase, path3EdgeMagicEdgeVal]⟩
      · exact ⟨⟨s(0, 1), by decide⟩, by
          change path3EdgeMagicBase.edgeVal 0 1 (by decide) = 3
          simp [path3EdgeMagicBase, path3EdgeMagicEdgeVal]⟩
  · intro u v huv
    simp only [path3EdgeMagicBase, TotalColoring.mk'_vertex, TotalColoring.mk'_edgeVal,
      wMagicEq_edgeMagic]
    rw [pathGraph_adj] at huv
    fin_cases u <;> fin_cases v <;>
      first | exact absurd huv (by decide) | decide
  · intro x hx y hy
    change x ∈ ({0, 2} : Set (Fin 3)) at hx
    change y ∈ ({1} : Set (Fin 3)) at hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rw [hy] <;> decide
  · intro u v h; fin_cases u <;> fin_cases v <;> simp_all [path3EdgeMagicBase]

/-- Vertex type for `pathGraph 3` with one leaf attached at vertex `0`. -/
abbrev path3PlusOneX : Type :=
  Fin 3 ⊕ Σ w : Fin 3, Fin ((![1, 0, 0] : Fin 3 → ℕ) w)

/-- Vertex coloring produced by the edge-magic leaf-adding algorithm on `path3PlusOneX`. -/
def rlaCLeafVertex : path3PlusOneX → ℕ
  | .inl 0 => 0
  | .inl 1 => 3
  | .inl 2 => 2
  | .inr ⟨0, _⟩ => 7
  | .inr ⟨1, k⟩ => k.elim0
  | .inr ⟨2, k⟩ => k.elim0

/-- Edge coloring on `path3PlusOneX` shifting base edges by `+ 2` and giving the leaf edge `1`. -/
def rlaCEdgeVal : path3PlusOneX → path3PlusOneX → ℕ
  | .inl u, .inl v => path3EdgeMagicEdgeVal u v + 2
  | _, _ => 1

lemma rlaCEdgeVal_symm (u v : path3PlusOneX)
    (h : ((pathGraph 3).attachPendants ![1, 0, 0]).Adj u v) :
    rlaCEdgeVal v u = rlaCEdgeVal u v := by
  rcases u with u | ⟨u, ku⟩ <;> rcases v with v | ⟨v, kv⟩
  · simp [rlaCEdgeVal, path3EdgeMagicEdgeVal_symm u v h]
  · rfl
  · rfl
  · exact False.elim h

/-- Total coloring produced by edge-magic leaf addition on
`(pathGraph 3).attachPendants ![1, 0, 0]`: leaf vertex at `x_1 = 0` gets
`(2*1 + 6) - 0 - 1 = 7 ≥ 2 * (2 + 1) = 6`. -/
def rlaCCounterColoring : TotalColoring ((pathGraph 3).attachPendants ![1, 0, 0]) :=
  TotalColoring.mk' rlaCLeafVertex (fun u v _ ↦ rlaCEdgeVal u v) rlaCEdgeVal_symm

private lemma ncard_edgeSet_path3_attachPendants_one :
    ((pathGraph 3).attachPendants ![1, 0, 0]).edgeSet.ncard = 3 := by
  rw [edgeSet_ncard_eq_card_edgeFinset, card_edgeFinset_attachPendants,
    ← edgeSet_ncard_eq_card_edgeFinset, ncard_edgeSet_errataPath3]
  decide

/-- Edge-magic leaf addition produces a vertex color `7 ≥ 2 * qNew` on
`(pathGraph 3).attachPendants ![1, 0, 0]`, violating the odd-edge codomain `[0, 2qNew - 1]`. -/
theorem rlaC_codomain_violation :
    ((pathGraph 3).attachPendants ![1, 0, 0]).edgeSet.ncard = 3 ∧
      rlaCCounterColoring.vertex (.inr ⟨0, ⟨0, by decide⟩⟩) = 7 ∧
      7 ≥ 2 * ((pathGraph 3).attachPendants ![1, 0, 0]).edgeSet.ncard ∧
      ¬ ∃ k, IsOddEdgeWMagicTotalSpec .edgeMagic
        ((pathGraph 3).attachPendants ![1, 0, 0]) rlaCCounterColoring k := by
  refine ⟨ncard_edgeSet_path3_attachPendants_one, rfl, ?_, ?_⟩
  · rw [ncard_edgeSet_path3_attachPendants_one]; decide
  · rintro ⟨k, hspec⟩
    have hlt := hspec.1 (.inr ⟨0, ⟨0, by decide⟩⟩)
    rw [ncard_edgeSet_path3_attachPendants_one] at hlt
    change (7 : ℕ) < 6 at hlt
    omega

/-- Edge label lookup on `pathGraph 4` assigning `0~1 ↦ 1`, `1~2 ↦ 3`, `2~3 ↦ 5`. -/
def path4FelicitousEdgeVal (u v : Fin 4) : ℕ :=
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 1
  else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then 3
  else 5

lemma path4FelicitousEdgeVal_symm (u v : Fin 4) (_ : (pathGraph 4).Adj u v) :
    path4FelicitousEdgeVal v u = path4FelicitousEdgeVal u v := by
  fin_cases u <;> fin_cases v <;> rfl

/-- Valid set-ordered odd-edge felicitous-difference total labeling on `pathGraph 4`
(`![0, 3, 2, 5]`, edges `1, 3, 5`) with magic constant `N_D = 2`. -/
def path4FelicitousBase : TotalColoring (pathGraph 4) :=
  TotalColoring.mk' ![0, 3, 2, 5]
    (fun u v _ ↦ path4FelicitousEdgeVal u v) path4FelicitousEdgeVal_symm

/-- `path4FelicitousBase` is a set-ordered odd-edge felicitous-difference total labeling with
constant `2`. -/
theorem path4FelicitousBase_valid :
    IsSetOrderedOddEdgeWMagicTotalLabeling .felicitousDifference
      (pathGraph 4) path4X path4Y path4FelicitousBase 2 := by
  refine ⟨⟨isBipartitePartition_path4, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro v; rw [ncard_edgeSet_path4]; fin_cases v <;> decide
  · rw [ncard_edgeSet_path4]
    ext n; simp only [mem_oddInterval_iff]
    constructor
    · rintro ⟨⟨e, he⟩, rfl⟩
      induction e using Sym2.inductionOn with | _ u v =>
      have hadj : (pathGraph 4).Adj u v := by simpa using he
      change path4FelicitousBase.edgeVal u v hadj ∈ oddInterval 3
      rw [path4FelicitousBase, TotalColoring.mk'_edgeVal, mem_oddInterval_iff]
      rw [pathGraph_adj] at hadj
      fin_cases u <;> fin_cases v <;>
        first | exact absurd hadj (by decide) | decide
    · rintro ⟨⟨k, rfl⟩, hlt⟩
      have hk : k < 3 := by omega
      interval_cases k
      · exact ⟨⟨s(0, 1), by decide⟩, by
          change path4FelicitousBase.edgeVal 0 1 (by decide) = 1
          simp [path4FelicitousBase, path4FelicitousEdgeVal]⟩
      · exact ⟨⟨s(1, 2), by decide⟩, by
          change path4FelicitousBase.edgeVal 1 2 (by decide) = 3
          simp [path4FelicitousBase, path4FelicitousEdgeVal]⟩
      · exact ⟨⟨s(2, 3), by decide⟩, by
          change path4FelicitousBase.edgeVal 2 3 (by decide) = 5
          simp [path4FelicitousBase, path4FelicitousEdgeVal]⟩
  · intro u v huv
    simp only [path4FelicitousBase, TotalColoring.mk'_vertex, TotalColoring.mk'_edgeVal,
      wMagicEq_felicitousDifference]
    rw [pathGraph_adj] at huv
    fin_cases u <;> fin_cases v <;>
      first | exact absurd huv (by decide) | decide
  · intro x hx y hy
    change x ∈ ({0, 2} : Set (Fin 4)) at hx
    change y ∈ ({1, 3} : Set (Fin 4)) at hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  · intro u v h; fin_cases u <;> fin_cases v <;> simp_all [path4FelicitousBase]

/-- Vertex type for `pathGraph 4` with one leaf attached at vertex `3`. -/
abbrev path4PlusOneY : Type :=
  Fin 4 ⊕ Σ w : Fin 4, Fin ((![0, 0, 0, 1] : Fin 4 → ℕ) w)

/-- `ℕ`-truncated vertex coloring produced by the felicitous-difference leaf-adding formula on
`path4PlusOneY`. -/
def rlaDNatVertex : path4PlusOneY → ℕ
  | .inl v => path4FelicitousBase.vertex v + 2
  | .inr ⟨0, k⟩ => k.elim0
  | .inr ⟨1, k⟩ => k.elim0
  | .inr ⟨2, k⟩ => k.elim0
  | .inr ⟨3, _⟩ => 2 + 1 - path4FelicitousBase.vertex 3

/-- Edge coloring on `path4PlusOneY` shifting base edges by `+ 2` and giving the leaf edge `1`. -/
def rlaDEdgeVal : path4PlusOneY → path4PlusOneY → ℕ
  | .inl u, .inl v => path4FelicitousEdgeVal u v + 2
  | _, _ => 1

lemma rlaDEdgeVal_symm (u v : path4PlusOneY)
    (h : ((pathGraph 4).attachPendants ![0, 0, 0, 1]).Adj u v) :
    rlaDEdgeVal v u = rlaDEdgeVal u v := by
  rcases u with u | ⟨u, ku⟩ <;> rcases v with v | ⟨v, kv⟩
  · simp [rlaDEdgeVal, path4FelicitousEdgeVal_symm u v h]
  · rfl
  · rfl
  · exact False.elim h

/-- `ℕ`-truncated coloring obtained by evaluating the felicitous-difference leaf-adding formula on
`(pathGraph 4).attachPendants ![0, 0, 0, 1]` from `path4FelicitousBase` (`N_D = 2`, `m = 1`). -/
def rlaDCounterColoring : TotalColoring ((pathGraph 4).attachPendants ![0, 0, 0, 1]) :=
  TotalColoring.mk' rlaDNatVertex (fun u v _ ↦ rlaDEdgeVal u v) rlaDEdgeVal_symm

/-- On `path4FelicitousBase` (`N_D = 2`, `h(3) = 5`), attaching `m = 1` leaf to `y_2 = 3`
produces a negative integer value `(2 : ℤ) + 1 - 5 = -2 < 0` in the leaf-label formula. -/
theorem rlaD_integer_negative_leaf :
    (2 : ℤ) + 1 - (path4FelicitousBase.vertex 3 : ℤ) < 0 := by
  simp [path4FelicitousBase]

/-- Under `ℕ`-truncated subtraction (`2 + 1 - 5 = 0`), the resulting total coloring
`rlaDCounterColoring` fails the felicitous-difference equation for every constant `k : ℕ`. -/
theorem rlaD_nat_truncated_eq_failure :
    ¬ ∃ k, IsOddEdgeWMagicTotalSpec .felicitousDifference
      ((pathGraph 4).attachPendants ![0, 0, 0, 1]) rlaDCounterColoring k := by
  rintro ⟨k, _, _, hmag⟩
  have hold :=
    hmag (.inl 0) (.inl 1) ((attachPendants_adj_inl_inl (pathGraph 4) ![0, 0, 0, 1] 0 1).mpr
      (by decide))
  have hleaf := hmag (.inl 3) (.inr ⟨3, ⟨0, by decide⟩⟩) rfl
  rw [wMagicEq_felicitousDifference] at hold hleaf
  change Int.natAbs (((0 + 2) + (3 + 2) : ℤ) - (1 + 2)) = k at hold
  change Int.natAbs (((5 + 2) + 0 : ℤ) - 1) = k at hleaf
  omega

/-- Vertex type for `pathGraph 2` with one leaf attached at vertex `0`. -/
abbrev path2PlusOneX : Type :=
  Fin 2 ⊕ Σ w : Fin 2, Fin ((![1, 0] : Fin 2 → ℕ) w)

/-- Vertex coloring produced by the continuous graceful-difference leaf-adding algorithm on
`path2PlusOneX`. -/
def rlaELeafVertex : path2PlusOneX → ℕ
  | .inl 0 => 0
  | .inl 1 => 1
  | .inr ⟨0, _⟩ => 1
  | .inr ⟨1, k⟩ => k.elim0

/-- Total coloring produced verbatim by the continuous graceful-difference leaf-adding algorithm
on `(pathGraph 2).attachPendants ![1, 0]`: both the new leaf edge and the unshifted old edge
receive label `1`. -/
def rlaECounterColoring : TotalColoring ((pathGraph 2).attachPendants ![1, 0]) :=
  TotalColoring.mk' rlaELeafVertex (fun _ _ _ ↦ 1) (fun _ _ _ ↦ rfl)

private lemma ncard_edgeSet_path2_attachPendants_one_x :
    ((pathGraph 2).attachPendants ![1, 0]).edgeSet.ncard = 2 := by
  rw [edgeSet_ncard_eq_card_edgeFinset, card_edgeFinset_attachPendants,
    ← edgeSet_ncard_eq_card_edgeFinset, ncard_edgeSet_path2]
  decide

/-- Because the algorithm does not shift old edges by `+ 2m`, `rlaECounterColoring` assigns
the same label `1` to both edges of `(pathGraph 2).attachPendants ![1, 0]`, omitting `3` from
`oddInterval 2`. -/
theorem rlaE_edge_range_collision :
    ((pathGraph 2).attachPendants ![1, 0]).edgeSet.ncard = 2 ∧
      rlaECounterColoring.edgeVal (.inl 0) (.inl 1)
        ((attachPendants_adj_inl_inl (pathGraph 2) ![1, 0] 0 1).mpr (by decide)) = 1 ∧
      rlaECounterColoring.edgeVal (.inl 0) (.inr ⟨0, ⟨0, by decide⟩⟩) rfl = 1 ∧
      3 ∈ oddInterval ((pathGraph 2).attachPendants ![1, 0]).edgeSet.ncard ∧
      3 ∉ Set.range rlaECounterColoring.edge ∧
      ¬ ∃ k, IsOddEdgeWMagicTotalSpec .gracefulDifference
        ((pathGraph 2).attachPendants ![1, 0]) rlaECounterColoring k := by
  refine ⟨ncard_edgeSet_path2_attachPendants_one_x, rfl, rfl, ?_, ?_, ?_⟩
  · rw [ncard_edgeSet_path2_attachPendants_one_x]
    exact ⟨⟨1, rfl⟩, by omega⟩
  · rintro ⟨⟨e, he⟩, h3⟩
    induction e using Sym2.inductionOn with | _ u v =>
    have hadj : ((pathGraph 2).attachPendants ![1, 0]).Adj u v := by simpa using he
    change rlaECounterColoring.edgeVal u v hadj = 3 at h3
    simp [rlaECounterColoring] at h3
  · rintro ⟨k, _, hr, _⟩
    have h3 : 3 ∈ Set.range rlaECounterColoring.edge := by
      rw [hr, ncard_edgeSet_path2_attachPendants_one_x]
      exact ⟨⟨1, rfl⟩, by omega⟩
    obtain ⟨⟨e, he⟩, h3'⟩ := h3
    induction e using Sym2.inductionOn with | _ u v =>
    have hadj : ((pathGraph 2).attachPendants ![1, 0]).Adj u v := by simpa using he
    change rlaECounterColoring.edgeVal u v hadj = 3 at h3'
    simp [rlaECounterColoring] at h3'

/-- The printed edge-color set formula `[1, q + m]^o` differs from `[1, 2(q + m) - 1]^o`
(`oddInterval (q + m)`) whenever `q + m ≥ 2`. -/
theorem oddInterval_ne_oddLe_add {q m : ℕ} (hqm : 2 ≤ q + m) :
    oddInterval (q + m) ≠ {n : ℕ | Odd n ∧ 1 ≤ n ∧ n ≤ q + m} := by
  intro heq
  have hmem : 2 * (q + m) - 1 ∈ oddInterval (q + m) :=
    ⟨⟨q + m - 1, by omega⟩, by omega⟩
  rw [heq] at hmem
  exact absurd hmem.2.2 (by omega)

end RLAErrata

/-! ### 3. Problem 4(i), Remark 2(2), and `TCL-6` Vertex-Bound Errata -/

section CountingAndScopeErrata

/-- Explicit counterexample to `A^k_p * n(m, k) * k! = n(m, k) * p!` (`Problem 4(i)`,
L1046) at `p = 3`, `k = 1`, `n(m, k) = 1`: `A^1_3 * 1 * 1! = 3 ≠ 6 = 1 * 3!`. -/
theorem problem_four_leaf_count_counterexample :
    Nat.descFactorial 3 1 * 1 * Nat.factorial 1 ≠ 1 * Nat.factorial 3 := by
  decide

/-- Exact condition under which `A^k_p * k! = p!`: since `A^k_p * (p - k)! = p!`, equality
holds if and only if `k! = (p - k)!` (so it fails whenever `k ≠ p - k` and `max k (p - k) ≥ 2`).
When `m > p`, terms with `k > p` also satisfy `A^k_p = 0 < p!`. -/
theorem descFactorial_mul_factorial_eq_factorial_iff {p k : ℕ} (hk : k ≤ p) :
    p.descFactorial k * k.factorial = p.factorial ↔ k.factorial = (p - k).factorial := by
  have hprod : p.descFactorial k * (p - k).factorial = p.factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm k.factorial,
      Nat.choose_mul_factorial_mul_factorial hk]
  have hpos : 0 < p.descFactorial k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.mul_pos (Nat.factorial_pos k) (Nat.choose_pos hk)
  constructor
  · intro h
    exact Nat.mul_left_cancel hpos (h.trans hprod.symm)
  · intro h
    rw [h, hprod]

/-- The `ve`-separably derived total coloring produced from permutations `(σV, τV)` of vertices
and `(σE, τE)` of edges (`Definition 16(1)`): sends `σV k ↦ f(τV k)` and `σE s ↦ f(τE s)`. -/
def veDerivedFromQuad {V : Type*} {G : SimpleGraph V} (f : TotalColoring G)
    (σV τV : Equiv.Perm V) (σE τE : Equiv.Perm G.edgeSet) : TotalColoring G where
  vertex v := f.vertex (τV (σV.symm v))
  edge e := f.edge (τE (σE.symm e))

/-- Every quadruple `(σV, τV, σE, τE)` produces the same total coloring as the single pair
`(τV * σV⁻¹, τE * σE⁻¹)` in `permVeTotalColoring`. -/
theorem veDerivedFromQuad_eq_permVeTotalColoring {V : Type*} {G : SimpleGraph V}
    (f : TotalColoring G) (σV τV : Equiv.Perm V) (σE τE : Equiv.Perm G.edgeSet) :
    veDerivedFromQuad f σV τV σE τE =
      permVeTotalColoring f (τV * σV⁻¹) (τE * σE⁻¹) := by
  ext v <;> rfl

/-- Refutation of `Remark 2(2)` (`L1093`): for any finite graph with `p ≥ 2` vertices or `q ≥ 2`
edges and any total coloring `f`, the set of distinct `ve`-separably derived total colorings has
cardinality strictly less than `(p!)^2 * (q!)^2`. -/
theorem remark_two_veDerived_strictly_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (f : TotalColoring G)
    (h2 : 2 ≤ Fintype.card V ∨ 2 ≤ Fintype.card G.edgeSet) :
    (Set.range (fun q : Equiv.Perm V × Equiv.Perm V ×
        Equiv.Perm G.edgeSet × Equiv.Perm G.edgeSet ↦
        veDerivedFromQuad f q.1 q.2.1 q.2.2.1 q.2.2.2)).ncard <
      (Fintype.card V).factorial ^ 2 * (Fintype.card G.edgeSet).factorial ^ 2 := by
  classical
  let φ : Equiv.Perm V × Equiv.Perm G.edgeSet → TotalColoring G :=
    fun p ↦ permVeTotalColoring f p.1 p.2
  have hsub : Set.range (fun q : Equiv.Perm V × Equiv.Perm V ×
        Equiv.Perm G.edgeSet × Equiv.Perm G.edgeSet ↦
        veDerivedFromQuad f q.1 q.2.1 q.2.2.1 q.2.2.2) ⊆ Set.range φ := by
    rintro _ ⟨⟨σV, τV, σE, τE⟩, rfl⟩
    exact ⟨(τV * σV⁻¹, τE * σE⁻¹),
      (veDerivedFromQuad_eq_permVeTotalColoring f σV τV σE τE).symm⟩
  have hle : (Set.range (fun q : Equiv.Perm V × Equiv.Perm V ×
        Equiv.Perm G.edgeSet × Equiv.Perm G.edgeSet ↦
        veDerivedFromQuad f q.1 q.2.1 q.2.2.1 q.2.2.2)).ncard ≤
      (Fintype.card V).factorial * (Fintype.card G.edgeSet).factorial := by
    have hnc := Set.ncard_le_ncard hsub (Set.toFinite (Set.range φ))
    have hcard : (Set.range φ).ncard ≤ Nat.card (Equiv.Perm V × Equiv.Perm G.edgeSet) := by
      rw [← Set.image_univ, ← Set.ncard_univ (Equiv.Perm V × Equiv.Perm G.edgeSet)]
      exact Set.ncard_image_le
    have hprod : Nat.card (Equiv.Perm V × Equiv.Perm G.edgeSet) =
        (Fintype.card V).factorial * (Fintype.card G.edgeSet).factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm]
    omega
  have h2prod : 2 ≤ (Fintype.card V).factorial * (Fintype.card G.edgeSet).factorial := by
    rcases h2 with hp | hq
    · have hp2 : 2 ≤ (Fintype.card V).factorial := by
        simpa [Nat.factorial_two] using Nat.factorial_le hp
      have hq1 : 1 ≤ (Fintype.card G.edgeSet).factorial := Nat.factorial_pos _
      nlinarith
    · have hp1 : 1 ≤ (Fintype.card V).factorial := Nat.factorial_pos _
      have hq2 : 2 ≤ (Fintype.card G.edgeSet).factorial := by
        simpa [Nat.factorial_two] using Nat.factorial_le hq
      nlinarith
  set N := (Fintype.card V).factorial * (Fintype.card G.edgeSet).factorial
  have hsq : N < (Fintype.card V).factorial ^ 2 * (Fintype.card G.edgeSet).factorial ^ 2 := by
    have heq : (Fintype.card V).factorial ^ 2 * (Fintype.card G.edgeSet).factorial ^ 2 = N * N := by
      simp only [N]; ring
    rw [heq]
    nlinarith
  exact lt_of_le_of_lt hle hsq

/-- Canonical bipartite partition `{0, 2, 4}` and `{1, 3, 5}` of `pathGraph 6`. -/
def path6X : Set (Fin 6) := {0, 2, 4}

/-- Second bipartite class `{1, 3, 5}` of `pathGraph 6`. -/
def path6Y : Set (Fin 6) := {1, 3, 5}

/-- `path6Tcl6Counter` (`![1, 6, 3, 7, 5, 6]`) on `pathGraph 6` (`q = 5`): satisfies every
condition of `TCL-6` (`M = 7`), yet exceeds `q + 1 = 6`. -/
def path6Tcl6Counter : TotalColoring (pathGraph 6) :=
  TotalColoring.ofVertex (pathGraph 6) ![1, 6, 3, 7, 5, 6]

/-- `path6Tcl6Counter` satisfies all five `TCL-6` conditions of Definition 7 on `pathGraph 6`. -/
theorem path6Tcl6Counter_satisfies_tcl6 :
    (pathGraph 6).Connected ∧
    (pathGraph 6).edgeSet.ncard = 5 ∧
    SatisfiesTotalCondition (pathGraph 6) path6Tcl6Counter .properVertexLt ∧
    SatisfiesTotalCondition (pathGraph 6) path6Tcl6Counter (.vertexRangeIcc 7) ∧
    SatisfiesTotalCondition (pathGraph 6) path6Tcl6Counter .edgeRangeGraceful ∧
    SatisfiesTotalCondition (pathGraph 6) path6Tcl6Counter .eqEdgeGraceful ∧
    SatisfiesTotalCondition (pathGraph 6) path6Tcl6Counter (.setOrdered path6X path6Y) := by
  have hConn : (pathGraph 6).Connected := (isTree_pathGraph.mpr (by decide : (6 : ℕ) ≠ 0)).connected
  have hq : (pathGraph 6).edgeSet.ncard = 5 := by
    rw [edgeSet_ncard_eq_card_edgeFinset]
    simpa using (isTree_pathGraph.mpr (by decide : (6 : ℕ) ≠ 0)).card_edgeFinset
  refine ⟨hConn, hq, ?_, ?_, ?_, ?_, ?_⟩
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
      change path6Tcl6Counter.edgeVal u v hadj ∈ Set.Icc 1 5
      rw [path6Tcl6Counter, TotalColoring.ofVertex_edgeVal, pathGraph_adj] at *
      fin_cases u <;> fin_cases v <;>
        first | exact absurd hadj (by decide) | decide
    · rintro ⟨h1, h5⟩
      interval_cases n
      · exact ⟨⟨s(4, 5), by decide⟩, by
          change path6Tcl6Counter.edgeVal 4 5 (by decide) = 1
          rw [path6Tcl6Counter, TotalColoring.ofVertex_edgeVal]; decide⟩
      · exact ⟨⟨s(3, 4), by decide⟩, by
          change path6Tcl6Counter.edgeVal 3 4 (by decide) = 2
          rw [path6Tcl6Counter, TotalColoring.ofVertex_edgeVal]; decide⟩
      · exact ⟨⟨s(1, 2), by decide⟩, by
          change path6Tcl6Counter.edgeVal 1 2 (by decide) = 3
          rw [path6Tcl6Counter, TotalColoring.ofVertex_edgeVal]; decide⟩
      · exact ⟨⟨s(2, 3), by decide⟩, by
          change path6Tcl6Counter.edgeVal 2 3 (by decide) = 4
          rw [path6Tcl6Counter, TotalColoring.ofVertex_edgeVal]; decide⟩
      · exact ⟨⟨s(0, 1), by decide⟩, by
          change path6Tcl6Counter.edgeVal 0 1 (by decide) = 5
          rw [path6Tcl6Counter, TotalColoring.ofVertex_edgeVal]; decide⟩
  · rw [satisfiesTotalCondition_eqEdgeGraceful]
    intro u v h
    simp [path6Tcl6Counter]
  · rw [satisfiesTotalCondition_setOrdered]
    refine ⟨⟨⟨Set.disjoint_left.mpr ?_, fun u v huv ↦ ?_⟩, ?_⟩, ?_⟩
    · intro x hx hy
      change x ∈ path6X at hx; change x ∈ path6Y at hy
      fin_cases x <;> simp_all [path6X, path6Y]
    · rw [pathGraph_adj] at huv
      fin_cases u <;> fin_cases v <;>
        first | exact absurd huv (by decide) | simp [path6X, path6Y]
    · ext v; fin_cases v <;> simp [path6X, path6Y]
    · intro x hx y hy
      change x ∈ path6X at hx; change y ∈ path6Y at hy
      simp only [path6X, path6Y, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide

/-- Under the `(g - 1)` shift to `[0, q]`, applying `oddGracefulOfGraceful` to `path6Tcl6Counter`
produces label `11 ≥ 2 * q = 10` at vertex `3`, showing `thmc:more-total-colorings` requires the
`[0, q]` (`[1, q + 1]`) vertex bound of Definition 6(ii) rather than `TCL-6` with arbitrary `M`. -/
theorem path6Tcl6Counter_oddGracefulShift_exceeds :
    oddGracefulOfGraceful path6X path6Y (fun v ↦ path6Tcl6Counter.vertex v - 1) 3 = 11 ∧
      ¬ (11 < 2 * (pathGraph 6).edgeSet.ncard) := by
  have hpart : IsBipartitePartition (pathGraph 6) path6X path6Y := by
    refine ⟨⟨Set.disjoint_left.mpr fun x hx hy ↦ ?_, fun u v huv ↦ ?_⟩, ?_⟩
    · fin_cases x <;> simp_all [path6X, path6Y]
    · rw [pathGraph_adj] at huv
      fin_cases u <;> fin_cases v <;>
        first | exact absurd huv (by decide) | simp [path6X, path6Y]
    · ext v; fin_cases v <;> simp [path6X, path6Y]
  have h3 : (3 : Fin 6) ∈ path6Y := by simp [path6Y]
  have hq : (pathGraph 6).edgeSet.ncard = 5 := by
    rw [edgeSet_ncard_eq_card_edgeFinset]
    simpa using (isTree_pathGraph.mpr (by decide : (6 : ℕ) ≠ 0)).card_edgeFinset
  refine ⟨?_, ?_⟩
  · rw [oddGracefulOfGraceful_right _ hpart h3]
    rfl
  · rw [hq]; omega

end CountingAndScopeErrata

end Papers.arxiv_2205_02477
