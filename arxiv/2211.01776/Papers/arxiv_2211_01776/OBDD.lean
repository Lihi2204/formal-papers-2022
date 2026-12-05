module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans Zantema, "Complexity of Simon's
   problem in classical sense", arXiv:2211.01776, https://arxiv.org/abs/2211.01776. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Foundations.Data.BitString
public import Papers.arxiv_2211_01776.SymmetrySpace
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Circuit.Encoding.Basic
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD

/-!
# Ordered Binary Decision Diagrams (OBDDs), Lemma 2, and Polynomial-Time Reduction

Formalizes the OBDD model, OBDD-to-circuit expansion (`simonarx.tex:294`), Lemma 2
(`lembdd`, `simonarx.tex:308-316`) together with its Case-1 counterexample on unreduced OBDDs
and sharp repair on reduced/non-redundant OBDDs, and Bryant's bottom-up OBDD reduction algorithm
`OBDD.reduce` for Section 4 of Hans Zantema, *"Complexity of Simon's problem in classical sense"*
(`arXiv:2211.01776`).

## Main definitions

* `Papers.arxiv_2211_01776.NodeRef`: node reference in a BDD (leaf `false`/`true` or internal
  node index `Fin k`).
* `Papers.arxiv_2211_01776.OBDD`: ordered binary decision diagram on `n` Boolean variables with
  `m` outputs.
* `Papers.arxiv_2211_01776.OBDD.evalNode`, `Papers.arxiv_2211_01776.OBDD.eval`: semantic
  evaluation of a node and of the full multi-output OBDD.
* `Papers.arxiv_2211_01776.OBDD.IsReduced`, `Papers.arxiv_2211_01776.OBDD.NonRedundant`:
  reducedness (injectivity of node semantics) and non-redundancy.
* `Papers.arxiv_2211_01776.OBDD.toCircuit`: linear-size classical De Morgan circuit expansion
  of an OBDD (`simonarx.tex:294`).
* `Papers.arxiv_2211_01776.rawReduceOBDD`, `Papers.arxiv_2211_01776.OBDD.reduce`: bottom-up
  polynomial-time reduction of any ordered BDD to an equivalent reduced OBDD of size `≤ B.size`.

## Main results

* `Papers.arxiv_2211_01776.lembdd_part1`, `Papers.arxiv_2211_01776.lembdd_part3`:
  parts (1) and (3) of Lemma 2 for all ordered BDDs.
* `Papers.arxiv_2211_01776.lembdd_part2_counterexample`: concrete unreduced `OBDD 2 1`
  witnessing that Lemma 2(2) fails without non-redundancy/reducedness.
* `Papers.arxiv_2211_01776.lembdd_part2_of_nonRedundant`,
  `Papers.arxiv_2211_01776.lembdd_part2_of_isReduced`: sharp repair of Lemma 2(2).
* `Papers.arxiv_2211_01776.OBDD.eval_toCircuit`: semantic equivalence of `OBDD.toCircuit`.
* `Papers.arxiv_2211_01776.OBDD.eval_reduce`, `Papers.arxiv_2211_01776.OBDD.reduce_isReduced`,
  `Papers.arxiv_2211_01776.OBDD.size_reduce_le`: correctness and reducedness of `OBDD.reduce`.
-/

public section

namespace Papers.arxiv_2211_01776

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean

/-! ### OBDD data structure and semantics -/

/-- Reference to a node in a BDD with `k` internal nodes: either a terminal leaf (`false` or
`true`) or an internal node `idx : Fin k`. -/
inductive NodeRef (k : ℕ) : Type
  | leaf (b : Bool)
  | node (idx : Fin k)
  deriving DecidableEq

/-- An **Ordered Binary Decision Diagram (OBDD)** on `n` Boolean variables (`Fin n` ordered by `<`)
with `m` output nodes. Every internal node `i` stores a variable label `var i : Fin n` and
high/low children `hi i`, `lo i` (representing `if x (var i) then hi i else lo i`) strictly
respecting the variable ordering (`var i < var j` along every internal edge). -/
@[ext]
structure OBDD (n m : ℕ) where
  /-- Number of internal decision nodes. -/
  size : ℕ
  /-- Variable label of each internal node. -/
  var : Fin size → Fin n
  /-- High (`true`-branch) child of each internal node. -/
  hi : Fin size → NodeRef size
  /-- Low (`false`-branch) child of each internal node. -/
  lo : Fin size → NodeRef size
  /-- Output node references. -/
  outputs : Fin m → NodeRef size
  /-- Strict ordering along high edges. -/
  hi_lt : ∀ i j, hi i = .node j → var i < var j
  /-- Strict ordering along low edges. -/
  lo_lt : ∀ i j, lo i = .node j → var i < var j

/-- Variable level of a `NodeRef` in `B`: internal nodes have level `(B.var i).val < n`, while
terminal leaves have level `n`. -/
@[expose] def OBDD.level {n m : ℕ} (B : OBDD n m) : NodeRef B.size → ℕ
  | .leaf _ => n
  | .node i => (B.var i).val

@[simp]
theorem OBDD.level_leaf {n m : ℕ} (B : OBDD n m) (b : Bool) : B.level (.leaf b) = n := rfl

@[simp]
theorem OBDD.level_node {n m : ℕ} (B : OBDD n m) (i : Fin B.size) :
    B.level (.node i) = (B.var i).val := rfl

theorem OBDD.level_le {n m : ℕ} (B : OBDD n m) (u : NodeRef B.size) : B.level u ≤ n := by
  cases u with
  | leaf _ => exact le_rfl
  | node i => exact Nat.le_of_lt (B.var i).isLt

theorem OBDD.level_hi_gt {n m : ℕ} (B : OBDD n m) (i : Fin B.size) :
    (B.var i).val < B.level (B.hi i) := by
  cases h : B.hi i with
  | leaf _ => exact (B.var i).isLt
  | node j => exact B.hi_lt i j h

theorem OBDD.level_lo_gt {n m : ℕ} (B : OBDD n m) (i : Fin B.size) :
    (B.var i).val < B.level (B.lo i) := by
  cases h : B.lo i with
  | leaf _ => exact (B.var i).isLt
  | node j => exact B.lo_lt i j h

/-- Semantic evaluation of a node `u` of an OBDD `B` on input `x : BitString n`. -/
def OBDD.evalNode {n m : ℕ} (B : OBDD n m) (x : BitString n) : NodeRef B.size → Bool
  | .leaf b => b
  | .node i =>
    if x (B.var i) then
      B.evalNode x (B.hi i)
    else
      B.evalNode x (B.lo i)
termination_by u => n - B.level u
decreasing_by
  · have h1 := B.level_hi_gt i
    have _ := (B.var i).isLt
    simp only [OBDD.level] at h1 ⊢
    omega
  · have h1 := B.level_lo_gt i
    have _ := (B.var i).isLt
    simp only [OBDD.level] at h1 ⊢
    omega

@[simp]
theorem OBDD.evalNode_leaf {n m : ℕ} (B : OBDD n m) (x : BitString n) (b : Bool) :
    B.evalNode x (.leaf b) = b := by
  rw [OBDD.evalNode]

theorem OBDD.evalNode_node {n m : ℕ} (B : OBDD n m) (x : BitString n) (i : Fin B.size) :
    B.evalNode x (.node i) =
      if x (B.var i) then B.evalNode x (B.hi i) else B.evalNode x (B.lo i) := by
  rw [OBDD.evalNode]

/-- Multi-output Boolean function `BitString n → BitString m` represented by `B`. -/
@[expose] def OBDD.eval {n m : ℕ} (B : OBDD n m) (x : BitString n) : BitString m :=
  fun o => B.evalNode x (B.outputs o)

theorem OBDD.eval_apply {n m : ℕ} (B : OBDD n m) (x : BitString n) (o : Fin m) :
    B.eval x o = B.evalNode x (B.outputs o) := rfl

/-- An OBDD is **reduced** (an ROBDD) if no two distinct node references represent the same
Boolean function (`simonarx.tex:245-246`). -/
@[expose] def OBDD.IsReduced {n m : ℕ} (B : OBDD n m) : Prop :=
  Function.Injective (fun u : NodeRef B.size => fun x : BitString n => B.evalNode x u)

/-- An OBDD is **non-redundant** if no internal node has semantically identical high and low
branches. -/
def OBDD.NonRedundant {n m : ℕ} (B : OBDD n m) : Prop :=
  ∀ i : Fin B.size, ∃ x : BitString n, B.evalNode x (B.hi i) ≠ B.evalNode x (B.lo i)

/-- Every reduced OBDD is non-redundant. -/
theorem OBDD.IsReduced.nonRedundant {n m : ℕ} {B : OBDD n m} (hR : B.IsReduced) :
    B.NonRedundant := by
  intro i
  by_contra hall
  push Not at hall
  have hEq : (fun x : BitString n => B.evalNode x (.node i)) =
      (fun x : BitString n => B.evalNode x (B.hi i)) := by
    funext x
    rw [OBDD.evalNode_node, hall x, ite_self]
  have hnode := hR hEq
  have hlt := B.level_hi_gt i
  rw [← hnode, OBDD.level] at hlt
  exact Nat.lt_irrefl _ hlt

/-- `B.evalNode x u` depends only on input coordinates `k` with `B.level u ≤ k.val`. -/
theorem OBDD.evalNode_eq_of_eq_above {n m : ℕ} (B : OBDD n m) :
    ∀ (u : NodeRef B.size) (x y : BitString n),
      (∀ k : Fin n, B.level u ≤ k.val → x k = y k) →
      B.evalNode x u = B.evalNode y u := by
  intro u
  induction hn : n - B.level u using Nat.strong_induction_on generalizing u with
  | ind d ih =>
    intro x y hxy
    cases u with
    | leaf b => simp
    | node i =>
      rw [OBDD.evalNode_node, OBDD.evalNode_node]
      have hvar : x (B.var i) = y (B.var i) := hxy (B.var i) (le_refl _)
      rw [hvar]
      split_ifs
      · have hgt := B.level_hi_gt i
        have hlt : n - B.level (B.hi i) < d := by
          rw [← hn]; simp only [OBDD.level] at hgt ⊢; have := (B.var i).isLt; omega
        exact ih _ hlt _ rfl x y fun k hk => hxy k (le_trans (le_of_lt hgt) hk)
      · have hgt := B.level_lo_gt i
        have hlt : n - B.level (B.lo i) < d := by
          rw [← hn]; simp only [OBDD.level] at hgt ⊢; have := (B.var i).isLt; omega
        exact ih _ hlt _ rfl x y fun k hk => hxy k (le_trans (le_of_lt hgt) hk)

/-- Updating a coordinate strictly below `B.level u` does not change `B.evalNode x u`. -/
theorem OBDD.evalNode_update_lt {n m : ℕ} (B : OBDD n m) (u : NodeRef B.size)
    (x : BitString n) (k : Fin n) (b : Bool) (hk : k.val < B.level u) :
    B.evalNode (Function.update x k b) u = B.evalNode x u := by
  refine B.evalNode_eq_of_eq_above u _ _ fun j hj => ?_
  have hne : j ≠ k := fun h => by subst h; omega
  simp [Function.update, hne]

/-- In a non-redundant OBDD, every internal node `i` genuinely depends on its variable `B.var i`. -/
theorem OBDD.evalNode_depends_of_nonRedundant {n m : ℕ} {B : OBDD n m} (hNR : B.NonRedundant)
    (i : Fin B.size) :
    ∃ x : BitString n,
      B.evalNode (Function.update x (B.var i) true) (.node i) ≠
      B.evalNode (Function.update x (B.var i) false) (.node i) := by
  obtain ⟨x, hx⟩ := hNR i
  refine ⟨x, ?_⟩
  rw [OBDD.evalNode_node, OBDD.evalNode_node]
  simp only [Function.update_self, ↓reduceIte, Bool.false_eq_true]
  rw [B.evalNode_update_lt _ _ _ _ (B.level_hi_gt i),
    B.evalNode_update_lt _ _ _ _ (B.level_lo_gt i)]
  exact hx

/-! ### Lemma 2 (`lembdd`, `simonarx.tex:308-316`) + Case-1 counterexample & repair -/

/-- **Lemma 2(1) (`lembdd`, `simonarx.tex:312`)**: For any two nodes `u, v` of an OBDD `B`,
`V(u, v) = V(v, u)`. -/
theorem lembdd_part1 {n m : ℕ} (B : OBDD n m) (u v : NodeRef B.size) :
    shiftSet (fun x => B.evalNode x u) (fun x => B.evalNode x v) =
      shiftSet (fun x => B.evalNode x v) (fun x => B.evalNode x u) :=
  shiftSet_symm _ _

/-- **Case-1 counterexample to unreduced Lemma 2(2) (`simonarx.tex:313`)**: There exists an
ordered (unreduced) BDD on 2 variables (`p_0 < p_1`) with two internal nodes labeled by distinct
variables (`var 0 = 0 ≠ 1 = var 1`) whose shift set `V(T, U)` is nonempty (`0 ∈ V(T, U)`). -/
theorem lembdd_part2_counterexample :
    ∃ (B : OBDD 2 1) (i j : Fin B.size),
      B.var i ≠ B.var j ∧
      (shiftSet (fun x => B.evalNode x (.node i))
        (fun x => B.evalNode x (.node j))).Nonempty := by
  let B : OBDD 2 1 :=
    { size := 2
      var := fun i => i
      hi := fun i => if i.val = 0 then .node ⟨1, by omega⟩ else .leaf true
      lo := fun i => if i.val = 0 then .node ⟨1, by omega⟩ else .leaf false
      outputs := fun _ => .node ⟨0, by omega⟩
      hi_lt := fun i j h => by
        fin_cases i
        · simp only [↓reduceIte, NodeRef.node.injEq] at h
          subst h; decide
        · simp only [↓reduceIte, reduceCtorEq] at h
      lo_lt := fun i j h => by
        fin_cases i
        · simp only [↓reduceIte, NodeRef.node.injEq] at h
          subst h; decide
        · simp only [↓reduceIte, reduceCtorEq] at h }
  refine ⟨B, ⟨0, by simp [B]⟩, ⟨1, by simp [B]⟩, by decide, ⟨0, ?_⟩⟩
  rw [mem_shiftSet_iff]
  intro x
  rw [add_zero, OBDD.evalNode_node]
  simp [B]

/-- **Sharp repair of Lemma 2(2) (`simonarx.tex:313`)**: In any **non-redundant** OBDD, two nodes
at distinct levels (in particular, two internal nodes labeled by distinct variables, or an internal
node and a leaf) have empty shift set `V(u, v) = ∅`. -/
theorem lembdd_part2_of_nonRedundant {n m : ℕ} {B : OBDD n m} (hNR : B.NonRedundant)
    {u v : NodeRef B.size} (hlevel : B.level u ≠ B.level v) :
    shiftSet (fun x => B.evalNode x u) (fun x => B.evalNode x v) = ∅ := by
  suffices hlt : ∀ {a b : NodeRef B.size}, B.level a < B.level b →
      shiftSet (fun x => B.evalNode x a) (fun x => B.evalNode x b) = ∅ by
    rcases lt_or_gt_of_ne hlevel with h | h
    · exact hlt h
    · rw [shiftSet_symm]; exact hlt h
  intro a b hab
  cases a with
  | leaf _ =>
    have hle := B.level_le b
    rw [show B.level (.leaf _) = n from rfl] at hab
    omega
  | node i =>
    rw [Set.eq_empty_iff_forall_notMem]
    intro s hs
    rw [mem_shiftSet_iff] at hs
    obtain ⟨x, hx⟩ := B.evalNode_depends_of_nonRedundant hNR i
    apply hx
    rw [hs (Function.update x (B.var i) true), hs (Function.update x (B.var i) false)]
    have heq : Function.update x (B.var i) true + s =
        Function.update (Function.update x (B.var i) false + s) (B.var i)
          (xor true (s (B.var i))) := by
      ext k
      by_cases hk : k = B.var i
      · subst hk; simp [Pi.add_apply, Bool.add_eq_xor]
      · simp [Pi.add_apply, Function.update, hk]
    rw [heq, B.evalNode_update_lt b _ (B.var i) _ hab]

/-- **Lemma 2(2) for reduced OBDDs (`simonarx.tex:313`)**: In any reduced OBDD (ROBDD), nodes at
distinct levels have empty shift set `V(u, v) = ∅`. -/
theorem lembdd_part2_of_isReduced {n m : ℕ} {B : OBDD n m} (hR : B.IsReduced)
    {u v : NodeRef B.size} (hlevel : B.level u ≠ B.level v) :
    shiftSet (fun x => B.evalNode x u) (fun x => B.evalNode x v) = ∅ :=
  lembdd_part2_of_nonRedundant hR.nonRedundant hlevel

/-- **Lemma 2(3) (`lembdd`, `simonarx.tex:314`)**: If `s ∈ V(u, v)`, then `V(u) = V(v)` (as
`𝔽₂`-subspaces) and `V(u, v) = s + V(u)`. -/
theorem lembdd_part3 {n m : ℕ} (B : OBDD n m) {u v : NodeRef B.size} {s : BitString n}
    (hs : s ∈ shiftSet (fun x => B.evalNode x u) (fun x => B.evalNode x v)) :
    symmetrySubspace (fun x => B.evalNode x u) = symmetrySubspace (fun x => B.evalNode x v) ∧
      shiftSet (fun x => B.evalNode x u) (fun x => B.evalNode x v) =
        (fun t => s + t) '' symmetrySet (fun x => B.evalNode x u) := by
  refine ⟨?_, shiftSet_eq_coset hs⟩
  ext w
  rw [mem_symmetrySubspace_iff, mem_symmetrySubspace_iff]
  have heq := symmetrySet_eq_of_mem_shiftSet hs
  simpa only [mem_symmetrySet_iff] using Set.ext_iff.mp heq (zmod2ToBitString w)

/-! ### Linear-size OBDD-to-circuit expansion (`simonarx.tex:294`) -/

/-- Base gates for `OBDD.toCircuit`: `false` at wire `n`, `true` at wire `n + 1`, and `¬x_i` at
wire `n + 2 + i` for `i < n`. -/
private def toCircuitBaseGates (n : ℕ) : List (Op × List ℕ) :=
  [(.const false, []), (.const true, [])] ++ (List.range n).map fun i => (.not, [i])

/-- Expand one OBDD node `i` with variable `v` and child wires `wH, wL` into the 3-gate formula
`(¬p_v ∨ A) ∧ (p_v ∨ B)` (`simonarx.tex:294`). -/
private def toCircuitNodeGates (n v wH wL wBase : ℕ) : List (Op × List ℕ) :=
  [(.or, [n + 2 + v, wH]), (.or, [v, wL]), (.and, [wBase, wBase + 1])]

/-- State `(gates, wireMap)` of the bottom-up OBDD-to-circuit compiler, where `wireMap` maps
`0 ↦ n` (`false`), `1 ↦ n + 1` (`true`), and `i + 2 ↦` output wire of internal node `i`. -/
private def toCircuitStep {n m : ℕ} (B : OBDD n m) (v : ℕ)
    (st : List (Op × List ℕ) × List ℕ) (i : ℕ) : List (Op × List ℕ) × List ℕ :=
  if h : i < B.size then
    let idx : Fin B.size := ⟨i, h⟩
    if (B.var idx).val = v then
      let wH := match B.hi idx with
        | .leaf false => n
        | .leaf true => n + 1
        | .node j => st.2.getD (j.val + 2) n
      let wL := match B.lo idx with
        | .leaf false => n
        | .leaf true => n + 1
        | .node j => st.2.getD (j.val + 2) n
      let wBase := n + st.1.length
      (st.1 ++ toCircuitNodeGates n v wH wL wBase, st.2.set (i + 2) (wBase + 2))
    else st
  else st

private def toCircuitBuild {n m : ℕ} (B : OBDD n m) : List (Op × List ℕ) × List ℕ :=
  let initMap : List ℕ := [n, n + 1] ++ List.replicate B.size n
  ((List.range n).reverse).foldl
    (fun st v => (List.range B.size).foldl (toCircuitStep B v) st)
    (toCircuitBaseGates n, initMap)

private def toCircuitCode {n m : ℕ} (B : OBDD n m) : List (Op × List ℕ) × List ℕ :=
  let st := toCircuitBuild B
  let outs := (List.finRange m).map fun o =>
    match B.outputs o with
    | .leaf false => n
    | .leaf true => n + 1
    | .node j => st.2.getD (j.val + 2) n
  (st.1, outs)

/-- Invariant of the bottom-up OBDD-to-circuit compiler at level `v` and index `i`. -/
private def ToCircuitInv {n m : ℕ} (B : OBDD n m) (v i : ℕ)
    (st : List (Op × List ℕ) × List ℕ) : Prop :=
  Program.IsCodeFrom signature n 0 st.1 ∧
  n + 2 ≤ st.1.length ∧
  st.2.length = B.size + 2 ∧
  (∀ r, st.2.getD r 0 < n + st.1.length) ∧
  (∀ x : BitString n,
    let V := evalCode interpretation false (List.ofFn x) st.1
    V.getD n false = false ∧
    V.getD (n + 1) false = true ∧
    (∀ k : Fin n, V.getD (n + 2 + k.val) false = !x k) ∧
    (∀ j : Fin B.size, (v < (B.var j).val ∨ ((B.var j).val = v ∧ j.val < i)) →
      V.getD (st.2.getD (j.val + 2) n) false = B.evalNode x (.node j)))

private theorem toCircuitBase_inv {n m : ℕ} (B : OBDD n m) :
    ToCircuitInv B n 0 (toCircuitBaseGates n, [n, n + 1] ++ List.replicate B.size n) := by
  have hcode : Program.IsCodeFrom signature n 0 (toCircuitBaseGates n) := by
    unfold toCircuitBaseGates
    rw [Program.isCodeFrom_append]
    refine ⟨?_, ?_⟩
    · exact ⟨⟨rfl, nofun⟩, ⟨rfl, nofun⟩, trivial⟩
    · have hnot : ∀ k ≤ n,
          Program.IsCodeFrom signature n 2 ((List.range k).map fun i => (Op.not, [i])) := by
        intro k hk
        induction k with
        | zero => exact trivial
        | succ k ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, Program.isCodeFrom_append]
          refine ⟨ih (by omega), ?_⟩
          simp only [List.length_map, List.length_range]
          exact ⟨⟨rfl, fun i hi => by rw [List.mem_singleton.mp hi]; omega⟩, trivial⟩
      exact hnot n le_rfl
  have hlen : (toCircuitBaseGates n).length = n + 2 := by
    simp [toCircuitBaseGates]
  refine ⟨hcode, by dsimp only; omega, by simp, fun r => ?_, fun x => ?_⟩
  · dsimp only
    have hmem : ([n, n + 1] ++ List.replicate B.size n).getD r 0 ≤ n + 1 := by
      by_cases hr : r < ([n, n + 1] ++ List.replicate B.size n).length
      · rw [List.getD_eq_getElem _ _ hr]
        by_cases h0 : r = 0
        · subst h0; simp
        · by_cases h1 : r = 1
          · subst h1; simp
          · rw [List.getElem_append_right (by simp; omega)]
            simp
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hr)]; omega
    omega
  · set V := evalCode interpretation false (List.ofFn x) (toCircuitBaseGates n)
    have hV : V = (List.ofFn x ++ [false, true]) ++ List.ofFn (fun k : Fin n => !x k) := by
      unfold V toCircuitBaseGates
      rw [evalCode_append]
      have h01 : evalCode interpretation false (List.ofFn x)
          [(.const false, []), (.const true, [])] = List.ofFn x ++ [false, true] := by
        have hConst (b : Bool) (W : List Bool) :
            evalCodeStep interpretation false (W, (Op.const b, [])) = W ++ [b] := rfl
        simp only [evalCode, List.foldl_cons, List.foldl_nil, hConst, List.append_assoc,
          List.cons_append, List.nil_append]
      rw [h01]
      have hstep : ∀ k ≤ n,
          evalCode interpretation false (List.ofFn x ++ [false, true])
            ((List.range k).map fun i => (Op.not, [i])) =
          (List.ofFn x ++ [false, true]) ++
            (List.range k).map fun i => if h : i < n then !x ⟨i, h⟩ else false := by
        intro k hk
        induction k with
        | zero => simp [evalCode]
        | succ k ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, evalCode_append_singleton,
            ih (by omega), List.map_append, List.map_singleton, List.append_assoc]
          congr 1
          have h1 : k < (List.ofFn x).length := by simp; omega
          have hnot : interpretation .not
              (fun a : Fin 1 => ([k][a.val]?.elim false
                (((List.ofFn x ++ [false, true]) ++
                  (List.range k).map fun i => if h : i < n then !x ⟨i, h⟩ else false).getD ·
                  false))) =
              !(((List.ofFn x ++ [false, true]) ++
                (List.range k).map fun i => if h : i < n then !x ⟨i, h⟩ else false).getD k
                false) := rfl
          rw [hnot]
          simp only [List.getD_append _ _ _ _ (show k < (List.ofFn x ++ [false, true]).length by
              simp; omega),
            List.getD_append _ _ _ _ h1, List.getD_eq_getElem _ _ h1, List.getElem_ofFn,
            show k < n by omega, ↓reduceDIte]
      rw [hstep n le_rfl]
      congr 1
      apply List.ext_getElem (by simp)
      intro i hi hi'
      simp only [List.length_ofFn] at hi'
      simp [hi']
    rw [hV]
    refine ⟨?_, ?_, ?_, fun j hj => by have := (B.var j).isLt; omega⟩
    · rw [List.getD_append _ _ _ _ (by simp), List.getD_append_right _ _ _ _ (by simp)]
      simp
    · rw [List.getD_append _ _ _ _ (by simp), List.getD_append_right _ _ _ _ (by simp)]
      simp
    · intro k
      rw [List.getD_append_right _ _ _ _ (by simp)]
      simp only [List.length_append, List.length_ofFn, List.length_cons, List.length_nil]
      rw [show n + 2 + k.val - (n + 2) = k.val by omega,
        List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem toCircuitStep_preserves {n m : ℕ} (B : OBDD n m) (v i : ℕ)
    (st : List (Op × List ℕ) × List ℕ) (hinv : ToCircuitInv B v i st) :
    ToCircuitInv B v (i + 1) (toCircuitStep B v st i) := by
  obtain ⟨hcode, hlenBase, hlen2, hlt2, hsem⟩ := hinv
  unfold toCircuitStep
  by_cases hi : i < B.size
  · simp only [hi, ↓reduceDIte]
    set idx : Fin B.size := ⟨i, hi⟩
    by_cases hvar : (B.var idx).val = v
    · simp only [hvar, ↓reduceIte]
      set wH := match B.hi idx with
        | .leaf false => n | .leaf true => n + 1 | .node j => st.2.getD (j.val + 2) n
      set wL := match B.lo idx with
        | .leaf false => n | .leaf true => n + 1 | .node j => st.2.getD (j.val + 2) n
      set wBase := n + st.1.length
      have hvlt : v < n := by rw [← hvar]; exact (B.var idx).isLt
      have hwH_lt : wH < wBase := by
        cases hh : B.hi idx with
        | leaf b =>
          cases b <;> simp only [wH, hh, wBase] <;> linarith
        | node j =>
          simp only [wH, hh, wBase]
          have hlt := hlt2 (j.val + 2)
          have hle : j.val + 2 < st.2.length := by omega
          rwa [List.getD_eq_getElem st.2 0 hle, ← List.getD_eq_getElem st.2 n hle] at hlt
      have hwL_lt : wL < wBase := by
        cases hl : B.lo idx with
        | leaf b =>
          cases b <;> simp only [wL, hl, wBase] <;> linarith
        | node j =>
          simp only [wL, hl, wBase]
          have hlt := hlt2 (j.val + 2)
          have hle : j.val + 2 < st.2.length := by omega
          rwa [List.getD_eq_getElem st.2 0 hle, ← List.getD_eq_getElem st.2 n hle] at hlt
      have hcode' : Program.IsCodeFrom signature n 0
          (st.1 ++ toCircuitNodeGates n v wH wL wBase) := by
        rw [Program.isCodeFrom_append]
        refine ⟨hcode, ?_⟩
        unfold toCircuitNodeGates
        rw [Nat.zero_add]
        refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, trivial⟩ <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
            wBase] <;>
          omega
      refine ⟨hcode', by simp [toCircuitNodeGates]; omega, by simp [hlen2],
        fun r => ?_, fun x => ?_⟩
      · simp only [List.length_append, toCircuitNodeGates, List.length_cons, List.length_nil]
        by_cases hr : r = i + 2
        · subst hr
          rw [List.getD_eq_getElem _ _ (by simp [hlen2]; omega), List.getElem_set_self]
          omega
        · by_cases hrlt : r < st.2.length
          · rw [List.getD_eq_getElem _ _ (by simp [hrlt]), List.getElem_set_ne (Ne.symm hr),
              ← List.getD_eq_getElem st.2 0 hrlt]
            have := hlt2 r; omega
          · rw [List.getD_eq_default _ _ (by simp; omega)]; omega
      · obtain ⟨h0, h1, hnot, hj⟩ := hsem x
        set V := evalCode interpretation false (List.ofFn x) st.1
        have hlenV : V.length = wBase := by
          rw [length_evalCode, List.length_ofFn]
        set V' := evalCode interpretation false (List.ofFn x)
          (st.1 ++ toCircuitNodeGates n v wH wL wBase)
        have hpref : V <+: V' := by
          unfold V'
          rw [evalCode_append]
          exact prefix_evalCode ..
        have hget : ∀ p < wBase, V'.getD p false = V.getD p false := fun p hp => by
          have hpV : p < V.length := by omega
          have hpV' : p < V'.length := Nat.lt_of_lt_of_le hpV hpref.length_le
          rw [List.getD_eq_getElem _ _ hpV', ← hpref.getElem hpV, ← List.getD_eq_getElem _ _ hpV]
        have hV'eq : V' = V ++ [(!x ⟨v, hvlt⟩ || V.getD wH false), (x ⟨v, hvlt⟩ || V.getD wL false),
            (!x ⟨v, hvlt⟩ || V.getD wH false) && (x ⟨v, hvlt⟩ || V.getD wL false)] := by
          have hstep : evalCode interpretation false V (toCircuitNodeGates n v wH wL wBase) =
              V ++ [(!x ⟨v, hvlt⟩ || V.getD wH false), (x ⟨v, hvlt⟩ || V.getD wL false),
                (!x ⟨v, hvlt⟩ || V.getD wH false) && (x ⟨v, hvlt⟩ || V.getD wL false)] := by
            have hOr (a b : ℕ) (W : List Bool) :
                evalCodeStep interpretation false (W, (Op.or, [a, b])) =
                  W ++ [W.getD a false || W.getD b false] := rfl
            have hAnd (a b : ℕ) (W : List Bool) :
                evalCodeStep interpretation false (W, (Op.and, [a, b])) =
                  W ++ [W.getD a false && W.getD b false] := rfl
            simp only [toCircuitNodeGates, evalCode, List.foldl_cons, List.foldl_nil,
              hOr, hAnd, List.append_assoc, List.cons_append, List.nil_append]
            have hvV : v < V.length := by omega
            have hx_pref : List.ofFn x <+: V := prefix_evalCode ..
            have hxv : V.getD v false = x ⟨v, hvlt⟩ := by
              have hvx : v < (List.ofFn x).length := by simp [hvlt]
              rw [List.getD_eq_getElem _ _ hvV, ← hx_pref.getElem hvx, List.getElem_ofFn]
            have hnotv : V.getD (n + 2 + v) false = !x ⟨v, hvlt⟩ := hnot ⟨v, hvlt⟩
            have hVlen : wBase = V.length := hlenV.symm
            simp only [hVlen, List.getD_append _ _ _ _ hvV,
              List.getD_append _ _ _ _ (by omega : wL < V.length),
              List.getD_append_right _ _ _ _ (show V.length ≤ V.length from le_rfl),
              List.getD_append_right _ _ _ _ (show V.length ≤ V.length + 1 from by omega),
              Nat.sub_self, Nat.add_sub_cancel_left, List.getD_cons_zero, List.getD_cons_succ,
              hxv, hnotv]
          unfold V'
          rw [evalCode_append]
          exact hstep
        refine ⟨by rw [hget n (by omega), h0], by rw [hget (n + 1) (by omega), h1],
          fun k => by rw [hget (n + 2 + k.val) (by omega), hnot k], fun j hcond => ?_⟩
        by_cases hji : j.val = i
        · have hjidx : j = idx := Fin.ext hji
          subst hjidx
          rw [List.getD_eq_getElem (st.2.set (i + 2) (wBase + 2)) n (by simp [hlen2]),
            List.getElem_set_self, hV'eq, List.getD_append_right _ _ _ _ (by omega),
            show wBase + 2 - V.length = 2 by omega, List.getD_cons_succ, List.getD_cons_succ,
            List.getD_cons_zero, OBDD.evalNode_node]
          have hvar_eq : B.var idx = ⟨v, hvlt⟩ := Fin.ext hvar
          rw [hvar_eq]
          have hEvalH : V.getD wH false = B.evalNode x (B.hi idx) := by
            cases hh : B.hi idx with
            | leaf b =>
              cases b
              · simpa [wH, hh] using h0
              · simpa [wH, hh] using h1
            | node j' =>
              simp only [wH, hh]
              exact hj j' (Or.inl (by rw [← hvar]; exact B.hi_lt idx j' hh))
          have hEvalL : V.getD wL false = B.evalNode x (B.lo idx) := by
            cases hl : B.lo idx with
            | leaf b =>
              cases b
              · simpa [wL, hl] using h0
              · simpa [wL, hl] using h1
            | node j' =>
              simp only [wL, hl]
              exact hj j' (Or.inl (by rw [← hvar]; exact B.lo_lt idx j' hl))
          rw [hEvalH, hEvalL]
          cases x ⟨v, hvlt⟩ <;> simp
        · have hne : j.val + 2 ≠ i + 2 := by omega
          have hlt_j : j.val + 2 < st.2.length := by omega
          rw [List.getD_eq_getElem (st.2.set (i + 2) (wBase + 2)) n (by simp [hlt_j]),
            List.getElem_set_ne (Ne.symm hne), ← List.getD_eq_getElem st.2 n hlt_j]
          have hwlt : st.2.getD (j.val + 2) n < wBase := by
            have hlt := hlt2 (j.val + 2)
            rwa [List.getD_eq_getElem st.2 0 hlt_j, ← List.getD_eq_getElem st.2 n hlt_j] at hlt
          rw [hget _ hwlt]
          exact hj j (by
            rcases hcond with hgt | ⟨heq, hlt⟩
            · exact Or.inl hgt
            · exact Or.inr ⟨heq, by omega⟩)
    · simp only [hvar, ↓reduceIte]
      refine ⟨hcode, hlenBase, hlen2, hlt2, fun x => ?_⟩
      obtain ⟨h0, h1, hnot, hj⟩ := hsem x
      refine ⟨h0, h1, hnot, fun j hcond => hj j ?_⟩
      rcases hcond with hgt | ⟨heq, hji⟩
      · exact Or.inl hgt
      · by_cases hji' : j.val = i
        · have hjeq : j = idx := Fin.ext hji'
          exact absurd (by rwa [← hjeq]) hvar
        · exact Or.inr ⟨heq, by omega⟩
  · simp only [hi, ↓reduceDIte]
    refine ⟨hcode, hlenBase, hlen2, hlt2, fun x => ?_⟩
    obtain ⟨h0, h1, hnot, hj⟩ := hsem x
    refine ⟨h0, h1, hnot, fun j hcond => hj j ?_⟩
    rcases hcond with hgt | ⟨heq, _⟩
    · exact Or.inl hgt
    · exact Or.inr ⟨heq, by omega⟩

private theorem toCircuitLevel_preserves {n m : ℕ} (B : OBDD n m) (v : ℕ)
    (st : List (Op × List ℕ) × List ℕ)
    (hinv : ToCircuitInv B v 0 st) :
    ToCircuitInv B v B.size ((List.range B.size).foldl (toCircuitStep B v) st) := by
  have hfold : ∀ k ≤ B.size,
      ToCircuitInv B v k ((List.range k).foldl (toCircuitStep B v) st) := by
    intro k hk
    induction k with
    | zero => simpa only [List.range_zero, List.foldl_nil] using hinv
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact toCircuitStep_preserves B v k _ (ih (by omega))
  exact hfold B.size le_rfl

private theorem toCircuitBuild_inv {n m : ℕ} (B : OBDD n m) :
    Program.IsCodeFrom signature n 0 (toCircuitBuild B).1 ∧
    n + 2 ≤ (toCircuitBuild B).1.length ∧
    (toCircuitBuild B).2.length = B.size + 2 ∧
    (∀ r, (toCircuitBuild B).2.getD r 0 < n + (toCircuitBuild B).1.length) ∧
    (∀ x : BitString n,
      let V := evalCode interpretation false (List.ofFn x) (toCircuitBuild B).1
      V.getD n false = false ∧ V.getD (n + 1) false = true ∧
      (∀ k : Fin n, V.getD (n + 2 + k.val) false = !x k) ∧
      (∀ j : Fin B.size,
        V.getD ((toCircuitBuild B).2.getD (j.val + 2) n) false = B.evalNode x (.node j))) := by
  unfold toCircuitBuild
  have hrev : ∀ k ≤ n,
      let st := ((List.range n).reverse.take k).foldl
        (fun st v => (List.range B.size).foldl (toCircuitStep B v) st)
        (toCircuitBaseGates n, [n, n + 1] ++ List.replicate B.size n)
      Program.IsCodeFrom signature n 0 st.1 ∧ n + 2 ≤ st.1.length ∧
        st.2.length = B.size + 2 ∧ (∀ r, st.2.getD r 0 < n + st.1.length) ∧
        (∀ x : BitString n,
          let V := evalCode interpretation false (List.ofFn x) st.1
          V.getD n false = false ∧ V.getD (n + 1) false = true ∧
          (∀ k' : Fin n, V.getD (n + 2 + k'.val) false = !x k') ∧
          (∀ j : Fin B.size, n - k ≤ (B.var j).val →
            V.getD (st.2.getD (j.val + 2) n) false = B.evalNode x (.node j))) := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.take_zero, List.foldl_nil, Nat.sub_zero]
      obtain ⟨hc, hb, hl, hlt, hsem⟩ := toCircuitBase_inv B
      refine ⟨hc, hb, hl, hlt, fun x => ?_⟩
      obtain ⟨h0, h1, hnot, _⟩ := hsem x
      exact ⟨h0, h1, hnot, fun j hj => absurd (B.var j).isLt (Nat.not_lt.mpr hj)⟩
    | succ k ih =>
      have htake : (List.range n).reverse.take (k + 1) =
          (List.range n).reverse.take k ++ [n - 1 - k] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        congr 1; simp [List.getElem_reverse]
      dsimp only
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st_k := ((List.range n).reverse.take k).foldl
        (fun st v => (List.range B.size).foldl (toCircuitStep B v) st)
        (toCircuitBaseGates n, [n, n + 1] ++ List.replicate B.size n)
      obtain ⟨hc, hb, hl, hlt, hsem⟩ := ih (by omega)
      have hprev : ToCircuitInv B (n - 1 - k) 0 st_k := by
        refine ⟨hc, hb, hl, hlt, fun x => ?_⟩
        obtain ⟨h0, h1, hnot, hj⟩ := hsem x
        exact ⟨h0, h1, hnot, fun j hcond => hj j (by rcases hcond with hgt | ⟨_, hlt'⟩ <;> omega)⟩
      obtain ⟨hc', hb', hl', hlt', hsem'⟩ := toCircuitLevel_preserves B (n - 1 - k) st_k hprev
      refine ⟨hc', hb', hl', hlt', fun x => ?_⟩
      obtain ⟨h0, h1, hnot, hj⟩ := hsem' x
      refine ⟨h0, h1, hnot, fun j hle => hj j ?_⟩
      have hle' : n - 1 - k ≤ (B.var j).val := by omega
      rcases eq_or_lt_of_le hle' with heq | hlt''
      · exact Or.inr ⟨heq.symm, j.isLt⟩
      · exact Or.inl hlt''
  have hfinal := hrev n le_rfl
  have htl : (List.range n).reverse.take n = (List.range n).reverse := by
    simpa only [List.length_reverse, List.length_range] using
      List.take_length (l := (List.range n).reverse)
  dsimp only at hfinal
  rw [htl] at hfinal
  simpa only [Nat.sub_self, Nat.zero_le, forall_true_left] using hfinal

private theorem isSome_ofCode_toCircuitCode {n m : ℕ} (B : OBDD n m) :
    (Circuit.ofCode n m (toCircuitCode B) : Option (Circuit signature n m)).isSome := by
  obtain ⟨hcode, hlenBase, hlen2, hlt2, _⟩ := toCircuitBuild_inv B
  rw [Circuit.isSome_ofCode_iff]
  refine ⟨hcode, by simp [toCircuitCode], fun i hi => ?_⟩
  simp only [toCircuitCode, List.mem_map, List.mem_finRange, true_and] at hi
  obtain ⟨o, rfl⟩ := hi
  simp only [toCircuitCode]
  cases ho : B.outputs o with
  | leaf b => cases b <;> dsimp only <;> linarith
  | node j =>
    dsimp only
    have hle : j.val + 2 < (toCircuitBuild B).2.length := by omega
    have hlt := hlt2 (j.val + 2)
    rwa [List.getD_eq_getElem _ _ hle, ← List.getD_eq_getElem _ _ hle] at hlt

/-- Linear-size classical De Morgan circuit expansion of an OBDD `B`, expanding each internal node
`p(A, B)` to `(¬p ∨ A) ∧ (p ∨ B)` (`simonarx.tex:294`). -/
def OBDD.toCircuit {n m : ℕ} (B : OBDD n m) : Circuit signature n m :=
  (Circuit.ofCode n m (toCircuitCode B)).get (isSome_ofCode_toCircuitCode B)

/-- **Semantic correctness of `OBDD.toCircuit` (`simonarx.tex:294`)**: the expanded De Morgan
circuit evaluates identically to `B` on every input. -/
theorem OBDD.eval_toCircuit {n m : ℕ} (B : OBDD n m) (x : BitString n) :
    B.toCircuit.eval interpretation x = B.eval x := by
  have hcode : B.toCircuit.code = toCircuitCode B :=
    Circuit.code_of_ofCode_eq_some (Option.some_get _).symm
  obtain ⟨_, _, _, _, hsem⟩ := toCircuitBuild_inv B
  obtain ⟨h0, h1, _, hj⟩ := hsem x
  ext o
  rw [Circuit.eval_eq_evalOutput, evalOutput, OBDD.eval_apply]
  have hout : (B.toCircuit.outputs o).toNat = (toCircuitCode B).2.getD o.val 0 := by
    have h := congrArg (fun p => p.2.getD o.val 0) hcode
    simpa [Circuit.code] using h
  have hgates : B.toCircuit.code.1 = (toCircuitBuild B).1 := by
    rw [hcode]; rfl
  have hout_eq : (toCircuitCode B).2.getD o.val 0 =
      match B.outputs o with
      | .leaf false => n | .leaf true => n + 1
      | .node j => (toCircuitBuild B).2.getD (j.val + 2) n := by
    simp only [toCircuitCode]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
    simp only [Fin.cast_mk, Fin.eta]
  rw [hout, hgates, hout_eq]
  cases ho : B.outputs o with
  | leaf b =>
    cases b
    · simpa only [OBDD.evalNode_leaf] using h0
    · simpa only [OBDD.evalNode_leaf] using h1
  | node j => exact hj j

/-! ### Raw OBDD representation and reducedness bridge -/

/-- Encode a `NodeRef k` as a raw `ℕ`: `leaf false ↦ 0`, `leaf true ↦ 1`, `node j ↦ j + 2`. -/
@[expose] def encodeRef {k : ℕ} : NodeRef k → ℕ
  | .leaf false => 0
  | .leaf true => 1
  | .node j => j.val + 2

@[simp]
theorem encodeRef_leaf_false {k : ℕ} : encodeRef (k := k) (.leaf false) = 0 := rfl

@[simp]
theorem encodeRef_leaf_true {k : ℕ} : encodeRef (k := k) (.leaf true) = 1 := rfl

@[simp]
theorem encodeRef_node {k : ℕ} (j : Fin k) : encodeRef (.node j) = j.val + 2 := rfl

theorem encodeRef_leaf_lt_two {k : ℕ} (b : Bool) : encodeRef (k := k) (.leaf b) < 2 := by
  cases b <;> simp [encodeRef]

/-- Decode a raw `ℕ` into `NodeRef k` (clamping out-of-range indices to `leaf false`). -/
@[expose] def decodeRef (k : ℕ) (r : ℕ) : NodeRef k :=
  if r = 0 then .leaf false
  else if r = 1 then .leaf true
  else if h : r - 2 < k then .node ⟨r - 2, h⟩
  else .leaf false

@[simp]
theorem decodeRef_zero (k : ℕ) : decodeRef k 0 = .leaf false := rfl

@[simp]
theorem decodeRef_one (k : ℕ) : decodeRef k 1 = .leaf true := rfl

theorem decodeRef_node {k r : ℕ} (h0 : r ≠ 0) (h1 : r ≠ 1) (h2 : r - 2 < k) :
    decodeRef k r = .node ⟨r - 2, h2⟩ := by
  simp only [decodeRef, h0, h1, h2, ↓reduceIte, ↓reduceDIte]

theorem decodeRef_add_two {k j : ℕ} (hj : j < k) :
    decodeRef k (j + 2) = .node ⟨j, hj⟩ := by
  have h0 : j + 2 ≠ 0 := by omega
  have h1 : j + 2 ≠ 1 := by omega
  have h2 : j + 2 - 2 < k := by omega
  simpa only [Nat.add_sub_cancel] using decodeRef_node h0 h1 h2

@[simp]
theorem decodeRef_encodeRef {k : ℕ} (u : NodeRef k) : decodeRef k (encodeRef u) = u := by
  cases u with
  | leaf b => cases b <;> simp [encodeRef, decodeRef]
  | node j =>
    have h1 : j.val + 2 ≠ 0 := by omega
    have h2 : j.val + 2 ≠ 1 := by omega
    simp [encodeRef, decodeRef, h2, j.isLt]

theorem encodeRef_lt {k : ℕ} (u : NodeRef k) : encodeRef u < k + 2 := by
  cases u with
  | leaf b => cases b <;> simp [encodeRef]
  | node j => simp [encodeRef]

theorem encodeRef_decodeRef {k r : ℕ} (hr : r < k + 2) : encodeRef (decodeRef k r) = r := by
  unfold decodeRef
  by_cases h0 : r = 0
  · subst h0; simp [encodeRef]
  · by_cases h1 : r = 1
    · subst h1; simp [encodeRef]
    · have h2 : r - 2 < k := by omega
      simp [h0, h1, h2, encodeRef]; omega

/-- Raw node list `(var, encodeRef hi, encodeRef lo)` of an OBDD. -/
@[expose] def OBDD.rawNodes {n m : ℕ} (B : OBDD n m) : List (ℕ × ℕ × ℕ) :=
  (List.finRange B.size).map fun i => ((B.var i).val, encodeRef (B.hi i), encodeRef (B.lo i))

@[simp]
theorem OBDD.length_rawNodes {n m : ℕ} (B : OBDD n m) : B.rawNodes.length = B.size := by
  simp [OBDD.rawNodes]

theorem OBDD.getElem_rawNodes {n m : ℕ} (B : OBDD n m) (i : ℕ) (hi : i < B.rawNodes.length) :
    B.rawNodes[i] =
      ((B.var ⟨i, by simpa using hi⟩).val,
        encodeRef (B.hi ⟨i, by simpa using hi⟩),
        encodeRef (B.lo ⟨i, by simpa using hi⟩)) := by
  simp [OBDD.rawNodes]

theorem OBDD.getD_rawNodes {n m : ℕ} (B : OBDD n m) {i : ℕ} (hi : i < B.size) :
    B.rawNodes.getD i (0, 0, 0) =
      ((B.var ⟨i, hi⟩).val, encodeRef (B.hi ⟨i, hi⟩), encodeRef (B.lo ⟨i, hi⟩)) := by
  rw [List.getD_eq_getElem _ _ (by rw [B.length_rawNodes]; exact hi), B.getElem_rawNodes]

/-- Raw output reference list of an OBDD. -/
@[expose] def OBDD.rawOutputs {n m : ℕ} (B : OBDD n m) : List ℕ :=
  (List.finRange m).map fun o => encodeRef (B.outputs o)

@[simp]
theorem OBDD.length_rawOutputs {n m : ℕ} (B : OBDD n m) : B.rawOutputs.length = m := by
  simp [OBDD.rawOutputs]

theorem OBDD.getElem_rawOutputs {n m : ℕ} (B : OBDD n m) (o : ℕ)
    (ho : o < B.rawOutputs.length) :
    B.rawOutputs[o] = encodeRef (B.outputs ⟨o, by simpa using ho⟩) := by
  simp [OBDD.rawOutputs]

theorem OBDD.getD_rawOutputs {n m : ℕ} (B : OBDD n m) {o : ℕ} (ho : o < m) :
    B.rawOutputs.getD o 0 = encodeRef (B.outputs ⟨o, ho⟩) := by
  rw [List.getD_eq_getElem _ _ (by rw [B.length_rawOutputs]; exact ho), B.getElem_rawOutputs]

/-- Variable level of a raw node reference in a raw OBDD node list. -/
@[expose] def rawLevel (n : ℕ) (nodes : List (ℕ × ℕ × ℕ)) (r : ℕ) : ℕ :=
  if r < 2 then n else (nodes.getD (r - 2) (n, 0, 0)).1

theorem rawLevel_of_lt_two {n : ℕ} (nodes : List (ℕ × ℕ × ℕ)) {r : ℕ} (hr : r < 2) :
    rawLevel n nodes r = n := by
  simp only [rawLevel, hr, ↓reduceIte]

theorem rawLevel_of_ge_two {n : ℕ} (nodes : List (ℕ × ℕ × ℕ)) {r : ℕ} (hr : ¬ r < 2) :
    rawLevel n nodes r = (nodes.getD (r - 2) (n, 0, 0)).1 := by
  simp only [rawLevel, hr, ↓reduceIte]

theorem rawLevel_add_two (n : ℕ) (nodes : List (ℕ × ℕ × ℕ)) (j : ℕ) :
    rawLevel n nodes (j + 2) = (nodes.getD j (n, 0, 0)).1 := by
  simp only [rawLevel, show ¬ (j + 2 < 2) by omega, ↓reduceIte, Nat.add_sub_cancel]

/-- Validity predicate for a raw OBDD node list on `n` variables. -/
@[expose] def IsValidRawOBDD (n : ℕ) (nodes : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ j (hj : j < nodes.length),
    let t := nodes[j]
    t.1 < n ∧ t.2.1 < nodes.length + 2 ∧ t.2.2 < nodes.length + 2 ∧
      t.1 < rawLevel n nodes t.2.1 ∧ t.1 < rawLevel n nodes t.2.2

/-- Reducedness predicate for a raw OBDD node list: valid, no redundant nodes (`hi ≠ lo`), and
no duplicate triples (`Nodup`). -/
@[expose] def IsReducedRawOBDD (n : ℕ) (nodes : List (ℕ × ℕ × ℕ)) : Prop :=
  IsValidRawOBDD n nodes ∧
    (∀ j (hj : j < nodes.length), nodes[j].2.1 ≠ nodes[j].2.2) ∧
    nodes.Nodup

/-- Construct a genuine `OBDD n m` from a valid raw node list and raw output list. -/
@[expose] def mkOBDD (n m : ℕ) (nodes : List (ℕ × ℕ × ℕ)) (outs : List ℕ)
    (hV : IsValidRawOBDD n nodes) (hO : outs.length = m) : OBDD n m where
  size := nodes.length
  var i := ⟨nodes[i.val].1, (hV i.val i.isLt).1⟩
  hi i := decodeRef nodes.length nodes[i.val].2.1
  lo i := decodeRef nodes.length nodes[i.val].2.2
  outputs o := decodeRef nodes.length (outs[o.val]'(by omega))
  hi_lt i j h := by
    have hlt := (hV i.val i.isLt).2.2.2.1
    have hhi := (hV i.val i.isLt).2.1
    have heq : nodes[i.val].2.1 = j.val + 2 := by
      have := congrArg encodeRef h
      change encodeRef (decodeRef nodes.length nodes[i.val].2.1) = j.val + 2 at this
      rwa [encodeRef_decodeRef hhi] at this
    change nodes[i.val].1 < nodes[j.val].1
    simp only [rawLevel, heq, show ¬ (j.val + 2 < 2) by omega, ↓reduceIte,
      Nat.add_sub_cancel, List.getD_eq_getElem _ _ j.isLt] at hlt
    exact hlt
  lo_lt i j h := by
    have hlt := (hV i.val i.isLt).2.2.2.2
    have hlo := (hV i.val i.isLt).2.2.1
    have heq : nodes[i.val].2.2 = j.val + 2 := by
      have := congrArg encodeRef h
      change encodeRef (decodeRef nodes.length nodes[i.val].2.2) = j.val + 2 at this
      rwa [encodeRef_decodeRef hlo] at this
    change nodes[i.val].1 < nodes[j.val].1
    simp only [rawLevel, heq, show ¬ (j.val + 2 < 2) by omega, ↓reduceIte,
      Nat.add_sub_cancel, List.getD_eq_getElem _ _ j.isLt] at hlt
    exact hlt

@[simp]
theorem mkOBDD_size (n m : ℕ) (nodes : List (ℕ × ℕ × ℕ)) (outs : List ℕ)
    (hV : IsValidRawOBDD n nodes) (hO : outs.length = m) :
    (mkOBDD n m nodes outs hV hO).size = nodes.length := rfl

theorem mkOBDD_var_val {n m : ℕ} (nodes : List (ℕ × ℕ × ℕ)) (outs : List ℕ)
    (hV : IsValidRawOBDD n nodes) (hO : outs.length = m) (i : Fin nodes.length) :
    ((mkOBDD n m nodes outs hV hO).var i).val = nodes[i.val].1 := rfl

theorem mkOBDD_hi {n m : ℕ} (nodes : List (ℕ × ℕ × ℕ)) (outs : List ℕ)
    (hV : IsValidRawOBDD n nodes) (hO : outs.length = m) (i : Fin nodes.length) :
    (mkOBDD n m nodes outs hV hO).hi i = decodeRef nodes.length nodes[i.val].2.1 := rfl

theorem mkOBDD_lo {n m : ℕ} (nodes : List (ℕ × ℕ × ℕ)) (outs : List ℕ)
    (hV : IsValidRawOBDD n nodes) (hO : outs.length = m) (i : Fin nodes.length) :
    (mkOBDD n m nodes outs hV hO).lo i = decodeRef nodes.length nodes[i.val].2.2 := rfl

theorem mkOBDD_outputs {n m : ℕ} (nodes : List (ℕ × ℕ × ℕ)) (outs : List ℕ)
    (hV : IsValidRawOBDD n nodes) (hO : outs.length = m) (o : Fin m) :
    (mkOBDD n m nodes outs hV hO).outputs o =
      decodeRef nodes.length (outs[o.val]'(by omega)) := rfl

private theorem mkOBDD_level_eq {n m : ℕ} {nodes : List (ℕ × ℕ × ℕ)} {outs : List ℕ}
    (hV : IsValidRawOBDD n nodes) (hO : outs.length = m) {r : ℕ} (hr : r < nodes.length + 2) :
    (mkOBDD n m nodes outs hV hO).level (decodeRef nodes.length r) = rawLevel n nodes r := by
  by_cases h0 : r = 0
  · subst h0; simp [decodeRef, OBDD.level, rawLevel]
  · by_cases h1 : r = 1
    · subst h1; simp [decodeRef, OBDD.level, rawLevel]
    · have h2 : r - 2 < nodes.length := by omega
      simp [decodeRef, h0, h1, h2, OBDD.level, mkOBDD, rawLevel, show ¬ (r < 2) by omega]

theorem mkOBDD_evalNode_indep {n m₁ m₂ : ℕ} {nodes : List (ℕ × ℕ × ℕ)}
    {outs₁ outs₂ : List ℕ} (hV : IsValidRawOBDD n nodes)
    (hO₁ : outs₁.length = m₁) (hO₂ : outs₂.length = m₂) (x : BitString n) (r : ℕ) :
    (mkOBDD n m₁ nodes outs₁ hV hO₁).evalNode x (decodeRef nodes.length r) =
      (mkOBDD n m₂ nodes outs₂ hV hO₂).evalNode x (decodeRef nodes.length r) := by
  set B₁ := mkOBDD n m₁ nodes outs₁ hV hO₁
  set B₂ := mkOBDD n m₂ nodes outs₂ hV hO₂
  induction hd : n - B₁.level (decodeRef nodes.length r) using Nat.strong_induction_on
      generalizing r with
  | ind d ih =>
    by_cases h0 : r = 0
    · subst h0
      simp only [decodeRef, ↓reduceIte]
      exact (OBDD.evalNode_leaf (B := B₁) x false).trans
        (OBDD.evalNode_leaf (B := B₂) x false).symm
    · by_cases h1 : r = 1
      · subst h1
        simp only [decodeRef, h0, ↓reduceIte]
        exact (OBDD.evalNode_leaf (B := B₁) x true).trans
          (OBDD.evalNode_leaf (B := B₂) x true).symm
      · by_cases h2 : r - 2 < nodes.length
        · have hdec : decodeRef nodes.length r = .node ⟨r - 2, h2⟩ := by
            simp [decodeRef, h0, h1, h2]
          have he1 := OBDD.evalNode_node (B := B₁) x ⟨r - 2, h2⟩
          have he2 := OBDD.evalNode_node (B := B₂) x ⟨r - 2, h2⟩
          rw [hdec]
          refine he1.trans (Eq.trans ?_ he2.symm)
          have hvar : B₁.var ⟨r - 2, h2⟩ = B₂.var ⟨r - 2, h2⟩ := rfl
          rw [hvar]
          split_ifs
          · have hgt := B₁.level_hi_gt ⟨r - 2, h2⟩
            have hhi : B₁.hi ⟨r - 2, h2⟩ = decodeRef nodes.length nodes[r - 2].2.1 := rfl
            rw [hhi] at hgt
            have hlt : n - B₁.level (decodeRef nodes.length nodes[r - 2].2.1) < d := by
              rw [← hd, hdec]
              exact Nat.sub_lt_sub_left (B₁.var ⟨r - 2, h2⟩).isLt hgt
            exact ih _ hlt _ rfl
          · have hgt := B₁.level_lo_gt ⟨r - 2, h2⟩
            have hlo : B₁.lo ⟨r - 2, h2⟩ = decodeRef nodes.length nodes[r - 2].2.2 := rfl
            rw [hlo] at hgt
            have hlt : n - B₁.level (decodeRef nodes.length nodes[r - 2].2.2) < d := by
              rw [← hd, hdec]
              exact Nat.sub_lt_sub_left (B₁.var ⟨r - 2, h2⟩).isLt hgt
            exact ih _ hlt _ rfl
        · simp only [decodeRef, h0, h1, h2, ↓reduceDIte, ↓reduceIte]
          exact (OBDD.evalNode_leaf (B := B₁) x false).trans
            (OBDD.evalNode_leaf (B := B₂) x false).symm

/-- Any `IsReducedRawOBDD` gives a genuinely reduced `OBDD`. -/
theorem isReduced_mkOBDD {n m : ℕ} {nodes : List (ℕ × ℕ × ℕ)} {outs : List ℕ}
    (hR : IsReducedRawOBDD n nodes) (hO : outs.length = m) :
    (mkOBDD n m nodes outs hR.1 hO).IsReduced := by
  set B := mkOBDD n m nodes outs hR.1 hO
  have hhi_ne_lo : ∀ k : Fin B.size, B.hi k ≠ B.lo k := fun k heq => by
    have hklt : k.val < nodes.length := k.isLt
    have h1 := (hR.1 k.val hklt).2.1
    have h2 := (hR.1 k.val hklt).2.2.1
    have h3 := congrArg encodeRef heq
    have h3' : encodeRef (decodeRef nodes.length nodes[k.val].2.1) =
        encodeRef (decodeRef nodes.length nodes[k.val].2.2) := h3
    rw [encodeRef_decodeRef h1, encodeRef_decodeRef h2] at h3'
    exact hR.2.1 k.val hklt h3'
  intro u v huv
  have hfun : ∀ x, B.evalNode x u = B.evalNode x v := fun x => congrFun huv x
  clear huv
  induction hd : n - min (B.level u) (B.level v) using Nat.strong_induction_on
      generalizing u v with
  | ind d ih =>
    cases u with
    | leaf b₁ =>
      cases v with
      | leaf b₂ =>
        have h := hfun (fun _ => false); simp only [OBDD.evalNode_leaf] at h; rw [h]
      | node j =>
        have hex : ∃ x, B.evalNode x (B.hi j) ≠ B.evalNode x (B.lo j) := by
          by_contra hall; push Not at hall
          have hgt_hi := B.level_hi_gt j; have hgt_lo := B.level_lo_gt j
          have hlt : n - min (B.level (B.hi j)) (B.level (B.lo j)) < d := by
            rw [← hd]; simp only [OBDD.level] at hgt_hi hgt_lo ⊢
            have := (B.var j).isLt; omega
          exact hhi_ne_lo j (ih _ hlt hall rfl)
        obtain ⟨x, hx⟩ := hex
        exfalso; apply hx
        have h1 := hfun (Function.update x (B.var j) true)
        have h2 := hfun (Function.update x (B.var j) false)
        rw [OBDD.evalNode_leaf, OBDD.evalNode_node] at h1 h2
        simp only [Function.update_self, ↓reduceIte, Bool.false_eq_true] at h1 h2
        rw [B.evalNode_update_lt _ _ _ _ (B.level_hi_gt j)] at h1
        rw [B.evalNode_update_lt _ _ _ _ (B.level_lo_gt j)] at h2
        rw [← h1, ← h2]
    | node i =>
      cases v with
      | leaf b₂ =>
        have hex : ∃ x, B.evalNode x (B.hi i) ≠ B.evalNode x (B.lo i) := by
          by_contra hall; push Not at hall
          have hgt_hi := B.level_hi_gt i; have hgt_lo := B.level_lo_gt i
          have hlt : n - min (B.level (B.hi i)) (B.level (B.lo i)) < d := by
            rw [← hd]; simp only [OBDD.level] at hgt_hi hgt_lo ⊢
            have := (B.var i).isLt; omega
          exact hhi_ne_lo i (ih _ hlt hall rfl)
        obtain ⟨x, hx⟩ := hex
        exfalso; apply hx
        have h1 := hfun (Function.update x (B.var i) true)
        have h2 := hfun (Function.update x (B.var i) false)
        rw [OBDD.evalNode_leaf, OBDD.evalNode_node] at h1 h2
        simp only [Function.update_self, ↓reduceIte, Bool.false_eq_true] at h1 h2
        rw [B.evalNode_update_lt _ _ _ _ (B.level_hi_gt i)] at h1
        rw [B.evalNode_update_lt _ _ _ _ (B.level_lo_gt i)] at h2
        rw [h1, h2]
      | node j =>
        rcases lt_trichotomy (B.var i).val (B.var j).val with hlt_v | heq_v | hgt_v
        · have hex : ∃ x, B.evalNode x (B.hi i) ≠ B.evalNode x (B.lo i) := by
            by_contra hall; push Not at hall
            have hgt_hi := B.level_hi_gt i; have hgt_lo := B.level_lo_gt i
            have hlt : n - min (B.level (B.hi i)) (B.level (B.lo i)) < d := by
              rw [← hd]; simp only [OBDD.level] at hgt_hi hgt_lo ⊢
              have := (B.var i).isLt; omega
            exact hhi_ne_lo i (ih _ hlt hall rfl)
          obtain ⟨x, hx⟩ := hex
          exfalso; apply hx
          have h1 := hfun (Function.update x (B.var i) true)
          have h2 := hfun (Function.update x (B.var i) false)
          rw [OBDD.evalNode_node] at h1 h2
          simp only [Function.update_self, ↓reduceIte, Bool.false_eq_true] at h1 h2
          rw [B.evalNode_update_lt _ _ _ _ (B.level_hi_gt i)] at h1
          rw [B.evalNode_update_lt _ _ _ _ (B.level_lo_gt i)] at h2
          rw [B.evalNode_update_lt (.node j) _ (B.var i) _ hlt_v] at h1 h2
          rw [h1, h2]
        · have hvar : B.var i = B.var j := Fin.ext heq_v
          have hhi_eq : B.hi i = B.hi j := by
            have hlt : n - min (B.level (B.hi i)) (B.level (B.hi j)) < d := by
              have h1 := B.level_hi_gt i; have h2 := B.level_hi_gt j
              rw [← hd]; simp only [OBDD.level] at h1 h2 ⊢
              have := (B.var i).isLt; omega
            refine ih _ hlt (fun x => ?_) rfl
            have h1 := hfun (Function.update x (B.var i) true)
            rw [OBDD.evalNode_node, OBDD.evalNode_node, ← hvar] at h1
            simp only [Function.update_self, ↓reduceIte] at h1
            rw [B.evalNode_update_lt _ _ _ _ (B.level_hi_gt i),
              B.evalNode_update_lt _ _ _ _ (by rw [hvar]; exact B.level_hi_gt j)] at h1
            exact h1
          have hlo_eq : B.lo i = B.lo j := by
            have hlt : n - min (B.level (B.lo i)) (B.level (B.lo j)) < d := by
              have h1 := B.level_lo_gt i; have h2 := B.level_lo_gt j
              rw [← hd]; simp only [OBDD.level] at h1 h2 ⊢
              have := (B.var i).isLt; omega
            refine ih _ hlt (fun x => ?_) rfl
            have h1 := hfun (Function.update x (B.var i) false)
            rw [OBDD.evalNode_node, OBDD.evalNode_node, ← hvar] at h1
            simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte] at h1
            rw [B.evalNode_update_lt _ _ _ _ (B.level_lo_gt i),
              B.evalNode_update_lt _ _ _ _ (by rw [hvar]; exact B.level_lo_gt j)] at h1
            exact h1
          have hilt : i.val < nodes.length := i.isLt
          have hjlt : j.val < nodes.length := j.isLt
          have htriple : nodes[i.val] = nodes[j.val] := by
            have h1 : nodes[i.val].2.1 = nodes[j.val].2.1 := by
              have htmp : encodeRef (decodeRef nodes.length nodes[i.val].2.1) =
                  encodeRef (decodeRef nodes.length nodes[j.val].2.1) := congrArg encodeRef hhi_eq
              rwa [encodeRef_decodeRef (hR.1 i.val hilt).2.1,
                encodeRef_decodeRef (hR.1 j.val hjlt).2.1] at htmp
            have h2 : nodes[i.val].2.2 = nodes[j.val].2.2 := by
              have htmp : encodeRef (decodeRef nodes.length nodes[i.val].2.2) =
                  encodeRef (decodeRef nodes.length nodes[j.val].2.2) := congrArg encodeRef hlo_eq
              rwa [encodeRef_decodeRef (hR.1 i.val hilt).2.2.1,
                encodeRef_decodeRef (hR.1 j.val hjlt).2.2.1] at htmp
            exact Prod.ext heq_v (Prod.ext h1 h2)
          have hij : i.val = j.val := (List.Nodup.getElem_inj_iff hR.2.2).mp htriple
          rw [Fin.ext hij]
        · have hex : ∃ x, B.evalNode x (B.hi j) ≠ B.evalNode x (B.lo j) := by
            by_contra hall; push Not at hall
            have hgt_hi := B.level_hi_gt j; have hgt_lo := B.level_lo_gt j
            have hlt : n - min (B.level (B.hi j)) (B.level (B.lo j)) < d := by
              rw [← hd]; simp only [OBDD.level] at hgt_hi hgt_lo ⊢
              have := (B.var j).isLt; omega
            exact hhi_ne_lo j (ih _ hlt hall rfl)
          obtain ⟨x, hx⟩ := hex
          exfalso; apply hx
          have h1 := (hfun (Function.update x (B.var j) true)).symm
          have h2 := (hfun (Function.update x (B.var j) false)).symm
          rw [OBDD.evalNode_node] at h1 h2
          simp only [Function.update_self, ↓reduceIte, Bool.false_eq_true] at h1 h2
          rw [B.evalNode_update_lt _ _ _ _ (B.level_hi_gt j)] at h1
          rw [B.evalNode_update_lt _ _ _ _ (B.level_lo_gt j)] at h2
          rw [B.evalNode_update_lt (.node i) _ (B.var j) _ hgt_v] at h1 h2
          rw [h1, h2]

end Papers.arxiv_2211_01776
