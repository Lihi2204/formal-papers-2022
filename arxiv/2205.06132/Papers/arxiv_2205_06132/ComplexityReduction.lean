module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleni Batziou, Martin Bichler, Maximilian
   Fichtl, "Assignment Markets with Budget Constraints", arXiv:2205.06132,
   https://arxiv.org/abs/2205.06132. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06132.ComplexityNP
public import CslibFrontier.Computability.Complexity.Problems.IndependentSet
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Rigid-Budget Reduction from `IndependentSet` to `MBSBM`

This module constructs the polynomial-time reduction `independentSetToMBSBM` from
`Cslib.Complexity.IndependentSet` into balanced zero-reserve `MBSBMInstance` markets whose
valuations are multiples of `K = 10 > max_i b^i = 3` with pairwise distinct positive valuations
per buyer, and establishes its polynomial-time computability and structural evaluation lemmas for
use in `Complexity.lean`.

## Main definitions

* `Papers.arxiv_2205_06132.distinctEdges`: canonical list of ordered adjacent index pairs
  `(u, v)` (`u < v < |V|`) in `G.distinctVertices`.
* `Papers.arxiv_2205_06132.independentSetToMBSBM`: polynomial-time reduction from
  `Cslib.Complexity.IndependentSet` to balanced zero-reserve `MBSBM`.
* `Papers.arxiv_2205_06132.reducedValFormula`,
  `Papers.arxiv_2205_06132.reducedBudgetFormula`: closed-form entries of the reduced market.

## Main results

* `Papers.arxiv_2205_06132.computableInPolyTime_independentSetToMBSBM`: `independentSetToMBSBM`
  is computable in polynomial time.
* `Papers.arxiv_2205_06132.reduced_lengths`, `reducedMarket_budget_eq`,
  `reducedMarket_val_eq`, `reducedMarket_rigid_hyps`: well-formedness, zero reserves, exact
  matrix/budget lookup, and rigid-budget hypotheses (`K = 10`).
-/

public section

namespace Papers.arxiv_2205_06132

open scoped BigOperators
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Section 1: Reduction Construction and Polynomial-Time Computability -/

/-- Canonical list of ordered adjacent index pairs `(u, v)` with `u < v < |V|` in the deduplicated
vertex list `G.distinctVertices`. -/
def distinctEdges (G : Graph) : List (ℕ × ℕ) :=
  let V := G.distinctVertices
  let n := V.length
  (List.range n).flatMap fun u =>
    ((List.range n).filter fun v =>
      decide (u < v) && G.adjBool (V.getD u 0) (V.getD v 0)).map fun v => (u, v)

/-- The three valuation rows `[ε_u, ζ_u, θ_u]` of vertex gadget `u` in the rigid-budget reduction,
all divisible by `K = 10` with pairwise distinct positive entries per buyer. -/
private def vertexBuyerRows (n m : ℕ) (E : List (ℕ × ℕ)) (bv : ℕ) (u : ℕ) : List (List ℕ) :=
  let rowEps :=
    ((List.range n).flatMap fun u' =>
      if u' == u then [0, bv + 10 * m + 20, bv + 10] else [0, 0, 0]) ++
    ((List.range m).flatMap fun r =>
      let e := E.getD r (0, 0)
      [if e.1 == u then bv + 20 + 10 * r else 0, 0,
        if e.2 == u then bv + 20 + 10 * r else 0])
  let rowZeta :=
    ((List.range n).flatMap fun u' =>
      if u' == u then [bv + 10, 0, bv + 20] else [0, 0, 0]) ++
    List.replicate (3 * m) 0
  let rowTheta :=
    ((List.range n).flatMap fun u' =>
      if u' == u then [bv + 10, bv + 10 * m + 40, 0] else [0, 0, 0]) ++
    List.replicate (3 * m) 0
  [rowEps, rowZeta, rowTheta]

/-- The three valuation rows `[β_r, γ_r, δ_r]` of edge gadget `r` in the rigid-budget reduction. -/
private def edgeBuyerRows (n m : ℕ) (bigM : ℕ) (r : ℕ) : List (List ℕ) :=
  let rowBeta :=
    List.replicate (3 * n) 0 ++
    ((List.range m).flatMap fun r' =>
      if r' == r then [0, bigM + 20, bigM + 10] else [0, 0, 0])
  let rowGamma :=
    List.replicate (3 * n) 0 ++
    ((List.range m).flatMap fun r' =>
      if r' == r then [bigM + 10, 0, bigM + 20] else [0, 0, 0])
  let rowDelta :=
    List.replicate (3 * n) 0 ++
    ((List.range m).flatMap fun r' =>
      if r' == r then [bigM + 10, bigM + 30, 0] else [0, 0, 0])
  [rowBeta, rowGamma, rowDelta]

/-- Polynomial-time reduction from `Cslib.Complexity.IndependentSet` to balanced zero-reserve
`MBSBM`. When `x.m > |V|`, returns the trivial empty NO-instance `⟨[], [], [], 1⟩`. Otherwise
constructs a `3(|V| + |E|)`-agent rigid-budget market with budgets in `{1, 2, 3}` and valuations
divisible by `K = 10` (`RigidBudget.lean`). -/
def independentSetToMBSBM (x : IndependentSetInstance) : MBSBMInstance :=
  let V := x.graph.distinctVertices
  let n := V.length
  if decide (x.m ≤ n) then
    let E := distinctEdges x.graph
    let m := E.length
    let bv := 100 * (m + 10)
    let bigM := 100 * (n + 1) * (bv + 10 * m + 100)
    let valuations :=
      ((List.range n).flatMap (vertexBuyerRows n m E bv)) ++
      ((List.range m).flatMap (edgeBuyerRows n m bigM))
    let budgets :=
      ((List.range n).flatMap fun _ => [2, 1, 2]) ++
      ((List.range m).flatMap fun _ => [3, 1, 3])
    let reserves := List.replicate (3 * n + 3 * m) 0
    let target := n * (3 * bv + 10 * m + 50) + 10 * x.m + m * (3 * bigM + 50)
    ⟨valuations, budgets, reserves, target⟩
  else
    ⟨[], [], [], 1⟩

private theorem computableInPolyTime_distinctEdges :
    ComputableInPolyTime distinctEdges encGraph (encList (encPair encUnary encUnary)) := by
  have hV : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) := by fun_prop
  have hn : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encUnary :=
    (length_list encNat).comp hV
  unfold distinctEdges
  refine flatMapWithInput (range.comp hn) ?_
  let eU := encPair encGraph encUnary
  have hFilt : ComputableInPolyTime
      (fun q : Graph × ℕ => (List.range q.1.distinctVertices.length).filter fun v =>
        decide (q.2 < v) &&
          q.1.adjBool (q.1.distinctVertices.getD q.2 0) (q.1.distinctVertices.getD v 0))
      eU (encList encUnary) := by
    refine filterWithInput (range.comp (hn.comp (fst _ _))) ?_
    let eUV := encPair eU encUnary
    have hG : ComputableInPolyTime (fun r : (Graph × ℕ) × ℕ => r.1.1) eUV encGraph :=
      (fst _ _).comp (fst _ _)
    have hU : ComputableInPolyTime (fun r : (Graph × ℕ) × ℕ => r.1.2) eUV encUnary :=
      (snd _ _).comp (fst _ _)
    have hV' : ComputableInPolyTime (fun r : (Graph × ℕ) × ℕ => r.2) eUV encUnary := snd _ _
    have hVu : ComputableInPolyTime
        (fun r : (Graph × ℕ) × ℕ => r.1.1.distinctVertices.getD r.1.2 0) eUV encNat :=
      listGetDWithInput (hV.comp hG) hU 0
    have hVv : ComputableInPolyTime
        (fun r : (Graph × ℕ) × ℕ => r.1.1.distinctVertices.getD r.2 0) eUV encNat :=
      listGetDWithInput (hV.comp hG) hV' 0
    exact bool_and' (unary_lt' hU hV') (Graph.computableInPolyTime_adjBool_comp hG hVu hVv)
  exact mapWithInput hFilt (((snd _ _).comp (fst _ _)).prod (snd _ _))

/-- `independentSetToMBSBM` is computable in polynomial time. -/
theorem computableInPolyTime_independentSetToMBSBM :
    ComputableInPolyTime independentSetToMBSBM encIndependentSetInstance encMBSBM := by
  let encIn := encIndependentSetInstance
  have hG : ComputableInPolyTime (fun x : IndependentSetInstance => x.graph) encIn encGraph := by
    fun_prop
  have hk : ComputableInPolyTime (fun x : IndependentSetInstance => x.m) encIn encNat := by
    fun_prop
  have hn : ComputableInPolyTime (fun x : IndependentSetInstance =>
      x.graph.distinctVertices.length) encIn encUnary :=
    (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hE : ComputableInPolyTime (fun x : IndependentSetInstance => distinctEdges x.graph)
      encIn (encList (encPair encUnary encUnary)) := computableInPolyTime_distinctEdges.comp hG
  have hm : ComputableInPolyTime (fun x : IndependentSetInstance => (distinctEdges x.graph).length)
      encIn encUnary := (length_list (encPair encUnary encUnary)).comp hE
  have hnB : ComputableInPolyTime (fun x : IndependentSetInstance =>
      x.graph.distinctVertices.length) encIn encNat := unary_to_binary.comp hn
  have hmB : ComputableInPolyTime (fun x : IndependentSetInstance =>
      (distinctEdges x.graph).length) encIn encNat := unary_to_binary.comp hm
  have hbv : ComputableInPolyTime (fun x : IndependentSetInstance =>
      100 * ((distinctEdges x.graph).length + 10)) encIn encNat :=
    binary_mul' (const 100) (binary_add' hmB (const 10))
  have hM : ComputableInPolyTime (fun x : IndependentSetInstance =>
      100 * (x.graph.distinctVertices.length + 1) *
        (100 * ((distinctEdges x.graph).length + 10) +
          10 * (distinctEdges x.graph).length + 100)) encIn encNat :=
    binary_mul'
      (binary_mul' (const 100) (binary_add' hnB (const 1)))
      (binary_add' (binary_add' hbv (binary_mul' (const 10) hmB)) (const 100))
  have hTriple {γ : Type} {enc : γ ↪ List Bool} {a b c : γ → ℕ}
      (ha : ComputableInPolyTime a enc encNat) (hb : ComputableInPolyTime b enc encNat)
      (hc : ComputableInPolyTime c enc encNat) :
      ComputableInPolyTime (fun q => [a q, b q, c q]) enc (encList encNat) :=
    cons' ha (cons' hb (cons' hc (const [])))
  have hTripleL {γ : Type} {enc : γ ↪ List Bool} {a b c : γ → List ℕ}
      (ha : ComputableInPolyTime a enc (encList encNat))
      (hb : ComputableInPolyTime b enc (encList encNat))
      (hc : ComputableInPolyTime c enc (encList encNat)) :
      ComputableInPolyTime (fun q => [a q, b q, c q]) enc (encList (encList encNat)) :=
    cons' ha (cons' hb (cons' hc (const [])))
  have hVRows : ComputableInPolyTime (fun x : IndependentSetInstance =>
      (List.range x.graph.distinctVertices.length).flatMap
        (vertexBuyerRows x.graph.distinctVertices.length (distinctEdges x.graph).length
          (distinctEdges x.graph) (100 * ((distinctEdges x.graph).length + 10))))
      encIn (encList (encList encNat)) := by
    refine flatMapWithInput (range.comp hn) ?_
    let eU := encPair encIn encUnary
    have hX : ComputableInPolyTime (fun q : IndependentSetInstance × ℕ => q.1) eU encIn :=
      fst _ _
    have hU : ComputableInPolyTime (fun q : IndependentSetInstance × ℕ => q.2) eU encUnary :=
      snd _ _
    have hbv' := hbv.comp hX
    have hmB' := hmB.comp hX
    have h10m : ComputableInPolyTime (fun q : IndependentSetInstance × ℕ =>
        10 * (distinctEdges q.1.graph).length) eU encNat := binary_mul' (const 10) hmB'
    have hEpsLeft : ComputableInPolyTime (fun q : IndependentSetInstance × ℕ =>
        (List.range q.1.graph.distinctVertices.length).flatMap fun u' =>
          if u' == q.2 then
            [0, 100 * ((distinctEdges q.1.graph).length + 10) +
              10 * (distinctEdges q.1.graph).length + 20,
              100 * ((distinctEdges q.1.graph).length + 10) + 10]
          else [0, 0, 0]) eU (encList encNat) := by
      refine flatMapWithInput (range.comp (hn.comp hX)) ?_
      exact ite' (unary_beq (snd _ _) (hU.comp (fst _ _)))
        (hTriple (const 0)
          (binary_add' (binary_add' (hbv'.comp (fst _ _)) (h10m.comp (fst _ _))) (const 20))
          (binary_add' (hbv'.comp (fst _ _)) (const 10)))
        (const [0, 0, 0])
    have hEpsRight : ComputableInPolyTime (fun q : IndependentSetInstance × ℕ =>
        (List.range (distinctEdges q.1.graph).length).flatMap fun r =>
          let e := (distinctEdges q.1.graph).getD r (0, 0)
          [if e.1 == q.2 then 100 * ((distinctEdges q.1.graph).length + 10) + 20 + 10 * r else 0,
            0,
            if e.2 == q.2 then 100 * ((distinctEdges q.1.graph).length + 10) + 20 + 10 * r else 0])
        eU (encList encNat) := by
      refine flatMapWithInput (range.comp (hm.comp hX)) ?_
      let eUR := encPair eU encUnary
      have hEdge : ComputableInPolyTime
          (fun p : (IndependentSetInstance × ℕ) × ℕ => (distinctEdges p.1.1.graph).getD p.2 (0, 0))
          eUR (encPair encUnary encUnary) :=
        listGetDWithInput (hE.comp (hX.comp (fst _ _))) (snd _ _) (0, 0)
      have hValR : ComputableInPolyTime
          (fun p : (IndependentSetInstance × ℕ) × ℕ =>
            100 * ((distinctEdges p.1.1.graph).length + 10) + 20 + 10 * p.2) eUR encNat :=
        binary_add' (binary_add' (hbv'.comp (fst _ _)) (const 20))
          (binary_mul' (const 10) (unary_to_binary.comp (snd _ _)))
      exact hTriple
        (ite' (unary_beq ((fst _ _).comp hEdge) (hU.comp (fst _ _))) hValR (const 0))
        (const 0)
        (ite' (unary_beq ((snd _ _).comp hEdge) (hU.comp (fst _ _))) hValR (const 0))
    have hZetaLeft : ComputableInPolyTime (fun q : IndependentSetInstance × ℕ =>
        (List.range q.1.graph.distinctVertices.length).flatMap fun u' =>
          if u' == q.2 then
            [100 * ((distinctEdges q.1.graph).length + 10) + 10, 0,
              100 * ((distinctEdges q.1.graph).length + 10) + 20]
          else [0, 0, 0]) eU (encList encNat) := by
      refine flatMapWithInput (range.comp (hn.comp hX)) ?_
      exact ite' (unary_beq (snd _ _) (hU.comp (fst _ _)))
        (hTriple (binary_add' (hbv'.comp (fst _ _)) (const 10)) (const 0)
          (binary_add' (hbv'.comp (fst _ _)) (const 20)))
        (const [0, 0, 0])
    have hThetaLeft : ComputableInPolyTime (fun q : IndependentSetInstance × ℕ =>
        (List.range q.1.graph.distinctVertices.length).flatMap fun u' =>
          if u' == q.2 then
            [100 * ((distinctEdges q.1.graph).length + 10) + 10,
              100 * ((distinctEdges q.1.graph).length + 10) +
                10 * (distinctEdges q.1.graph).length + 40, 0]
          else [0, 0, 0]) eU (encList encNat) := by
      refine flatMapWithInput (range.comp (hn.comp hX)) ?_
      exact ite' (unary_beq (snd _ _) (hU.comp (fst _ _)))
        (hTriple (binary_add' (hbv'.comp (fst _ _)) (const 10))
          (binary_add' (binary_add' (hbv'.comp (fst _ _)) (h10m.comp (fst _ _))) (const 40))
          (const 0))
        (const [0, 0, 0])
    have hZerosM : ComputableInPolyTime (fun q : IndependentSetInstance × ℕ =>
        List.replicate (3 * (distinctEdges q.1.graph).length) 0) eU (encList encNat) :=
      replicate (unary_mul' (const 3) (hm.comp hX)) (const 0)
    exact hTripleL (listAppend' hEpsLeft hEpsRight)
      (listAppend' hZetaLeft hZerosM) (listAppend' hThetaLeft hZerosM)
  have hERows : ComputableInPolyTime (fun x : IndependentSetInstance =>
      (List.range (distinctEdges x.graph).length).flatMap
        (edgeBuyerRows x.graph.distinctVertices.length (distinctEdges x.graph).length
          (100 * (x.graph.distinctVertices.length + 1) *
            (100 * ((distinctEdges x.graph).length + 10) +
              10 * (distinctEdges x.graph).length + 100))))
      encIn (encList (encList encNat)) := by
    refine flatMapWithInput (range.comp hm) ?_
    let eR := encPair encIn encUnary
    have hX : ComputableInPolyTime (fun q : IndependentSetInstance × ℕ => q.1) eR encIn :=
      fst _ _
    have hR : ComputableInPolyTime (fun q : IndependentSetInstance × ℕ => q.2) eR encUnary :=
      snd _ _
    have hM' := hM.comp hX
    have hZerosN : ComputableInPolyTime (fun q : IndependentSetInstance × ℕ =>
        List.replicate (3 * q.1.graph.distinctVertices.length) 0) eR (encList encNat) :=
      replicate (unary_mul' (const 3) (hn.comp hX)) (const 0)
    have hBetaR : ComputableInPolyTime (fun q : IndependentSetInstance × ℕ =>
        (List.range (distinctEdges q.1.graph).length).flatMap fun r' =>
          if r' == q.2 then
            [0, 100 * (q.1.graph.distinctVertices.length + 1) *
              (100 * ((distinctEdges q.1.graph).length + 10) +
                10 * (distinctEdges q.1.graph).length + 100) + 20,
              100 * (q.1.graph.distinctVertices.length + 1) *
                (100 * ((distinctEdges q.1.graph).length + 10) +
                  10 * (distinctEdges q.1.graph).length + 100) + 10]
          else [0, 0, 0]) eR (encList encNat) := by
      refine flatMapWithInput (range.comp (hm.comp hX)) ?_
      exact ite' (unary_beq (snd _ _) (hR.comp (fst _ _)))
        (hTriple (const 0) (binary_add' (hM'.comp (fst _ _)) (const 20))
          (binary_add' (hM'.comp (fst _ _)) (const 10)))
        (const [0, 0, 0])
    have hGammaR : ComputableInPolyTime (fun q : IndependentSetInstance × ℕ =>
        (List.range (distinctEdges q.1.graph).length).flatMap fun r' =>
          if r' == q.2 then
            [100 * (q.1.graph.distinctVertices.length + 1) *
              (100 * ((distinctEdges q.1.graph).length + 10) +
                10 * (distinctEdges q.1.graph).length + 100) + 10, 0,
              100 * (q.1.graph.distinctVertices.length + 1) *
                (100 * ((distinctEdges q.1.graph).length + 10) +
                  10 * (distinctEdges q.1.graph).length + 100) + 20]
          else [0, 0, 0]) eR (encList encNat) := by
      refine flatMapWithInput (range.comp (hm.comp hX)) ?_
      exact ite' (unary_beq (snd _ _) (hR.comp (fst _ _)))
        (hTriple (binary_add' (hM'.comp (fst _ _)) (const 10)) (const 0)
          (binary_add' (hM'.comp (fst _ _)) (const 20)))
        (const [0, 0, 0])
    have hDeltaR : ComputableInPolyTime (fun q : IndependentSetInstance × ℕ =>
        (List.range (distinctEdges q.1.graph).length).flatMap fun r' =>
          if r' == q.2 then
            [100 * (q.1.graph.distinctVertices.length + 1) *
              (100 * ((distinctEdges q.1.graph).length + 10) +
                10 * (distinctEdges q.1.graph).length + 100) + 10,
              100 * (q.1.graph.distinctVertices.length + 1) *
                (100 * ((distinctEdges q.1.graph).length + 10) +
                  10 * (distinctEdges q.1.graph).length + 100) + 30, 0]
          else [0, 0, 0]) eR (encList encNat) := by
      refine flatMapWithInput (range.comp (hm.comp hX)) ?_
      exact ite' (unary_beq (snd _ _) (hR.comp (fst _ _)))
        (hTriple (binary_add' (hM'.comp (fst _ _)) (const 10))
          (binary_add' (hM'.comp (fst _ _)) (const 30)) (const 0))
        (const [0, 0, 0])
    exact hTripleL (listAppend' hZerosN hBetaR)
      (listAppend' hZerosN hGammaR) (listAppend' hZerosN hDeltaR)
  have hBuds : ComputableInPolyTime (fun x : IndependentSetInstance =>
      ((List.range x.graph.distinctVertices.length).flatMap fun _ => [2, 1, 2]) ++
      ((List.range (distinctEdges x.graph).length).flatMap fun _ => [3, 1, 3]))
      encIn (encList encNat) :=
    listAppend'
      (flatMapWithInput (range.comp hn) (const [2, 1, 2]))
      (flatMapWithInput (range.comp hm) (const [3, 1, 3]))
  have hRess : ComputableInPolyTime (fun x : IndependentSetInstance =>
      List.replicate (3 * x.graph.distinctVertices.length + 3 * (distinctEdges x.graph).length) 0)
      encIn (encList encNat) :=
    replicate (unary_add' (unary_mul' (const 3) hn) (unary_mul' (const 3) hm)) (const 0)
  have hTarget : ComputableInPolyTime (fun x : IndependentSetInstance =>
      x.graph.distinctVertices.length *
        (3 * (100 * ((distinctEdges x.graph).length + 10)) +
          10 * (distinctEdges x.graph).length + 50) +
      10 * x.m +
      (distinctEdges x.graph).length *
        (3 * (100 * (x.graph.distinctVertices.length + 1) *
          (100 * ((distinctEdges x.graph).length + 10) +
            10 * (distinctEdges x.graph).length + 100)) + 50)) encIn encNat :=
    binary_add'
      (binary_add'
        (binary_mul' hnB
          (binary_add' (binary_add' (binary_mul' (const 3) hbv) (binary_mul' (const 10) hmB))
            (const 50)))
        (binary_mul' (const 10) hk))
      (binary_mul' hmB (binary_add' (binary_mul' (const 3) hM) (const 50)))
  have hBranch := encMBSBM_mk_polyTime (listAppend' hVRows hERows) hBuds hRess hTarget
  unfold independentSetToMBSBM
  exact ite' (binary_le' hk hnB) hBranch (const (⟨[], [], [], 1⟩ : MBSBMInstance))

/-! ### Section 2: Structural Evaluation and Rigid-Budget Hypotheses -/

/-- Membership characterization for `distinctEdges`. -/
theorem mem_distinctEdges_iff (G : Graph) (u v : ℕ) :
    (u, v) ∈ distinctEdges G ↔
      u < v ∧ v < G.distinctVertices.length ∧
        G.toSimpleGraph.Adj (G.distinctVertices.getD u 0) (G.distinctVertices.getD v 0) := by
  simp only [distinctEdges, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨u', _, v', ⟨hv', huv, hadj⟩, rfl, rfl⟩
    exact ⟨huv, hv', hadj⟩
  · rintro ⟨huv, hv, hadj⟩
    exact ⟨u, huv.trans hv, v, ⟨hv, huv, hadj⟩, rfl, rfl⟩

/-- Every entry `r < (distinctEdges G).length` is an ordered adjacent pair `e.1 < e.2 < |V|`. -/
theorem getD_distinctEdges_prop (G : Graph) {r : ℕ} (hr : r < (distinctEdges G).length) :
    let e := (distinctEdges G).getD r (0, 0)
    e.1 < e.2 ∧ e.2 < G.distinctVertices.length ∧
      G.toSimpleGraph.Adj (G.distinctVertices.getD e.1 0) (G.distinctVertices.getD e.2 0) := by
  have hmem : (distinctEdges G).getD r (0, 0) ∈ distinctEdges G := by
    rw [List.getD_eq_getElem _ _ hr]
    exact List.getElem_mem hr
  exact (mem_distinctEdges_iff G _ _).mp hmem

private theorem length_flatMap_range_three {α : Type*} (k : ℕ) (f : ℕ → List α)
    (hlen : ∀ t < k, (f t).length = 3) :
    ((List.range k).flatMap f).length = 3 * k := by
  rw [List.length_flatMap]
  have hmap : ((List.range k).map fun t => (f t).length) = List.replicate k 3 := by
    apply List.ext_getElem (by simp)
    intro t ht1 ht2
    simp only [List.length_map, List.length_range] at ht1
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
    exact hlen t ht1
  rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]

/-- Generic lookup inside a `flatMap` of fixed-block-size `3` over `List.range k`. -/
private theorem getD_flatMap_range_three {α : Type*} (d : α) (k : ℕ) (f : ℕ → List α)
    (hlen : ∀ t < k, (f t).length = 3) {i : ℕ} (hi : i < 3 * k) :
    ((List.range k).flatMap f).getD i d = (f (i / 3)).getD (i % 3) d := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hlenPref : ((List.range k).flatMap f).length = 3 * k :=
      length_flatMap_range_three k f (fun t ht => hlen t (Nat.lt_succ_of_lt ht))
    have hfk : (f k).length = 3 := hlen k (Nat.lt_succ_self k)
    by_cases hlt : i < 3 * k
    · have hiL : i < ((List.range k).flatMap f).length := by omega
      have hiA : i < ((List.range k).flatMap f ++ f k).length := by
        rw [List.length_append, hlenPref, hfk]; omega
      rw [List.getD_eq_getElem _ _ hiA, List.getElem_append_left hiL]
      exact (List.getD_eq_getElem _ d hiL).symm.trans
        (ih (fun t ht => hlen t (Nat.lt_succ_of_lt ht)) hlt)
    · have hdiv : i / 3 = k := by omega
      have hmod : i % 3 = i - 3 * k := by omega
      have hiA : i < ((List.range k).flatMap f ++ f k).length := by
        rw [List.length_append, hlenPref, hfk]; omega
      have hgeL : ((List.range k).flatMap f).length ≤ i := by omega
      have hsub : i - 3 * k < (f k).length := by omega
      rw [List.getD_eq_getElem _ _ hiA, List.getElem_append_right hgeL, hdiv, hmod,
        List.getD_eq_getElem _ d hsub]
      congr 1
      rw [hlenPref]

private theorem getD_three_zero {α : Type*} (a b c d : α) : [a, b, c].getD 0 d = a := rfl
private theorem getD_three_one {α : Type*} (a b c d : α) : [a, b, c].getD 1 d = b := rfl
private theorem getD_three_two {α : Type*} (a b c d : α) : [a, b, c].getD 2 d = c := rfl

private theorem getD_append_left_of_lt {α : Type*} (d : α) (l₁ l₂ : List α) {i : ℕ}
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  have hA : i < (l₁ ++ l₂).length := by rw [List.length_append]; omega
  rw [List.getD_eq_getElem _ _ hA, List.getElem_append_left hi, List.getD_eq_getElem _ _ hi]

private theorem getD_append_right_of_le {α : Type*} (d : α) (l₁ l₂ : List α) {i : ℕ}
    (hge : l₁.length ≤ i) (hlt : i - l₁.length < l₂.length) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  have hA : i < (l₁ ++ l₂).length := by rw [List.length_append]; omega
  rw [List.getD_eq_getElem _ _ hA, List.getElem_append_right hge, List.getD_eq_getElem _ _ hlt]

/-- Well-formedness, dimensions, and zero-reserve property of `independentSetToMBSBM x` when
`x.m ≤ |V|`. -/
theorem reduced_lengths {x : IndependentSetInstance}
    (hk : x.m ≤ x.graph.distinctVertices.length) :
    let inst := independentSetToMBSBM x
    let n := x.graph.distinctVertices.length
    let m := (distinctEdges x.graph).length
    inst.IsWellFormed ∧
    inst.budgets.length = 3 * n + 3 * m ∧
    inst.reserves.length = 3 * n + 3 * m ∧
    (∀ r ∈ inst.reserves, r = 0) := by
  intro inst n m
  have hinst : inst =
      let E := distinctEdges x.graph
      let bv := 100 * (m + 10)
      let bigM := 100 * (n + 1) * (bv + 10 * m + 100)
      ⟨((List.range n).flatMap (vertexBuyerRows n m E bv)) ++
        ((List.range m).flatMap (edgeBuyerRows n m bigM)),
       ((List.range n).flatMap fun _ => [2, 1, 2]) ++
        ((List.range m).flatMap fun _ => [3, 1, 3]),
       List.replicate (3 * n + 3 * m) 0,
       n * (3 * bv + 10 * m + 50) + 10 * x.m + m * (3 * bigM + 50)⟩ := by
    simp only [inst, independentSetToMBSBM, hk, decide_true, ↓reduceIte, n, m]
  have hBLen : inst.budgets.length = 3 * n + 3 * m := by
    rw [hinst, List.length_append,
      length_flatMap_range_three n _ (fun _ _ => rfl),
      length_flatMap_range_three m _ (fun _ _ => rfl)]
  have hRLen : inst.reserves.length = 3 * n + 3 * m := by
    rw [hinst, List.length_replicate]
  have hVLen : inst.valuations.length = 3 * n + 3 * m := by
    rw [hinst, List.length_append,
      length_flatMap_range_three n _ (fun _ _ => rfl),
      length_flatMap_range_three m _ (fun _ _ => rfl)]
  refine ⟨⟨?_, hVLen.trans hBLen.symm, ?_⟩, hBLen, hRLen, ?_⟩
  · intro b hb
    rw [hinst] at hb
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hb
    rcases hb with ⟨_, _, rfl | rfl | rfl⟩ | ⟨_, _, rfl | rfl | rfl⟩ <;> omega
  · intro row hrow
    rw [hinst] at hrow
    simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hrow
    rw [hRLen]
    rcases hrow with ⟨u, _, hu⟩ | ⟨r, _, hr⟩
    · simp only [vertexBuyerRows, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · rw [List.length_append,
          length_flatMap_range_three n _ (fun _ _ => by split_ifs <;> rfl),
          length_flatMap_range_three m _ (fun _ _ => rfl)]
      · rw [List.length_append,
          length_flatMap_range_three n _ (fun _ _ => by split_ifs <;> rfl),
          List.length_replicate]
      · rw [List.length_append,
          length_flatMap_range_three n _ (fun _ _ => by split_ifs <;> rfl),
          List.length_replicate]
    · simp only [edgeBuyerRows, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;>
        rw [List.length_append, List.length_replicate,
          length_flatMap_range_three m _ (fun _ _ => by split_ifs <;> rfl)]
  · intro r hr
    rw [hinst] at hr
    exact List.eq_of_mem_replicate hr

/-- Target social welfare threshold of `independentSetToMBSBM x` when `x.m ≤ |V|`. -/
theorem reduced_target_eq {x : IndependentSetInstance}
    (hk : x.m ≤ x.graph.distinctVertices.length) :
    let n := x.graph.distinctVertices.length
    let m := (distinctEdges x.graph).length
    let bv := 100 * (m + 10)
    let bigM := 100 * (n + 1) * (bv + 10 * m + 100)
    (independentSetToMBSBM x).target =
      n * (3 * bv + 10 * m + 50) + 10 * x.m + m * (3 * bigM + 50) := by
  simp only [independentSetToMBSBM, hk, decide_true, ↓reduceIte]

/-- Trivial NO-instance produced by `independentSetToMBSBM x` when `x.m > |V|`. -/
theorem reduced_of_gt {x : IndependentSetInstance}
    (hk : ¬x.m ≤ x.graph.distinctVertices.length) :
    independentSetToMBSBM x = ⟨[], [], [], 1⟩ := by
  simp only [independentSetToMBSBM, hk, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- Closed-form valuation entry `(i, j)` of `(independentSetToMBSBM x).toMarket`. -/
@[expose] def reducedValFormula (n m : ℕ) (E : List (ℕ × ℕ)) (i j : ℕ) : ℕ :=
  let bv := 100 * (m + 10)
  let bigM := 100 * (n + 1) * (bv + 10 * m + 100)
  if i < 3 * n then
    let u := i / 3
    if j < 3 * n then
      let u' := j / 3
      if u' = u then
        match i % 3, j % 3 with
        | 0, 1 => bv + 10 * m + 20
        | 0, 2 => bv + 10
        | 1, 0 => bv + 10
        | 1, 2 => bv + 20
        | 2, 0 => bv + 10
        | 2, 1 => bv + 10 * m + 40
        | _, _ => 0
      else 0
    else
      let r := (j - 3 * n) / 3
      let e := E.getD r (0, 0)
      if i % 3 = 0 then
        match (j - 3 * n) % 3 with
        | 0 => if e.1 = u then bv + 20 + 10 * r else 0
        | 2 => if e.2 = u then bv + 20 + 10 * r else 0
        | _ => 0
      else 0
  else
    let r := (i - 3 * n) / 3
    if j < 3 * n then 0
    else
      let r' := (j - 3 * n) / 3
      if r' = r then
        match (i - 3 * n) % 3, (j - 3 * n) % 3 with
        | 0, 1 => bigM + 20
        | 0, 2 => bigM + 10
        | 1, 0 => bigM + 10
        | 1, 2 => bigM + 20
        | 2, 0 => bigM + 10
        | 2, 1 => bigM + 30
        | _, _ => 0
      else 0

/-- Vertex-buyer row (`i < 3 * n`) evaluation of `reducedValFormula`. -/
theorem reducedValFormula_of_lt {n m : ℕ} {E : List (ℕ × ℕ)} {i j : ℕ} (hi : i < 3 * n) :
    let bv := 100 * (m + 10)
    reducedValFormula n m E i j =
      if j < 3 * n then
        if j / 3 = i / 3 then
          if i % 3 = 0 then
            if j % 3 = 1 then bv + 10 * m + 20 else if j % 3 = 2 then bv + 10 else 0
          else if i % 3 = 1 then
            if j % 3 = 0 then bv + 10 else if j % 3 = 2 then bv + 20 else 0
          else if i % 3 = 2 then
            if j % 3 = 0 then bv + 10 else if j % 3 = 1 then bv + 10 * m + 40 else 0
          else 0
        else 0
      else
        let r := (j - 3 * n) / 3
        let e := E.getD r (0, 0)
        if i % 3 = 0 then
          if (j - 3 * n) % 3 = 0 then (if e.1 = i / 3 then bv + 20 + 10 * r else 0)
          else if (j - 3 * n) % 3 = 2 then (if e.2 = i / 3 then bv + 20 + 10 * r else 0)
          else 0
        else 0 := by
  unfold reducedValFormula
  simp only [hi, ↓reduceIte]
  by_cases hj : j < 3 * n
  · simp only [hj, ↓reduceIte]
    by_cases hu : j / 3 = i / 3
    · simp only [hu, ↓reduceIte]
      have him : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
      have hjm : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
      rcases him with a | a | a <;> rcases hjm with b | b | b <;> simp [a, b]
    · simp only [hu, ↓reduceIte]
  · simp only [hj, ↓reduceIte]
    by_cases hi0 : i % 3 = 0
    · simp only [hi0, ↓reduceIte]
      have hjm : (j - 3 * n) % 3 = 0 ∨ (j - 3 * n) % 3 = 1 ∨ (j - 3 * n) % 3 = 2 := by omega
      rcases hjm with b | b | b <;> simp [b]
    · simp only [hi0, ↓reduceIte]

/-- Edge-buyer row (`¬ i < 3 * n`) evaluation of `reducedValFormula`. -/
theorem reducedValFormula_of_ge {n m : ℕ} {E : List (ℕ × ℕ)} {i j : ℕ} (hi : ¬i < 3 * n) :
    let bv := 100 * (m + 10)
    let bigM := 100 * (n + 1) * (bv + 10 * m + 100)
    reducedValFormula n m E i j =
      if j < 3 * n then 0
      else
        if (j - 3 * n) / 3 = (i - 3 * n) / 3 then
          if (i - 3 * n) % 3 = 0 then
            if (j - 3 * n) % 3 = 1 then bigM + 20
            else if (j - 3 * n) % 3 = 2 then bigM + 10 else 0
          else if (i - 3 * n) % 3 = 1 then
            if (j - 3 * n) % 3 = 0 then bigM + 10
            else if (j - 3 * n) % 3 = 2 then bigM + 20 else 0
          else if (i - 3 * n) % 3 = 2 then
            if (j - 3 * n) % 3 = 0 then bigM + 10
            else if (j - 3 * n) % 3 = 1 then bigM + 30 else 0
          else 0
        else 0 := by
  unfold reducedValFormula
  simp only [hi, ↓reduceIte]
  by_cases hj : j < 3 * n
  · simp only [hj, ↓reduceIte]
  · simp only [hj, ↓reduceIte]
    by_cases hr : (j - 3 * n) / 3 = (i - 3 * n) / 3
    · simp only [hr, ↓reduceIte]
      have him : (i - 3 * n) % 3 = 0 ∨ (i - 3 * n) % 3 = 1 ∨ (i - 3 * n) % 3 = 2 := by omega
      have hjm : (j - 3 * n) % 3 = 0 ∨ (j - 3 * n) % 3 = 1 ∨ (j - 3 * n) % 3 = 2 := by omega
      rcases him with a | a | a <;> rcases hjm with b | b | b <;> simp [a, b]
    · simp only [hr, ↓reduceIte]

/-- Vertex-buyer, vertex-seller quadrant (`i < 3 * n`, `j < 3 * n`) of `reducedValFormula`. -/
theorem reducedValFormula_of_lt_lt {n m : ℕ} {E : List (ℕ × ℕ)} {i j : ℕ}
    (hi : i < 3 * n) (hj : j < 3 * n) :
    let bv := 100 * (m + 10)
    reducedValFormula n m E i j =
      if j / 3 = i / 3 then
        if i % 3 = 0 then
          if j % 3 = 1 then bv + 10 * m + 20 else if j % 3 = 2 then bv + 10 else 0
        else if i % 3 = 1 then
          if j % 3 = 0 then bv + 10 else if j % 3 = 2 then bv + 20 else 0
        else if i % 3 = 2 then
          if j % 3 = 0 then bv + 10 else if j % 3 = 1 then bv + 10 * m + 40 else 0
        else 0
      else 0 := by
  rw [reducedValFormula_of_lt hi]; simp only [hj, ↓reduceIte]

/-- Vertex-buyer, edge-seller quadrant (`i < 3 * n`, `¬ j < 3 * n`) of `reducedValFormula`. -/
theorem reducedValFormula_of_lt_ge {n m : ℕ} {E : List (ℕ × ℕ)} {i j : ℕ}
    (hi : i < 3 * n) (hj : ¬j < 3 * n) :
    let bv := 100 * (m + 10)
    let r := (j - 3 * n) / 3
    let e := E.getD r (0, 0)
    reducedValFormula n m E i j =
      if i % 3 = 0 then
        if (j - 3 * n) % 3 = 0 then (if e.1 = i / 3 then bv + 20 + 10 * r else 0)
        else if (j - 3 * n) % 3 = 2 then (if e.2 = i / 3 then bv + 20 + 10 * r else 0)
        else 0
      else 0 := by
  rw [reducedValFormula_of_lt hi]; simp only [hj, ↓reduceIte]

/-- Edge-buyer, edge-seller quadrant (`¬ i < 3 * n`, `¬ j < 3 * n`) of `reducedValFormula`. -/
theorem reducedValFormula_of_ge_ge {n m : ℕ} {E : List (ℕ × ℕ)} {i j : ℕ}
    (hi : ¬i < 3 * n) (hj : ¬j < 3 * n) :
    let bv := 100 * (m + 10)
    let bigM := 100 * (n + 1) * (bv + 10 * m + 100)
    reducedValFormula n m E i j =
      if (j - 3 * n) / 3 = (i - 3 * n) / 3 then
        if (i - 3 * n) % 3 = 0 then
          if (j - 3 * n) % 3 = 1 then bigM + 20
          else if (j - 3 * n) % 3 = 2 then bigM + 10 else 0
        else if (i - 3 * n) % 3 = 1 then
          if (j - 3 * n) % 3 = 0 then bigM + 10
          else if (j - 3 * n) % 3 = 2 then bigM + 20 else 0
        else if (i - 3 * n) % 3 = 2 then
          if (j - 3 * n) % 3 = 0 then bigM + 10
          else if (j - 3 * n) % 3 = 1 then bigM + 30 else 0
        else 0
      else 0 := by
  rw [reducedValFormula_of_ge hi]; simp only [hj, ↓reduceIte]

/-- Closed-form buyer budget `b^i` of `(independentSetToMBSBM x).toMarket`. -/
@[expose] def reducedBudgetFormula (n i : ℕ) : ℕ :=
  if i < 3 * n then
    match i % 3 with | 0 => 2 | 1 => 1 | _ => 2
  else
    match (i - 3 * n) % 3 with | 0 => 3 | 1 => 1 | _ => 3

/-- Vertex-buyer (`i < 3 * n`) evaluation of `reducedBudgetFormula`. -/
theorem reducedBudgetFormula_of_lt {n i : ℕ} (hi : i < 3 * n) :
    reducedBudgetFormula n i = if i % 3 = 1 then 1 else 2 := by
  unfold reducedBudgetFormula; simp only [hi, ↓reduceIte]
  have hm : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  rcases hm with h | h | h <;> simp [h]

/-- Edge-buyer (`¬ i < 3 * n`) evaluation of `reducedBudgetFormula`. -/
theorem reducedBudgetFormula_of_ge {n i : ℕ} (hi : ¬i < 3 * n) :
    reducedBudgetFormula n i = if (i - 3 * n) % 3 = 1 then 1 else 3 := by
  unfold reducedBudgetFormula; simp only [hi, ↓reduceIte]
  have hm : (i - 3 * n) % 3 = 0 ∨ (i - 3 * n) % 3 = 1 ∨ (i - 3 * n) % 3 = 2 := by omega
  rcases hm with h | h | h <;> simp [h]

/-- Exact evaluation of buyer budgets in `(independentSetToMBSBM x).toMarket`. -/
theorem reducedMarket_budget_eq {x : IndependentSetInstance}
    (hk : x.m ≤ x.graph.distinctVertices.length)
    (i : Fin (independentSetToMBSBM x).budgets.length) :
    (independentSetToMBSBM x).toMarket.budget i =
      reducedBudgetFormula x.graph.distinctVertices.length i.val := by
  let n := x.graph.distinctVertices.length
  let m := (distinctEdges x.graph).length
  obtain ⟨hwf, hBLen, _, _⟩ := reduced_lengths hk
  rw [toMarket_budget_eq hwf i]
  have hi : i.val < 3 * n + 3 * m := hBLen ▸ i.isLt
  have hBud : (independentSetToMBSBM x).budgets =
      ((List.range n).flatMap fun _ => [2, 1, 2]) ++
      ((List.range m).flatMap fun _ => [3, 1, 3]) := by
    simp only [independentSetToMBSBM, hk, decide_true, ↓reduceIte, n, m]
  have hL1 : ((List.range n).flatMap fun _ => ([2, 1, 2] : List ℕ)).length = 3 * n :=
    length_flatMap_range_three n _ (fun _ _ => rfl)
  have hL2 : ((List.range m).flatMap fun _ => ([3, 1, 3] : List ℕ)).length = 3 * m :=
    length_flatMap_range_three m _ (fun _ _ => rfl)
  generalize i.val = iv at hi ⊢
  rw [hBud]
  unfold reducedBudgetFormula
  by_cases hlt : iv < 3 * x.graph.distinctVertices.length
  · simp only [hlt, ↓reduceIte]
    rw [getD_append_left_of_lt 0 _ _ (by omega),
      getD_flatMap_range_three 0 n (fun _ => [2, 1, 2]) (fun _ _ => rfl) hlt]
    have hmod : iv % 3 = 0 ∨ iv % 3 = 1 ∨ iv % 3 = 2 := by omega
    rcases hmod with h | h | h <;> simp [h]
  · simp only [hlt, ↓reduceIte]
    rw [getD_append_right_of_le 0 _ _ (by omega) (by omega), hL1,
      getD_flatMap_range_three 0 m (fun _ => [3, 1, 3]) (fun _ _ => rfl) (by omega)]
    have hmod : (iv - 3 * x.graph.distinctVertices.length) % 3 = 0 ∨
        (iv - 3 * x.graph.distinctVertices.length) % 3 = 1 ∨
        (iv - 3 * x.graph.distinctVertices.length) % 3 = 2 := by omega
    rcases hmod with h | h | h <;> simp [h, n]

/-- Exact evaluation of valuations in `(independentSetToMBSBM x).toMarket`. -/
theorem reducedMarket_val_eq {x : IndependentSetInstance}
    (hk : x.m ≤ x.graph.distinctVertices.length)
    (i : Fin (independentSetToMBSBM x).budgets.length)
    (j : Fin (independentSetToMBSBM x).reserves.length) :
    (independentSetToMBSBM x).toMarket.val i j =
      reducedValFormula x.graph.distinctVertices.length (distinctEdges x.graph).length
        (distinctEdges x.graph) i.val j.val := by
  let n := x.graph.distinctVertices.length
  let E := distinctEdges x.graph
  let m := E.length
  let bv := 100 * (m + 10)
  let bigM := 100 * (n + 1) * (bv + 10 * m + 100)
  obtain ⟨_, hBLen, hRLen, _⟩ := reduced_lengths hk
  have hi : i.val < 3 * n + 3 * m := hBLen ▸ i.isLt
  have hj : j.val < 3 * n + 3 * m := hRLen ▸ j.isLt
  have hVals : (independentSetToMBSBM x).valuations =
      ((List.range n).flatMap (vertexBuyerRows n m E bv)) ++
      ((List.range m).flatMap (edgeBuyerRows n m bigM)) := by
    simp only [independentSetToMBSBM, hk, decide_true, ↓reduceIte, n, E, m, bv, bigM]
  have hLV : ((List.range n).flatMap (vertexBuyerRows n m E bv)).length = 3 * n :=
    length_flatMap_range_three n _ (fun _ _ => rfl)
  have hLE : ((List.range m).flatMap (edgeBuyerRows n m bigM)).length = 3 * m :=
    length_flatMap_range_three m _ (fun _ _ => rfl)
  rw [toMarket_val_eq]
  rw [hVals]
  unfold reducedValFormula
  by_cases hiV : i.val < 3 * x.graph.distinctVertices.length
  · simp only [hiV, ↓reduceIte]
    have hRow : (((List.range n).flatMap (vertexBuyerRows n m E bv)) ++
        ((List.range m).flatMap (edgeBuyerRows n m bigM))).getD i.val [] =
        (vertexBuyerRows n m E bv (i.val / 3)).getD (i.val % 3) [] := by
      rw [getD_append_left_of_lt [] _ _ (by omega),
        getD_flatMap_range_three [] n (vertexBuyerRows n m E bv) (fun _ _ => rfl) hiV]
    rw [hRow]
    have himod : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
    by_cases hjV : j.val < 3 * x.graph.distinctVertices.length
    · simp only [hjV, ↓reduceIte]
      have hjmod : j.val % 3 = 0 ∨ j.val % 3 = 1 ∨ j.val % 3 = 2 := by omega
      rcases himod with hi0 | hi1 | hi2
      · rw [hi0]; dsimp only [vertexBuyerRows]; rw [getD_three_zero]
        have hL : ((List.range n).flatMap fun u' =>
            if u' == i.val / 3 then [0, bv + 10 * m + 20, bv + 10] else [0, 0, 0]).length =
            3 * n := length_flatMap_range_three n _ (fun _ _ => by split_ifs <;> rfl)
        rw [getD_append_left_of_lt 0 _ _ (by omega),
          getD_flatMap_range_three 0 n (fun u' =>
            if u' == i.val / 3 then [0, bv + 10 * m + 20, bv + 10] else [0, 0, 0])
            (fun _ _ => by split_ifs <;> rfl) hjV]
        by_cases hu : j.val / 3 = i.val / 3
        · rcases hjmod with hj | hj | hj <;> simp [hu, hj, bv, m, E]
        · rcases hjmod with hj | hj | hj <;> simp [hu, hj]
      · rw [hi1]; dsimp only [vertexBuyerRows]; rw [getD_three_one]
        have hL : ((List.range n).flatMap fun u' =>
            if u' == i.val / 3 then [bv + 10, 0, bv + 20] else [0, 0, 0]).length =
            3 * n := length_flatMap_range_three n _ (fun _ _ => by split_ifs <;> rfl)
        rw [getD_append_left_of_lt 0 _ _ (by omega),
          getD_flatMap_range_three 0 n (fun u' =>
            if u' == i.val / 3 then [bv + 10, 0, bv + 20] else [0, 0, 0])
            (fun _ _ => by split_ifs <;> rfl) hjV]
        by_cases hu : j.val / 3 = i.val / 3
        · rcases hjmod with hj | hj | hj <;> simp [hu, hj, bv, m, E]
        · rcases hjmod with hj | hj | hj <;> simp [hu, hj]
      · rw [hi2]; dsimp only [vertexBuyerRows]; rw [getD_three_two]
        have hL : ((List.range n).flatMap fun u' =>
            if u' == i.val / 3 then [bv + 10, bv + 10 * m + 40, 0] else [0, 0, 0]).length =
            3 * n := length_flatMap_range_three n _ (fun _ _ => by split_ifs <;> rfl)
        rw [getD_append_left_of_lt 0 _ _ (by omega),
          getD_flatMap_range_three 0 n (fun u' =>
            if u' == i.val / 3 then [bv + 10, bv + 10 * m + 40, 0] else [0, 0, 0])
            (fun _ _ => by split_ifs <;> rfl) hjV]
        by_cases hu : j.val / 3 = i.val / 3
        · rcases hjmod with hj | hj | hj <;> simp [hu, hj, bv, m, E]
        · rcases hjmod with hj | hj | hj <;> simp [hu, hj]
    · simp only [hjV, ↓reduceIte]
      have hjE : j.val - 3 * n < 3 * m := by omega
      have hjmod : (j.val - 3 * n) % 3 = 0 ∨ (j.val - 3 * n) % 3 = 1 ∨
          (j.val - 3 * n) % 3 = 2 := by omega
      rcases himod with hi0 | hi1 | hi2
      · rw [hi0]; dsimp only [vertexBuyerRows]; rw [getD_three_zero]
        have hL : ((List.range n).flatMap fun u' =>
            if u' == i.val / 3 then [0, bv + 10 * m + 20, bv + 10] else [0, 0, 0]).length =
            3 * n := length_flatMap_range_three n _ (fun _ _ => by split_ifs <;> rfl)
        have hR : ((List.range m).flatMap fun r =>
            [if (E.getD r (0, 0)).1 == i.val / 3 then bv + 20 + 10 * r else 0, 0,
              if (E.getD r (0, 0)).2 == i.val / 3 then bv + 20 + 10 * r else 0]).length = 3 * m :=
          length_flatMap_range_three m _ (fun _ _ => rfl)
        rw [getD_append_right_of_le 0 _ _ (by omega) (by rw [hL, hR]; omega), hL,
          getD_flatMap_range_three 0 m (fun r =>
            [if (E.getD r (0, 0)).1 == i.val / 3 then bv + 20 + 10 * r else 0, 0,
              if (E.getD r (0, 0)).2 == i.val / 3 then bv + 20 + 10 * r else 0])
            (fun _ _ => rfl) hjE]
        rcases hjmod with hj | hj | hj <;> simp [hj, bv, m, E, n]
      · rw [hi1]; dsimp only [vertexBuyerRows]; rw [getD_three_one]
        have hL : ((List.range n).flatMap fun u' =>
            if u' == i.val / 3 then [bv + 10, 0, bv + 20] else [0, 0, 0]).length =
            3 * n := length_flatMap_range_three n _ (fun _ _ => by split_ifs <;> rfl)
        rw [getD_append_right_of_le 0 _ _ (by omega) (by rw [List.length_replicate]; omega), hL,
          List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]
        simp
      · rw [hi2]; dsimp only [vertexBuyerRows]; rw [getD_three_two]
        have hL : ((List.range n).flatMap fun u' =>
            if u' == i.val / 3 then [bv + 10, bv + 10 * m + 40, 0] else [0, 0, 0]).length =
            3 * n := length_flatMap_range_three n _ (fun _ _ => by split_ifs <;> rfl)
        rw [getD_append_right_of_le 0 _ _ (by omega) (by rw [List.length_replicate]; omega), hL,
          List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]
        simp
  · simp only [hiV, ↓reduceIte]
    have hiE : i.val - 3 * n < 3 * m := by omega
    have hRow : (((List.range n).flatMap (vertexBuyerRows n m E bv)) ++
        ((List.range m).flatMap (edgeBuyerRows n m bigM))).getD i.val [] =
        (edgeBuyerRows n m bigM ((i.val - 3 * n) / 3)).getD ((i.val - 3 * n) % 3) [] := by
      rw [getD_append_right_of_le [] _ _ (by omega) (by omega), hLV,
        getD_flatMap_range_three [] m (edgeBuyerRows n m bigM) (fun _ _ => rfl) hiE]
    rw [hRow]
    have himod : (i.val - 3 * n) % 3 = 0 ∨ (i.val - 3 * n) % 3 = 1 ∨
        (i.val - 3 * n) % 3 = 2 := by omega
    by_cases hjV : j.val < 3 * x.graph.distinctVertices.length
    · simp only [hjV, ↓reduceIte]
      rcases himod with hi0 | hi1 | hi2
      · rw [hi0]; dsimp only [edgeBuyerRows]; rw [getD_three_zero]
        rw [getD_append_left_of_lt 0 _ _ (by rw [List.length_replicate]; omega),
          List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]
      · rw [hi1]; dsimp only [edgeBuyerRows]; rw [getD_three_one]
        rw [getD_append_left_of_lt 0 _ _ (by rw [List.length_replicate]; omega),
          List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]
      · rw [hi2]; dsimp only [edgeBuyerRows]; rw [getD_three_two]
        rw [getD_append_left_of_lt 0 _ _ (by rw [List.length_replicate]; omega),
          List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]
    · simp only [hjV, ↓reduceIte]
      have hjE : j.val - 3 * n < 3 * m := by omega
      have hjmod : (j.val - 3 * n) % 3 = 0 ∨ (j.val - 3 * n) % 3 = 1 ∨
          (j.val - 3 * n) % 3 = 2 := by omega
      rcases himod with hi0 | hi1 | hi2
      · rw [hi0]; dsimp only [edgeBuyerRows]; rw [getD_three_zero]
        have hR : ((List.range m).flatMap fun r' =>
            if r' == (i.val - 3 * n) / 3 then [0, bigM + 20, bigM + 10] else [0, 0, 0]).length =
            3 * m := length_flatMap_range_three m _ (fun _ _ => by split_ifs <;> rfl)
        rw [getD_append_right_of_le 0 _ _ (by rw [List.length_replicate]; omega)
            (by rw [List.length_replicate]; omega),
          List.length_replicate,
          getD_flatMap_range_three 0 m (fun r' =>
            if r' == (i.val - 3 * n) / 3 then [0, bigM + 20, bigM + 10] else [0, 0, 0])
            (fun _ _ => by split_ifs <;> rfl) hjE]
        by_cases hr : (j.val - 3 * n) / 3 = (i.val - 3 * n) / 3
        · rcases hjmod with hj | hj | hj <;> simp [hr, hj, bigM, bv, n, m, E]
        · rcases hjmod with hj | hj | hj <;> simp [hr, hj, n]
      · rw [hi1]; dsimp only [edgeBuyerRows]; rw [getD_three_one]
        have hR : ((List.range m).flatMap fun r' =>
            if r' == (i.val - 3 * n) / 3 then [bigM + 10, 0, bigM + 20] else [0, 0, 0]).length =
            3 * m := length_flatMap_range_three m _ (fun _ _ => by split_ifs <;> rfl)
        rw [getD_append_right_of_le 0 _ _ (by rw [List.length_replicate]; omega)
            (by rw [List.length_replicate]; omega),
          List.length_replicate,
          getD_flatMap_range_three 0 m (fun r' =>
            if r' == (i.val - 3 * n) / 3 then [bigM + 10, 0, bigM + 20] else [0, 0, 0])
            (fun _ _ => by split_ifs <;> rfl) hjE]
        by_cases hr : (j.val - 3 * n) / 3 = (i.val - 3 * n) / 3
        · rcases hjmod with hj | hj | hj <;> simp [hr, hj, bigM, bv, n, m, E]
        · rcases hjmod with hj | hj | hj <;> simp [hr, hj, n]
      · rw [hi2]; dsimp only [edgeBuyerRows]; rw [getD_three_two]
        have hR : ((List.range m).flatMap fun r' =>
            if r' == (i.val - 3 * n) / 3 then [bigM + 10, bigM + 30, 0] else [0, 0, 0]).length =
            3 * m := length_flatMap_range_three m _ (fun _ _ => by split_ifs <;> rfl)
        rw [getD_append_right_of_le 0 _ _ (by rw [List.length_replicate]; omega)
            (by rw [List.length_replicate]; omega),
          List.length_replicate,
          getD_flatMap_range_three 0 m (fun r' =>
            if r' == (i.val - 3 * n) / 3 then [bigM + 10, bigM + 30, 0] else [0, 0, 0])
            (fun _ _ => by split_ifs <;> rfl) hjE]
        by_cases hr : (j.val - 3 * n) / 3 = (i.val - 3 * n) / 3
        · rcases hjmod with hj | hj | hj <;> simp [hr, hj, bigM, bv, n, m, E]
        · rcases hjmod with hj | hj | hj <;> simp [hr, hj, n]

private theorem reducedValFormula_inj (n m : ℕ) (E : List (ℕ × ℕ))
    (hE : ∀ r < m, (E.getD r (0, 0)).1 < (E.getD r (0, 0)).2)
    (i s₁ s₂ : ℕ) (hs₁ : s₁ < 3 * n + 3 * m) (hs₂ : s₂ < 3 * n + 3 * m)
    (hpos : 0 < reducedValFormula n m E i s₁)
    (heq : reducedValFormula n m E i s₁ = reducedValFormula n m E i s₂) : s₁ = s₂ := by
  unfold reducedValFormula at hpos heq
  dsimp only at hpos heq
  have hMPos : 1000 ≤ 100 * (n + 1) * (100 * (m + 10) + 10 * m + 100) :=
    Nat.le_trans (by decide : 1000 ≤ 100 * 1 * 10)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 100 (Nat.succ_pos n)) (by omega))
  by_cases hiV : i < 3 * n
  · simp only [hiV, ↓reduceIte] at hpos heq
    have himod : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    rcases himod with hi0 | hi1 | hi2
    · by_cases hs1V : s₁ < 3 * n <;> by_cases hs2V : s₂ < 3 * n
      · simp only [hs1V, hs2V, ↓reduceIte] at hpos heq
        by_cases hu1 : s₁ / 3 = i / 3
        · by_cases hu2 : s₂ / 3 = i / 3
          · simp only [hu1, hu2, hi0, ↓reduceIte] at hpos heq
            have h1m : s₁ % 3 = 0 ∨ s₁ % 3 = 1 ∨ s₁ % 3 = 2 := by omega
            have h2m : s₂ % 3 = 0 ∨ s₂ % 3 = 1 ∨ s₂ % 3 = 2 := by omega
            rcases h1m with a | a | a <;> rcases h2m with b | b | b <;>
              simp only [a, b] at hpos heq <;> omega
          · simp only [hu1, hu2, ↓reduceIte] at hpos heq; omega
        · simp only [hu1, ↓reduceIte] at hpos; omega
      · simp only [hs1V, hs2V, hi0, ↓reduceIte] at hpos heq
        have hr2 : (s₂ - 3 * n) / 3 < m := by omega
        by_cases hu1 : s₁ / 3 = i / 3
        · simp only [hu1, ↓reduceIte] at hpos heq
          have h1m : s₁ % 3 = 0 ∨ s₁ % 3 = 1 ∨ s₁ % 3 = 2 := by omega
          have h2m : (s₂ - 3 * n) % 3 = 0 ∨ (s₂ - 3 * n) % 3 = 1 ∨
              (s₂ - 3 * n) % 3 = 2 := by omega
          rcases h1m with a | a | a <;> rcases h2m with b | b | b <;>
            simp only [a, b] at hpos heq <;> (try split_ifs at heq) <;> omega
        · simp only [hu1, ↓reduceIte] at hpos; omega
      · simp only [hs1V, hs2V, hi0, ↓reduceIte] at hpos heq
        have hr1 : (s₁ - 3 * n) / 3 < m := by omega
        by_cases hu2 : s₂ / 3 = i / 3
        · simp only [hu2, ↓reduceIte] at hpos heq
          have h1m : (s₁ - 3 * n) % 3 = 0 ∨ (s₁ - 3 * n) % 3 = 1 ∨
              (s₁ - 3 * n) % 3 = 2 := by omega
          have h2m : s₂ % 3 = 0 ∨ s₂ % 3 = 1 ∨ s₂ % 3 = 2 := by omega
          rcases h1m with a | a | a <;> rcases h2m with b | b | b <;>
            simp only [a, b] at hpos heq <;> (try split_ifs at hpos heq) <;> omega
        · simp only [hu2, ↓reduceIte] at heq; omega
      · simp only [hs1V, hs2V, hi0, ↓reduceIte] at hpos heq
        have hr1 : (s₁ - 3 * n) / 3 < m := by omega
        have h1m : (s₁ - 3 * n) % 3 = 0 ∨ (s₁ - 3 * n) % 3 = 1 ∨
            (s₁ - 3 * n) % 3 = 2 := by omega
        have h2m : (s₂ - 3 * n) % 3 = 0 ∨ (s₂ - 3 * n) % 3 = 1 ∨
            (s₂ - 3 * n) % 3 = 2 := by omega
        rcases h1m with a | a | a <;> rcases h2m with b | b | b <;>
          simp only [a, b] at hpos heq
        · split_ifs at hpos heq <;> omega
        · omega
        · split_ifs at hpos heq with he1 he2 <;> try omega
          have hrEq : (s₁ - 3 * n) / 3 = (s₂ - 3 * n) / 3 := by omega
          have hne := hE _ hr1
          rw [hrEq] at he1 hne
          omega
        · omega
        · omega
        · omega
        · split_ifs at hpos heq with he1 he2 <;> try omega
          have hrEq : (s₁ - 3 * n) / 3 = (s₂ - 3 * n) / 3 := by omega
          have hne := hE _ hr1
          rw [hrEq] at he1 hne
          omega
        · omega
        · split_ifs at hpos heq <;> omega
    · by_cases hs1V : s₁ < 3 * n <;> by_cases hs2V : s₂ < 3 * n
      · simp only [hs1V, hs2V, hi1, ↓reduceIte] at hpos heq
        by_cases hu1 : s₁ / 3 = i / 3 <;> by_cases hu2 : s₂ / 3 = i / 3
        · simp only [hu1, hu2, ↓reduceIte] at hpos heq
          have h1m : s₁ % 3 = 0 ∨ s₁ % 3 = 1 ∨ s₁ % 3 = 2 := by omega
          have h2m : s₂ % 3 = 0 ∨ s₂ % 3 = 1 ∨ s₂ % 3 = 2 := by omega
          rcases h1m with a | a | a <;> rcases h2m with b | b | b <;>
            simp only [a, b] at hpos heq <;> omega
        · simp only [hu1, hu2, ↓reduceIte] at hpos heq; omega
        · simp only [hu1, ↓reduceIte] at hpos; omega
        · simp only [hu1, ↓reduceIte] at hpos; omega
      · simp only [hs1V, hs2V, hi1, Nat.one_ne_zero, ↓reduceIte] at hpos heq; omega
      · simp only [hs1V, hs2V, hi1, Nat.one_ne_zero, ↓reduceIte] at hpos heq; omega
      · simp only [hs1V, hs2V, hi1, Nat.one_ne_zero, ↓reduceIte] at hpos heq; omega
    · by_cases hs1V : s₁ < 3 * n <;> by_cases hs2V : s₂ < 3 * n
      · simp only [hs1V, hs2V, hi2, ↓reduceIte] at hpos heq
        by_cases hu1 : s₁ / 3 = i / 3 <;> by_cases hu2 : s₂ / 3 = i / 3
        · simp only [hu1, hu2, ↓reduceIte] at hpos heq
          have h1m : s₁ % 3 = 0 ∨ s₁ % 3 = 1 ∨ s₁ % 3 = 2 := by omega
          have h2m : s₂ % 3 = 0 ∨ s₂ % 3 = 1 ∨ s₂ % 3 = 2 := by omega
          rcases h1m with a | a | a <;> rcases h2m with b | b | b <;>
            simp only [a, b] at hpos heq <;> omega
        · simp only [hu1, hu2, ↓reduceIte] at hpos heq; omega
        · simp only [hu1, ↓reduceIte] at hpos; omega
        · simp only [hu1, ↓reduceIte] at hpos; omega
      · simp only [hs1V, hs2V, hi2, show (2 : ℕ) ≠ 0 from by decide, ↓reduceIte] at hpos heq; omega
      · simp only [hs1V, hs2V, hi2, show (2 : ℕ) ≠ 0 from by decide, ↓reduceIte] at hpos heq; omega
      · simp only [hs1V, hs2V, hi2, show (2 : ℕ) ≠ 0 from by decide, ↓reduceIte] at hpos heq; omega
  · simp only [hiV, ↓reduceIte] at hpos heq
    by_cases hs1V : s₁ < 3 * n
    · simp only [hs1V, ↓reduceIte] at hpos; omega
    · by_cases hs2V : s₂ < 3 * n
      · simp only [hs1V, hs2V, ↓reduceIte] at hpos heq; omega
      · simp only [hs1V, hs2V, ↓reduceIte] at hpos heq
        by_cases hr1 : (s₁ - 3 * n) / 3 = (i - 3 * n) / 3
        · by_cases hr2 : (s₂ - 3 * n) / 3 = (i - 3 * n) / 3
          · simp only [hr1, hr2, ↓reduceIte] at hpos heq
            have him : (i - 3 * n) % 3 = 0 ∨ (i - 3 * n) % 3 = 1 ∨
                (i - 3 * n) % 3 = 2 := by omega
            have h1m : (s₁ - 3 * n) % 3 = 0 ∨ (s₁ - 3 * n) % 3 = 1 ∨
                (s₁ - 3 * n) % 3 = 2 := by omega
            have h2m : (s₂ - 3 * n) % 3 = 0 ∨ (s₂ - 3 * n) % 3 = 1 ∨
                (s₂ - 3 * n) % 3 = 2 := by omega
            rcases him with hi | hi | hi <;>
              rcases h1m with a | a | a <;> rcases h2m with b | b | b <;>
              simp only [hi, a, b] at hpos heq <;> omega
          · simp only [hr1, hr2, ↓reduceIte] at hpos heq; omega
        · simp only [hr1, ↓reduceIte] at hpos; omega

/-- The reduced market satisfies all rigid-budget hypotheses of
`exists_corePrice_iff_isBudgetStable` with step size `K = 10`. -/
theorem reducedMarket_rigid_hyps {x : IndependentSetInstance}
    (hk : x.m ≤ x.graph.distinctVertices.length) :
    let M := (independentSetToMBSBM x).toMarket
    (∀ s, M.reserve s = 0) ∧
    (∀ i, M.budget i < 10) ∧
    (∀ i s, 10 ∣ M.val i s) ∧
    (∀ i s₁ s₂, 0 < M.val i s₁ → M.val i s₁ = M.val i s₂ → s₁ = s₂) := by
  intro M
  let n := x.graph.distinctVertices.length
  let E := distinctEdges x.graph
  let m := E.length
  obtain ⟨_, _hBLen, hRLen, hZR⟩ := reduced_lengths hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    have hmem : (independentSetToMBSBM x).reserves.getD s.val 0 ∈
        (independentSetToMBSBM x).reserves := by
      rw [List.getD_eq_getElem _ _ s.isLt]; exact List.getElem_mem s.isLt
    exact hZR _ hmem
  · intro i
    rw [reducedMarket_budget_eq hk i]
    unfold reducedBudgetFormula
    split_ifs <;> split <;> omega
  · intro i s
    rw [reducedMarket_val_eq hk i s]
    unfold reducedValFormula
    have h10bv : ∃ q, 100 * (m + 10) = 10 * q := ⟨10 * (m + 10), by ring⟩
    have h10M : ∃ q, 100 * (n + 1) * (100 * (m + 10) + 10 * m + 100) = 10 * q :=
      ⟨10 * (n + 1) * (100 * (m + 10) + 10 * m + 100), by ring⟩
    rcases h10bv with ⟨q1, hq1⟩
    rcases h10M with ⟨q2, hq2⟩
    dsimp only
    rw [hq2, hq1]
    split_ifs <;> (try split) <;> omega
  · intro i s₁ s₂ hpos heq
    rw [reducedMarket_val_eq hk i s₁] at hpos heq
    rw [reducedMarket_val_eq hk i s₂] at heq
    exact Fin.ext (reducedValFormula_inj n m E
      (fun r hr => (getD_distinctEdges_prop x.graph hr).1)
      i.val s₁.val s₂.val (hRLen ▸ s₁.isLt) (hRLen ▸ s₂.isLt) hpos heq)

/-- Helper splitting a sum over `Fin (3 * n + 3 * m)` into `n` vertex-gadget triples and `m`
edge-gadget triples. -/
theorem sum_fin_three_blocks {N n m : ℕ} (hN : N = 3 * n + 3 * m) (f : Fin N → ℤ) :
    ∑ i : Fin N, f i =
      (∑ u : Fin n,
        (f ⟨3 * u.val, by omega⟩ + f ⟨3 * u.val + 1, by omega⟩ + f ⟨3 * u.val + 2, by omega⟩)) +
      (∑ r : Fin m,
        (f ⟨3 * n + 3 * r.val, by omega⟩ + f ⟨3 * n + 3 * r.val + 1, by omega⟩ +
          f ⟨3 * n + 3 * r.val + 2, by omega⟩)) := by
  subst hN
  rw [Fin.sum_univ_add]
  have h3 : ∀ k (g : Fin (3 * k) → ℤ),
      ∑ i : Fin (3 * k), g i =
        ∑ u : Fin k, (g ⟨3 * u.val, by omega⟩ + g ⟨3 * u.val + 1, by omega⟩ +
          g ⟨3 * u.val + 2, by omega⟩) := by
    intro k
    induction k with
    | zero => intro g; simp
    | succ k ih =>
      intro g
      have heq : 3 * (k + 1) = 3 * k + 3 := by omega
      have h1 : ∑ i : Fin (3 * (k + 1)), g i =
          ∑ i : Fin (3 * k + 3), g ⟨i.val, by omega⟩ :=
        Fintype.sum_equiv (finCongr heq) _ _ fun _ => rfl
      rw [h1, Fin.sum_univ_add]
      simp only [Fin.val_castAdd]
      rw [ih (fun i => g ⟨i.val, by omega⟩), Fin.sum_univ_three]
      simp only [Fin.val_natAdd, Fin.val_zero, Fin.val_one, Fin.val_two, add_zero]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
  congr 1
  · exact h3 n (fun i => f (Fin.castAdd (3 * m) i))
  · exact h3 m (fun i => f (Fin.natAdd (3 * n) i))

end Papers.arxiv_2205_06132
