module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evangelos Markakis, Georgios
   Papasotiropoulos, "On the Complexity of Winner Determination and Strategic Control in
   Conditional Approval Voting", arXiv:2202.01660, https://arxiv.org/abs/2202.01660. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2202_01660.Defs
public import Papers.arxiv_2202_01660.Elimination

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Section 4 (Part 3a): Polynomial-Time Treewidth-`≤ 2` Elimination Algorithm (`cor:opt`)

This module defines the compact binary-weighted elimination algorithm `solveTreewidthTwo` for
Theorem 3 (`cor:opt`, `main.tex:481-492`) and proves that it runs in deterministic polynomial time
(`theorem3_opt_polyTime`). Exact optimality on well-formed profiles with `Δ_i ≤ 1` and
`P.globalUndirGraph.treewidth ≤ 2` is proved in `Papers.arxiv_2202_01660.OptimalTreewidth`.
-/

public section

namespace Papers.arxiv_2202_01660

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Compact binary cost tables and back-substitution rules -/

/-- Pairwise dissatisfaction cost table on an unordered pair `(u, v)` (`u < v`) for all four
Boolean assignments `(a, b) ∈ Bool × Bool`. -/
@[ext]
structure PairCost where
  /-- Cost when `(u, v) = (false, false)`. -/
  ff : ℕ
  /-- Cost when `(u, v) = (false, true)`. -/
  ft : ℕ
  /-- Cost when `(u, v) = (true, false)`. -/
  tf : ℕ
  /-- Cost when `(u, v) = (true, true)`. -/
  tt : ℕ
  deriving DecidableEq, Inhabited

/-- Zero pairwise cost table. -/
def PairCost.zero : PairCost := ⟨0, 0, 0, 0⟩

/-- Evaluate a `PairCost` table at `(a, b)`. -/
def PairCost.eval (c : PairCost) (a b : Bool) : ℕ :=
  if a then (if b then c.tt else c.tf) else (if b then c.ft else c.ff)

/-- Componentwise addition of two `PairCost` tables. -/
def PairCost.add (c₁ c₂ : PairCost) : PairCost :=
  ⟨c₁.ff + c₂.ff, c₁.ft + c₂.ft, c₁.tf + c₂.tf, c₁.tt + c₂.tt⟩

/-- Evaluating `PairCost.zero` yields `0`. -/
theorem PairCost.eval_zero (a b : Bool) : PairCost.zero.eval a b = 0 := by
  cases a <;> cases b <;> rfl

/-- Evaluating `c₁.add c₂` adds the evaluations of `c₁` and `c₂`. -/
theorem PairCost.eval_add (c₁ c₂ : PairCost) (a b : Bool) :
    (c₁.add c₂).eval a b = c₁.eval a b + c₂.eval a b := by
  cases a <;> cases b <;> rfl

/-- Evaluation formula for `PairCost.eval`. -/
theorem PairCost.eval_eq (c : PairCost) (a b : Bool) :
    c.eval a b = if a then (if b then c.tt else c.tf) else (if b then c.ft else c.ff) := by rfl

/-- Fields of `PairCost.zero`. -/
theorem PairCost.zero_eq : PairCost.zero = ⟨0, 0, 0, 0⟩ := by rfl

/-- Uniform back-substitution rule for setting eliminated issue `y` from neighbor issues `x, z`
(`main.tex:466`). Cases 1 and 2 are encoded by making the truth table ignore unused neighbors. -/
@[ext]
structure BackSubRule where
  /-- Issue being assigned. -/
  y : ℕ
  /-- First neighbor index (or `0` when unused). -/
  x : ℕ
  /-- Second neighbor index (or `0` when unused). -/
  z : ℕ
  /-- Optimal value of `y` when `(x, z) = (false, false)`. -/
  bFF : Bool
  /-- Optimal value of `y` when `(x, z) = (false, true)`. -/
  bFT : Bool
  /-- Optimal value of `y` when `(x, z) = (true, false)`. -/
  bTF : Bool
  /-- Optimal value of `y` when `(x, z) = (true, true)`. -/
  bTT : Bool
  deriving DecidableEq, Inhabited

/-- State maintained across the `m` elimination steps of Theorem 3. -/
@[ext]
structure ElimState where
  /-- Active flag for each issue `u < m`. -/
  active : List Bool
  /-- Symmetric undirected adjacency matrix on issues `0, ..., m - 1`. -/
  adj : List (List Bool)
  /-- Current unary costs `(c(u_0), c(u_1))` for each issue `u < m`. -/
  unary : List (ℕ × ℕ)
  /-- Upper-triangular pairwise costs `pair[u][v]` (`u < v`). -/
  pair : List (List PairCost)
  /-- Stack of back-substitution rules (most recently eliminated vertex at head). -/
  stack : List BackSubRule
  deriving DecidableEq, Inhabited

/-! ### Encodings for `PairCost`, `BackSubRule`, and `ElimState` -/

/-- Binary encoding of `PairCost`. -/
@[expose] def encPairCost : PairCost ↪ List Bool where
  toFun c :=
    encPair (encPair encNat encNat) (encPair encNat encNat) ((c.ff, c.ft), (c.tf, c.tt))
  inj' c₁ c₂ h := by
    have h' := (encPair (encPair encNat encNat) (encPair encNat encNat)).injective h
    rcases c₁ with ⟨ff₁, ft₁, tf₁, tt₁⟩
    rcases c₂ with ⟨ff₂, ft₂, tf₂, tt₂⟩
    simp only [Prod.mk.injEq] at h'
    rcases h' with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    rfl

/-- Encoding of `BackSubRule` (unary indices, Boolean truth table). -/
@[expose] def encBackSubRule : BackSubRule ↪ List Bool where
  toFun r :=
    encPair (encPair encUnary (encPair encUnary encUnary))
      (encPair (encPair encBool encBool) (encPair encBool encBool))
      ((r.y, (r.x, r.z)), ((r.bFF, r.bFT), (r.bTF, r.bTT)))
  inj' r₁ r₂ h := by
    have h' := (encPair (encPair encUnary (encPair encUnary encUnary))
      (encPair (encPair encBool encBool) (encPair encBool encBool))).injective h
    rcases r₁ with ⟨y₁, x₁, z₁, ff₁, ft₁, tf₁, tt₁⟩
    rcases r₂ with ⟨y₂, x₂, z₂, ff₂, ft₂, tf₂, tt₂⟩
    simp only [Prod.mk.injEq] at h'
    rcases h' with ⟨⟨rfl, rfl, rfl⟩, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
    rfl

/-- Encoding of `ElimState` (binary costs, unary rule indices, Boolean tables). -/
@[expose] def encElimState : ElimState ↪ List Bool where
  toFun st :=
    encPair (encList encBool)
      (encPair (encList (encList encBool))
        (encPair (encList (encPair encNat encNat))
          (encPair (encList (encList encPairCost)) (encList encBackSubRule))))
      (st.active, (st.adj, (st.unary, (st.pair, st.stack))))
  inj' s₁ s₂ h := by
    have h' := (encPair (encList encBool)
      (encPair (encList (encList encBool))
        (encPair (encList (encPair encNat encNat))
          (encPair (encList (encList encPairCost)) (encList encBackSubRule))))).injective h
    rcases s₁ with ⟨a₁, g₁, u₁, p₁, k₁⟩
    rcases s₂ with ⟨a₂, g₂, u₂, p₂, k₂⟩
    simp only [Prod.mk.injEq] at h'
    rcases h' with ⟨rfl, rfl, rfl, rfl, rfl⟩
    rfl

/-! ### Elimination algorithm `solveTreewidthTwo` (`main.tex:481-492`) -/

/-- Evaluate a unary cost pair `(c_false, c_true)` at truth value `b`. -/
def evalUnary (u : ℕ × ℕ) (b : Bool) : ℕ :=
  if b then u.2 else u.1

/-- Evaluation formula for `evalUnary`. -/
theorem evalUnary_eq (u : ℕ × ℕ) (b : Bool) :
    evalUnary u b = if b then u.2 else u.1 := by rfl

/-- Symmetric lookup in the upper-triangular pairwise cost matrix `pair`. -/
def lookupPair (pair : List (List PairCost)) (u v : ℕ) (a b : Bool) : ℕ :=
  if u < v then ((pair.getD u []).getD v PairCost.zero).eval a b
  else if v < u then ((pair.getD v []).getD u PairCost.zero).eval b a
  else 0

/-- Expansion equation for `lookupPair`. -/
theorem lookupPair_eq (pair : List (List PairCost)) (u v : ℕ) (a b : Bool) :
    lookupPair pair u v a b =
      if u < v then ((pair.getD u []).getD v PairCost.zero).eval a b
      else if v < u then ((pair.getD v []).getD u PairCost.zero).eval b a
      else 0 := by rfl

/-- Active neighbors of issue `y` in the current elimination graph, in increasing order. -/
def activeNbrs (m : ℕ) (active : List Bool) (adj : List (List Bool)) (y : ℕ) : List ℕ :=
  (List.range m).filter fun u =>
    !(u == y) && active.getD u false && (adj.getD y []).getD u false

/-- Expansion equation for `activeNbrs`. -/
theorem activeNbrs_eq (m : ℕ) (active : List Bool) (adj : List (List Bool)) (y : ℕ) :
    activeNbrs m active adj y =
      (List.range m).filter fun u =>
        !(u == y) && active.getD u false && (adj.getD y []).getD u false := by rfl

/-- Build the initial elimination state from profile `P`. -/
def initElimState (P : Profile) : ElimState :=
  let m := P.numIssues
  let active := List.replicate m true
  let adj := (List.range m).map fun u =>
    (List.range m).map fun v => !(u == v) && (hasDepEdge P u v || hasDepEdge P v u)
  let unary := (List.range m).map fun u => (uncondCost P u false, uncondCost P u true)
  let pair := (List.range m).map fun u =>
    (List.range m).map fun v =>
      if u < v then
        ⟨edgeCost P u v false false + edgeCost P v u false false,
         edgeCost P u v false true + edgeCost P v u true false,
         edgeCost P u v true false + edgeCost P v u false true,
         edgeCost P u v true true + edgeCost P v u true true⟩
      else PairCost.zero
  ⟨active, adj, unary, pair, []⟩

/-- Component formulas for `initElimState`. -/
theorem initElimState_eq (P : Profile) :
    initElimState P =
      ⟨List.replicate P.numIssues true,
       (List.range P.numIssues).map fun u =>
         (List.range P.numIssues).map fun v =>
           !(u == v) && (hasDepEdge P u v || hasDepEdge P v u),
       (List.range P.numIssues).map fun u => (uncondCost P u false, uncondCost P u true),
       (List.range P.numIssues).map fun u =>
         (List.range P.numIssues).map fun v =>
           if u < v then
             ⟨edgeCost P u v false false + edgeCost P v u false false,
              edgeCost P u v false true + edgeCost P v u true false,
              edgeCost P u v true false + edgeCost P v u false true,
              edgeCost P u v true true + edgeCost P v u true true⟩
           else PairCost.zero,
       []⟩ := by rfl

/-- Single vertex-elimination step (Cases 1, 2, 3 of Lemma 3): finds the first active issue `y`
with `< 3` active neighbors, eliminates `y`, folds its incident costs into remaining tables, and
pushes a `BackSubRule` onto `st.stack`. Leaves `st` unchanged if no such vertex exists. -/
def elimStep (m : ℕ) (st : ElimState) : ElimState :=
  let cands := (List.range m).filter fun y =>
    st.active.getD y false && decide ((activeNbrs m st.active st.adj y).length < 3)
  if cands.length == 0 then
    st
  else
    let y := cands.headD 0
    let active' := st.active.set y false
    let nbrs := activeNbrs m st.active st.adj y
    let uy := st.unary.getD y (0, 0)
    if nbrs.length == 0 then
      let b := decide (uy.2 < uy.1)
      ⟨active', st.adj, st.unary, st.pair, ⟨y, 0, 0, b, b, b, b⟩ :: st.stack⟩
    else if nbrs.length == 1 then
      let x := nbrs.headD 0
      let tFF := uy.1 + lookupPair st.pair x y false false
      let tFT := uy.2 + lookupPair st.pair x y false true
      let tTF := uy.1 + lookupPair st.pair x y true false
      let tTT := uy.2 + lookupPair st.pair x y true true
      let cF := min tFF tFT
      let cT := min tTF tTT
      let bF := decide (tFT < tFF)
      let bT := decide (tTT < tTF)
      let ux := st.unary.getD x (0, 0)
      let unary' := st.unary.set x (ux.1 + cF, ux.2 + cT)
      ⟨active', st.adj, unary', st.pair, ⟨y, x, 0, bF, bF, bT, bT⟩ :: st.stack⟩
    else
      let x := nbrs.getD 0 0
      let z := nbrs.getD 1 0
      let tFFF := uy.1 + lookupPair st.pair x y false false + lookupPair st.pair z y false false
      let tFFT := uy.2 + lookupPair st.pair x y false true + lookupPair st.pair z y false true
      let tFTF := uy.1 + lookupPair st.pair x y false false + lookupPair st.pair z y true false
      let tFTT := uy.2 + lookupPair st.pair x y false true + lookupPair st.pair z y true true
      let tTFF := uy.1 + lookupPair st.pair x y true false + lookupPair st.pair z y false false
      let tTFT := uy.2 + lookupPair st.pair x y true true + lookupPair st.pair z y false true
      let tTTF := uy.1 + lookupPair st.pair x y true false + lookupPair st.pair z y true false
      let tTTT := uy.2 + lookupPair st.pair x y true true + lookupPair st.pair z y true true
      let delta : PairCost := ⟨min tFFF tFFT, min tFTF tFTT, min tTFF tTFT, min tTTF tTTT⟩
      let bFF := decide (tFFT < tFFF)
      let bFT := decide (tFTT < tFTF)
      let bTF := decide (tTFT < tTFF)
      let bTT := decide (tTTT < tTTF)
      let oldRow := st.pair.getD x []
      let oldCell := oldRow.getD z PairCost.zero
      let pair' := st.pair.set x (oldRow.set z (oldCell.add delta))
      let adj1 := st.adj.set x ((st.adj.getD x []).set z true)
      let adj' := adj1.set z ((adj1.getD z []).set x true)
      ⟨active', adj', st.unary, pair', ⟨y, x, z, bFF, bFT, bTF, bTT⟩ :: st.stack⟩

/-- Expansion equation for `elimStep`. -/
theorem elimStep_eq (m : ℕ) (st : ElimState) :
    elimStep m st =
      let cands := (List.range m).filter fun y =>
        st.active.getD y false && decide ((activeNbrs m st.active st.adj y).length < 3)
      if cands.length == 0 then
        st
      else
        let y := cands.headD 0
        let active' := st.active.set y false
        let nbrs := activeNbrs m st.active st.adj y
        let uy := st.unary.getD y (0, 0)
        if nbrs.length == 0 then
          let b := decide (uy.2 < uy.1)
          ⟨active', st.adj, st.unary, st.pair, ⟨y, 0, 0, b, b, b, b⟩ :: st.stack⟩
        else if nbrs.length == 1 then
          let x := nbrs.headD 0
          let tFF := uy.1 + lookupPair st.pair x y false false
          let tFT := uy.2 + lookupPair st.pair x y false true
          let tTF := uy.1 + lookupPair st.pair x y true false
          let tTT := uy.2 + lookupPair st.pair x y true true
          let cF := min tFF tFT
          let cT := min tTF tTT
          let bF := decide (tFT < tFF)
          let bT := decide (tTT < tTF)
          let ux := st.unary.getD x (0, 0)
          let unary' := st.unary.set x (ux.1 + cF, ux.2 + cT)
          ⟨active', st.adj, unary', st.pair, ⟨y, x, 0, bF, bF, bT, bT⟩ :: st.stack⟩
        else
          let x := nbrs.getD 0 0
          let z := nbrs.getD 1 0
          let tFFF := uy.1 + lookupPair st.pair x y false false +
            lookupPair st.pair z y false false
          let tFFT := uy.2 + lookupPair st.pair x y false true +
            lookupPair st.pair z y false true
          let tFTF := uy.1 + lookupPair st.pair x y false false +
            lookupPair st.pair z y true false
          let tFTT := uy.2 + lookupPair st.pair x y false true +
            lookupPair st.pair z y true true
          let tTFF := uy.1 + lookupPair st.pair x y true false +
            lookupPair st.pair z y false false
          let tTFT := uy.2 + lookupPair st.pair x y true true +
            lookupPair st.pair z y false true
          let tTTF := uy.1 + lookupPair st.pair x y true false +
            lookupPair st.pair z y true false
          let tTTT := uy.2 + lookupPair st.pair x y true true +
            lookupPair st.pair z y true true
          let delta : PairCost := ⟨min tFFF tFFT, min tFTF tFTT, min tTFF tTFT, min tTTF tTTT⟩
          let bFF := decide (tFFT < tFFF)
          let bFT := decide (tFTT < tFTF)
          let bTF := decide (tTFT < tTFF)
          let bTT := decide (tTTT < tTTF)
          let oldRow := st.pair.getD x []
          let oldCell := oldRow.getD z PairCost.zero
          let pair' := st.pair.set x (oldRow.set z (oldCell.add delta))
          let adj1 := st.adj.set x ((st.adj.getD x []).set z true)
          let adj' := adj1.set z ((adj1.getD z []).set x true)
          ⟨active', adj', st.unary, pair', ⟨y, x, z, bFF, bFT, bTF, bTT⟩ :: st.stack⟩ := by rfl

/-- Apply one `BackSubRule` to a partial outcome list `s`. -/
def applyBackSubRule (s : List Bool) (r : BackSubRule) : List Bool :=
  let a := s.getD r.x false
  let b := s.getD r.z false
  let vy := if a then (if b then r.bTT else r.bTF) else (if b then r.bFT else r.bFF)
  s.set r.y vy

/-- Expansion equation for `applyBackSubRule`. -/
theorem applyBackSubRule_eq (s : List Bool) (r : BackSubRule) :
    applyBackSubRule s r =
      s.set r.y (if s.getD r.x false then (if s.getD r.z false then r.bTT else r.bTF)
        else (if s.getD r.z false then r.bFT else r.bFF)) := by rfl

/-- Reconstruct an outcome by folding the elimination stack in reverse elimination order. -/
def backSub (m : ℕ) (stack : List BackSubRule) : List Bool :=
  stack.foldl applyBackSubRule (List.replicate m false)

/-- Expansion equation for `backSub`. -/
theorem backSub_eq (m : ℕ) (stack : List BackSubRule) :
    backSub m stack = stack.foldl applyBackSubRule (List.replicate m false) := by rfl

/-- **Theorem 3 algorithm (`cor:opt`, `main.tex:481-492`)**: exact polynomial-time CMS solver for
profiles with `Δ_i ≤ 1` and global dependency treewidth `≤ 2`. -/
def solveTreewidthTwo (P : Profile) : List Bool :=
  let finalSt := (elimStep P.numIssues)^[P.numIssues] (initElimState P)
  backSub P.numIssues finalSt.stack

/-- Expansion equation for `solveTreewidthTwo`. -/
theorem solveTreewidthTwo_eq (P : Profile) :
    solveTreewidthTwo P =
      backSub P.numIssues ((elimStep P.numIssues)^[P.numIssues] (initElimState P)).stack := by rfl

/-! ### Polynomial-time computability proof (`theorem3_opt_polyTime`) -/

@[fun_prop]
private theorem computableInPolyTime_pairCost_mk {α : Type} {encIn : α ↪ List Bool}
    {ff ft tf tt : α → ℕ}
    (h1 : ComputableInPolyTime ff encIn encNat) (h2 : ComputableInPolyTime ft encIn encNat)
    (h3 : ComputableInPolyTime tf encIn encNat) (h4 : ComputableInPolyTime tt encIn encNat) :
    ComputableInPolyTime (fun x => PairCost.mk (ff x) (ft x) (tf x) (tt x)) encIn encPairCost :=
  ((h1.prod h2).prod (h3.prod h4)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_pairCost_unpack :
    ComputableInPolyTime (fun c : PairCost => ((c.ff, c.ft), (c.tf, c.tt)))
      encPairCost (encPair (encPair encNat encNat) (encPair encNat encNat)) :=
  of_eq fun _ => rfl

@[fun_prop]
private theorem computableInPolyTime_pairCost_ff :
    ComputableInPolyTime PairCost.ff encPairCost encNat :=
  ((fst encNat encNat).comp (fst (encPair encNat encNat) (encPair encNat encNat))).comp
    computableInPolyTime_pairCost_unpack

@[fun_prop]
private theorem computableInPolyTime_pairCost_ft :
    ComputableInPolyTime PairCost.ft encPairCost encNat :=
  ((snd encNat encNat).comp (fst (encPair encNat encNat) (encPair encNat encNat))).comp
    computableInPolyTime_pairCost_unpack

@[fun_prop]
private theorem computableInPolyTime_pairCost_tf :
    ComputableInPolyTime PairCost.tf encPairCost encNat :=
  ((fst encNat encNat).comp (snd (encPair encNat encNat) (encPair encNat encNat))).comp
    computableInPolyTime_pairCost_unpack

@[fun_prop]
private theorem computableInPolyTime_pairCost_tt :
    ComputableInPolyTime PairCost.tt encPairCost encNat :=
  ((snd encNat encNat).comp (snd (encPair encNat encNat) (encPair encNat encNat))).comp
    computableInPolyTime_pairCost_unpack

@[fun_prop]
private theorem computableInPolyTime_pairCost_eval (a b : Bool) :
    ComputableInPolyTime (fun c : PairCost => c.eval a b) encPairCost encNat := by
  cases a <;> cases b <;> unfold PairCost.eval <;> fun_prop

@[fun_prop]
private theorem computableInPolyTime_pairCost_add :
    ComputableInPolyTime (fun p : PairCost × PairCost => p.1.add p.2)
      (encPair encPairCost encPairCost) encPairCost := by
  unfold PairCost.add
  have h1 : ComputableInPolyTime (fun p : PairCost × PairCost => p.1.ff + p.2.ff)
      (encPair encPairCost encPairCost) encNat :=
    binary_add' (computableInPolyTime_pairCost_ff.comp (fst _ _))
      (computableInPolyTime_pairCost_ff.comp (snd _ _))
  have h2 : ComputableInPolyTime (fun p : PairCost × PairCost => p.1.ft + p.2.ft)
      (encPair encPairCost encPairCost) encNat :=
    binary_add' (computableInPolyTime_pairCost_ft.comp (fst _ _))
      (computableInPolyTime_pairCost_ft.comp (snd _ _))
  have h3 : ComputableInPolyTime (fun p : PairCost × PairCost => p.1.tf + p.2.tf)
      (encPair encPairCost encPairCost) encNat :=
    binary_add' (computableInPolyTime_pairCost_tf.comp (fst _ _))
      (computableInPolyTime_pairCost_tf.comp (snd _ _))
  have h4 : ComputableInPolyTime (fun p : PairCost × PairCost => p.1.tt + p.2.tt)
      (encPair encPairCost encPairCost) encNat :=
    binary_add' (computableInPolyTime_pairCost_tt.comp (fst _ _))
      (computableInPolyTime_pairCost_tt.comp (snd _ _))
  exact computableInPolyTime_pairCost_mk h1 h2 h3 h4

@[fun_prop]
private theorem computableInPolyTime_backSubRule_mk {α : Type} {encIn : α ↪ List Bool}
    {y x z : α → ℕ} {bFF bFT bTF bTT : α → Bool}
    (hy : ComputableInPolyTime y encIn encUnary) (hx : ComputableInPolyTime x encIn encUnary)
    (hz : ComputableInPolyTime z encIn encUnary)
    (h1 : ComputableInPolyTime bFF encIn encBool) (h2 : ComputableInPolyTime bFT encIn encBool)
    (h3 : ComputableInPolyTime bTF encIn encBool) (h4 : ComputableInPolyTime bTT encIn encBool) :
    ComputableInPolyTime
      (fun a => BackSubRule.mk (y a) (x a) (z a) (bFF a) (bFT a) (bTF a) (bTT a))
      encIn encBackSubRule :=
  ((hy.prod (hx.prod hz)).prod ((h1.prod h2).prod (h3.prod h4))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_backSubRule_unpack :
    ComputableInPolyTime
      (fun r : BackSubRule => ((r.y, (r.x, r.z)), ((r.bFF, r.bFT), (r.bTF, r.bTT))))
      encBackSubRule
      (encPair (encPair encUnary (encPair encUnary encUnary))
        (encPair (encPair encBool encBool) (encPair encBool encBool))) :=
  of_eq fun _ => rfl

@[fun_prop]
private theorem computableInPolyTime_backSubRule_y :
    ComputableInPolyTime BackSubRule.y encBackSubRule encUnary :=
  ((fst encUnary (encPair encUnary encUnary)).comp
    (fst (encPair encUnary (encPair encUnary encUnary))
      (encPair (encPair encBool encBool) (encPair encBool encBool)))).comp
    computableInPolyTime_backSubRule_unpack

@[fun_prop]
private theorem computableInPolyTime_backSubRule_x :
    ComputableInPolyTime BackSubRule.x encBackSubRule encUnary :=
  ((fst encUnary encUnary).comp ((snd encUnary (encPair encUnary encUnary)).comp
    (fst (encPair encUnary (encPair encUnary encUnary))
      (encPair (encPair encBool encBool) (encPair encBool encBool))))).comp
    computableInPolyTime_backSubRule_unpack

@[fun_prop]
private theorem computableInPolyTime_backSubRule_z :
    ComputableInPolyTime BackSubRule.z encBackSubRule encUnary :=
  ((snd encUnary encUnary).comp ((snd encUnary (encPair encUnary encUnary)).comp
    (fst (encPair encUnary (encPair encUnary encUnary))
      (encPair (encPair encBool encBool) (encPair encBool encBool))))).comp
    computableInPolyTime_backSubRule_unpack

@[fun_prop]
private theorem computableInPolyTime_backSubRule_bFF :
    ComputableInPolyTime BackSubRule.bFF encBackSubRule encBool :=
  ((fst encBool encBool).comp ((fst (encPair encBool encBool) (encPair encBool encBool)).comp
    (snd (encPair encUnary (encPair encUnary encUnary))
      (encPair (encPair encBool encBool) (encPair encBool encBool))))).comp
    computableInPolyTime_backSubRule_unpack

@[fun_prop]
private theorem computableInPolyTime_backSubRule_bFT :
    ComputableInPolyTime BackSubRule.bFT encBackSubRule encBool :=
  ((snd encBool encBool).comp ((fst (encPair encBool encBool) (encPair encBool encBool)).comp
    (snd (encPair encUnary (encPair encUnary encUnary))
      (encPair (encPair encBool encBool) (encPair encBool encBool))))).comp
    computableInPolyTime_backSubRule_unpack

@[fun_prop]
private theorem computableInPolyTime_backSubRule_bTF :
    ComputableInPolyTime BackSubRule.bTF encBackSubRule encBool :=
  ((fst encBool encBool).comp ((snd (encPair encBool encBool) (encPair encBool encBool)).comp
    (snd (encPair encUnary (encPair encUnary encUnary))
      (encPair (encPair encBool encBool) (encPair encBool encBool))))).comp
    computableInPolyTime_backSubRule_unpack

@[fun_prop]
private theorem computableInPolyTime_backSubRule_bTT :
    ComputableInPolyTime BackSubRule.bTT encBackSubRule encBool :=
  ((snd encBool encBool).comp ((snd (encPair encBool encBool) (encPair encBool encBool)).comp
    (snd (encPair encUnary (encPair encUnary encUnary))
      (encPair (encPair encBool encBool) (encPair encBool encBool))))).comp
    computableInPolyTime_backSubRule_unpack

@[fun_prop]
private theorem computableInPolyTime_elimState_mk {α : Type} {encIn : α ↪ List Bool}
    {a : α → List Bool} {g : α → List (List Bool)} {u : α → List (ℕ × ℕ)}
    {p : α → List (List PairCost)} {k : α → List BackSubRule}
    (ha : ComputableInPolyTime a encIn (encList encBool))
    (hg : ComputableInPolyTime g encIn (encList (encList encBool)))
    (hu : ComputableInPolyTime u encIn (encList (encPair encNat encNat)))
    (hp : ComputableInPolyTime p encIn (encList (encList encPairCost)))
    (hk : ComputableInPolyTime k encIn (encList encBackSubRule)) :
    ComputableInPolyTime (fun x => ElimState.mk (a x) (g x) (u x) (p x) (k x))
      encIn encElimState :=
  (ha.prod (hg.prod (hu.prod (hp.prod hk)))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_elimState_unpack :
    ComputableInPolyTime
      (fun st : ElimState => (st.active, (st.adj, (st.unary, (st.pair, st.stack)))))
      encElimState
      (encPair (encList encBool)
        (encPair (encList (encList encBool))
          (encPair (encList (encPair encNat encNat))
            (encPair (encList (encList encPairCost)) (encList encBackSubRule))))) :=
  of_eq fun _ => rfl

@[fun_prop]
private theorem computableInPolyTime_elimState_active :
    ComputableInPolyTime ElimState.active encElimState (encList encBool) :=
  (fst (encList encBool) _).comp computableInPolyTime_elimState_unpack

@[fun_prop]
private theorem computableInPolyTime_elimState_adj :
    ComputableInPolyTime ElimState.adj encElimState (encList (encList encBool)) :=
  ((fst (encList (encList encBool)) _).comp (snd (encList encBool) _)).comp
    computableInPolyTime_elimState_unpack

@[fun_prop]
private theorem computableInPolyTime_elimState_unary :
    ComputableInPolyTime ElimState.unary encElimState (encList (encPair encNat encNat)) :=
  ((fst (encList (encPair encNat encNat)) _).comp
    ((snd (encList (encList encBool)) _).comp (snd (encList encBool) _))).comp
    computableInPolyTime_elimState_unpack

@[fun_prop]
private theorem computableInPolyTime_elimState_pair :
    ComputableInPolyTime ElimState.pair encElimState (encList (encList encPairCost)) :=
  ((fst (encList (encList encPairCost)) (encList encBackSubRule)).comp
    ((snd (encList (encPair encNat encNat)) _).comp
      ((snd (encList (encList encBool)) _).comp (snd (encList encBool) _)))).comp
    computableInPolyTime_elimState_unpack

@[fun_prop]
private theorem computableInPolyTime_elimState_stack :
    ComputableInPolyTime ElimState.stack encElimState (encList encBackSubRule) :=
  ((snd (encList (encList encPairCost)) (encList encBackSubRule)).comp
    ((snd (encList (encPair encNat encNat)) _).comp
      ((snd (encList (encList encBool)) _).comp (snd (encList encBool) _)))).comp
    computableInPolyTime_elimState_unpack

private theorem computableInPolyTime_binMin {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => min (f x) (g x)) encIn encNat := by
  have heq : (fun x => min (f x) (g x)) =
      fun x => if decide (f x < g x) = true then f x else g x := by
    funext x; by_cases h : f x < g x <;> simp [h] <;> omega
  rw [heq]
  exact (binary_lt' hf hg).ite hf hg

private theorem computableInPolyTime_lookupPair (a b : Bool) :
    ComputableInPolyTime (fun q : (List (List PairCost) × ℕ) × ℕ =>
      lookupPair q.1.1 q.1.2 q.2 a b)
      (encPair (encPair (encList (encList encPairCost)) encUnary) encUnary) encNat := by
  unfold lookupPair
  let encQ := encPair (encPair (encList (encList encPairCost)) encUnary) encUnary
  have hP : ComputableInPolyTime (fun q : (List (List PairCost) × ℕ) × ℕ => q.1.1)
      encQ (encList (encList encPairCost)) := by fun_prop
  have hU : ComputableInPolyTime (fun q : (List (List PairCost) × ℕ) × ℕ => q.1.2)
      encQ encUnary := by fun_prop
  have hV : ComputableInPolyTime (fun q : (List (List PairCost) × ℕ) × ℕ => q.2)
      encQ encUnary := by fun_prop
  have hUV : ComputableInPolyTime
      (fun q : (List (List PairCost) × ℕ) × ℕ =>
        ((q.1.1.getD q.1.2 []).getD q.2 PairCost.zero).eval a b) encQ encNat := by
    have hrow : ComputableInPolyTime
        (fun q : (List (List PairCost) × ℕ) × ℕ => q.1.1.getD q.1.2 [])
        encQ (encList encPairCost) := by fun_prop
    have hcell : ComputableInPolyTime
        (fun q : (List (List PairCost) × ℕ) × ℕ => (q.1.1.getD q.1.2 []).getD q.2 PairCost.zero)
        encQ encPairCost := by fun_prop
    exact (computableInPolyTime_pairCost_eval a b).comp hcell
  have hVU : ComputableInPolyTime
      (fun q : (List (List PairCost) × ℕ) × ℕ =>
        ((q.1.1.getD q.2 []).getD q.1.2 PairCost.zero).eval b a) encQ encNat := by
    have hrow : ComputableInPolyTime
        (fun q : (List (List PairCost) × ℕ) × ℕ => q.1.1.getD q.2 [])
        encQ (encList encPairCost) := by fun_prop
    have hcell : ComputableInPolyTime
        (fun q : (List (List PairCost) × ℕ) × ℕ => (q.1.1.getD q.2 []).getD q.1.2 PairCost.zero)
        encQ encPairCost := by fun_prop
    exact (computableInPolyTime_pairCost_eval b a).comp hcell
  exact ite_decide (unary_lt' hU hV) hUV
    (ite_decide (unary_lt' hV hU) hVU (const (0 : ℕ)))

private theorem computableInPolyTime_activeNbrs :
    ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List (List Bool)) × ℕ =>
        activeNbrs q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary (encList encBool)) (encList (encList encBool))) encUnary)
      (encList encUnary) := by
  let encBase := encPair (encPair (encPair encUnary (encList encBool))
    (encList (encList encBool))) encUnary
  let encQ := encPair encBase encUnary
  have hM : ComputableInPolyTime (fun q : (((ℕ × List Bool) × List (List Bool)) × ℕ) × ℕ =>
      q.1.1.1.1) encQ encUnary := by fun_prop
  have hAct : ComputableInPolyTime (fun q : (((ℕ × List Bool) × List (List Bool)) × ℕ) × ℕ =>
      q.1.1.1.2) encQ (encList encBool) := by fun_prop
  have hAdj : ComputableInPolyTime (fun q : (((ℕ × List Bool) × List (List Bool)) × ℕ) × ℕ =>
      q.1.1.2) encQ (encList (encList encBool)) := by fun_prop
  have hY : ComputableInPolyTime (fun q : (((ℕ × List Bool) × List (List Bool)) × ℕ) × ℕ =>
      q.1.2) encQ encUnary := by fun_prop
  have hU : ComputableInPolyTime (fun q : (((ℕ × List Bool) × List (List Bool)) × ℕ) × ℕ =>
      q.2) encQ encUnary := by fun_prop
  have hne : ComputableInPolyTime (fun q : (((ℕ × List Bool) × List (List Bool)) × ℕ) × ℕ =>
      !(q.2 == q.1.2)) encQ encBool := bool_not.comp (unary_beq' hU hY)
  have hactU : ComputableInPolyTime (fun q : (((ℕ × List Bool) × List (List Bool)) × ℕ) × ℕ =>
      q.1.1.1.2.getD q.2 false) encQ encBool := by fun_prop
  have hadjYU : ComputableInPolyTime (fun q : (((ℕ × List Bool) × List (List Bool)) × ℕ) × ℕ =>
      (q.1.1.2.getD q.1.2 []).getD q.2 false) encQ encBool := by
    have hrow : ComputableInPolyTime (fun q : (((ℕ × List Bool) × List (List Bool)) × ℕ) × ℕ =>
        q.1.1.2.getD q.1.2 []) encQ (encList encBool) := by fun_prop
    fun_prop
  have hpred : ComputableInPolyTime (fun q : (((ℕ × List Bool) × List (List Bool)) × ℕ) × ℕ =>
      !(q.2 == q.1.2) && q.1.1.1.2.getD q.2 false && (q.1.1.2.getD q.1.2 []).getD q.2 false)
      encQ encBool := bool_and' (bool_and' hne hactU) hadjYU
  have hrange : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List (List Bool)) × ℕ =>
      List.range q.1.1.1) encBase (encList encUnary) := by fun_prop
  unfold activeNbrs
  exact filterWithInput hrange hpred

private theorem computableInPolyTime_initElimState :
    ComputableInPolyTime initElimState encProfile encElimState := by
  have hm : ComputableInPolyTime Profile.numIssues encProfile encUnary := by fun_prop
  have hact : ComputableInPolyTime (fun P : Profile => List.replicate P.numIssues true)
      encProfile (encList encBool) := by fun_prop
  have hadj : ComputableInPolyTime (fun P : Profile =>
      (List.range P.numIssues).map fun u =>
        (List.range P.numIssues).map fun v => !(u == v) && (hasDepEdge P u v || hasDepEdge P v u))
      encProfile (encList (encList encBool)) := by
    refine mapWithInput (range.comp hm) ?_
    let encPU := encPair encProfile encUnary
    have hr : ComputableInPolyTime (fun q : Profile × ℕ => List.range q.1.numIssues)
        encPU (encList encUnary) := by fun_prop
    refine mapWithInput hr ?_
    let encPUV := encPair encPU encUnary
    have hP : ComputableInPolyTime (fun q : (Profile × ℕ) × ℕ => q.1.1) encPUV encProfile := by
      fun_prop
    have hU : ComputableInPolyTime (fun q : (Profile × ℕ) × ℕ => q.1.2) encPUV encUnary := by
      fun_prop
    have hV : ComputableInPolyTime (fun q : (Profile × ℕ) × ℕ => q.2) encPUV encUnary := by
      fun_prop
    have hne := bool_not.comp (unary_beq' hU hV)
    have h1 := computableInPolyTime_hasDepEdge.comp ((hP.prod hU).prod hV)
    have h2 := computableInPolyTime_hasDepEdge.comp ((hP.prod hV).prod hU)
    exact bool_and' hne (bool_or' h1 h2)
  have hun : ComputableInPolyTime (fun P : Profile =>
      (List.range P.numIssues).map fun u => (uncondCost P u false, uncondCost P u true))
      encProfile (encList (encPair encNat encNat)) := by
    refine mapWithInput (range.comp hm) ?_
    exact (unary_to_binary.comp (computableInPolyTime_uncondCost false)).prod
      (unary_to_binary.comp (computableInPolyTime_uncondCost true))
  have hpair : ComputableInPolyTime (fun P : Profile =>
      (List.range P.numIssues).map fun u =>
        (List.range P.numIssues).map fun v =>
          if u < v then
            ⟨edgeCost P u v false false + edgeCost P v u false false,
             edgeCost P u v false true + edgeCost P v u true false,
             edgeCost P u v true false + edgeCost P v u false true,
             edgeCost P u v true true + edgeCost P v u true true⟩
          else PairCost.zero)
      encProfile (encList (encList encPairCost)) := by
    refine mapWithInput (range.comp hm) ?_
    let encPU := encPair encProfile encUnary
    have hr : ComputableInPolyTime (fun q : Profile × ℕ => List.range q.1.numIssues)
        encPU (encList encUnary) := by fun_prop
    refine mapWithInput hr ?_
    let encPUV := encPair encPU encUnary
    have hP : ComputableInPolyTime (fun q : (Profile × ℕ) × ℕ => q.1.1) encPUV encProfile := by
      fun_prop
    have hU : ComputableInPolyTime (fun q : (Profile × ℕ) × ℕ => q.1.2) encPUV encUnary := by
      fun_prop
    have hV : ComputableInPolyTime (fun q : (Profile × ℕ) × ℕ => q.2) encPUV encUnary := by
      fun_prop
    have he (a b : Bool) : ComputableInPolyTime
        (fun q : (Profile × ℕ) × ℕ => edgeCost q.1.1 q.1.2 q.2 a b + edgeCost q.1.1 q.2 q.1.2 b a)
        encPUV encNat :=
      binary_add'
        (unary_to_binary.comp ((computableInPolyTime_edgeCost a b).comp ((hP.prod hU).prod hV)))
        (unary_to_binary.comp ((computableInPolyTime_edgeCost b a).comp ((hP.prod hV).prod hU)))
    exact ite_decide (unary_lt' hU hV)
      (computableInPolyTime_pairCost_mk (he false false) (he false true)
        (he true false) (he true true))
      (const PairCost.zero)
  unfold initElimState
  exact computableInPolyTime_elimState_mk hact hadj hun hpair (const [])

private theorem computableInPolyTime_elimStep :
    ComputableInPolyTime (fun p : ℕ × ElimState => elimStep p.1 p.2)
      (encPair encUnary encElimState) encElimState := by
  let encIn := encPair encUnary encElimState
  have hM : ComputableInPolyTime (fun p : ℕ × ElimState => p.1) encIn encUnary := by fun_prop
  have hSt : ComputableInPolyTime (fun p : ℕ × ElimState => p.2) encIn encElimState := by fun_prop
  have hAct : ComputableInPolyTime (fun p : ℕ × ElimState => p.2.active)
      encIn (encList encBool) := by fun_prop
  have hAdj : ComputableInPolyTime (fun p : ℕ × ElimState => p.2.adj)
      encIn (encList (encList encBool)) := by fun_prop
  have hUn : ComputableInPolyTime (fun p : ℕ × ElimState => p.2.unary)
      encIn (encList (encPair encNat encNat)) := by fun_prop
  have hPair : ComputableInPolyTime (fun p : ℕ × ElimState => p.2.pair)
      encIn (encList (encList encPairCost)) := by fun_prop
  have hStack : ComputableInPolyTime (fun p : ℕ × ElimState => p.2.stack)
      encIn (encList encBackSubRule) := by fun_prop
  let candsFn : ℕ × ElimState → List ℕ := fun p =>
    (List.range p.1).filter fun y =>
      p.2.active.getD y false && decide ((activeNbrs p.1 p.2.active p.2.adj y).length < 3)
  have hcands : ComputableInPolyTime candsFn encIn (encList encUnary) := by
    refine filterWithInput (range.comp hM) ?_
    let encQ := encPair encIn encUnary
    have hM' : ComputableInPolyTime (fun q : (ℕ × ElimState) × ℕ => q.1.1) encQ encUnary := by
      fun_prop
    have hAct' : ComputableInPolyTime (fun q : (ℕ × ElimState) × ℕ => q.1.2.active)
        encQ (encList encBool) := by fun_prop
    have hAdj' : ComputableInPolyTime (fun q : (ℕ × ElimState) × ℕ => q.1.2.adj)
        encQ (encList (encList encBool)) := by fun_prop
    have hY' : ComputableInPolyTime (fun q : (ℕ × ElimState) × ℕ => q.2) encQ encUnary := by
      fun_prop
    have hactY : ComputableInPolyTime (fun q : (ℕ × ElimState) × ℕ => q.1.2.active.getD q.2 false)
        encQ encBool := by fun_prop
    have hnbrsY : ComputableInPolyTime
        (fun q : (ℕ × ElimState) × ℕ => activeNbrs q.1.1 q.1.2.active q.1.2.adj q.2)
        encQ (encList encUnary) :=
      computableInPolyTime_activeNbrs.comp (((hM'.prod hAct').prod hAdj').prod hY')
    have hlenY : ComputableInPolyTime
        (fun q : (ℕ × ElimState) × ℕ => (activeNbrs q.1.1 q.1.2.active q.1.2.adj q.2).length)
        encQ encUnary := (length_list encUnary).comp hnbrsY
    exact bool_and' hactY (unary_lt' hlenY (const 3))
  have hY : ComputableInPolyTime (fun p : ℕ × ElimState => (candsFn p).headD 0) encIn encUnary :=
    (headD 0).comp hcands
  have hAct' : ComputableInPolyTime (fun p : ℕ × ElimState =>
      p.2.active.set ((candsFn p).headD 0) false) encIn (encList encBool) :=
    listSetWithInput encBool hAct hY (const false)
  have hNbrs : ComputableInPolyTime (fun p : ℕ × ElimState =>
      activeNbrs p.1 p.2.active p.2.adj ((candsFn p).headD 0)) encIn (encList encUnary) :=
    computableInPolyTime_activeNbrs.comp (((hM.prod hAct).prod hAdj).prod hY)
  have hNbrLen : ComputableInPolyTime (fun p : ℕ × ElimState =>
      (activeNbrs p.1 p.2.active p.2.adj ((candsFn p).headD 0)).length) encIn encUnary :=
    (length_list encUnary).comp hNbrs
  have hUy : ComputableInPolyTime (fun p : ℕ × ElimState =>
      p.2.unary.getD ((candsFn p).headD 0) (0, 0)) encIn (encPair encNat encNat) := by
    have := hUn; have := hY; fun_prop
  have hUy1 : ComputableInPolyTime (fun p : ℕ × ElimState =>
      (p.2.unary.getD ((candsFn p).headD 0) (0, 0)).1) encIn encNat := (fst encNat encNat).comp hUy
  have hUy2 : ComputableInPolyTime (fun p : ℕ × ElimState =>
      (p.2.unary.getD ((candsFn p).headD 0) (0, 0)).2) encIn encNat := (snd encNat encNat).comp hUy
  have hCase1 : ComputableInPolyTime (fun p : ℕ × ElimState =>
      let y := (candsFn p).headD 0
      let uy := p.2.unary.getD y (0, 0)
      let b := decide (uy.2 < uy.1)
      ElimState.mk (p.2.active.set y false) p.2.adj p.2.unary p.2.pair
        (⟨y, 0, 0, b, b, b, b⟩ :: p.2.stack)) encIn encElimState := by
    have hb := binary_lt' hUy2 hUy1
    have hrule := computableInPolyTime_backSubRule_mk hY (const 0) (const 0) hb hb hb hb
    exact computableInPolyTime_elimState_mk hAct' hAdj hUn hPair (cons' hrule hStack)
  have hCase2 : ComputableInPolyTime (fun p : ℕ × ElimState =>
      let y := (candsFn p).headD 0
      let nbrs := activeNbrs p.1 p.2.active p.2.adj y
      let uy := p.2.unary.getD y (0, 0)
      let x := nbrs.headD 0
      let tFF := uy.1 + lookupPair p.2.pair x y false false
      let tFT := uy.2 + lookupPair p.2.pair x y false true
      let tTF := uy.1 + lookupPair p.2.pair x y true false
      let tTT := uy.2 + lookupPair p.2.pair x y true true
      let cF := min tFF tFT
      let cT := min tTF tTT
      let bF := decide (tFT < tFF)
      let bT := decide (tTT < tTF)
      let ux := p.2.unary.getD x (0, 0)
      let unary' := p.2.unary.set x (ux.1 + cF, ux.2 + cT)
      ElimState.mk (p.2.active.set y false) p.2.adj unary' p.2.pair
        (⟨y, x, 0, bF, bF, bT, bT⟩ :: p.2.stack)) encIn encElimState := by
    have hX : ComputableInPolyTime (fun p : ℕ × ElimState =>
        (activeNbrs p.1 p.2.active p.2.adj ((candsFn p).headD 0)).headD 0) encIn encUnary :=
      (headD 0).comp hNbrs
    have hLP (a b : Bool) := (computableInPolyTime_lookupPair a b).comp ((hPair.prod hX).prod hY)
    have htFF := binary_add' hUy1 (hLP false false)
    have htFT := binary_add' hUy2 (hLP false true)
    have htTF := binary_add' hUy1 (hLP true false)
    have htTT := binary_add' hUy2 (hLP true true)
    have hcF := computableInPolyTime_binMin htFF htFT
    have hcT := computableInPolyTime_binMin htTF htTT
    have hbF := binary_lt' htFT htFF
    have hbT := binary_lt' htTT htTF
    have hUx : ComputableInPolyTime (fun p : ℕ × ElimState =>
        p.2.unary.getD ((activeNbrs p.1 p.2.active p.2.adj ((candsFn p).headD 0)).headD 0) (0, 0))
        encIn (encPair encNat encNat) := by
      have := hUn; have := hX; fun_prop
    have hUx' := (binary_add' ((fst encNat encNat).comp hUx) hcF).prod
      (binary_add' ((snd encNat encNat).comp hUx) hcT)
    have hUn' := listSetWithInput (encPair encNat encNat) hUn hX hUx'
    have hrule := computableInPolyTime_backSubRule_mk hY hX (const 0) hbF hbF hbT hbT
    exact computableInPolyTime_elimState_mk hAct' hAdj hUn' hPair (cons' hrule hStack)
  have hCase3 : ComputableInPolyTime (fun p : ℕ × ElimState =>
      let y := (candsFn p).headD 0
      let nbrs := activeNbrs p.1 p.2.active p.2.adj y
      let uy := p.2.unary.getD y (0, 0)
      let x := nbrs.getD 0 0
      let z := nbrs.getD 1 0
      let tFFF := uy.1 + lookupPair p.2.pair x y false false + lookupPair p.2.pair z y false false
      let tFFT := uy.2 + lookupPair p.2.pair x y false true + lookupPair p.2.pair z y false true
      let tFTF := uy.1 + lookupPair p.2.pair x y false false + lookupPair p.2.pair z y true false
      let tFTT := uy.2 + lookupPair p.2.pair x y false true + lookupPair p.2.pair z y true true
      let tTFF := uy.1 + lookupPair p.2.pair x y true false + lookupPair p.2.pair z y false false
      let tTFT := uy.2 + lookupPair p.2.pair x y true true + lookupPair p.2.pair z y false true
      let tTTF := uy.1 + lookupPair p.2.pair x y true false + lookupPair p.2.pair z y true false
      let tTTT := uy.2 + lookupPair p.2.pair x y true true + lookupPair p.2.pair z y true true
      let delta : PairCost := ⟨min tFFF tFFT, min tFTF tFTT, min tTFF tTFT, min tTTF tTTT⟩
      let bFF := decide (tFFT < tFFF)
      let bFT := decide (tFTT < tFTF)
      let bTF := decide (tTFT < tTFF)
      let bTT := decide (tTTT < tTTF)
      let oldRow := p.2.pair.getD x []
      let oldCell := oldRow.getD z PairCost.zero
      let pair' := p.2.pair.set x (oldRow.set z (oldCell.add delta))
      let adj1 := p.2.adj.set x ((p.2.adj.getD x []).set z true)
      let adj' := adj1.set z ((adj1.getD z []).set x true)
      ElimState.mk (p.2.active.set y false) adj' p.2.unary pair'
        (⟨y, x, z, bFF, bFT, bTF, bTT⟩ :: p.2.stack)) encIn encElimState := by
    have hX : ComputableInPolyTime (fun p : ℕ × ElimState =>
        (activeNbrs p.1 p.2.active p.2.adj ((candsFn p).headD 0)).getD 0 0) encIn encUnary := by
      have := hNbrs; fun_prop
    have hZ : ComputableInPolyTime (fun p : ℕ × ElimState =>
        (activeNbrs p.1 p.2.active p.2.adj ((candsFn p).headD 0)).getD 1 0) encIn encUnary := by
      have := hNbrs; fun_prop
    have hLPX (a b : Bool) := (computableInPolyTime_lookupPair a b).comp ((hPair.prod hX).prod hY)
    have hLPZ (a b : Bool) := (computableInPolyTime_lookupPair a b).comp ((hPair.prod hZ).prod hY)
    have htFFF := binary_add' (binary_add' hUy1 (hLPX false false)) (hLPZ false false)
    have htFFT := binary_add' (binary_add' hUy2 (hLPX false true)) (hLPZ false true)
    have htFTF := binary_add' (binary_add' hUy1 (hLPX false false)) (hLPZ true false)
    have htFTT := binary_add' (binary_add' hUy2 (hLPX false true)) (hLPZ true true)
    have htTFF := binary_add' (binary_add' hUy1 (hLPX true false)) (hLPZ false false)
    have htTFT := binary_add' (binary_add' hUy2 (hLPX true true)) (hLPZ false true)
    have htTTF := binary_add' (binary_add' hUy1 (hLPX true false)) (hLPZ true false)
    have htTTT := binary_add' (binary_add' hUy2 (hLPX true true)) (hLPZ true true)
    have hdelta := computableInPolyTime_pairCost_mk
      (computableInPolyTime_binMin htFFF htFFT) (computableInPolyTime_binMin htFTF htFTT)
      (computableInPolyTime_binMin htTFF htTFT) (computableInPolyTime_binMin htTTF htTTT)
    have hbFF := binary_lt' htFFT htFFF
    have hbFT := binary_lt' htFTT htFTF
    have hbTF := binary_lt' htTFT htTFF
    have hbTT := binary_lt' htTTT htTTF
    have holdRow : ComputableInPolyTime (fun p : ℕ × ElimState =>
        p.2.pair.getD ((activeNbrs p.1 p.2.active p.2.adj ((candsFn p).headD 0)).getD 0 0) [])
        encIn (encList encPairCost) := by
      have := hPair; have := hX; fun_prop
    have holdCell : ComputableInPolyTime (fun p : ℕ × ElimState =>
        (p.2.pair.getD ((activeNbrs p.1 p.2.active p.2.adj ((candsFn p).headD 0)).getD 0 0)
          []).getD ((activeNbrs p.1 p.2.active p.2.adj ((candsFn p).headD 0)).getD 1 0)
          PairCost.zero) encIn encPairCost := by
      have := holdRow; have := hZ; fun_prop
    have hnewCell := computableInPolyTime_pairCost_add.comp (holdCell.prod hdelta)
    have hnewRow := listSetWithInput encPairCost holdRow hZ hnewCell
    have hPair' := listSetWithInput (encList encPairCost) hPair hX hnewRow
    have hadjRowX : ComputableInPolyTime (fun p : ℕ × ElimState =>
        p.2.adj.getD ((activeNbrs p.1 p.2.active p.2.adj ((candsFn p).headD 0)).getD 0 0) [])
        encIn (encList encBool) := by
      have := hAdj; have := hX; fun_prop
    have hadj1 := listSetWithInput (encList encBool) hAdj hX
      (listSetWithInput encBool hadjRowX hZ (const true))
    have hadjRowZ : ComputableInPolyTime (fun p : ℕ × ElimState =>
        (p.2.adj.set ((activeNbrs p.1 p.2.active p.2.adj ((candsFn p).headD 0)).getD 0 0)
          ((p.2.adj.getD ((activeNbrs p.1 p.2.active p.2.adj ((candsFn p).headD 0)).getD 0 0)
            []).set ((activeNbrs p.1 p.2.active p.2.adj ((candsFn p).headD 0)).getD 1 0)
            true)).getD ((activeNbrs p.1 p.2.active p.2.adj ((candsFn p).headD 0)).getD 1 0) [])
        encIn (encList encBool) := by
      have := hadj1; have := hZ; fun_prop
    have hadj' := listSetWithInput (encList encBool) hadj1 hZ
      (listSetWithInput encBool hadjRowZ hX (const true))
    have hrule := computableInPolyTime_backSubRule_mk hY hX hZ hbFF hbFT hbTF hbTT
    exact computableInPolyTime_elimState_mk hAct' hadj' hUn hPair' (cons' hrule hStack)
  unfold elimStep
  exact (unary_beq' ((length_list encUnary).comp hcands) (const 0)).ite hSt
    ((unary_beq' hNbrLen (const 0)).ite hCase1
      ((unary_beq' hNbrLen (const 1)).ite hCase2 hCase3))

private theorem mem_of_mem_set {α : Type*} {l : List α} {i : ℕ} {v x : α}
    (h : x ∈ l.set i v) : x ∈ l ∨ x = v := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero =>
      simp only [List.set, List.mem_cons] at h
      rcases h with rfl | hmem
      · exact Or.inr rfl
      · exact Or.inl (List.mem_cons_of_mem _ hmem)
    | succ i' =>
      simp only [List.set, List.mem_cons] at h
      rcases h with rfl | hmem
      · exact Or.inl (List.mem_cons_self ..)
      · rcases ih hmem with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr h2

/-- Size invariant valid for ALL profiles `P` (without well-formedness or treewidth assumptions)
used to bound `encElimState` across the `m` iterations of `elimStep`. -/
private structure SizeInv (P : Profile) (t : ℕ) (st : ElimState) : Prop where
  active_len : st.active.length = P.numIssues
  adj_len : st.adj.length = P.numIssues
  adj_row_len : ∀ r ∈ st.adj, r.length = P.numIssues
  unary_len : st.unary.length = P.numIssues
  unary_bound : ∀ u ∈ st.unary,
    u.1 ≤ 4 ^ t * (2 * P.numVoters + 1) ∧ u.2 ≤ 4 ^ t * (2 * P.numVoters + 1)
  pair_len : st.pair.length = P.numIssues
  pair_row_len : ∀ r ∈ st.pair, r.length = P.numIssues
  pair_bound : ∀ r ∈ st.pair, ∀ c ∈ r,
    c.ff ≤ 4 ^ t * (2 * P.numVoters + 1) ∧ c.ft ≤ 4 ^ t * (2 * P.numVoters + 1) ∧
    c.tf ≤ 4 ^ t * (2 * P.numVoters + 1) ∧ c.tt ≤ 4 ^ t * (2 * P.numVoters + 1)
  stack_len : st.stack.length ≤ t
  stack_bound : ∀ r ∈ st.stack, r.y ≤ P.numIssues ∧ r.x ≤ P.numIssues ∧ r.z ≤ P.numIssues

private theorem initElimState_sizeInv (P : Profile) : SizeInv P 0 (initElimState P) := by
  refine ⟨by simp [initElimState], by simp [initElimState], ?_, by simp [initElimState], ?_,
    by simp [initElimState], ?_, ?_, by simp [initElimState], by simp [initElimState]⟩
  · intro r hr
    simp only [initElimState, List.mem_map, List.mem_range] at hr
    rcases hr with ⟨_, _, rfl⟩; simp
  · intro u hu
    simp only [initElimState, List.mem_map, List.mem_range] at hu
    rcases hu with ⟨j, _, rfl⟩
    have h1 := uncondCost_le_numVoters P j false
    have h2 := uncondCost_le_numVoters P j true
    constructor <;> omega
  · intro r hr
    simp only [initElimState, List.mem_map, List.mem_range] at hr
    rcases hr with ⟨_, _, rfl⟩; simp
  · intro r hr c hc
    simp only [initElimState, List.mem_map, List.mem_range] at hr
    rcases hr with ⟨u, _, rfl⟩
    simp only [List.mem_map, List.mem_range] at hc
    rcases hc with ⟨v, _, rfl⟩
    split_ifs
    · have := edgeCost_le_numVoters P u v false false
      have := edgeCost_le_numVoters P v u false false
      have := edgeCost_le_numVoters P u v false true
      have := edgeCost_le_numVoters P v u true false
      have := edgeCost_le_numVoters P u v true false
      have := edgeCost_le_numVoters P v u false true
      have := edgeCost_le_numVoters P u v true true
      have := edgeCost_le_numVoters P v u true true
      dsimp only
      refine ⟨by omega, by omega, by omega, by omega⟩
    · simp [PairCost.zero]

private theorem eval_lookupPair_le {pair : List (List PairCost)} {M : ℕ}
    (hbound : ∀ r ∈ pair, ∀ c ∈ r, c.ff ≤ M ∧ c.ft ≤ M ∧ c.tf ≤ M ∧ c.tt ≤ M)
    (u v : ℕ) (a b : Bool) :
    lookupPair pair u v a b ≤ M := by
  have hcell : ∀ i j x y, ((pair.getD i []).getD j PairCost.zero).eval x y ≤ M := by
    intro i j x y
    by_cases hi : i < pair.length
    · rw [List.getD_eq_getElem _ _ hi]
      by_cases hj : j < pair[i].length
      · rw [List.getD_eq_getElem _ _ hj]
        have hc := hbound _ (List.getElem_mem hi) _ (List.getElem_mem hj)
        cases x <;> cases y <;> simp [PairCost.eval] <;> omega
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj), PairCost.eval_zero]; omega
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
      simp [PairCost.eval_zero]
  unfold lookupPair
  split_ifs
  · exact hcell u v a b
  · exact hcell v u b a
  · omega

private theorem getD_unary_le {unary : List (ℕ × ℕ)} {M : ℕ}
    (hbound : ∀ u ∈ unary, u.1 ≤ M ∧ u.2 ≤ M) (i : ℕ) :
    (unary.getD i (0, 0)).1 ≤ M ∧ (unary.getD i (0, 0)).2 ≤ M := by
  by_cases hi : i < unary.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact hbound _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
    exact ⟨Nat.zero_le M, Nat.zero_le M⟩

private theorem headD_filter_range_le (m : ℕ) (p : ℕ → Bool) :
    ((List.range m).filter p).headD 0 ≤ m := by
  cases h : (List.range m).filter p with
  | nil => simp
  | cons a l =>
    have ha : a ∈ (List.range m).filter p := by rw [h]; simp
    have hlt := List.mem_range.mp (List.mem_filter.mp ha).1
    simp only [List.headD_cons]
    omega

private theorem getD_filter_range_le (m k : ℕ) (p : ℕ → Bool) :
    ((List.range m).filter p).getD k 0 ≤ m := by
  by_cases hk : k < ((List.range m).filter p).length
  · rw [List.getD_eq_getElem _ _ hk]
    have hlt := List.mem_range.mp (List.mem_filter.mp (List.getElem_mem hk)).1
    omega
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]; omega

private theorem elimStep_sizeInv {P : Profile} {t : ℕ} {st : ElimState}
    (hinv : SizeInv P t st) : SizeInv P (t + 1) (elimStep P.numIssues st) := by
  let M := 4 ^ t * (2 * P.numVoters + 1)
  have hM4 : 4 ^ (t + 1) * (2 * P.numVoters + 1) = 4 * M := by dsimp [M]; ring
  have hM_mono : M ≤ 4 ^ (t + 1) * (2 * P.numVoters + 1) := by omega
  let cands := (List.range P.numIssues).filter fun y =>
    st.active.getD y false && decide ((activeNbrs P.numIssues st.active st.adj y).length < 3)
  let y := cands.headD 0
  let nbrs := activeNbrs P.numIssues st.active st.adj y
  let x1 := nbrs.headD 0
  let x2 := nbrs.getD 0 0
  let z2 := nbrs.getD 1 0
  have hy_le : y ≤ P.numIssues := headD_filter_range_le P.numIssues _
  have hx1_le : x1 ≤ P.numIssues := headD_filter_range_le P.numIssues _
  have hx2_le : x2 ≤ P.numIssues := getD_filter_range_le P.numIssues 0 _
  have hz2_le : z2 ≤ P.numIssues := getD_filter_range_le P.numIssues 1 _
  unfold elimStep
  dsimp only
  split_ifs with hemp h0 h1
  · exact ⟨hinv.active_len, hinv.adj_len, hinv.adj_row_len, hinv.unary_len,
      fun u hu => ⟨(hinv.unary_bound u hu).1.trans hM_mono,
        (hinv.unary_bound u hu).2.trans hM_mono⟩,
      hinv.pair_len, hinv.pair_row_len,
      fun r hr c hc =>
        ⟨(hinv.pair_bound r hr c hc).1.trans hM_mono,
         (hinv.pair_bound r hr c hc).2.1.trans hM_mono,
         (hinv.pair_bound r hr c hc).2.2.1.trans hM_mono,
         (hinv.pair_bound r hr c hc).2.2.2.trans hM_mono⟩,
      hinv.stack_len.trans (Nat.le_succ t), hinv.stack_bound⟩
  · refine ⟨by simp [hinv.active_len], hinv.adj_len, hinv.adj_row_len, hinv.unary_len,
      fun u hu => ⟨(hinv.unary_bound u hu).1.trans hM_mono,
        (hinv.unary_bound u hu).2.trans hM_mono⟩,
      hinv.pair_len, hinv.pair_row_len,
      fun r hr c hc =>
        ⟨(hinv.pair_bound r hr c hc).1.trans hM_mono,
         (hinv.pair_bound r hr c hc).2.1.trans hM_mono,
         (hinv.pair_bound r hr c hc).2.2.1.trans hM_mono,
         (hinv.pair_bound r hr c hc).2.2.2.trans hM_mono⟩,
      Nat.add_le_add_right hinv.stack_len 1, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hmem
    · exact ⟨hy_le, Nat.zero_le _, Nat.zero_le _⟩
    · exact hinv.stack_bound r hmem
  · refine ⟨by simp [hinv.active_len], hinv.adj_len, hinv.adj_row_len,
      by simp [hinv.unary_len], ?_, hinv.pair_len, hinv.pair_row_len,
      fun r hr c hc =>
        ⟨(hinv.pair_bound r hr c hc).1.trans hM_mono,
         (hinv.pair_bound r hr c hc).2.1.trans hM_mono,
         (hinv.pair_bound r hr c hc).2.2.1.trans hM_mono,
         (hinv.pair_bound r hr c hc).2.2.2.trans hM_mono⟩,
      Nat.add_le_add_right hinv.stack_len 1, ?_⟩
    · intro u hu
      rcases mem_of_mem_set hu with hmem | rfl
      · exact ⟨(hinv.unary_bound u hmem).1.trans hM_mono,
          (hinv.unary_bound u hmem).2.trans hM_mono⟩
      · have huy := getD_unary_le hinv.unary_bound y
        have hux := getD_unary_le hinv.unary_bound x1
        have hp1 := eval_lookupPair_le hinv.pair_bound x1 y false false
        have hp2 := eval_lookupPair_le hinv.pair_bound x1 y true false
        constructor
        · have hmin : min ((st.unary.getD y (0, 0)).1 + lookupPair st.pair x1 y false false)
              ((st.unary.getD y (0, 0)).2 + lookupPair st.pair x1 y false true) ≤
              (st.unary.getD y (0, 0)).1 + lookupPair st.pair x1 y false false :=
            Nat.min_le_left _ _
          dsimp only [y, nbrs, cands, x1] at huy hux hp1 hmin ⊢
          omega
        · have hmin : min ((st.unary.getD y (0, 0)).1 + lookupPair st.pair x1 y true false)
              ((st.unary.getD y (0, 0)).2 + lookupPair st.pair x1 y true true) ≤
              (st.unary.getD y (0, 0)).1 + lookupPair st.pair x1 y true false :=
            Nat.min_le_left _ _
          dsimp only [y, nbrs, cands, x1] at huy hux hp2 hmin ⊢
          omega
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hmem
      · exact ⟨hy_le, hx1_le, Nat.zero_le _⟩
      · exact hinv.stack_bound r hmem
  · have hadj_set_row : ∀ (g : List (List Bool)) (a b : ℕ),
        g.length = P.numIssues → (∀ r ∈ g, r.length = P.numIssues) →
        ∀ r ∈ g.set a ((g.getD a []).set b true), r.length = P.numIssues := by
      intro g a b hgl hgr r hr
      by_cases ha : a < g.length
      · rcases mem_of_mem_set hr with hmem | rfl
        · exact hgr r hmem
        · rw [List.length_set, List.getD_eq_getElem _ _ ha]; exact hgr _ (List.getElem_mem ha)
      · rw [List.set_eq_of_length_le (Nat.le_of_not_lt ha)] at hr
        exact hgr r hr
    have hadj1_row := hadj_set_row st.adj x2 z2 hinv.adj_len hinv.adj_row_len
    have hadj'_row := hadj_set_row _ z2 x2 (by simp [hinv.adj_len]) hadj1_row
    have hpair'_row : ∀ (v : PairCost), ∀ r ∈ st.pair.set x2 ((st.pair.getD x2 []).set z2 v),
        r.length = P.numIssues := by
      intro v r hr
      by_cases hx : x2 < st.pair.length
      · rcases mem_of_mem_set hr with hmem | rfl
        · exact hinv.pair_row_len r hmem
        · rw [List.length_set, List.getD_eq_getElem _ _ hx]
          exact hinv.pair_row_len _ (List.getElem_mem hx)
      · rw [List.set_eq_of_length_le (Nat.le_of_not_lt hx)] at hr
        exact hinv.pair_row_len r hr
    refine ⟨by simp [hinv.active_len], by simp [hinv.adj_len], hadj'_row, hinv.unary_len,
      fun u hu => ⟨(hinv.unary_bound u hu).1.trans hM_mono,
        (hinv.unary_bound u hu).2.trans hM_mono⟩,
      by simp [hinv.pair_len], hpair'_row _, ?_, Nat.add_le_add_right hinv.stack_len 1, ?_⟩
    · intro r hr c hc
      rcases mem_of_mem_set hr with hmem_r | rfl
      · exact ⟨(hinv.pair_bound r hmem_r c hc).1.trans hM_mono,
          (hinv.pair_bound r hmem_r c hc).2.1.trans hM_mono,
          (hinv.pair_bound r hmem_r c hc).2.2.1.trans hM_mono,
          (hinv.pair_bound r hmem_r c hc).2.2.2.trans hM_mono⟩
      · rcases mem_of_mem_set hc with hmem_c | rfl
        · by_cases hx : x2 < st.pair.length
          · rw [List.getD_eq_getElem _ _ hx] at hmem_c
            have hb := hinv.pair_bound _ (List.getElem_mem hx) c hmem_c
            exact ⟨hb.1.trans hM_mono, hb.2.1.trans hM_mono,
              hb.2.2.1.trans hM_mono, hb.2.2.2.trans hM_mono⟩
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hx)] at hmem_c
            simp at hmem_c
        · have huy := getD_unary_le hinv.unary_bound y
          have hcell_le : ∀ i j,
              let c0 := (st.pair.getD i []).getD j PairCost.zero
              c0.ff ≤ M ∧ c0.ft ≤ M ∧ c0.tf ≤ M ∧ c0.tt ≤ M := by
            intro i j
            by_cases hi : i < st.pair.length
            · rw [List.getD_eq_getElem _ _ hi]
              by_cases hj : j < st.pair[i].length
              · rw [List.getD_eq_getElem _ _ hj]
                exact hinv.pair_bound _ (List.getElem_mem hi) _ (List.getElem_mem hj)
              · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]
                simp [PairCost.zero]
            · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
              simp [PairCost.zero]
          have hc0 := hcell_le x2 z2
          have hpx0 := eval_lookupPair_le hinv.pair_bound x2 y false false
          have hpx1 := eval_lookupPair_le hinv.pair_bound x2 y true false
          have hpz0 := eval_lookupPair_le hinv.pair_bound z2 y false false
          have hpz1 := eval_lookupPair_le hinv.pair_bound z2 y true false
          simp only [PairCost.add]
          dsimp only [y, nbrs, cands, x2, z2] at huy hc0 hpx0 hpx1 hpz0 hpz1 ⊢
          refine ⟨?_, ?_, ?_, ?_⟩
          · exact (Nat.add_le_add_left (Nat.min_le_left _ _) _).trans (by omega)
          · exact (Nat.add_le_add_left (Nat.min_le_left _ _) _).trans (by omega)
          · exact (Nat.add_le_add_left (Nat.min_le_left _ _) _).trans (by omega)
          · exact (Nat.add_le_add_left (Nat.min_le_left _ _) _).trans (by omega)
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hmem
      · exact ⟨hy_le, hx2_le, hz2_le⟩
      · exact hinv.stack_bound r hmem

private theorem length_encList_le_mul {α : Type*} (enc : α ↪ List Bool) (l : List α) {B : ℕ}
    (hB : ∀ a ∈ l, (enc a).length ≤ B) :
    (encList enc l).length ≤ l.length * (2 * B + 1) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha := hB a (List.mem_cons_self ..)
    have hl := ih fun x hx => hB x (List.mem_cons_of_mem _ hx)
    have : (l.length + 1) * (2 * B + 1) = l.length * (2 * B + 1) + (2 * B + 1) := by ring
    omega

private theorem length_encNat_le_of_sizeInv {v t n m : ℕ}
    (ht : t ≤ m) (hv : v ≤ 4 ^ t * (2 * n + 1)) :
    (encNat v).length ≤ (m + 2) * (2 * n + 4) := by
  have h1 : 4 ^ t ≤ (2 * n + 4) ^ m := by
    calc 4 ^ t ≤ 4 ^ m := Nat.pow_le_pow_right (by omega) ht
      _ ≤ (2 * n + 4) ^ m := Nat.pow_le_pow_left (by omega) m
  have h2 : v ≤ ((2 * n + 3) + 1) ^ (m + 1) := by
    calc v ≤ 4 ^ t * (2 * n + 1) := hv
      _ ≤ (2 * n + 4) ^ m * (2 * n + 4) := Nat.mul_le_mul h1 (by omega)
      _ = ((2 * n + 3) + 1) ^ (m + 1) := by rw [Nat.pow_succ]
  have hlen := length_encNat_le_of_le_pow h2
  have hlog : Nat.log2 (2 * n + 3) ≤ 2 * n + 3 := Nat.log2_le_self _
  calc (encNat v).length ≤ (m + 1 + 1) * (Nat.log2 (2 * n + 3) + 1) := hlen
    _ ≤ (m + 2) * (2 * n + 4) := Nat.mul_le_mul_left (m + 2) (by omega)

private theorem length_encElimState_le {P : Profile} {t : ℕ} {st : ElimState}
    (ht : t ≤ P.numIssues) (hinv : SizeInv P t st) :
    (encElimState st).length ≤
      16 * (3 * P.numIssues + P.numIssues * (6 * P.numIssues + 1) +
        P.numIssues * (6 * ((P.numIssues + 2) * (2 * P.numVoters + 4)) + 3) +
        P.numIssues * (2 * (P.numIssues * (18 * ((P.numIssues + 2) * (2 * P.numVoters + 4)) + 9)) +
          1) +
        P.numIssues * (20 * P.numIssues + 37) + 10) := by
  set m := P.numIssues
  set n := P.numVoters
  set L := (m + 2) * (2 * n + 4)
  have hact_l : (encList encBool st.active).length ≤ 3 * m := by
    have h := length_encList_le_mul encBool st.active (B := 1) (fun b _ => by cases b <;> rfl)
    rw [hinv.active_len] at h
    omega
  have hadj_l : (encList (encList encBool) st.adj).length ≤ m * (6 * m + 1) := by
    have h := length_encList_le_mul (encList encBool) st.adj (B := 3 * m) (fun r hr => by
      have h1 := length_encList_le_mul encBool r (B := 1) (fun b _ => by cases b <;> rfl)
      rw [hinv.adj_row_len r hr] at h1
      omega)
    rw [hinv.adj_len] at h
    have : 2 * (3 * m) + 1 = 6 * m + 1 := by ring
    rwa [this] at h
  have hun_l : (encList (encPair encNat encNat) st.unary).length ≤ m * (6 * L + 3) := by
    have h := length_encList_le_mul (encPair encNat encNat) st.unary (B := 3 * L + 1)
      (fun u hu => by
      have h1 : (encNat u.1).length ≤ L := length_encNat_le_of_sizeInv ht (hinv.unary_bound u hu).1
      have h2 : (encNat u.2).length ≤ L := length_encNat_le_of_sizeInv ht (hinv.unary_bound u hu).2
      rw [length_encPair]
      omega)
    rw [hinv.unary_len] at h
    have : 2 * (3 * L + 1) + 1 = 6 * L + 3 := by ring
    rwa [this] at h
  have hpair_l : (encList (encList encPairCost) st.pair).length ≤
      m * (2 * (m * (18 * L + 9)) + 1) := by
    have h := length_encList_le_mul (encList encPairCost) st.pair (B := m * (18 * L + 9))
      (fun r hr => by
        have h1 := length_encList_le_mul encPairCost r (B := 9 * L + 4) (fun c hc => by
          have hb := hinv.pair_bound r hr c hc
          have h1 : (encNat c.ff).length ≤ L := length_encNat_le_of_sizeInv ht hb.1
          have h2 : (encNat c.ft).length ≤ L := length_encNat_le_of_sizeInv ht hb.2.1
          have h3 : (encNat c.tf).length ≤ L := length_encNat_le_of_sizeInv ht hb.2.2.1
          have h4 : (encNat c.tt).length ≤ L := length_encNat_le_of_sizeInv ht hb.2.2.2
          change (encPair (encPair encNat encNat) (encPair encNat encNat)
            ((c.ff, c.ft), (c.tf, c.tt))).length ≤ _
          simp only [length_encPair]
          omega)
        rw [hinv.pair_row_len r hr] at h1
        have : 2 * (9 * L + 4) + 1 = 18 * L + 9 := by ring
        rwa [this] at h1)
    rw [hinv.pair_len] at h
    exact h
  have hstack_l : (encList encBackSubRule st.stack).length ≤ m * (20 * m + 37) := by
    have h := length_encList_le_mul encBackSubRule st.stack (B := 10 * m + 18) (fun r hr => by
      have hb : r.y ≤ m ∧ r.x ≤ m ∧ r.z ≤ m := hinv.stack_bound r hr
      change (encPair (encPair encUnary (encPair encUnary encUnary))
        (encPair (encPair encBool encBool) (encPair encBool encBool))
        ((r.y, (r.x, r.z)), ((r.bFF, r.bFT), (r.bTF, r.bTT)))).length ≤ _
      simp only [length_encPair, encUnary_apply, List.length_replicate]
      have hbl : ∀ b : Bool, (encBool b).length = 1 := fun b => by cases b <;> rfl
      rw [hbl, hbl, hbl, hbl]
      omega)
    have hst : st.stack.length ≤ m := hinv.stack_len.trans ht
    calc (encList encBackSubRule st.stack).length
        ≤ st.stack.length * (2 * (10 * m + 18) + 1) := h
      _ ≤ m * (2 * (10 * m + 18) + 1) := Nat.mul_le_mul_right _ hst
      _ = m * (20 * m + 37) := by ring_nf
  change (encPair (encList encBool)
    (encPair (encList (encList encBool))
      (encPair (encList (encPair encNat encNat))
        (encPair (encList (encList encPairCost)) (encList encBackSubRule))))
    (st.active, (st.adj, (st.unary, (st.pair, st.stack))))).length ≤ _
  simp only [length_encPair]
  omega

private theorem computableInPolyTime_applyBackSubRule :
    ComputableInPolyTime (fun p : List Bool × BackSubRule => applyBackSubRule p.1 p.2)
      (encPair (encList encBool) encBackSubRule) (encList encBool) := by
  let encIn := encPair (encList encBool) encBackSubRule
  have hS : ComputableInPolyTime (fun p : List Bool × BackSubRule => p.1)
      encIn (encList encBool) := by fun_prop
  have hY : ComputableInPolyTime (fun p : List Bool × BackSubRule => p.2.y) encIn encUnary := by
    fun_prop
  have hX : ComputableInPolyTime (fun p : List Bool × BackSubRule => p.2.x) encIn encUnary := by
    fun_prop
  have hZ : ComputableInPolyTime (fun p : List Bool × BackSubRule => p.2.z) encIn encUnary := by
    fun_prop
  have hA : ComputableInPolyTime (fun p : List Bool × BackSubRule => p.1.getD p.2.x false)
      encIn encBool := by fun_prop
  have hB : ComputableInPolyTime (fun p : List Bool × BackSubRule => p.1.getD p.2.z false)
      encIn encBool := by fun_prop
  have hFF : ComputableInPolyTime (fun p : List Bool × BackSubRule => p.2.bFF) encIn encBool := by
    fun_prop
  have hFT : ComputableInPolyTime (fun p : List Bool × BackSubRule => p.2.bFT) encIn encBool := by
    fun_prop
  have hTF : ComputableInPolyTime (fun p : List Bool × BackSubRule => p.2.bTF) encIn encBool := by
    fun_prop
  have hTT : ComputableInPolyTime (fun p : List Bool × BackSubRule => p.2.bTT) encIn encBool := by
    fun_prop
  have hVy := hA.ite (hB.ite hTT hTF) (hB.ite hFT hFF)
  unfold applyBackSubRule
  exact listSetWithInput encBool hS hY hVy

private theorem computableInPolyTime_backSub :
    ComputableInPolyTime (fun p : ℕ × List BackSubRule => backSub p.1 p.2)
      (encPair encUnary (encList encBackSubRule)) (encList encBool) := by
  let encIn := encPair encUnary (encList encBackSubRule)
  have hM : ComputableInPolyTime (fun p : ℕ × List BackSubRule => p.1) encIn encUnary := by
    fun_prop
  have hStack : ComputableInPolyTime (fun p : ℕ × List BackSubRule => p.2)
      encIn (encList encBackSubRule) := by fun_prop
  have hInit : ComputableInPolyTime (fun p : ℕ × List BackSubRule => List.replicate p.1 false)
      encIn (encList encBool) := by fun_prop
  have hSize : PolyBounded (fun p : ℕ × List BackSubRule => (encIn p).length) (fun p => 3 * p.1) :=
    (PolyBounded.const 3).mul hM.polyBounded
  refine (foldl_spec hStack hInit computableInPolyTime_applyBackSubRule
    (fun p _ s => s.length = p.1) (fun p => List.length_replicate)
    (fun _ _ s r _ hs => by simp [applyBackSubRule, hs]) hSize
    (fun p _ s _ hs => by
      have h := length_encList_le_mul encBool s (B := 1) (fun b _ => by cases b <;> rfl)
      rw [hs] at h; omega)).1

/-- **Theorem 3 (polynomial time, `cor:opt`, `main.tex:481-484`)**: `solveTreewidthTwo` is
computable in deterministic polynomial time (`ComputableInPolyTime`) on all profile inputs. -/
theorem theorem3_opt_polyTime :
    ComputableInPolyTime solveTreewidthTwo encProfile (encList encBool) := by
  have hm : ComputableInPolyTime Profile.numIssues encProfile encUnary := by fun_prop
  have hn : ComputableInPolyTime Profile.numVoters encProfile encUnary :=
    (length_list (encList encIssueBallot)).comp computableInPolyTime_profile_ballots
  have hpm : PolyBounded (fun P => (encProfile P).length) Profile.numIssues := hm.polyBounded
  have hpn : PolyBounded (fun P => (encProfile P).length) Profile.numVoters := hn.polyBounded
  have hpL : PolyBounded (fun P => (encProfile P).length)
      (fun P => (P.numIssues + 2) * (2 * P.numVoters + 4)) :=
    (hpm.add (PolyBounded.const 2)).mul (((PolyBounded.const 2).mul hpn).add (PolyBounded.const 4))
  let sizeFn : Profile → ℕ := fun P =>
    16 * (3 * P.numIssues + P.numIssues * (6 * P.numIssues + 1) +
      P.numIssues * (6 * ((P.numIssues + 2) * (2 * P.numVoters + 4)) + 3) +
      P.numIssues * (2 * (P.numIssues * (18 * ((P.numIssues + 2) * (2 * P.numVoters + 4)) + 9)) +
        1) +
      P.numIssues * (20 * P.numIssues + 37) + 10)
  have hSize : PolyBounded (fun P => (encProfile P).length) sizeFn := by
    have h1 := (PolyBounded.const 3).mul hpm
    have h2 := hpm.mul (((PolyBounded.const 6).mul hpm).add (PolyBounded.const 1))
    have h3 := hpm.mul (((PolyBounded.const 6).mul hpL).add (PolyBounded.const 3))
    have h4 := hpm.mul (((PolyBounded.const 2).mul
      (hpm.mul (((PolyBounded.const 18).mul hpL).add (PolyBounded.const 9)))).add
      (PolyBounded.const 1))
    have h5 := hpm.mul (((PolyBounded.const 20).mul hpm).add (PolyBounded.const 37))
    exact (PolyBounded.const 16).mul
      ((((h1.add h2).add h3).add h4).add h5 |>.add (PolyBounded.const 10))
  have hIter : ComputableInPolyTime
      (fun P : Profile => (elimStep P.numIssues)^[P.numIssues] (initElimState P))
      encProfile encElimState :=
    (iterateWith_spec hm hm computableInPolyTime_initElimState computableInPolyTime_elimStep
      SizeInv initElimState_sizeInv (fun _ _ _ _ hinv => elimStep_sizeInv hinv) hSize
      (fun _ _ _ hi hinv => length_encElimState_le hi hinv)).1
  have hStack := computableInPolyTime_elimState_stack.comp hIter
  exact computableInPolyTime_backSub.comp (hm.prod hStack)

end Papers.arxiv_2202_01660
