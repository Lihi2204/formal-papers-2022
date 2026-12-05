module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raed Jaberi, "Minimum strongly biconnected
   spanning directed subgraph problem", arXiv:2207.04321, https://arxiv.org/abs/2207.04321.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import Papers.arxiv_2207_04321.PolyTimeConnectivity

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-!
# Executable `17/6`-Approximation Algorithm & Polynomial-Time Bounds (Lemma 2.7)

This module defines the executable polynomial-time (`ComputableInPolyTime`) algorithm
`approxSBSS17Over6` for **Lemma 2.7** (`main.tex:290-299`) of Raed Jaberi,
*Minimum strongly biconnected spanning directed subgraph problem* (`arXiv:2207.04321`),
together with its multi-tape Turing polynomial-time computability proofs.

## Main definitions

- `contract3Cycles`: 3-cycle contraction stage (`7/4`-approximation for MSCSS).
- `augmentToSBSSGraph`: biconnectivity augmentation stage (Lemma 2.5).
- `approxSBSS17Over6`: full `11/4 < 17/6`-approximation algorithm for Min-SBSS.

## Main results

- `computableInPolyTime_contract3Cycles`, `computableInPolyTime_augmentToSBSSGraph`,
  `computableInPolyTime_approxSBSS17Over6`: polynomial-time computability.
-/

public section

namespace Papers.arxiv_2207_04321

open Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Executable Definitions -/

section AlgoDefs

/-- Insert an optional edge `opt` into `A`, canonicalized as a sublist of `G.edges`. -/
@[expose] def addOptEdge (G : Cslib.Complexity.Graph) (A : List (ℕ × ℕ)) (opt : Option (ℕ × ℕ)) :
    List (ℕ × ℕ) :=
  opt.elim (G.edges.filter fun e => decide (e ∈ A))
    (fun e₀ => G.edges.filter fun e => decide (e ∈ A) || e == e₀)

/-- Boolean mutual-reachability predicate in `H`. -/
@[expose] def sameSCCBool (H : Cslib.Complexity.Graph) (x y : ℕ) : Bool :=
  decide (y ∈ dirReachFrom H x) && decide (x ∈ dirReachFrom H y)

/-- Canonical representative of the SCC of `x` in `H` (first vertex in `H.distinctVertices`
mutually reachable with `x`). -/
@[expose] def sccRep (H : Cslib.Complexity.Graph) (x : ℕ) : ℕ :=
  (H.distinctVertices.filter fun y => sameSCCBool H x y).headD x

/-- Canonical duplicate-free list of SCC representatives of `H`. -/
@[expose] def qReps (H : Cslib.Complexity.Graph) : List ℕ :=
  H.distinctVertices.filter fun r => r == sccRep H r

/-- Quotient adjacency test between distinct SCC representatives `r₁` and `r₂`. -/
@[expose] def qAdjBool (G H : Cslib.Complexity.Graph) (r₁ r₂ : ℕ) : Bool :=
  r₁ != r₂ && G.edges.any fun e =>
    decide (e.1 ∈ G.distinctVertices) && decide (e.2 ∈ G.distinctVertices) &&
      (sccRep H e.1 == r₁) && (sccRep H e.2 == r₂)

/-- First witness arc in `G.edges` from SCC representative `r₁` to `r₂`. -/
@[expose] def witnessEdge (G H : Cslib.Complexity.Graph) (r₁ r₂ : ℕ) : Option (ℕ × ℕ) :=
  G.edges.find? fun e =>
    decide (e.1 ∈ G.distinctVertices) && decide (e.2 ∈ G.distinctVertices) &&
      (sccRep H e.1 == r₁) && (sccRep H e.2 == r₂)

/-- One BFS step in the SCC quotient `Q(G, H)` avoiding representative `b`. -/
@[expose] def qStepAvoid (G H : Cslib.Complexity.Graph) (b : ℕ) (S : List ℕ) : List ℕ :=
  (qReps H).filter fun y =>
    y != b && (decide (y ∈ S) || S.any fun x => qAdjBool G H x y)

/-- Vertices of `Q(G, H) \ {b}` reachable from `c` in at most `t` steps. -/
@[expose] def qLayerAvoid (G H : Cslib.Complexity.Graph) (b c t : ℕ) : List ℕ :=
  (qStepAvoid G H b)^[t] [c]

/-- Test whether `(a, b, c)` are pairwise distinct representatives witnessing a directed cycle
of length `≥ 3` in `Q(G, H)`. -/
@[expose] def hasLongCycleTriple (G H : Cslib.Complexity.Graph) (a b c : ℕ) : Bool :=
  a != b && b != c && a != c && qAdjBool G H a b && qAdjBool G H b c &&
    decide (a ∈ qLayerAvoid G H b c G.distinctVertices.length)

/-- Search for a triple `(a, b, c)` of SCC representatives witnessing a `≥ 3`-cycle in `Q(G, H)`. -/
@[expose] def findCycleTriple (G H : Cslib.Complexity.Graph) : Option (ℕ × ℕ × ℕ) :=
  let reps := qReps H
  let triples := reps.flatMap fun a => reps.flatMap fun b => reps.map fun c => (a, b, c)
  triples.find? fun t => hasLongCycleTriple G H t.1 t.2.1 t.2.2

/-- Shortest distance `d ≤ n` from `c` to `a` in `Q(G, H) \ {b}` (defaulting to `n`). -/
@[expose] def shortestDistAvoid (G H : Cslib.Complexity.Graph) (a b c : ℕ) : ℕ :=
  ((List.range (G.distinctVertices.length + 1)).find? fun t =>
    decide (a ∈ qLayerAvoid G H b c t)).getD G.distinctVertices.length

/-- One backtracking step along the BFS layers of `Q(G, H) \ {b}` from `a` back to `c`,
adding a witness arc of `G` at each step while keeping the edge list a sublist of `G.edges`. -/
@[expose] def backtrackStep (G H : Cslib.Complexity.Graph) (b c : ℕ)
    (st : (ℕ × ℕ) × List (ℕ × ℕ)) : (ℕ × ℕ) × List (ℕ × ℕ) :=
  if st.1.1 == 0 then st
  else
    let prevLayer := qLayerAvoid G H b c (st.1.1 - 1)
    let prev := (prevLayer.filter fun x => qAdjBool G H x st.1.2).headD c
    ((st.1.1 - 1, prev), addOptEdge G st.2 (witnessEdge G H prev st.1.2))

/-- Add witness arcs for the shortest simple directed cycle through `(a, b, c)` in `Q(G, H)`. -/
@[expose] def contractCycleFromTriple (G : Cslib.Complexity.Graph) (A : List (ℕ × ℕ)) (a b c : ℕ) :
    List (ℕ × ℕ) :=
  let H : Cslib.Complexity.Graph := ⟨G.vertices, A⟩
  let d := shortestDistAvoid G H a b c
  let acc₀ := addOptEdge G (addOptEdge G A (witnessEdge G H a b)) (witnessEdge G H b c)
  ((backtrackStep G H b c)^[d] ((d, a), acc₀)).2

/-- One iteration of 3-cycle contraction on edge list `A`. -/
@[expose] def contract3CycleStep (G : Cslib.Complexity.Graph) (A : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let H : Cslib.Complexity.Graph := ⟨G.vertices, A⟩
  (findCycleTriple G H).elim (G.edges.filter fun e => decide (e ∈ A))
    (fun t => contractCycleFromTriple G A t.1 t.2.1 t.2.2)

/-- Add one witness arc per directed arc of the quotient `Q(G, ⟨G.vertices, A⟩)`. -/
@[expose] def qFinishEdges (G : Cslib.Complexity.Graph) (A : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let H : Cslib.Complexity.Graph := ⟨G.vertices, A⟩
  let reps := qReps H
  let pairs := reps.flatMap fun r₁ => reps.map fun r₂ => (r₁, r₂)
  pairs.foldl (fun acc p =>
    if p.1 != p.2 then addOptEdge G acc (witnessEdge G H p.1 p.2) else acc)
    (G.edges.filter fun e => decide (e ∈ A))

/-- Polynomial-time `7/4`-approximation algorithm for minimum strongly connected spanning subgraph
via 3-cycle contraction. -/
@[expose] def contract3Cycles (G : Cslib.Complexity.Graph) : Cslib.Complexity.Graph :=
  let A₁ := (contract3CycleStep G)^[G.distinctVertices.length] []
  ⟨G.vertices, qFinishEdges G A₁⟩

/-- Find a cut vertex `c` of `U(⟨G.vertices, A⟩)` and an arc of `G` crossing the resulting
separation of `V \ {c}`. -/
@[expose] def findAugmentArc (G : Cslib.Complexity.Graph) (A : List (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  let H : Cslib.Complexity.Graph := ⟨G.vertices, A⟩
  let V := G.distinctVertices
  (V.find? fun c =>
    let rest := V.filter (· != c)
    !rest.isEmpty && rest.any fun y => !decide (y ∈ undirReachAvoid H c (rest.headD 0))).elim
    none
    (fun c =>
      let rest := V.filter (· != c)
      let reach := undirReachAvoid H c (rest.headD 0)
      G.edges.find? fun e =>
        decide (e.1 ∈ V) && decide (e.2 ∈ V) && (e.1 != c) && (e.2 != c) &&
          (decide (e.1 ∈ reach) != decide (e.2 ∈ reach)))

/-- One iteration of the polynomial-time biconnectivity augmentation loop. -/
@[expose] def augmentStepEdges (G : Cslib.Complexity.Graph) (A : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  addOptEdge G A (findAugmentArc G A)

/-- Polynomial-time implementation of the while loop of Algorithm 1 / Lemma 2.5. -/
@[expose] def augmentToSBSSGraph (G H₁ : Cslib.Complexity.Graph) : Cslib.Complexity.Graph :=
  let A₀ := G.edges.filter fun e => decide (e ∈ H₁.edges)
  ⟨G.vertices, (augmentStepEdges G)^[G.distinctVertices.length] A₀⟩

/-- Unconditional polynomial-time `11/4 < 17/6`-approximation algorithm for the minimum strongly
biconnected spanning directed subgraph problem (**Lemma 2.7**, `main.tex:290-299`). -/
@[expose] def approxSBSS17Over6 (G : Cslib.Complexity.Graph) : Cslib.Complexity.Graph :=
  augmentToSBSSGraph G (contract3Cycles G)

/-- `addOptEdge` with `none` keeps edges of `G` already present in `A`. -/
theorem addOptEdge_none (G : Cslib.Complexity.Graph) (A : List (ℕ × ℕ)) :
    addOptEdge G A none = G.edges.filter fun e => decide (e ∈ A) := rfl

/-- `addOptEdge` with `some e₀` keeps edges of `G` in `A` together with `e₀`. -/
theorem addOptEdge_some (G : Cslib.Complexity.Graph) (A : List (ℕ × ℕ)) (e₀ : ℕ × ℕ) :
    addOptEdge G A (some e₀) = G.edges.filter fun e => decide (e ∈ A) || e == e₀ := rfl

/-- Characterization of `sameSCCBool`. -/
theorem sameSCCBool_eq (H : Cslib.Complexity.Graph) (x y : ℕ) :
    sameSCCBool H x y = (decide (y ∈ dirReachFrom H x) && decide (x ∈ dirReachFrom H y)) := rfl

/-- Characterization of `sccRep`. -/
theorem sccRep_eq (H : Cslib.Complexity.Graph) (x : ℕ) :
    sccRep H x = (H.distinctVertices.filter fun y => sameSCCBool H x y).headD x := rfl

/-- Characterization of `qReps`. -/
theorem qReps_eq (H : Cslib.Complexity.Graph) :
    qReps H = H.distinctVertices.filter fun r => r == sccRep H r := rfl

/-- Characterization of `qAdjBool`. -/
theorem qAdjBool_eq (G H : Cslib.Complexity.Graph) (r₁ r₂ : ℕ) :
    qAdjBool G H r₁ r₂ = (r₁ != r₂ && G.edges.any fun e =>
      decide (e.1 ∈ G.distinctVertices) && decide (e.2 ∈ G.distinctVertices) &&
        (sccRep H e.1 == r₁) && (sccRep H e.2 == r₂)) := rfl

/-- Characterization of `witnessEdge`. -/
theorem witnessEdge_eq (G H : Cslib.Complexity.Graph) (r₁ r₂ : ℕ) :
    witnessEdge G H r₁ r₂ = G.edges.find? fun e =>
      decide (e.1 ∈ G.distinctVertices) && decide (e.2 ∈ G.distinctVertices) &&
        (sccRep H e.1 == r₁) && (sccRep H e.2 == r₂) := rfl

/-- Characterization of `qStepAvoid`. -/
theorem qStepAvoid_eq (G H : Cslib.Complexity.Graph) (b : ℕ) (S : List ℕ) :
    qStepAvoid G H b S = (qReps H).filter fun y =>
      y != b && (decide (y ∈ S) || S.any fun x => qAdjBool G H x y) := rfl

/-- Base case of `qLayerAvoid`. -/
theorem qLayerAvoid_zero (G H : Cslib.Complexity.Graph) (b c : ℕ) :
    qLayerAvoid G H b c 0 = [c] := rfl

/-- Step equation of `qLayerAvoid`. -/
theorem qLayerAvoid_succ (G H : Cslib.Complexity.Graph) (b c t : ℕ) :
    qLayerAvoid G H b c (t + 1) = qStepAvoid G H b (qLayerAvoid G H b c t) := by
  simpa [qLayerAvoid] using Function.iterate_succ_apply' (qStepAvoid G H b) t [c]

/-- Characterization of `hasLongCycleTriple`. -/
theorem hasLongCycleTriple_eq (G H : Cslib.Complexity.Graph) (a b c : ℕ) :
    hasLongCycleTriple G H a b c = (a != b && b != c && a != c && qAdjBool G H a b &&
      qAdjBool G H b c && decide (a ∈ qLayerAvoid G H b c G.distinctVertices.length)) := rfl

/-- Characterization of `shortestDistAvoid`. -/
theorem shortestDistAvoid_eq (G H : Cslib.Complexity.Graph) (a b c : ℕ) :
    shortestDistAvoid G H a b c = ((List.range (G.distinctVertices.length + 1)).find? fun t =>
      decide (a ∈ qLayerAvoid G H b c t)).getD G.distinctVertices.length := rfl

/-- Characterization of `backtrackStep`. -/
theorem backtrackStep_eq (G H : Cslib.Complexity.Graph) (b c : ℕ)
    (st : (ℕ × ℕ) × List (ℕ × ℕ)) :
    backtrackStep G H b c st =
      if st.1.1 == 0 then st
      else
        let prevLayer := qLayerAvoid G H b c (st.1.1 - 1)
        let prev := (prevLayer.filter fun x => qAdjBool G H x st.1.2).headD c
        ((st.1.1 - 1, prev), addOptEdge G st.2 (witnessEdge G H prev st.1.2)) := rfl

/-- Characterization of `contract3CycleStep`. -/
theorem contract3CycleStep_eq (G : Cslib.Complexity.Graph) (A : List (ℕ × ℕ)) :
    contract3CycleStep G A =
      (findCycleTriple G ⟨G.vertices, A⟩).elim (G.edges.filter fun e => decide (e ∈ A))
        (fun t => contractCycleFromTriple G A t.1 t.2.1 t.2.2) := rfl

/-- Characterization of `findAugmentArc`. -/
theorem findAugmentArc_eq (G : Cslib.Complexity.Graph) (A : List (ℕ × ℕ)) :
    findAugmentArc G A =
      let H : Cslib.Complexity.Graph := ⟨G.vertices, A⟩
      let V := G.distinctVertices
      (V.find? fun c =>
        let rest := V.filter (· != c)
        !rest.isEmpty && rest.any fun y => !decide (y ∈ undirReachAvoid H c (rest.headD 0))).elim
        none
        (fun c =>
          let rest := V.filter (· != c)
          let reach := undirReachAvoid H c (rest.headD 0)
          G.edges.find? fun e =>
            decide (e.1 ∈ V) && decide (e.2 ∈ V) && (e.1 != c) && (e.2 != c) &&
              (decide (e.1 ∈ reach) != decide (e.2 ∈ reach))) := rfl

/-- Characterization of `augmentStepEdges`. -/
theorem augmentStepEdges_eq (G : Cslib.Complexity.Graph) (A : List (ℕ × ℕ)) :
    augmentStepEdges G A = addOptEdge G A (findAugmentArc G A) := rfl

end AlgoDefs

/-! ### 2. Polynomial-Time Computability -/

section PolyTime

/-- `addOptEdge` always returns a sublist of `G.edges`. -/
theorem addOptEdge_sublist (G : Cslib.Complexity.Graph) (A : List (ℕ × ℕ))
    (opt : Option (ℕ × ℕ)) : (addOptEdge G A opt).Sublist G.edges := by
  cases opt <;> simp [addOptEdge, List.filter_sublist]

/-- `addOptEdge` is computable in polynomial time. -/
theorem computableInPolyTime_addOptEdge :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × Option (ℕ × ℕ) =>
        addOptEdge p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList (encPair encNat encNat)))
        (encOption (encPair encNat encNat)))
      (encList (encPair encNat encNat)) := by
  unfold addOptEdge
  refine ComputableInPolyTime.optionElimWithInput (by fun_prop) ?_ ?_
  · refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
    exact ComputableInPolyTime.decide_mem (by fun_prop) (by fun_prop)
  · refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
    exact ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.decide_mem (by fun_prop) (by fun_prop))
      (by fun_prop)

/-- `sameSCCBool` is computable in polynomial time. -/
theorem computableInPolyTime_sameSCCBool :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => sameSCCBool p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encNat) encNat) encBool := by
  unfold sameSCCBool
  let encIn := encPair (encPair encGraph encNat) encNat
  have h1 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => decide (p.2 ∈ dirReachFrom p.1.1 p.1.2))
      encIn encBool :=
    ComputableInPolyTime.decide_mem
      (computableInPolyTime_dirReachFrom.comp (by fun_prop)) (by fun_prop)
  have h2 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => decide (p.1.2 ∈ dirReachFrom p.1.1 p.2))
      encIn encBool :=
    ComputableInPolyTime.decide_mem
      (computableInPolyTime_dirReachFrom.comp
        (by fun_prop : ComputableInPolyTime
          (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => (p.1.1, p.2))
          encIn (encPair encGraph encNat)))
      (by fun_prop)
  exact ComputableInPolyTime.bool_and' h1 h2

/-- `sccRep` is computable in polynomial time. -/
theorem computableInPolyTime_sccRep :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => sccRep p.1 p.2)
      (encPair encGraph encNat) encNat := by
  unfold sccRep
  refine ComputableInPolyTime.listHeadDWithInput ?_ (by fun_prop)
  refine ComputableInPolyTime.filterWithInput
    (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp (by fun_prop)) ?_
  exact computableInPolyTime_sameSCCBool

/-- `qReps` is computable in polynomial time. -/
theorem computableInPolyTime_qReps :
    ComputableInPolyTime qReps encGraph (encList encNat) := by
  unfold qReps
  refine ComputableInPolyTime.filterWithInput
    Cslib.Complexity.Graph.computableInPolyTime_distinctVertices ?_
  exact ComputableInPolyTime.beq (by fun_prop) computableInPolyTime_sccRep

/-- `qAdjBool` is computable in polynomial time. -/
theorem computableInPolyTime_qAdjBool :
    ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ =>
        qAdjBool p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGraph encGraph) encNat) encNat) encBool := by
  unfold qAdjBool
  let encIn := encPair (encPair (encPair encGraph encGraph) encNat) encNat
  let encQ := encPair encIn (encPair encNat encNat)
  have hne : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ => p.1.2 != p.2)
      encIn encBool :=
    ComputableInPolyTime.bne (by fun_prop) (by fun_prop)
  have hany : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ =>
        p.1.1.1.edges.any fun e =>
          decide (e.1 ∈ p.1.1.1.distinctVertices) && decide (e.2 ∈ p.1.1.1.distinctVertices) &&
            (sccRep p.1.1.2 e.1 == p.1.2) && (sccRep p.1.1.2 e.2 == p.2))
      encIn encBool := by
    refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_
    have hV : ComputableInPolyTime
        (fun q : (((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ) × (ℕ × ℕ) =>
          q.1.1.1.1.distinctVertices) encQ (encList encNat) :=
      Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp (by fun_prop)
    have hm1 : ComputableInPolyTime
        (fun q : (((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ) × (ℕ × ℕ) =>
          decide (q.2.1 ∈ q.1.1.1.1.distinctVertices)) encQ encBool :=
      ComputableInPolyTime.decide_mem hV (by fun_prop)
    have hm2 : ComputableInPolyTime
        (fun q : (((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ) × (ℕ × ℕ) =>
          decide (q.2.2 ∈ q.1.1.1.1.distinctVertices)) encQ encBool :=
      ComputableInPolyTime.decide_mem hV (by fun_prop)
    have hr1 : ComputableInPolyTime
        (fun q : (((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ) × (ℕ × ℕ) =>
          sccRep q.1.1.1.2 q.2.1 == q.1.1.2) encQ encBool :=
      ComputableInPolyTime.beq
        (computableInPolyTime_sccRep.comp
          (by fun_prop : ComputableInPolyTime
            (fun q : (((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ) × (ℕ × ℕ) =>
              (q.1.1.1.2, q.2.1)) encQ (encPair encGraph encNat)))
        (by fun_prop)
    have hr2 : ComputableInPolyTime
        (fun q : (((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ) × (ℕ × ℕ) =>
          sccRep q.1.1.1.2 q.2.2 == q.1.2) encQ encBool :=
      ComputableInPolyTime.beq
        (computableInPolyTime_sccRep.comp
          (by fun_prop : ComputableInPolyTime
            (fun q : (((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ) × (ℕ × ℕ) =>
              (q.1.1.1.2, q.2.2)) encQ (encPair encGraph encNat)))
        (by fun_prop)
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hm1 hm2) hr1) hr2
  exact ComputableInPolyTime.bool_and' hne hany

/-- `witnessEdge` is computable in polynomial time. -/
theorem computableInPolyTime_witnessEdge :
    ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ =>
        witnessEdge p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGraph encGraph) encNat) encNat)
      (encOption (encPair encNat encNat)) := by
  unfold witnessEdge
  let encIn := encPair (encPair (encPair encGraph encGraph) encNat) encNat
  let encQ := encPair encIn (encPair encNat encNat)
  refine ComputableInPolyTime.findWithInput (by fun_prop) ?_
  have hV : ComputableInPolyTime
      (fun q : (((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ) × (ℕ × ℕ) =>
        q.1.1.1.1.distinctVertices) encQ (encList encNat) :=
    Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp (by fun_prop)
  have hm1 : ComputableInPolyTime
      (fun q : (((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ) × (ℕ × ℕ) =>
        decide (q.2.1 ∈ q.1.1.1.1.distinctVertices)) encQ encBool :=
    ComputableInPolyTime.decide_mem hV (by fun_prop)
  have hm2 : ComputableInPolyTime
      (fun q : (((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ) × (ℕ × ℕ) =>
        decide (q.2.2 ∈ q.1.1.1.1.distinctVertices)) encQ encBool :=
    ComputableInPolyTime.decide_mem hV (by fun_prop)
  have hr1 : ComputableInPolyTime
      (fun q : (((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ) × (ℕ × ℕ) =>
        sccRep q.1.1.1.2 q.2.1 == q.1.1.2) encQ encBool :=
    ComputableInPolyTime.beq
      (computableInPolyTime_sccRep.comp
        (by fun_prop : ComputableInPolyTime
          (fun q : (((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ) × (ℕ × ℕ) =>
            (q.1.1.1.2, q.2.1)) encQ (encPair encGraph encNat)))
      (by fun_prop)
  have hr2 : ComputableInPolyTime
      (fun q : (((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ) × (ℕ × ℕ) =>
        sccRep q.1.1.1.2 q.2.2 == q.1.2) encQ encBool :=
    ComputableInPolyTime.beq
      (computableInPolyTime_sccRep.comp
        (by fun_prop : ComputableInPolyTime
          (fun q : (((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ) × (ℕ × ℕ) =>
            (q.1.1.1.2, q.2.2)) encQ (encPair encGraph encNat)))
      (by fun_prop)
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hm1 hm2) hr1) hr2

/-- `qStepAvoid` is computable in polynomial time. -/
theorem computableInPolyTime_qStepAvoid :
    ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × List ℕ =>
        qStepAvoid p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGraph encGraph) encNat) (encList encNat))
      (encList encNat) := by
  unfold qStepAvoid
  let encIn := encPair (encPair (encPair encGraph encGraph) encNat) (encList encNat)
  let encQ := encPair encIn encNat
  refine ComputableInPolyTime.filterWithInput (computableInPolyTime_qReps.comp (by fun_prop)) ?_
  have hne : ComputableInPolyTime
      (fun q : (((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × List ℕ) × ℕ =>
        q.2 != q.1.1.2) encQ encBool :=
    ComputableInPolyTime.bne (by fun_prop) (by fun_prop)
  have hmem : ComputableInPolyTime
      (fun q : (((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × List ℕ) × ℕ =>
        decide (q.2 ∈ q.1.2)) encQ encBool :=
    ComputableInPolyTime.decide_mem (by fun_prop) (by fun_prop)
  have hany : ComputableInPolyTime
      (fun q : (((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × List ℕ) × ℕ =>
        q.1.2.any fun x => qAdjBool q.1.1.1.1 q.1.1.1.2 x q.2) encQ encBool := by
    refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_
    exact computableInPolyTime_qAdjBool.comp
      (by fun_prop : ComputableInPolyTime
        (fun r : ((((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × List ℕ) × ℕ) × ℕ =>
          ((r.1.1.1.1, r.2), r.1.2))
        (encPair encQ encNat) (encPair (encPair (encPair encGraph encGraph) encNat) encNat))
  exact ComputableInPolyTime.bool_and' hne (ComputableInPolyTime.bool_or' hmem hany)

/-- `qLayerAvoid` is computable in polynomial time (with unary step count `t`). -/
theorem computableInPolyTime_qLayerAvoid :
    ComputableInPolyTime
      (fun p : (((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ =>
        qLayerAvoid p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encGraph encGraph) encNat) encNat) encUnary)
      (encList encNat) := by
  unfold qLayerAvoid
  let encIn := encPair (encPair (encPair (encPair encGraph encGraph) encNat) encNat) encUnary
  have hinit : ComputableInPolyTime
      (fun p : (((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ => [p.1.2])
      encIn (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp
      ((by fun_prop : ComputableInPolyTime
        (fun p : (((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ => p.1.2)
        encIn encNat).prod (ComputableInPolyTime.const []))
  have hstep : ComputableInPolyTime
      (fun q : ((((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ) × List ℕ =>
        qStepAvoid q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.2)
      (encPair encIn (encList encNat)) (encList encNat) :=
    computableInPolyTime_qStepAvoid.comp
      (by fun_prop : ComputableInPolyTime
        (fun q : ((((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ) × List ℕ =>
          (q.1.1.1, q.2))
        (encPair encIn (encList encNat))
        (encPair (encPair (encPair encGraph encGraph) encNat) (encList encNat)))
  have hgrowth : ComputableInPolyTime
      (fun p : (((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ =>
        (encList encNat (qReps p.1.1.1.2)).length)
      encIn encUnary :=
    (ComputableInPolyTime.encoding_length (encList encNat)).comp
      (computableInPolyTime_qReps.comp (by fun_prop))
  refine ComputableInPolyTime.iterateWithInput_of_bounded_growth (by fun_prop) hinit hstep
    ⟨hgrowth.polyBounded, fun p S => ?_⟩
  have hsub : (qStepAvoid p.1.1.1.1 p.1.1.1.2 p.1.1.2 S).Sublist (qReps p.1.1.1.2) :=
    List.filter_sublist
  exact (length_encList_sublist encNat hsub).trans (Nat.le_add_left _ _)

/-- `hasLongCycleTriple` is computable in polynomial time. -/
theorem computableInPolyTime_hasLongCycleTriple :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × Cslib.Complexity.Graph) × (ℕ × ℕ × ℕ) =>
        hasLongCycleTriple p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encPair encGraph encGraph) (encPair encNat (encPair encNat encNat)))
      encBool := by
  unfold hasLongCycleTriple
  let encIn := encPair (encPair encGraph encGraph) (encPair encNat (encPair encNat encNat))
  have hab : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × Cslib.Complexity.Graph) × (ℕ × ℕ × ℕ) =>
        p.2.1 != p.2.2.1) encIn encBool :=
    ComputableInPolyTime.bne (by fun_prop) (by fun_prop)
  have hbc : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × Cslib.Complexity.Graph) × (ℕ × ℕ × ℕ) =>
        p.2.2.1 != p.2.2.2) encIn encBool :=
    ComputableInPolyTime.bne (by fun_prop) (by fun_prop)
  have hac : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × Cslib.Complexity.Graph) × (ℕ × ℕ × ℕ) =>
        p.2.1 != p.2.2.2) encIn encBool :=
    ComputableInPolyTime.bne (by fun_prop) (by fun_prop)
  have hqab : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × Cslib.Complexity.Graph) × (ℕ × ℕ × ℕ) =>
        qAdjBool p.1.1 p.1.2 p.2.1 p.2.2.1) encIn encBool :=
    computableInPolyTime_qAdjBool.comp
      (by fun_prop : ComputableInPolyTime
        (fun p : (Cslib.Complexity.Graph × Cslib.Complexity.Graph) × (ℕ × ℕ × ℕ) =>
          ((p.1, p.2.1), p.2.2.1))
        encIn (encPair (encPair (encPair encGraph encGraph) encNat) encNat))
  have hqbc : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × Cslib.Complexity.Graph) × (ℕ × ℕ × ℕ) =>
        qAdjBool p.1.1 p.1.2 p.2.2.1 p.2.2.2) encIn encBool :=
    computableInPolyTime_qAdjBool.comp
      (by fun_prop : ComputableInPolyTime
        (fun p : (Cslib.Complexity.Graph × Cslib.Complexity.Graph) × (ℕ × ℕ × ℕ) =>
          ((p.1, p.2.2.1), p.2.2.2))
        encIn (encPair (encPair (encPair encGraph encGraph) encNat) encNat))
  have hlen : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × Cslib.Complexity.Graph) × (ℕ × ℕ × ℕ) =>
        p.1.1.distinctVertices.length) encIn encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp (by fun_prop))
  have hlay : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × Cslib.Complexity.Graph) × (ℕ × ℕ × ℕ) =>
        qLayerAvoid p.1.1 p.1.2 p.2.2.1 p.2.2.2 p.1.1.distinctVertices.length)
      encIn (encList encNat) :=
    computableInPolyTime_qLayerAvoid.comp
      ((by fun_prop : ComputableInPolyTime
        (fun p : (Cslib.Complexity.Graph × Cslib.Complexity.Graph) × (ℕ × ℕ × ℕ) =>
          ((p.1, p.2.2.1), p.2.2.2))
        encIn (encPair (encPair (encPair encGraph encGraph) encNat) encNat)).prod hlen)
  have hmem : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × Cslib.Complexity.Graph) × (ℕ × ℕ × ℕ) =>
        decide (p.2.1 ∈ qLayerAvoid p.1.1 p.1.2 p.2.2.1 p.2.2.2 p.1.1.distinctVertices.length))
      encIn encBool :=
    ComputableInPolyTime.decide_mem hlay (by fun_prop)
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and' hab hbc) hac) hqab) hqbc) hmem

/-- `findCycleTriple` is computable in polynomial time. -/
theorem computableInPolyTime_findCycleTriple :
    ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × Cslib.Complexity.Graph => findCycleTriple p.1 p.2)
      (encPair encGraph encGraph) (encOption (encPair encNat (encPair encNat encNat))) := by
  unfold findCycleTriple
  have hreps : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × Cslib.Complexity.Graph => qReps p.2)
      (encPair encGraph encGraph) (encList encNat) :=
    computableInPolyTime_qReps.comp (by fun_prop)
  have htriples : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × Cslib.Complexity.Graph =>
        (qReps p.2).flatMap fun a =>
          (qReps p.2).flatMap fun b =>
            (qReps p.2).map fun c => (a, b, c))
      (encPair encGraph encGraph) (encList (encPair encNat (encPair encNat encNat))) := by
    refine ComputableInPolyTime.flatMapWithInput hreps ?_
    refine ComputableInPolyTime.flatMapWithInput (hreps.comp (by fun_prop)) ?_
    have hf : ComputableInPolyTime
        (fun q : (((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ) × ℕ =>
          (q.1.1.2, q.1.2, q.2))
        (encPair (encPair (encPair (encPair encGraph encGraph) encNat) encNat) encNat)
        (encPair encNat (encPair encNat encNat)) := by fun_prop
    exact ComputableInPolyTime.mapWith hf ComputableInPolyTime.id' (hreps.comp (by fun_prop))
  exact ComputableInPolyTime.findWithInput htriples computableInPolyTime_hasLongCycleTriple

/-- `shortestDistAvoid` is computable in polynomial time (returning a unary natural number). -/
theorem computableInPolyTime_shortestDistAvoid :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × Cslib.Complexity.Graph) × (ℕ × ℕ × ℕ) =>
        shortestDistAvoid p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encPair encGraph encGraph) (encPair encNat (encPair encNat encNat)))
      encUnary := by
  unfold shortestDistAvoid
  let encIn := encPair (encPair encGraph encGraph) (encPair encNat (encPair encNat encNat))
  let encQ := encPair encIn encUnary
  have hlen : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × Cslib.Complexity.Graph) × (ℕ × ℕ × ℕ) =>
        p.1.1.distinctVertices.length) encIn encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp (by fun_prop))
  have hrange : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × Cslib.Complexity.Graph) × (ℕ × ℕ × ℕ) =>
        List.range (p.1.1.distinctVertices.length + 1)) encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_add' hlen (ComputableInPolyTime.const 1))
  have hfind : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × Cslib.Complexity.Graph) × (ℕ × ℕ × ℕ) =>
        (List.range (p.1.1.distinctVertices.length + 1)).find? fun t =>
          decide (p.2.1 ∈ qLayerAvoid p.1.1 p.1.2 p.2.2.1 p.2.2.2 t))
      encIn (encOption encUnary) := by
    refine ComputableInPolyTime.findWithInput hrange ?_
    have hlay : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × (ℕ × ℕ × ℕ)) × ℕ =>
          qLayerAvoid q.1.1.1 q.1.1.2 q.1.2.2.1 q.1.2.2.2 q.2) encQ (encList encNat) :=
      computableInPolyTime_qLayerAvoid.comp
        (by fun_prop : ComputableInPolyTime
          (fun q : ((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × (ℕ × ℕ × ℕ)) × ℕ =>
            (((q.1.1, q.1.2.2.1), q.1.2.2.2), q.2))
          encQ (encPair (encPair (encPair (encPair encGraph encGraph) encNat) encNat) encUnary))
    exact ComputableInPolyTime.decide_mem hlay (by fun_prop)
  exact ComputableInPolyTime.optionGetDWithInput hfind hlen

/-- `backtrackStep` is computable in polynomial time. -/
theorem computableInPolyTime_backtrackStep :
    ComputableInPolyTime
      (fun p : (((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ) ×
          ((ℕ × ℕ) × List (ℕ × ℕ)) =>
        backtrackStep p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encGraph encGraph) encNat) encNat)
        (encPair (encPair encUnary encNat) (encList (encPair encNat encNat))))
      (encPair (encPair encUnary encNat) (encList (encPair encNat encNat))) := by
  unfold backtrackStep
  let encIn := encPair (encPair (encPair (encPair encGraph encGraph) encNat) encNat)
    (encPair (encPair encUnary encNat) (encList (encPair encNat encNat)))
  have hcnt : ComputableInPolyTime
      (fun p : (((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ) ×
          ((ℕ × ℕ) × List (ℕ × ℕ)) => p.2.1.1) encIn encUnary := by fun_prop
  have hzero : ComputableInPolyTime
      (fun p : (((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ) ×
          ((ℕ × ℕ) × List (ℕ × ℕ)) => p.2.1.1 == 0) encIn encBool :=
    ComputableInPolyTime.unary_beq hcnt (ComputableInPolyTime.const 0)
  have hrem1 : ComputableInPolyTime
      (fun p : (((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ) ×
          ((ℕ × ℕ) × List (ℕ × ℕ)) => p.2.1.1 - 1) encIn encUnary :=
    ComputableInPolyTime.unary_sub' hcnt (ComputableInPolyTime.const 1)
  have hlayer : ComputableInPolyTime
      (fun p : (((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ) ×
          ((ℕ × ℕ) × List (ℕ × ℕ)) =>
        qLayerAvoid p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 (p.2.1.1 - 1)) encIn (encList encNat) :=
    computableInPolyTime_qLayerAvoid.comp
      ((by fun_prop : ComputableInPolyTime
        (fun p : (((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ) ×
            ((ℕ × ℕ) × List (ℕ × ℕ)) => p.1)
        encIn (encPair (encPair (encPair encGraph encGraph) encNat) encNat)).prod hrem1)
  have hfilt : ComputableInPolyTime
      (fun p : (((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ) ×
          ((ℕ × ℕ) × List (ℕ × ℕ)) =>
        (qLayerAvoid p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 (p.2.1.1 - 1)).filter fun x =>
          qAdjBool p.1.1.1.1 p.1.1.1.2 x p.2.1.2) encIn (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hlayer ?_
    exact computableInPolyTime_qAdjBool.comp
      (by fun_prop : ComputableInPolyTime
        (fun q : ((((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ) ×
            ((ℕ × ℕ) × List (ℕ × ℕ))) × ℕ => ((q.1.1.1.1, q.2), q.1.2.1.2))
        (encPair encIn encNat) (encPair (encPair (encPair encGraph encGraph) encNat) encNat))
  have hprev : ComputableInPolyTime
      (fun p : (((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ) ×
          ((ℕ × ℕ) × List (ℕ × ℕ)) =>
        ((qLayerAvoid p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 (p.2.1.1 - 1)).filter fun x =>
          qAdjBool p.1.1.1.1 p.1.1.1.2 x p.2.1.2).headD p.1.2) encIn encNat :=
    ComputableInPolyTime.listHeadDWithInput hfilt (by fun_prop)
  have hwit : ComputableInPolyTime
      (fun p : (((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ) ×
          ((ℕ × ℕ) × List (ℕ × ℕ)) =>
        witnessEdge p.1.1.1.1 p.1.1.1.2
          (((qLayerAvoid p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 (p.2.1.1 - 1)).filter fun x =>
            qAdjBool p.1.1.1.1 p.1.1.1.2 x p.2.1.2).headD p.1.2)
          p.2.1.2) encIn (encOption (encPair encNat encNat)) :=
    computableInPolyTime_witnessEdge.comp
      (((by fun_prop : ComputableInPolyTime
        (fun p : (((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ) ×
            ((ℕ × ℕ) × List (ℕ × ℕ)) => p.1.1.1)
        encIn (encPair encGraph encGraph)).prod hprev).prod (by fun_prop))
  have hacc : ComputableInPolyTime
      (fun p : (((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ) ×
          ((ℕ × ℕ) × List (ℕ × ℕ)) =>
        addOptEdge p.1.1.1.1 p.2.2
          (witnessEdge p.1.1.1.1 p.1.1.1.2
            (((qLayerAvoid p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 (p.2.1.1 - 1)).filter fun x =>
              qAdjBool p.1.1.1.1 p.1.1.1.2 x p.2.1.2).headD p.1.2)
            p.2.1.2)) encIn (encList (encPair encNat encNat)) :=
    computableInPolyTime_addOptEdge.comp
      ((by fun_prop : ComputableInPolyTime
        (fun p : (((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × ℕ) × ℕ) ×
            ((ℕ × ℕ) × List (ℕ × ℕ)) => (p.1.1.1.1, p.2.2))
        encIn (encPair encGraph (encList (encPair encNat encNat)))).prod hwit)
  exact ComputableInPolyTime.ite' hzero (by fun_prop) ((hrem1.prod hprev).prod hacc)

/-- Every vertex in `qLayerAvoid G H b c t` is `c` or a quotient representative in `qReps H`. -/
theorem mem_qLayerAvoid_or (G H : Cslib.Complexity.Graph) (b c : ℕ) :
    ∀ t x, x ∈ qLayerAvoid G H b c t → x = c ∨ x ∈ qReps H
  | 0, x, hx => by
    simp only [qLayerAvoid, Function.iterate_zero_apply, List.mem_singleton] at hx
    exact Or.inl hx
  | t + 1, x, hx => by
    simp only [qLayerAvoid, Function.iterate_succ_apply', qStepAvoid, List.mem_filter] at hx
    exact Or.inr hx.1

/-- `contractCycleFromTriple` is computable in polynomial time. -/
theorem computableInPolyTime_contractCycleFromTriple :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        contractCycleFromTriple p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encPair encGraph (encList (encPair encNat encNat)))
        (encPair encNat (encPair encNat encNat)))
      (encList (encPair encNat encNat)) := by
  unfold contractCycleFromTriple
  let encIn := encPair (encPair encGraph (encList (encPair encNat encNat)))
    (encPair encNat (encPair encNat encNat))
  let encSt := encPair (encPair encUnary encNat) (encList (encPair encNat encNat))
  let encPar := encPair (encPair (encPair encGraph encGraph) encNat) encNat
  have hG : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × (ℕ × ℕ × ℕ) => p.1.1)
      encIn encGraph := by fun_prop
  have hA : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × (ℕ × ℕ × ℕ) => p.1.2)
      encIn (encList (encPair encNat encNat)) := by fun_prop
  have ha : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × (ℕ × ℕ × ℕ) => p.2.1)
      encIn encNat := by fun_prop
  have hb : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × (ℕ × ℕ × ℕ) => p.2.2.1)
      encIn encNat := by fun_prop
  have hc : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × (ℕ × ℕ × ℕ) => p.2.2.2)
      encIn encNat := by fun_prop
  have hH : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        ({ vertices := p.1.1.vertices, edges := p.1.2 } : Cslib.Complexity.Graph))
      encIn encGraph :=
    encGraph_mk_polyTime (by fun_prop) hA
  have hGH : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        (p.1.1, ({ vertices := p.1.1.vertices, edges := p.1.2 } : Cslib.Complexity.Graph)))
      encIn (encPair encGraph encGraph) :=
    hG.prod hH
  have hpar : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        (((p.1.1, ({ vertices := p.1.1.vertices, edges := p.1.2 } : Cslib.Complexity.Graph)),
          p.2.2.1), p.2.2.2)) encIn encPar :=
    (hGH.prod hb).prod hc
  have hd : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        shortestDistAvoid p.1.1 ⟨p.1.1.vertices, p.1.2⟩ p.2.1 p.2.2.1 p.2.2.2)
      encIn encUnary :=
    computableInPolyTime_shortestDistAvoid.comp (hGH.prod (by fun_prop))
  have hwab := computableInPolyTime_witnessEdge.comp ((hGH.prod ha).prod hb)
  have hwbc := computableInPolyTime_witnessEdge.comp ((hGH.prod hb).prod hc)
  have hacc1 := computableInPolyTime_addOptEdge.comp ((hG.prod hA).prod hwab)
  have hacc0 := computableInPolyTime_addOptEdge.comp ((hG.prod hacc1).prod hwbc)
  have hinit : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        ((shortestDistAvoid p.1.1 ⟨p.1.1.vertices, p.1.2⟩ p.2.1 p.2.2.1 p.2.2.2, p.2.1),
          addOptEdge p.1.1 (addOptEdge p.1.1 p.1.2
            (witnessEdge p.1.1 ⟨p.1.1.vertices, p.1.2⟩ p.2.1 p.2.2.1))
            (witnessEdge p.1.1 ⟨p.1.1.vertices, p.1.2⟩ p.2.2.1 p.2.2.2)))
      encIn encSt :=
    (hd.prod ha).prod hacc0
  let B : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × (ℕ × ℕ × ℕ) → ℕ := fun p =>
    4 * (p.1.1.distinctVertices.length + 1) +
      2 * ((encNat p.2.1).length + (encNat p.2.2.2).length +
        (encList encNat p.1.1.distinctVertices).length) +
      (encList (encPair encNat encNat) p.1.1.edges).length + 4
  have hB_poly : PolyBounded (fun p => (encIn p).length) B := by
    have h1 : ComputableInPolyTime
        (fun p : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
          p.1.1.distinctVertices.length) encIn encUnary :=
      (ComputableInPolyTime.length_list encNat).comp
        (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp (by fun_prop))
    have h2 : ComputableInPolyTime
        (fun p : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
          (encNat p.2.1).length) encIn encUnary :=
      (ComputableInPolyTime.encoding_length encNat).comp (by fun_prop)
    have h3 : ComputableInPolyTime
        (fun p : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
          (encNat p.2.2.2).length) encIn encUnary :=
      (ComputableInPolyTime.encoding_length encNat).comp (by fun_prop)
    have h4 : ComputableInPolyTime
        (fun p : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
          (encList encNat p.1.1.distinctVertices).length) encIn encUnary :=
      (ComputableInPolyTime.encoding_length (encList encNat)).comp
        (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp (by fun_prop))
    have h5 : ComputableInPolyTime
        (fun p : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
          (encList (encPair encNat encNat) p.1.1.edges).length) encIn encUnary :=
      (ComputableInPolyTime.encoding_length (encList (encPair encNat encNat))).comp (by fun_prop)
    have hB_pt : ComputableInPolyTime B encIn encUnary := by
      unfold B
      have ha := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4)
        (ComputableInPolyTime.unary_add' h1 (ComputableInPolyTime.const 1))
      have hb := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' h2 h3) h4)
      exact ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' ha hb) h5)
        (ComputableInPolyTime.const 4)
    exact hB_pt.polyBounded
  have hiter := ComputableInPolyTime.iterateWith (encIn := encIn) (encState := encSt)
    (encPar := encPar) (step := fun par st => backtrackStep par.1.1.1 par.1.1.2 par.1.2 par.2 st)
    hpar hd hinit computableInPolyTime_backtrackStep hB_poly (by
      intro p i _
      let G := p.1.1
      let A := p.1.2
      let a := p.2.1
      let b := p.2.2.1
      let c := p.2.2.2
      let H : Cslib.Complexity.Graph := ⟨G.vertices, A⟩
      let d := shortestDistAvoid G H a b c
      let acc₀ := addOptEdge G (addOptEdge G A (witnessEdge G H a b)) (witnessEdge G H b c)
      have hd_le : d ≤ G.distinctVertices.length := by
        unfold d shortestDistAvoid
        cases hf : (List.range (G.distinctVertices.length + 1)).find?
            (fun t => decide (a ∈ qLayerAvoid G H b c t)) with
        | none => simp
        | some t =>
          have ht := List.mem_of_find?_eq_some hf
          rw [List.mem_range] at ht
          simp; omega
      have hinv : ∀ k,
          let st := (backtrackStep G H b c)^[k] ((d, a), acc₀)
          st.1.1 ≤ G.distinctVertices.length ∧
            (st.1.2 = a ∨ st.1.2 = c ∨ st.1.2 ∈ G.distinctVertices) ∧
            st.2.Sublist G.edges := by
        intro k
        induction k with
        | zero => exact ⟨hd_le, Or.inl rfl, addOptEdge_sublist _ _ _⟩
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          set st := (backtrackStep G H b c)^[k] ((d, a), acc₀)
          unfold backtrackStep
          split_ifs with h0
          · exact ih
          · dsimp only
            refine ⟨by omega, ?_, addOptEdge_sublist _ _ _⟩
            set fl := (qLayerAvoid G H b c (st.1.1 - 1)).filter fun x => qAdjBool G H x st.1.2
            cases hfl : fl with
            | nil => exact Or.inr (Or.inl rfl)
            | cons x xs =>
              have hx_mem : x ∈ fl := by rw [hfl]; simp
              have hx_lay : x ∈ qLayerAvoid G H b c (st.1.1 - 1) := (List.mem_filter.mp hx_mem).1
              rcases mem_qLayerAvoid_or G H b c (st.1.1 - 1) x hx_lay with rfl | hrep
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (List.mem_filter.mp hrep).1)
      obtain ⟨hrem, hcur, hsub⟩ := hinv i
      set st := (backtrackStep G H b c)^[i] ((d, a), acc₀)
      have hcur_len : (encNat st.1.2).length ≤
          (encNat a).length + (encNat c).length + (encList encNat G.distinctVertices).length := by
        rcases hcur with h | h | hmem
        · rw [h]; omega
        · rw [h]; omega
        · have := SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
            G.distinctVertices st.1.2 hmem
          omega
      have hacc_len : (encList (encPair encNat encNat) st.2).length ≤
          (encList (encPair encNat encNat) G.edges).length :=
        length_encList_sublist (encPair encNat encNat) hsub
      simp only [encSt, length_encPair, encUnary_apply, List.length_replicate]
      dsimp only [B, G, a, c] at hrem hcur_len hacc_len ⊢
      omega)
  exact (ComputableInPolyTime.snd (encPair encUnary encNat)
    (encList (encPair encNat encNat))).comp hiter

private theorem computableInPolyTime_mkSubGraph :
    ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List (ℕ × ℕ) =>
        ({ vertices := p.1.vertices, edges := p.2 } : Cslib.Complexity.Graph))
      (encPair encGraph (encList (encPair encNat encNat))) encGraph :=
  encGraph_mk_polyTime (by fun_prop) (by fun_prop)

/-- `contract3CycleStep` is computable in polynomial time. -/
theorem computableInPolyTime_contract3CycleStep :
    ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List (ℕ × ℕ) => contract3CycleStep p.1 p.2)
      (encPair encGraph (encList (encPair encNat encNat)))
      (encList (encPair encNat encNat)) := by
  have hfn : (fun p : Cslib.Complexity.Graph × List (ℕ × ℕ) => contract3CycleStep p.1 p.2) =
      fun p => (findCycleTriple p.1 ⟨p.1.vertices, p.2⟩).elim
        (p.1.edges.filter fun e => decide (e ∈ p.2))
        (fun t => contractCycleFromTriple p.1 p.2 t.1 t.2.1 t.2.2) :=
    funext fun p => by rw [contract3CycleStep]
  rw [hfn]
  let encIn := encPair encGraph (encList (encPair encNat encNat))
  have hG : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List (ℕ × ℕ) => p.1) encIn encGraph := by fun_prop
  have hfind : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List (ℕ × ℕ) =>
        findCycleTriple p.1 ⟨p.1.vertices, p.2⟩)
      encIn (encOption (encPair encNat (encPair encNat encNat))) := by
    simpa only [Function.comp_def] using
      computableInPolyTime_findCycleTriple.comp (hG.prod computableInPolyTime_mkSubGraph)
  refine ComputableInPolyTime.optionElimWithInput hfind ?_ ?_
  · refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
    exact ComputableInPolyTime.decide_mem (by fun_prop) (by fun_prop)
  · exact computableInPolyTime_contractCycleFromTriple

/-- `qFinishEdges` is computable in polynomial time. -/
theorem computableInPolyTime_qFinishEdges :
    ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List (ℕ × ℕ) => qFinishEdges p.1 p.2)
      (encPair encGraph (encList (encPair encNat encNat)))
      (encList (encPair encNat encNat)) := by
  have hfn : (fun p : Cslib.Complexity.Graph × List (ℕ × ℕ) => qFinishEdges p.1 p.2) =
      fun p =>
        ((qReps ⟨p.1.vertices, p.2⟩).flatMap fun r₁ =>
          (qReps ⟨p.1.vertices, p.2⟩).map fun r₂ => (r₁, r₂)).foldl
          (fun acc q =>
            if q.1 != q.2 then
              addOptEdge p.1 acc (witnessEdge p.1 ⟨p.1.vertices, p.2⟩ q.1 q.2)
            else acc)
          (p.1.edges.filter fun e => decide (e ∈ p.2)) :=
    funext fun p => by rw [qFinishEdges]
  rw [hfn]
  let encIn := encPair encGraph (encList (encPair encNat encNat))
  let encE := encPair encNat encNat
  let encL := encList encE
  have hG : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List (ℕ × ℕ) => p.1) encIn encGraph := by fun_prop
  have hH := computableInPolyTime_mkSubGraph
  have hreps : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List (ℕ × ℕ) => qReps ⟨p.1.vertices, p.2⟩)
      encIn (encList encNat) := by
    simpa only [Function.comp_def] using computableInPolyTime_qReps.comp hH
  have hpairs : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List (ℕ × ℕ) =>
        (qReps ⟨p.1.vertices, p.2⟩).flatMap fun r₁ =>
          (qReps ⟨p.1.vertices, p.2⟩).map fun r₂ => (r₁, r₂))
      encIn (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hreps ?_
    have hf : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × List (ℕ × ℕ)) × ℕ) × ℕ => (q.1.2, q.2))
        (encPair (encPair encIn encNat) encNat) (encPair encNat encNat) := by fun_prop
    exact ComputableInPolyTime.mapWith hf ComputableInPolyTime.id'
      (by simpa only [Function.comp_def] using hreps.comp (by fun_prop))
  have hinit : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List (ℕ × ℕ) =>
        p.1.edges.filter fun e => decide (e ∈ p.2)) encIn encL := by
    refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
    exact ComputableInPolyTime.decide_mem (by fun_prop) (by fun_prop)
  have hstep : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × List (ℕ × ℕ)) × (ℕ × ℕ) =>
        if q.2.1 != q.2.2 then
          addOptEdge q.1.1.1 q.1.2 (witnessEdge q.1.1.1 q.1.1.2 q.2.1 q.2.2)
        else q.1.2)
      (encPair (encPair (encPair encGraph encGraph) encL) encE) encL := by
    let encQ := encPair (encPair (encPair encGraph encGraph) encL) encE
    have hne : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × List (ℕ × ℕ)) × (ℕ × ℕ) =>
          q.2.1 != q.2.2) encQ encBool :=
      ComputableInPolyTime.bne (by fun_prop) (by fun_prop)
    have hw_proj : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × List (ℕ × ℕ)) × (ℕ × ℕ) =>
          ((q.1.1, q.2.1), q.2.2))
        encQ (encPair (encPair (encPair encGraph encGraph) encNat) encNat) := by fun_prop
    have hw : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × List (ℕ × ℕ)) × (ℕ × ℕ) =>
          witnessEdge q.1.1.1 q.1.1.2 q.2.1 q.2.2) encQ (encOption encE) := by
      simpa only [Function.comp_def] using computableInPolyTime_witnessEdge.comp hw_proj
    have hadd_proj : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × List (ℕ × ℕ)) × (ℕ × ℕ) =>
          (q.1.1.1, q.1.2)) encQ (encPair encGraph encL) := by fun_prop
    have hadd : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × Cslib.Complexity.Graph) × List (ℕ × ℕ)) × (ℕ × ℕ) =>
          addOptEdge q.1.1.1 q.1.2 (witnessEdge q.1.1.1 q.1.1.2 q.2.1 q.2.2)) encQ encL := by
      simpa only [Function.comp_def] using computableInPolyTime_addOptEdge.comp (hadd_proj.prod hw)
    exact ComputableInPolyTime.ite' hne hadd (by fun_prop)
  have hB : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List (ℕ × ℕ) => (encL p.1.edges).length) encIn encUnary :=
    (ComputableInPolyTime.encoding_length encL).comp (by fun_prop)
  exact ComputableInPolyTime.foldlWith (encIn := encIn) (encA := encE) (encB := encL)
    (encL := encL) (encP := encPair encGraph encGraph)
    (par := fun p => (p.1, ⟨p.1.vertices, p.2⟩))
    (step := fun par acc q =>
      if q.1 != q.2 then addOptEdge par.1 acc (witnessEdge par.1 par.2 q.1 q.2) else acc)
    (hG.prod hH) hpairs hinit hstep hB.polyBounded (by
      intro p i _
      suffices ∀ (l : List (ℕ × ℕ)) (acc : List (ℕ × ℕ)), acc.Sublist p.1.edges →
          (l.foldl (fun acc q =>
            if q.1 != q.2 then
              addOptEdge p.1 acc (witnessEdge p.1 ⟨p.1.vertices, p.2⟩ q.1 q.2)
            else acc) acc).Sublist p.1.edges from
        length_encList_sublist encE (this _ _ List.filter_sublist)
      intro l
      induction l with
      | nil => intro acc hacc; exact hacc
      | cons hd tl ih =>
        intro acc hacc
        apply ih
        dsimp only
        split_ifs
        · exact addOptEdge_sublist _ _ _
        · exact hacc)

/-- `contract3Cycles` is computable in polynomial time. -/
theorem computableInPolyTime_contract3Cycles :
    ComputableInPolyTime contract3Cycles encGraph encGraph := by
  have hfn : contract3Cycles = fun G =>
      ⟨G.vertices, qFinishEdges G ((contract3CycleStep G)^[G.distinctVertices.length] [])⟩ :=
    funext fun G => by rw [contract3Cycles]
  rw [hfn]
  let encL := encList (encPair encNat encNat)
  have hcount : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => G.distinctVertices.length) encGraph encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  have hgrowth : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => (encL G.edges).length) encGraph encUnary :=
    (ComputableInPolyTime.encoding_length encL).comp (by fun_prop)
  have hA1 : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        (contract3CycleStep G)^[G.distinctVertices.length] []) encGraph encL := by
    refine ComputableInPolyTime.iterateWithInput_of_bounded_growth hcount
      (ComputableInPolyTime.const []) computableInPolyTime_contract3CycleStep
      ⟨hgrowth.polyBounded, fun G A => ?_⟩
    have hsub : (contract3CycleStep G A).Sublist G.edges := by
      unfold contract3CycleStep
      dsimp only
      cases findCycleTriple G ⟨G.vertices, A⟩ with
      | none => exact List.filter_sublist
      | some t =>
        unfold contractCycleFromTriple
        dsimp only
        set H : Cslib.Complexity.Graph := ⟨G.vertices, A⟩
        set d := shortestDistAvoid G H t.1 t.2.1 t.2.2
        suffices ∀ k (st : (ℕ × ℕ) × List (ℕ × ℕ)), st.2.Sublist G.edges →
            ((backtrackStep G H t.2.1 t.2.2)^[k] st).2.Sublist G.edges from
          this d ((d, t.1), addOptEdge G (addOptEdge G A (witnessEdge G H t.1 t.2.1))
            (witnessEdge G H t.2.1 t.2.2)) (addOptEdge_sublist _ _ _)
        intro k
        induction k with
        | zero => intro st hst; exact hst
        | succ k ih =>
          intro st hst
          rw [Function.iterate_succ_apply']
          have hst' := ih st hst
          unfold backtrackStep
          split_ifs
          · exact hst'
          · exact addOptEdge_sublist _ _ _
    exact (length_encList_sublist (encPair encNat encNat) hsub).trans (Nat.le_add_left _ _)
  have hA2 : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        qFinishEdges G ((contract3CycleStep G)^[G.distinctVertices.length] [])) encGraph encL := by
    simpa only [Function.comp_def] using
      computableInPolyTime_qFinishEdges.comp (ComputableInPolyTime.id'.prod hA1)
  exact encGraph_mk_polyTime (by fun_prop) hA2

/-- `findAugmentArc` is computable in polynomial time. -/
theorem computableInPolyTime_findAugmentArc :
    ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List (ℕ × ℕ) => findAugmentArc p.1 p.2)
      (encPair encGraph (encList (encPair encNat encNat)))
      (encOption (encPair encNat encNat)) := by
  unfold findAugmentArc
  let encIn := encPair encGraph (encList (encPair encNat encNat))
  let encQ := encPair encIn encNat
  let encR := encPair encQ (encPair encNat encNat)
  have hH := computableInPolyTime_mkSubGraph
  have hV : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List (ℕ × ℕ) => p.1.distinctVertices)
      encIn (encList encNat) :=
    Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp (by fun_prop)
  have hrest : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × ℕ =>
        q.1.1.distinctVertices.filter (· != q.2)) encQ (encList encNat) :=
    ComputableInPolyTime.filterWithInput (hV.comp (by fun_prop))
      (ComputableInPolyTime.bne (by fun_prop) (by fun_prop))
  have hr : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × ℕ =>
        (q.1.1.distinctVertices.filter (· != q.2)).headD 0) encQ encNat :=
    (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp hrest
  have hHq : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × ℕ =>
        ({ vertices := q.1.1.vertices, edges := q.1.2 } : Cslib.Complexity.Graph))
      encQ encGraph :=
    hH.comp (by fun_prop)
  have hreach : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × ℕ =>
        undirReachAvoid ⟨q.1.1.vertices, q.1.2⟩ q.2
          ((q.1.1.distinctVertices.filter (· != q.2)).headD 0)) encQ (encList encNat) :=
    computableInPolyTime_undirReachAvoid.comp ((hHq.prod (by fun_prop)).prod hr)
  have hfindC : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List (ℕ × ℕ) =>
        p.1.distinctVertices.find? fun c =>
          let rest := p.1.distinctVertices.filter (· != c)
          !rest.isEmpty &&
            rest.any fun y => !decide (y ∈ undirReachAvoid ⟨p.1.vertices, p.2⟩ c (rest.headD 0)))
      encIn (encOption encNat) := by
    refine ComputableInPolyTime.findWithInput hV ?_
    have hne : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × ℕ =>
          !(q.1.1.distinctVertices.filter (· != q.2)).isEmpty) encQ encBool :=
      ComputableInPolyTime.bool_not.comp'
        ((ComputableInPolyTime.listIsEmpty' encNat).comp hrest)
    have hany : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × ℕ =>
          (q.1.1.distinctVertices.filter (· != q.2)).any fun y =>
            !decide (y ∈ undirReachAvoid ⟨q.1.1.vertices, q.1.2⟩ q.2
              ((q.1.1.distinctVertices.filter (· != q.2)).headD 0)))
        encQ encBool :=
      ComputableInPolyTime.anyWith (encP := encList encNat) (encA := encNat)
        (test := fun r : List ℕ × ℕ => !decide (r.2 ∈ r.1))
        (ComputableInPolyTime.bool_not.comp'
          (ComputableInPolyTime.decide_mem (by fun_prop) (by fun_prop)))
        hreach hrest
    exact ComputableInPolyTime.bool_and' hne hany
  refine ComputableInPolyTime.optionElimWithInput hfindC (ComputableInPolyTime.const none) ?_
  refine ComputableInPolyTime.findWithInput (by fun_prop) ?_
  have hVr : ComputableInPolyTime
      (fun r : ((Cslib.Complexity.Graph × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) =>
        r.1.1.1.distinctVertices) encR (encList encNat) :=
    hV.comp (by fun_prop)
  have hreachR : ComputableInPolyTime
      (fun r : ((Cslib.Complexity.Graph × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) =>
        undirReachAvoid ⟨r.1.1.1.vertices, r.1.1.2⟩ r.1.2
          ((r.1.1.1.distinctVertices.filter (· != r.1.2)).headD 0)) encR (encList encNat) :=
    hreach.comp (by fun_prop)
  have hm1 : ComputableInPolyTime
      (fun r : ((Cslib.Complexity.Graph × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) =>
        decide (r.2.1 ∈ r.1.1.1.distinctVertices)) encR encBool :=
    ComputableInPolyTime.decide_mem hVr (by fun_prop)
  have hm2 : ComputableInPolyTime
      (fun r : ((Cslib.Complexity.Graph × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) =>
        decide (r.2.2 ∈ r.1.1.1.distinctVertices)) encR encBool :=
    ComputableInPolyTime.decide_mem hVr (by fun_prop)
  have hne1 : ComputableInPolyTime
      (fun r : ((Cslib.Complexity.Graph × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) =>
        r.2.1 != r.1.2) encR encBool :=
    ComputableInPolyTime.bne (by fun_prop) (by fun_prop)
  have hne2 : ComputableInPolyTime
      (fun r : ((Cslib.Complexity.Graph × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) =>
        r.2.2 != r.1.2) encR encBool :=
    ComputableInPolyTime.bne (by fun_prop) (by fun_prop)
  have hcross : ComputableInPolyTime
      (fun r : ((Cslib.Complexity.Graph × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) =>
        decide (r.2.1 ∈ undirReachAvoid ⟨r.1.1.1.vertices, r.1.1.2⟩ r.1.2
          ((r.1.1.1.distinctVertices.filter (· != r.1.2)).headD 0)) !=
        decide (r.2.2 ∈ undirReachAvoid ⟨r.1.1.1.vertices, r.1.1.2⟩ r.1.2
          ((r.1.1.1.distinctVertices.filter (· != r.1.2)).headD 0))) encR encBool :=
    ComputableInPolyTime.bne
      (ComputableInPolyTime.decide_mem hreachR (by fun_prop))
      (ComputableInPolyTime.decide_mem hreachR (by fun_prop))
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hm1 hm2) hne1) hne2) hcross

/-- `augmentStepEdges` is computable in polynomial time. -/
theorem computableInPolyTime_augmentStepEdges :
    ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List (ℕ × ℕ) => augmentStepEdges p.1 p.2)
      (encPair encGraph (encList (encPair encNat encNat)))
      (encList (encPair encNat encNat)) := by
  unfold augmentStepEdges
  exact computableInPolyTime_addOptEdge.comp
    (ComputableInPolyTime.id'.prod computableInPolyTime_findAugmentArc)

/-- `augmentToSBSSGraph` is computable in polynomial time. -/
theorem computableInPolyTime_augmentToSBSSGraph :
    ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × Cslib.Complexity.Graph => augmentToSBSSGraph p.1 p.2)
      (encPair encGraph encGraph) encGraph := by
  have hfn :
      (fun p : Cslib.Complexity.Graph × Cslib.Complexity.Graph => augmentToSBSSGraph p.1 p.2) =
      fun p => ⟨p.1.vertices,
        (augmentStepEdges p.1)^[p.1.distinctVertices.length]
          (p.1.edges.filter fun e => decide (e ∈ p.2.edges))⟩ :=
    funext fun p => by rw [augmentToSBSSGraph]
  rw [hfn]
  let encL := encList (encPair encNat encNat)
  have hcount : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × Cslib.Complexity.Graph => p.1.distinctVertices.length)
      (encPair encGraph encGraph) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp (by fun_prop))
  have hinit : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × Cslib.Complexity.Graph =>
        p.1.edges.filter fun e => decide (e ∈ p.2.edges)) (encPair encGraph encGraph) encL := by
    refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
    exact ComputableInPolyTime.decide_mem (by fun_prop) (by fun_prop)
  have hstep_proj : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × Cslib.Complexity.Graph) × List (ℕ × ℕ) =>
        (q.1.1, q.2))
      (encPair (encPair encGraph encGraph) encL) (encPair encGraph encL) := by fun_prop
  have hstep : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × Cslib.Complexity.Graph) × List (ℕ × ℕ) =>
        augmentStepEdges q.1.1 q.2)
      (encPair (encPair encGraph encGraph) encL) encL := by
    simpa only [Function.comp_def] using computableInPolyTime_augmentStepEdges.comp hstep_proj
  have hgrowth : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × Cslib.Complexity.Graph => (encL p.1.edges).length)
      (encPair encGraph encGraph) encUnary :=
    (ComputableInPolyTime.encoding_length encL).comp (by fun_prop)
  have hiter : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × Cslib.Complexity.Graph =>
        (augmentStepEdges p.1)^[p.1.distinctVertices.length]
          (p.1.edges.filter fun e => decide (e ∈ p.2.edges)))
      (encPair encGraph encGraph) encL := by
    refine ComputableInPolyTime.iterateWithInput_of_bounded_growth hcount hinit hstep
      ⟨hgrowth.polyBounded, fun p A => ?_⟩
    exact (length_encList_sublist (encPair encNat encNat) (addOptEdge_sublist _ _ _)).trans
      (Nat.le_add_left _ _)
  exact encGraph_mk_polyTime (by fun_prop) hiter

/-- **Polynomial-time computability of `approxSBSS17Over6`**. -/
theorem computableInPolyTime_approxSBSS17Over6 :
    ComputableInPolyTime approxSBSS17Over6 encGraph encGraph := by
  have hfn : approxSBSS17Over6 = fun G => augmentToSBSSGraph G (contract3Cycles G) :=
    funext fun G => by rw [approxSBSS17Over6]
  rw [hfn]
  simpa only [Function.comp_def] using
    computableInPolyTime_augmentToSBSSGraph.comp
      (ComputableInPolyTime.id'.prod computableInPolyTime_contract3Cycles)

end PolyTime

end Papers.arxiv_2207_04321
