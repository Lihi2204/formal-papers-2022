module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12543.Defs
public import Papers.arxiv_2208_12543.ForestPeel
public import Papers.arxiv_2208_12543.FVSApprox
public import Papers.arxiv_2208_12543.VertexCoverW3
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.XP
import CslibFrontier.Computability.Circuit.Encoding.Layer
import Mathlib.Data.List.GetD

/-!
# `W[P]`-Membership Circuit Construction for Feedback Vertex Set (Gates & Well-Formedness)

This module defines the fixed-stride dynamic-programming circuit code for `BinCSP` given an
approximate feedback vertex set `W` and bottom-up forest ordering `ord`, proves its well-formedness
(`isCodeFrom_fvsCircuitGatesAux`, `isSome_ofCode_fvsCircuitCode`), and constructs
`binCSPToWCircuit : BinCSPInstance → WeightedCircuitSATInstance`.
-/

namespace Papers.arxiv_2208_12543

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity

public section

/-- Vertices of `G` outside `W`. -/
@[expose] def fvsRem (G : Cslib.Complexity.Graph) (W : List ℕ) : List ℕ :=
  G.distinctVertices.filter fun v => !W.any (· == v)

theorem fvsRem_eq (G : Cslib.Complexity.Graph) (W : List ℕ) :
    fvsRem G W = (G.distinctVertices.filter fun v => !W.any (· == v)) := rfl

/-- Conflicting entry index pairs `(m₁, m₂)` inside the modulator `W`. -/
@[expose] def fvsBadPairs (I : BinCSPInstance) (W : List ℕ) (entries : List (ℕ × ℕ)) :
    List (ℕ × ℕ) :=
  let M := entries.length
  (List.range M).flatMap fun m₁ =>
    ((List.range M).filter fun m₂ =>
      let e₁ := entries.getD m₁ (0, 0)
      let e₂ := entries.getD m₂ (0, 0)
      let w₁ := W.getD e₁.1 0
      let w₂ := W.getD e₂.1 0
      isAdjB I.graph w₁ w₂ && !allowsB I w₁ w₂ e₁.2 e₂.2).map fun m₂ => (m₁, m₂)

theorem fvsBadPairs_eq (I : BinCSPInstance) (W : List ℕ) (entries : List (ℕ × ℕ)) :
    fvsBadPairs I W entries = (
  let M := entries.length
  (List.range M).flatMap fun m₁ =>
    ((List.range M).filter fun m₂ =>
      let e₁ := entries.getD m₁ (0, 0)
      let e₂ := entries.getD m₂ (0, 0)
      let w₁ := W.getD e₁.1 0
      let w₂ := W.getD e₂.1 0
      isAdjB I.graph w₁ w₂ && !allowsB I w₁ w₂ e₁.2 e₂.2).map fun m₂ => (m₁, m₂)
    ) := rfl

/-- Wire index of the DP gate `y_{t, d}` in the fixed-stride layout. -/
@[expose] def fvsYWire (base3 N D t d : ℕ) : ℕ :=
  base3 + (t * D + d) * (N + 1) + N

theorem fvsYWire_eq (base3 N D t d : ℕ) :
    fvsYWire base3 N D t d = (base3 + (t * D + d) * (N + 1) + N) := rfl

/-- Block 1: `NOT` gates for all `M` inputs (`wires M .. 2 * M - 1`). -/
@[expose] def fvsNotGates (M : ℕ) : List (Unbounded.Op × List ℕ) :=
  (List.range M).map fun m => (Unbounded.Op.not, [m])

theorem fvsNotGates_eq (M : ℕ) :
    fvsNotGates M = ((List.range M).map fun m => (Unbounded.Op.not, [m])) := rfl

/-- Block 2a: `F¹` `OR` gates, one per vertex index in `W` (`wires 2 * M .. 2 * M + k - 1`). -/
@[expose] def fvsF1Gates (W : List ℕ) (entries : List (ℕ × ℕ)) : List (Unbounded.Op × List ℕ) :=
  (List.range W.length).map fun idx =>
    let ws := (List.range entries.length).filter fun m => (entries.getD m (0, 0)).1 == idx
    (Unbounded.Op.or ws.length, ws)

theorem fvsF1Gates_eq (W : List ℕ) (entries : List (ℕ × ℕ)) :
    fvsF1Gates W entries = (
  (List.range W.length).map fun idx =>
    let ws := (List.range entries.length).filter fun m => (entries.getD m (0, 0)).1 == idx
    (Unbounded.Op.or ws.length, ws)
    ) := rfl

/-- Block 2b: `F²` conflict-forbidding `OR 2` gates (`wires 2 * M + k .. base3 - 1`). -/
@[expose] def fvsF2Gates (M : ℕ) (badPairs : List (ℕ × ℕ)) : List (Unbounded.Op × List ℕ) :=
  badPairs.map fun p => (Unbounded.Op.or 2, [M + p.1, M + p.2])

theorem fvsF2Gates_eq (M : ℕ) (badPairs : List (ℕ × ℕ)) :
    fvsF2Gates M badPairs = (badPairs.map fun p => (Unbounded.Op.or 2, [M + p.1, M + p.2])) := rfl

/-- One fixed-stride block of `N + 1` DP gates for forest vertex index `t` and domain index `d`. -/
@[expose] def fvsDPCell (I : BinCSPInstance) (W : List ℕ) (entries : List (ℕ × ℕ))
    (ord : List (ℕ × ℕ)) (base3 t d : ℕ) : List (Unbounded.Op × List ℕ) :=
  let M := entries.length
  let N := ord.length
  let D := I.domains.length
  let v := (ord.getD t (0, 0)).1
  let dom := I.domains.getD d (0, 0)
  let childGates := (List.range N).map fun s =>
    let cs := ord.getD s (0, 0)
    if decide (s + 1 ≤ t) && cs.2 == v && cs.1 != v then
      let ws := ((List.range D).filter fun d' =>
        let dom' := I.domains.getD d' (0, 0)
        dom'.1 == cs.1 && allowsB I v cs.1 dom.2 dom'.2).map fun d' =>
          fvsYWire base3 N D s d'
      (Unbounded.Op.or ws.length, ws)
    else
      (Unbounded.Op.and 0, [])
  let yGate :=
    if dom.1 == v then
      let wBad := ((List.range M).filter fun m =>
        let e := entries.getD m (0, 0)
        let w := W.getD e.1 0
        isAdjB I.graph v w && !allowsB I v w dom.2 e.2).map fun m => M + m
      let chWires := (List.range N).map fun s => base3 + (t * D + d) * (N + 1) + s
      let ws := wBad ++ chWires
      (Unbounded.Op.and ws.length, ws)
    else
      (Unbounded.Op.or 0, [])
  childGates ++ [yGate]

theorem fvsDPCell_eq (I : BinCSPInstance) (W : List ℕ) (entries : List (ℕ × ℕ))
    (ord : List (ℕ × ℕ)) (base3 t d : ℕ) :
    fvsDPCell I W entries ord base3 t d = (
  let M := entries.length
  let N := ord.length
  let D := I.domains.length
  let v := (ord.getD t (0, 0)).1
  let dom := I.domains.getD d (0, 0)
  let childGates := (List.range N).map fun s =>
    let cs := ord.getD s (0, 0)
    if decide (s + 1 ≤ t) && cs.2 == v && cs.1 != v then
      let ws := ((List.range D).filter fun d' =>
        let dom' := I.domains.getD d' (0, 0)
        dom'.1 == cs.1 && allowsB I v cs.1 dom.2 dom'.2).map fun d' =>
          fvsYWire base3 N D s d'
      (Unbounded.Op.or ws.length, ws)
    else
      (Unbounded.Op.and 0, [])
  let yGate :=
    if dom.1 == v then
      let wBad := ((List.range M).filter fun m =>
        let e := entries.getD m (0, 0)
        let w := W.getD e.1 0
        isAdjB I.graph v w && !allowsB I v w dom.2 e.2).map fun m => M + m
      let chWires := (List.range N).map fun s => base3 + (t * D + d) * (N + 1) + s
      let ws := wBad ++ chWires
      (Unbounded.Op.and ws.length, ws)
    else
      (Unbounded.Op.or 0, [])
  childGates ++ [yGate]
    ) := rfl

/-- Block 3: all `N * D * (N + 1)` bottom-up DP gates (`wires base3 .. base4 - 1`). -/
@[expose] def fvsDPGates (I : BinCSPInstance) (W : List ℕ) (entries : List (ℕ × ℕ))
    (ord : List (ℕ × ℕ)) (base3 : ℕ) : List (Unbounded.Op × List ℕ) :=
  (List.range ord.length).flatMap fun t =>
    (List.range I.domains.length).flatMap fun d =>
      fvsDPCell I W entries ord base3 t d

theorem fvsDPGates_eq (I : BinCSPInstance) (W : List ℕ) (entries : List (ℕ × ℕ))
    (ord : List (ℕ × ℕ)) (base3 : ℕ) :
    fvsDPGates I W entries ord base3 = (
  (List.range ord.length).flatMap fun t =>
    (List.range I.domains.length).flatMap fun d =>
      fvsDPCell I W entries ord base3 t d
    ) := rfl

/-- Block 4: root-satisfaction gates, one per `t < N` (`wires base4 .. base4 + N - 1`). -/
@[expose] def fvsRootGates (ord : List (ℕ × ℕ)) (D base3 : ℕ) : List (Unbounded.Op × List ℕ) :=
  let N := ord.length
  (List.range N).map fun t =>
    let p := ord.getD t (0, 0)
    if p.1 == p.2 then
      let ws := (List.range D).map fun d => fvsYWire base3 N D t d
      (Unbounded.Op.or ws.length, ws)
    else
      (Unbounded.Op.and 0, [])

theorem fvsRootGates_eq (ord : List (ℕ × ℕ)) (D base3 : ℕ) :
    fvsRootGates ord D base3 = (
  let N := ord.length
  (List.range N).map fun t =>
    let p := ord.getD t (0, 0)
    if p.1 == p.2 then
      let ws := (List.range D).map fun d => fvsYWire base3 N D t d
      (Unbounded.Op.or ws.length, ws)
    else
      (Unbounded.Op.and 0, [])
    ) := rfl

/-- Block 5: single final conjunction gate (`wire base4 + N`). -/
@[expose] def fvsOutGate (M k B N base4 : ℕ) : List (Unbounded.Op × List ℕ) :=
  let ws :=
    ((List.range k).map fun i => 2 * M + i) ++
    ((List.range B).map fun j => 2 * M + k + j) ++
    ((List.range N).map fun t => base4 + t)
  [(Unbounded.Op.and ws.length, ws)]

theorem fvsOutGate_eq (M k B N base4 : ℕ) :
    fvsOutGate M k B N base4 = (
  let ws :=
    ((List.range k).map fun i => 2 * M + i) ++
    ((List.range B).map fun j => 2 * M + k + j) ++
    ((List.range N).map fun t => base4 + t)
  [(Unbounded.Op.and ws.length, ws)]
    ) := rfl

/-- Parameterized gate list given explicit `W`, `ord`, `entries` (avoids unfolding `approxFVS`). -/
@[expose] def fvsCircuitGatesAux (I : BinCSPInstance) (W : List ℕ) (ord : List (ℕ × ℕ))
    (entries : List (ℕ × ℕ)) : List (Unbounded.Op × List ℕ) :=
  let M := entries.length
  let k := W.length
  let N := ord.length
  let D := I.domains.length
  let badPairs := fvsBadPairs I W entries
  let B := badPairs.length
  let base3 := 2 * M + k + B
  let base4 := base3 + N * D * (N + 1)
  fvsNotGates M ++ fvsF1Gates W entries ++ fvsF2Gates M badPairs ++
    fvsDPGates I W entries ord base3 ++ fvsRootGates ord D base3 ++
    fvsOutGate M k B N base4

theorem fvsCircuitGatesAux_eq (I : BinCSPInstance) (W : List ℕ) (ord : List (ℕ × ℕ))
    (entries : List (ℕ × ℕ)) :
    fvsCircuitGatesAux I W ord entries = (
  let M := entries.length
  let k := W.length
  let N := ord.length
  let D := I.domains.length
  let badPairs := fvsBadPairs I W entries
  let B := badPairs.length
  let base3 := 2 * M + k + B
  let base4 := base3 + N * D * (N + 1)
  fvsNotGates M ++ fvsF1Gates W entries ++ fvsF2Gates M badPairs ++
    fvsDPGates I W entries ord base3 ++ fvsRootGates ord D base3 ++
    fvsOutGate M k B N base4
    ) := rfl

/-- Parameterized circuit code `(gates, [outWire])` given explicit `W`, `ord`, `entries`. -/
@[expose] def fvsCircuitCodeAux (I : BinCSPInstance) (W : List ℕ) (ord : List (ℕ × ℕ))
    (entries : List (ℕ × ℕ)) : List (Unbounded.Op × List ℕ) × List ℕ :=
  let M := entries.length
  let k := W.length
  let N := ord.length
  let D := I.domains.length
  let B := (fvsBadPairs I W entries).length
  let base3 := 2 * M + k + B
  let base4 := base3 + N * D * (N + 1)
  (fvsCircuitGatesAux I W ord entries, [base4 + N])

/-- Complete gate list of the FVS circuit for `I`. -/
def fvsCircuitGates (I : BinCSPInstance) : List (Unbounded.Op × List ℕ) :=
  let W := approxFVS I.graph
  let ord := forestOrder I.graph (fvsRem I.graph W)
  let entries := vcEntries W I.domains
  fvsCircuitGatesAux I W ord entries

/-- Complete circuit code `(gates, [outWire])` of the FVS circuit for `I`. -/
@[expose] def fvsCircuitCode (I : BinCSPInstance) : List (Unbounded.Op × List ℕ) × List ℕ :=
  let W := approxFVS I.graph
  let ord := forestOrder I.graph (fvsRem I.graph W)
  let entries := vcEntries W I.domains
  fvsCircuitCodeAux I W ord entries

theorem length_flatMap_range_const {α : Type*} (n k : ℕ) (f : ℕ → List α)
    (hlen : ∀ i < n, (f i).length = k) :
    ((List.range n).flatMap f).length = n * k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
      ih (fun i hi => hlen i (Nat.lt_succ_of_lt hi)), hlen n (Nat.lt_succ_self n),
      Nat.succ_mul]

theorem getElem?_flatMap_range_const {α : Type*} (n k : ℕ) (f : ℕ → List α)
    (hlen : ∀ i < n, (f i).length = k) {i j : ℕ} (hi : i < n) (hj : j < k) :
    ((List.range n).flatMap f)[i * k + j]? = (f i)[j]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hpref : ((List.range n).flatMap f).length = n * k :=
      length_flatMap_range_const n k f (fun a ha => hlen a (Nat.lt_succ_of_lt ha))
    by_cases hin : i < n
    · have hlt : i * k + j < ((List.range n).flatMap f).length := by
        rw [hpref]
        have h1 : (i + 1) * k ≤ n * k := Nat.mul_le_mul_right k hin
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      rw [List.getElem?_append_left hlt]
      exact ih (fun a ha => hlen a (Nat.lt_succ_of_lt ha)) hin
    · have hieq : i = n := by omega
      subst i
      have hge : ((List.range n).flatMap f).length ≤ n * k + j := by rw [hpref]; omega
      rw [List.getElem?_append_right hge, hpref, Nat.add_sub_cancel_left]

theorem length_fvsDPCell (I : BinCSPInstance) (W : List ℕ) (entries : List (ℕ × ℕ))
    (ord : List (ℕ × ℕ)) (base3 t d : ℕ) :
    (fvsDPCell I W entries ord base3 t d).length = ord.length + 1 := by
  simp [fvsDPCell]

theorem length_fvsDPGates (I : BinCSPInstance) (W : List ℕ) (entries : List (ℕ × ℕ))
    (ord : List (ℕ × ℕ)) (base3 : ℕ) :
    (fvsDPGates I W entries ord base3).length =
      ord.length * (I.domains.length * (ord.length + 1)) := by
  unfold fvsDPGates
  refine length_flatMap_range_const ord.length (I.domains.length * (ord.length + 1)) _ fun t _ => ?_
  exact length_flatMap_range_const I.domains.length (ord.length + 1) _ fun d _ =>
    length_fvsDPCell I W entries ord base3 t d

end

private lemma isCodeFrom_flatMap_range {σ : Signature} (m base k n : ℕ)
    (f : ℕ → List (σ.Op × List ℕ))
    (hlen : ∀ i < n, (f i).length = k)
    (hcode : ∀ i < n, Program.IsCodeFrom σ m (base + i * k) (f i)) :
    Program.IsCodeFrom σ m base ((List.range n).flatMap f) := by
  induction n with
  | zero => simp [Program.isCodeFrom_nil]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, Program.isCodeFrom_append]
    refine ⟨ih (fun i hi => hlen i (Nat.lt_succ_of_lt hi))
        (fun i hi => hcode i (Nat.lt_succ_of_lt hi)), ?_⟩
    rw [length_flatMap_range_const n k f (fun i hi => hlen i (Nat.lt_succ_of_lt hi))]
    exact hcode n (Nat.lt_succ_self n)

private lemma mem_fvsBadPairs_lt {I : BinCSPInstance} {W : List ℕ} {entries : List (ℕ × ℕ)}
    {p : ℕ × ℕ} (hp : p ∈ fvsBadPairs I W entries) :
    p.1 < entries.length ∧ p.2 < entries.length := by
  simp only [fvsBadPairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at hp
  obtain ⟨m₁, hm₁, m₂, ⟨hm₂, _⟩, rfl⟩ := hp
  exact ⟨hm₁, hm₂⟩

public section

theorem isCodeFrom_fvsCircuitGatesAux (I : BinCSPInstance) (W : List ℕ) (ord : List (ℕ × ℕ))
    (entries : List (ℕ × ℕ)) :
    Program.IsCodeFrom Unbounded.signature entries.length 0
      (fvsCircuitGatesAux I W ord entries) := by
  dsimp only [fvsCircuitGatesAux]
  set M := entries.length
  set k := W.length
  set N := ord.length
  set D := I.domains.length
  set badPairs := fvsBadPairs I W entries
  set B := badPairs.length
  set base3 := 2 * M + k + B
  set base4 := base3 + N * D * (N + 1)
  have hlen1 : (fvsNotGates M).length = M := by simp [fvsNotGates]
  have hlen2a : (fvsF1Gates W entries).length = k := by simp [fvsF1Gates, k]
  have hlen2b : (fvsF2Gates M badPairs).length = B := by simp [fvsF2Gates, B]
  have hlen3 : (fvsDPGates I W entries ord base3).length = N * D * (N + 1) := by
    rw [length_fvsDPGates]; ring
  have hlen4 : (fvsRootGates ord D base3).length = N := by simp [fvsRootGates, N]
  rw [Program.isCodeFrom_append, Program.isCodeFrom_append, Program.isCodeFrom_append,
    Program.isCodeFrom_append, Program.isCodeFrom_append]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · -- Block 1: `NOT` gates
    refine Program.isCodeFrom_of_forall (List.forall_mem_map.2 fun m hm => ⟨rfl, fun w hw => ?_⟩)
    simp only [List.mem_range] at hm
    simp only [List.mem_singleton] at hw
    omega
  · -- Block 2a: `F1` gates
    rw [hlen1]
    refine Program.isCodeFrom_of_forall (List.forall_mem_map.2 fun idx _ => ⟨rfl, fun w hw => ?_⟩)
    simp only [List.mem_filter, List.mem_range] at hw
    omega
  · -- Block 2b: `F2` gates
    rw [List.length_append, hlen1, hlen2a]
    refine Program.isCodeFrom_of_forall (List.forall_mem_map.2 fun p hp => ⟨rfl, fun w hw => ?_⟩)
    obtain ⟨h1, h2⟩ := mem_fvsBadPairs_lt hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> omega
  · -- Block 3: `DP` gates
    have hbase : 0 + ((fvsNotGates M ++ fvsF1Gates W entries) ++ fvsF2Gates M badPairs).length =
        M + k + B := by
      simp only [List.length_append, hlen1, hlen2a, hlen2b]; omega
    rw [hbase]
    unfold fvsDPGates
    refine isCodeFrom_flatMap_range M (M + k + B) (D * (N + 1)) N _
      (fun t _ => length_flatMap_range_const D (N + 1) _ fun d _ =>
        length_fvsDPCell I W entries ord base3 t d)
      (fun t ht => ?_)
    refine isCodeFrom_flatMap_range M (M + k + B + t * (D * (N + 1))) (N + 1) D _
      (fun d _ => length_fvsDPCell I W entries ord base3 t d)
      (fun d hd => ?_)
    unfold fvsDPCell
    rw [Program.isCodeFrom_append]
    have hstart : M + (M + k + B + t * (D * (N + 1)) + d * (N + 1)) =
        base3 + (t * D + d) * (N + 1) := by
      dsimp only [base3]; ring
    constructor
    · -- `childGates` layer
      refine Program.isCodeFrom_of_forall (List.forall_mem_map.2 fun s hs => ?_)
      simp only [List.mem_range] at hs
      dsimp only
      split_ifs with hcond
      · refine ⟨rfl, fun w hw => ?_⟩
        simp only [List.mem_map, List.mem_filter, List.mem_range] at hw
        obtain ⟨d', ⟨hd', _⟩, rfl⟩ := hw
        have hst : s + 1 ≤ t := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          exact hcond.1.1
        rw [hstart]
        dsimp only [fvsYWire]
        have hsd : s * D + d' + 1 ≤ t * D + d := by
          have h1 : (s + 1) * D ≤ t * D := Nat.mul_le_mul_right D hst
          rw [Nat.add_mul, Nat.one_mul] at h1
          omega
        have h2 : (s * D + d' + 1) * (N + 1) ≤ (t * D + d) * (N + 1) :=
          Nat.mul_le_mul_right (N + 1) hsd
        rw [Nat.add_mul, Nat.one_mul] at h2
        dsimp only [N, D] at h2 ⊢
        omega
      · exact ⟨rfl, fun _ hw => by simp at hw⟩
    · -- `[yGate]` singleton layer
      have hlen_ch : ((List.range N).map fun s =>
          let cs := ord.getD s (0, 0)
          if decide (s + 1 ≤ t) && cs.2 == (ord.getD t (0, 0)).1 &&
              cs.1 != (ord.getD t (0, 0)).1 then
            let ws := ((List.range D).filter fun d' =>
              (I.domains.getD d' (0, 0)).1 == cs.1 &&
              allowsB I (ord.getD t (0, 0)).1 cs.1 (I.domains.getD d (0, 0)).2
                (I.domains.getD d' (0, 0)).2).map fun d' => fvsYWire base3 N D s d'
            (Unbounded.Op.or ws.length, ws)
          else (Unbounded.Op.and 0, [])).length = N := by simp
      refine Program.isCodeFrom_of_forall (List.forall_mem_singleton.2 ?_)
      rw [hlen_ch]
      have hstartN : M + (M + k + B + t * (D * (N + 1)) + d * (N + 1) + N) =
          base3 + (t * D + d) * (N + 1) + N := by
        dsimp only [base3]; ring
      rw [hstartN]
      dsimp only
      split_ifs
      · refine ⟨rfl, fun w hw => ?_⟩
        simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range] at hw
        rcases hw with ⟨m, ⟨hm, _⟩, rfl⟩ | ⟨s, hs, rfl⟩
        · dsimp only [base3]; omega
        · dsimp only [N, D]; omega
      · exact ⟨rfl, fun _ hw => by simp at hw⟩
  · -- Block 4: `rootGates`
    have hbase : M + (0 + (((fvsNotGates M ++ fvsF1Gates W entries) ++ fvsF2Gates M badPairs) ++
        fvsDPGates I W entries ord base3).length) = base4 := by
      simp only [List.length_append, hlen1, hlen2a, hlen2b, hlen3]
      dsimp only [base4, base3]; omega
    refine Program.isCodeFrom_of_forall (List.forall_mem_map.2 fun t ht => ?_)
    simp only [List.mem_range] at ht
    rw [hbase]
    dsimp only
    split_ifs
    · refine ⟨rfl, fun w hw => ?_⟩
      simp only [List.mem_map, List.mem_range] at hw
      obtain ⟨d, hd, rfl⟩ := hw
      dsimp only [fvsYWire, base4]
      have htd : t * D + d + 1 ≤ N * D := by
        have h1 : (t + 1) * D ≤ N * D := Nat.mul_le_mul_right D ht
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      have h2 : (t * D + d + 1) * (N + 1) ≤ N * D * (N + 1) :=
        Nat.mul_le_mul_right (N + 1) htd
      rw [Nat.add_mul, Nat.one_mul] at h2
      dsimp only [N, D] at h2 ⊢
      omega
    · exact ⟨rfl, fun _ hw => by simp at hw⟩
  · -- Block 5: `outGate`
    have hbase : M + (0 + ((((fvsNotGates M ++ fvsF1Gates W entries) ++ fvsF2Gates M badPairs) ++
        fvsDPGates I W entries ord base3) ++ fvsRootGates ord D base3).length) = base4 + N := by
      simp only [List.length_append, hlen1, hlen2a, hlen2b, hlen3, hlen4]
      dsimp only [base4, base3]; omega
    refine Program.isCodeFrom_of_forall (List.forall_mem_singleton.2 ?_)
    rw [hbase]
    refine ⟨rfl, fun w hw => ?_⟩
    simp only [List.mem_append, List.mem_map, List.mem_range] at hw
    rcases hw with (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨t, ht, rfl⟩
    · dsimp only [base4, base3]; omega
    · dsimp only [base4, base3]; omega
    · omega

theorem fvsCircuitGates_eq (I : BinCSPInstance) :
    fvsCircuitGates I = fvsCircuitGatesAux I (approxFVS I.graph)
      (forestOrder I.graph (fvsRem I.graph (approxFVS I.graph)))
      (vcEntries (approxFVS I.graph) I.domains) := by rfl

theorem isSome_ofCode_fvsCircuitCodeAux (I : BinCSPInstance) (W : List ℕ) (ord : List (ℕ × ℕ))
    (entries : List (ℕ × ℕ)) :
    (Circuit.ofCode entries.length 1 (fvsCircuitCodeAux I W ord entries) :
      Option (Circuit Unbounded.signature _ 1)).isSome := by
  rw [Circuit.isSome_ofCode_iff]
  refine ⟨isCodeFrom_fvsCircuitGatesAux I W ord entries, rfl, ?_⟩
  dsimp only [fvsCircuitCodeAux, fvsCircuitGatesAux]
  set M := entries.length
  set k := W.length
  set N := ord.length
  set D := I.domains.length
  set B := (fvsBadPairs I W entries).length
  intro w hw
  simp only [List.mem_singleton] at hw
  subst hw
  have h1 : (fvsNotGates M).length = M := by simp [fvsNotGates]
  have h2a : (fvsF1Gates W entries).length = k := by simp [fvsF1Gates, k]
  have h2b : (fvsF2Gates M (fvsBadPairs I W entries)).length = B := by simp [fvsF2Gates, B]
  have h3 : (fvsDPGates I W entries ord (2 * M + k + B)).length = N * D * (N + 1) := by
    rw [length_fvsDPGates]; ring
  have h4 : (fvsRootGates ord D (2 * M + k + B)).length = N := by simp [fvsRootGates, N]
  have h5 : (fvsOutGate M k B N (2 * M + k + B + N * D * (N + 1))).length = 1 := rfl
  simp only [List.length_append, h1, h2a, h2b, h3, h4, h5]
  omega

theorem isSome_ofCode_fvsCircuitCode (I : BinCSPInstance) :
    (Circuit.ofCode (vcEntries (approxFVS I.graph) I.domains).length 1 (fvsCircuitCode I) :
      Option (Circuit Unbounded.signature _ 1)).isSome :=
  isSome_ofCode_fvsCircuitCodeAux I (approxFVS I.graph)
    (forestOrder I.graph (fvsRem I.graph (approxFVS I.graph)))
    (vcEntries (approxFVS I.graph) I.domains)

/-- Parameterized typed one-output unbounded fan-in circuit given explicit `W`, `ord`, `entries`. -/
@[expose] def fvsToCircuitAux (I : BinCSPInstance) (W : List ℕ) (ord : List (ℕ × ℕ))
    (entries : List (ℕ × ℕ)) : Σ n, Circuit Unbounded.signature n 1 :=
  ⟨entries.length,
    (Circuit.ofCode (σ := Unbounded.signature) entries.length 1
      (fvsCircuitCodeAux I W ord entries)).get
      (isSome_ofCode_fvsCircuitCodeAux I W ord entries)⟩

/-- The typed one-output unbounded fan-in circuit for a `BinCSP` instance `I`. -/
@[expose] def fvsToCircuit (I : BinCSPInstance) : Σ n, Circuit Unbounded.signature n 1 :=
  let W := approxFVS I.graph
  let ord := forestOrder I.graph (fvsRem I.graph W)
  let entries := vcEntries W I.domains
  fvsToCircuitAux I W ord entries

theorem code_fvsToCircuitAux (I : BinCSPInstance) (W : List ℕ) (ord : List (ℕ × ℕ))
    (entries : List (ℕ × ℕ)) :
    (fvsToCircuitAux I W ord entries).2.code = fvsCircuitCodeAux I W ord entries :=
  Circuit.code_of_ofCode_eq_some (Option.some_get _).symm

theorem code_fvsToCircuit (I : BinCSPInstance) :
    (fvsToCircuit I).2.code = fvsCircuitCode I :=
  code_fvsToCircuitAux I (approxFVS I.graph)
    (forestOrder I.graph (fvsRem I.graph (approxFVS I.graph)))
    (vcEntries (approxFVS I.graph) I.domains)

/-- Polynomial-time reduction from `BinCSP / feedbackVertexNum` to `WeightedCircuitSAT`. -/
@[expose] def binCSPToWCircuit (I : BinCSPInstance) : WeightedCircuitSATInstance :=
  ⟨fvsToCircuit I, (approxFVS I.graph).length⟩

theorem binCSPToWCircuit_weight_le (I : BinCSPInstance) :
    (binCSPToWCircuit I).weight ≤ 3 * graphFeedbackVertexNum I.graph :=
  (approxFVS_spec I.graph).2.2.2

end

end Papers.arxiv_2208_12543
