module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Barber, Neil I. Gillespie, J. M.
   Taylor, "Post-selection-free preparation of high-quality physical qubits", arXiv:2209.05391v2,
   https://arxiv.org/abs/2209.05391v2, DOI: https://doi.org/10.22331/q-2023-05-04-994. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05391.Defs
public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Graph-Based Purification Circuits, Edge-Coloring Schedules, and Light Cones

This module formalizes the general graph construction for post-selection-free purification
circuits, proper edge-coloring schedules via Vizing's theorem, complete-graph instantiations and
weight-2 failure modes, and causal backward light cones.

## Main declarations

- `Papers.«arxiv-2209.05391».edgeOutputs`, `Papers.«arxiv-2209.05391».card_graphQubits`,
  `Papers.«arxiv-2209.05391».graphDetectGates`,
  `Papers.«arxiv-2209.05391».graphCorrectGates`, `Papers.«arxiv-2209.05391».graphCircuit`:
  data edge qubits, vertex auxiliary qubits, detection CNOTs, and correction Toffolis for any
  finite simple graph `G`.
- `Papers.«arxiv-2209.05391».graphCircuit_gate_counts`,
  `Papers.«arxiv-2209.05391».graphDetectGates_commute`,
  `Papers.«arxiv-2209.05391».graphCorrectGates_commute`,
  `Papers.«arxiv-2209.05391».graphCircuit_isPurification`: gate counts, intra-stage
  commutativity, and `(r + s, s, 1)` purification correctness.
- `Papers.«arxiv-2209.05391».edgeColoringSchedule`,
  `Papers.«arxiv-2209.05391».exists_schedule_chromaticNumber`,
  `Papers.«arxiv-2209.05391».exists_schedule_vizing`: depth `3 * C` schedule from any proper
  `C`-edge coloring, giving depth `3 * χ_e(G) ≤ 3 * (Δ(G) + 1)` via Vizing's theorem.
- `Papers.«arxiv-2209.05391».card_completeGraphQubits`,
  `Papers.«arxiv-2209.05391».completeGraphCircuit_isPurification`, and explicit weight-2 failure
  modes on `K_2`, `K_3`, and `K_4`.

## Source correspondence

- `purification.tex` (`arXiv:2209.05391`):
  - Section 3.2 (`sec:graphs`, lines 447–531): general graph construction, gate counts,
    commutativity, proper edge-coloring depth `3 * χ_e(G)`, `K_r` parameters, and failure modes
    (`fig:edge-graph`, `fig:k3`, `fig:k4`).

## Source notes

None.
-/

public section

namespace Papers.arxiv_2209_05391

/-! ### General graph purification circuit -/

section GraphConstruction

variable {V : Type*} (G : SimpleGraph V)

/-- Nominated output qubits of the graph construction, consisting of all edge data qubits. -/
@[expose] def edgeOutputs [Fintype G.edgeSet] [DecidableEq V] : Finset (V ⊕ G.edgeSet) :=
  Finset.univ.image Sum.inr

theorem edgeOutputs_def [Fintype G.edgeSet] [DecidableEq V] :
    edgeOutputs G = Finset.univ.image Sum.inr := rfl

@[simp] theorem mem_edgeOutputs_iff [Fintype G.edgeSet] [DecidableEq V] (q : V ⊕ G.edgeSet) :
    q ∈ edgeOutputs G ↔ ∃ e : G.edgeSet, q = Sum.inr e := by
  simp [edgeOutputs_def, eq_comm]

theorem sum_inr_mem_edgeOutputs [Fintype G.edgeSet] [DecidableEq V] (e : G.edgeSet) :
    Sum.inr e ∈ edgeOutputs G := by simp

theorem sum_inl_notMem_edgeOutputs [Fintype G.edgeSet] [DecidableEq V] (v : V) :
    Sum.inl v ∉ edgeOutputs G := by simp

@[simp] theorem card_edgeOutputs [Fintype G.edgeSet] [DecidableEq V] :
    (edgeOutputs G).card = Fintype.card G.edgeSet := by
  rw [edgeOutputs_def, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ]

theorem card_graphQubits [Fintype V] [Fintype G.edgeSet] :
    Fintype.card (V ⊕ G.edgeSet) = Fintype.card V + Fintype.card G.edgeSet :=
  Fintype.card_sum

/-- Set of edges of `G` incident to a vertex `v`. -/
@[expose] def incEdges [Fintype G.edgeSet] [DecidableEq V] (v : V) : Finset G.edgeSet :=
  Finset.univ.filter fun e ↦ v ∈ e.1

theorem incEdges_def [Fintype G.edgeSet] [DecidableEq V] (v : V) :
    incEdges G v = Finset.univ.filter fun e ↦ v ∈ e.1 := rfl

@[simp] theorem mem_incEdges_iff [Fintype G.edgeSet] [DecidableEq V] {v : V} {e : G.edgeSet} :
    e ∈ incEdges G v ↔ v ∈ e.1 := by
  simp [incEdges_def]

private lemma edge_out_ne (e : G.edgeSet) : e.1.out.1 ≠ e.1.out.2 :=
  G.ne_of_adj ((SimpleGraph.mem_edgeSet G).1 (by rw [Sym2.mk_fst_out_snd_out]; exact e.2))

/-- Detection CNOT gate associated with an oriented dart `d`. -/
def dartDetectGate (d : G.Dart) : Gate (V ⊕ G.edgeSet) :=
  Gate.cnot (Sum.inr ⟨d.edge, d.edge_mem⟩) (Sum.inl d.fst) (by simp)

@[simp] theorem dartDetectGate_target (d : G.Dart) :
    (dartDetectGate G d).target = Sum.inl d.fst := by rfl
@[simp] theorem dartDetectGate_support [DecidableEq V] (d : G.Dart) :
    (dartDetectGate G d).support = {Sum.inr ⟨d.edge, d.edge_mem⟩, Sum.inl d.fst} := by rfl
@[simp] theorem dartDetectGate_isCNOT (d : G.Dart) : (dartDetectGate G d).isCNOT = true := by rfl
@[simp] theorem dartDetectGate_isToffoli (d : G.Dart) :
    (dartDetectGate G d).isToffoli = false := by rfl

/-- Correction Toffoli gate associated with an edge `e`. -/
noncomputable def edgeCorrectGate (e : G.edgeSet) : Gate (V ⊕ G.edgeSet) :=
  Gate.toffoli (Sum.inl e.1.out.1) (Sum.inl e.1.out.2) (Sum.inr e)
    (fun h ↦ edge_out_ne G e (Sum.inl.inj h)) (by simp) (by simp)

@[simp] theorem gatePerm_edgeCorrectGate_apply_target [DecidableEq V] (e : G.edgeSet)
    (y : (V ⊕ G.edgeSet) → ZMod 2) :
    gatePerm (edgeCorrectGate G e) y (Sum.inr e) =
      y (Sum.inr e) + y (Sum.inl e.1.out.1) * y (Sum.inl e.1.out.2) := by
  simp [edgeCorrectGate]

@[simp] theorem edgeCorrectGate_target (e : G.edgeSet) :
    (edgeCorrectGate G e).target = Sum.inr e := by rfl
@[simp] theorem edgeCorrectGate_support [DecidableEq V] (e : G.edgeSet) :
    (edgeCorrectGate G e).support = {Sum.inl e.1.out.1, Sum.inl e.1.out.2, Sum.inr e} := by rfl
@[simp] theorem edgeCorrectGate_isCNOT (e : G.edgeSet) :
    (edgeCorrectGate G e).isCNOT = false := by rfl
@[simp] theorem edgeCorrectGate_isToffoli (e : G.edgeSet) :
    (edgeCorrectGate G e).isToffoli = true := by rfl

/-- Detect-stage CNOT circuit of `G`, one CNOT per oriented dart. -/
noncomputable def graphDetectGates [Fintype G.Dart] : List (Gate (V ⊕ G.edgeSet)) :=
  (Finset.univ : Finset G.Dart).toList.map (dartDetectGate G)

theorem graphDetectGates_def [Fintype G.Dart] :
    graphDetectGates G = (Finset.univ : Finset G.Dart).toList.map (dartDetectGate G) := by rfl

/-- Correct-stage Toffoli circuit of `G`, one Toffoli per edge. -/
noncomputable def graphCorrectGates [Fintype G.edgeSet] : List (Gate (V ⊕ G.edgeSet)) :=
  (Finset.univ : Finset G.edgeSet).toList.map (edgeCorrectGate G)

theorem graphCorrectGates_def [Fintype G.edgeSet] :
    graphCorrectGates G =
      (Finset.univ : Finset G.edgeSet).toList.map (edgeCorrectGate G) := by
  rfl

/-- Full two-stage graph purification circuit of `G`. -/
noncomputable def graphCircuit [Fintype G.Dart] [Fintype G.edgeSet] :
    List (Gate (V ⊕ G.edgeSet)) :=
  graphDetectGates G ++ graphCorrectGates G

theorem graphCircuit_def [Fintype G.Dart] [Fintype G.edgeSet] :
    graphCircuit G = graphDetectGates G ++ graphCorrectGates G := by rfl

@[simp] theorem graphDetectGates_length [Fintype V] [DecidableRel G.Adj] :
    (graphDetectGates G).length = 2 * Fintype.card G.edgeSet := by
  classical
  rw [graphDetectGates_def, List.length_map, Finset.length_toList, Finset.card_univ,
    G.dart_card_eq_twice_card_edges, SimpleGraph.edgeFinset_card]

@[simp] theorem graphCorrectGates_length [Fintype G.edgeSet] :
    (graphCorrectGates G).length = Fintype.card G.edgeSet := by
  rw [graphCorrectGates_def, List.length_map, Finset.length_toList, Finset.card_univ]

theorem graphDetectGates_all_cnot [Fintype G.Dart] :
    ∀ g ∈ graphDetectGates G, g.isCNOT = true := by
  rintro g hg; rw [graphDetectGates_def, List.mem_map] at hg; rcases hg with ⟨d, _, rfl⟩; simp

theorem graphCorrectGates_all_toffoli [Fintype G.edgeSet] :
    ∀ g ∈ graphCorrectGates G, g.isToffoli = true := by
  rintro g hg; rw [graphCorrectGates_def, List.mem_map] at hg; rcases hg with ⟨e, _, rfl⟩; simp

theorem graphCircuit_gate_counts [Fintype V] [DecidableRel G.Adj] :
    (graphCircuit G).countP Gate.isCNOT = 2 * Fintype.card G.edgeSet ∧
      (graphCircuit G).countP Gate.isToffoli = Fintype.card G.edgeSet := by
  have hc1 := List.countP_eq_length.mpr (graphDetectGates_all_cnot G)
  have hc2 : (graphCorrectGates G).countP Gate.isCNOT = 0 :=
    List.countP_eq_zero.2 fun g hg ↦ by
      have := graphCorrectGates_all_toffoli G g hg; cases g <;> simp_all
  have ht1 : (graphDetectGates G).countP Gate.isToffoli = 0 :=
    List.countP_eq_zero.2 fun g hg ↦ by
      have := graphDetectGates_all_cnot G g hg; cases g <;> simp_all
  have ht2 := List.countP_eq_length.mpr (graphCorrectGates_all_toffoli G)
  rw [graphCircuit_def, List.countP_append, List.countP_append, hc1, hc2, ht1, ht2,
    graphDetectGates_length, graphCorrectGates_length]
  omega

/-- Every pair of gates in `graphDetectGates G` commutes. -/
theorem graphDetectGates_commute [Fintype G.Dart] [DecidableEq V] :
    ∀ g₁ ∈ graphDetectGates G, ∀ g₂ ∈ graphDetectGates G,
      Commute (gatePerm g₁) (gatePerm g₂) := by
  intro g₁ hg₁ g₂ hg₂
  rw [graphDetectGates_def, List.mem_map] at hg₁ hg₂
  rcases hg₁ with ⟨d₁, _, rfl⟩
  rcases hg₂ with ⟨d₂, _, rfl⟩
  by_cases h : d₁.fst = d₂.fst
  · exact gatePerm_commute_of_targets_disjoint (Or.inr (by simp [h])) (Or.inr (by simp [h]))
  · exact gatePerm_commute_of_targets_disjoint
      (Or.inl (by simp [h])) (Or.inl (by simp [Ne.symm h]))

/-- Every pair of gates in `graphCorrectGates G` commutes. -/
theorem graphCorrectGates_commute [Fintype G.edgeSet] [DecidableEq V] :
    ∀ g₁ ∈ graphCorrectGates G, ∀ g₂ ∈ graphCorrectGates G,
      Commute (gatePerm g₁) (gatePerm g₂) := by
  intro g₁ hg₁ g₂ hg₂
  rw [graphCorrectGates_def, List.mem_map] at hg₁ hg₂
  rcases hg₁ with ⟨e₁, _, rfl⟩
  rcases hg₂ with ⟨e₂, _, rfl⟩
  by_cases h : e₁ = e₂
  · exact gatePerm_commute_of_targets_disjoint (Or.inr (by simp [h])) (Or.inr (by simp [h]))
  · exact gatePerm_commute_of_targets_disjoint
      (Or.inl (by simp [h])) (Or.inl (by simp [Ne.symm h]))

private lemma circuitPerm_map_cnot_edge_inr [DecidableEq V] {α : Type*} (l : List α)
    (toEdge : α → G.edgeSet) (toVert : α → V) (x : (V ⊕ G.edgeSet) → ZMod 2) (e : G.edgeSet) :
    circuitPerm (l.map fun a ↦ Gate.cnot (Sum.inr (toEdge a)) (Sum.inl (toVert a)) (by simp))
      x (Sum.inr e) = x (Sum.inr e) := by
  induction l generalizing x with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, circuitPerm_cons_apply, ih]
    exact gatePerm_apply_of_ne_target _ x (by simp)

private lemma circuitPerm_map_cnot_edge_inl [DecidableEq V] {α : Type*} [DecidableEq α]
    (l : List α) (hl : l.Nodup) (toEdge : α → G.edgeSet) (toVert : α → V)
    (x : (V ⊕ G.edgeSet) → ZMod 2) (v : V) :
    circuitPerm (l.map fun a ↦ Gate.cnot (Sum.inr (toEdge a)) (Sum.inl (toVert a)) (by simp))
      x (Sum.inl v) =
      x (Sum.inl v) + ∑ a ∈ l.toFinset with toVert a = v, x (Sum.inr (toEdge a)) := by
  induction l generalizing x with
  | nil => simp
  | cons a as ih =>
    have hnd := List.nodup_cons.1 hl
    let g := Gate.cnot (Sum.inr (toEdge a)) (Sum.inl (toVert a)) (by simp)
    have hcongr : (∑ a' ∈ as.toFinset with toVert a' = v, (gatePerm g x) (Sum.inr (toEdge a'))) =
        ∑ a' ∈ as.toFinset with toVert a' = v, x (Sum.inr (toEdge a')) :=
      Finset.sum_congr rfl fun _ _ ↦ gatePerm_apply_of_ne_target g x (by simp [g])
    have hf : (a :: as).toFinset.filter (fun a' ↦ toVert a' = v) =
        if toVert a = v then insert a (as.toFinset.filter fun a' ↦ toVert a' = v)
        else as.toFinset.filter fun a' ↦ toVert a' = v := by
      ext a'; simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert]; grind
    simp only [List.map_cons, circuitPerm_cons_apply, ih hnd.2]
    rw [hcongr, hf]
    by_cases hav : toVert a = v
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hav)), Finset.sum_insert (by simp [hnd.1]),
        hav]
      simp [add_assoc]
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hav h)),
        gatePerm_apply_of_ne_target g x (by simp [g, Ne.symm hav])]

/-- Exact coordinate evaluation of `graphDetectGates G` on edge qubits (preserved unchanged). -/
@[simp] theorem circuitPerm_graphDetectGates_apply_inr [Fintype G.Dart] [DecidableEq V]
    (x : (V ⊕ G.edgeSet) → ZMod 2) (e : G.edgeSet) :
    circuitPerm (graphDetectGates G) x (Sum.inr e) = x (Sum.inr e) :=
  circuitPerm_map_cnot_edge_inr G _ (fun d : G.Dart ↦ ⟨d.edge, d.edge_mem⟩) (fun d ↦ d.fst) x e

/-- Exact coordinate evaluation of `graphDetectGates G` on vertex qubits. -/
theorem circuitPerm_graphDetectGates_apply_inl [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    (x : (V ⊕ G.edgeSet) → ZMod 2) (v : V) :
    circuitPerm (graphDetectGates G) x (Sum.inl v) =
      x (Sum.inl v) + ∑ e ∈ incEdges G v, x (Sum.inr e) := by
  have hfin : (Finset.univ : Finset G.Dart).toList.toFinset = Finset.univ := by ext d; simp
  rw [graphDetectGates_def, show (Finset.univ : Finset G.Dart).toList.map (dartDetectGate G) =
      (Finset.univ : Finset G.Dart).toList.map (fun d ↦ Gate.cnot (Sum.inr ⟨d.edge, d.edge_mem⟩)
        (Sum.inl d.fst) (by simp)) from rfl,
    circuitPerm_map_cnot_edge_inl G _ (Finset.nodup_toList _) _ _ x v, hfin]
  congr 1
  refine Finset.sum_bij (fun d _ ↦ ⟨d.edge, d.edge_mem⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    rw [mem_incEdges_iff, ← hd]
    exact Sym2.mem_mk_left d.fst d.snd
  · intro d₁ hd₁ d₂ hd₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd₁ hd₂
    rcases (SimpleGraph.dart_edge_eq_iff d₁ d₂).1 (congrArg Subtype.val heq) with h | h
    · exact h
    · exact False.elim (d₂.fst_ne_snd (hd₂.symm ▸ hd₁ ▸
        congrArg (fun d : G.Dart ↦ d.toProd.1) h))
  · intro e he
    rw [mem_incEdges_iff] at he
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.1 he
    exact ⟨⟨(v, w), (SimpleGraph.mem_edgeSet G).1 (hw ▸ e.2)⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, Subtype.ext hw.symm⟩

private lemma circuitPerm_map_edgeCorrectGate_inl [DecidableEq V]
    (l : List G.edgeSet) (y : (V ⊕ G.edgeSet) → ZMod 2) (v : V) :
    circuitPerm (l.map (edgeCorrectGate G)) y (Sum.inl v) = y (Sum.inl v) := by
  induction l generalizing y with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, circuitPerm_cons_apply, ih]
    exact gatePerm_apply_of_ne_target (edgeCorrectGate G e) y (by simp)

private lemma circuitPerm_map_edgeCorrectGate_inr [DecidableEq V]
    (l : List G.edgeSet) (hl : l.Nodup) (y : (V ⊕ G.edgeSet) → ZMod 2) (e : G.edgeSet) :
    circuitPerm (l.map (edgeCorrectGate G)) y (Sum.inr e) =
      y (Sum.inr e) + if e ∈ l then y (Sum.inl e.1.out.1) * y (Sum.inl e.1.out.2) else 0 := by
  induction l generalizing y with
  | nil => simp
  | cons e' es ih =>
    have hnodup := List.nodup_cons.1 hl
    have hcongr_in : ∀ (a b : V),
        (gatePerm (edgeCorrectGate G e') y) (Sum.inl a) *
          (gatePerm (edgeCorrectGate G e') y) (Sum.inl b) = y (Sum.inl a) * y (Sum.inl b) :=
      fun a b ↦ by
        rw [gatePerm_apply_of_ne_target (edgeCorrectGate G e') y (by simp),
          gatePerm_apply_of_ne_target (edgeCorrectGate G e') y (by simp)]
    simp only [List.map_cons, circuitPerm_cons_apply, ih hnodup.2, hcongr_in]
    by_cases he : e = e'
    · subst he; simp [edgeCorrectGate, hnodup.1]
    · simp only [List.mem_cons, he, false_or]
      rw [gatePerm_apply_of_ne_target (edgeCorrectGate G e') y (by simp [he])]

/-- Exact coordinate evaluation of `graphCorrectGates G` on vertex qubits
(preserved unchanged). -/
@[simp] theorem circuitPerm_graphCorrectGates_apply_inl [Fintype G.edgeSet] [DecidableEq V]
    (y : (V ⊕ G.edgeSet) → ZMod 2) (v : V) :
    circuitPerm (graphCorrectGates G) y (Sum.inl v) = y (Sum.inl v) :=
  circuitPerm_map_edgeCorrectGate_inl G _ y v

/-- Exact coordinate evaluation of `graphCorrectGates G` on edge qubits. -/
theorem circuitPerm_graphCorrectGates_apply_inr [Fintype G.edgeSet] [DecidableEq V]
    (y : (V ⊕ G.edgeSet) → ZMod 2) (e : G.edgeSet) :
    circuitPerm (graphCorrectGates G) y (Sum.inr e) =
      y (Sum.inr e) + y (Sum.inl e.1.out.1) * y (Sum.inl e.1.out.2) := by
  rw [graphCorrectGates_def, circuitPerm_map_edgeCorrectGate_inr G _ (Finset.nodup_toList _) y e]
  simp

/-- Coordinate evaluation of `graphCorrectGates G` on an edge via endpoints `s(u, v) = e.1`. -/
theorem circuitPerm_graphCorrectGates_apply_inr_of_mk [Fintype G.edgeSet] [DecidableEq V]
    (y : (V ⊕ G.edgeSet) → ZMod 2) (e : G.edgeSet) {u v : V} (huv : s(u, v) = e.1) :
    circuitPerm (graphCorrectGates G) y (Sum.inr e) =
      y (Sum.inr e) + y (Sum.inl u) * y (Sum.inl v) := by
  rw [circuitPerm_graphCorrectGates_apply_inr]
  have hsym : s(e.1.out.1, e.1.out.2) = s(u, v) := (Sym2.mk_fst_out_snd_out e.1).trans huv.symm
  rw [Sym2.eq_iff] at hsym
  rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, mul_comm]

/-- Full graph circuit evaluation on vertex qubits. -/
@[simp] theorem circuitPerm_graphCircuit_apply_inl [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] (x : (V ⊕ G.edgeSet) → ZMod 2) (v : V) :
    circuitPerm (graphCircuit G) x (Sum.inl v) =
      x (Sum.inl v) + ∑ e ∈ incEdges G v, x (Sum.inr e) := by
  rw [graphCircuit_def, circuitPerm_append, Equiv.Perm.mul_apply,
    circuitPerm_graphCorrectGates_apply_inl, circuitPerm_graphDetectGates_apply_inl]

/-- Full graph circuit evaluation on an edge expressed via explicit endpoints `s(u, v) = e.1`. -/
theorem circuitPerm_graphCircuit_apply_inr_of_mk [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    (x : (V ⊕ G.edgeSet) → ZMod 2) (e : G.edgeSet) {u v : V} (huv : s(u, v) = e.1) :
    circuitPerm (graphCircuit G) x (Sum.inr e) =
      x (Sum.inr e) +
        (circuitPerm (graphDetectGates G) x (Sum.inl u)) *
          (circuitPerm (graphDetectGates G) x (Sum.inl v)) := by
  rw [graphCircuit_def, circuitPerm_append, Equiv.Perm.mul_apply,
    circuitPerm_graphCorrectGates_apply_inr_of_mk G _ e huv,
    circuitPerm_graphDetectGates_apply_inr]

private lemma sum_incEdges_of_single_edge [Fintype G.edgeSet] [DecidableEq V]
    (x : (V ⊕ G.edgeSet) → ZMod 2) (e₀ : G.edgeSet) (v : V)
    (honly : ∀ e : G.edgeSet, x (Sum.inr e) ≠ 0 → e = e₀) (hx : x (Sum.inr e₀) = 1) :
    (∑ e ∈ incEdges G v, x (Sum.inr e)) = if v ∈ e₀.1 then 1 else 0 := by
  have hsub : ∀ e ∈ incEdges G v, e ≠ e₀ → x (Sum.inr e) = 0 := fun e _ hne ↦ by
    by_contra hnz; exact hne (honly e hnz)
  by_cases hv : v ∈ e₀.1
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hv)), Finset.sum_eq_single e₀
      (fun e he hne ↦ hsub e he hne) (fun hnot ↦ False.elim (hnot (by simpa using hv))), hx]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hv h))]
    exact Finset.sum_eq_zero fun e he ↦ hsub e he fun heq ↦ hv (heq ▸ (mem_incEdges_iff G).1 he)

private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact False.elim (ha rfl)
  · rfl

/-- For any finite simple graph `G` with `r` vertices and `s` edges, `graphCircuit G` is an
`(r + s, s, 1)` purification circuit on `edgeOutputs G`. -/
theorem graphCircuit_isPurification [Fintype V] [DecidableRel G.Adj] [DecidableEq V] :
    IsPurificationPerm (edgeOutputs G) 1 (circuitPerm (graphCircuit G)) := by
  rw [isPurificationPerm_def]
  intro x hx q hq
  rw [mem_edgeOutputs_iff] at hq
  rcases hq with ⟨e, rfl⟩
  rw [circuitPerm_graphCircuit_apply_inr_of_mk G x e (Sym2.mk_fst_out_snd_out e.1)]
  set u := e.1.out.1
  set v := e.1.out.2
  have huv : u ≠ v := edge_out_ne G e
  by_cases hx0 : ∀ i, x i = 0
  · have hz : x = 0 := funext hx0
    subst hz; simp
  · push Not at hx0
    obtain ⟨q₀, hq₀⟩ := hx0
    have hq₀_mem : q₀ ∈ Finset.univ.filter fun i : V ⊕ G.edgeSet ↦ x i ≠ 0 :=
      Finset.mem_filter.2 ⟨Finset.mem_univ q₀, hq₀⟩
    have huniq : ∀ i, x i ≠ 0 → i = q₀ := fun i hi ↦ by
      by_contra hne
      have hle : 2 ≤ (Finset.univ.filter fun j : V ⊕ G.edgeSet ↦ x j ≠ 0).card :=
        Finset.one_lt_card.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩, q₀, hq₀_mem, hne⟩
      exact absurd (le_trans hle hx) (by decide)
    cases q₀ with
    | inl w =>
      have hedge0 : ∀ e' : G.edgeSet, x (Sum.inr e') = 0 := fun e' ↦ by
        by_contra hnz; exact Sum.inr_ne_inl (huniq (Sum.inr e') hnz)
      have hdet : ∀ z : V, circuitPerm (graphDetectGates G) x (Sum.inl z) = x (Sum.inl z) :=
        fun z ↦ by rw [circuitPerm_graphDetectGates_apply_inl]; simp [hedge0]
      rw [hedge0 e, hdet u, hdet v, zero_add]
      have hzero_uv : x (Sum.inl u) = 0 ∨ x (Sum.inl v) = 0 := by
        by_cases huw : u = w
        · right; by_contra hnz; exact huv (huw.trans (Sum.inl.inj (huniq (Sum.inl v) hnz)).symm)
        · left; by_contra hnz; exact huw (Sum.inl.inj (huniq (Sum.inl u) hnz))
      rcases hzero_uv with h | h <;> simp [h]
    | inr e₀ =>
      have hv0 : ∀ z : V, x (Sum.inl z) = 0 := fun z ↦ by
        by_contra hnz; exact Sum.inl_ne_inr (huniq (Sum.inl z) hnz)
      have he₀_one : x (Sum.inr e₀) = 1 := zmod2_eq_one_of_ne_zero hq₀
      have honly : ∀ e' : G.edgeSet, x (Sum.inr e') ≠ 0 → e' = e₀ := fun e' hnz ↦
        Sum.inr.inj (huniq (Sum.inr e') hnz)
      have hdet : ∀ z : V,
          circuitPerm (graphDetectGates G) x (Sum.inl z) = if z ∈ e₀.1 then 1 else 0 :=
        fun z ↦ by
          rw [circuitPerm_graphDetectGates_apply_inl, hv0 z, zero_add]
          exact sum_incEdges_of_single_edge G x e₀ z honly he₀_one
      rw [hdet u, hdet v]
      by_cases he : e = e₀
      · subst he
        have hu : u ∈ e.1 := Sym2.out_fst_mem e.1
        have hv : v ∈ e.1 := Sym2.out_snd_mem e.1
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hv)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hu)), he₀_one]
        decide
      · have hxe0 : x (Sum.inr e) = 0 := by by_contra hnz; exact he (honly e hnz)
        have hnot_both : ¬ (u ∈ e₀.1 ∧ v ∈ e₀.1) := fun ⟨hu_mem, hv_mem⟩ ↦
          he <| Subtype.ext <|
            ((Sym2.mem_and_mem_iff huv).1 ⟨hu_mem, hv_mem⟩).trans
              (Sym2.mk_fst_out_snd_out e.1) |>.symm
        rw [hxe0, zero_add]
        by_cases hu_mem : u ∈ e₀.1 <;> by_cases hv_mem : v ∈ e₀.1
        · exact False.elim (hnot_both ⟨hu_mem, hv_mem⟩)
        · simp [hu_mem, hv_mem]
        · simp [hu_mem, hv_mem]
        · simp [hu_mem, hv_mem]

/-- `IsNKEPurification` packaging of `graphCircuit G` via any qubit numbering equivalence. -/
theorem graphCircuit_isNKEPurification [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    (eqv : V ⊕ G.edgeSet ≃ Fin (Fintype.card V + Fintype.card G.edgeSet)) :
    IsNKEPurification (Fintype.card V + Fintype.card G.edgeSet) (Fintype.card G.edgeSet) 1
      ((edgeOutputs G).map eqv.toEmbedding) (mapCircuit eqv.toEmbedding (graphCircuit G)) := by
  rw [isNKEPurification_def]
  refine ⟨by rw [Finset.card_map, card_edgeOutputs], ?_⟩
  rw [isPurificationPerm_def]
  intro x hx q hq
  rw [Finset.mem_map] at hq
  rcases hq with ⟨q₀, hq₀, rfl⟩
  have hcomp := congrFun (circuitPerm_mapCircuit_apply_comp eqv.toEmbedding (graphCircuit G) x) q₀
  dsimp only [Function.comp_apply] at hcomp
  rw [hcomp]
  have hcard : hammingNorm (x ∘ eqv) ≤ hammingNorm x := by
    simp only [hammingNorm]
    refine Finset.card_le_card_of_injOn eqv (fun i hi ↦ ?_) (fun a _ b _ h ↦ eqv.injective h)
    simpa using hi
  exact (isPurificationPerm_def _ _ _).1 (graphCircuit_isPurification G) (x ∘ eqv)
    (le_trans hcard hx) q₀ hq₀

end GraphConstruction

/-! ### Scheduling via proper edge colorings and Vizing's theorem -/

section EdgeColoringSchedule

variable {V : Type*} (G : SimpleGraph V)

private noncomputable def colorEdges [Fintype G.edgeSet] {C : ℕ} (c : G.EdgeLabeling (Fin C))
    (k : Fin C) : List G.edgeSet := by
  classical
  exact (Finset.univ.filter fun e ↦ c e = k).toList

private noncomputable def colorDetectRound1 [Fintype G.edgeSet] {C : ℕ}
    (c : G.EdgeLabeling (Fin C)) (k : Fin C) : List (Gate (V ⊕ G.edgeSet)) :=
  (colorEdges G c k).map fun e ↦ Gate.cnot (Sum.inr e) (Sum.inl e.1.out.1) (by simp)

private noncomputable def colorDetectRound2 [Fintype G.edgeSet] {C : ℕ}
    (c : G.EdgeLabeling (Fin C)) (k : Fin C) : List (Gate (V ⊕ G.edgeSet)) :=
  (colorEdges G c k).map fun e ↦ Gate.cnot (Sum.inr e) (Sum.inl e.1.out.2) (by simp)

private noncomputable def colorCorrectRound [Fintype G.edgeSet] {C : ℕ}
    (c : G.EdgeLabeling (Fin C)) (k : Fin C) : List (Gate (V ⊕ G.edgeSet)) :=
  (colorEdges G c k).map (edgeCorrectGate G)

private lemma disjoint_endpoints_of_same_color {C : ℕ} {c : G.EdgeLabeling (Fin C)}
    (hc : G.IsProperEdgeColoring c) {e₁ e₂ : G.edgeSet} (hne : e₁ ≠ e₂)
    (hcol : c e₁ = c e₂) : ∀ v, v ∈ e₁.1 → v ∉ e₂.1 :=
  fun v hv₁ hv₂ ↦ hc (SimpleGraph.lineGraph_adj_iff_exists.2 ⟨hne, v, hv₁, hv₂⟩) hcol

private lemma colorEdges_nodup [Fintype G.edgeSet] {C : ℕ} (c : G.EdgeLabeling (Fin C))
    (k : Fin C) : (colorEdges G c k).Nodup := by
  classical
  rw [colorEdges]
  exact Finset.nodup_toList _

private lemma mem_colorEdges_iff [Fintype G.edgeSet] {C : ℕ} (c : G.EdgeLabeling (Fin C))
    (k : Fin C) (e : G.edgeSet) : e ∈ colorEdges G c k ↔ c e = k := by
  classical
  simp [colorEdges]

private lemma pairwise_map_disjoint {α ι : Type*} [DecidableEq ι] (l : List α) (hl : l.Nodup)
    (f : α → Gate ι) (hf : ∀ a₁ ∈ l, ∀ a₂ ∈ l, a₁ ≠ a₂ → Disjoint (f a₁).support (f a₂).support) :
    (l.map f).Pairwise (fun g₁ g₂ ↦ Disjoint g₁.support g₂.support) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have hnd := List.nodup_cons.1 hl
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨?_, ih hnd.2 fun x hx y hy ↦ hf x (by simp [hx]) y (by simp [hy])⟩
    intro g hg
    rw [List.mem_map] at hg
    rcases hg with ⟨b, hb, rfl⟩
    exact hf a (by simp) b (by simp [hb]) fun heq ↦ hnd.1 (heq ▸ hb)

private lemma same_color_ne_of_mem [Fintype G.edgeSet] {C : ℕ} {c : G.EdgeLabeling (Fin C)}
    (hc : G.IsProperEdgeColoring c) {k : Fin C} {e₁ e₂ : G.edgeSet}
    (he₁ : e₁ ∈ colorEdges G c k) (he₂ : e₂ ∈ colorEdges G c k) (hne : e₁ ≠ e₂)
    {u w : V} (hu : u ∈ e₁.1) (hw : w ∈ e₂.1) : u ≠ w := fun heq ↦
  disjoint_endpoints_of_same_color G hc hne
    (((mem_colorEdges_iff G c k e₁).1 he₁).trans ((mem_colorEdges_iff G c k e₂).1 he₂).symm)
    u hu (heq ▸ hw)

/-- Parallel schedule of depth `3 * C` constructed from any proper `C`-edge coloring `c` of `G`:
first `2 * C` detect rounds (two CNOT rounds per color), followed by `C` correct rounds. -/
noncomputable def edgeColoringSchedule [Fintype G.edgeSet] [DecidableEq V]
    {C : ℕ} (c : G.EdgeLabeling (Fin C)) (hc : G.IsProperEdgeColoring c) :
    ParallelSchedule (V ⊕ G.edgeSet) where
  rounds :=
    ((List.finRange C).flatMap fun k ↦ [colorDetectRound1 G c k, colorDetectRound2 G c k]) ++
      (List.finRange C).map (colorCorrectRound G c)
  disjoint_rounds := by
    intro r hr
    rw [List.mem_append] at hr
    rcases hr with hr | hr
    · rw [List.mem_flatMap] at hr
      rcases hr with ⟨k, _, hrk⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrk
      rcases hrk with rfl | rfl
      · refine pairwise_map_disjoint _ (colorEdges_nodup G c k) _ fun e₁ he₁ e₂ he₂ hne ↦ ?_
        have h1 := same_color_ne_of_mem G hc he₁ he₂ hne
          (Sym2.out_fst_mem e₁.1) (Sym2.out_fst_mem e₂.1)
        simp [hne.symm, h1.symm]
      · refine pairwise_map_disjoint _ (colorEdges_nodup G c k) _ fun e₁ he₁ e₂ he₂ hne ↦ ?_
        have h2 := same_color_ne_of_mem G hc he₁ he₂ hne
          (Sym2.out_snd_mem e₁.1) (Sym2.out_snd_mem e₂.1)
        simp [hne.symm, h2.symm]
    · rw [List.mem_map] at hr
      rcases hr with ⟨k, _, rfl⟩
      refine pairwise_map_disjoint _ (colorEdges_nodup G c k) _ fun e₁ he₁ e₂ he₂ hne ↦ ?_
      have h : ∀ {u w : V}, u ∈ e₁.1 → w ∈ e₂.1 → u ≠ w :=
        fun hu hw ↦ same_color_ne_of_mem G hc he₁ he₂ hne hu hw
      simp [hne.symm, (h (Sym2.out_fst_mem e₁.1) (Sym2.out_fst_mem e₂.1)).symm,
        (h (Sym2.out_fst_mem e₁.1) (Sym2.out_snd_mem e₂.1)).symm,
        (h (Sym2.out_snd_mem e₁.1) (Sym2.out_fst_mem e₂.1)).symm,
        (h (Sym2.out_snd_mem e₁.1) (Sym2.out_snd_mem e₂.1)).symm]

@[simp] theorem edgeColoringSchedule_depth [Fintype G.edgeSet] [DecidableEq V]
    {C : ℕ} (c : G.EdgeLabeling (Fin C)) (hc : G.IsProperEdgeColoring c) :
    (edgeColoringSchedule G c hc).depth = 3 * C := by
  rw [ParallelSchedule.depth_def, edgeColoringSchedule, List.length_append, List.length_map,
    List.length_finRange]
  have hflat : ((List.finRange C).flatMap fun k ↦
      [colorDetectRound1 G c k, colorDetectRound2 G c k]).length = 2 * C := by
    rw [List.length_flatMap]
    simp [List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
  rw [hflat]
  omega

/-- The `3 * C`-round schedule realizes the exact same permutation as `graphCircuit G`. -/
theorem circuitPerm_edgeColoringSchedule [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    {C : ℕ} (c : G.EdgeLabeling (Fin C)) (hc : G.IsProperEdgeColoring c) :
    circuitPerm (edgeColoringSchedule G c hc).toCircuit = circuitPerm (graphCircuit G) := by
  classical
  let col : G.edgeSet → Fin C := fun e ↦ c e
  have hcol_iff : ∀ k e, e ∈ colorEdges G c k ↔ col e = k := mem_colorEdges_iff G c
  have hpair_inr : ∀ (k : Fin C) (x : (V ⊕ G.edgeSet) → ZMod 2) (e : G.edgeSet),
      circuitPerm (colorDetectRound1 G c k ++ colorDetectRound2 G c k) x (Sum.inr e) =
        x (Sum.inr e) := fun k x e ↦ by
    rw [circuitPerm_append, Equiv.Perm.mul_apply, colorDetectRound2,
      circuitPerm_map_cnot_edge_inr, colorDetectRound1, circuitPerm_map_cnot_edge_inr]
  have hpair_inl : ∀ (k : Fin C) (x : (V ⊕ G.edgeSet) → ZMod 2) (v : V),
      circuitPerm (colorDetectRound1 G c k ++ colorDetectRound2 G c k) x (Sum.inl v) =
        x (Sum.inl v) + ∑ e ∈ incEdges G v with col e = k, x (Sum.inr e) := by
    intro k x v
    have hinr : ∀ e, circuitPerm (colorDetectRound1 G c k) x (Sum.inr e) = x (Sum.inr e) :=
      fun e ↦ circuitPerm_map_cnot_edge_inr G _ id _ x e
    rw [circuitPerm_append, Equiv.Perm.mul_apply, colorDetectRound2,
      circuitPerm_map_cnot_edge_inl G _ (colorEdges_nodup G c k),
      Finset.sum_congr rfl (fun e _ ↦ hinr e), colorDetectRound1,
      circuitPerm_map_cnot_edge_inl G _ (colorEdges_nodup G c k)]
    have hs1 : ((colorEdges G c k).toFinset.filter fun e ↦ e.1.out.1 = v) =
        (incEdges G v).filter fun e ↦ col e = k ∧ e.1.out.1 = v := by
      ext e
      simp only [Finset.mem_filter, List.mem_toFinset, hcol_iff, mem_incEdges_iff]
      exact ⟨fun ⟨hck, ho⟩ ↦ ⟨ho ▸ Sym2.out_fst_mem e.1, hck, ho⟩, fun ⟨_, hck, ho⟩ ↦ ⟨hck, ho⟩⟩
    have hs2 : ((colorEdges G c k).toFinset.filter fun e ↦ e.1.out.2 = v) =
        (incEdges G v).filter fun e ↦ col e = k ∧ e.1.out.2 = v := by
      ext e
      simp only [Finset.mem_filter, List.mem_toFinset, hcol_iff, mem_incEdges_iff]
      exact ⟨fun ⟨hck, ho⟩ ↦ ⟨ho ▸ Sym2.out_snd_mem e.1, hck, ho⟩, fun ⟨_, hck, ho⟩ ↦ ⟨hck, ho⟩⟩
    rw [hs1, hs2, add_assoc]
    congr 1
    have hdisj : Disjoint ((incEdges G v).filter fun e ↦ col e = k ∧ e.1.out.1 = v)
        ((incEdges G v).filter fun e ↦ col e = k ∧ e.1.out.2 = v) := by
      rw [Finset.disjoint_left]
      intro e h₁ h₂
      simp only [Finset.mem_filter] at h₁ h₂
      exact edge_out_ne G e (h₁.2.2.trans h₂.2.2.symm)
    rw [← Finset.sum_union hdisj]
    congr 1; ext e
    simp only [Finset.mem_union, Finset.mem_filter, mem_incEdges_iff]
    refine ⟨by rintro (⟨hv, hck, _⟩ | ⟨hv, hck, _⟩) <;> exact ⟨hv, hck⟩, fun ⟨hv, hck⟩ ↦ ?_⟩
    rcases Sym2.mem_iff.1 (by rwa [Sym2.mk_fst_out_snd_out] : v ∈ s(e.1.out.1, e.1.out.2))
      with h | h
    · exact Or.inl ⟨hv, hck, h.symm⟩
    · exact Or.inr ⟨hv, hck, h.symm⟩
  have hdet_list : ∀ (ks : List (Fin C)) (hks : ks.Nodup) (x : (V ⊕ G.edgeSet) → ZMod 2),
      (∀ e : G.edgeSet, circuitPerm
        ((ks.flatMap fun k ↦ [colorDetectRound1 G c k, colorDetectRound2 G c k]).flatten) x
          (Sum.inr e) = x (Sum.inr e)) ∧
      (∀ v : V, circuitPerm
        ((ks.flatMap fun k ↦ [colorDetectRound1 G c k, colorDetectRound2 G c k]).flatten) x
          (Sum.inl v) = x (Sum.inl v) + ∑ e ∈ incEdges G v with col e ∈ ks, x (Sum.inr e)) := by
    intro ks hks x
    induction ks generalizing x with
    | nil => simp
    | cons k ks ih =>
      have hnd := List.nodup_cons.1 hks
      have hflat : ((k :: ks).flatMap fun j ↦
          [colorDetectRound1 G c j, colorDetectRound2 G c j]).flatten =
          (colorDetectRound1 G c k ++ colorDetectRound2 G c k) ++
          (ks.flatMap fun j ↦ [colorDetectRound1 G c j, colorDetectRound2 G c j]).flatten := by
        simp [List.flatMap_cons]
      rw [hflat, circuitPerm_append]
      obtain ⟨ih_inr, ih_inl⟩ := ih hnd.2
        (circuitPerm (colorDetectRound1 G c k ++ colorDetectRound2 G c k) x)
      refine ⟨fun e ↦ (ih_inr e).trans (hpair_inr k x e), fun v ↦ ?_⟩
      simp only [Equiv.Perm.mul_apply]
      rw [ih_inl v, hpair_inl k x v,
        Finset.sum_congr rfl (fun e _ ↦ hpair_inr k x e), add_assoc]
      congr 1
      have hdisj : Disjoint ((incEdges G v).filter fun e ↦ col e = k)
          ((incEdges G v).filter fun e ↦ col e ∈ ks) := by
        rw [Finset.disjoint_left]
        intro e h₁ h₂
        simp only [Finset.mem_filter] at h₁ h₂
        exact hnd.1 (h₁.2 ▸ h₂.2)
      rw [← Finset.sum_union hdisj]
      congr 1; ext e
      simp only [Finset.mem_union, Finset.mem_filter, List.mem_cons]
      exact ⟨by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by simp [h2]⟩,
        fun ⟨h1, h2⟩ ↦ h2.elim (fun h ↦ Or.inl ⟨h1, h⟩) (fun h ↦ Or.inr ⟨h1, h⟩)⟩
  have hcor_list : ∀ (ks : List (Fin C)) (hks : ks.Nodup) (y : (V ⊕ G.edgeSet) → ZMod 2),
      (∀ v : V, circuitPerm ((ks.map (colorCorrectRound G c)).flatten) y (Sum.inl v) =
        y (Sum.inl v)) ∧
      (∀ e : G.edgeSet, circuitPerm ((ks.map (colorCorrectRound G c)).flatten) y (Sum.inr e) =
        y (Sum.inr e) +
          if col e ∈ ks then y (Sum.inl e.1.out.1) * y (Sum.inl e.1.out.2) else 0) := by
    intro ks hks y
    induction ks generalizing y with
    | nil => simp
    | cons k ks ih =>
      have hnd := List.nodup_cons.1 hks
      have hinl : ∀ v, circuitPerm (colorCorrectRound G c k) y (Sum.inl v) = y (Sum.inl v) :=
        fun v ↦ circuitPerm_map_edgeCorrectGate_inl G _ y v
      have hinr : ∀ e, circuitPerm (colorCorrectRound G c k) y (Sum.inr e) =
          y (Sum.inr e) +
            if col e = k then y (Sum.inl e.1.out.1) * y (Sum.inl e.1.out.2) else 0 :=
        fun e ↦ by
          rw [colorCorrectRound,
            circuitPerm_map_edgeCorrectGate_inr G _ (colorEdges_nodup G c k) y e]
          simp only [hcol_iff]
      simp only [List.map_cons, List.flatten_cons, circuitPerm_append]
      obtain ⟨ih_inl, ih_inr⟩ := ih hnd.2 (circuitPerm (colorCorrectRound G c k) y)
      refine ⟨fun v ↦ by simp [ih_inl v, hinl v], fun e ↦ ?_⟩
      simp only [Equiv.Perm.mul_apply, ih_inr e, hinl, hinr e, List.mem_cons]
      by_cases hcek : col e = k
      · subst hcek; simp [hnd.1]
      · simp [hcek]
  change circuitPerm ((((List.finRange C).flatMap fun k ↦
      [colorDetectRound1 G c k, colorDetectRound2 G c k]) ++
      (List.finRange C).map (colorCorrectRound G c)).flatten) = _
  rw [List.flatten_append, circuitPerm_append, graphCircuit_def, circuitPerm_append]
  ext x q
  simp only [Equiv.Perm.mul_apply]
  have hdet_eq : circuitPerm ((List.finRange C).flatMap fun k ↦
      [colorDetectRound1 G c k, colorDetectRound2 G c k]).flatten x =
      circuitPerm (graphDetectGates G) x := by
    ext q'
    obtain ⟨hd_inr, hd_inl⟩ := hdet_list (List.finRange C) (List.nodup_finRange C) x
    cases q' with
    | inl v =>
      rw [hd_inl v, circuitPerm_graphDetectGates_apply_inl]
      have hfilt : (incEdges G v).filter (fun e ↦ col e ∈ List.finRange C) = incEdges G v := by
        ext e; simp
      rw [hfilt]
    | inr e => rw [hd_inr e, circuitPerm_graphDetectGates_apply_inr]
  rw [hdet_eq]
  obtain ⟨hc_inl, hc_inr⟩ := hcor_list (List.finRange C) (List.nodup_finRange C)
    (circuitPerm (graphDetectGates G) x)
  cases q with
  | inl v => rw [hc_inl v, circuitPerm_graphCorrectGates_apply_inl]
  | inr e =>
    rw [hc_inr e, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (List.mem_finRange _))),
      circuitPerm_graphCorrectGates_apply_inr]

/-- Any `C`-coloring of the line graph `G.lineGraph` yields a depth-`3 * C` schedule realizing
`graphCircuit G`. -/
theorem exists_schedule_of_lineGraph_colorable [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    {C : ℕ} (hcol : G.lineGraph.Colorable C) :
    ∃ S : ParallelSchedule (V ⊕ G.edgeSet),
      S.depth = 3 * C ∧ circuitPerm S.toCircuit = circuitPerm (graphCircuit G) := by
  obtain ⟨c, hc⟩ := SimpleGraph.colorable_lineGraph_iff_exists_isProperEdgeColoring.1 hcol
  exact ⟨edgeColoringSchedule G c hc, edgeColoringSchedule_depth G c hc,
    circuitPerm_edgeColoringSchedule G c hc⟩

/-- Chromatic-index scheduling bound via Vizing's theorem: `graphCircuit G` can be scheduled in
`3 * χ_e(G) ≤ 3 * (Δ(G) + 1)` parallel rounds. -/
theorem exists_schedule_chromaticNumber [Fintype V] [DecidableRel G.Adj] [DecidableEq V] :
    ∃ S : ParallelSchedule (V ⊕ G.edgeSet),
      S.depth = 3 * G.lineGraph.chromaticNumber.toNat ∧
      (S.depth : ℕ∞) = 3 * G.lineGraph.chromaticNumber ∧
      S.depth ≤ 3 * (G.maxDegree + 1) ∧
      circuitPerm S.toCircuit = circuitPerm (graphCircuit G) := by
  have hle_viz : G.lineGraph.chromaticNumber ≤ G.maxDegree + 1 :=
    SimpleGraph.chromaticNumber_lineGraph_le_maxDegree_add_one G
  have hlt : G.lineGraph.chromaticNumber < ⊤ := lt_of_le_of_lt hle_viz (by simp)
  have hcoe : ((G.lineGraph.chromaticNumber.toNat : ℕ) : ℕ∞) = G.lineGraph.chromaticNumber :=
    ENat.natCast_toNat hlt.ne
  have hcol : G.lineGraph.Colorable G.lineGraph.chromaticNumber.toNat :=
    SimpleGraph.chromaticNumber_le_iff_colorable.1 (le_of_eq hcoe.symm)
  obtain ⟨S, hdepth, hperm⟩ := exists_schedule_of_lineGraph_colorable G hcol
  have hle_nat : G.lineGraph.chromaticNumber.toNat ≤ G.maxDegree + 1 :=
    Nat.cast_le.1 (by rw [hcoe]; exact hle_viz)
  refine ⟨S, hdepth, ?_, ?_, hperm⟩
  · rw [hdepth, Nat.cast_mul, Nat.cast_ofNat, hcoe]
  · rw [hdepth]; omega

/-- Vizing depth bound: `graphCircuit G` admits a parallel schedule of depth at most
`3 * (G.maxDegree + 1)`. -/
theorem exists_schedule_vizing [Fintype V] [DecidableRel G.Adj] [DecidableEq V] :
    ∃ S : ParallelSchedule (V ⊕ G.edgeSet),
      S.depth ≤ 3 * (G.maxDegree + 1) ∧
        circuitPerm S.toCircuit = circuitPerm (graphCircuit G) := by
  obtain ⟨S, _, _, hle, hperm⟩ := exists_schedule_chromaticNumber G
  exact ⟨S, hle, hperm⟩

end EdgeColoringSchedule

/-! ### Complete graphs `K_r` and weight-2 failure modes -/

section CompleteGraphsAndFailures

/-- Number of edges in the complete graph `K_r`. -/
theorem card_edgeSet_top (r : ℕ) :
    Fintype.card (⊤ : SimpleGraph (Fin r)).edgeSet = r.choose 2 := by
  rw [SimpleGraph.card_edgeSet, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin]

/-- Number of nominated outputs in the `K_r` purification circuit. -/
theorem card_edgeOutputs_top (r : ℕ) :
    (edgeOutputs (⊤ : SimpleGraph (Fin r))).card = r.choose 2 := by
  rw [card_edgeOutputs, card_edgeSet_top]

/-- Total qubit count `r + r.choose 2` of the `K_r` purification circuit. -/
theorem card_completeGraphQubits (r : ℕ) :
    Fintype.card (Fin r ⊕ (⊤ : SimpleGraph (Fin r)).edgeSet) = r + r.choose 2 := by
  rw [Fintype.card_sum, Fintype.card_fin, card_edgeSet_top]

/-- The complete graph `K_r` yields an `(r + r.choose 2, r.choose 2, 1)` purification
circuit. -/
theorem completeGraphCircuit_isPurification (r : ℕ) :
    IsPurificationPerm (edgeOutputs (⊤ : SimpleGraph (Fin r))) 1
      (circuitPerm (graphCircuit (⊤ : SimpleGraph (Fin r)))) :=
  graphCircuit_isPurification (⊤ : SimpleGraph (Fin r))

/-- Edge constructor for the complete graph `K_r`. -/
@[expose] def topEdge {r : ℕ} (u v : Fin r) (h : u ≠ v) : (⊤ : SimpleGraph (Fin r)).edgeSet :=
  ⟨s(u, v), h⟩

private lemma circuitPerm_graphDetectGates_top_apply_inl {r : ℕ}
    (x : (Fin r ⊕ (⊤ : SimpleGraph (Fin r)).edgeSet) → ZMod 2) (v : Fin r) :
    circuitPerm (graphDetectGates (⊤ : SimpleGraph (Fin r))) x (Sum.inl v) =
      x (Sum.inl v) + ∑ w : Fin r, if h : v = w then 0 else x (Sum.inr (topEdge v w h)) := by
  rw [circuitPerm_graphDetectGates_apply_inl]
  congr 1
  have hsum :
      (∑ w : Fin r, if h : v = w then (0 : ZMod 2) else x (Sum.inr (topEdge v w h))) =
        ∑ w ∈ Finset.univ.erase v,
          if h : v = w then (0 : ZMod 2) else x (Sum.inr (topEdge v w h)) := by
    rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin r))
      (fun w ↦ if h : v = w then (0 : ZMod 2) else x (Sum.inr (topEdge v w h)))
      (Finset.mem_univ v)]
    simp
  rw [hsum]
  refine (Finset.sum_bij (fun w hw ↦ topEdge v w (Finset.ne_of_mem_erase hw).symm)
    (fun _ _ ↦ by simp [topEdge]) ?_ ?_ ?_).symm
  · intro w₁ hw₁ w₂ hw₂ heq
    have hsym : s(v, w₁) = s(v, w₂) := congrArg Subtype.val heq
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact False.elim ((Finset.ne_of_mem_erase hw₂) h.symm)
  · intro e he
    rw [mem_incEdges_iff] at he
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.1 he
    have hvw : v ≠ w := SimpleGraph.ne_of_adj _ ((SimpleGraph.mem_edgeSet _).1 (hw ▸ e.2))
    exact ⟨w, Finset.mem_erase.2 ⟨hvw.symm, Finset.mem_univ w⟩, Subtype.ext hw.symm⟩
  · intro w hw
    split_ifs with h
    · exact False.elim ((Finset.ne_of_mem_erase hw).symm h)
    · rfl

private lemma card_edgeOutputs_filter_top {r : ℕ}
    (y : (Fin r ⊕ (⊤ : SimpleGraph (Fin r)).edgeSet) → ZMod 2) (f : Fin r → Fin r → ZMod 2)
    (hf : ∀ (a b : Fin r) (h : a < b), y (Sum.inr (topEdge a b (Fin.ne_of_lt h))) = f a b) :
    outputErrorWeight (edgeOutputs (⊤ : SimpleGraph (Fin r))) y =
      ((Finset.univ : Finset (Fin r × Fin r)).filter fun p ↦ p.1 < p.2 ∧ f p.1 p.2 ≠ 0).card := by
  rw [outputErrorWeight_def]
  symm
  refine Finset.card_bij
    (fun p hp ↦ Sum.inr (topEdge p.1 p.2 (Fin.ne_of_lt (Finset.mem_filter.1 hp).2.1))) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.1 hp with ⟨_, hlt, hnz⟩
    exact Finset.mem_filter.2 ⟨by simp, by rwa [hf p.1 p.2 hlt]⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have hsym : s(p₁.1, p₁.2) = s(p₂.1, p₂.2) := congrArg Subtype.val (Sum.inr.inj heq)
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext ha hb
    · exact False.elim (not_lt_of_gt (Finset.mem_filter.1 hp₂).2.1
        (ha ▸ hb ▸ (Finset.mem_filter.1 hp₁).2.1))
  · intro q hq
    rw [Finset.mem_filter, mem_edgeOutputs_iff] at hq
    rcases hq with ⟨⟨⟨e, he⟩, rfl⟩, hnz⟩
    induction e using Sym2.ind with | _ a b =>
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, by rwa [← hf a b hlt]⟩, rfl⟩
    · exact False.elim (he heq)
    · have hnz' : y (Sum.inr (topEdge b a (Fin.ne_of_lt hgt))) ≠ 0 := by
        simpa [topEdge, Sym2.eq_swap] using hnz
      exact ⟨(b, a), Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt, by rwa [← hf b a hgt]⟩,
        congrArg Sum.inr (Subtype.ext Sym2.eq_swap)⟩

private lemma hammingNorm_top_eq {r : ℕ}
    (x : (Fin r ⊕ (⊤ : SimpleGraph (Fin r)).edgeSet) → ZMod 2) (f : Fin r → Fin r → ZMod 2)
    (hf : ∀ (a b : Fin r) (h : a < b), x (Sum.inr (topEdge a b (Fin.ne_of_lt h))) = f a b) :
    hammingNorm x =
      ((Finset.univ : Finset (Fin r)).filter fun v ↦ x (Sum.inl v) ≠ 0).card +
      ((Finset.univ : Finset (Fin r × Fin r)).filter fun p ↦ p.1 < p.2 ∧ f p.1 p.2 ≠ 0).card := by
  have hsplit : (Finset.univ.filter fun q : Fin r ⊕ (⊤ : SimpleGraph (Fin r)).edgeSet ↦ x q ≠ 0) =
      ((Finset.univ : Finset (Fin r)).filter fun v ↦ x (Sum.inl v) ≠ 0).map
        ⟨Sum.inl, Sum.inl_injective⟩ ∪
      ((edgeOutputs (⊤ : SimpleGraph (Fin r))).filter fun q ↦ x q ≠ 0) := by
    ext q; cases q <;> simp
  have hdisj : Disjoint
      (((Finset.univ : Finset (Fin r)).filter fun v ↦ x (Sum.inl v) ≠ 0).map
        ⟨Sum.inl, Sum.inl_injective⟩)
      ((edgeOutputs (⊤ : SimpleGraph (Fin r))).filter fun q ↦ x q ≠ 0) := by
    rw [Finset.disjoint_left]
    intro q h₁ h₂
    simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk] at h₁ h₂
    rcases h₁ with ⟨v, _, rfl⟩
    simp at h₂
  rw [hammingNorm, hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map,
    ← outputErrorWeight_def (edgeOutputs (⊤ : SimpleGraph (Fin r))) x,
    card_edgeOutputs_filter_top x f hf]

/-- Failure mode 1 on `K_2` (`(3,1,1)` circuit): `1` data error and `1` auxiliary vertex error
fail to clear, leaving `1` output error. -/
theorem k2_data_vertex_failure :
    ∃ x : (Fin 2 ⊕ (⊤ : SimpleGraph (Fin 2)).edgeSet) → ZMod 2,
      hammingNorm x = 2 ∧
      outputErrorWeight (edgeOutputs (⊤ : SimpleGraph (Fin 2)))
        (circuitPerm (graphCircuit (⊤ : SimpleGraph (Fin 2))) x) = 1 := by
  let x : (Fin 2 ⊕ (⊤ : SimpleGraph (Fin 2)).edgeSet) → ZMod 2
    | .inl 0 => 1
    | .inl 1 => 0
    | .inr _ => 1
  have hd : ∀ v : Fin 2,
      circuitPerm (graphDetectGates (⊤ : SimpleGraph (Fin 2))) x (Sum.inl v) =
        if v = 0 then 0 else 1 := fun v ↦ by
    rw [circuitPerm_graphDetectGates_top_apply_inl, Fin.sum_univ_two]
    fin_cases v <;> decide
  refine ⟨x, ?_, ?_⟩
  · rw [hammingNorm_top_eq x (fun _ _ ↦ 1) (fun _ _ _ ↦ rfl)]; decide
  · refine (card_edgeOutputs_filter_top _ (fun a b ↦
        1 + (if a = 0 then 0 else 1) * (if b = 0 then 0 else 1)) ?_).trans (by decide)
    intro a b _
    rw [circuitPerm_graphCircuit_apply_inr_of_mk _ x _ rfl, hd a, hd b]

/-- Failure mode 2 on `K_2` (`(3,1,1)` circuit): `2` auxiliary vertex errors induce `1` output
data error. -/
theorem k2_two_vertex_failure :
    ∃ x : (Fin 2 ⊕ (⊤ : SimpleGraph (Fin 2)).edgeSet) → ZMod 2,
      hammingNorm x = 2 ∧
      outputErrorWeight (edgeOutputs (⊤ : SimpleGraph (Fin 2)))
        (circuitPerm (graphCircuit (⊤ : SimpleGraph (Fin 2))) x) = 1 := by
  let x : (Fin 2 ⊕ (⊤ : SimpleGraph (Fin 2)).edgeSet) → ZMod 2
    | .inl _ => 1
    | .inr _ => 0
  have hd : ∀ v : Fin 2,
      circuitPerm (graphDetectGates (⊤ : SimpleGraph (Fin 2))) x (Sum.inl v) = 1 := fun v ↦ by
    rw [circuitPerm_graphDetectGates_top_apply_inl, Fin.sum_univ_two]
    fin_cases v <;> decide
  refine ⟨x, ?_, ?_⟩
  · rw [hammingNorm_top_eq x (fun _ _ ↦ 0) (fun _ _ _ ↦ rfl)]; decide
  · refine (card_edgeOutputs_filter_top _ (fun _ _ ↦ 1) ?_).trans (by decide)
    intro a b _
    rw [circuitPerm_graphCircuit_apply_inr_of_mk _ x _ rfl, hd a, hd b]; rfl

/-- Failure mode on `K_3`: `2` incident edge errors `(0,1)` and `(0,2)` cancel at vertex `0` and
induce a third output error on `(1,2)`, yielding `3` output errors. -/
theorem k3_incident_edge_failure :
    ∃ x : (Fin 3 ⊕ (⊤ : SimpleGraph (Fin 3)).edgeSet) → ZMod 2,
      hammingNorm x = 2 ∧
      outputErrorWeight (edgeOutputs (⊤ : SimpleGraph (Fin 3)))
        (circuitPerm (graphCircuit (⊤ : SimpleGraph (Fin 3))) x) = 3 := by
  let x : (Fin 3 ⊕ (⊤ : SimpleGraph (Fin 3)).edgeSet) → ZMod 2
    | .inl _ => 0
    | .inr e => if (0 : Fin 3) ∈ e.1 then 1 else 0
  have hx_edge : ∀ a b : Fin 3, (0 : Fin 3) ∈ s(a, b) ↔ a = 0 ∨ b = 0 := fun a b ↦ by
    simp [Sym2.mem_iff, eq_comm]
  have hd : ∀ v : Fin 3,
      circuitPerm (graphDetectGates (⊤ : SimpleGraph (Fin 3))) x (Sum.inl v) =
        if v = 0 then 0 else 1 := fun v ↦ by
    rw [circuitPerm_graphDetectGates_top_apply_inl, Fin.sum_univ_three]
    simp only [x, topEdge, hx_edge]
    fin_cases v <;> decide
  refine ⟨x, ?_, ?_⟩
  · rw [hammingNorm_top_eq x (fun a b ↦ if a = 0 ∨ b = 0 then 1 else 0)
      (fun a b _ ↦ by simp [x, topEdge, hx_edge])]
    have hv0 : ((Finset.univ : Finset (Fin 3)).filter fun v ↦ x (Sum.inl v) ≠ 0) = ∅ := by
      ext v; simp [x]
    have he2 : ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun p ↦
        p.1 < p.2 ∧ (if p.1 = 0 ∨ p.2 = 0 then (1 : ZMod 2) else 0) ≠ 0) = {(0, 1), (0, 2)} := by
      ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp
    rw [hv0, Finset.card_empty, he2, Finset.card_pair (by decide)]
  · rw [card_edgeOutputs_filter_top _ (fun _ _ ↦ 1) (fun a b hab ↦ by
      rw [circuitPerm_graphCircuit_apply_inr_of_mk _ x _ rfl, hd a, hd b]
      simp only [x, topEdge, hx_edge]
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide)]
    have he3 : ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun p ↦
        p.1 < p.2 ∧ (1 : ZMod 2) ≠ 0) = {(0, 1), (0, 2), (1, 2)} := by
      ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp
    rw [he3]
    simp [Finset.card_insert_of_notMem]

/-- Failure mode on `K_4`: `2` disjoint edge errors `(0,2)` and `(1,3)` are both cleared, while
inducing `4` output errors on `{0,1}`, `{0,3}`, `{1,2}`, and `{2,3}`. -/
theorem k4_disjoint_edge_failure :
    ∃ x : (Fin 4 ⊕ (⊤ : SimpleGraph (Fin 4)).edgeSet) → ZMod 2,
      hammingNorm x = 2 ∧
      circuitPerm (graphCircuit (⊤ : SimpleGraph (Fin 4))) x
        (Sum.inr (topEdge 0 2 (by decide))) = 0 ∧
      circuitPerm (graphCircuit (⊤ : SimpleGraph (Fin 4))) x
        (Sum.inr (topEdge 1 3 (by decide))) = 0 ∧
      outputErrorWeight (edgeOutputs (⊤ : SimpleGraph (Fin 4)))
        (circuitPerm (graphCircuit (⊤ : SimpleGraph (Fin 4))) x) = 4 := by
  let x : (Fin 4 ⊕ (⊤ : SimpleGraph (Fin 4)).edgeSet) → ZMod 2
    | .inl _ => 0
    | .inr e => if e.1 = s(0, 2) ∨ e.1 = s(1, 3) then 1 else 0
  have hx_edge : ∀ a b : Fin 4,
      (s(a, b) = s(0, 2) ∨ s(a, b) = s(1, 3)) ↔
        (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) := by
    intro a b; simp only [Sym2.eq_iff]; grind
  have hd : ∀ v : Fin 4,
      circuitPerm (graphDetectGates (⊤ : SimpleGraph (Fin 4))) x (Sum.inl v) = 1 := fun v ↦ by
    rw [circuitPerm_graphDetectGates_top_apply_inl, Fin.sum_univ_four]
    simp only [x, topEdge, hx_edge]
    fin_cases v <;> decide
  have ho : ∀ e : (⊤ : SimpleGraph (Fin 4)).edgeSet,
      circuitPerm (graphCircuit (⊤ : SimpleGraph (Fin 4))) x (Sum.inr e) =
        x (Sum.inr e) + 1 := fun e ↦ by
    rw [circuitPerm_graphCircuit_apply_inr_of_mk _ x e (Sym2.mk_fst_out_snd_out e.1),
      hd _, hd _, mul_one]
  have h_lt : ∀ (a b : Fin 4) (hab : a < b),
      x (Sum.inr (topEdge a b (Fin.ne_of_lt hab))) =
        if (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 3) then 1 else 0 := by
    intro a b hab
    simp only [x, topEdge, hx_edge]
    have h1 : ¬ (a = 2 ∧ b = 0) := fun ⟨ha, hb⟩ ↦ by subst ha hb; exact absurd hab (by decide)
    have h2 : ¬ (a = 3 ∧ b = 1) := fun ⟨ha, hb⟩ ↦ by subst ha hb; exact absurd hab (by decide)
    simp [h1, h2]
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · rw [hammingNorm_top_eq x (fun a b ↦
      if (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 3) then 1 else 0) h_lt]
    have hv0 : ((Finset.univ : Finset (Fin 4)).filter fun v ↦ x (Sum.inl v) ≠ 0) = ∅ := by
      ext v; simp [x]
    have he2 : ((Finset.univ : Finset (Fin 4 × Fin 4)).filter fun p ↦
        p.1 < p.2 ∧ (if (p.1 = 0 ∧ p.2 = 2) ∨ (p.1 = 1 ∧ p.2 = 3) then (1 : ZMod 2) else 0) ≠ 0) =
        {(0, 2), (1, 3)} := by
      ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide
    rw [hv0, Finset.card_empty, he2, Finset.card_pair (by decide)]
  · rw [ho _, h_lt 0 2 (by decide)]; decide
  · rw [ho _, h_lt 1 3 (by decide)]; decide
  · rw [card_edgeOutputs_filter_top _ (fun a b ↦
        (if (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 3) then (1 : ZMod 2) else 0) + 1)
      (fun a b hab ↦ by rw [ho _, h_lt a b hab])]
    have he4 : ((Finset.univ : Finset (Fin 4 × Fin 4)).filter fun p ↦
        p.1 < p.2 ∧ ((if (p.1 = 0 ∧ p.2 = 2) ∨ (p.1 = 1 ∧ p.2 = 3) then (1 : ZMod 2) else 0) + 1)
          ≠ 0) = {(0, 1), (0, 3), (1, 2), (2, 3)} := by
      ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide
    rw [he4]
    simp [Finset.card_insert_of_notMem]

end CompleteGraphsAndFailures

end Papers.arxiv_2209_05391
