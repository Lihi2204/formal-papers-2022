module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iiro Kumpulainen, Nikolaj Tatti, "Dense
   subgraphs induced by edge labels", arXiv:2210.10583, https://arxiv.org/abs/2210.10583.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.ThreeExactCover
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import Papers.arxiv_2210_10583.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Complexity-Theoretic Instance Encoding and Decision Problems (`arXiv:2210.10583`)

This module defines the binary-encoded finite edge-labeled graph carrier `LabeledGraphInstance`,
its canonical interpretation `toEdgeLabeledGraph` into `EdgeLabeledGraph (Fin n) (Fin k)`, the
decision languages `LDandDecision`, `LDorDecision`, `LDAlphaAndDecision`, `LDAlphaOrDecision`,
`LDAlphaAndPos`, and `LDAlphaOrPos`, and shared polynomial-time helper lemmas used in the
NP-hardness and inapproximability proofs of Theorems 1, 3, and Corollary 1.

## Main definitions

* `LabeledGraphInstance`, `encLabeledGraphInstance`: finite edge-labeled graph instances and their
  binary Turing-machine encoding.
* `LabeledGraphInstance.toEdgeLabeledGraph`, `LabeledGraphInstance.IsWellFormed`: semantic bridge
  to `EdgeLabeledGraph`.
* `LDandDecision`, `LDorDecision`, `LDAlphaAndDecision`, `LDAlphaOrDecision`, `LDAlphaAndPos`,
  `LDAlphaOrPos`: decision languages for `LDand`, `LDor`, and `LD-α`.
* `dedupList`, `valid3XC`, `evalAlphaAnd`, `evalAlphaOr`: polynomial-time list utilities and
  computable `α`-density evaluators.
-/

public section

namespace Papers.arxiv_2210_10583

open Turing.MultiTapeTM Cslib.Complexity

/-- A finite edge-labeled graph instance for complexity-theoretic reductions: `numVertices`
vertices indexed by `0, ..., numVertices - 1`, `numLabels` labels indexed by
`0, ..., numLabels - 1`, and a list of undirected edges `(u, v, labels)`. -/
@[ext]
structure LabeledGraphInstance where
  /-- Number of vertices `|V|`. -/
  numVertices : ℕ
  /-- Number of labels `|L|`. -/
  numLabels : ℕ
  /-- Edge list, each entry `(u, v, ls)` representing undirected edge `{u, v}` with labels `ls`. -/
  edges : List (ℕ × ℕ × List ℕ)
  deriving DecidableEq, Repr

/-- Binary encoding of a single edge triple `(u, v, labels)`. -/
abbrev encLabeledEdge : (ℕ × ℕ × List ℕ) ↪ List Bool :=
  encPair encNat (encPair encNat (encList encNat))

/-- Binary encoding of the raw tuple underlying `LabeledGraphInstance`. -/
abbrev encLabeledGraphData : (ℕ × ℕ × List (ℕ × ℕ × List ℕ)) ↪ List Bool :=
  encPair encNat (encPair encNat (encList encLabeledEdge))

/-- Binary Turing-machine encoding of `LabeledGraphInstance`. -/
@[expose] def encLabeledGraphInstance : LabeledGraphInstance ↪ List Bool where
  toFun I := encLabeledGraphData (I.numVertices, I.numLabels, I.edges)
  inj' a b h := by
    have h' := encLabeledGraphData.injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at h'
    rcases h' with ⟨rfl, rfl, rfl⟩
    rfl

/-- Encoding for `LD` decision instances `(G, θ)`. -/
abbrev encLDInstance : LabeledGraphInstance × ℚ ↪ List Bool :=
  encPair encLabeledGraphInstance encRat

/-- Encoding for `LD-α` decision instances `(G, α, θ)`. -/
abbrev encLDAlphaInstance : LabeledGraphInstance × ℚ × ℚ ↪ List Bool :=
  encPair encLabeledGraphInstance (encPair encRat encRat)

namespace LabeledGraphInstance

/-- Canonical `EdgeLabeledGraph` on `Fin I.numVertices` and `Fin I.numLabels` represented by `I`. -/
@[expose] def toEdgeLabeledGraph (I : LabeledGraphInstance) :
    EdgeLabeledGraph (Fin I.numVertices) (Fin I.numLabels) where
  graph :=
    { Adj u v := u ≠ v ∧
        ∃ t ∈ I.edges, (t.1 = u.val ∧ t.2.1 = v.val) ∨ (t.1 = v.val ∧ t.2.1 = u.val)
      symm := ⟨fun _ _ ⟨hne, t, ht, hor⟩ ↦
        ⟨hne.symm, t, ht, hor.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  lab e :=
    Finset.univ.filter fun ℓ : Fin I.numLabels ↦
      ∃ t ∈ I.edges, s(t.1, t.2.1) = e.map Fin.val ∧ ℓ.val ∈ t.2.2

/-- Computable `DecidableRel` instance for adjacency in `I.toEdgeLabeledGraph.graph`. -/
instance instDecidableAdj (I : LabeledGraphInstance) :
    DecidableRel I.toEdgeLabeledGraph.graph.Adj := by
  intro u v
  unfold toEdgeLabeledGraph
  infer_instance

/-- Well-formedness of a `LabeledGraphInstance`: every edge `(u, v, ls)` has `u < v < |V|`,
all listed labels satisfy `< |L|`, and no unordered pair `{u, v}` is listed twice. -/
@[expose] def IsWellFormed (I : LabeledGraphInstance) : Prop :=
  (∀ t ∈ I.edges, t.1 < t.2.1 ∧ t.2.1 < I.numVertices ∧ ∀ ℓ ∈ t.2.2, ℓ < I.numLabels) ∧
  (I.edges.map fun t ↦ (t.1, t.2.1)).Nodup

/-- Convert a list of natural-number label indices to a `Finset (Fin I.numLabels)`. -/
@[expose] def labelFinset (I : LabeledGraphInstance) (B : List ℕ) : Finset (Fin I.numLabels) :=
  Finset.univ.filter fun ℓ : Fin I.numLabels ↦ ℓ.val ∈ B

/-- Exact characterization of `toEdgeLabeledGraph.graph.edgeFinset` on a well-formed instance. -/
theorem mem_edgeFinset_iff_of_wellFormed {I : LabeledGraphInstance}
    (hwf : I.IsWellFormed) (e : Sym2 (Fin I.numVertices)) :
    e ∈ I.toEdgeLabeledGraph.graph.edgeFinset ↔
      ∃ t ∈ I.edges, s(t.1, t.2.1) = e.map Fin.val := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    have hmap : Sym2.map Fin.val s(u, v) = s(u.val, v.val) := rfl
    rw [hmap]
    simp only [toEdgeLabeledGraph, Sym2.eq_iff]
    constructor
    · rintro ⟨_, t, ht, h⟩
      exact ⟨t, ht, h⟩
    · rintro ⟨t, ht, h⟩
      refine ⟨?_, t, ht, h⟩
      have hlt := (hwf.1 t ht).1
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · intro heq; subst heq; omega
      · intro heq; subst heq; omega

/-- Exact label set of an edge `t ∈ I.edges` in a well-formed instance. -/
theorem lab_of_mem_edges {I : LabeledGraphInstance} (hwf : I.IsWellFormed)
    {t : ℕ × ℕ × List ℕ} (ht : t ∈ I.edges) (hu : t.1 < I.numVertices) (hv : t.2.1 < I.numVertices)
    (ℓ : Fin I.numLabels) :
    ℓ ∈ I.toEdgeLabeledGraph.lab s(⟨t.1, hu⟩, ⟨t.2.1, hv⟩) ↔ ℓ.val ∈ t.2.2 := by
  have hmap : Sym2.map Fin.val s((⟨t.1, hu⟩ : Fin I.numVertices), ⟨t.2.1, hv⟩) = s(t.1, t.2.1) :=
    rfl
  simp only [toEdgeLabeledGraph, Finset.mem_filter, Finset.mem_univ, true_and, hmap, Sym2.eq_iff]
  constructor
  · rintro ⟨t', ht', heq, hℓ⟩
    have hlt := (hwf.1 t ht).1
    have hlt' := (hwf.1 t' ht').1
    have hpair : (t'.1, t'.2.1) = (t.1, t.2.1) := by
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · omega
    have hteq : t' = t := by
      have hnodup := hwf.2
      rw [List.nodup_iff_injective_getElem] at hnodup
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht'
      have hij : (⟨j, by simpa using hj⟩ : Fin (I.edges.map fun x ↦ (x.1, x.2.1)).length) =
          ⟨i, by simpa using hi⟩ := by
        apply hnodup
        simpa using hpair
      have : j = i := congrArg Fin.val hij
      subst this
      rfl
    exact hteq ▸ hℓ
  · intro hℓ
    exact ⟨t, ht, Or.inl ⟨rfl, rfl⟩, hℓ⟩

end LabeledGraphInstance

/-- Decision language for `LDand`: pairs `(G, θ)` admitting a label set `B` with conjunctive
density `d(G(f_AND, B)) ≥ θ`. -/
@[expose] def LDandDecision : Set (LabeledGraphInstance × ℚ) :=
  {p | ∃ B : Finset (Fin p.1.numLabels),
    (p.2 : ℝ) ≤ p.1.toEdgeLabeledGraph.inducedDensity indAnd B}

/-- Decision language for `LDor`: pairs `(G, θ)` admitting a label set `B` with disjunctive
density `d(G(f_OR, B)) ≥ θ`. -/
@[expose] def LDorDecision : Set (LabeledGraphInstance × ℚ) :=
  {p | ∃ B : Finset (Fin p.1.numLabels),
    (p.2 : ℝ) ≤ p.1.toEdgeLabeledGraph.inducedDensity indOr B}

/-- Decision language for `LD-α` under `indAnd`: triples `(G, α, θ)` admitting `B` with
`g(G(f_AND, B); α) ≥ θ`. -/
@[expose] def LDAlphaAndDecision : Set (LabeledGraphInstance × ℚ × ℚ) :=
  {p | ∃ B : Finset (Fin p.1.numLabels),
    (p.2.2 : ℝ) ≤ p.1.toEdgeLabeledGraph.inducedAlphaDensity indAnd B (p.2.1 : ℝ)}

/-- Decision language for `LD-α` under `indOr`: triples `(G, α, θ)` admitting `B` with
`g(G(f_OR, B); α) ≥ θ`. -/
@[expose] def LDAlphaOrDecision : Set (LabeledGraphInstance × ℚ × ℚ) :=
  {p | ∃ B : Finset (Fin p.1.numLabels),
    (p.2.2 : ℝ) ≤ p.1.toEdgeLabeledGraph.inducedAlphaDensity indOr B (p.2.1 : ℝ)}

/-- Positivity decision language for `LD-α` under `indAnd`: pairs `(G, α)` admitting `B` with
`g(G(f_AND, B); α) > 0`. -/
@[expose] def LDAlphaAndPos : Set (LabeledGraphInstance × ℚ) :=
  {p | ∃ B : Finset (Fin p.1.numLabels),
    0 < p.1.toEdgeLabeledGraph.inducedAlphaDensity indAnd B (p.2 : ℝ)}

/-- Positivity decision language for `LD-α` under `indOr`: pairs `(G, α)` admitting `B` with
`g(G(f_OR, B); α) > 0`. -/
@[expose] def LDAlphaOrPos : Set (LabeledGraphInstance × ℚ) :=
  {p | ∃ B : Finset (Fin p.1.numLabels),
    0 < p.1.toEdgeLabeledGraph.inducedAlphaDensity indOr B (p.2 : ℝ)}

/-- Membership characterization of `LDandDecision`. -/
theorem mem_LDandDecision {p : LabeledGraphInstance × ℚ} :
    p ∈ LDandDecision ↔ ∃ B : Finset (Fin p.1.numLabels),
      (p.2 : ℝ) ≤ p.1.toEdgeLabeledGraph.inducedDensity indAnd B := Iff.rfl

/-- Membership characterization of `LDorDecision`. -/
theorem mem_LDorDecision {p : LabeledGraphInstance × ℚ} :
    p ∈ LDorDecision ↔ ∃ B : Finset (Fin p.1.numLabels),
      (p.2 : ℝ) ≤ p.1.toEdgeLabeledGraph.inducedDensity indOr B := Iff.rfl

/-- Membership characterization of `LDAlphaAndDecision`. -/
theorem mem_LDAlphaAndDecision {p : LabeledGraphInstance × ℚ × ℚ} :
    p ∈ LDAlphaAndDecision ↔ ∃ B : Finset (Fin p.1.numLabels),
      (p.2.2 : ℝ) ≤ p.1.toEdgeLabeledGraph.inducedAlphaDensity indAnd B (p.2.1 : ℝ) := Iff.rfl

/-- Membership characterization of `LDAlphaOrDecision`. -/
theorem mem_LDAlphaOrDecision {p : LabeledGraphInstance × ℚ × ℚ} :
    p ∈ LDAlphaOrDecision ↔ ∃ B : Finset (Fin p.1.numLabels),
      (p.2.2 : ℝ) ≤ p.1.toEdgeLabeledGraph.inducedAlphaDensity indOr B (p.2.1 : ℝ) := Iff.rfl

/-- Membership characterization of `LDAlphaAndPos`. -/
theorem mem_LDAlphaAndPos {p : LabeledGraphInstance × ℚ} :
    p ∈ LDAlphaAndPos ↔ ∃ B : Finset (Fin p.1.numLabels),
      0 < p.1.toEdgeLabeledGraph.inducedAlphaDensity indAnd B (p.2 : ℝ) := Iff.rfl

/-- Membership characterization of `LDAlphaOrPos`. -/
theorem mem_LDAlphaOrPos {p : LabeledGraphInstance × ℚ} :
    p ∈ LDAlphaOrPos ↔ ∃ B : Finset (Fin p.1.numLabels),
      0 < p.1.toEdgeLabeledGraph.inducedAlphaDensity indOr B (p.2 : ℝ) := Iff.rfl

/-! ### Polynomial-time helpers and list deduplication -/

/-- Order-preserving first-occurrence deduplication of a list, trivially computable in polynomial
time via `List.zipIdx` and `List.take`. -/
@[expose] def dedupList {α : Type*} [DecidableEq α] (l : List α) : List α :=
  (l.zipIdx.filter fun p ↦ !decide (p.1 ∈ l.take p.2)).map Prod.fst

/-- Membership in `dedupList l` coincides with membership in `l`. -/
theorem mem_dedupList {α : Type*} [DecidableEq α] {l : List α} {x : α} :
    x ∈ dedupList l ↔ x ∈ l := by
  simp only [dedupList, List.mem_map, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
    Prod.exists]
  constructor
  · rintro ⟨a, i, ⟨hmem, _⟩, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?] at hmem
    have hget : l[i]? = some a := by simpa using hmem
    exact List.mem_of_getElem? hget
  · intro hx
    have hne : ∃ i, ∃ hi : i < l.length, l[i]'hi = x := by
      obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hx
      exact ⟨i, hi, hix⟩
    let k := Nat.find hne
    have hk : ∃ hk' : k < l.length, l[k]'hk' = x := Nat.find_spec hne
    obtain ⟨hk_lt, hk_eq⟩ := hk
    refine ⟨x, k, ⟨?_, ?_⟩, rfl⟩
    · rw [List.mem_zipIdx_iff_getElem?]
      simp [List.getElem?_eq_getElem hk_lt, hk_eq]
    · intro htake
      obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem htake
      have hjk : j < k := by
        rw [List.length_take] at hj
        exact lt_of_lt_of_le hj (Nat.min_le_left _ _)
      have hjl : j < l.length := lt_trans hjk hk_lt
      have hlj : l[j]'hjl = x := by
        rw [List.getElem_take] at hjx
        exact hjx
      exact Nat.find_min hne hjk ⟨hjl, hlj⟩

/-- `dedupList l` has no duplicate elements. -/
theorem nodup_dedupList {α : Type*} [DecidableEq α] (l : List α) : (dedupList l).Nodup := by
  have hzip_nd : l.zipIdx.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have h2 := congrArg Prod.snd hij
    simp only [List.getElem_zipIdx, Nat.zero_add] at h2
    exact Fin.ext h2
  unfold dedupList
  rw [List.nodup_map_iff_inj_on (List.Nodup.filter _ hzip_nd)]
  intro p hp q hq heq
  rw [List.mem_filter] at hp hq
  rcases hp with ⟨hpz, hpnot⟩
  rcases hq with ⟨hqz, hqnot⟩
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hpnot hqnot
  have hpi := (List.mem_zipIdx_iff_getElem?.mp hpz)
  have hqi := (List.mem_zipIdx_iff_getElem?.mp hqz)
  rcases p with ⟨a, i⟩
  rcases q with ⟨b, j⟩
  dsimp at heq hpi hqi hpnot hqnot
  subst heq
  have hi : i < l.length ∧ l[i]? = some a := by
    rcases lt_or_ge i l.length with h | h
    · exact ⟨h, by simpa using hpi⟩
    · rw [List.getElem?_eq_none h] at hpi; cases hpi
  have hj : j < l.length ∧ l[j]? = some a := by
    rcases lt_or_ge j l.length with h | h
    · exact ⟨h, by simpa using hqi⟩
    · rw [List.getElem?_eq_none h] at hqi; cases hqi
  have hij : i = j := by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exfalso
      apply hqnot
      have hlen : i < (l.take j).length := by
        rw [List.length_take]; exact lt_min hlt hi.1
      have hget : (l.take j)[i] = a := by
        rw [List.getElem_take]
        have := hi.2
        rw [List.getElem?_eq_getElem hi.1] at this
        exact Option.some.inj this
      exact hget ▸ List.getElem_mem hlen
    · rfl
    · exfalso
      apply hpnot
      have hlen : j < (l.take i).length := by
        rw [List.length_take]; exact lt_min hgt hj.1
      have hget : (l.take i)[j] = a := by
        rw [List.getElem_take]
        have := hj.2
        rw [List.getElem?_eq_getElem hj.1] at this
        exact Option.some.inj this
      exact hget ▸ List.getElem_mem hlen
  subst hij
  rfl

/-- The length of `dedupList l` equals the cardinality of `l.toFinset`. -/
theorem length_dedupList {α : Type*} [DecidableEq α] (l : List α) :
    (dedupList l).length = l.toFinset.card := by
  have hfin : (dedupList l).toFinset = l.toFinset := by
    ext x
    simp only [List.mem_toFinset, mem_dedupList]
  rw [← hfin, List.toFinset_card_of_nodup (nodup_dedupList l)]

/-- `dedupList` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_dedupList {α : Type} [DecidableEq α] (encA : α ↪ List Bool) :
    ComputableInPolyTime (dedupList (α := α)) (encList encA) (encList encA) := by
  unfold dedupList
  have hzip : ComputableInPolyTime (fun l : List α ↦ l.zipIdx)
      (encList encA) (encList (encPair encA encUnary)) :=
    ComputableInPolyTime.zipIdx encA
  have hflt : ComputableInPolyTime
      (fun l : List α ↦ l.zipIdx.filter fun p ↦ !decide (p.1 ∈ l.take p.2))
      (encList encA) (encList (encPair encA encUnary)) :=
    ComputableInPolyTime.filterWithInput hzip (by fun_prop)
  exact (ComputableInPolyTime.map (ComputableInPolyTime.fst encA encUnary)).comp hflt

/-- Unpacking `LabeledGraphInstance` into its underlying tuple is computable in polynomial time. -/
private theorem computableInPolyTime_toData :
    ComputableInPolyTime (fun I : LabeledGraphInstance ↦ (I.numVertices, I.numLabels, I.edges))
      encLabeledGraphInstance encLabeledGraphData :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

/-- Packing a tuple into `LabeledGraphInstance` is computable in polynomial time. -/
private theorem computableInPolyTime_ofData :
    ComputableInPolyTime (fun d : ℕ × ℕ × List (ℕ × ℕ × List ℕ) ↦
      LabeledGraphInstance.mk d.1 d.2.1 d.2.2)
      encLabeledGraphData encLabeledGraphInstance :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

/-- `LabeledGraphInstance.mk` is computable in polynomial time. -/
theorem computableInPolyTime_labeledGraphMk {γ : Type} {enc : γ ↪ List Bool}
    {nv nl : γ → ℕ} {es : γ → List (ℕ × ℕ × List ℕ)}
    (hnv : ComputableInPolyTime nv enc encNat)
    (hnl : ComputableInPolyTime nl enc encNat)
    (hes : ComputableInPolyTime es enc (encList encLabeledEdge)) :
    ComputableInPolyTime (fun x ↦ LabeledGraphInstance.mk (nv x) (nl x) (es x))
      enc encLabeledGraphInstance :=
  computableInPolyTime_ofData.comp (hnv.prod (hnl.prod hes))

/-- `LabeledGraphInstance.numVertices` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_numVertices :
    ComputableInPolyTime LabeledGraphInstance.numVertices encLabeledGraphInstance encNat :=
  (ComputableInPolyTime.fst encNat (encPair encNat (encList encLabeledEdge))).comp
    computableInPolyTime_toData

/-- `LabeledGraphInstance.numLabels` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_numLabels :
    ComputableInPolyTime LabeledGraphInstance.numLabels encLabeledGraphInstance encNat :=
  ((ComputableInPolyTime.fst encNat (encList encLabeledEdge)).comp
    (ComputableInPolyTime.snd encNat (encPair encNat (encList encLabeledEdge)))).comp
      computableInPolyTime_toData

/-- `LabeledGraphInstance.edges` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_edges :
    ComputableInPolyTime LabeledGraphInstance.edges encLabeledGraphInstance
      (encList encLabeledEdge) :=
  ((ComputableInPolyTime.snd encNat (encList encLabeledEdge)).comp
    (ComputableInPolyTime.snd encNat (encPair encNat (encList encLabeledEdge)))).comp
      computableInPolyTime_toData

/-- Boolean syntax check that a list has 3 distinct natural numbers. -/
@[expose] def isTripleBool (S : List ℕ) : Bool :=
  (S.length == 3) && (S.getD 0 0 != S.getD 1 0) && (S.getD 0 0 != S.getD 2 0) &&
    (S.getD 1 0 != S.getD 2 0)

/-- `isTripleBool` holds iff `S` has length 3 and no duplicates. -/
theorem isTripleBool_eq_true_iff (S : List ℕ) :
    isTripleBool S = true ↔ S.length = 3 ∧ S.Nodup := by
  rcases S with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  all_goals simp [isTripleBool, List.getD, List.nodup_cons, and_assoc, and_left_comm, and_comm]

/-- `isTripleBool` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isTripleBool :
    ComputableInPolyTime isTripleBool (encList encNat) encBool := by
  unfold isTripleBool
  fun_prop

/-- Boolean syntax check that every set in `C` is a 3-element nodup list. -/
@[expose] def valid3XC (C : List (List ℕ)) : Bool :=
  C.all isTripleBool

/-- `valid3XC` characterizes valid 3-set families. -/
theorem valid3XC_eq_true_iff (C : List (List ℕ)) :
    valid3XC C = true ↔ ∀ S ∈ C, S.length = 3 ∧ S.Nodup := by
  simp only [valid3XC, List.all_eq_true, isTripleBool_eq_true_iff]

/-- `valid3XC` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_valid3XC :
    ComputableInPolyTime valid3XC encNatSetList encBool := by
  unfold valid3XC
  exact ComputableInPolyTime.allWithInput ComputableInPolyTime.id'
    (computableInPolyTime_isTripleBool.comp
      (ComputableInPolyTime.snd encNatSetList (encList encNat)))

/-- If `C ∈ ThreeExactCover`, then the universe size `|C.flatten.toFinset|` is a multiple of 3. -/
theorem three_dvd_card_of_mem_threeExactCover {C : List (List ℕ)} (hC : C ∈ ThreeExactCover) :
    ∃ q : ℕ, C.flatten.toFinset.card = 3 * q := by
  rcases hC with ⟨htriple, D, hDC, hcov⟩
  refine ⟨D.card, ?_⟩
  have hsum : ∑ S ∈ D, S.toFinset.card = 3 * D.card := by
    have h3 : ∀ S ∈ D, S.toFinset.card = 3 := fun S hS ↦ by
      have ⟨hlen, hnd⟩ := htriple S (hDC S hS)
      rw [List.toFinset_card_of_nodup hnd, hlen]
    rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm]
  have hdisj : (D : Set (List ℕ)).PairwiseDisjoint List.toFinset := by
    intro S₁ hS₁ S₂ hS₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    have hu_flat : u ∈ C.flatten :=
      List.mem_flatten.mpr ⟨S₁, hDC S₁ hS₁, List.mem_toFinset.mp hu₁⟩
    have hcard1 := hcov u hu_flat
    have hsub : ({S₁, S₂} : Finset (List ℕ)) ⊆ D.filter (u ∈ ·) := by
      intro S hS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hS₁, List.mem_toFinset.mp hu₁⟩
      · exact Finset.mem_filter.mpr ⟨hS₂, List.mem_toFinset.mp hu₂⟩
    have h2 : 2 ≤ (D.filter (u ∈ ·)).card := by
      have hpair : ({S₁, S₂} : Finset (List ℕ)).card = 2 := Finset.card_pair hne
      exact hpair ▸ Finset.card_le_card hsub
    omega
  have hunion : D.biUnion List.toFinset = C.flatten.toFinset := by
    ext u
    simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_flatten]
    constructor
    · rintro ⟨S, hS, huS⟩
      exact ⟨S, hDC S hS, huS⟩
    · intro hu
      have hcard1 := hcov u (List.mem_flatten.mpr hu)
      obtain ⟨S, hS⟩ := Finset.card_pos.mp (by omega : 0 < (D.filter (u ∈ ·)).card)
      rw [Finset.mem_filter] at hS
      exact ⟨S, hS.1, hS.2⟩
  rw [← hunion, Finset.card_biUnion hdisj, hsum]

/-- Computable `α`-density evaluator for `indAnd` on a well-formed `LabeledGraphInstance` and
label list `B`. -/
@[expose] def evalAlphaAnd (I : LabeledGraphInstance) (α : ℚ) (B : List ℕ) : ℚ :=
  let B' := B.filter fun ℓ ↦ decide (ℓ < I.numLabels)
  let E' := I.edges.filter fun e ↦ B'.all fun ℓ ↦ decide (ℓ ∈ e.2.2)
  let V' := dedupList (E'.flatMap fun e ↦ [e.1, e.2.1])
  (E'.length : ℚ) - α * (V'.length : ℚ)

/-- Computable `α`-density evaluator for `indOr` on a well-formed `LabeledGraphInstance` and
label list `B`. -/
@[expose] def evalAlphaOr (I : LabeledGraphInstance) (α : ℚ) (B : List ℕ) : ℚ :=
  let B' := B.filter fun ℓ ↦ decide (ℓ < I.numLabels)
  let E' := I.edges.filter fun e ↦ B'.any fun ℓ ↦ decide (ℓ ∈ e.2.2)
  let V' := dedupList (E'.flatMap fun e ↦ [e.1, e.2.1])
  (E'.length : ℚ) - α * (V'.length : ℚ)

/-- Helper: on a well-formed instance, filtering `I.edges` matches the induced edge finset
cardinality and incident vertex cardinality. -/
private lemma eval_counts_eq_induced {I : LabeledGraphInstance} (hwf : I.IsWellFormed)
    (p : List ℕ → Bool) (f : Finset (Fin I.numLabels) → Bool)
    (hpf : ∀ t ∈ I.edges, p t.2.2 =
      f (Finset.univ.filter fun ℓ : Fin I.numLabels ↦ ℓ.val ∈ t.2.2)) :
    let E' := I.edges.filter fun e ↦ p e.2.2
    let Efin := I.toEdgeLabeledGraph.graph.edgeFinset.filter fun e ↦ f (I.toEdgeLabeledGraph.lab e)
    E'.length = Efin.card ∧
      (dedupList (E'.flatMap fun e ↦ [e.1, e.2.1])).length = (incidentVertices Efin).card := by
  intro E' Efin
  have hE'_nodup : (E'.map fun e ↦ (e.1, e.2.1)).Nodup := by
    have hsub : E'.Sublist I.edges := List.filter_sublist
    exact hwf.2.sublist (hsub.map _)
  have hE'_self_nodup : E'.Nodup := List.Nodup.of_map _ hE'_nodup
  -- Map each `t ∈ E'` to its edge `s(⟨t.1, _⟩, ⟨t.2.1, _⟩) ∈ Efin`.
  let φ : {t // t ∈ E'} → Sym2 (Fin I.numVertices) := fun ⟨t, ht⟩ ↦
    have hmem := (List.mem_filter.mp ht).1
    have hlt := hwf.1 t hmem
    s(⟨t.1, lt_trans hlt.1 hlt.2.1⟩, ⟨t.2.1, hlt.2.1⟩)
  have hφ_mem : ∀ x : {t // t ∈ E'}, φ x ∈ Efin := by
    rintro ⟨t, ht⟩
    have ⟨hmem, hp⟩ := List.mem_filter.mp ht
    have hlt := hwf.1 t hmem
    have hu : t.1 < I.numVertices := lt_trans hlt.1 hlt.2.1
    have hv : t.2.1 < I.numVertices := hlt.2.1
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [I.mem_edgeFinset_iff_of_wellFormed hwf]
      exact ⟨t, hmem, by simp [φ]⟩
    · have hlab : I.toEdgeLabeledGraph.lab (φ ⟨t, ht⟩) =
          Finset.univ.filter fun ℓ : Fin I.numLabels ↦ ℓ.val ∈ t.2.2 := by
        ext ℓ
        simpa [φ] using I.lab_of_mem_edges hwf hmem hu hv ℓ
      rw [hlab, ← hpf t hmem, hp]
  have hφ_inj : Function.Injective φ := by
    rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ heq
    have hmem₁ := (List.mem_filter.mp ht₁).1
    have hmem₂ := (List.mem_filter.mp ht₂).1
    have hlt₁ := (hwf.1 t₁ hmem₁).1
    have hlt₂ := (hwf.1 t₂ hmem₂).1
    simp only [φ, Sym2.eq_iff, Fin.mk.injEq] at heq
    have hpair : (t₁.1, t₁.2.1) = (t₂.1, t₂.2.1) := by
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · omega
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem₁
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem₂
    have hnd := List.nodup_iff_injective_getElem.mp hwf.2
    have hij : (⟨i, by simpa using hi⟩ : Fin (I.edges.map fun x ↦ (x.1, x.2.1)).length) =
        ⟨j, by simpa using hj⟩ := hnd (by simpa using hpair)
    have : i = j := congrArg Fin.val hij
    subst this
    rfl
  have hφ_surj : ∀ e ∈ Efin, ∃ x : {t // t ∈ E'}, φ x = e := by
    intro e he
    obtain ⟨he_mem, hf⟩ := Finset.mem_filter.mp he
    obtain ⟨t, ht, hmap⟩ := (I.mem_edgeFinset_iff_of_wellFormed hwf e).mp he_mem
    have hlt := hwf.1 t ht
    have hu : t.1 < I.numVertices := lt_trans hlt.1 hlt.2.1
    have hv : t.2.1 < I.numVertices := hlt.2.1
    have he_eq : e = s(⟨t.1, hu⟩, ⟨t.2.1, hv⟩) := by
      induction e using Sym2.ind with
      | _ u v =>
        have hmap' : Sym2.map Fin.val s(u, v) = s(u.val, v.val) := rfl
        rw [hmap'] at hmap
        simp only [Sym2.eq_iff] at hmap ⊢
        rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨Fin.ext h1.symm, Fin.ext h2.symm⟩
        · exact Or.inr ⟨Fin.ext h2.symm, Fin.ext h1.symm⟩
    have hlab : I.toEdgeLabeledGraph.lab e =
        Finset.univ.filter fun ℓ : Fin I.numLabels ↦ ℓ.val ∈ t.2.2 := by
      rw [he_eq]
      ext ℓ
      simpa using I.lab_of_mem_edges hwf ht hu hv ℓ
    have hp : p t.2.2 = true := by
      rw [hpf t ht, ← hlab, hf]
    have ht' : t ∈ E' := List.mem_filter.mpr ⟨ht, hp⟩
    exact ⟨⟨t, ht'⟩, he_eq.symm⟩
  constructor
  · have hbij : E'.toFinset.card = Efin.card := by
      refine Finset.card_bij (fun t ht ↦ φ ⟨t, List.mem_toFinset.mp ht⟩) ?_ ?_ ?_
      · intro t ht; exact hφ_mem ⟨t, List.mem_toFinset.mp ht⟩
      · intro t₁ ht₁ t₂ ht₂ h
        have hsub : (⟨t₁, List.mem_toFinset.mp ht₁⟩ : {t // t ∈ E'}) =
            ⟨t₂, List.mem_toFinset.mp ht₂⟩ := hφ_inj h
        exact congrArg Subtype.val hsub
      · intro e he
        obtain ⟨⟨t, ht⟩, rfl⟩ := hφ_surj e he
        exact ⟨t, List.mem_toFinset.mpr ht, rfl⟩
    rw [← List.toFinset_card_of_nodup hE'_self_nodup, hbij]
  · rw [length_dedupList]
    have hV_eq : (E'.flatMap fun e ↦ [e.1, e.2.1]).toFinset =
        (incidentVertices Efin).image Fin.val := by
      ext w
      simp only [List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
        Finset.mem_image, mem_incidentVertices]
      constructor
      · rintro ⟨t, ht, rfl | rfl⟩
        · have hmem := (List.mem_filter.mp ht).1
          have hlt := hwf.1 t hmem
          refine ⟨⟨t.1, lt_trans hlt.1 hlt.2.1⟩, ⟨φ ⟨t, ht⟩, hφ_mem ⟨t, ht⟩, ?_⟩, rfl⟩
          simp [φ]
        · have hmem := (List.mem_filter.mp ht).1
          have hlt := hwf.1 t hmem
          refine ⟨⟨t.2.1, hlt.2.1⟩, ⟨φ ⟨t, ht⟩, hφ_mem ⟨t, ht⟩, ?_⟩, rfl⟩
          simp [φ]
      · rintro ⟨v, ⟨e, he, hve⟩, rfl⟩
        obtain ⟨⟨t, ht⟩, rfl⟩ := hφ_surj e he
        simp only [φ, Sym2.mem_iff] at hve
        rcases hve with h1 | h2
        · exact ⟨t, ht, Or.inl (congrArg Fin.val h1)⟩
        · exact ⟨t, ht, Or.inr (congrArg Fin.val h2)⟩
    rw [hV_eq, Finset.card_image_of_injective _ Fin.val_injective]

/-- On any well-formed `LabeledGraphInstance`, `evalAlphaAnd` agrees exactly with
`I.toEdgeLabeledGraph.inducedAlphaDensity indAnd (I.labelFinset B) α`. -/
theorem evalAlphaAnd_eq {I : LabeledGraphInstance} (hwf : I.IsWellFormed)
    (α : ℚ) (B : List ℕ) :
    (evalAlphaAnd I α B : ℝ) =
      I.toEdgeLabeledGraph.inducedAlphaDensity indAnd (I.labelFinset B) (α : ℝ) := by
  have hpf : ∀ t ∈ I.edges,
      ((B.filter fun ℓ ↦ decide (ℓ < I.numLabels)).all fun ℓ ↦ decide (ℓ ∈ t.2.2)) =
      indAnd (Finset.univ.filter fun ℓ : Fin I.numLabels ↦ ℓ.val ∈ t.2.2) (I.labelFinset B) := by
    intro t _
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, List.mem_filter, decide_eq_true_eq, indAnd_eq_true_iff,
      Finset.subset_iff, LabeledGraphInstance.labelFinset, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro h ℓ hℓ
      exact h ℓ.val ⟨hℓ, ℓ.isLt⟩
    · rintro h ℓ ⟨hℓB, hℓlt⟩
      exact @h ⟨ℓ, hℓlt⟩ hℓB
  have hcounts := eval_counts_eq_induced hwf
    (fun ls ↦ (B.filter fun ℓ ↦ decide (ℓ < I.numLabels)).all fun ℓ ↦ decide (ℓ ∈ ls))
    (fun A ↦ indAnd A (I.labelFinset B)) hpf
  dsimp only at hcounts
  unfold evalAlphaAnd
  rw [EdgeLabeledGraph.inducedAlphaDensity_eq_edgeAlphaDensity, edgeAlphaDensity_eq_sub,
    EdgeLabeledGraph.inducedEdges_eq_filter]
  push_cast
  rw [hcounts.1, hcounts.2]

/-- On any well-formed `LabeledGraphInstance`, `evalAlphaOr` agrees exactly with
`I.toEdgeLabeledGraph.inducedAlphaDensity indOr (I.labelFinset B) α`. -/
theorem evalAlphaOr_eq {I : LabeledGraphInstance} (hwf : I.IsWellFormed)
    (α : ℚ) (B : List ℕ) :
    (evalAlphaOr I α B : ℝ) =
      I.toEdgeLabeledGraph.inducedAlphaDensity indOr (I.labelFinset B) (α : ℝ) := by
  have hpf : ∀ t ∈ I.edges,
      ((B.filter fun ℓ ↦ decide (ℓ < I.numLabels)).any fun ℓ ↦ decide (ℓ ∈ t.2.2)) =
      indOr (Finset.univ.filter fun ℓ : Fin I.numLabels ↦ ℓ.val ∈ t.2.2) (I.labelFinset B) := by
    intro t _
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_filter, decide_eq_true_eq, indOr_eq_true_iff,
      Finset.Nonempty, Finset.mem_inter, LabeledGraphInstance.labelFinset, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ℓ, ⟨hℓB, hℓlt⟩, hℓt⟩
      exact ⟨⟨ℓ, hℓlt⟩, hℓB, hℓt⟩
    · rintro ⟨ℓ, hℓB, hℓt⟩
      exact ⟨ℓ.val, ⟨hℓB, ℓ.isLt⟩, hℓt⟩
  have hcounts := eval_counts_eq_induced hwf
    (fun ls ↦ (B.filter fun ℓ ↦ decide (ℓ < I.numLabels)).any fun ℓ ↦ decide (ℓ ∈ ls))
    (fun A ↦ indOr A (I.labelFinset B)) hpf
  dsimp only at hcounts
  unfold evalAlphaOr
  rw [EdgeLabeledGraph.inducedAlphaDensity_eq_edgeAlphaDensity, edgeAlphaDensity_eq_sub,
    EdgeLabeledGraph.inducedEdges_eq_filter]
  push_cast
  rw [hcounts.1, hcounts.2]

/-- Endpoint pair `[e.1, e.2.1]` of an edge is computable in polynomial time. -/
private theorem computableInPolyTime_edgeEndpoints :
    ComputableInPolyTime (fun e : ℕ × ℕ × List ℕ ↦ [e.1, e.2.1])
      encLabeledEdge (encList encNat) := by
  have h1 : ComputableInPolyTime (fun e : ℕ × ℕ × List ℕ ↦ e.1) encLabeledEdge encNat :=
    ComputableInPolyTime.fst encNat (encPair encNat (encList encNat))
  have h2 : ComputableInPolyTime (fun e : ℕ × ℕ × List ℕ ↦ e.2.1) encLabeledEdge encNat :=
    (ComputableInPolyTime.fst encNat (encList encNat)).comp
      (ComputableInPolyTime.snd encNat (encPair encNat (encList encNat)))
  have htail : ComputableInPolyTime (fun e : ℕ × ℕ × List ℕ ↦ [e.2.1])
      encLabeledEdge (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp (h2.prod (ComputableInPolyTime.const []))
  exact (ComputableInPolyTime.cons encNat).comp (h1.prod htail)

/-- `evalAlphaAnd` is computable in polynomial time. -/
theorem computableInPolyTime_evalAlphaAnd :
    ComputableInPolyTime (fun p : (LabeledGraphInstance × ℚ) × List ℕ ↦
      evalAlphaAnd p.1.1 p.1.2 p.2)
      (encPair encLDInstance (encList encNat)) encRat := by
  unfold evalAlphaAnd
  have hB' : ComputableInPolyTime
      (fun p : (LabeledGraphInstance × ℚ) × List ℕ ↦
        p.2.filter fun ℓ ↦ decide (ℓ < p.1.1.numLabels))
      (encPair encLDInstance (encList encNat)) (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.snd _ _) ?_
    exact ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.snd _ _)
      (computableInPolyTime_numLabels.comp
        ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
  have hE' : ComputableInPolyTime
      (fun p : (LabeledGraphInstance × ℚ) × List ℕ ↦
        p.1.1.edges.filter fun e ↦
          (p.2.filter fun ℓ ↦ decide (ℓ < p.1.1.numLabels)).all fun ℓ ↦ decide (ℓ ∈ e.2.2))
      (encPair encLDInstance (encList encNat)) (encList encLabeledEdge) := by
    refine ComputableInPolyTime.filterWithInput
      (computableInPolyTime_edges.comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) ?_
    have h1 : ComputableInPolyTime
        (fun q : ((LabeledGraphInstance × ℚ) × List ℕ) × (ℕ × ℕ × List ℕ) ↦
          q.1.2.filter fun ℓ ↦ decide (ℓ < q.1.1.1.numLabels))
        (encPair (encPair encLDInstance (encList encNat)) encLabeledEdge) (encList encNat) :=
      hB'.comp (ComputableInPolyTime.fst _ _)
    refine ComputableInPolyTime.allWithInput h1 ?_
    exact ComputableInPolyTime.decide_mem
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))))
      (ComputableInPolyTime.snd _ _)
  have hVraw : ComputableInPolyTime
      (fun p : (LabeledGraphInstance × ℚ) × List ℕ ↦
        (p.1.1.edges.filter fun e ↦
          (p.2.filter fun ℓ ↦ decide (ℓ < p.1.1.numLabels)).all fun ℓ ↦ decide (ℓ ∈ e.2.2)).flatMap
            fun e ↦ [e.1, e.2.1])
      (encPair encLDInstance (encList encNat)) (encList encNat) :=
    ComputableInPolyTime.flatMapWithInput hE'
      (computableInPolyTime_edgeEndpoints.comp (ComputableInPolyTime.snd _ _))
  have hV' : ComputableInPolyTime
      (fun p : (LabeledGraphInstance × ℚ) × List ℕ ↦
        dedupList ((p.1.1.edges.filter fun e ↦
          (p.2.filter fun ℓ ↦ decide (ℓ < p.1.1.numLabels)).all fun ℓ ↦ decide (ℓ ∈ e.2.2)).flatMap
            fun e ↦ [e.1, e.2.1]))
      (encPair encLDInstance (encList encNat)) (encList encNat) :=
    (computableInPolyTime_dedupList encNat).comp hVraw
  have hEl : ComputableInPolyTime
      (fun p : (LabeledGraphInstance × ℚ) × List ℕ ↦
        ((p.1.1.edges.filter fun e ↦
          (p.2.filter fun ℓ ↦ decide (ℓ < p.1.1.numLabels)).all fun ℓ ↦
            decide (ℓ ∈ e.2.2)).length : ℚ))
      (encPair encLDInstance (encList encNat)) encRat :=
    ComputableInPolyTime.rat_natCast.comp
      (ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list encLabeledEdge).comp hE'))
  have hVl : ComputableInPolyTime
      (fun p : (LabeledGraphInstance × ℚ) × List ℕ ↦
        ((dedupList ((p.1.1.edges.filter fun e ↦
          (p.2.filter fun ℓ ↦ decide (ℓ < p.1.1.numLabels)).all fun ℓ ↦ decide (ℓ ∈ e.2.2)).flatMap
            fun e ↦ [e.1, e.2.1])).length : ℚ))
      (encPair encLDInstance (encList encNat)) encRat :=
    ComputableInPolyTime.rat_natCast.comp
      (ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list encNat).comp hV'))
  exact ComputableInPolyTime.rat_sub' hEl
    (ComputableInPolyTime.rat_mul'
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) hVl)

/-- `evalAlphaOr` is computable in polynomial time. -/
theorem computableInPolyTime_evalAlphaOr :
    ComputableInPolyTime (fun p : (LabeledGraphInstance × ℚ) × List ℕ ↦
      evalAlphaOr p.1.1 p.1.2 p.2)
      (encPair encLDInstance (encList encNat)) encRat := by
  unfold evalAlphaOr
  have hB' : ComputableInPolyTime
      (fun p : (LabeledGraphInstance × ℚ) × List ℕ ↦
        p.2.filter fun ℓ ↦ decide (ℓ < p.1.1.numLabels))
      (encPair encLDInstance (encList encNat)) (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.snd _ _) ?_
    exact ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.snd _ _)
      (computableInPolyTime_numLabels.comp
        ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
  have hE' : ComputableInPolyTime
      (fun p : (LabeledGraphInstance × ℚ) × List ℕ ↦
        p.1.1.edges.filter fun e ↦
          (p.2.filter fun ℓ ↦ decide (ℓ < p.1.1.numLabels)).any fun ℓ ↦ decide (ℓ ∈ e.2.2))
      (encPair encLDInstance (encList encNat)) (encList encLabeledEdge) := by
    refine ComputableInPolyTime.filterWithInput
      (computableInPolyTime_edges.comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) ?_
    have h1 : ComputableInPolyTime
        (fun q : ((LabeledGraphInstance × ℚ) × List ℕ) × (ℕ × ℕ × List ℕ) ↦
          q.1.2.filter fun ℓ ↦ decide (ℓ < q.1.1.1.numLabels))
        (encPair (encPair encLDInstance (encList encNat)) encLabeledEdge) (encList encNat) :=
      hB'.comp (ComputableInPolyTime.fst _ _)
    refine ComputableInPolyTime.anyWithInput h1 ?_
    exact ComputableInPolyTime.decide_mem
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))))
      (ComputableInPolyTime.snd _ _)
  have hVraw : ComputableInPolyTime
      (fun p : (LabeledGraphInstance × ℚ) × List ℕ ↦
        (p.1.1.edges.filter fun e ↦
          (p.2.filter fun ℓ ↦ decide (ℓ < p.1.1.numLabels)).any fun ℓ ↦ decide (ℓ ∈ e.2.2)).flatMap
            fun e ↦ [e.1, e.2.1])
      (encPair encLDInstance (encList encNat)) (encList encNat) :=
    ComputableInPolyTime.flatMapWithInput hE'
      (computableInPolyTime_edgeEndpoints.comp (ComputableInPolyTime.snd _ _))
  have hV' : ComputableInPolyTime
      (fun p : (LabeledGraphInstance × ℚ) × List ℕ ↦
        dedupList ((p.1.1.edges.filter fun e ↦
          (p.2.filter fun ℓ ↦ decide (ℓ < p.1.1.numLabels)).any fun ℓ ↦ decide (ℓ ∈ e.2.2)).flatMap
            fun e ↦ [e.1, e.2.1]))
      (encPair encLDInstance (encList encNat)) (encList encNat) :=
    (computableInPolyTime_dedupList encNat).comp hVraw
  have hEl : ComputableInPolyTime
      (fun p : (LabeledGraphInstance × ℚ) × List ℕ ↦
        ((p.1.1.edges.filter fun e ↦
          (p.2.filter fun ℓ ↦ decide (ℓ < p.1.1.numLabels)).any fun ℓ ↦
            decide (ℓ ∈ e.2.2)).length : ℚ))
      (encPair encLDInstance (encList encNat)) encRat :=
    ComputableInPolyTime.rat_natCast.comp
      (ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list encLabeledEdge).comp hE'))
  have hVl : ComputableInPolyTime
      (fun p : (LabeledGraphInstance × ℚ) × List ℕ ↦
        ((dedupList ((p.1.1.edges.filter fun e ↦
          (p.2.filter fun ℓ ↦ decide (ℓ < p.1.1.numLabels)).any fun ℓ ↦ decide (ℓ ∈ e.2.2)).flatMap
            fun e ↦ [e.1, e.2.1])).length : ℚ))
      (encPair encLDInstance (encList encNat)) encRat :=
    ComputableInPolyTime.rat_natCast.comp
      (ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list encNat).comp hV'))
  exact ComputableInPolyTime.rat_sub' hEl
    (ComputableInPolyTime.rat_mul'
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) hVl)

end Papers.arxiv_2210_10583
