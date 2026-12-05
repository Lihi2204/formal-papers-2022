module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ayaka Ishikawa, Sho Kubota, and Etsuo Segawa, "A convergence time of Grover walk on regular graph
to stationary state", arXiv:2210.08420 (v1, 2022), https://arxiv.org/abs/2210.08420.
Original paper copyright (c) 2022 Ayaka Ishikawa, Sho Kubota, and Etsuo Segawa, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors or copyright holders is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import TauCeti.Combinatorics.Graph.Serre.Basic
public import TauCeti.Combinatorics.Graph.Serre.Dist

import Mathlib.Data.Fintype.Card

/-!
# Symmetric Digraphs and Tailed Graphs ("Hedgehogs")

This module formalizes Section 2.1 of Ishikawa, Kubota, and Segawa (`arXiv:2210.08420v1`) on
canonical `TauCeti.SerreGraph` carriers:
1. Incoming and outgoing arc finsets `inArcs`, `outArcs`, vertex degree
   `d(u) = |{a ∈ A | t(a) = u}|`, `κ`-regularity `IsRegular`, the handshaking identity
   `|E| = |V| * κ`, bridges to `SimpleGraph.toSerreGraph`, and constancy along connected
   components via `TauCeti.SerreGraph.Connected`.
2. The tailed graph `tailedGraph Γ : TauCeti.SerreGraph` ("\tilde{G}", "hedgehog") obtained by
   attaching a semi-infinite path `{(u, n) | n ∈ ℕ}` to every vertex `u ∈ Γ.V`, together with
   local incoming-arc finsets `tailedInArcs`, core degree `\tilde{d}(u) = d(u) + 1`, tail degree
   `\tilde{d}(u, n + 1) = 2`, and core distance `coreDist` coinciding with path distance in
   `tailedGraph Γ`.

## Main declarations

- `Papers.arxiv_2210_08420.inArcs`, `Papers.arxiv_2210_08420.outArcs`,
  `Papers.arxiv_2210_08420.degree`: incoming/outgoing arc finsets and vertex degree on
  `TauCeti.SerreGraph`.
- `Papers.arxiv_2210_08420.IsRegular`, `Papers.arxiv_2210_08420.isRegular_toSerreGraph_iff`,
  `Papers.arxiv_2210_08420.connected_toSerreGraph_iff`,
  `Papers.arxiv_2210_08420.card_arcs_eq_card_vertices_mul`: regularity, simple-graph bridges,
  and handshaking identity.
- `Papers.arxiv_2210_08420.TailedVertex`, `Papers.arxiv_2210_08420.TailedArc`,
  `Papers.arxiv_2210_08420.tailedGraph`, `Papers.arxiv_2210_08420.tailedInArcs`,
  `Papers.arxiv_2210_08420.tailedDegree`, `Papers.arxiv_2210_08420.coreDist`: the tailed
  graph `\tilde{G}`, incoming-arc finsets, degree formulas, and core-distance metric.
-/

@[expose] public section

namespace Papers.arxiv_2210_08420

/-- Scoped `Fintype` instance on vertices of `H.toSerreGraph`. -/
scoped instance instFintypeToSerreGraphV {V : Type*} (H : SimpleGraph V) [Fintype V] :
    Fintype H.toSerreGraph.V :=
  ‹Fintype V›

/-- Scoped `Fintype` instance on darts of `H.toSerreGraph`. -/
scoped instance instFintypeToSerreGraphE {V : Type*} (H : SimpleGraph V) [Fintype H.Dart] :
    Fintype H.toSerreGraph.E :=
  ‹Fintype H.Dart›

/-- Scoped `DecidableEq` instance on vertices of `H.toSerreGraph`. -/
scoped instance instDecidableEqToSerreGraphV {V : Type*} (H : SimpleGraph V) [DecidableEq V] :
    DecidableEq H.toSerreGraph.V :=
  ‹DecidableEq V›

/-- Scoped `DecidableEq` instance on darts of `H.toSerreGraph`. -/
scoped instance instDecidableEqToSerreGraphE {V : Type*} (H : SimpleGraph V) [DecidableEq H.Dart] :
    DecidableEq H.toSerreGraph.E :=
  ‹DecidableEq H.Dart›

section DegreeAndRegularity

/-- Finite set of arcs in `Γ` with terminal vertex `u`. -/
def inArcs (Γ : TauCeti.SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V] (u : Γ.V) : Finset Γ.E :=
  Finset.univ.filter (fun a ↦ Γ.tgt a = u)

@[simp]
theorem mem_inArcs (Γ : TauCeti.SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V]
    {u : Γ.V} {a : Γ.E} :
    a ∈ inArcs Γ u ↔ Γ.tgt a = u := by
  simp [inArcs]

/-- Finite set of arcs in `Γ` with origin vertex `u`. -/
def outArcs (Γ : TauCeti.SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V] (u : Γ.V) : Finset Γ.E :=
  Finset.univ.filter (fun a ↦ Γ.src a = u)

@[simp]
theorem mem_outArcs (Γ : TauCeti.SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V]
    {u : Γ.V} {a : Γ.E} :
    a ∈ outArcs Γ u ↔ Γ.src a = u := by
  simp [outArcs]

/-- Degree `d(u) = |{a ∈ E | t(a) = u}|` of a vertex `u ∈ Γ.V` in a finite `TauCeti.SerreGraph`. -/
def degree (Γ : TauCeti.SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V] (u : Γ.V) : ℕ :=
  (inArcs Γ u).card

theorem degree_def (Γ : TauCeti.SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V] (u : Γ.V) :
    degree Γ u = (inArcs Γ u).card :=
  rfl

/-- In a symmetric digraph, out-degree equals in-degree `d(u)`. -/
theorem card_outArcs_eq_degree (Γ : TauCeti.SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V]
    (u : Γ.V) :
    (outArcs Γ u).card = degree Γ u := by
  rw [degree_def]
  refine Finset.card_bij (fun a _ ↦ Γ.rev a) ?_ ?_ ?_
  · intro a ha
    rw [mem_inArcs, Γ.tgt_rev]
    exact (mem_outArcs Γ).mp ha
  · intro a₁ _ a₂ _ h
    exact Γ.rev_injective h
  · intro b hb
    refine ⟨Γ.rev b, ?_, Γ.rev_rev b⟩
    rw [mem_outArcs, Γ.src_rev]
    exact (mem_inArcs Γ).mp hb

/-- A finite symmetric digraph `Γ` is `κ`-regular if `d(u) = κ` for every vertex `u ∈ Γ.V`. -/
def IsRegular (Γ : TauCeti.SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V] (κ : ℕ) : Prop :=
  ∀ u : Γ.V, degree Γ u = κ

theorem isRegular_def (Γ : TauCeti.SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V] (κ : ℕ) :
    IsRegular Γ κ ↔ ∀ u : Γ.V, degree Γ u = κ :=
  Iff.rfl

theorem IsRegular.degree_eq (Γ : TauCeti.SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V]
    {κ : ℕ} (hreg : IsRegular Γ κ) (u : Γ.V) :
    degree Γ u = κ :=
  hreg u

theorem IsRegular.card_inArcs_eq (Γ : TauCeti.SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V]
    {κ : ℕ} (hreg : IsRegular Γ κ) (u : Γ.V) :
    (inArcs Γ u).card = κ :=
  hreg u

theorem IsRegular.card_outArcs_eq (Γ : TauCeti.SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V]
    {κ : ℕ} (hreg : IsRegular Γ κ) (u : Γ.V) :
    (outArcs Γ u).card = κ := by
  rw [card_outArcs_eq_degree, hreg u]

/-- Vertex degree in `H.toSerreGraph` agrees with `H.degree` for any finite `SimpleGraph`. -/
theorem degree_toSerreGraph {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] [Fintype H.Dart] (u : V) :
    degree H.toSerreGraph u = H.degree u := by
  let u' : H.toSerreGraph.V := u
  change degree H.toSerreGraph u' = H.degree u
  rw [degree_def, ← SimpleGraph.card_neighborSet_eq_degree, ← Finset.card_univ]
  refine Finset.card_bij
    (fun d hd ↦ ⟨d.toProd.1, (SimpleGraph.mem_neighborSet H u d.toProd.1).mpr
      ((by
        have ht : H.toSerreGraph.tgt d = u' := (mem_inArcs H.toSerreGraph).mp hd
        have ht' : (d.snd : V) = u := ht
        exact ht') ▸ d.adj.symm)⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro d₁ hd₁ d₂ hd₂ h
    have hfst : d₁.toProd.1 = d₂.toProd.1 := Subtype.ext_iff.mp h
    have hsnd₁ : d₁.toProd.2 = u := (mem_inArcs H.toSerreGraph).mp hd₁
    have hsnd₂ : d₂.toProd.2 = u := (mem_inArcs H.toSerreGraph).mp hd₂
    exact SimpleGraph.Dart.ext _ _ (Prod.ext hfst (hsnd₁.trans hsnd₂.symm))
  · intro v _
    have hadj : H.Adj v.1 u := (SimpleGraph.mem_neighborSet H u v.1).mp v.2 |>.symm
    let d' : H.toSerreGraph.E := ⟨(v.1, u), hadj⟩
    refine ⟨d', ?_, Subtype.ext rfl⟩
    rw [mem_inArcs]
    rfl

/-- A finite `SimpleGraph` is `κ`-regular iff its induced `TauCeti.SerreGraph` is `κ`-regular. -/
theorem isRegular_toSerreGraph_iff {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] [Fintype H.Dart] (κ : ℕ) :
    IsRegular H.toSerreGraph κ ↔ H.IsRegularOfDegree κ := by
  refine ⟨fun h u ↦ ?_, fun h u ↦ ?_⟩
  · rw [← degree_toSerreGraph H u]
    exact h u
  · rw [degree_toSerreGraph H u]
    exact h u

/-- Handshaking identity: in a finite `κ`-regular symmetric digraph, `|E| = |V| * κ`. -/
theorem card_arcs_eq_card_vertices_mul (Γ : TauCeti.SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] {κ : ℕ} (hreg : IsRegular Γ κ) :
    Fintype.card Γ.E = Fintype.card Γ.V * κ := by
  classical
  have hpart : (Finset.univ : Finset Γ.E) = Finset.univ.biUnion (inArcs Γ) := by
    ext a
    simp
  rw [← Finset.card_univ, hpart, Finset.card_biUnion]
  · simp [← degree_def, hreg.degree_eq]
  · intro u _ v _ huv
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a hau hav
    rw [mem_inArcs] at hau hav
    exact huv (hau.symm.trans hav)

end DegreeAndRegularity

section Connectivity

/-- Connectedness of `H.toSerreGraph` agrees with `SimpleGraph.Connected`. -/
theorem connected_toSerreGraph_iff {V : Type*} (H : SimpleGraph V) :
    H.toSerreGraph.Connected ↔ H.Connected := by
  rw [H.toSerreGraph.connected_iff, H.toSerreGraph.preconnected_iff]
  constructor
  · rintro ⟨hne, hpre⟩
    refine { preconnected := fun u v ↦ ?_, nonempty := hne }
    obtain ⟨p⟩ := hpre u v
    induction p with
    | nil => exact SimpleGraph.Reachable.refl u
    | @cons b c _ e ih =>
      rcases e with ⟨d, h1, h2⟩
      change d.fst = b at h1
      change d.snd = c at h2
      exact ih.trans (show H.Adj b c by rw [← h1, ← h2]; exact d.adj).reachable
  · intro h
    refine ⟨h.nonempty, fun u v ↦ ?_⟩
    obtain ⟨w⟩ := h.preconnected u v
    induction w with
    | nil => exact ⟨.nil⟩
    | @cons a b c hadj _ ih =>
      obtain ⟨q⟩ := ih
      exact ⟨(Quiver.Hom.toPath (⟨⟨(a, b), hadj⟩, rfl, rfl⟩ :
        Quiver.Hom (V := H.toSerreGraph.V) a b)).comp q⟩

/-- Any function constant along every arc of a connected `TauCeti.SerreGraph` is globally
constant. -/
theorem eq_const_of_forall_arc_eq {Γ : TauCeti.SerreGraph} (hconn : Γ.Connected)
    {β : Type*} {f : Γ.V → β} (harc : ∀ a : Γ.E, f (Γ.tgt a) = f (Γ.src a)) (u v : Γ.V) :
    f u = f v := by
  obtain ⟨_, hpre⟩ := (TauCeti.SerreGraph.connected_iff Γ).mp hconn
  obtain ⟨p⟩ := (TauCeti.SerreGraph.preconnected_iff Γ).mp hpre u v
  induction p with
  | nil => rfl
  | @cons y z p e ih =>
    exact ih.trans (by rw [← e.2.2, harc e.1, e.2.1])

/-- A finite connected `TauCeti.SerreGraph` has at least one vertex (`0 < |V|`). -/
theorem card_pos_of_connected {Γ : TauCeti.SerreGraph} [Fintype Γ.V] (hconn : Γ.Connected) :
    0 < Fintype.card Γ.V := by
  obtain ⟨hne, _⟩ := (TauCeti.SerreGraph.connected_iff Γ).mp hconn
  exact @Fintype.card_pos Γ.V _ hne

end Connectivity

section TailedGraph

/-- Vertex set `\tilde{V} = V × ℕ` of the tailed graph `\tilde{G}`, where `(u, 0)` is the core
vertex `u ∈ V` and `(u, n + 1)` is the `(n + 1)`-st vertex along the tail attached to `u`. -/
abbrev TailedVertex (V : Type*) : Type _ := V × ℕ

/-- Arc set `\tilde{A} = A ⊕ (V × ℕ × Bool)` of the tailed graph `\tilde{G}`, comprising internal
arcs `Sum.inl a`, outward tail arcs `Sum.inr (u, n, true)` from `(u, n)` to `(u, n + 1)`, and
inward tail arcs `Sum.inr (u, n, false)` from `(u, n + 1)` to `(u, n)`. -/
abbrev TailedArc (V A : Type*) : Type _ := A ⊕ (V × ℕ × Bool)

/-- The tailed graph `\tilde{G} = (\tilde{V}, \tilde{A})` ("hedgehog") obtained by joining a
semi-infinite path to every vertex of `Γ`. -/
def tailedGraph (Γ : TauCeti.SerreGraph) : TauCeti.SerreGraph where
  V := TailedVertex Γ.V
  E := TailedArc Γ.V Γ.E
  src
    | Sum.inl a => (Γ.src a, 0)
    | Sum.inr (u, n, true) => (u, n)
    | Sum.inr (u, n, false) => (u, n + 1)
  rev
    | Sum.inl a => Sum.inl (Γ.rev a)
    | Sum.inr (u, n, b) => Sum.inr (u, n, !b)
  rev_rev e := by
    rcases e with a | ⟨u, n, b⟩
    · simp
    · cases b <;> rfl
  rev_ne e := by
    rcases e with a | ⟨u, n, b⟩
    · exact fun h ↦ Γ.rev_ne a (Sum.inl.inj h)
    · cases b <;> simp

@[simp]
theorem tailedGraph_src_inl (Γ : TauCeti.SerreGraph) (a : Γ.E) :
    (tailedGraph Γ).src (Sum.inl a) = (Γ.src a, 0) :=
  rfl

@[simp]
theorem tailedGraph_src_tail_out (Γ : TauCeti.SerreGraph) (u : Γ.V) (n : ℕ) :
    (tailedGraph Γ).src (Sum.inr (u, n, true)) = (u, n) :=
  rfl

@[simp]
theorem tailedGraph_src_tail_in (Γ : TauCeti.SerreGraph) (u : Γ.V) (n : ℕ) :
    (tailedGraph Γ).src (Sum.inr (u, n, false)) = (u, n + 1) :=
  rfl

@[simp]
theorem tailedGraph_rev_inl (Γ : TauCeti.SerreGraph) (a : Γ.E) :
    (tailedGraph Γ).rev (Sum.inl a) = Sum.inl (Γ.rev a) :=
  rfl

@[simp]
theorem tailedGraph_rev_inr (Γ : TauCeti.SerreGraph) (u : Γ.V) (n : ℕ) (b : Bool) :
    (tailedGraph Γ).rev (Sum.inr (u, n, b)) = Sum.inr (u, n, !b) :=
  rfl

@[simp]
theorem tailedGraph_tgt_inl (Γ : TauCeti.SerreGraph) (a : Γ.E) :
    (tailedGraph Γ).tgt (Sum.inl a) = (Γ.tgt a, 0) :=
  rfl

@[simp]
theorem tailedGraph_tgt_tail_out (Γ : TauCeti.SerreGraph) (u : Γ.V) (n : ℕ) :
    (tailedGraph Γ).tgt (Sum.inr (u, n, true)) = (u, n + 1) :=
  rfl

@[simp]
theorem tailedGraph_tgt_tail_in (Γ : TauCeti.SerreGraph) (u : Γ.V) (n : ℕ) :
    (tailedGraph Γ).tgt (Sum.inr (u, n, false)) = (u, n) :=
  rfl

/-- Finite set of all arcs in `\tilde{G}` terminating at vertex `v ∈ \tilde{V}`. -/
def tailedInArcs (Γ : TauCeti.SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E]
    (v : TailedVertex Γ.V) : Finset (TailedArc Γ.V Γ.E) :=
  match v with
  | (u, 0) => insert (Sum.inr (u, 0, false)) ((inArcs Γ u).image Sum.inl)
  | (u, n + 1) => {Sum.inr (u, n, true), Sum.inr (u, n + 1, false)}

@[simp]
theorem tailedInArcs_core (Γ : TauCeti.SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V]
    [DecidableEq Γ.E] (u : Γ.V) :
    tailedInArcs Γ (u, 0) = insert (Sum.inr (u, 0, false)) ((inArcs Γ u).image Sum.inl) :=
  rfl

@[simp]
theorem tailedInArcs_tail (Γ : TauCeti.SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V]
    [DecidableEq Γ.E] (u : Γ.V) (n : ℕ) :
    tailedInArcs Γ (u, n + 1) = {Sum.inr (u, n, true), Sum.inr (u, n + 1, false)} :=
  rfl

@[simp]
theorem mem_tailedInArcs (Γ : TauCeti.SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V]
    [DecidableEq Γ.E] (v : TailedVertex Γ.V) (e : TailedArc Γ.V Γ.E) :
    e ∈ tailedInArcs Γ v ↔ (tailedGraph Γ).tgt e = v := by
  rcases v with ⟨u, _ | n⟩
  · rcases e with a | ⟨w, m, b⟩
    · simp only [tailedInArcs_core, Finset.mem_insert, reduceCtorEq, Finset.mem_image,
        Sum.inl.injEq, exists_eq_right, false_or, mem_inArcs, tailedGraph_tgt_inl]
      exact ⟨fun h ↦ Prod.ext h rfl, fun h ↦ congrArg Prod.fst h⟩
    · cases b
      · cases m
        · simp only [tailedInArcs_core, Finset.mem_insert, Sum.inr.injEq, Prod.mk.injEq,
            and_true, Finset.mem_image, reduceCtorEq, and_false, exists_false, or_false,
            tailedGraph_tgt_tail_in]
          exact ⟨fun h ↦ Prod.ext h rfl, fun h ↦ congrArg Prod.fst h⟩
        · simp only [tailedGraph_tgt_tail_in]
          refine ⟨by simp [tailedInArcs_core], fun h ↦ ?_⟩
          have h2 : (_ + 1 : ℕ) = 0 := congrArg Prod.snd h
          omega
      · simp only [tailedGraph_tgt_tail_out]
        refine ⟨by simp [tailedInArcs_core], fun h ↦ ?_⟩
        have h2 : (m + 1 : ℕ) = 0 := congrArg Prod.snd h
        omega
  · rcases e with a | ⟨w, m, b⟩
    · simp only [tailedGraph_tgt_inl]
      refine ⟨by simp [tailedInArcs_tail], fun h ↦ ?_⟩
      have h2 : (0 : ℕ) = n + 1 := congrArg Prod.snd h
      omega
    · cases b
      · simp only [tailedInArcs_tail, Finset.mem_insert, Sum.inr.injEq, Prod.mk.injEq,
          Bool.false_eq_true, and_false, Finset.mem_singleton, and_true, false_or,
          tailedGraph_tgt_tail_in]
        exact ⟨fun h ↦ Prod.ext h.1 h.2,
          fun h ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
      · simp only [tailedInArcs_tail, Finset.mem_insert, Sum.inr.injEq, Prod.mk.injEq, and_true,
          Finset.mem_singleton, Bool.true_eq_false, and_false, or_false, tailedGraph_tgt_tail_out]
        exact ⟨fun h ↦ Prod.ext h.1 (congrArg Nat.succ h.2),
          fun h ↦ ⟨congrArg Prod.fst h, Nat.succ.inj (congrArg Prod.snd h)⟩⟩

/-- Degree `\tilde{d}(v)` of a vertex `v ∈ \tilde{V}` in the tailed graph `\tilde{G}`. -/
def tailedDegree (Γ : TauCeti.SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E]
    (v : TailedVertex Γ.V) : ℕ :=
  (tailedInArcs Γ v).card

theorem tailedDegree_def (Γ : TauCeti.SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V]
    [DecidableEq Γ.E] (v : TailedVertex Γ.V) :
    tailedDegree Γ v = (tailedInArcs Γ v).card :=
  rfl

/-- Core vertex degree formula in `\tilde{G}`: `\tilde{d}(u, 0) = d(u) + 1` for every `u ∈ V`. -/
theorem tailedDegree_core (Γ : TauCeti.SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V]
    [DecidableEq Γ.E] (u : Γ.V) :
    tailedDegree Γ (u, 0) = degree Γ u + 1 := by
  rw [tailedDegree_def, tailedInArcs_core,
    Finset.card_insert_of_notMem (a := Sum.inr (u, 0, false)) (by simp),
    Finset.card_image_of_injective _ Sum.inl_injective, degree_def]

/-- Tail vertex degree formula in `\tilde{G}`: every tail vertex `(u, n + 1)` has degree `2`. -/
theorem tailedDegree_tail (Γ : TauCeti.SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V]
    [DecidableEq Γ.E] (u : Γ.V) (n : ℕ) :
    tailedDegree Γ (u, n + 1) = 2 := by
  rw [tailedDegree_def, tailedInArcs_tail, Finset.card_pair (by simp)]

/-- In a `κ`-regular graph `Γ`, every core vertex `(u, 0)` has degree `κ + 1` in `\tilde{G}`. -/
theorem tailedDegree_core_of_isRegular (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] (κ : ℕ) (hreg : IsRegular Γ κ) (u : Γ.V) :
    tailedDegree Γ (u, 0) = κ + 1 := by
  rw [tailedDegree_core, hreg u]

/-- Distance `dist(v; G)` in `\tilde{G}` from a vertex `v ∈ \tilde{V}` to the core graph `G`. -/
def coreDist {V : Type*} (v : TailedVertex V) : ℕ :=
  v.2

@[simp]
theorem coreDist_mk {V : Type*} (u : V) (n : ℕ) : coreDist (u, n) = n :=
  rfl

/-- Canonical inward path along the tail from `(u, n)` to the core vertex `(u, 0)`, of length
`n = coreDist (u, n)`. -/
def tailInwardPath (Γ : TauCeti.SerreGraph) (u : Γ.V) :
    ∀ n : ℕ, (tailedGraph Γ).Path (u, n) (u, 0)
  | 0 => .nil
  | n + 1 =>
    (Quiver.Hom.toPath
      (⟨Sum.inr (u, n, false), rfl, rfl⟩ :
        Quiver.Hom (V := (tailedGraph Γ).V) (u, n + 1) (u, n))).comp
      (tailInwardPath Γ u n)

@[simp]
theorem tailInwardPath_length (Γ : TauCeti.SerreGraph) (u : Γ.V) (n : ℕ) :
    (tailInwardPath Γ u n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [tailInwardPath]
    have hcomp :
        @Quiver.Path.length (tailedGraph Γ).V (tailedGraph Γ).toQuiver (u, n + 1) (u, 0)
          (@Quiver.Path.comp (tailedGraph Γ).V (tailedGraph Γ).toQuiver (u, n + 1) (u, n) (u, 0)
            (@Quiver.Hom.toPath (tailedGraph Γ).V (tailedGraph Γ).toQuiver (u, n + 1) (u, n)
              ⟨Sum.inr (u, n, false), rfl, rfl⟩)
            (tailInwardPath Γ u n)) =
        @Quiver.Path.length (tailedGraph Γ).V (tailedGraph Γ).toQuiver (u, n + 1) (u, n)
          (@Quiver.Hom.toPath (tailedGraph Γ).V (tailedGraph Γ).toQuiver (u, n + 1) (u, n)
            ⟨Sum.inr (u, n, false), rfl, rfl⟩) +
        @Quiver.Path.length (tailedGraph Γ).V (tailedGraph Γ).toQuiver (u, n) (u, 0)
          (tailInwardPath Γ u n) :=
      @Quiver.Path.length_comp (tailedGraph Γ).V (tailedGraph Γ).toQuiver _ _ _ _ _
    have hstep :
        @Quiver.Path.length (tailedGraph Γ).V (tailedGraph Γ).toQuiver (u, n + 1) (u, n)
          (@Quiver.Hom.toPath (tailedGraph Γ).V (tailedGraph Γ).toQuiver (u, n + 1) (u, n)
            ⟨Sum.inr (u, n, false), rfl, rfl⟩) = 1 :=
      @Quiver.Path.length_toPath (tailedGraph Γ).V (tailedGraph Γ).toQuiver _ _ _
    change @Quiver.Path.length (tailedGraph Γ).V (tailedGraph Γ).toQuiver (u, n + 1) (u, 0) _ =
      n + 1
    rw [hcomp, hstep]
    change 1 + (tailInwardPath Γ u n).length = n + 1
    rw [ih, add_comm]

private def liftCorePath (Γ : TauCeti.SerreGraph) :
    ∀ {u w : Γ.V}, Γ.Path u w → (tailedGraph Γ).Path (u, 0) (w, 0)
  | _, _, .nil => .nil
  | _, _, .cons p e =>
    (liftCorePath Γ p).cons
      ⟨Sum.inl e.1,
        by change (Γ.src e.1, 0) = (_, 0); rw [e.2.1],
        by change (Γ.tgt e.1, 0) = (_, 0); rw [e.2.2]⟩

private theorem coreDist_le_add_length (Γ : TauCeti.SerreGraph)
    {v w : (tailedGraph Γ).V} (p : (tailedGraph Γ).Path v w) :
    v.2 ≤ w.2 + p.length := by
  induction p with
  | nil => omega
  | @cons y z q e ih =>
    have hstep : ((tailedGraph Γ).src e.1).2 ≤ ((tailedGraph Γ).tgt e.1).2 + 1 := by
      rcases e.1 with a | ⟨u, n, b⟩
      · simp
      · cases b
        · simp
        · simp
          omega
    have hsrc : ((tailedGraph Γ).src e.1).2 = y.2 := congrArg Prod.snd e.2.1
    have htgt : ((tailedGraph Γ).tgt e.1).2 = z.2 := congrArg Prod.snd e.2.2
    have hy : y.2 ≤ z.2 + 1 := by omega
    rw [Quiver.Path.length_cons]
    omega

/-- `coreDist v` is at most the length of any path in `\tilde{G}` from `v` to a core vertex
`(u₀, 0)`. -/
theorem coreDist_le_path_length (Γ : TauCeti.SerreGraph)
    {v : TailedVertex Γ.V} {u₀ : Γ.V} (p : (tailedGraph Γ).Path v (u₀, 0)) :
    coreDist v ≤ p.length := by
  simpa [coreDist] using coreDist_le_add_length Γ p

/-- `coreDist (u, n)` equals the `TauCeti.SerreGraph.dist` in `tailedGraph Γ` from `(u, n)` to
`(u, 0)`. -/
theorem coreDist_eq_dist (Γ : TauCeti.SerreGraph) (u : Γ.V) (n : ℕ) :
    (tailedGraph Γ).dist (u, n) (u, 0) = coreDist (u, n) := by
  apply le_antisymm
  · calc (tailedGraph Γ).dist (u, n) (u, 0)
        ≤ (tailInwardPath Γ u n).length :=
          TauCeti.SerreGraph.dist_le_length (tailInwardPath Γ u n)
      _ = coreDist (u, n) := by simp
  · obtain ⟨p, hp⟩ := TauCeti.SerreGraph.exists_length_eq_dist ⟨tailInwardPath Γ u n⟩
    rw [← hp]
    exact coreDist_le_path_length Γ p

/-- When `Γ` is connected, `coreDist v` equals the infimum of `(tailedGraph Γ).dist v (w, 0)` over
all core vertices `w ∈ Γ.V`. -/
theorem coreDist_eq_iInf_dist {Γ : TauCeti.SerreGraph} (hconn : Γ.Connected)
    (v : TailedVertex Γ.V) :
    coreDist v = ⨅ w : Γ.V, (tailedGraph Γ).dist v (w, 0) := by
  rcases v with ⟨u, n⟩
  have : Nonempty Γ.V := ⟨u⟩
  obtain ⟨_, hpre⟩ := (TauCeti.SerreGraph.connected_iff Γ).mp hconn
  apply le_antisymm
  · refine le_ciInf fun w ↦ ?_
    obtain ⟨q⟩ := (TauCeti.SerreGraph.preconnected_iff Γ).mp hpre u w
    have hreach : Nonempty ((tailedGraph Γ).Path (u, n) (w, 0)) :=
      ⟨(tailInwardPath Γ u n).comp (liftCorePath Γ q)⟩
    obtain ⟨p, hp⟩ := TauCeti.SerreGraph.exists_length_eq_dist hreach
    rw [← hp]
    exact coreDist_le_path_length Γ p
  · calc ⨅ w : Γ.V, (tailedGraph Γ).dist (u, n) (w, 0)
        ≤ (tailedGraph Γ).dist (u, n) (u, 0) := ciInf_le (OrderBot.bddBelow _) u
      _ = coreDist (u, n) := coreDist_eq_dist Γ u n

end TailedGraph

end Papers.arxiv_2210_08420
