module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Cros, Pierre-Olivier Amblard,
   Christophe Prieur, Jean-François Da Rocha, "Conic Frameworks Infinitesimal Rigidity",
   arXiv:2207.03310 (arXiv:2207.03310v1), https://arxiv.org/abs/2207.03310. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2207_03310.InfinitesimalRigidity

/-!
# Conic Graphs, Digraph Equivalence, Union Decompositions, and Graph-Level Rigidity

Undirected conic multigraphs $(V, E_S, E_D)$, equivalence of directed graphs, union decompositions
$G \cup H = (V, E_G \triangle E_H, E_G \cap E_H)$ into Euclidean graphs, and graph-level conic
rigidity, independence, and minimal rigidity in $\mathbb{R}^d$, formalizing Section 4.1 and the
definitions of Section 4.3 of Cros, Amblard, Prieur, and Da Rocha, *Conic Frameworks Infinitesimal
Rigidity* (`arXiv:2207.03310v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2207.03310».ConicGraph`, `Papers.«arxiv-2207.03310».toConicGraph`,
  `Papers.«arxiv-2207.03310».AreConicEquivalent`,
  `Papers.«arxiv-2207.03310».exists_isLoopless_toConicGraph_eq`:
  conic multigraphs $(V, E_S, E_D)$ and their correspondence with equivalence classes of loopless
  directed graphs.
* `Papers.«arxiv-2207.03310».ConicGraph.ofUnion`,
  `Papers.«arxiv-2207.03310».IsConicDecomposition`,
  `Papers.«arxiv-2207.03310».IsConicDecomposition.edgeCount_eq`:
  union $G \cup H$ of two Euclidean graphs and decompositions of a conic graph.
* `Papers.«arxiv-2207.03310».ConicGraph.IsRigidIn`,
  `Papers.«arxiv-2207.03310».ConicGraph.IsIndependentIn`,
  `Papers.«arxiv-2207.03310».ConicGraph.IsMinimallyRigidIn`,
  `Papers.«arxiv-2207.03310».isRigidityIndep_iff_forall_isGenericConfig_row`,
  `Papers.«arxiv-2207.03310».isMinimallyRigidGraph_iff_isRigidityIndep_and_card_edgeSet`:
  generic rigidity, independence, and minimal rigidity of conic and Euclidean graphs in
  $\mathbb{R}^d$.

## Source correspondence

* `article.tex` (`arXiv:2207.03310v1`):
  - Conic graphs & digraph equivalence (L348–380): `ConicGraph`, `toConicGraph`,
    `AreConicEquivalent`, `ConicGraph.IsRigidIn`.
  - Union & decompositions (L381–435): `ConicGraph.ofUnion`, `IsConicDecomposition`.
  - Independence & minimal rigidity definitions (L529–546): `ConicGraph.IsIndependentIn`,
    `ConicGraph.IsMinimallyRigidIn`, `isRigidityIndep_iff_forall_isGenericConfig_row`,
    `isMinimallyRigidGraph_iff_isRigidityIndep_and_card_edgeSet`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2207_03310

section ConicGraphs

variable {V : Type*}

/-- An undirected conic graph $(V, E_S, E_D)$ consists of disjoint simple and double undirected edge
sets on $V$, represented by disjoint `SimpleGraph V` components. -/
@[ext]
structure ConicGraph (V : Type*) where
  /-- Graph $G_S = (V, E_S)$ of simple (multiplicity-$1$) undirected edges. -/
  simpleGraph : SimpleGraph V
  /-- Graph $G_D = (V, E_D)$ of double (multiplicity-$2$) undirected edges. -/
  doubleGraph : SimpleGraph V
  /-- Disjointness $E_S \cap E_D = \emptyset$ of simple and double edges. -/
  disjoint : Disjoint simpleGraph doubleGraph

/-- Underlying simple edge set $E_S \subseteq \mathrm{Sym2}\,V$ of a conic graph. -/
def ConicGraph.simpleEdges (C : ConicGraph V) : Set (Sym2 V) :=
  C.simpleGraph.edgeSet

/-- Underlying double edge set $E_D \subseteq \mathrm{Sym2}\,V$ of a conic graph. -/
def ConicGraph.doubleEdges (C : ConicGraph V) : Set (Sym2 V) :=
  C.doubleGraph.edgeSet

/-- Simple and double edge sets of a conic graph are disjoint. -/
theorem ConicGraph.disjoint_edges (C : ConicGraph V) :
    Disjoint C.simpleEdges C.doubleEdges := by
  rw [Set.disjoint_iff]
  rintro e ⟨heS, heD⟩
  induction e using Sym2.inductionOn with | _ u w =>
  exact SimpleGraph.disjoint_left.mp C.disjoint u w (C.simpleGraph.mem_edgeSet.mp heS)
    (C.doubleGraph.mem_edgeSet.mp heD)

/-- Number of edges $|E_S| + 2|E_D|$ of a conic graph $(V, E_S, E_D)$. -/
noncomputable def ConicGraph.edgeCount (C : ConicGraph V) : ℕ :=
  Nat.card C.simpleGraph.edgeSet + 2 * Nat.card C.doubleGraph.edgeSet

/-- Definitional equation for `ConicGraph.edgeCount`. -/
theorem ConicGraph.edgeCount_def (C : ConicGraph V) :
    C.edgeCount = Nat.card C.simpleGraph.edgeSet + 2 * Nat.card C.doubleGraph.edgeSet := by rfl

/-- The conic graph $(V, E_S, E_D)$ associated with a directed graph $\Gamma$, having
$E_S = E(\Gamma^{\mathrm{incl}}) \setminus E(\Gamma^{\mathrm{strict}})$ and
$E_D = E(\Gamma^{\mathrm{strict}})$. -/
def toConicGraph (Γ : Digraph V) : ConicGraph V where
  simpleGraph := Γ.toSimpleGraphInclusive \ Γ.toSimpleGraphStrict
  doubleGraph := Γ.toSimpleGraphStrict
  disjoint := disjoint_sdiff_self_left

@[simp]
theorem toConicGraph_simpleGraph (Γ : Digraph V) :
    (toConicGraph Γ).simpleGraph = Γ.toSimpleGraphInclusive \ Γ.toSimpleGraphStrict := by rfl

@[simp]
theorem toConicGraph_doubleGraph (Γ : Digraph V) :
    (toConicGraph Γ).doubleGraph = Γ.toSimpleGraphStrict := by rfl

/-- The union $G_S \sqcup G_D$ of the simple and double graphs of `toConicGraph Γ` recovers
`Γ.toSimpleGraphInclusive`. -/
theorem toConicGraph_sup_eq_inclusive (Γ : Digraph V) :
    (toConicGraph Γ).simpleGraph ⊔ (toConicGraph Γ).doubleGraph = Γ.toSimpleGraphInclusive := by
  refine sdiff_sup_cancel fun u w huw ↦ ?_
  exact ⟨huw.1, .inl huw.2.1⟩

/-- Two directed graphs on $V$ are conic-equivalent if they have the same associated conic graph. -/
def AreConicEquivalent (Γ₁ Γ₂ : Digraph V) : Prop :=
  toConicGraph Γ₁ = toConicGraph Γ₂

/-- Definitional equation for `AreConicEquivalent`. -/
theorem areConicEquivalent_def (Γ₁ Γ₂ : Digraph V) :
    AreConicEquivalent Γ₁ Γ₂ = (toConicGraph Γ₁ = toConicGraph Γ₂) := by rfl

/-- Unfolding characterization of `AreConicEquivalent`. -/
theorem areConicEquivalent_iff {Γ₁ Γ₂ : Digraph V} :
    AreConicEquivalent Γ₁ Γ₂ ↔ toConicGraph Γ₁ = toConicGraph Γ₂ := by rfl

/-- Reflexivity of `AreConicEquivalent`. -/
theorem AreConicEquivalent.refl (Γ : Digraph V) : AreConicEquivalent Γ Γ := by
  rw [areConicEquivalent_iff]

/-- Symmetry of `AreConicEquivalent`. -/
@[symm]
theorem AreConicEquivalent.symm {Γ₁ Γ₂ : Digraph V} (h : AreConicEquivalent Γ₁ Γ₂) :
    AreConicEquivalent Γ₂ Γ₁ := by
  rw [areConicEquivalent_iff] at h ⊢
  exact h.symm

/-- Transitivity of `AreConicEquivalent`. -/
@[trans]
theorem AreConicEquivalent.trans {Γ₁ Γ₂ Γ₃ : Digraph V}
    (h₁ : AreConicEquivalent Γ₁ Γ₂) (h₂ : AreConicEquivalent Γ₂ Γ₃) : AreConicEquivalent Γ₁ Γ₃ := by
  rw [areConicEquivalent_iff] at h₁ h₂ ⊢
  exact h₁.trans h₂

/-- Characterization of conic equivalence via inclusive and strict underlying simple graphs. -/
theorem areConicEquivalent_iff_inclusive_and_strict {Γ₁ Γ₂ : Digraph V} :
    AreConicEquivalent Γ₁ Γ₂ ↔
      Γ₁.toSimpleGraphInclusive = Γ₂.toSimpleGraphInclusive ∧
        Γ₁.toSimpleGraphStrict = Γ₂.toSimpleGraphStrict := by
  rw [areConicEquivalent_iff, ConicGraph.ext_iff, toConicGraph_simpleGraph,
    toConicGraph_simpleGraph, toConicGraph_doubleGraph, toConicGraph_doubleGraph]
  refine ⟨fun ⟨hs, hd⟩ ↦ ⟨?_, hd⟩, fun ⟨hi, hd⟩ ↦ ⟨by rw [hi, hd], hd⟩⟩
  rw [← toConicGraph_sup_eq_inclusive Γ₁, ← toConicGraph_sup_eq_inclusive Γ₂,
    toConicGraph_simpleGraph, toConicGraph_doubleGraph, hs, hd]
  rfl

/-- Every conic graph $C$ is realized as `toConicGraph Γ` for a loopless digraph $\Gamma$. -/
theorem exists_isLoopless_toConicGraph_eq (C : ConicGraph V) :
    ∃ Γ : Digraph V, Γ.IsLoopless ∧ toConicGraph Γ = C := by
  obtain ⟨D, hD⟩ := C.simpleGraph.exists_isOrientationOf
  refine ⟨D ⊔ C.doubleGraph.toDigraph, fun v hv ↦ hv.elim (hD.isLoopless v)
    (C.doubleGraph.isLoopless_toDigraph v), ?_⟩
  have hdisj : ∀ u w : V, ¬ (C.simpleGraph.Adj u w ∧ C.doubleGraph.Adj u w) :=
    fun u w ⟨h1, h2⟩ ↦ SimpleGraph.disjoint_left.mp C.disjoint u w h1 h2
  have hstrict : (D ⊔ C.doubleGraph.toDigraph).toSimpleGraphStrict = C.doubleGraph := by
    ext u w
    simp only [Digraph.toSimpleGraphStrict, Digraph.sup_adj, SimpleGraph.toDigraph_adj]
    refine ⟨fun ⟨_, h1, h2⟩ ↦ ?_, fun hd ↦ ⟨hd.ne, .inr hd, .inr hd.symm⟩⟩
    rcases h1 with hs1 | hd1
    · rcases h2 with hs2 | hd2
      · exact (hD.isOriented.not_adj_symm hs1 hs2).elim
      · exact hd2.symm
    · exact hd1
  have hincl : (D ⊔ C.doubleGraph.toDigraph).toSimpleGraphInclusive =
      C.simpleGraph ⊔ C.doubleGraph := by
    ext u w
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, Digraph.sup_adj,
      SimpleGraph.toDigraph_adj, SimpleGraph.sup_adj]
    refine ⟨fun ⟨_, hor⟩ ↦ ?_, fun hor ↦ ?_⟩
    · rcases hor with (hs | hd) | (hs | hd)
      · exact .inl (hD.adj_of_adj hs)
      · exact .inr hd
      · exact .inl (hD.adj_of_adj hs).symm
      · exact .inr hd.symm
    · rcases hor with hs | hd
      · exact ⟨hs.ne, (hD.adj_or_adj_of_adj hs).imp Or.inl Or.inl⟩
      · exact ⟨hd.ne, .inl (.inr hd)⟩
  ext u w
  · simp only [toConicGraph_simpleGraph, hstrict, hincl, SimpleGraph.sdiff_adj, SimpleGraph.sup_adj]
    exact ⟨fun ⟨hor, hnd⟩ ↦ hor.resolve_right hnd, fun hs ↦ ⟨.inl hs, fun hd ↦ hdisj u w ⟨hs, hd⟩⟩⟩
  · simp [hstrict]

/-- For a loopless digraph $\Gamma$ on a finite vertex set, the number of directed arcs equals
`(toConicGraph Γ).edgeCount`. -/
theorem natCard_arcs_eq_edgeCount_toConicGraph [Finite V] {Γ : Digraph V} (hΓ : Γ.IsLoopless) :
    Nat.card {e : V × V // Γ.Adj e.1 e.2} = (toConicGraph Γ).edgeCount := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let _ : DecidableRel Γ.Adj := Classical.decRel _
  let _ : DecidableRel (toConicGraph Γ).simpleGraph.Adj := Classical.decRel _
  let _ : DecidableRel (toConicGraph Γ).doubleGraph.Adj := Classical.decRel _
  rw [ConicGraph.edgeCount, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet, SimpleGraph.card_edgeSet]
  have h1 := SimpleGraph.two_mul_card_edgeFinset (toConicGraph Γ).simpleGraph
  have h2 := SimpleGraph.two_mul_card_edgeFinset (toConicGraph Γ).doubleGraph
  let A := Finset.univ.filter fun p : V × V ↦ Γ.Adj p.1 p.2
  let AS := Finset.univ.filter fun p : V × V ↦ (toConicGraph Γ).simpleGraph.Adj p.1 p.2
  let AD := Finset.univ.filter fun p : V × V ↦ (toConicGraph Γ).doubleGraph.Adj p.1 p.2
  have hcardA : Fintype.card {e : V × V // Γ.Adj e.1 e.2} = A.card :=
    Fintype.card_of_subtype A fun _ ↦ Finset.mem_filter_univ _
  have hAS_card : AS.card = 2 * (toConicGraph Γ).simpleGraph.edgeFinset.card := h1.symm
  have hAD_card : AD.card = 2 * (toConicGraph Γ).doubleGraph.edgeFinset.card := h2.symm
  let Arev := Finset.univ.filter fun p : V × V ↦ Γ.Adj p.2 p.1
  have hArev : Arev.card = A.card :=
    Finset.card_bij (fun p _ ↦ p.swap)
      (fun p hp ↦ by simpa [A, Arev] using hp)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨p.swap, by simpa [A, Arev] using hp, Prod.swap_swap p⟩)
  have hunion : A ∪ Arev = AS ∪ AD := by
    ext ⟨u, w⟩
    simp only [A, Arev, AS, AD, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      ← SimpleGraph.sup_adj, toConicGraph_sup_eq_inclusive, Digraph.toSimpleGraphInclusive,
      SimpleGraph.fromRel_adj]
    exact ⟨fun hor ↦ ⟨hor.elim hΓ.ne_of_adj fun hwu ↦ (hΓ.ne_of_adj hwu).symm, hor⟩, And.right⟩
  have hinter : A ∩ Arev = AD := by
    ext ⟨u, w⟩
    simp only [A, Arev, AD, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      toConicGraph_doubleGraph, Digraph.toSimpleGraphStrict]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hΓ.ne_of_adj h1, h1, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩
  have hdisjSD : Disjoint AS AD := by
    rw [Finset.disjoint_left]
    intro ⟨u, w⟩ hs hd
    simp only [AS, AD, Finset.mem_filter, Finset.mem_univ, true_and] at hs hd
    exact SimpleGraph.disjoint_left.mp (toConicGraph Γ).disjoint u w hs hd
  have hinc := Finset.card_union_add_card_inter A Arev
  rw [hunion, hinter, Finset.card_union_of_disjoint hdisjSD, hArev] at hinc
  omega

/-- Union $G \cup H = (V, E_G \triangle E_H, E_G \cap E_H)$ of two simple undirected graphs as a
conic graph (Section 4.1, L382). -/
def ConicGraph.ofUnion (G H : SimpleGraph V) : ConicGraph V where
  simpleGraph := (G \ H) ⊔ (H \ G)
  doubleGraph := G ⊓ H
  disjoint := by
    rw [SimpleGraph.disjoint_left]
    rintro u w h1 ⟨hG, hH⟩
    rcases h1 with ⟨_, hnH⟩ | ⟨_, hnG⟩
    · exact hnH hH
    · exact hnG hG

@[simp]
theorem ConicGraph.ofUnion_simpleGraph (G H : SimpleGraph V) :
    (ConicGraph.ofUnion G H).simpleGraph = (G \ H) ⊔ (H \ G) := by rfl

@[simp]
theorem ConicGraph.ofUnion_doubleGraph (G H : SimpleGraph V) :
    (ConicGraph.ofUnion G H).doubleGraph = G ⊓ H := by rfl

/-- Commutativity of conic-graph union $G \cup H = H \cup G$. -/
theorem ConicGraph.ofUnion_comm (G H : SimpleGraph V) :
    ConicGraph.ofUnion G H = ConicGraph.ofUnion H G := by
  ext u w <;> simp [or_comm, and_comm]

/-- A pair $(G, H)$ of simple undirected graphs is a decomposition of a conic graph $C$ if
$C = G \cup H$ (Section 4.1, L382). -/
def IsConicDecomposition (C : ConicGraph V) (G H : SimpleGraph V) : Prop :=
  ConicGraph.ofUnion G H = C

/-- Definitional equation for `IsConicDecomposition`. -/
theorem isConicDecomposition_def (C : ConicGraph V) (G H : SimpleGraph V) :
    IsConicDecomposition C G H = (ConicGraph.ofUnion G H = C) := by rfl

/-- Unfolding characterization of `IsConicDecomposition`. -/
theorem isConicDecomposition_iff {C : ConicGraph V} {G H : SimpleGraph V} :
    IsConicDecomposition C G H ↔ ConicGraph.ofUnion G H = C := by rfl

/-- Edge-count additivity for a conic decomposition: if $C = G \cup H$ on a finite vertex set, then
$|C| = |E_G| + |E_H|$. -/
theorem IsConicDecomposition.edgeCount_eq [Finite V] {C : ConicGraph V} {G H : SimpleGraph V}
    (h : IsConicDecomposition C G H) :
    C.edgeCount = Nat.card G.edgeSet + Nat.card H.edgeSet := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let _ : DecidableRel G.Adj := Classical.decRel _
  let _ : DecidableRel H.Adj := Classical.decRel _
  let _ : DecidableRel (ConicGraph.ofUnion G H).simpleGraph.Adj := Classical.decRel _
  let _ : DecidableRel (ConicGraph.ofUnion G H).doubleGraph.Adj := Classical.decRel _
  rw [isConicDecomposition_iff] at h
  rw [← h, ConicGraph.edgeCount_def]
  simp only [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
  have hS : (ConicGraph.ofUnion G H).simpleGraph.edgeFinset =
      (G.edgeFinset \ H.edgeFinset) ∪ (H.edgeFinset \ G.edgeFinset) := by
    ext e
    induction e using Sym2.inductionOn with | _ u w =>
    simp [ConicGraph.ofUnion_simpleGraph]
  have hD : (ConicGraph.ofUnion G H).doubleGraph.edgeFinset =
      G.edgeFinset ∩ H.edgeFinset := by
    ext e
    induction e using Sym2.inductionOn with | _ u w =>
    simp [ConicGraph.ofUnion_doubleGraph]
  have hdisj : Disjoint (G.edgeFinset \ H.edgeFinset) (H.edgeFinset \ G.edgeFinset) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    exact (Finset.mem_sdiff.mp he1).2 (Finset.mem_sdiff.mp he2).1
  rw [hS, hD, Finset.card_union_of_disjoint hdisj]
  have hG : (G.edgeFinset \ H.edgeFinset).card + (G.edgeFinset ∩ H.edgeFinset).card =
      G.edgeFinset.card :=
    Finset.card_sdiff_add_card_inter G.edgeFinset H.edgeFinset
  have hH : (H.edgeFinset \ G.edgeFinset).card + (H.edgeFinset ∩ G.edgeFinset).card =
      H.edgeFinset.card :=
    Finset.card_sdiff_add_card_inter H.edgeFinset G.edgeFinset
  rw [Finset.inter_comm H.edgeFinset G.edgeFinset] at hH
  omega

/-- Partial order $C_1 \le C_2$ on conic graphs via edge-multiplicity dominance
($E_{D,1} \subseteq E_{D,2}$ and $E_{S,1} \cup E_{D,1} \subseteq E_{S,2} \cup E_{D,2}$). -/
def ConicGraph.IsSubconicOf (C₁ C₂ : ConicGraph V) : Prop :=
  C₁.doubleGraph ≤ C₂.doubleGraph ∧
    C₁.simpleGraph ⊔ C₁.doubleGraph ≤ C₂.simpleGraph ⊔ C₂.doubleGraph

/-- Definitional equation for `ConicGraph.IsSubconicOf`. -/
theorem ConicGraph.isSubconicOf_def (C₁ C₂ : ConicGraph V) :
    C₁.IsSubconicOf C₂ =
      (C₁.doubleGraph ≤ C₂.doubleGraph ∧
        C₁.simpleGraph ⊔ C₁.doubleGraph ≤ C₂.simpleGraph ⊔ C₂.doubleGraph) := by rfl

/-- Unfolding characterization of `ConicGraph.IsSubconicOf`. -/
theorem ConicGraph.isSubconicOf_iff {C₁ C₂ : ConicGraph V} :
    C₁.IsSubconicOf C₂ ↔
      C₁.doubleGraph ≤ C₂.doubleGraph ∧
        C₁.simpleGraph ⊔ C₁.doubleGraph ≤ C₂.simpleGraph ⊔ C₂.doubleGraph := by rfl

/-- Componentwise subgraph inclusion $G_1 \le G_2$ and $H_1 \le H_2$ induces `IsSubconicOf` on
unions. -/
theorem ConicGraph.isSubconicOf_ofUnion {G₁ G₂ H₁ H₂ : SimpleGraph V}
    (hG : G₁ ≤ G₂) (hH : H₁ ≤ H₂) :
    (ConicGraph.ofUnion G₁ H₁).IsSubconicOf (ConicGraph.ofUnion G₂ H₂) := by
  refine ⟨inf_le_inf hG hH, ?_⟩
  intro u w huw
  have hsup : ∀ A B : SimpleGraph V,
      ((ConicGraph.ofUnion A B).simpleGraph ⊔ (ConicGraph.ofUnion A B).doubleGraph).Adj u w ↔
        A.Adj u w ∨ B.Adj u w := by
    intro A B
    simp only [ConicGraph.ofUnion_simpleGraph, ConicGraph.ofUnion_doubleGraph, SimpleGraph.sup_adj,
      SimpleGraph.sdiff_adj, SimpleGraph.inf_adj]
    tauto
  exact (hsup G₂ H₂).mpr (((hsup G₁ H₁).mp huw).imp (@hG u w) (@hH u w))

/-- Helper characterizing row linear independence of a real matrix via `Matrix.rank`. -/
theorem linearIndependent_row_iff_rank_eq_natCard {m n : Type*} [Finite m] [Fintype n]
    (M : Matrix m n ℝ) :
    LinearIndependent ℝ M.row ↔ M.rank = Nat.card m := by
  let _ : Fintype m := Fintype.ofFinite m
  rw [Nat.card_eq_fintype_card, Matrix.rank_eq_card_iff_vecMul_injective,
    Fintype.linearIndependent_iff]
  have hvec : ∀ w : m → ℝ, w ᵥ* M = ∑ i : m, w i • M.row i := fun w ↦ Matrix.vecMul_eq_sum w M
  refine ⟨fun h v₁ v₂ hv ↦ funext fun i ↦ ?_, fun h g hg i ↦ ?_⟩
  · dsimp only at hv
    have hsub : (v₁ - v₂) ᵥ* M = 0 := by rw [Matrix.sub_vecMul, hv, sub_self]
    rw [hvec] at hsub
    exact sub_eq_zero.mp (h (v₁ - v₂) hsub i)
  · have h0 : g ᵥ* M = 0 ᵥ* M := by rw [hvec, hg, Matrix.zero_vecMul]
    exact congrFun (h h0) i

/-- Graph-level conic rigidity in $\mathbb{R}^d$ (`\label{the: Multidimensional case rigidity}`,
L375–377): a conic graph $C$ is rigid in $\mathbb{R}^d$ if every generic $d$-dimensional conic
framework whose underlying conic graph is $C$ is infinitesimally rigid. -/
def ConicGraph.IsRigidIn [Fintype V] (C : ConicGraph V) (d : ℕ) : Prop :=
  ∀ (Γ : Digraph V) (p : V → EuclideanSpace ℝ (Fin d) × ℝ),
    Γ.IsLoopless → toConicGraph Γ = C → IsGenericConicConfig p →
      IsConicInfinitesimallyRigid Γ p

/-- Definitional equation for `ConicGraph.IsRigidIn`. -/
theorem ConicGraph.isRigidIn_def [Fintype V] (C : ConicGraph V) (d : ℕ) :
    C.IsRigidIn d =
      ∀ (Γ : Digraph V) (p : V → EuclideanSpace ℝ (Fin d) × ℝ),
        Γ.IsLoopless → toConicGraph Γ = C → IsGenericConicConfig p →
          IsConicInfinitesimallyRigid Γ p := by rfl

/-- Graph-level conic independence in $\mathbb{R}^d$ (Section 4.3, L534–535): a conic graph $C$ is
independent in $\mathbb{R}^d$ if for every generic $d$-dimensional conic framework $(\Gamma, p)$
with conic graph $C$, the rows of $M(\Gamma, p)$ are linearly independent. -/
def ConicGraph.IsIndependentIn [Fintype V] (C : ConicGraph V) (d : ℕ) : Prop :=
  ∀ (Γ : Digraph V) (p : V → EuclideanSpace ℝ (Fin d) × ℝ),
    Γ.IsLoopless → toConicGraph Γ = C → IsGenericConicConfig p →
      LinearIndependent ℝ (conicRigidityMatrix Γ p).row

/-- Definitional equation for `ConicGraph.IsIndependentIn`. -/
theorem ConicGraph.isIndependentIn_def [Fintype V] (C : ConicGraph V) (d : ℕ) :
    C.IsIndependentIn d =
      ∀ (Γ : Digraph V) (p : V → EuclideanSpace ℝ (Fin d) × ℝ),
        Γ.IsLoopless → toConicGraph Γ = C → IsGenericConicConfig p →
          LinearIndependent ℝ (conicRigidityMatrix Γ p).row := by rfl

/-- Graph-level minimal conic rigidity in $\mathbb{R}^d$ (Section 4.3, L543–544): $C$ is independent
in $\mathbb{R}^d$ and has $S(|V|, d)$ edges. -/
def ConicGraph.IsMinimallyRigidIn [Fintype V] (C : ConicGraph V) (d : ℕ) : Prop :=
  C.IsIndependentIn d ∧ C.edgeCount = conicMaxRank (Fintype.card V) d

/-- Definitional equation for `ConicGraph.IsMinimallyRigidIn`. -/
theorem ConicGraph.isMinimallyRigidIn_def [Fintype V] (C : ConicGraph V) (d : ℕ) :
    C.IsMinimallyRigidIn d =
      (C.IsIndependentIn d ∧ C.edgeCount = conicMaxRank (Fintype.card V) d) := by rfl

/-- Unfolding characterization of `ConicGraph.IsMinimallyRigidIn`. -/
theorem ConicGraph.isMinimallyRigidIn_iff [Fintype V] {C : ConicGraph V} {d : ℕ} :
    C.IsMinimallyRigidIn d ↔
      C.IsIndependentIn d ∧ C.edgeCount = conicMaxRank (Fintype.card V) d := by rfl

/-- Every minimally rigid conic graph in $\mathbb{R}^d$ is rigid in $\mathbb{R}^d$ (L545). -/
theorem ConicGraph.IsMinimallyRigidIn.isRigidIn [Fintype V] {C : ConicGraph V} {d : ℕ}
    (h : C.IsMinimallyRigidIn d) : C.IsRigidIn d := by
  intro Γ p hloop hΓ hp
  have hli := h.1 Γ p hloop hΓ hp
  rw [isConicInfinitesimallyRigid_iff, ← h.2, ← hΓ, ← natCard_arcs_eq_edgeCount_toConicGraph hloop]
  exact (linearIndependent_row_iff_rank_eq_natCard (conicRigidityMatrix Γ p)).mp hli

/-- Monotonicity of `ConicGraph.IsRigidIn` along `ConicGraph.IsSubconicOf`. -/
theorem ConicGraph.IsRigidIn.mono [Fintype V] {C₁ C₂ : ConicGraph V} {d : ℕ}
    (hle : C₁.IsSubconicOf C₂) (h₁ : C₁.IsRigidIn d) : C₂.IsRigidIn d := by
  intro Γ₂ p hloop₂ hΓ₂ hp
  let Γ₁ : Digraph V :=
    ⟨fun u w ↦ (Γ₂.Adj u w ∧ (C₁.simpleGraph.Adj u w ∨ C₁.doubleGraph.Adj u w)) ∧
      (C₁.simpleGraph.Adj u w → Γ₂.Adj w u → WellOrderingRel u w)⟩
  have hΓ₁_le : Γ₁ ≤ Γ₂ := fun _ _ h ↦ h.1.1
  have hloop₁ : Γ₁.IsLoopless := hloop₂.anti hΓ₁_le
  have hconic₁ : toConicGraph Γ₁ = C₁ := by
    have hdisj₁ : ∀ u w : V, ¬ (C₁.simpleGraph.Adj u w ∧ C₁.doubleGraph.Adj u w) :=
      fun u w ⟨hs, hd⟩ ↦ SimpleGraph.disjoint_left.mp C₁.disjoint u w hs hd
    have hdouble₂ : Γ₂.toSimpleGraphStrict = C₂.doubleGraph := by
      rw [← toConicGraph_doubleGraph, hΓ₂]
    have hincl₂ : Γ₂.toSimpleGraphInclusive = C₂.simpleGraph ⊔ C₂.doubleGraph := by
      rw [← toConicGraph_sup_eq_inclusive Γ₂, hΓ₂]
    have hstrict₁ : Γ₁.toSimpleGraphStrict = C₁.doubleGraph := by
      ext u w
      simp only [Digraph.toSimpleGraphStrict, Γ₁]
      refine ⟨fun ⟨_, ⟨⟨_, hor1⟩, htie1⟩, ⟨⟨_, hor2⟩, htie2⟩⟩ ↦ ?_, fun hd ↦ ?_⟩
      · rcases hor1 with hs | hd
        · exact (asymm (htie1 hs (by tauto)) (htie2 hs.symm (by tauto))).elim
        · exact hd
      · have hd₂ : Γ₂.toSimpleGraphStrict.Adj u w := hdouble₂.symm ▸ (hle.1 hd)
        exact ⟨hd.ne, ⟨⟨hd₂.2.1, .inr hd⟩, fun hs ↦ (hdisj₁ u w ⟨hs, hd⟩).elim⟩,
          ⟨⟨hd₂.2.2, .inr hd.symm⟩, fun hs ↦ (hdisj₁ w u ⟨hs, hd.symm⟩).elim⟩⟩
    have hincl₁ : Γ₁.toSimpleGraphInclusive = C₁.simpleGraph ⊔ C₁.doubleGraph := by
      ext u w
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, SimpleGraph.sup_adj, Γ₁]
      refine ⟨fun ⟨_, hor⟩ ↦ hor.elim (fun h ↦ h.1.2)
          (fun h ↦ h.1.2.imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm),
        fun hor ↦ ?_⟩
      rcases hor with hs | hd
      · have hex₂ : Γ₂.toSimpleGraphInclusive.Adj u w := by
          rw [hincl₂]; exact hle.2 (.inl hs)
        refine ⟨hs.ne, ?_⟩
        by_cases huv₂ : Γ₂.Adj u w
        · by_cases hwu₂ : Γ₂.Adj w u
          · rcases trichotomous_of WellOrderingRel u w with hlt | rfl | hgt
            · exact .inl ⟨⟨huv₂, .inl hs⟩, fun _ _ ↦ hlt⟩
            · exact (hs.ne rfl).elim
            · exact .inr ⟨⟨hwu₂, .inl hs.symm⟩, fun _ _ ↦ hgt⟩
          · exact .inl ⟨⟨huv₂, .inl hs⟩, fun _ hwu ↦ (hwu₂ hwu).elim⟩
        · have hwu₂ : Γ₂.Adj w u := hex₂.2.resolve_left huv₂
          exact .inr ⟨⟨hwu₂, .inl hs.symm⟩, fun _ huv ↦ (huv₂ huv).elim⟩
      · have hd₂ : Γ₂.toSimpleGraphStrict.Adj u w := hdouble₂.symm ▸ (hle.1 hd)
        exact ⟨hd.ne, .inl ⟨⟨hd₂.2.1, .inr hd⟩, fun hs ↦ (hdisj₁ u w ⟨hs, hd⟩).elim⟩⟩
    ext u w
    · simp only [toConicGraph_simpleGraph, hstrict₁, hincl₁, SimpleGraph.sdiff_adj,
        SimpleGraph.sup_adj]
      exact ⟨fun ⟨hor, hnd⟩ ↦ hor.resolve_right hnd,
        fun hs ↦ ⟨.inl hs, fun hd ↦ hdisj₁ u w ⟨hs, hd⟩⟩⟩
    · simp [hstrict₁]
  exact (h₁ Γ₁ p hloop₁ hconic₁ hp).mono hΓ₁_le

/-- Equivalence of `SimpleGraph.IsRigidityIndep G d` with the paper's row-independence definition
(Section 4.3, L532): $G$ is independent in $\mathbb{R}^d$ if and only if for every generic
configuration $x \colon V \to \mathbb{R}^d$, the rows of `euclideanRigidityMatrix G x` are linearly
independent. -/
theorem isRigidityIndep_iff_forall_isGenericConfig_row [Finite V] (G : SimpleGraph V) (d : ℕ) :
    G.IsRigidityIndep d ↔
      ∀ x : V → EuclideanSpace ℝ (Fin d), EuclideanGeometry.IsGenericConfig x →
        LinearIndependent ℝ (euclideanRigidityMatrix G x).row := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [SimpleGraph.isRigidityIndep_iff_rigidityRank_eq_card_edgeSet]
  refine ⟨fun hrk x hx ↦ (linearIndependent_row_iff_rank_eq_natCard _).mpr ?_, fun hall ↦ ?_⟩
  · rw [rank_euclideanRigidityMatrix_eq_finrank_range,
      ← G.rigidityRank_eq_finrank_range_of_isGenericConfig hx, hrk]
  · obtain ⟨x, hx⟩ := EuclideanGeometry.exists_isGenericConfig V d
    have hrk := (linearIndependent_row_iff_rank_eq_natCard _).mp (hall x hx)
    rwa [rank_euclideanRigidityMatrix_eq_finrank_range,
      ← G.rigidityRank_eq_finrank_range_of_isGenericConfig hx] at hrk

/-- Equivalence of `SimpleGraph.IsMinimallyRigidGraph G d` with the paper's definition
(Section 4.3, L541): $G$ is minimally rigid in $\mathbb{R}^d$ if and only if $G$ is independent in
$\mathbb{R}^d$ and has $S_e(|V|, d)$ edges. -/
theorem isMinimallyRigidGraph_iff_isRigidityIndep_and_card_edgeSet [Fintype V]
    (G : SimpleGraph V) (d : ℕ) :
    G.IsMinimallyRigidGraph d ↔
      G.IsRigidityIndep d ∧ Nat.card G.edgeSet = euclideanMaxRank (Fintype.card V) d := by
  by_cases hV : d ≤ Fintype.card V
  · rw [SimpleGraph.isMinimallyRigidGraph_iff_isRigidGraph_and_isRigidityIndep hV,
      SimpleGraph.isRigidGraph_iff_rigidityRank hV,
      SimpleGraph.isRigidityIndep_iff_rigidityRank_eq_card_edgeSet]
    have hmax := euclideanMaxRank_add_choose_of_ge hV
    omega
  · have hle : Fintype.card V ≤ d := by omega
    rw [euclideanMaxRank_of_le hle]
    have hind : G.IsRigidityIndep d := G.isRigidityIndep_of_card_le (by omega)
    have htop_iff : G = ⊤ ↔ Nat.card G.edgeSet = (Fintype.card V).choose 2 := by
      classical
      refine ⟨fun h ↦ ?_, fun hcard ↦ ?_⟩
      · subst h
        rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
          ← SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
      · rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
          ← SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at hcard
        have hsub : G.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset := by
          intro e he
          rw [SimpleGraph.mem_edgeFinset] at he ⊢
          induction e using Sym2.inductionOn with | _ u w =>
          exact (⊤ : SimpleGraph V).mem_edgeSet.mpr (G.mem_edgeSet.mp he).ne
        have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
        ext u w
        have huw := Finset.ext_iff.mp heq s(u, w)
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          SimpleGraph.mem_edgeSet] at huw
        exact huw
    rw [SimpleGraph.isMinimallyRigidGraph_iff, SimpleGraph.isRigidGraph_iff_eq_top_of_card_le hle]
    refine ⟨fun ⟨htop, _⟩ ↦ ⟨hind, htop_iff.mp htop⟩, fun ⟨_, hcard⟩ ↦ ⟨htop_iff.mpr hcard, ?_⟩⟩
    intro e he hdel_rig
    have hdel_top := (SimpleGraph.isRigidGraph_iff_eq_top_of_card_le hle).mp hdel_rig
    induction e using Sym2.inductionOn with | _ u w =>
    have huw : G.Adj u w := G.mem_edgeSet.mp he
    have hnot : ¬ (G.deleteEdges {s(u, w)}).Adj u w := by simp [SimpleGraph.deleteEdges_adj]
    rw [hdel_top] at hnot
    exact hnot huw.ne

end ConicGraphs

end Papers.arxiv_2207_03310
