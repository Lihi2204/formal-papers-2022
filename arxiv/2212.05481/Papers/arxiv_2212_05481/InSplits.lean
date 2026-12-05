module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Aguyar Brix, Pete Gautam, "On strong
   shift equivalence for row-finite graphs and C*-algebras", arXiv:2212.05481,
   https://arxiv.org/abs/2212.05481, DOI: https://doi.org/10.2140/involve.2024.17.293. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05481.WeightedGaugeSSE

/-!
# In-Splits of Row-Finite Graphs, Strong Shift Equivalence, and Weighted Gauge Actions

Formalizes Section 4 (`\label{sec:insplits}`, lines 408–586) of
`main.tex` (`arXiv:2212.05481`):

1. **In-splits and proper in-splits (`InSplit`, `InSplit.IsProper`, `InSplit.graph`)**
   (Definition 4.1), including row-finiteness preservation
   (`InSplit.isRowFinite_graph`).
2. **In-splits as strong shift equivalences with weight-preserving edge functions** (Lemma 4.2):
every proper in-split $E_2$ of a row-finite graph $E_1$ is
   elementary SSE to $E_1$ via a bipartite graph $E_3$, and every edge function $f : E_1^1 \to \Z$
   extends to weight-preserving edge functions $g, h$ (and thus Morita-equivalent weighted
   triples).
3. **Diagonal-preserving and weighted-gauge-equivariant $*$-isomorphism for in-splits**
   (Theorem 4.3): constructive proof under standard Lean
   axioms of the explicit $*$-isomorphism $\pi : C^*(E_1) \simeq_{\star} C^*(E_2)$,
   diagonal preservation $\pi(\mathcal{D}(E_1)) = \mathcal{D}(E_2)$, and intertwining
   $\pi \circ \gamma_z^{E_1, f} = \gamma_z^{E_2, g} \circ \pi$ for all $z \in \mathbb{T}$.
4. **Weighted in-split example and non-reversibility counterexample** (Examples 4.4 and 4.5).

## Main declarations

- `InSplit`, `InSplit.IsProper`, `InSplit.IsProper.of_isRowFinite`, `InSplit.graph`,
  `InSplit.isRowFinite_graph`: Definition 4.1.
- `InSplit.sseGraph`, `InSplit.sseThetaLeft`, `InSplit.sseThetaRight`,
  `InSplit.isElementarySSEVia`, `InSplit.exists_weightPreserving`,
  `InSplit.areTripleMoritaEquivalent_weighted`: Lemma 4.2.
- `InSplit.cstarEquiv`, `InSplit.cstarEquiv_p`, `InSplit.cstarEquiv_s`,
  `InSplit.map_diagonal_cstarEquiv`, `InSplit.inducedEdgeWeight`,
  `InSplit.cstarEquiv_weightedGaugeAction`, `gauge_action_star_iso_in_split`: Theorem 4.3.
- `example44E₁`, `example44InSplit`, `example44_weight`: Example 4.4.
- `example45E₁`, `example45InSplit`, `example45_not_exists_edgeWeight_left`: Example 4.5.

## Source correspondence

- `main.tex` (`arXiv:2212.05481`):
  - Definition 4.1 (`\label{def:in-splits}`, lines 415–425): `InSplit`, `InSplit.IsProper`,
    `InSplit.graph`.
  - Lemma 4.2 (`\label{prp:in-split-SSE}`, lines 429–449): `InSplit.isElementarySSEVia`,
    `InSplit.exists_weightPreserving`, `InSplit.areTripleMoritaEquivalent_weighted`.
  - Theorem 4.3 (`\label{thm:gauge-action-*-iso-in-split}`, lines 456–503):
    `InSplit.cstarEquiv`, `InSplit.map_diagonal_cstarEquiv`,
    `InSplit.cstarEquiv_weightedGaugeAction`, `gauge_action_star_iso_in_split`.
  - Example 4.4 (lines 505–531): `example44E₁`, `example44InSplit`, `example44_weight`.
  - Example 4.5 (`\label{rmk:*-iso-reverse}`, lines 533–577): `example45E₁`, `example45InSplit`,
    `example45_not_exists_edgeWeight_left`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_05481

open DirectedGraph CStarAlgebra
open scoped CStarAlgebra ComplexOrder ComplexStarModule MultiplierAlgebra

universe u

/-! ### 1. Definition 4.1: In-Splits and Proper In-Splits -/

section InSplitDefs

/-- An *in-split* of a directed graph $E_1 = (E_1^0, E_1^1, r_1, s_1)$: for each vertex $v$,
`numParts v = m(v)` vanishes iff $v$ is a source, and for each non-source $v$ the incoming edges
$r_1^{-1}(v)$ are partitioned into non-empty blocks indexed by `Fin (numParts v)`. -/
structure InSplit (E₁ : DirectedGraph.{u}) : Type u where
  /-- Number $m(v)$ of incoming-edge partition blocks at vertex $v$ ($0$ when $v$ is a source). -/
  numParts : E₁.Vertex → ℕ
  /-- $m(v) = 0$ if and only if $v$ is a source. -/
  numParts_eq_zero_iff : ∀ v : E₁.Vertex, numParts v = 0 ↔ E₁.IsSource v
  /-- Block assignment $e \in \mathcal{E}^{r_1(e)}_{\mathrm{part}(e)}$. -/
  part : ∀ e : E₁.Edge, Fin (numParts (E₁.range e))
  /-- Every block $\mathcal{E}^v_i$ ($1 \le i \le m(v)$) at a non-source vertex $v$ is non-empty. -/
  part_surjective : ∀ (v : E₁.Vertex) (i : Fin (numParts v)),
    ∃ (e : E₁.Edge) (h : E₁.range e = v), h ▸ part e = i

namespace InSplit

variable {E₁ : DirectedGraph.{u}} (P : InSplit E₁)

lemma numParts_pos_of_not_isSource {v : E₁.Vertex} (hv : ¬ E₁.IsSource v) :
    0 < P.numParts v :=
  Nat.pos_of_ne_zero fun h0 ↦ hv ((P.numParts_eq_zero_iff v).mp h0)

lemma numParts_range_pos (e : E₁.Edge) : 0 < P.numParts (E₁.range e) :=
  P.numParts_pos_of_not_isSource (not_isSource_iff.mpr ⟨e, rfl⟩)

/-- An in-split is *proper* if at every vertex $v$ with infinitely many incoming edges, at most
one partition block $\mathcal{E}^v_i$ is infinite. -/
def IsProper : Prop :=
  ∀ v : E₁.Vertex, (E₁.inEdges v).Infinite →
    ∃! i : Fin (P.numParts v),
      {e : E₁.Edge | ∃ h : E₁.range e = v, h ▸ P.part e = i}.Infinite

/-- Every in-split of a row-finite directed graph is automatically proper. -/
theorem IsProper.of_isRowFinite (hE₁ : E₁.IsRowFinite) : P.IsProper :=
  fun v hinf ↦ absurd (hE₁ v) hinf

/-- The *in-split graph* $E_2 = (E_2^0, E_2^1, r_2, s_2)$ associated to `P : InSplit E₁`. -/
def graph : DirectedGraph.{u} where
  Vertex := {v : E₁.Vertex // E₁.IsSource v} ⊕ (Σ v : E₁.Vertex, Fin (P.numParts v))
  Edge := {e : E₁.Edge // E₁.IsSource (E₁.source e)} ⊕
    (Σ e : E₁.Edge, Fin (P.numParts (E₁.source e)))
  source := Sum.elim (fun e ↦ .inl ⟨E₁.source e.1, e.2⟩) (fun p ↦ .inr ⟨E₁.source p.1, p.2⟩)
  range := Sum.elim (fun e ↦ .inr ⟨E₁.range e.1, P.part e.1⟩)
    (fun p ↦ .inr ⟨E₁.range p.1, P.part p.1⟩)

@[simp] private lemma graph_source_inl (e : {e : E₁.Edge // E₁.IsSource (E₁.source e)}) :
    P.graph.source (.inl e) = .inl ⟨E₁.source e.1, e.2⟩ := rfl
@[simp] private lemma graph_source_inr (p : Σ e : E₁.Edge, Fin (P.numParts (E₁.source e))) :
    P.graph.source (.inr p) = .inr ⟨E₁.source p.1, p.2⟩ := rfl
@[simp] private lemma graph_range_inl (e : {e : E₁.Edge // E₁.IsSource (E₁.source e)}) :
    P.graph.range (.inl e) = .inr ⟨E₁.range e.1, P.part e.1⟩ := rfl
@[simp] private lemma graph_range_inr (p : Σ e : E₁.Edge, Fin (P.numParts (E₁.source e))) :
    P.graph.range (.inr p) = .inr ⟨E₁.range p.1, P.part p.1⟩ := rfl

/-- Underlying vertex $v \in E_1^0$ of a vertex in `P.graph`. -/
def baseVertex : P.graph.Vertex → E₁.Vertex
  | .inl v => v.1
  | .inr p => p.1

/-- Underlying edge $e \in E_1^1$ of an edge in `P.graph`. -/
def baseEdge : P.graph.Edge → E₁.Edge
  | .inl e => e.1
  | .inr p => p.1

/-- Source-vertex embedding into `P.graph.Vertex`. -/
def vInl (v : {v : E₁.Vertex // E₁.IsSource v}) : P.graph.Vertex := .inl v

/-- Split-vertex embedding into `P.graph.Vertex`. -/
def vInr (q : Σ v : E₁.Vertex, Fin (P.numParts v)) : P.graph.Vertex := .inr q

/-- Source-origin edge embedding into `P.graph.Edge`. -/
def eInl (e : {e : E₁.Edge // E₁.IsSource (E₁.source e)}) : P.graph.Edge := .inl e

/-- Split-origin edge embedding into `P.graph.Edge`. -/
def eInr (q : Σ e : E₁.Edge, Fin (P.numParts (E₁.source e))) : P.graph.Edge := .inr q

@[simp] lemma baseVertex_source (e₂ : P.graph.Edge) :
    P.baseVertex (P.graph.source e₂) = E₁.source (P.baseEdge e₂) := by cases e₂ <;> rfl

@[simp] lemma baseVertex_range (e₂ : P.graph.Edge) :
    P.baseVertex (P.graph.range e₂) = E₁.range (P.baseEdge e₂) := by cases e₂ <;> rfl

/-- The in-split graph `P.graph` of a row-finite graph $E_1$ is row-finite. -/
theorem isRowFinite_graph (hE₁ : E₁.IsRowFinite) : P.graph.IsRowFinite := by
  intro v₂
  cases v₂ with
  | inl v =>
    refine Set.finite_empty.subset ?_
    intro e₂ he
    change P.graph.range e₂ = .inl v at he
    cases e₂ with
    | inl e => rw [graph_range_inl] at he; cases he
    | inr q => rw [graph_range_inr] at he; cases he
  | inr p =>
    classical
    let F : Finset E₁.Edge := (hE₁ p.1).toFinset
    let S₁ : Finset P.graph.Edge := F.image fun e ↦
      if hs : E₁.IsSource (E₁.source e) then P.eInl ⟨e, hs⟩
      else P.eInr ⟨e, ⟨0, P.numParts_pos_of_not_isSource hs⟩⟩
    let S₂ : Finset P.graph.Edge :=
      (F.sigma fun e ↦ Finset.univ (α := Fin (P.numParts (E₁.source e)))).image
        fun q ↦ P.eInr ⟨q.1, q.2⟩
    have hsub : P.graph.inEdges (.inr p) ⊆
        (S₁ : Set P.graph.Edge) ∪ (S₂ : Set P.graph.Edge) := by
      intro e₂ he
      change P.graph.range e₂ = .inr p at he
      cases e₂ with
      | inl e =>
        rw [graph_range_inl] at he
        have he' : (⟨E₁.range e.1, P.part e.1⟩ : Σ v : E₁.Vertex, Fin (P.numParts v)) = p :=
          Sum.inr.inj he
        rw [Sigma.mk.injEq] at he'
        have heF : e.1 ∈ F := (hE₁ p.1).mem_toFinset.mpr he'.1
        refine Or.inl (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨e.1, heF, ?_⟩))
        simp only [e.2, ↓reduceDIte]
        exact congrArg P.eInl (Subtype.coe_eta e e.2)
      | inr q =>
        rw [graph_range_inr] at he
        have he' : (⟨E₁.range q.1, P.part q.1⟩ : Σ v : E₁.Vertex, Fin (P.numParts v)) = p :=
          Sum.inr.inj he
        rw [Sigma.mk.injEq] at he'
        have heF : q.1 ∈ F := (hE₁ p.1).mem_toFinset.mpr he'.1
        refine Or.inr (Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨(⟨q.1, q.2⟩ : Σ e : E₁.Edge, Fin (P.numParts (E₁.source e))),
            Finset.mem_sigma.mpr ⟨heF, Finset.mem_univ q.2⟩, rfl⟩))
    exact ((Finset.finite_toSet S₁).union (Finset.finite_toSet S₂)).subset hsub

end InSplit

end InSplitDefs

/-! ### 2. Lemma 4.2: Proper In-Splits as Strong Shift Equivalences -/

section InSplitSSE

namespace InSplit

variable {E₁ : DirectedGraph.{u}} (P : InSplit E₁)

/-- The bipartite graph $E_3$ mediating elementary strong shift equivalence between $E_1$ and
its in-split graph `P.graph`. -/
def sseGraph : DirectedGraph.{u} where
  Vertex := E₁.Vertex ⊕ P.graph.Vertex
  Edge := P.graph.Vertex ⊕ E₁.Edge
  source := Sum.elim (fun v₂ ↦ .inr v₂) (fun e ↦ .inl (E₁.source e))
  range := Sum.elim (fun v₂ ↦ .inl (P.baseVertex v₂))
    (fun e ↦ .inr (.inr ⟨E₁.range e, P.part e⟩))

@[simp] lemma sseGraph_source_inl (v₂ : P.graph.Vertex) :
    P.sseGraph.source (.inl v₂) = .inr v₂ := rfl
@[simp] lemma sseGraph_source_inr (e : E₁.Edge) :
    P.sseGraph.source (.inr e) = .inl (E₁.source e) := rfl
@[simp] lemma sseGraph_range_inl (v₂ : P.graph.Vertex) :
    P.sseGraph.range (.inl v₂) = .inl (P.baseVertex v₂) := rfl
@[simp] lemma sseGraph_range_inr (e : E₁.Edge) :
    P.sseGraph.range (.inr e) = .inr (.inr ⟨E₁.range e, P.part e⟩) := rfl

private lemma isRowFinite_sseGraph (hE₁ : E₁.IsRowFinite) : P.sseGraph.IsRowFinite := by
  classical
  rintro (v | v | p)
  · let sVerts : Finset P.graph.Vertex :=
      if hv : E₁.IsSource v then ({.inl ⟨v, hv⟩} : Finset P.graph.Vertex)
      else Finset.univ.image fun i : Fin (P.numParts v) ↦ (.inr ⟨v, i⟩ : P.graph.Vertex)
    refine (Finset.finite_toSet
      (sVerts.image (Sum.inl : P.graph.Vertex → P.sseGraph.Edge))).subset fun e₃ he ↦ ?_
    change P.sseGraph.range e₃ = .inl v at he
    cases e₃ with
    | inr _ => rw [sseGraph_range_inr] at he; cases he
    | inl w₂ =>
      rw [sseGraph_range_inl] at he
      have hwv : P.baseVertex w₂ = v := Sum.inl.inj he
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨w₂, ?_, rfl⟩)
      cases w₂ with
      | inl w =>
        have hwv' : w.1 = v := hwv; subst hwv'; dsimp only [sVerts]; split_ifs
        · exact Finset.mem_singleton_self _
        · exact absurd w.2 ‹_›
      | inr q =>
        have hpv : q.1 = v := hwv; subst hpv
        have hns : ¬ E₁.IsSource q.1 := fun hs ↦
          Nat.ne_of_gt (Fin.pos q.2) ((P.numParts_eq_zero_iff q.1).mpr hs)
        dsimp only [sVerts]; split_ifs
        exact Finset.mem_image.mpr ⟨q.2, Finset.mem_univ _, rfl⟩
  · refine Set.finite_empty.subset fun e₃ he ↦ ?_
    change P.sseGraph.range e₃ = .inr (.inl v) at he
    cases e₃ with
    | inl _ => rw [sseGraph_range_inl] at he; cases he
    | inr _ => rw [sseGraph_range_inr] at he; cases he
  · refine (Finset.finite_toSet ((hE₁ p.1).toFinset.image
      (Sum.inr : E₁.Edge → P.sseGraph.Edge))).subset fun e₃ he ↦ ?_
    change P.sseGraph.range e₃ = .inr (.inr p) at he
    cases e₃ with
    | inl _ => rw [sseGraph_range_inl] at he; cases he
    | inr e =>
      rw [sseGraph_range_inr] at he
      have he' := Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj he))
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨e, (hE₁ p.1).mem_toFinset.mpr he'.1, rfl⟩)

/-- The length-2 path bijection $\theta_1 : E_1^1 \simeq E_3^2(E_1^0, E_1^0)$ for an in-split. -/
noncomputable def sseThetaLeft :
    E₁.Edge ≃ LengthTwoPath P.sseGraph (Set.range Sum.inl) (Set.range Sum.inl) :=
  Equiv.ofBijective
    (fun e ↦ ⟨lengthTwoPathOfEdges (.inl (.inr ⟨E₁.range e, P.part e⟩)) (.inr e) rfl,
      rfl, ⟨E₁.source e, rfl⟩, ⟨E₁.range e, rfl⟩⟩)
    ⟨fun _ _ h ↦ Sum.inr.inj
      (lengthTwoPathOfEdges_injective (h := rfl) (h' := rfl) (congrArg Subtype.val h)).2,
     fun p ↦ by
      obtain ⟨η₂, η₁, hη, hp⟩ := exists_edges_of_length_eq_two p.2.1
      cases η₁ with
      | inl w₁ =>
        obtain ⟨v, hv⟩ := p.2.2.1
        have h2 := hv.trans ((congrArg DirectedGraph.Path.source hp).trans
          (lengthTwoPathOfEdges_source _ _ hη))
        rw [sseGraph_source_inl] at h2; cases h2
      | inr e =>
        cases η₂ with
        | inr _ => rw [sseGraph_source_inr, sseGraph_range_inr] at hη; cases hη
        | inl w₂ =>
          rw [sseGraph_source_inl, sseGraph_range_inr] at hη
          have hw : w₂ = .inr ⟨E₁.range e, P.part e⟩ := Sum.inr.inj hη
          subst hw
          exact ⟨e, Subtype.ext hp.symm⟩⟩

/-- The length-2 path bijection $\theta_2 : E_2^1 \simeq E_3^2(E_2^0, E_2^0)$ for an in-split. -/
noncomputable def sseThetaRight :
    P.graph.Edge ≃ LengthTwoPath P.sseGraph (Set.range Sum.inr) (Set.range Sum.inr) :=
  Equiv.ofBijective
    (fun e₂ : P.graph.Edge ↦ match e₂ with
      | .inl e => ⟨lengthTwoPathOfEdges (.inr e.1) (.inl (.inl ⟨E₁.source e.1, e.2⟩)) rfl,
          rfl, ⟨.inl ⟨E₁.source e.1, e.2⟩, rfl⟩, ⟨.inr ⟨E₁.range e.1, P.part e.1⟩, rfl⟩⟩
      | .inr p => ⟨lengthTwoPathOfEdges (.inr p.1) (.inl (.inr ⟨E₁.source p.1, p.2⟩)) rfl,
          rfl, ⟨.inr ⟨E₁.source p.1, p.2⟩, rfl⟩, ⟨.inr ⟨E₁.range p.1, P.part p.1⟩, rfl⟩⟩)
    ⟨by
      rintro (e | q) (e' | q') h <;>
        (dsimp only at h;
         obtain ⟨h2, h1⟩ :=
           lengthTwoPathOfEdges_injective (h := rfl) (h' := rfl) (congrArg Subtype.val h))
      · exact congrArg Sum.inl (Subtype.ext (Sum.inr.inj h2))
      · cases Sum.inl.inj h1
      · cases Sum.inl.inj h1
      · have hq1 : q.1 = q'.1 := Sum.inr.inj h2
        have hq2 := Sum.inr.inj (Sum.inl.inj h1)
        rcases q with ⟨qv, qj⟩; rcases q' with ⟨qv', qj'⟩
        dsimp only at hq1 hq2; subst hq1; cases hq2; rfl,
     fun p ↦ by
      obtain ⟨η₂, η₁, hη, hp⟩ := exists_edges_of_length_eq_two p.2.1
      cases η₂ with
      | inl w₂ =>
        obtain ⟨v, hv⟩ := p.2.2.2
        have h2 := hv.trans ((congrArg DirectedGraph.Path.range hp).trans
          (lengthTwoPathOfEdges_range _ _ hη))
        rw [sseGraph_range_inl] at h2; cases h2
      | inr e =>
        cases η₁ with
        | inr f =>
          obtain ⟨v, hv⟩ := p.2.2.1
          have h2 := hv.trans ((congrArg DirectedGraph.Path.source hp).trans
            (lengthTwoPathOfEdges_source _ _ hη))
          rw [sseGraph_source_inr] at h2; cases h2
        | inl v₂ =>
          rw [sseGraph_source_inr, sseGraph_range_inl] at hη
          have hve : E₁.source e = P.baseVertex v₂ := Sum.inl.inj hη
          cases v₂ with
          | inl v =>
            dsimp only [baseVertex] at hve
            rcases v with ⟨vv, hv_src⟩; dsimp only at hve; subst hve
            exact ⟨.inl ⟨e, hv_src⟩, Subtype.ext hp.symm⟩
          | inr q =>
            dsimp only [baseVertex] at hve
            rcases q with ⟨qv, qj⟩; dsimp only at hve; subst hve
            exact ⟨.inr ⟨e, qj⟩, Subtype.ext hp.symm⟩⟩

private lemma sseThetaLeft_coe (e : E₁.Edge) :
    Subtype.val (P.sseThetaLeft e) =
      (lengthTwoPathOfEdges (.inl (.inr ⟨E₁.range e, P.part e⟩)) (.inr e) rfl :
        P.sseGraph.Path) := by
  dsimp only [sseThetaLeft]
  exact congrArg Subtype.val (Equiv.ofBijective_apply _ _ e)

private lemma sseThetaRight_coe_inl (e : {e : E₁.Edge // E₁.IsSource (E₁.source e)}) :
    Subtype.val (P.sseThetaRight (Sum.inl e)) =
      (lengthTwoPathOfEdges (.inr e.1) (.inl (.inl ⟨E₁.source e.1, e.2⟩)) rfl :
        P.sseGraph.Path) := by
  dsimp only [sseThetaRight]
  exact congrArg Subtype.val (Equiv.ofBijective_apply _ _ (Sum.inl e))

private lemma sseThetaRight_coe_inr (p : Σ e : E₁.Edge, Fin (P.numParts (E₁.source e))) :
    Subtype.val (P.sseThetaRight (Sum.inr p)) =
      (lengthTwoPathOfEdges (.inr p.1) (.inl (.inr ⟨E₁.source p.1, p.2⟩)) rfl :
        P.sseGraph.Path) := by
  dsimp only [sseThetaRight]
  exact congrArg Subtype.val (Equiv.ofBijective_apply _ _ (Sum.inr p))

private lemma sseGraph_bip_cast (e₃ : P.sseGraph.Edge) :
    (P.sseGraph.source e₃ ∈ Set.range
        ((@Equiv.cast (E₁.Vertex ⊕ P.graph.Vertex) P.sseGraph.Vertex rfl) ∘ Sum.inl) ∧
      P.sseGraph.range e₃ ∈ Set.range
        ((@Equiv.cast (E₁.Vertex ⊕ P.graph.Vertex) P.sseGraph.Vertex rfl) ∘ Sum.inr)) ∨
    (P.sseGraph.source e₃ ∈ Set.range
        ((@Equiv.cast (E₁.Vertex ⊕ P.graph.Vertex) P.sseGraph.Vertex rfl) ∘ Sum.inr) ∧
      P.sseGraph.range e₃ ∈ Set.range
        ((@Equiv.cast (E₁.Vertex ⊕ P.graph.Vertex) P.sseGraph.Vertex rfl) ∘ Sum.inl)) := by
  cases e₃ with
  | inl v₂ => exact Or.inr ⟨⟨v₂, rfl⟩, ⟨P.baseVertex v₂, rfl⟩⟩
  | inr e => exact Or.inl ⟨⟨E₁.source e, rfl⟩, ⟨.inr ⟨E₁.range e, P.part e⟩, rfl⟩⟩

private lemma sseGraph_source_unique (v₃ : P.sseGraph.Vertex) (hv : P.sseGraph.IsSource v₃) :
    ∃ η : P.sseGraph.Edge,
      P.sseGraph.outEdges v₃ = {η} ∧ P.sseGraph.inEdges (P.sseGraph.range η) = {η} := by
  rcases v₃ with v | (w | q)
  · exfalso; by_cases hsv : E₁.IsSource v
    · exact (isSource_iff.mp hv) (.inl (P.vInl ⟨v, hsv⟩)) rfl
    · exact (isSource_iff.mp hv) (.inl (P.vInr ⟨v, ⟨0, P.numParts_pos_of_not_isSource hsv⟩⟩)) rfl
  · refine ⟨.inl (P.vInl w), ?_, ?_⟩
    · ext (u₂ | e)
      · change (P.sseGraph.source (.inl u₂) = .inr (P.vInl w)) ↔
          (Sum.inl u₂ : P.sseGraph.Edge) = .inl (P.vInl w)
        rw [sseGraph_source_inl]
        exact ⟨fun h ↦ congrArg Sum.inl (Sum.inr.inj h), fun h ↦ congrArg Sum.inr (Sum.inl.inj h)⟩
      · change (P.sseGraph.source (.inr e) = .inr (P.vInl w)) ↔
          (Sum.inr e : P.sseGraph.Edge) = .inl (P.vInl w)
        rw [sseGraph_source_inr]; exact iff_of_false (by rintro ⟨⟩) (by rintro ⟨⟩)
    · ext (u₂ | e)
      · change (P.sseGraph.range (.inl u₂) = P.sseGraph.range (.inl (P.vInl w))) ↔
          (Sum.inl u₂ : P.sseGraph.Edge) = .inl (P.vInl w)
        rw [sseGraph_range_inl, sseGraph_range_inl]
        cases u₂ with
        | inl u =>
          exact ⟨fun h ↦ by have huw : u = w := Subtype.ext (Sum.inl.inj h); subst huw; rfl,
            fun h ↦ congrArg (fun x : P.graph.Vertex ↦
              (Sum.inl (P.baseVertex x) : P.sseGraph.Vertex)) (Sum.inl.inj h)⟩
        | inr q =>
          refine iff_of_false (fun h ↦ ?_) (by rintro ⟨⟩)
          exact (fun hs ↦ Nat.ne_of_gt (Fin.pos q.2) ((P.numParts_eq_zero_iff q.1).mpr hs))
            ((Sum.inl.inj h : q.1 = w.1) ▸ w.2)
      · change (P.sseGraph.range (.inr e) = P.sseGraph.range (.inl (P.vInl w))) ↔
          (Sum.inr e : P.sseGraph.Edge) = .inl (P.vInl w)
        rw [sseGraph_range_inr, sseGraph_range_inl]
        exact iff_of_false (by rintro ⟨⟩) (by rintro ⟨⟩)
  · exfalso; rcases q with ⟨qv, qj⟩; obtain ⟨e, he, hp⟩ := P.part_surjective qv qj
    refine (isSource_iff.mp hv) (.inr e) ?_
    rw [sseGraph_range_inr]; subst he hp; rfl

private def ssePhiCast : E₁.Edge ≃
    {η : P.sseGraph.Edge //
      P.sseGraph.source η ∈ Set.range
        ((@Equiv.cast (E₁.Vertex ⊕ P.graph.Vertex) P.sseGraph.Vertex rfl) ∘ Sum.inl) ∧
      P.sseGraph.range η ∈ Set.range
        ((@Equiv.cast (E₁.Vertex ⊕ P.graph.Vertex) P.sseGraph.Vertex rfl) ∘ Sum.inr)} where
  toFun e := ⟨.inr e, ⟨E₁.source e, rfl⟩, ⟨.inr ⟨E₁.range e, P.part e⟩, rfl⟩⟩
  invFun η := by
    rcases η with ⟨v₂ | e, h1, _⟩
    · exfalso; obtain ⟨w, hv⟩ := h1
      change (Sum.inl w : P.sseGraph.Vertex) = P.sseGraph.source (.inl v₂) at hv
      rw [sseGraph_source_inl] at hv; cases hv
    · exact e
  left_inv _ := rfl
  right_inv η := by
    rcases η with ⟨v₂ | e, h1, _⟩
    · exfalso; obtain ⟨w, hv⟩ := h1
      change (Sum.inl w : P.sseGraph.Vertex) = P.sseGraph.source (.inl v₂) at hv
      rw [sseGraph_source_inl] at hv; cases hv
    · rfl

/-- **Lemma 4.2 (`\label{prp:in-split-SSE}`, part 1)**: for any row-finite directed graph $E_1$
and proper in-split $P$, $E_1$ and `P.graph` are elementary strong shift equivalent via
`P.sseGraph`. -/
theorem isElementarySSEVia (hE₁ : E₁.IsRowFinite) (_hP : P.IsProper) :
    IsElementarySSEVia E₁ P.graph P.sseGraph :=
  ⟨hE₁, P.isRowFinite_graph hE₁, isRowFinite_sseGraph P hE₁,
    (@Equiv.cast (E₁.Vertex ⊕ P.graph.Vertex) P.sseGraph.Vertex rfl), P.sseGraph_bip_cast,
    ⟨P.sseThetaLeft, fun e ↦
      ⟨(congrArg DirectedGraph.Path.source (sseThetaLeft_coe P e)).trans
         ((lengthTwoPathOfEdges_source _ _ rfl).trans (sseGraph_source_inr _ _)),
       (congrArg DirectedGraph.Path.range (sseThetaLeft_coe P e)).trans
         ((lengthTwoPathOfEdges_range _ _ rfl).trans (sseGraph_range_inl _ _))⟩⟩,
    ⟨P.sseThetaRight, fun e₂ ↦ by
      cases e₂ with
      | inl e =>
        exact ⟨(congrArg DirectedGraph.Path.source (sseThetaRight_coe_inl P e)).trans
            ((lengthTwoPathOfEdges_source _ _ rfl).trans (sseGraph_source_inl _ _)),
          (congrArg DirectedGraph.Path.range (sseThetaRight_coe_inl P e)).trans
            ((lengthTwoPathOfEdges_range _ _ rfl).trans (sseGraph_range_inr _ _))⟩
      | inr p =>
        exact ⟨(congrArg DirectedGraph.Path.source (sseThetaRight_coe_inr P p)).trans
            ((lengthTwoPathOfEdges_source _ _ rfl).trans (sseGraph_source_inl _ _)),
          (congrArg DirectedGraph.Path.range (sseThetaRight_coe_inr P p)).trans
            ((lengthTwoPathOfEdges_range _ _ rfl).trans (sseGraph_range_inr _ _))⟩⟩,
    P.sseGraph_source_unique⟩

/-- **Lemma 4.2 (`\label{prp:in-split-SSE}`, part 2)**: for any edge function
$f : E_1^1 \to \mathbb{Z}$, there exist edge functions $g : E_2^1 \to \mathbb{Z}$ and
$h : E_3^1 \to \mathbb{Z}$ such that $\theta_1$ and $\theta_2$ are weight-preserving. -/
theorem exists_weightPreserving (f : E₁.Edge → ℤ) :
    ∃ (g : P.graph.Edge → ℤ) (h : P.sseGraph.Edge → ℤ),
      IsWeightPreserving (vEquiv := @Equiv.cast (E₁.Vertex ⊕ P.graph.Vertex) P.sseGraph.Vertex rfl)
        P.sseThetaLeft P.sseThetaRight f g h :=
  exists_weightPreserving_of_bijection_first
    (vEquiv := @Equiv.cast (E₁.Vertex ⊕ P.graph.Vertex) P.sseGraph.Vertex rfl)
    (θ₁ := P.sseThetaLeft) (θ₂ := P.sseThetaRight)
    P.sseGraph_bip_cast P.ssePhiCast
    (fun e _ _ hη hp ↦
      (lengthTwoPathOfEdges_injective (h := rfl) (h' := hη)
        ((sseThetaLeft_coe P e).symm.trans hp)).2) f

/-- Corollary of Lemma 4.2: for a row-finite graph $E_1$, proper in-split $P$, and edge function
$f : E_1^1 \to \mathbb{Z}$, there exists $g : E_2^1 \to \mathbb{Z}$ such that
$(C^*(E_1), \gamma^{E_1, f}, \mathcal{D}(E_1))$ and
$(C^*(E_2), \gamma^{E_2, g}, \mathcal{D}(E_2))$ are Morita equivalent. -/
theorem areTripleMoritaEquivalent_weighted (hE₁ : E₁.IsRowFinite) (_hP : P.IsProper)
    (f : E₁.Edge → ℤ) :
    ∃ g : P.graph.Edge → ℤ,
      AreTripleMoritaEquivalent (E₁.weightedGaugeAction f) E₁.diagonal
        (P.graph.weightedGaugeAction g) P.graph.diagonal :=
  areTripleMoritaEquivalent_weighted_of_bijection_first
    (vEquiv := @Equiv.cast (E₁.Vertex ⊕ P.graph.Vertex) P.sseGraph.Vertex rfl)
    (θ₁ := P.sseThetaLeft) (θ₂ := P.sseThetaRight)
    hE₁ (P.isRowFinite_graph hE₁) (isRowFinite_sseGraph P hE₁) P.sseGraph_bip_cast
    (fun e ↦
      ⟨(congrArg DirectedGraph.Path.source (sseThetaLeft_coe P e)).trans
         ((lengthTwoPathOfEdges_source _ _ rfl).trans (sseGraph_source_inr _ _)),
       (congrArg DirectedGraph.Path.range (sseThetaLeft_coe P e)).trans
         ((lengthTwoPathOfEdges_range _ _ rfl).trans (sseGraph_range_inl _ _))⟩)
    (fun e₂ ↦ by
      cases e₂ with
      | inl e =>
        exact ⟨(congrArg DirectedGraph.Path.source (sseThetaRight_coe_inl P e)).trans
            ((lengthTwoPathOfEdges_source _ _ rfl).trans (sseGraph_source_inl _ _)),
          (congrArg DirectedGraph.Path.range (sseThetaRight_coe_inl P e)).trans
            ((lengthTwoPathOfEdges_range _ _ rfl).trans (sseGraph_range_inr _ _))⟩
      | inr p =>
        exact ⟨(congrArg DirectedGraph.Path.source (sseThetaRight_coe_inr P p)).trans
            ((lengthTwoPathOfEdges_source _ _ rfl).trans (sseGraph_source_inl _ _)),
          (congrArg DirectedGraph.Path.range (sseThetaRight_coe_inr P p)).trans
            ((lengthTwoPathOfEdges_range _ _ rfl).trans (sseGraph_range_inr _ _))⟩)
    P.sseGraph_source_unique P.ssePhiCast
    (fun e _ _ hη hp ↦
      (lengthTwoPathOfEdges_injective (h := rfl) (h' := hη)
        ((sseThetaLeft_coe P e).symm.trans hp)).2) f

end InSplit

end InSplitSSE

/-! ### 3. Theorem 4.3: Diagonal-Preserving Weighted-Gauge-Equivariant $*$-Isomorphism -/

section InSplitCStarIso

namespace InSplit

variable {E₁ : DirectedGraph.{u}} (P : InSplit E₁)

private lemma isStarProjection_finset_sum_p {E : DirectedGraph.{u}} {ι : Type*}
    (s : Finset ι) (g : ι → E.Vertex) (hg : Function.Injective g) :
    IsStarProjection (∑ i ∈ s, E.p (g i)) where
  isIdempotentElem := by
    classical
    change (∑ i ∈ s, E.p (g i)) * (∑ j ∈ s, E.p (g j)) = ∑ i ∈ s, E.p (g i)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · exact (E.isStarProjection_p (g i)).isIdempotentElem.eq
    · intro j _ hji
      exact E.p_mul_p_of_ne (fun h ↦ hji (hg h).symm)
    · intro hni; exact absurd hi hni
  isSelfAdjoint := by
    change star (∑ i ∈ s, E.p (g i)) = ∑ i ∈ s, E.p (g i)
    rw [star_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (E.isStarProjection_p (g i)).isSelfAdjoint.star_eq

/-- The projection $\sum_{i=1}^{m(v)} p_{\overline{v}_i}$ (or $p_{\overline{v}}$ for a source)
in $C^*(E_2)$ representing $p_v \in C^*(E_1)$. -/
noncomputable def inSplitProj (v : E₁.Vertex) : P.graph.CStarAlgebra :=
  @dite _ (E₁.IsSource v) (Classical.propDecidable _)
    (fun hv ↦ P.graph.p (P.vInl ⟨v, hv⟩))
    (fun _ ↦ ∑ i : Fin (P.numParts v), P.graph.p (P.vInr ⟨v, i⟩))

/-- The partial isometry $\sum_{j=1}^{m(s_1(e))} s_{\overline{e}_j}$ (or $s_{\overline{e}}$ when
$s_1(e)$ is a source) in $C^*(E_2)$ representing $s_e \in C^*(E_1)$. -/
noncomputable def inSplitEdge (e : E₁.Edge) : P.graph.CStarAlgebra :=
  @dite _ (E₁.IsSource (E₁.source e)) (Classical.propDecidable _)
    (fun hs ↦ P.graph.s (P.eInl ⟨e, hs⟩))
    (fun _ ↦ ∑ j : Fin (P.numParts (E₁.source e)), P.graph.s (P.eInr ⟨e, j⟩))

private lemma inSplitProj_of_isSource {v : E₁.Vertex} (hv : E₁.IsSource v) :
    P.inSplitProj v = P.graph.p (P.vInl ⟨v, hv⟩) := by
  classical
  dsimp only [inSplitProj]; split_ifs; rfl

private lemma inSplitProj_of_not_isSource {v : E₁.Vertex} (hv : ¬ E₁.IsSource v) :
    P.inSplitProj v = ∑ i : Fin (P.numParts v), P.graph.p (P.vInr ⟨v, i⟩) := by
  classical
  dsimp only [inSplitProj]; split_ifs; rfl

private lemma inSplitEdge_of_isSource {e : E₁.Edge} (hs : E₁.IsSource (E₁.source e)) :
    P.inSplitEdge e = P.graph.s (P.eInl ⟨e, hs⟩) := by
  classical
  dsimp only [inSplitEdge]; split_ifs; rfl

private lemma inSplitEdge_of_not_isSource {e : E₁.Edge} (hs : ¬ E₁.IsSource (E₁.source e)) :
    P.inSplitEdge e = ∑ j : Fin (P.numParts (E₁.source e)), P.graph.s (P.eInr ⟨e, j⟩) := by
  classical
  dsimp only [inSplitEdge]; split_ifs; rfl

private def inSplitLiftEdgeEmb (e : E₁.Edge) :
    Fin (P.numParts (E₁.source e)) ↪ P.graph.Edge :=
  ⟨fun j ↦ P.eInr ⟨e, j⟩, fun _ _ hab ↦
    Fin.ext (congrArg (fun x : P.graph.Edge ↦
      match x with | .inl _ => 0 | .inr r => (r.2 : ℕ)) hab)⟩

private noncomputable def inSplitLiftEdgeSet (e : E₁.Edge) : Finset P.graph.Edge :=
  @dite _ (E₁.IsSource (E₁.source e)) (Classical.propDecidable _)
    (fun hs ↦ ({P.eInl ⟨e, hs⟩} : Finset P.graph.Edge))
    (fun _ ↦ Finset.univ.map (inSplitLiftEdgeEmb P e))

private lemma inSplitLiftEdgeSet_of_isSource {e : E₁.Edge} (hs : E₁.IsSource (E₁.source e)) :
    inSplitLiftEdgeSet P e = ({P.eInl ⟨e, hs⟩} : Finset P.graph.Edge) := by
  classical
  dsimp only [inSplitLiftEdgeSet]; split_ifs; rfl

private lemma inSplitLiftEdgeSet_of_not_isSource {e : E₁.Edge} (hs : ¬ E₁.IsSource (E₁.source e)) :
    inSplitLiftEdgeSet P e = Finset.univ.map (inSplitLiftEdgeEmb P e) := by
  classical
  dsimp only [inSplitLiftEdgeSet]; split_ifs; rfl

private lemma baseEdge_of_mem_inSplitLiftEdgeSet {e : E₁.Edge} {e₂ : P.graph.Edge}
    (he₂ : e₂ ∈ inSplitLiftEdgeSet P e) : P.baseEdge e₂ = e := by
  classical
  by_cases hse : E₁.IsSource (E₁.source e)
  · rw [inSplitLiftEdgeSet_of_isSource P hse, Finset.mem_singleton] at he₂
    subst he₂; rfl
  · rw [inSplitLiftEdgeSet_of_not_isSource P hse, Finset.mem_map] at he₂
    rcases he₂ with ⟨_, _, rfl⟩; rfl

private noncomputable def inPartEdges (hE₁ : E₁.IsRowFinite)
    (q : Σ v : E₁.Vertex, Fin (P.numParts v)) : Finset E₁.Edge := by
  classical
  exact (E₁.inFinset hE₁ q.1).filter fun e ↦ ∃ h : E₁.range e = q.1, h ▸ P.part e = q.2

private lemma mem_inPartEdges_iff (hE₁ : E₁.IsRowFinite)
    (q : Σ v : E₁.Vertex, Fin (P.numParts v)) (e : E₁.Edge) :
    e ∈ inPartEdges P hE₁ q ↔
      E₁.range e = q.1 ∧ ∃ h : E₁.range e = q.1, h ▸ P.part e = q.2 := by
  classical
  dsimp only [inPartEdges]
  rw [Finset.mem_filter, mem_inFinset_iff]

private lemma inFinset_inr_eq_biUnion_inSplitLiftEdgeSet [DecidableEq P.graph.Edge]
    (hE₁ : E₁.IsRowFinite) (q : Σ v : E₁.Vertex, Fin (P.numParts v)) :
    P.graph.inFinset (P.isRowFinite_graph hE₁) (P.vInr q) =
      (inPartEdges P hE₁ q).biUnion (inSplitLiftEdgeSet P) := by
  classical
  rcases q with ⟨qv, qj⟩
  ext e₂
  simp only [mem_inFinset_iff, Finset.mem_biUnion, mem_inPartEdges_iff]
  cases e₂ with
  | inl e =>
    dsimp only [vInr]
    rw [graph_range_inl]
    refine ⟨fun h ↦ ?_, ?_⟩
    · have h' : (⟨E₁.range e.1, P.part e.1⟩ : Σ v : E₁.Vertex, Fin (P.numParts v)) = ⟨qv, qj⟩ :=
        Sum.inr.inj h
      rw [Sigma.mk.injEq] at h'
      rcases h' with ⟨hr, hp⟩
      have hp' : hr ▸ P.part e.1 = qj := by subst hr; exact heq_iff_eq.mp hp
      refine ⟨e.1, ⟨hr, ⟨hr, hp'⟩⟩, ?_⟩
      change P.eInl e ∈ inSplitLiftEdgeSet P e.1
      rw [inSplitLiftEdgeSet_of_isSource P e.2, Finset.mem_singleton]
    · rintro ⟨f, ⟨hr, ⟨_, hp⟩⟩, hmem⟩
      by_cases hsf : E₁.IsSource (E₁.source f)
      · have hmem' : P.eInl e ∈ inSplitLiftEdgeSet P f := hmem
        rw [inSplitLiftEdgeSet_of_isSource P hsf, Finset.mem_singleton] at hmem'
        have hfe : e = ⟨f, hsf⟩ := Sum.inl.inj hmem'
        subst hfe; subst hr
        exact congrArg Sum.inr (congrArg (Sigma.mk _) hp)
      · have hmem' : P.eInl e ∈ inSplitLiftEdgeSet P f := hmem
        rw [inSplitLiftEdgeSet_of_not_isSource P hsf, Finset.mem_map] at hmem'
        rcases hmem' with ⟨_, _, hcontra⟩; cases hcontra
  | inr p =>
    dsimp only [vInr]
    rw [graph_range_inr]
    refine ⟨fun h ↦ ?_, ?_⟩
    · have h' : (⟨E₁.range p.1, P.part p.1⟩ : Σ v : E₁.Vertex, Fin (P.numParts v)) = ⟨qv, qj⟩ :=
        Sum.inr.inj h
      rw [Sigma.mk.injEq] at h'
      rcases h' with ⟨hr, hp⟩
      have hp' : hr ▸ P.part p.1 = qj := by subst hr; exact heq_iff_eq.mp hp
      refine ⟨p.1, ⟨hr, ⟨hr, hp'⟩⟩, ?_⟩
      have hns : ¬ E₁.IsSource (E₁.source p.1) := fun hs ↦
        Nat.ne_of_gt (Fin.pos p.2) ((P.numParts_eq_zero_iff _).mpr hs)
      change P.eInr p ∈ inSplitLiftEdgeSet P p.1
      rw [inSplitLiftEdgeSet_of_not_isSource P hns, Finset.mem_map]
      exact ⟨p.2, Finset.mem_univ _, rfl⟩
    · rintro ⟨f, ⟨hr, ⟨_, hp⟩⟩, hmem⟩
      by_cases hsf : E₁.IsSource (E₁.source f)
      · have hmem' : P.eInr p ∈ inSplitLiftEdgeSet P f := hmem
        rw [inSplitLiftEdgeSet_of_isSource P hsf, Finset.mem_singleton] at hmem'
        cases hmem'
      · have hmem' : P.eInr p ∈ inSplitLiftEdgeSet P f := hmem
        rw [inSplitLiftEdgeSet_of_not_isSource P hsf, Finset.mem_map] at hmem'
        rcases hmem' with ⟨j, _, hj⟩
        have hfp : ⟨f, j⟩ = p := Sum.inr.inj hj
        subst hfp; subst hr
        exact congrArg Sum.inr (congrArg (Sigma.mk _) hp)

private lemma sum_s_mul_star_inSplitLiftEdgeSet (hE₁ : E₁.IsRowFinite) (e : E₁.Edge) :
    ∑ e₂ ∈ inSplitLiftEdgeSet P e, P.graph.s e₂ * star (P.graph.s e₂) =
      P.inSplitEdge e * star (P.inSplitEdge e) := by
  classical
  have hE₂ := P.isRowFinite_graph hE₁
  by_cases hs : E₁.IsSource (E₁.source e)
  · rw [inSplitLiftEdgeSet_of_isSource P hs, inSplitEdge_of_isSource P hs, Finset.sum_singleton]
  · rw [inSplitLiftEdgeSet_of_not_isSource P hs, inSplitEdge_of_not_isSource P hs, Finset.sum_map,
      star_sum, Finset.sum_mul]
    dsimp only [inSplitLiftEdgeEmb]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single j]
    · rfl
    · intro k _ hkj
      rw [← (P.graph.isCuntzKriegerFamily_p_s hE₂).s_mul_p_source (P.eInr ⟨e, j⟩),
        ← (P.graph.isCuntzKriegerFamily_p_s hE₂).s_mul_p_source (P.eInr ⟨e, k⟩),
        star_mul, (P.graph.isStarProjection_p _).isSelfAdjoint.star_eq,
        ← mul_assoc, mul_assoc (P.graph.s _),
        P.graph.p_mul_p_of_ne, mul_zero, zero_mul]
      intro h
      exact hkj (Fin.ext (congrArg (fun x : P.graph.Vertex ↦
        match x with | .inl _ => 0 | .inr r => (r.2 : ℕ)) h)).symm
    · intro hnj; exact absurd hj hnj

private lemma p_inr_eq_sum_inSplitEdge (hE₁ : E₁.IsRowFinite)
    (q : Σ v : E₁.Vertex, Fin (P.numParts v)) :
    P.graph.p (P.vInr q) =
      ∑ e ∈ inPartEdges P hE₁ q, P.inSplitEdge e * star (P.inSplitEdge e) := by
  classical
  have hE₂ := P.isRowFinite_graph hE₁
  have hnot_src : ¬ P.graph.IsSource (P.vInr q) := by
    obtain ⟨e, he, hp⟩ := P.part_surjective q.1 q.2
    have hq_eq : (⟨E₁.range e, P.part e⟩ : Σ v : E₁.Vertex, Fin (P.numParts v)) = q := by
      rcases q with ⟨qv, qj⟩
      dsimp only at he hp
      subst he
      exact congrArg (Sigma.mk _) hp
    refine not_isSource_iff.mpr ?_
    by_cases hs : E₁.IsSource (E₁.source e)
    · refine ⟨P.eInl ⟨e, hs⟩, ?_⟩
      change P.vInr ⟨E₁.range e, P.part e⟩ = P.vInr q
      exact congrArg P.vInr hq_eq
    · refine ⟨P.eInr ⟨e, ⟨0, P.numParts_pos_of_not_isSource hs⟩⟩, ?_⟩
      change P.vInr ⟨E₁.range e, P.part e⟩ = P.vInr q
      exact congrArg P.vInr hq_eq
  rw [(P.graph.isCuntzKriegerFamily_p_s hE₂).p_eq_sum_inFinset hE₂ hnot_src,
    inFinset_inr_eq_biUnion_inSplitLiftEdgeSet P hE₁ q, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun e _ ↦ sum_s_mul_star_inSplitLiftEdgeSet P hE₁ e
  · intro e _ f _ hef
    change Disjoint (inSplitLiftEdgeSet P e) (inSplitLiftEdgeSet P f)
    rw [Finset.disjoint_left]
    intro e₂ he₂ hf₂
    exact hef ((baseEdge_of_mem_inSplitLiftEdgeSet P he₂).symm.trans
      (baseEdge_of_mem_inSplitLiftEdgeSet P hf₂))

/-- The pair `(P.inSplitProj, P.inSplitEdge)` forms a Cuntz–Krieger $E_1$-family in $C^*(E_2)$. -/
theorem isCuntzKriegerFamily_inSplit (hE₁ : E₁.IsRowFinite) :
    E₁.IsCuntzKriegerFamily P.inSplitProj P.inSplitEdge := by
  classical
  have hE₂ := P.isRowFinite_graph hE₁
  rw [isCuntzKriegerFamily_iff_inFinset hE₁]
  refine ⟨fun v ↦ ?_, fun v w hvw ↦ ?_, fun e ↦ ?_, fun v hv ↦ ?_⟩
  · by_cases hv : E₁.IsSource v
    · rw [inSplitProj_of_isSource P hv]; exact P.graph.isStarProjection_p _
    · rw [inSplitProj_of_not_isSource P hv]
      let g : Fin (P.numParts v) → P.graph.Vertex := fun i ↦ P.vInr ⟨v, i⟩
      refine isStarProjection_finset_sum_p Finset.univ g fun _ _ h ↦ ?_
      exact Fin.ext (congrArg (fun x : P.graph.Vertex ↦
        match x with | .inl _ => 0 | .inr r => (r.2 : ℕ)) h)
  · by_cases hv : E₁.IsSource v <;> by_cases hw : E₁.IsSource w
    · rw [inSplitProj_of_isSource P hv, inSplitProj_of_isSource P hw]
      exact P.graph.p_mul_p_of_ne fun h ↦ hvw (Subtype.mk.inj (Sum.inl.inj h))
    · rw [inSplitProj_of_isSource P hv, inSplitProj_of_not_isSource P hw, Finset.mul_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      exact P.graph.p_mul_p_of_ne fun h ↦ by cases h
    · rw [inSplitProj_of_not_isSource P hv, inSplitProj_of_isSource P hw, Finset.sum_mul]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      exact P.graph.p_mul_p_of_ne fun h ↦ by cases h
    · rw [inSplitProj_of_not_isSource P hv, inSplitProj_of_not_isSource P hw, Finset.sum_mul]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      exact P.graph.p_mul_p_of_ne fun h ↦ hvw (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1
  · by_cases hs : E₁.IsSource (E₁.source e)
    · rw [inSplitEdge_of_isSource P hs, inSplitProj_of_isSource P hs]
      exact (P.graph.isCuntzKriegerFamily_p_s hE₂).star_s_mul_s (P.eInl ⟨e, hs⟩)
    · rw [inSplitEdge_of_not_isSource P hs, inSplitProj_of_not_isSource P hs, star_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single j]
      · exact (P.graph.isCuntzKriegerFamily_p_s hE₂).star_s_mul_s (P.eInr ⟨e, j⟩)
      · intro k _ hkj
        exact (P.graph.isCuntzKriegerFamily_p_s hE₂).star_s_mul_s_of_ne hE₂
          (e := P.eInr ⟨e, j⟩) (f := P.eInr ⟨e, k⟩)
          (fun h ↦ hkj (Fin.ext (congrArg (fun x : P.graph.Edge ↦
            match x with | .inl _ => 0 | .inr q => (q.2 : ℕ)) h)).symm)
      · intro hnj; exact absurd hj hnj
  · rw [inSplitProj_of_not_isSource P hv]
    simp_rw [p_inr_eq_sum_inSplitEdge P hE₁]
    rw [← Finset.sum_biUnion]
    · congr 1
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_inPartEdges_iff,
        mem_inFinset_iff]
      refine ⟨fun ⟨i, he, _⟩ ↦ he, fun he ↦ ?_⟩
      exact ⟨he ▸ P.part e, he, he, by subst he; rfl⟩
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro e he hf
      rw [mem_inPartEdges_iff] at he hf
      rcases he with ⟨_, h1, hp1⟩
      rcases hf with ⟨_, h2, hp2⟩
      exact hij (hp1.symm.trans hp2)

/-- The canonical $*$-homomorphism $C^*(E_1) \to C^*(E_2)$ induced by the Cuntz–Krieger family
`(P.inSplitProj, P.inSplitEdge)`. -/
noncomputable def inSplitHom (hE₁ : E₁.IsRowFinite) :
    E₁.CStarAlgebra →⋆ₙₐ[ℂ] P.graph.CStarAlgebra :=
  E₁.liftCK hE₁ (isCuntzKriegerFamily_inSplit P hE₁)

/-- Every vertex projection $p_v \in C^*(E_1)$ maps to a nonzero element under `P.inSplitHom`. -/
theorem inSplitHom_p_ne_zero (hE₁ : E₁.IsRowFinite) (v : E₁.Vertex) :
    P.inSplitHom hE₁ (E₁.p v) ≠ 0 := by
  classical
  have hE₂ := P.isRowFinite_graph hE₁
  dsimp only [inSplitHom]
  rw [liftCK_p]
  by_cases hv : E₁.IsSource v
  · rw [inSplitProj_of_isSource P hv]
    exact P.graph.p_ne_zero hE₂ (P.vInl ⟨v, hv⟩)
  · rw [inSplitProj_of_not_isSource P hv]
    intro h0
    let i₀ : Fin (P.numParts v) := ⟨0, P.numParts_pos_of_not_isSource hv⟩
    have hmul := congrArg (fun x ↦ P.graph.p (P.vInr ⟨v, i₀⟩) * x) h0
    rw [mul_zero, Finset.mul_sum, Finset.sum_eq_single i₀] at hmul
    · rw [(P.graph.isStarProjection_p (P.vInr ⟨v, i₀⟩)).isIdempotentElem.eq] at hmul
      exact P.graph.p_ne_zero hE₂ (P.vInr ⟨v, i₀⟩) hmul
    · intro j _ hji
      exact P.graph.p_mul_p_of_ne
        fun h ↦ hji (Fin.ext (congrArg (fun x : P.graph.Vertex ↦
          match x with | .inl _ => 0 | .inr q => (q.2 : ℕ)) h)).symm
    · intro hni; exact absurd (Finset.mem_univ i₀) hni

/-- `P.inSplitHom` intertwines the unweighted gauge actions on $C^*(E_1)$ and $C^*(E_2)$. -/
theorem inSplitHom_gauge_equivariant (hE₁ : E₁.IsRowFinite) :
    TauCeti.CStarAction.IsEquivariant E₁.gaugeAction P.graph.gaugeAction (P.inSplitHom hE₁) := by
  classical
  rw [TauCeti.CStarAction.isEquivariant_iff]
  intro z a
  refine DFunLike.congr_fun (DirectedGraph.cstarAlgebra_hom_ext
    (φ := (P.inSplitHom hE₁).comp (E₁.gaugeAction z).toNonUnitalStarAlgHom)
    (ψ := (P.graph.gaugeAction z).toNonUnitalStarAlgHom.comp (P.inSplitHom hE₁)) ?_ ?_) a
  · intro v
    simp only [NonUnitalStarAlgHom.comp_apply]
    change P.inSplitHom hE₁ (E₁.gaugeAction z (E₁.p v)) =
      P.graph.gaugeAction z (P.inSplitHom hE₁ (E₁.p v))
    rw [E₁.gaugeAction_p]
    dsimp only [inSplitHom]
    rw [liftCK_p]
    by_cases hv : E₁.IsSource v
    · rw [inSplitProj_of_isSource P hv, P.graph.gaugeAction_p]
    · rw [inSplitProj_of_not_isSource P hv, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (P.graph.gaugeAction_p z _).symm
  · intro e
    simp only [NonUnitalStarAlgHom.comp_apply]
    change P.inSplitHom hE₁ (E₁.gaugeAction z (E₁.s e)) =
      P.graph.gaugeAction z (P.inSplitHom hE₁ (E₁.s e))
    rw [E₁.gaugeAction_s, Circle.smul_def, map_smul, ← Circle.smul_def]
    dsimp only [inSplitHom]
    rw [liftCK_s]
    by_cases hs : E₁.IsSource (E₁.source e)
    · rw [inSplitEdge_of_isSource P hs, P.graph.gaugeAction_s]
    · rw [inSplitEdge_of_not_isSource P hs, map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (P.graph.gaugeAction_s z _).symm

private lemma p_mem_range_inSplitHom (hE₁ : E₁.IsRowFinite) (v₂ : P.graph.Vertex) :
    P.graph.p v₂ ∈ (P.inSplitHom hE₁).range := by
  classical
  cases v₂ with
  | inl v =>
    change P.graph.p (P.vInl v) ∈ (P.inSplitHom hE₁).range
    exact ⟨E₁.p v.1,
      (liftCK_p hE₁ (isCuntzKriegerFamily_inSplit P hE₁) v.1).trans (inSplitProj_of_isSource P v.2)⟩
  | inr q =>
    change P.graph.p (P.vInr q) ∈ (P.inSplitHom hE₁).range
    refine ⟨∑ e ∈ inPartEdges P hE₁ q, E₁.s e * star (E₁.s e), ?_⟩
    rw [map_sum]
    refine (Finset.sum_congr rfl fun e _ ↦ ?_).trans (p_inr_eq_sum_inSplitEdge P hE₁ q).symm
    change (P.inSplitHom hE₁) (E₁.s e * star (E₁.s e)) = P.inSplitEdge e * star (P.inSplitEdge e)
    rw [map_mul (P.inSplitHom hE₁), map_star (P.inSplitHom hE₁)]
    dsimp only [inSplitHom]
    rw [liftCK_s]

private lemma s_mem_range_inSplitHom (hE₁ : E₁.IsRowFinite) (e₂ : P.graph.Edge) :
    P.graph.s e₂ ∈ (P.inSplitHom hE₁).range := by
  classical
  have hE₂ := P.isRowFinite_graph hE₁
  cases e₂ with
  | inl e =>
    change P.graph.s (P.eInl e) ∈ (P.inSplitHom hE₁).range
    exact ⟨E₁.s e.1,
      (liftCK_s hE₁ (isCuntzKriegerFamily_inSplit P hE₁) e.1).trans (inSplitEdge_of_isSource P e.2)⟩
  | inr q =>
    change P.graph.s (P.eInr q) ∈ (P.inSplitHom hE₁).range
    obtain ⟨a, ha⟩ := p_mem_range_inSplitHom P hE₁ (P.vInr ⟨E₁.source q.1, q.2⟩)
    refine ⟨E₁.s q.1 * a, ?_⟩
    rw [map_mul, ha]
    change (P.inSplitHom hE₁) (E₁.s q.1) * P.graph.p (P.vInr ⟨E₁.source q.1, q.2⟩) =
      P.graph.s (P.eInr q)
    have hck : (P.inSplitHom hE₁) (E₁.s q.1) = P.inSplitEdge q.1 := liftCK_s hE₁ _ q.1
    rw [hck]
    have hns : ¬ E₁.IsSource (E₁.source q.1) := fun hs ↦
      Nat.ne_of_gt (Fin.pos q.2) ((P.numParts_eq_zero_iff _).mpr hs)
    rw [inSplitEdge_of_not_isSource P hns, Finset.sum_mul, Finset.sum_eq_single q.2]
    · exact (P.graph.isCuntzKriegerFamily_p_s hE₂).s_mul_p_source (P.eInr q)
    · intro j _ hjq
      rw [← (P.graph.isCuntzKriegerFamily_p_s hE₂).s_mul_p_source (P.eInr ⟨q.1, j⟩), mul_assoc,
        P.graph.p_mul_p_of_ne
          (fun h ↦ hjq (Fin.ext (congrArg (fun x : P.graph.Vertex ↦
            match x with | .inl _ => 0 | .inr r => (r.2 : ℕ)) h))),
        mul_zero]
    · intro hnq; exact absurd (Finset.mem_univ q.2) hnq

/-- `P.inSplitHom` is surjective onto $C^*(E_2)$. -/
theorem inSplitHom_surjective (hE₁ : E₁.IsRowFinite) :
    Function.Surjective (P.inSplitHom hE₁) := by
  let φ := P.inSplitHom hE₁
  have hinj := E₁.injective_of_gauge_equivariant hE₁ P.graph.gaugeAction φ
    (inSplitHom_gauge_equivariant P hE₁) (inSplitHom_p_ne_zero P hE₁)
  have hisom : Isometry φ :=
    AddMonoidHomClass.isometry_of_norm φ (NonUnitalStarAlgHom.norm_map φ hinj)
  have hclosed : IsClosed (φ.range : Set P.graph.CStarAlgebra) := by
    rw [NonUnitalStarAlgHom.coe_range]
    exact hisom.isClosedEmbedding.isClosed_range
  have hadj : NonUnitalStarAlgebra.adjoin ℂ (Set.range P.graph.p ∪ Set.range P.graph.s) ≤
      φ.range := by
    rw [NonUnitalStarAlgebra.adjoin_le_iff]
    rintro _ (⟨v₂, rfl⟩ | ⟨e₂, rfl⟩)
    · exact p_mem_range_inSplitHom P hE₁ v₂
    · exact s_mem_range_inSplitHom P hE₁ e₂
  have htop : (NonUnitalStarAlgebra.adjoin ℂ
      (Set.range P.graph.p ∪ Set.range P.graph.s)).topologicalClosure ≤ φ.range :=
    fun _ hx ↦ hclosed.closure_subset_iff.mpr hadj hx
  rw [P.graph.topologicalClosure_adjoin_p_s] at htop
  intro y
  exact htop trivial

/-- **Theorem 4.3 (`\label{thm:gauge-action-*-iso-in-split}`, isomorphism)**: for a row-finite
directed graph $E_1$ and in-split $P$, the canonical Cuntz–Krieger family in $C^*(E_2)$ induces
a $*$-isomorphism $\pi : C^*(E_1) \simeq_{\star} C^*(E_2)$. -/
noncomputable def cstarEquiv (hE₁ : E₁.IsRowFinite) :
    E₁.CStarAlgebra ≃⋆ₐ[ℂ] P.graph.CStarAlgebra :=
  E₁.starAlgEquivOfGaugeEquivariantSurjective hE₁ P.graph.gaugeAction (P.inSplitHom hE₁)
    (inSplitHom_gauge_equivariant P hE₁) (inSplitHom_p_ne_zero P hE₁)
    (inSplitHom_surjective P hE₁)

@[simp, grind =]
theorem cstarEquiv_p (hE₁ : E₁.IsRowFinite) (v : E₁.Vertex) :
    P.cstarEquiv hE₁ (E₁.p v) = P.inSplitProj v := by
  dsimp only [cstarEquiv]
  rw [starAlgEquivOfGaugeEquivariantSurjective_apply]
  dsimp only [inSplitHom]; rw [liftCK_p]

@[simp, grind =]
theorem cstarEquiv_s (hE₁ : E₁.IsRowFinite) (e : E₁.Edge) :
    P.cstarEquiv hE₁ (E₁.s e) = P.inSplitEdge e := by
  dsimp only [cstarEquiv]
  rw [starAlgEquivOfGaugeEquivariantSurjective_apply]
  dsimp only [inSplitHom]; rw [liftCK_s]

private lemma p_range_mul_pathElem {E : DirectedGraph.{u}} (hE : E.IsRowFinite) (μ : E.Path) :
    E.p μ.range * E.pathElem μ = E.pathElem μ := by
  induction μ using Path.inductionOn with
  | vertex v =>
    rw [Path.range_vertex, E.pathElem_vertex, (E.isStarProjection_p v).isIdempotentElem.eq]
  | cons e μ' h _ =>
    rw [Path.range_cons, E.pathElem_cons, ← mul_assoc,
      (E.isCuntzKriegerFamily_p_s hE).p_range_mul_s hE e]

private lemma inSplitEdge_mul_diagonal_mul_star (hE₁ : E₁.IsRowFinite) (e : E₁.Edge)
    {d : P.graph.CStarAlgebra} (hd : d ∈ P.graph.diagonal) :
    P.inSplitEdge e * d * star (P.inSplitEdge e) ∈ P.graph.diagonal := by
  classical
  have hE₂ := P.isRowFinite_graph hE₁
  have hcont : Continuous fun x : P.graph.CStarAlgebra ↦
      P.inSplitEdge e * x * star (P.inSplitEdge e) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hspan : ∀ x ∈ Submodule.span ℂ
      (Set.range fun β : P.graph.Path ↦ P.graph.pathElem β * star (P.graph.pathElem β)),
      P.inSplitEdge e * x * star (P.inSplitEdge e) ∈ P.graph.diagonal := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨β, rfl⟩
      by_cases hs : E₁.IsSource (E₁.source e)
      · rw [inSplitEdge_of_isSource P hs]
        let e₂ : P.graph.Edge := P.eInl ⟨e, hs⟩
        change P.graph.s e₂ * (P.graph.pathElem β * star (P.graph.pathElem β)) *
          star (P.graph.s e₂) ∈ P.graph.diagonal
        by_cases hsrc : E₁.source e = P.baseVertex β.range
        · obtain ⟨v, hv_src, hv⟩ : ∃ (v : E₁.Vertex) (hv_src : E₁.IsSource v),
              β.range = P.vInl ⟨v, hv_src⟩ := by
            cases hβr : β.range with
            | inl w => exact ⟨w.1, w.2, rfl⟩
            | inr q =>
              exfalso
              have hbase : P.baseVertex β.range = q.1 := by rw [hβr]; rfl
              have hns : ¬ E₁.IsSource q.1 := fun hq ↦
                Nat.ne_of_gt (Fin.pos q.2) ((P.numParts_eq_zero_iff q.1).mpr hq)
              exact hns (hbase ▸ hsrc ▸ hs)
          have hsrc_v : E₁.source e = v := hsrc.trans (by rw [hv]; rfl)
          have hjoin : P.graph.source e₂ = β.range := by
            rw [hv]; exact congrArg P.vInl (Subtype.ext hsrc_v)
          have hrew : P.graph.s e₂ * (P.graph.pathElem β * star (P.graph.pathElem β)) *
              star (P.graph.s e₂) =
              P.graph.pathElem (Path.cons e₂ β hjoin) *
                star (P.graph.pathElem (Path.cons e₂ β hjoin)) := by
            rw [P.graph.pathElem_cons e₂ β hjoin, star_mul]; noncomm_ring
          rw [hrew]; exact P.graph.pathElem_mul_star_mem_diagonal _
        · have hzero : P.graph.s e₂ * P.graph.pathElem β = 0 := by
            rw [← (P.graph.isCuntzKriegerFamily_p_s hE₂).s_mul_p_source e₂,
              ← p_range_mul_pathElem hE₂ β, mul_assoc, ← mul_assoc (P.graph.p (P.graph.source e₂)),
              P.graph.p_mul_p_of_ne (fun h : P.graph.source e₂ = β.range ↦
                hsrc (congrArg P.baseVertex h)),
              zero_mul, mul_zero]
          rw [← mul_assoc (P.graph.s e₂), hzero, zero_mul, zero_mul]
          exact P.graph.diagonal.zero_mem
      · rw [inSplitEdge_of_not_isSource P hs, star_sum, Finset.sum_mul, Finset.sum_mul]
        refine P.graph.diagonal.toSubmodule.sum_mem fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine P.graph.diagonal.toSubmodule.sum_mem fun k _ ↦ ?_
        by_cases hjk : j = k
        · subst hjk
          let e₂ : P.graph.Edge := P.eInr ⟨e, j⟩
          change P.graph.s e₂ * (P.graph.pathElem β * star (P.graph.pathElem β)) *
            star (P.graph.s e₂) ∈ P.graph.diagonal
          by_cases hrng : β.range = P.vInr ⟨E₁.source e, j⟩
          · have hjoin : P.graph.source e₂ = β.range := hrng.symm
            have hrew : P.graph.s e₂ *
                (P.graph.pathElem β * star (P.graph.pathElem β)) *
                star (P.graph.s e₂) =
                P.graph.pathElem (Path.cons e₂ β hjoin) *
                  star (P.graph.pathElem (Path.cons e₂ β hjoin)) := by
              rw [P.graph.pathElem_cons e₂ β hjoin, star_mul]; noncomm_ring
            rw [hrew]; exact P.graph.pathElem_mul_star_mem_diagonal _
          · have hzero : P.graph.s e₂ * P.graph.pathElem β = 0 := by
              rw [← (P.graph.isCuntzKriegerFamily_p_s hE₂).s_mul_p_source e₂,
                ← p_range_mul_pathElem hE₂ β, mul_assoc,
                ← mul_assoc (P.graph.p (P.graph.source e₂)),
                P.graph.p_mul_p_of_ne (fun h : P.graph.source e₂ = β.range ↦ hrng h.symm),
                zero_mul, mul_zero]
            rw [← mul_assoc (P.graph.s e₂), hzero, zero_mul, zero_mul]
            exact P.graph.diagonal.zero_mem
        · let ej : P.graph.Edge := P.eInr ⟨e, j⟩
          let ek : P.graph.Edge := P.eInr ⟨e, k⟩
          change P.graph.s ej * (P.graph.pathElem β * star (P.graph.pathElem β)) *
            star (P.graph.s ek) ∈ P.graph.diagonal
          by_cases hrng : β.range = P.graph.source ej
          · have hne : β.range ≠ P.graph.source ek := by
              rw [hrng]
              intro h
              exact hjk (Fin.ext (congrArg (fun x : P.graph.Vertex ↦
                match x with | .inl _ => 0 | .inr r => (r.2 : ℕ)) h))
            have hzero : P.graph.s ek * P.graph.pathElem β = 0 := by
              rw [← (P.graph.isCuntzKriegerFamily_p_s hE₂).s_mul_p_source ek,
                ← p_range_mul_pathElem hE₂ β, mul_assoc, ← mul_assoc (P.graph.p _),
                P.graph.p_mul_p_of_ne (fun h ↦ hne h.symm), zero_mul, mul_zero]
            have hstar : star (P.graph.pathElem β) * star (P.graph.s ek) = 0 := by
              rw [← star_mul, hzero, star_zero]
            have hprod0 : P.graph.s ej *
                (P.graph.pathElem β * star (P.graph.pathElem β)) *
                star (P.graph.s ek) = 0 := by
              calc P.graph.s ej * (P.graph.pathElem β * star (P.graph.pathElem β)) *
                    star (P.graph.s ek)
                  = P.graph.s ej * P.graph.pathElem β *
                      (star (P.graph.pathElem β) * star (P.graph.s ek)) := by noncomm_ring
                _ = 0 := by rw [hstar, mul_zero]
            rw [hprod0]; exact P.graph.diagonal.zero_mem
          · have hzero : P.graph.s ej * P.graph.pathElem β = 0 := by
              rw [← (P.graph.isCuntzKriegerFamily_p_s hE₂).s_mul_p_source ej,
                ← p_range_mul_pathElem hE₂ β, mul_assoc, ← mul_assoc (P.graph.p _),
                P.graph.p_mul_p_of_ne (fun h ↦ hrng h.symm), zero_mul, mul_zero]
            rw [← mul_assoc (P.graph.s ej), hzero, zero_mul, zero_mul]
            exact P.graph.diagonal.zero_mem
    | zero => rw [mul_zero, zero_mul]; exact P.graph.diagonal.zero_mem
    | add _ _ _ _ ih₁ ih₂ => rw [mul_add, add_mul]; exact P.graph.diagonal.add_mem ih₁ ih₂
    | smul c _ _ ih => rw [mul_smul_comm, smul_mul_assoc]; exact P.graph.diagonal.smul_mem c ih
  have hd_cl : d ∈ closure (Submodule.span ℂ
      (Set.range fun β : P.graph.Path ↦ P.graph.pathElem β * star (P.graph.pathElem β)) :
      Set P.graph.CStarAlgebra) := by
    rw [← P.graph.coe_diagonal_eq_closure_span hE₂]; exact SetLike.mem_coe.mpr hd
  exact SetLike.mem_coe.mp ((P.graph.isClosed_diagonal.preimage hcont).closure_subset_iff.mpr
    (fun x hx ↦ SetLike.mem_coe.mpr (hspan x hx)) hd_cl)

private lemma s_mul_diagonal_mul_star (hE₁ : E₁.IsRowFinite) (e : E₁.Edge)
    {d : E₁.CStarAlgebra} (hd : d ∈ E₁.diagonal) :
    E₁.s e * d * star (E₁.s e) ∈ E₁.diagonal := by
  have hcont : Continuous fun x : E₁.CStarAlgebra ↦ E₁.s e * x * star (E₁.s e) :=
    (continuous_const.mul continuous_id).mul continuous_const
  change (d : E₁.CStarAlgebra) ∈ (E₁.diagonal : Set E₁.CStarAlgebra) at hd
  rw [E₁.coe_diagonal_eq_closure_span hE₁] at hd
  refine (E₁.isClosed_diagonal.preimage hcont).closure_subset_iff.mpr (fun x hx ↦ ?_) hd
  induction hx using Submodule.span_induction with
  | mem y hy =>
    simp only [Set.mem_preimage]
    rcases hy with ⟨α, rfl⟩
    dsimp only
    by_cases hjoin : E₁.source e = α.range
    · have hrew : E₁.s e * (E₁.pathElem α * star (E₁.pathElem α)) * star (E₁.s e) =
          E₁.pathElem (Path.cons e α hjoin) * star (E₁.pathElem (Path.cons e α hjoin)) := by
        rw [E₁.pathElem_cons, star_mul]; noncomm_ring
      rw [hrew]; exact E₁.pathElem_mul_star_mem_diagonal _
    · have hzero : E₁.s e * E₁.pathElem α = 0 := by
        rw [← (E₁.isCuntzKriegerFamily_p_s hE₁).s_mul_p_source e,
          ← p_range_mul_pathElem hE₁ α, mul_assoc, ← mul_assoc (E₁.p _),
          E₁.p_mul_p_of_ne hjoin, zero_mul, mul_zero]
      rw [← mul_assoc (E₁.s e), hzero, zero_mul, zero_mul]
      exact E₁.diagonal.zero_mem
  | zero => simp only [Set.mem_preimage, mul_zero, zero_mul]; exact E₁.diagonal.zero_mem
  | add _ _ _ _ ih₁ ih₂ =>
    simp only [Set.mem_preimage] at ih₁ ih₂ ⊢
    rw [mul_add, add_mul]; exact E₁.diagonal.add_mem ih₁ ih₂
  | smul c _ _ ih =>
    simp only [Set.mem_preimage] at ih ⊢
    rw [mul_smul_comm, smul_mul_assoc]; exact E₁.diagonal.smul_mem c ih

private lemma p_mem_image_diagonal_inSplit (hE₁ : E₁.IsRowFinite) (v₂ : P.graph.Vertex) :
    P.graph.p v₂ ∈ (P.cstarEquiv hE₁) '' (E₁.diagonal : Set E₁.CStarAlgebra) := by
  classical
  cases v₂ with
  | inl v =>
    change P.graph.p (P.vInl v) ∈ (P.cstarEquiv hE₁) '' (E₁.diagonal : Set E₁.CStarAlgebra)
    refine ⟨E₁.p v.1, E₁.p_mem_diagonal v.1, ?_⟩
    rw [P.cstarEquiv_p, inSplitProj_of_isSource P v.2]
  | inr q =>
    change P.graph.p (P.vInr q) ∈ (P.cstarEquiv hE₁) '' (E₁.diagonal : Set E₁.CStarAlgebra)
    let F := (E₁.inFinset hE₁ q.1).filter (fun e ↦
      ∃ h : E₁.range e = q.1, h ▸ P.part e = q.2)
    refine ⟨∑ e ∈ F, E₁.s e * star (E₁.s e),
      E₁.diagonal.toSubmodule.sum_mem fun e _ ↦ ?_, ?_⟩
    · simpa [pathElem_single] using E₁.pathElem_mul_star_mem_diagonal (.single e)
    · rw [map_sum]
      simp only [map_mul, map_star, P.cstarEquiv_s]
      exact (p_inr_eq_sum_inSplitEdge P hE₁ q).symm

/-- **Theorem 4.3 (`\label{thm:gauge-action-*-iso-in-split}`, diagonal preservation)**: the
$*$-isomorphism `P.cstarEquiv hE₁` maps $\mathcal{D}(E_1)$ onto $\mathcal{D}(E_2)$. -/
theorem map_diagonal_cstarEquiv (hE₁ : E₁.IsRowFinite) :
    E₁.diagonal.map (P.cstarEquiv hE₁).toNonUnitalStarAlgHom = P.graph.diagonal := by
  classical
  have hE₂ := P.isRowFinite_graph hE₁
  let π := P.cstarEquiv hE₁
  apply SetLike.coe_injective
  rw [NonUnitalStarSubalgebra.coe_map]
  change π '' (E₁.diagonal : Set E₁.CStarAlgebra) = (P.graph.diagonal : Set P.graph.CStarAlgebra)
  have hπ_diag_closed : IsClosed (π '' (E₁.diagonal : Set E₁.CStarAlgebra)) :=
    (StarAlgEquiv.isometry π).isClosedEmbedding.isClosedMap _ E₁.isClosed_diagonal
  have hspan₁ : ∀ x ∈ Submodule.span ℂ
      (Set.range fun α : E₁.Path ↦ E₁.pathElem α * star (E₁.pathElem α)),
      π x ∈ P.graph.diagonal := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨α, rfl⟩
      dsimp only
      induction α using Path.inductionOn with
      | vertex v =>
        rw [E₁.pathElem_vertex, (E₁.isStarProjection_p v).isSelfAdjoint.star_eq,
          (E₁.isStarProjection_p v).isIdempotentElem.eq]
        dsimp only [π]; rw [P.cstarEquiv_p]
        by_cases hv : E₁.IsSource v
        · rw [inSplitProj_of_isSource P hv]; exact P.graph.p_mem_diagonal _
        · rw [inSplitProj_of_not_isSource P hv]
          exact P.graph.diagonal.toSubmodule.sum_mem fun i _ ↦ P.graph.p_mem_diagonal _
      | cons e α' h ih =>
        rw [E₁.pathElem_cons, star_mul]
        simp only [map_mul, map_star]
        have hse : π (E₁.s e) = P.inSplitEdge e := P.cstarEquiv_s hE₁ e
        rw [hse, ← mul_assoc (P.inSplitEdge e * π (E₁.pathElem α')), mul_assoc (P.inSplitEdge e)]
        exact inSplitEdge_mul_diagonal_mul_star P hE₁ e
          (by simpa only [map_mul, map_star] using ih)
    | zero => rw [map_zero]; exact P.graph.diagonal.zero_mem
    | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact P.graph.diagonal.add_mem ih₁ ih₂
    | smul c _ _ ih => rw [map_smul]; exact P.graph.diagonal.smul_mem c ih
  have hspan₂ : ∀ x ∈ Submodule.span ℂ
      (Set.range fun β : P.graph.Path ↦ P.graph.pathElem β * star (P.graph.pathElem β)),
      x ∈ π '' (E₁.diagonal : Set E₁.CStarAlgebra) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨β, rfl⟩
      dsimp only
      induction β using Path.inductionOn with
      | vertex v₂ =>
        rw [P.graph.pathElem_vertex, (P.graph.isStarProjection_p v₂).isSelfAdjoint.star_eq,
          (P.graph.isStarProjection_p v₂).isIdempotentElem.eq]
        exact p_mem_image_diagonal_inSplit P hE₁ v₂
      | cons e₂ β' h ih =>
        obtain ⟨d, hd, hπd⟩ := ih
        rw [P.graph.pathElem_cons, star_mul, ← mul_assoc, mul_assoc (P.graph.s e₂), ← hπd]
        cases e₂ with
        | inl e =>
          change P.graph.s (P.eInl e) * π d * star (P.graph.s (P.eInl e)) ∈
            π '' (E₁.diagonal : Set E₁.CStarAlgebra)
          refine ⟨E₁.s e.1 * d * star (E₁.s e.1), s_mul_diagonal_mul_star hE₁ e.1 hd, ?_⟩
          rw [map_mul, map_mul, map_star]
          have hse : π (E₁.s e.1) = P.inSplitEdge e.1 := P.cstarEquiv_s hE₁ e.1
          rw [hse, inSplitEdge_of_isSource P e.2]
        | inr q =>
          let eq2 : P.graph.Edge := P.eInr q
          change P.graph.s eq2 * π d * star (P.graph.s eq2) ∈
            π '' (E₁.diagonal : Set E₁.CStarAlgebra)
          obtain ⟨p₀, hp₀, hπp₀⟩ :=
            p_mem_image_diagonal_inSplit P hE₁ (P.vInr ⟨E₁.source q.1, q.2⟩)
          have hsq : P.graph.s eq2 = P.inSplitEdge q.1 * π p₀ := by
            rw [hπp₀]
            have hns : ¬ E₁.IsSource (E₁.source q.1) := fun hs ↦
              Nat.ne_of_gt (Fin.pos q.2) ((P.numParts_eq_zero_iff _).mpr hs)
            rw [inSplitEdge_of_not_isSource P hns, Finset.sum_mul, Finset.sum_eq_single q.2]
            · have hsrc : P.graph.source eq2 = P.vInr ⟨E₁.source q.1, q.2⟩ := rfl
              rw [← hsrc]
              exact ((P.graph.isCuntzKriegerFamily_p_s hE₂).s_mul_p_source eq2).symm
            · intro j _ hjq
              let eqj : P.graph.Edge := P.eInr ⟨q.1, j⟩
              have hsrcj : P.graph.source eqj = P.vInr ⟨E₁.source q.1, j⟩ := rfl
              have hsrcq : P.graph.source eq2 = P.vInr ⟨E₁.source q.1, q.2⟩ := rfl
              have hne : P.graph.source eqj ≠ P.graph.source eq2 := by
                rw [hsrcj, hsrcq]
                intro h
                exact hjq (Fin.ext (congrArg (fun x : P.graph.Vertex ↦
                  match x with | .inl _ => 0 | .inr r => (r.2 : ℕ)) h))
              rw [← (P.graph.isCuntzKriegerFamily_p_s hE₂).s_mul_p_source eqj, mul_assoc,
                ← hsrcq, P.graph.p_mul_p_of_ne hne, mul_zero]
            · intro hnq; exact absurd (Finset.mem_univ q.2) hnq
          refine ⟨E₁.s q.1 * (p₀ * d * star p₀) * star (E₁.s q.1),
            s_mul_diagonal_mul_star hE₁ q.1
              (E₁.diagonal.mul_mem (E₁.diagonal.mul_mem hp₀ hd) (E₁.diagonal.star_mem' hp₀)), ?_⟩
          rw [map_mul, map_mul, map_mul, map_mul, map_star, map_star]
          have hsq1 : π (E₁.s q.1) = P.inSplitEdge q.1 := P.cstarEquiv_s hE₁ q.1
          rw [hsq1, hsq, star_mul]; noncomm_ring
    | zero => exact ⟨0, E₁.diagonal.zero_mem, map_zero π⟩
    | add _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨d₁, hd₁, h1⟩; rcases ih₂ with ⟨d₂, hd₂, h2⟩
      exact ⟨d₁ + d₂, E₁.diagonal.add_mem hd₁ hd₂, by rw [map_add, h1, h2]⟩
    | smul c _ _ ih =>
      rcases ih with ⟨d, hd, h1⟩
      exact ⟨c • d, E₁.diagonal.smul_mem c hd, by rw [map_smul, h1]⟩
  apply Set.Subset.antisymm
  · rw [E₁.coe_diagonal_eq_closure_span hE₁]
    refine (image_closure_subset_closure_image (StarAlgEquiv.isometry π).continuous).trans
      (closure_minimal ?_ P.graph.isClosed_diagonal)
    rintro _ ⟨x, hx, rfl⟩
    exact SetLike.mem_coe.mpr (hspan₁ x hx)
  · rw [P.graph.coe_diagonal_eq_closure_span hE₂]
    exact closure_minimal hspan₂ hπ_diag_closed

/-- The induced edge function $g : E_2^1 \to \mathbb{Z}$ on the in-split graph sending both
$\overline{e}$ and $\overline{e}_j$ to $f(e)$. -/
def inducedEdgeWeight (f : E₁.Edge → ℤ) : P.graph.Edge → ℤ :=
  fun e₂ ↦ f (P.baseEdge e₂)

private lemma weightedGaugeAction_sum {G : DirectedGraph.{u}} (g : G.Edge → ℤ) (z : Circle)
    {ι : Type*} (s : Finset ι) (x : ι → G.CStarAlgebra) :
    G.weightedGaugeAction g z (∑ i ∈ s, x i) = ∑ i ∈ s, G.weightedGaugeAction g z (x i) :=
  map_sum (G.weightedGaugeAction g z) x s

private lemma circle_smul_sum {G : DirectedGraph.{u}} (z : Circle)
    {ι : Type*} (s : Finset ι) (x : ι → G.CStarAlgebra) :
    z • (∑ i ∈ s, x i) = ∑ i ∈ s, z • x i :=
  Finset.smul_sum

private lemma weightedGaugeAction_s_of_eq {G : DirectedGraph.{u}} (g : G.Edge → ℤ)
    (e : G.Edge) (n : ℤ) (hn : g e = n) (z : Circle) :
    (z ^ n) • G.s e = G.weightedGaugeAction g z (G.s e) := by
  rw [G.weightedGaugeAction_s, hn]

/-- **Theorem 4.3 (`\label{thm:gauge-action-*-iso-in-split}`, equivariance)**: the
$*$-isomorphism `P.cstarEquiv hE₁` intertwines $\gamma^{E_1, f}$ and
$\gamma^{E_2, \mathrm{inducedEdgeWeight}(f)}$ for all $z \in \mathbb{T}$. -/
theorem cstarEquiv_weightedGaugeAction (hE₁ : E₁.IsRowFinite) (f : E₁.Edge → ℤ)
    (z : Circle) (x : E₁.CStarAlgebra) :
    P.cstarEquiv hE₁ (E₁.weightedGaugeAction f z x) =
      P.graph.weightedGaugeAction (P.inducedEdgeWeight f) z (P.cstarEquiv hE₁ x) := by
  classical
  let π := P.cstarEquiv hE₁
  have hhom : π.toNonUnitalStarAlgHom.comp (E₁.weightedGaugeAction f z).toNonUnitalStarAlgHom =
      (P.graph.weightedGaugeAction (P.inducedEdgeWeight f) z).toNonUnitalStarAlgHom.comp
        π.toNonUnitalStarAlgHom := by
    refine DirectedGraph.cstarAlgebra_hom_ext ?_ ?_
    · intro v
      simp only [NonUnitalStarAlgHom.comp_apply]
      change P.cstarEquiv hE₁ (E₁.weightedGaugeAction f z (E₁.p v)) =
        P.graph.weightedGaugeAction (P.inducedEdgeWeight f) z (P.cstarEquiv hE₁ (E₁.p v))
      rw [E₁.weightedGaugeAction_p, P.cstarEquiv_p]
      by_cases hv : E₁.IsSource v
      · rw [inSplitProj_of_isSource P hv]
        exact (P.graph.weightedGaugeAction_p (P.inducedEdgeWeight f) z _).symm
      · rw [inSplitProj_of_not_isSource P hv, weightedGaugeAction_sum]
        exact Finset.sum_congr rfl fun i _ ↦
          (P.graph.weightedGaugeAction_p (P.inducedEdgeWeight f) z _).symm
    · intro e
      simp only [NonUnitalStarAlgHom.comp_apply]
      change P.cstarEquiv hE₁ (E₁.weightedGaugeAction f z (E₁.s e)) =
        P.graph.weightedGaugeAction (P.inducedEdgeWeight f) z (P.cstarEquiv hE₁ (E₁.s e))
      rw [E₁.weightedGaugeAction_s, Circle.smul_def, map_smul, ← Circle.smul_def, P.cstarEquiv_s]
      by_cases hs : E₁.IsSource (E₁.source e)
      · rw [inSplitEdge_of_isSource P hs]
        exact weightedGaugeAction_s_of_eq (P.inducedEdgeWeight f) (P.eInl ⟨e, hs⟩) (f e) rfl z
      · rw [inSplitEdge_of_not_isSource P hs, weightedGaugeAction_sum, circle_smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦
          weightedGaugeAction_s_of_eq (P.inducedEdgeWeight f) (P.eInr ⟨e, j⟩) (f e) rfl z
  exact DFunLike.congr_fun hhom x

end InSplit

/-- **Theorem 4.3**: for any row-finite directed
graph $E_1$ and proper in-split $P$, there exists a $*$-isomorphism
$\pi : C^*(E_1) \simeq_{\star} C^*(P.\mathrm{graph})$ mapping $\mathcal{D}(E_1)$ onto
$\mathcal{D}(P.\mathrm{graph})$ such that for every edge function $f : E_1^1 \to \mathbb{Z}$,
there exists an edge function $g : P.\mathrm{graph}^1 \to \mathbb{Z}$ satisfying
$\pi \circ \gamma_z^{E_1, f} = \gamma_z^{P.\mathrm{graph}, g} \circ \pi$ for all
$z \in \mathbb{T}$. -/
theorem gauge_action_star_iso_in_split {E₁ : DirectedGraph.{u}} (hE₁ : E₁.IsRowFinite)
    (P : InSplit E₁) (_hP : P.IsProper) :
    ∃ π : E₁.CStarAlgebra ≃⋆ₐ[ℂ] P.graph.CStarAlgebra,
      E₁.diagonal.map π.toNonUnitalStarAlgHom = P.graph.diagonal ∧
      ∀ f : E₁.Edge → ℤ, ∃ g : P.graph.Edge → ℤ,
        ∀ (z : Circle) (x : E₁.CStarAlgebra),
          π (E₁.weightedGaugeAction f z x) = P.graph.weightedGaugeAction g z (π x) :=
  ⟨P.cstarEquiv hE₁, P.map_diagonal_cstarEquiv hE₁,
    fun f ↦ ⟨P.inducedEdgeWeight f, P.cstarEquiv_weightedGaugeAction hE₁ f⟩⟩

end InSplitCStarIso

/-! ### 4. Examples 4.4 and 4.5 -/

section InSplitExamples

/-- The 2-vertex weighted graph $E_1$ from Example 4.4 (`v = 0` with loop `0 → 0`, `w = 1` with
edge `1 → 0`). -/
abbrev example44E₁ : DirectedGraph.{0} where
  Vertex := Fin 2; Edge := Fin 2; source := ![0, 1]; range := ![0, 0]

/-- The edge weight function $f : E_1^1 \to \mathbb{Z}$ in Example 4.4 assigning weight `1` to
the loop at `v` and weight `2` to the edge `w → v`. -/
def example44Weight : example44E₁.Edge → ℤ := ![1, 2]

/-- The proper in-split of `example44E₁` splitting $r_1^{-1}(v)$ into `{loop}` and `{w → v}`. -/
def example44InSplit : InSplit example44E₁ where
  numParts := ![2, 0]
  numParts_eq_zero_iff v := by fin_cases v <;> rw [isSource_iff] <;> decide
  part | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩
  part_surjective v i := by
    fin_cases v
    · fin_cases i
      · exact ⟨0, rfl, rfl⟩
      · exact ⟨1, rfl, rfl⟩
    · exact Fin.elim0 i

/-- **Example 4.4**: on `example44InSplit`, the induced edge function `g` assigns weight `1` to
both split copies of the loop at `v` and weight `2` to the edge from `w̄`. -/
theorem example44_weight :
    example44InSplit.inducedEdgeWeight example44Weight (.inr ⟨0, ⟨0, by decide⟩⟩) = 1 ∧
      example44InSplit.inducedEdgeWeight example44Weight (.inr ⟨0, ⟨1, by decide⟩⟩) = 1 ∧
      example44InSplit.inducedEdgeWeight example44Weight (.inl ⟨1, by
        rw [isSource_iff]; intro e; fin_cases e <;> decide⟩) = 2 :=
  ⟨rfl, rfl, rfl⟩

/-- The 4-vertex directed graph $E_1$ from Example 4.5 (`w = 0`, `x = 1`, `y = 2`, `z = 3`, with
edges `0 → 2`, `1 → 2`, and `e = 2 : y → z`). -/
abbrev example45E₁ : DirectedGraph.{0} where
  Vertex := Fin 4; Edge := Fin 3; source := ![0, 1, 2]; range := ![2, 2, 3]

/-- The proper in-split of `example45E₁` splitting vertex `y = 2` into `ȳ₁` and `ȳ₂`. -/
def example45InSplit : InSplit example45E₁ where
  numParts := ![0, 0, 2, 1]
  numParts_eq_zero_iff v := by fin_cases v <;> rw [isSource_iff] <;> decide
  part | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨0, by decide⟩
  part_surjective v i := by
    fin_cases v
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · fin_cases i
      · exact ⟨0, rfl, rfl⟩
      · exact ⟨1, rfl, rfl⟩
    · fin_cases i; exact ⟨2, rfl, rfl⟩

private lemma int_eq_of_circle_zpow_eq {a b : ℤ} (h : ∀ z : Circle, z ^ a = z ^ b) : a = b := by
  let m : ℤ := a - b
  have hm : ∀ z : Circle, z ^ m = 1 := fun z ↦ by dsimp only [m]; rw [zpow_sub, h z, mul_inv_cancel]
  let N : ℝ := (m.natAbs : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  let θ : ℝ := Real.pi / N
  let z₀ : Circle := ⟨Complex.exp (↑θ * Complex.I),
    mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I θ)⟩
  have hz : ((z₀ ^ m : Circle) : ℂ) = 1 := congrArg Subtype.val (hm z₀)
  rw [Circle.coe_zpow] at hz; dsimp only [z₀] at hz
  rw [← Complex.exp_int_mul, ← Complex.exp_zero] at hz
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hz
  have him := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.intCast_re, Complex.ofReal_re, Complex.I_im, mul_one,
    Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, Complex.intCast_im, zero_mul,
    Complex.zero_im, Complex.add_im, Complex.re_ofNat, Complex.mul_re, sub_zero] at him
  have habs : |(m : ℝ)| = (m.natAbs : ℝ) := by rw [← Int.cast_abs, Nat.cast_natAbs]
  have hm_lt : (m : ℝ) < N := by have := le_abs_self (m : ℝ); dsimp only [N]; linarith
  have hm_gt : -N < (m : ℝ) := by have := neg_abs_le (m : ℝ); dsimp only [N]; linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hprod_lt : (m : ℝ) * θ < Real.pi := by
    dsimp only [θ]; rw [← mul_div_assoc, div_lt_iff₀ hN_pos]; nlinarith
  have hprod_gt : -Real.pi < (m : ℝ) * θ := by
    dsimp only [θ]; rw [← mul_div_assoc, lt_div_iff₀ hN_pos]; nlinarith
  have hn0 : n = 0 := by
    rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn_neg
      nlinarith
    · rfl
    · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      nlinarith
  subst hn0; simp only [Int.cast_zero, zero_mul, add_zero] at him
  have hm0 : (m : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right
    (div_ne_zero (ne_of_gt hpi_pos) (ne_of_gt hN_pos))
  exact sub_eq_zero.mp (Int.cast_eq_zero.mp hm0)

/-- **Example 4.5**: for any edge function
$g : E_2^1 \to \mathbb{Z}$ with $g(\overline{e}_1) \neq g(\overline{e}_2)$, there is no edge
function $f : E_1^1 \to \mathbb{Z}$ satisfying $\gamma_z^{E_2, g} \circ \pi = \pi \circ
\gamma_z^{E_1, f}$ for all $z \in \mathbb{T}$. -/
theorem example45_not_exists_edgeWeight_left (g : example45InSplit.graph.Edge → ℤ)
    (hne : g (.inr ⟨2, ⟨0, by decide⟩⟩) ≠ g (.inr ⟨2, ⟨1, by decide⟩⟩)) :
    ¬ ∃ f : example45E₁.Edge → ℤ,
      ∀ (z : Circle) (x : example45E₁.CStarAlgebra),
        example45InSplit.graph.weightedGaugeAction g z
          (example45InSplit.cstarEquiv isRowFinite_of_finite x) =
        example45InSplit.cstarEquiv isRowFinite_of_finite
          (example45E₁.weightedGaugeAction f z x) := by
  rintro ⟨f, hf⟩
  let G := example45InSplit.graph
  have hE₂ := example45InSplit.isRowFinite_graph isRowFinite_of_finite
  let e : example45E₁.Edge := 2
  let p₁ : G.Vertex := .inr ⟨2, ⟨0, by decide⟩⟩
  let e₁ : G.Edge := .inr ⟨2, ⟨0, by decide⟩⟩
  let e₂ : G.Edge := .inr ⟨2, ⟨1, by decide⟩⟩
  have hns : ¬ example45E₁.IsSource (example45E₁.source e) := by
    rw [isSource_iff]; intro h; exact h 0 rfl
  have hsum : example45InSplit.inSplitEdge e = G.s e₁ + G.s e₂ := by
    rw [InSplit.inSplitEdge_of_not_isSource _ hns]; exact Fin.sum_univ_two _
  have heq_z (z : Circle) :
      (z ^ g e₁) • G.s e₁ + (z ^ g e₂) • G.s e₂ = (z ^ f e) • G.s e₁ + (z ^ f e) • G.s e₂ := by
    have h0 := hf z (example45E₁.s e)
    rw [example45InSplit.cstarEquiv_s, example45E₁.weightedGaugeAction_s, Circle.smul_def,
      map_smul, ← Circle.smul_def, example45InSplit.cstarEquiv_s, hsum, map_add,
      G.weightedGaugeAction_s, G.weightedGaugeAction_s, smul_add] at h0
    exact h0
  have hsrc_ne : G.source e₂ ≠ G.source e₁ := by
    intro h
    exact absurd (congrArg (fun x : G.Vertex ↦ match x with | .inl _ => 0 | .inr r => (r.2 : ℕ)) h)
      (by decide)
  have hkill (ei ej : G.Edge) (hsrc : G.source ej ≠ G.source ei)
      (hor : ∀ z : Circle, (z ^ g ei) • G.s ei + (z ^ g ej) • G.s ej =
        (z ^ f e) • G.s ei + (z ^ f e) • G.s ej) : g ei = f e := by
    refine int_eq_of_circle_zpow_eq fun z ↦ ?_
    have hmul := congrArg (· * G.p (G.source ei)) (hor z)
    have hpj : G.s ej * G.p (G.source ei) = 0 := by
      rw [← (G.isCuntzKriegerFamily_p_s hE₂).s_mul_p_source ej, mul_assoc,
        G.p_mul_p_of_ne hsrc, mul_zero]
    rw [add_mul, add_mul, Circle.smul_def, Circle.smul_def, Circle.smul_def, Circle.smul_def,
      smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      (G.isCuntzKriegerFamily_p_s hE₂).s_mul_p_source ei, hpj, smul_zero,
      add_zero, smul_zero, add_zero, ← sub_eq_zero, ← sub_smul] at hmul
    rcases smul_eq_zero.mp hmul with hc | hs0
    · exact Subtype.ext (sub_eq_zero.mp hc)
    · exact absurd hs0 (G.s_ne_zero hE₂ ei)
  exact hne ((hkill e₁ e₂ hsrc_ne heq_z).trans
    (hkill e₂ e₁ hsrc_ne.symm fun z ↦ by rw [add_comm, heq_z z, add_comm]).symm)

end InSplitExamples

end Papers.arxiv_2212_05481
