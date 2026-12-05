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
# Out-Splits of Row-Finite Graphs, Strong Shift Equivalence, and Weighted Gauge Actions

Formalizes Section 5 (`\label{sec:outsplits}`, lines 587–761) of
`main.tex` (`arXiv:2212.05481`):

1. **Out-splits and proper out-splits (`OutSplit`, `OutSplit.IsProper`, `OutSplit.graph`)**
   (Definition 5.1): partitioning outgoing edge fibers $s_1^{-1}(v)$
   for non-sinks ($m(v) = 0$ for sinks and $m(v) = 1$ with unpartitioned $s_1^{-1}(v)$ for
   non-sink sources), with properness requiring $m(v) = 1$ whenever $r_1^{-1}(v)$ is infinite,
   and row-finiteness preservation (`OutSplit.isRowFinite_graph`).
2. **Out-splits as strong shift equivalences with weight-preserving edge functions** (Lemma
5.2): every proper out-split $E_2$ of a row-finite graph $E_1$ is
   elementary SSE to $E_1$ via a bipartite graph $E_3$, and every edge function $f : E_1^1 \to \Z$
   extends to weight-preserving edge functions $g, h$.
3. **Triple Morita equivalence for weighted gauge actions under out-splits** (Corollary 5.3,
   lines 623–627): for any row-finite graph $E_1$, proper out-split $E_2$, and edge function
   $f : E_1^1 \to \mathbb{Z}$, there exists $g : E_2^1 \to \mathbb{Z}$ such that
   $(C^*(E_1), \gamma^{E_1, f}, \mathcal{D}(E_1))$ and
   $(C^*(E_2), \gamma^{E_2, g}, \mathcal{D}(E_2))$ are Morita equivalent.
4. **Weighted out-split example and obstruction to reversing edge weights** (Examples 5.4 and
   5.5).

## Main declarations

- `OutSplit`, `OutSplit.IsProper`, `OutSplit.IsProper.of_isRowFinite`, `OutSplit.graph`,
  `OutSplit.isRowFinite_graph`: Definition 5.1.
- `OutSplit.sseGraph`, `OutSplit.sseThetaLeft`, `OutSplit.sseThetaRight`,
  `OutSplit.isElementarySSEVia`, `OutSplit.exists_weightPreserving`: Lemma 5.2.
- `OutSplit.areTripleMoritaEquivalent_weighted`, `triple_morita_equivalence_out_split`:
  Corollary 5.3.
- `example54E₁`, `example54OutSplit`, `example54Weight`, `example54_weights`: Example 5.4.
- `example55E₁`, `example55OutSplit`, `example55_no_solution`: Example 5.5.

## Source correspondence

- `main.tex` (`arXiv:2212.05481`):
  - Definition 5.1 (`\label{def:out-splits}`, lines 592–602): `OutSplit`, `OutSplit.IsProper`,
    `OutSplit.graph` (see `README.md#formalization-notes` for sink/source and $s_1(e)$
    subscript clarification).
  - Lemma 5.2 (`\label{lem:out-split-sse}`, lines 606–619): `OutSplit.isElementarySSEVia`,
    `OutSplit.exists_weightPreserving`.
  - Corollary 5.3 (lines 623–627): `OutSplit.areTripleMoritaEquivalent_weighted`,
    `triple_morita_equivalence_out_split`.
  - Example 5.4 (lines 629–690): `example54E₁`, `example54OutSplit`, `example54_weights`.
  - Example 5.5 (`\label{rmk:SSE-reverse}`, lines 692–751): `example55E₁`, `example55OutSplit`,
    `example55_no_solution`.

## Formalization Notes

- Definition 5.1 (`main.tex`, lines 594–601): see `README.md#formalization-notes` regarding
  sinks vs. sources ($m(v) = 0$ for sinks and unpartitioned $m(v) = 1$ for non-sink sources) and
  the subscript $e \in \mathcal{E}^i_{s_1(e)}$.
-/

@[expose] public section

namespace Papers.arxiv_2212_05481

open DirectedGraph CStarAlgebra
open scoped CStarAlgebra ComplexOrder ComplexStarModule MultiplierAlgebra

universe u

/-! ### 1. Definition 5.1: Out-Splits and Proper Out-Splits -/

section OutSplitDefs

/-- An *out-split* of a directed graph $E_1 = (E_1^0, E_1^1, r_1, s_1)$: `numParts v = m(v)`
vanishes iff $v$ is a sink, equals $1$ when $v$ is a non-sink source (so $s_1^{-1}(v)$ is kept
unpartitioned), and for each non-sink $v$ partitions $s_1^{-1}(v)$ into non-empty blocks indexed
by `Fin (numParts v)`. -/
structure OutSplit (E₁ : DirectedGraph.{u}) : Type u where
  /-- Number $m(v)$ of outgoing-edge partition blocks at vertex $v$ ($0$ when $v$ is a sink). -/
  numParts : E₁.Vertex → ℕ
  /-- $m(v) = 0$ if and only if $v$ is a sink. -/
  numParts_eq_zero_iff : ∀ v : E₁.Vertex, numParts v = 0 ↔ E₁.IsSink v
  /-- Source vertices with outgoing edges are not split ($m(v) = 1$). -/
  numParts_eq_one_of_isSource : ∀ v : E₁.Vertex, E₁.IsSource v → ¬ E₁.IsSink v → numParts v = 1
  /-- Block assignment $e \in \mathcal{E}_{\mathrm{part}(e)}^{s_1(e)}$. -/
  part : ∀ e : E₁.Edge, Fin (numParts (E₁.source e))
  /-- Every block $\mathcal{E}_i^v$ ($1 \le i \le m(v)$) at a non-sink vertex $v$ is non-empty. -/
  part_surjective : ∀ (v : E₁.Vertex) (i : Fin (numParts v)),
    ∃ (e : E₁.Edge) (h : E₁.source e = v), h ▸ part e = i

namespace OutSplit

variable {E₁ : DirectedGraph.{u}} (P : OutSplit E₁)

lemma numParts_pos_of_not_isSink {v : E₁.Vertex} (hv : ¬ E₁.IsSink v) :
    0 < P.numParts v :=
  Nat.pos_of_ne_zero fun h0 ↦ hv ((P.numParts_eq_zero_iff v).mp h0)

lemma numParts_source_pos (e : E₁.Edge) : 0 < P.numParts (E₁.source e) :=
  P.numParts_pos_of_not_isSink (not_isSink_iff.mpr ⟨e, rfl⟩)

/-- An out-split is *proper* if infinite receivers cannot be split ($m(v) = 1$ whenever
$r_1^{-1}(v)$ is infinite). -/
def IsProper : Prop :=
  ∀ v : E₁.Vertex, (E₁.inEdges v).Infinite → P.numParts v = 1

/-- Every out-split of a row-finite directed graph is automatically proper. -/
theorem IsProper.of_isRowFinite (hE₁ : E₁.IsRowFinite) : P.IsProper :=
  fun v hinf ↦ absurd (hE₁ v) hinf

/-- The *out-split graph* $E_2 = (E_2^0, E_2^1, r_2, s_2)$ associated to `P : OutSplit E₁`:
- vertices are $\overline{v}$ (`Sum.inl ⟨v, hv⟩`) for sinks and $\overline{v}^i$
  (`Sum.inr ⟨v, i⟩`) for $0 \le i < m(v)$;
- edges are $\overline{e}$ (`Sum.inl ⟨e, hr⟩`) when $r_1(e)$ is a sink and $\overline{e}^j$
  (`Sum.inr ⟨e, j⟩`) when $0 \le j < m(r_1(e))$, with source $\overline{s_1(e)}^{\mathrm{part}(e)}$.
-/
def graph : DirectedGraph.{u} where
  Vertex := {v : E₁.Vertex // E₁.IsSink v} ⊕ (Σ v : E₁.Vertex, Fin (P.numParts v))
  Edge := {e : E₁.Edge // E₁.IsSink (E₁.range e)} ⊕
    (Σ e : E₁.Edge, Fin (P.numParts (E₁.range e)))
  source := Sum.elim (fun e ↦ .inr ⟨E₁.source e.1, P.part e.1⟩)
    (fun p ↦ .inr ⟨E₁.source p.1, P.part p.1⟩)
  range := Sum.elim (fun e ↦ .inl ⟨E₁.range e.1, e.2⟩) (fun p ↦ .inr ⟨E₁.range p.1, p.2⟩)

/-- Underlying vertex $v \in E_1^0$ of a vertex in `P.graph`. -/
def baseVertex : P.graph.Vertex → E₁.Vertex
  | .inl v => v.1
  | .inr p => p.1

/-- Underlying edge $e \in E_1^1$ of an edge in `P.graph`. -/
def baseEdge : P.graph.Edge → E₁.Edge
  | .inl e => e.1
  | .inr p => p.1

@[simp] lemma baseVertex_source (e₂ : P.graph.Edge) :
    P.baseVertex (P.graph.source e₂) = E₁.source (P.baseEdge e₂) := by
  cases e₂ <;> rfl

@[simp] lemma baseVertex_range (e₂ : P.graph.Edge) :
    P.baseVertex (P.graph.range e₂) = E₁.range (P.baseEdge e₂) := by
  cases e₂ <;> rfl

/-- The out-split graph `P.graph` of a row-finite graph $E_1$ is row-finite. -/
theorem isRowFinite_graph (hE₁ : E₁.IsRowFinite) : P.graph.IsRowFinite := by
  rintro (⟨v, hv⟩ | ⟨v, i⟩)
  · classical
    let F : Finset E₁.Edge := (hE₁ v).toFinset
    refine (Finset.finite_toSet (F.image fun e ↦ if hr : E₁.IsSink (E₁.range e) then
        (Sum.inl ⟨e, hr⟩ : P.graph.Edge) else
        Sum.inr ⟨e, ⟨0, P.numParts_pos_of_not_isSink hr⟩⟩)).subset ?_
    rintro (⟨e, hr⟩ | ⟨e, j⟩) he
    · change P.graph.range (.inl ⟨e, hr⟩) = .inl ⟨v, hv⟩ at he
      simp only [graph, Sum.elim_inl, Sum.inl.injEq, Subtype.mk.injEq] at he
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨e, (hE₁ v).mem_toFinset.mpr he, ?_⟩)
      simp only [hr, ↓reduceDIte]
    · change P.graph.range (.inr ⟨e, j⟩) = .inl ⟨v, hv⟩ at he
      simp [graph] at he
  · classical
    let F : Finset E₁.Edge := (hE₁ v).toFinset
    refine (Finset.finite_toSet (F.image fun e ↦ if hr : E₁.range e = v then
        (Sum.inr ⟨e, hr ▸ i⟩ : P.graph.Edge) else
        if hs : E₁.IsSink (E₁.range e) then Sum.inl ⟨e, hs⟩ else
          Sum.inr ⟨e, ⟨0, P.numParts_pos_of_not_isSink hs⟩⟩)).subset ?_
    rintro (⟨e, hr⟩ | ⟨e, j⟩) he
    · change P.graph.range (.inl ⟨e, hr⟩) = .inr ⟨v, i⟩ at he
      simp [graph] at he
    · change P.graph.range (.inr ⟨e, j⟩) = .inr ⟨v, i⟩ at he
      simp only [graph, Sum.elim_inr, Sum.inr.injEq, Sigma.mk.injEq] at he
      rcases he with ⟨hr, hj⟩
      subst hr
      have hj' : j = i := eq_of_heq hj
      subst hj'
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨e, (hE₁ (E₁.range e)).mem_toFinset.mpr rfl, ?_⟩)
      simp only [↓reduceDIte]

end OutSplit

end OutSplitDefs

/-! ### 2. Lemma 5.2 and Corollary 5.3: Out-Splits as Strong Shift Equivalences -/

section OutSplitSSE

namespace OutSplit

variable {E₁ : DirectedGraph.{u}} (P : OutSplit E₁)

/-- The bipartite graph $E_3$ mediating elementary strong shift equivalence between $E_1$ and
its out-split graph `P.graph`. -/
def sseGraph : DirectedGraph.{u} where
  Vertex := E₁.Vertex ⊕ P.graph.Vertex
  Edge := P.graph.Vertex ⊕ E₁.Edge
  source := Sum.elim (fun v₂ ↦ .inl (P.baseVertex v₂))
    (fun e ↦ .inr (.inr ⟨E₁.source e, P.part e⟩))
  range := Sum.elim (fun v₂ ↦ .inr v₂) (fun e ↦ .inl (E₁.range e))

/-- Canonical vertex equivalence $E_1^0 \oplus E_2^0 \simeq E_3^0$ for `P.sseGraph`. -/
def sseVertexEquiv : E₁.Vertex ⊕ P.graph.Vertex ≃ P.sseGraph.Vertex :=
  Equiv.refl _

/-- Canonical edge equivalence $E_2^0 \oplus E_1^1 \simeq E_3^1$ for `P.sseGraph`. -/
def sseEdgeEquiv : P.graph.Vertex ⊕ E₁.Edge ≃ P.sseGraph.Edge :=
  Equiv.refl _

/-- Canonical equivalence unfolding the vertex sum of `P.graph`. -/
def graphVertexEquiv :
    {v : E₁.Vertex // E₁.IsSink v} ⊕ (Σ v : E₁.Vertex, Fin (P.numParts v)) ≃ P.graph.Vertex :=
  Equiv.refl _

@[simp] lemma sseGraph_source_inl (v₂ : P.graph.Vertex) :
    P.sseGraph.source (.inl v₂) = .inl (P.baseVertex v₂) := rfl

@[simp] lemma sseGraph_source_inr (e : E₁.Edge) :
    P.sseGraph.source (.inr e) = .inr (.inr ⟨E₁.source e, P.part e⟩) := rfl

@[simp] lemma sseGraph_range_inl (v₂ : P.graph.Vertex) :
    P.sseGraph.range (.inl v₂) = .inr v₂ := rfl

@[simp] lemma sseGraph_range_inr (e : E₁.Edge) :
    P.sseGraph.range (.inr e) = .inl (E₁.range e) := rfl

private lemma isRowFinite_sseGraph (hE₁ : E₁.IsRowFinite) : P.sseGraph.IsRowFinite := by
  rintro (v | v₂)
  · classical
    let F : Finset E₁.Edge := (hE₁ v).toFinset
    refine (Finset.finite_toSet (F.image (Sum.inr : E₁.Edge → P.sseGraph.Edge))).subset ?_
    rintro (w₂ | e) he
    · cases mem_inEdges_iff.mp he
    · have hrv : E₁.range e = v := Sum.inl.inj (mem_inEdges_iff.mp he)
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨e, (hE₁ v).mem_toFinset.mpr hrv, rfl⟩)
  · refine (Set.finite_singleton (.inl v₂)).subset ?_
    rintro (w₂ | e) he
    · have hwv : w₂ = v₂ := Sum.inr.inj (mem_inEdges_iff.mp he)
      subst hwv
      exact Set.mem_singleton _
    · cases mem_inEdges_iff.mp he

/-- Forward map of $\theta_1 : E_1^1 \to E_3^2(E_1^0, E_1^0)$ for an out-split. -/
def sseThetaLeftToFun (e : E₁.Edge) :
    LengthTwoPath P.sseGraph
      (Set.range (P.sseVertexEquiv ∘ Sum.inl))
      (Set.range (P.sseVertexEquiv ∘ Sum.inl)) :=
  ⟨lengthTwoPathOfEdges (P.sseEdgeEquiv (.inr e))
    (P.sseEdgeEquiv (.inl (P.graphVertexEquiv (.inr ⟨E₁.source e, P.part e⟩)))) rfl,
    rfl, ⟨E₁.source e, rfl⟩, ⟨E₁.range e, rfl⟩⟩

/-- Bijectivity of `P.sseThetaLeftToFun`. -/
lemma bijective_sseThetaLeftToFun : Function.Bijective P.sseThetaLeftToFun := by
  refine ⟨fun e₁ e₂ h ↦ ?_, fun p ↦ ?_⟩
  · have hp := congrArg Subtype.val h
    dsimp only [sseThetaLeftToFun] at hp
    have h1 := P.sseEdgeEquiv.injective (lengthTwoPathOfEdges_injective hp).1
    exact Sum.inr.inj h1
  · obtain ⟨η₂, η₁, hη, hp⟩ := exists_edges_of_length_eq_two p.2.1
    obtain ⟨w₂ | e, rfl⟩ := P.sseEdgeEquiv.surjective η₂
    · exfalso; obtain ⟨v, hv⟩ := p.2.2.2
      rw [hp, lengthTwoPathOfEdges_range] at hv
      change P.sseVertexEquiv (.inl v) = P.sseVertexEquiv (.inr w₂) at hv
      rw [P.sseVertexEquiv.injective.eq_iff] at hv
      cases hv
    · obtain ⟨v₂ | f, rfl⟩ := P.sseEdgeEquiv.surjective η₁
      · refine ⟨e, Subtype.ext ?_⟩
        change P.sseVertexEquiv (.inr (.inr ⟨E₁.source e, P.part e⟩)) =
          P.sseVertexEquiv (.inr v₂) at hη
        rw [P.sseVertexEquiv.injective.eq_iff] at hη
        have hv : v₂ = P.graphVertexEquiv (.inr ⟨E₁.source e, P.part e⟩) := Sum.inr.inj hη.symm
        subst hv
        exact hp.symm
      · exfalso
        change P.sseVertexEquiv (.inr _) = P.sseVertexEquiv (.inl _) at hη
        rw [P.sseVertexEquiv.injective.eq_iff] at hη
        cases hη

/-- The length-2 path bijection $\theta_1 : E_1^1 \simeq E_3^2(E_1^0, E_1^0)$ for an out-split. -/
noncomputable def sseThetaLeft :
    E₁.Edge ≃
      LengthTwoPath P.sseGraph
        (Set.range (P.sseVertexEquiv ∘ Sum.inl))
        (Set.range (P.sseVertexEquiv ∘ Sum.inl)) :=
  Equiv.ofBijective P.sseThetaLeftToFun P.bijective_sseThetaLeftToFun

/-- Forward map of $\theta_2 : E_2^1 \to E_3^2(E_2^0, E_2^0)$ for an out-split. -/
def sseThetaRightToFun :
    P.graph.Edge →
      LengthTwoPath P.sseGraph
        (Set.range (P.sseVertexEquiv ∘ Sum.inr))
        (Set.range (P.sseVertexEquiv ∘ Sum.inr))
  | .inl e => ⟨lengthTwoPathOfEdges
      (P.sseEdgeEquiv (.inl (P.graphVertexEquiv (.inl ⟨E₁.range e.1, e.2⟩))))
      (P.sseEdgeEquiv (.inr e.1)) rfl,
      rfl, ⟨P.graphVertexEquiv (.inr ⟨E₁.source e.1, P.part e.1⟩), rfl⟩,
      ⟨P.graphVertexEquiv (.inl ⟨E₁.range e.1, e.2⟩), rfl⟩⟩
  | .inr p => ⟨lengthTwoPathOfEdges
      (P.sseEdgeEquiv (.inl (P.graphVertexEquiv (.inr ⟨E₁.range p.1, p.2⟩))))
      (P.sseEdgeEquiv (.inr p.1)) rfl,
      rfl, ⟨P.graphVertexEquiv (.inr ⟨E₁.source p.1, P.part p.1⟩), rfl⟩,
      ⟨P.graphVertexEquiv (.inr ⟨E₁.range p.1, p.2⟩), rfl⟩⟩

/-- Bijectivity of `P.sseThetaRightToFun`. -/
lemma bijective_sseThetaRightToFun : Function.Bijective P.sseThetaRightToFun := by
  refine ⟨?_, fun p ↦ ?_⟩
  · rintro (e₁ | p₁) (e₂ | p₂) h
    · have hp := congrArg Subtype.val h
      dsimp only [sseThetaRightToFun] at hp
      have he : e₁.1 = e₂.1 :=
        Sum.inr.inj (P.sseEdgeEquiv.injective (lengthTwoPathOfEdges_injective hp).2)
      exact congrArg Sum.inl (Subtype.ext he)
    · have hp := congrArg Subtype.val h
      dsimp only [sseThetaRightToFun] at hp
      have hw := Sum.inl.inj (P.sseEdgeEquiv.injective (lengthTwoPathOfEdges_injective hp).1)
      cases hw
    · have hp := congrArg Subtype.val h
      dsimp only [sseThetaRightToFun] at hp
      have hw := Sum.inl.inj (P.sseEdgeEquiv.injective (lengthTwoPathOfEdges_injective hp).1)
      cases hw
    · have hp := congrArg Subtype.val h
      dsimp only [sseThetaRightToFun] at hp
      have hw := Sum.inl.inj (P.sseEdgeEquiv.injective (lengthTwoPathOfEdges_injective hp).1)
      have hp' : p₁.1 = p₂.1 :=
        Sum.inr.inj (P.sseEdgeEquiv.injective (lengthTwoPathOfEdges_injective hp).2)
      obtain ⟨_, hq⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj hw)
      exact congrArg Sum.inr (Sigma.ext hp' hq)
  · obtain ⟨η₂, η₁, hη, hp⟩ := exists_edges_of_length_eq_two p.2.1
    obtain ⟨w₂ | f, rfl⟩ := P.sseEdgeEquiv.surjective η₂
    · obtain ⟨u₂ | e, rfl⟩ := P.sseEdgeEquiv.surjective η₁
      · exfalso; obtain ⟨v, hv⟩ := p.2.2.1
        rw [hp, lengthTwoPathOfEdges_source] at hv
        change P.sseVertexEquiv (.inr v) = P.sseVertexEquiv (.inl _) at hv
        rw [P.sseVertexEquiv.injective.eq_iff] at hv
        cases hv
      · change P.sseVertexEquiv (.inl (P.baseVertex w₂)) =
          P.sseVertexEquiv (.inl (E₁.range e)) at hη
        rw [P.sseVertexEquiv.injective.eq_iff] at hη
        have hw : P.baseVertex w₂ = E₁.range e := Sum.inl.inj hη
        obtain ⟨⟨v, hv⟩ | ⟨v, i⟩, rfl⟩ := P.graphVertexEquiv.surjective w₂
        · have hve : v = E₁.range e := hw
          subst hve
          exact ⟨.inl ⟨e, hv⟩, Subtype.ext hp.symm⟩
        · have hqe : v = E₁.range e := hw
          subst hqe
          exact ⟨.inr ⟨e, i⟩, Subtype.ext hp.symm⟩
    · exfalso; obtain ⟨v, hv⟩ := p.2.2.2
      rw [hp, lengthTwoPathOfEdges_range] at hv
      change P.sseVertexEquiv (.inr v) = P.sseVertexEquiv (.inl (E₁.range f)) at hv
      rw [P.sseVertexEquiv.injective.eq_iff] at hv
      cases hv

/-- The length-2 path bijection $\theta_2 : E_2^1 \simeq E_3^2(E_2^0, E_2^0)$ for an out-split. -/
noncomputable def sseThetaRight :
    P.graph.Edge ≃
      LengthTwoPath P.sseGraph
        (Set.range (P.sseVertexEquiv ∘ Sum.inr))
        (Set.range (P.sseVertexEquiv ∘ Sum.inr)) :=
  Equiv.ofBijective P.sseThetaRightToFun P.bijective_sseThetaRightToFun

private lemma bip_sseGraph (e : P.sseGraph.Edge) :
    (P.sseGraph.source e ∈ Set.range (P.sseVertexEquiv ∘ Sum.inl) ∧
      P.sseGraph.range e ∈ Set.range (P.sseVertexEquiv ∘ Sum.inr)) ∨
    (P.sseGraph.source e ∈ Set.range (P.sseVertexEquiv ∘ Sum.inr) ∧
      P.sseGraph.range e ∈ Set.range (P.sseVertexEquiv ∘ Sum.inl)) := by
  obtain ⟨v₂ | e, rfl⟩ := P.sseEdgeEquiv.surjective e
  · exact Or.inl ⟨⟨P.baseVertex v₂, rfl⟩, ⟨v₂, rfl⟩⟩
  · exact Or.inr ⟨⟨.inr ⟨E₁.source e, P.part e⟩, rfl⟩, ⟨E₁.range e, rfl⟩⟩

private lemma isSource_sseGraph_unique (w : P.sseGraph.Vertex) (hw : P.sseGraph.IsSource w) :
    ∃ η : P.sseGraph.Edge,
      P.sseGraph.outEdges w = {η} ∧ P.sseGraph.inEdges (P.sseGraph.range η) = {η} := by
  obtain ⟨v | v₂, rfl⟩ := P.sseVertexEquiv.surjective w
  · have hv_src : E₁.IsSource v := by
      rw [isSource_iff]
      intro e he
      exact (isSource_iff.mp hw) (P.sseEdgeEquiv (.inr e))
        (congrArg P.sseVertexEquiv (congrArg Sum.inl he))
    by_cases hv_sink : E₁.IsSink v
    · let v₂ : P.graph.Vertex := .inl ⟨v, hv_sink⟩
      refine ⟨P.sseEdgeEquiv (.inl v₂), ?_, ?_⟩
      · ext η
        obtain ⟨u₂ | e, rfl⟩ := P.sseEdgeEquiv.surjective η
        · rw [mem_outEdges_iff, Set.mem_singleton_iff, P.sseEdgeEquiv.injective.eq_iff,
            Sum.inl.injEq]
          change P.sseVertexEquiv (.inl (P.baseVertex u₂)) = P.sseVertexEquiv (.inl v) ↔ u₂ = v₂
          rw [P.sseVertexEquiv.injective.eq_iff, Sum.inl.injEq]
          cases u₂ with
          | inl u =>
            dsimp only [v₂, baseVertex]
            exact ⟨fun huv ↦ congrArg Sum.inl (Subtype.ext huv),
              fun h ↦ congrArg Subtype.val (Sum.inl.inj h)⟩
          | inr q =>
            simp only [v₂, baseVertex, reduceCtorEq, iff_false]
            intro hqv
            have hns : ¬ E₁.IsSink q.1 := fun hs ↦
              Nat.ne_of_gt (Fin.pos q.2) ((P.numParts_eq_zero_iff q.1).mpr hs)
            exact hns (hqv ▸ hv_sink)
        · rw [mem_outEdges_iff, Set.mem_singleton_iff, P.sseEdgeEquiv.injective.eq_iff]
          change P.sseVertexEquiv (.inr _) = P.sseVertexEquiv (.inl v) ↔ Sum.inr e = Sum.inl v₂
          rw [P.sseVertexEquiv.injective.eq_iff]
          simp
      · ext η
        obtain ⟨u₂ | e, rfl⟩ := P.sseEdgeEquiv.surjective η
        · rw [mem_inEdges_iff, Set.mem_singleton_iff, P.sseEdgeEquiv.injective.eq_iff,
            Sum.inl.injEq]
          change P.sseVertexEquiv (.inr u₂) = P.sseVertexEquiv (.inr v₂) ↔ u₂ = v₂
          rw [P.sseVertexEquiv.injective.eq_iff, Sum.inr.injEq]
        · rw [mem_inEdges_iff, Set.mem_singleton_iff, P.sseEdgeEquiv.injective.eq_iff]
          change P.sseVertexEquiv (.inl _) = P.sseVertexEquiv (.inr v₂) ↔ Sum.inr e = Sum.inl v₂
          rw [P.sseVertexEquiv.injective.eq_iff]
          simp
    · have hnum1 : P.numParts v = 1 := P.numParts_eq_one_of_isSource v hv_src hv_sink
      let i₀ : Fin (P.numParts v) := ⟨0, by omega⟩
      let v₂ : P.graph.Vertex := .inr ⟨v, i₀⟩
      refine ⟨P.sseEdgeEquiv (.inl v₂), ?_, ?_⟩
      · ext η
        obtain ⟨u₂ | e, rfl⟩ := P.sseEdgeEquiv.surjective η
        · rw [mem_outEdges_iff, Set.mem_singleton_iff, P.sseEdgeEquiv.injective.eq_iff,
            Sum.inl.injEq]
          change P.sseVertexEquiv (.inl (P.baseVertex u₂)) = P.sseVertexEquiv (.inl v) ↔ u₂ = v₂
          rw [P.sseVertexEquiv.injective.eq_iff, Sum.inl.injEq]
          cases u₂ with
          | inl u =>
            simp only [v₂, baseVertex, reduceCtorEq, iff_false]
            intro huv
            exact hv_sink (huv ▸ u.2)
          | inr q =>
            dsimp only [v₂, baseVertex]
            refine ⟨fun hqv ↦ ?_, fun h ↦ congrArg Sigma.fst (Sum.inr.inj h)⟩
            subst hqv
            have hsub : Subsingleton (Fin (P.numParts q.1)) := hnum1 ▸ inferInstance
            exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (hsub.elim _ _)))
        · rw [mem_outEdges_iff, Set.mem_singleton_iff, P.sseEdgeEquiv.injective.eq_iff]
          change P.sseVertexEquiv (.inr _) = P.sseVertexEquiv (.inl v) ↔ Sum.inr e = Sum.inl v₂
          rw [P.sseVertexEquiv.injective.eq_iff]
          simp
      · ext η
        obtain ⟨u₂ | e, rfl⟩ := P.sseEdgeEquiv.surjective η
        · rw [mem_inEdges_iff, Set.mem_singleton_iff, P.sseEdgeEquiv.injective.eq_iff,
            Sum.inl.injEq]
          change P.sseVertexEquiv (.inr u₂) = P.sseVertexEquiv (.inr v₂) ↔ u₂ = v₂
          rw [P.sseVertexEquiv.injective.eq_iff, Sum.inr.injEq]
        · rw [mem_inEdges_iff, Set.mem_singleton_iff, P.sseEdgeEquiv.injective.eq_iff]
          change P.sseVertexEquiv (.inl _) = P.sseVertexEquiv (.inr v₂) ↔ Sum.inr e = Sum.inl v₂
          rw [P.sseVertexEquiv.injective.eq_iff]
          simp
  · exfalso
    exact (isSource_iff.mp hw) (P.sseEdgeEquiv (.inl v₂)) rfl

/-- **Lemma 5.2 (`\label{lem:out-split-sse}`, part 1)**: for any row-finite directed graph $E_1$
and proper out-split $P$, $E_1$ and `P.graph` are elementary strong shift equivalent via
`P.sseGraph`. -/
theorem isElementarySSEVia (hE₁ : E₁.IsRowFinite) (_hP : P.IsProper) :
    IsElementarySSEVia E₁ P.graph P.sseGraph :=
  ⟨hE₁, P.isRowFinite_graph hE₁, P.isRowFinite_sseGraph hE₁, P.sseVertexEquiv, P.bip_sseGraph,
    ⟨P.sseThetaLeft, fun _ ↦ by
      dsimp only [sseThetaLeft, Equiv.ofBijective_apply, sseThetaLeftToFun]; exact ⟨rfl, rfl⟩⟩,
    ⟨P.sseThetaRight, fun e₂ ↦ by
      cases e₂ <;>
        (dsimp only [sseThetaRight, Equiv.ofBijective_apply, sseThetaRightToFun]
         exact ⟨rfl, rfl⟩)⟩,
    P.isSource_sseGraph_unique⟩

/-- **Lemma 5.2 (`\label{lem:out-split-sse}`, part 2)**: for any edge function
$f : E_1^1 \to \mathbb{Z}$, there exist edge functions $g : E_2^1 \to \mathbb{Z}$ and
$h : E_3^1 \to \mathbb{Z}$ such that $\theta_1$ and $\theta_2$ are weight-preserving. -/
theorem exists_weightPreserving (f : E₁.Edge → ℤ) :
    ∃ (g : P.graph.Edge → ℤ) (h : P.sseGraph.Edge → ℤ),
      IsWeightPreserving (vEquiv := P.sseVertexEquiv) P.sseThetaLeft P.sseThetaRight f g h := by
  let φ : E₁.Edge ≃
      {η : P.sseGraph.Edge // P.sseGraph.source η ∈ Set.range (P.sseVertexEquiv ∘ Sum.inr) ∧
        P.sseGraph.range η ∈ Set.range (P.sseVertexEquiv ∘ Sum.inl)} :=
    { toFun := fun e ↦ ⟨.inr e, ⟨.inr ⟨E₁.source e, P.part e⟩, rfl⟩, ⟨E₁.range e, rfl⟩⟩
      invFun := fun η ↦ match hη : η.1 with
        | .inr e => e
        | .inl _ => by
          exfalso; obtain ⟨v, hv⟩ := η.2.1
          rw [hη] at hv
          dsimp only [sseVertexEquiv, Equiv.refl_apply] at hv
          cases hv
      left_inv := fun _ ↦ rfl
      right_inv := fun η ↦ by
        rcases η with ⟨v₂ | e, h1, h2⟩
        · exfalso; obtain ⟨v, hv⟩ := h1
          dsimp only [sseVertexEquiv, Equiv.refl_apply] at hv
          cases hv
        · rfl }
  refine exists_weightPreserving_of_bijection_second P.sseVertexEquiv
    P.sseThetaLeft P.sseThetaRight P.bip_sseGraph φ ?_ f
  intro e η₂ η₁ hη hp
  simp only [sseThetaLeft, Equiv.ofBijective_apply, sseThetaLeftToFun] at hp
  exact (lengthTwoPathOfEdges_injective hp).1

/-- **Corollary 5.3** (on `OutSplit`): for a row-finite graph $E_1$, proper out-split $P$, and
any edge function $f : E_1^1 \to \mathbb{Z}$, there exists $g : E_2^1 \to \mathbb{Z}$ such that
$(C^*(E_1), \gamma^{E_1, f}, \mathcal{D}(E_1))$ and
$(C^*(E_2), \gamma^{E_2, g}, \mathcal{D}(E_2))$ are Morita equivalent. -/
theorem areTripleMoritaEquivalent_weighted (hE₁ : E₁.IsRowFinite) (_hP : P.IsProper)
    (f : E₁.Edge → ℤ) :
    ∃ g : P.graph.Edge → ℤ,
      AreTripleMoritaEquivalent (E₁.weightedGaugeAction f) E₁.diagonal
        (P.graph.weightedGaugeAction g) P.graph.diagonal := by
  obtain ⟨g, h, hw⟩ := P.exists_weightPreserving f
  exact ⟨g, hw.areTripleMoritaEquivalent P.sseVertexEquiv P.sseThetaLeft P.sseThetaRight
    hE₁ (P.isRowFinite_graph hE₁) (P.isRowFinite_sseGraph hE₁) P.bip_sseGraph
    (fun _ ↦ by
      dsimp only [sseThetaLeft, Equiv.ofBijective_apply, sseThetaLeftToFun]; exact ⟨rfl, rfl⟩)
    (fun e₂ ↦ by
      cases e₂ <;>
        (dsimp only [sseThetaRight, Equiv.ofBijective_apply, sseThetaRightToFun]
         exact ⟨rfl, rfl⟩))
    P.isSource_sseGraph_unique⟩

end OutSplit

/-- **Corollary 5.3 (lines 623–627)**: let $E_1$ be a row-finite directed graph and let $E_2$ be
a proper out-split of $E_1$. For any edge function $f : E_1^1 \to \mathbb{Z}$, there exists an
edge function $g : E_2^1 \to \mathbb{Z}$ such that the triples
$(C^*(E_1), \gamma^{E_1, f}, \mathcal{D}(E_1))$ and
$(C^*(E_2), \gamma^{E_2, g}, \mathcal{D}(E_2))$ are Morita equivalent. -/
theorem triple_morita_equivalence_out_split {E₁ : DirectedGraph.{u}} (hE₁ : E₁.IsRowFinite)
    (P : OutSplit E₁) (hP : P.IsProper) (f : E₁.Edge → ℤ) :
    ∃ g : P.graph.Edge → ℤ,
      AreTripleMoritaEquivalent (E₁.weightedGaugeAction f) E₁.diagonal
        (P.graph.weightedGaugeAction g) P.graph.diagonal :=
  P.areTripleMoritaEquivalent_weighted hE₁ hP f

end OutSplitSSE

/-! ### 3. Examples 5.4 and 5.5 -/

section OutSplitExamples

/-- The 4-vertex weighted graph $E_1$ from Example 5.4 (`w=0, x=1, y=2, z=3`, with loop `0→0` of
weight `1` and edges `0→1` weight `2`, `1→2` weight `3`, `1→3` weight `4`). -/
abbrev example54E₁ : DirectedGraph.{0} where
  Vertex := Fin 4
  Edge := Fin 4
  source := ![0, 0, 1, 1]
  range := ![0, 1, 2, 3]

/-- The edge weight function $f : E_1^1 \to \mathbb{Z}$ in Example 5.4 (`[1, 2, 3, 4]`). -/
def example54Weight : example54E₁.Edge → ℤ := ![1, 2, 3, 4]

/-- The proper out-split of `example54E₁` splitting $s_1^{-1}(x)$ into `{x → y}` and `{x → z}`
while keeping sinks `y = 2` and `z = 3` unsplit (`m(y) = m(z) = 0`). -/
def example54OutSplit : OutSplit example54E₁ where
  numParts := ![1, 2, 0, 0]
  numParts_eq_zero_iff v := by
    fin_cases v <;> rw [isSink_iff] <;> decide
  numParts_eq_one_of_isSource v hv _ := by
    exfalso
    fin_cases v
    · exact (isSource_iff.mp hv ⟨0, by decide⟩) rfl
    · exact (isSource_iff.mp hv ⟨1, by decide⟩) rfl
    · exact (isSource_iff.mp hv ⟨2, by decide⟩) rfl
    · exact (isSource_iff.mp hv ⟨3, by decide⟩) rfl
  part
    | ⟨0, _⟩ => ⟨0, by simp⟩
    | ⟨1, _⟩ => ⟨0, by simp⟩
    | ⟨2, _⟩ => ⟨0, by simp⟩
    | ⟨3, _⟩ => ⟨1, by simp⟩
  part_surjective v i := by
    fin_cases v
    · fin_cases i; exact ⟨⟨0, by decide⟩, rfl, rfl⟩
    · fin_cases i
      · exact ⟨⟨2, by decide⟩, rfl, rfl⟩
      · exact ⟨⟨3, by decide⟩, rfl, rfl⟩
    · exact Fin.elim0 i
    · exact Fin.elim0 i

/-- **Example 5.4**: the induced weights $(g, h)$ constructed by Lemma 5.2 on `example54OutSplit`
assign $0$ to blue edges (`E₂₁¹`), `[1, 2, 3, 4]` to red edges (`E₁₂¹`), and `[1, 2, 2, 3, 4]` to
the 5 edges of $E_2$. -/
theorem example54_weights :
    ∃ (g : example54OutSplit.graph.Edge → ℤ) (h : example54OutSplit.sseGraph.Edge → ℤ),
      IsWeightPreserving (vEquiv := example54OutSplit.sseVertexEquiv)
        example54OutSplit.sseThetaLeft example54OutSplit.sseThetaRight
        example54Weight g h ∧
      (∀ v₂ : example54OutSplit.graph.Vertex, h (.inl v₂) = 0) ∧
      (∀ e : example54E₁.Edge, h (.inr e) = example54Weight e) := by
  let h : example54OutSplit.sseGraph.Edge → ℤ := Sum.elim (fun _ ↦ 0) example54Weight
  let g : example54OutSplit.graph.Edge → ℤ :=
    fun e₂ ↦ (example54OutSplit.sseThetaRight e₂).1.weight h
  refine ⟨g, h, ⟨fun e ↦ ?_, fun _ ↦ rfl⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  simp only [OutSplit.sseThetaLeft, Equiv.ofBijective_apply, OutSplit.sseThetaLeftToFun]
  dsimp only [h]
  exact (weight_lengthTwoPathOfEdges _ _ _ _).trans (add_zero _)

/-- The 1-vertex, 2-loop bouquet $E_1$ from Example 5.5. -/
abbrev example55E₁ : DirectedGraph.{0} where
  Vertex := Fin 1
  Edge := Fin 2
  source := ![0, 0]
  range := ![0, 0]

/-- The 2-vertex proper out-split of `example55E₁` splitting the two loops at `v = 0`. -/
def example55OutSplit : OutSplit example55E₁ where
  numParts := ![2]
  numParts_eq_zero_iff v := by
    fin_cases v
    rw [isSink_iff]
    decide
  numParts_eq_one_of_isSource v hv _ := by
    exfalso
    fin_cases v
    exact (isSource_iff.mp hv ⟨0, by decide⟩) rfl
  part
    | ⟨0, _⟩ => ⟨0, by simp⟩
    | ⟨1, _⟩ => ⟨1, by simp⟩
  part_surjective v i := by
    fin_cases v
    fin_cases i
    · exact ⟨0, rfl, rfl⟩
    · exact ⟨1, rfl, rfl⟩

/-- **Example 5.5**: for the edge weights $(1, 2, 3, 5)$ on the
4 edges of `example55OutSplit.graph`, there exist no edge weights $a, b, c, d \in \mathbb{Z}$ on
`example55OutSplit.sseGraph` making $\theta_2$ weight-preserving (`c + a = 1`, `c + b = 2`,
`d + a = 3`, `d + b = 5`), whereas replacing `5` by `4` admits a solution. -/
theorem example55_no_solution :
    (¬ ∃ a b c d : ℤ, c + a = 1 ∧ c + b = 2 ∧ d + a = 3 ∧ d + b = 5) ∧
      (∃ a b c d : ℤ, c + a = 1 ∧ c + b = 2 ∧ d + a = 3 ∧ d + b = 4) :=
  ⟨fun ⟨a, b, c, d, h1, h2, h3, h4⟩ ↦ by omega, ⟨1, 2, 0, 2, rfl, rfl, rfl, rfl⟩⟩

end OutSplitExamples

end Papers.arxiv_2212_05481
