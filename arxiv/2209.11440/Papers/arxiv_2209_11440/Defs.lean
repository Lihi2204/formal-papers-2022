module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rakshith B. R., B. J. Manjunatha, "Distance
   spectra of some double join of graphs and some new families of distance equienergetic
   graphs", arXiv:2209.11440, https://arxiv.org/abs/2209.11440. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
public import PaperLib.Combinatorics.WeightedSpectrum.MatrixEnergy
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.IncMatrix
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Core Graph Operations, Partitioned Block Matrices, and Distance Energy Definitions

This module formalizes the foundational definitions and notations of Rakshith B. R. and
B. J. Manjunatha, *"Distance spectra of some double join of graphs and some new families of
distance equienergetic graphs"* (`arXiv:2209.11440`, Sections 1, 2, and 4):

1. **Edge-vertex incidence matrix (`M(G)`)**: `edgeVertexIncMatrix` (`m × n`, indexed by
   `G.edgeSet × V`), bridged to `SimpleGraph.incMatrix`, with row-sum `2` and degree column-sums.
2. **Subdivision and `(H₁, H₂)`-merged subdivision graphs**: `subdivisionGraph` (`S(G)`),
   `triangleSubdivisionGraph` (`R(G)`), `lineSubdivisionGraph` (`Q(G)`), `totalGraph` (`T(G)`),
   and `mergedSubdivision` (`[S(G)]^{H₁}_{H₂}`), together with the four exact identities
   `[S(G)]^{\overline{K_m}}_{\overline{K_n}} = S(G)`, `[S(G)]^{\overline{K_m}}_G = R(G)`,
   `[S(G)]^{L(G)}_{\overline{K_n}} = Q(G)`, and `[S(G)]^{L(G)}_G = T(G)`.
3. **Double join operations (Definition 1.1)**: `doubleJoin` (`[S(G)]^{H₁}_{H₂} ∨ {G₁∘, G₂•}`)
   and Tian–He–Cui's classical `classicalDoubleJoin` (`G^F ∨ {G₁•, G₂∘}`).
4. **Distance spectrum, distance energy, and distance equienergetic graphs**:
   `distanceSpectrum`, `distanceEnergy` (`ℰ_D(G)`), and `IsDistanceEquienergetic`, built directly
   on `SimpleGraph.distanceMatrix` and `Matrix.IsHermitian.energy`.
5. **Partitioned block matrices and quotient polynomials (Section 1.1 & Definition 2.1)**:
   `onesVec`, `onesMatrix`, `stdBasisVec`, `firstCornerMatrix`, `IsConstRowSumSymm` (`𝒮_n(r)`),
   `rectDiag`, `partitionedMatrix` (`𝒫[A, B, C, D, M, s, k, l]`), `SharedSVDDecomposition`,
   `partitionedQuarticPoly` (`f(x)`), and `partitionedQuotientMatrix`.
6. **Cycle-partition graph families (Section 4)**: `IsCyclePartition` (`𝒫_n`), `cycleUnionGraph`,
   and `InCycleUnionFamily` (`C(𝒫_n)`).
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2209_11440

/-! ### 1. Edge-vertex incidence matrix `M(G)` -/

section IncidenceMatrix

variable {V R : Type*}

/-- The `m × n` **edge-vertex incidence matrix** `M(G)` of a simple graph `G`
(`Distance_spectra_of_some_double_join.tex:87`), whose `(e, v)`-entry is `1` if `v` is an endpoint
of edge `e ∈ E(G)` and `0` otherwise. -/
def edgeVertexIncMatrix (G : SimpleGraph V) (R : Type*) [Zero R] [One R] [DecidableEq V] :
    Matrix G.edgeSet V R :=
  Matrix.of fun e v ↦ if v ∈ (e : Sym2 V) then 1 else 0

/-- Entrywise unfolding of `edgeVertexIncMatrix`. -/
@[simp]
theorem edgeVertexIncMatrix_apply (G : SimpleGraph V) (R : Type*) [Zero R] [One R] [DecidableEq V]
    (e : G.edgeSet) (v : V) :
    edgeVertexIncMatrix G R e v = if v ∈ (e : Sym2 V) then 1 else 0 :=
  rfl

/-- Compatibility of `edgeVertexIncMatrix` with Mathlib's `SimpleGraph.incMatrix`:
the `(e, v)`-entry of `M(G)` equals the `(v, e.1)`-entry of `G.incMatrix R`. -/
theorem edgeVertexIncMatrix_eq_incMatrix (G : SimpleGraph V) (R : Type*) [Zero R] [One R]
    [DecidableEq V] [DecidableRel G.Adj] (e : G.edgeSet) (v : V) :
    edgeVertexIncMatrix G R e v = G.incMatrix R v (e : Sym2 V) := by
  rw [edgeVertexIncMatrix_apply, G.incMatrix_apply']
  have hmem : ((e : Sym2 V) ∈ G.incidenceSet v) ↔ v ∈ (e : Sym2 V) :=
    and_iff_right e.property
  simp only [hmem]

end IncidenceMatrix

/-! ### 2. Subdivision, `Q(G)`, `R(G)`, `T(G)`, and `(H₁, H₂)`-merged subdivision graphs -/

section MergedSubdivision

variable {V : Type*}

/-- Adjacency relation of the `(H₁, H₂)`-merged subdivision graph `[S(G)]^{H₁}_{H₂}`. -/
def mergedSubdivisionAdj (G : SimpleGraph V) (H₁ : SimpleGraph G.edgeSet) (H₂ : SimpleGraph V) :
    (G.edgeSet ⊕ V) → (G.edgeSet ⊕ V) → Prop
  | Sum.inl e₁, Sum.inl e₂ => H₁.Adj e₁ e₂
  | Sum.inl e, Sum.inr v => v ∈ (e : Sym2 V)
  | Sum.inr v, Sum.inl e => v ∈ (e : Sym2 V)
  | Sum.inr v₁, Sum.inr v₂ => H₂.Adj v₁ v₂

/-- The **`(H₁, H₂)`-merged subdivision graph** `[S(G)]^{H₁}_{H₂}` of `G`
(`Distance_spectra_of_some_double_join.tex:89`), on vertex set `G.edgeSet ⊕ V` (new edge-vertices
`Sum.inl e` and original vertices `Sum.inr v`), obtained from the subdivision graph `S(G)` by
adding edges of `H₁` on `G.edgeSet` and edges of `H₂` on `V`. -/
def mergedSubdivision (G : SimpleGraph V) (H₁ : SimpleGraph G.edgeSet) (H₂ : SimpleGraph V) :
    SimpleGraph (G.edgeSet ⊕ V) where
  Adj := mergedSubdivisionAdj G H₁ H₂
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact H₁.adj_symm h
    · exact h
    · exact h
    · exact H₂.adj_symm h⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl e => exact H₁.loopless.irrefl e h
    | inr v => exact H₂.loopless.irrefl v h⟩

/-- Decidable adjacency for `mergedSubdivision`. -/
scoped instance instDecidableRelMergedSubdivisionAdj (G : SimpleGraph V)
    (H₁ : SimpleGraph G.edgeSet) (H₂ : SimpleGraph V) [DecidableEq V]
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] :
    DecidableRel (mergedSubdivision G H₁ H₂).Adj := fun x y ↦ by
  cases x with
  | inl e₁ =>
    cases y with
    | inl e₂ => exact inferInstanceAs (Decidable (H₁.Adj e₁ e₂))
    | inr v => exact inferInstanceAs (Decidable (v ∈ (e₁ : Sym2 V)))
  | inr v₁ =>
    cases y with
    | inl e => exact inferInstanceAs (Decidable (v₁ ∈ (e : Sym2 V)))
    | inr v₂ => exact inferInstanceAs (Decidable (H₂.Adj v₁ v₂))

@[simp]
theorem mergedSubdivision_adj_inl_inl (G : SimpleGraph V) (H₁ : SimpleGraph G.edgeSet)
    (H₂ : SimpleGraph V) (e₁ e₂ : G.edgeSet) :
    (mergedSubdivision G H₁ H₂).Adj (Sum.inl e₁) (Sum.inl e₂) ↔ H₁.Adj e₁ e₂ :=
  Iff.rfl

@[simp]
theorem mergedSubdivision_adj_inl_inr (G : SimpleGraph V) (H₁ : SimpleGraph G.edgeSet)
    (H₂ : SimpleGraph V) (e : G.edgeSet) (v : V) :
    (mergedSubdivision G H₁ H₂).Adj (Sum.inl e) (Sum.inr v) ↔ v ∈ (e : Sym2 V) :=
  Iff.rfl

@[simp]
theorem mergedSubdivision_adj_inr_inl (G : SimpleGraph V) (H₁ : SimpleGraph G.edgeSet)
    (H₂ : SimpleGraph V) (v : V) (e : G.edgeSet) :
    (mergedSubdivision G H₁ H₂).Adj (Sum.inr v) (Sum.inl e) ↔ v ∈ (e : Sym2 V) :=
  Iff.rfl

@[simp]
theorem mergedSubdivision_adj_inr_inr (G : SimpleGraph V) (H₁ : SimpleGraph G.edgeSet)
    (H₂ : SimpleGraph V) (v₁ v₂ : V) :
    (mergedSubdivision G H₁ H₂).Adj (Sum.inr v₁) (Sum.inr v₂) ↔ H₂.Adj v₁ v₂ :=
  Iff.rfl

/-- The **subdivision graph** `S(G)` of `G` (`Distance_spectra_of_some_double_join.tex:89`),
obtained by inserting a new vertex for each edge `e ∈ E(G)` adjacent solely to the endpoints of
`e`. -/
def subdivisionGraph (G : SimpleGraph V) : SimpleGraph (G.edgeSet ⊕ V) where
  Adj x y :=
    match x, y with
    | Sum.inl _, Sum.inl _ => False
    | Sum.inl e, Sum.inr v => v ∈ (e : Sym2 V)
    | Sum.inr v, Sum.inl e => v ∈ (e : Sym2 V)
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

/-- The graph `R(G)` (`Distance_spectra_of_some_double_join.tex:89`), obtained by adjoining a new
vertex for every edge `e ∈ E(G)` joined to the endpoints of `e` while retaining the edges of `G`. -/
def triangleSubdivisionGraph (G : SimpleGraph V) : SimpleGraph (G.edgeSet ⊕ V) where
  Adj x y :=
    match x, y with
    | Sum.inl _, Sum.inl _ => False
    | Sum.inl e, Sum.inr v => v ∈ (e : Sym2 V)
    | Sum.inr v, Sum.inl e => v ∈ (e : Sym2 V)
    | Sum.inr v₁, Sum.inr v₂ => G.Adj v₁ v₂
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact h
    · exact h
    · exact h
    · exact G.adj_symm h⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl _ => exact h
    | inr v => exact G.loopless.irrefl v h⟩

/-- The graph `Q(G)` (`Distance_spectra_of_some_double_join.tex:89`), obtained from `S(G)` by
adding an edge between two new edge-vertices whenever the corresponding edges of `G` share an
endpoint. -/
def lineSubdivisionGraph (G : SimpleGraph V) : SimpleGraph (G.edgeSet ⊕ V) where
  Adj x y :=
    match x, y with
    | Sum.inl e₁, Sum.inl e₂ => G.lineGraph.Adj e₁ e₂
    | Sum.inl e, Sum.inr v => v ∈ (e : Sym2 V)
    | Sum.inr v, Sum.inl e => v ∈ (e : Sym2 V)
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact G.lineGraph.adj_symm h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl e => exact G.lineGraph.loopless.irrefl e h
    | inr _ => exact h⟩

/-- The **total graph** `T(G)` (`Distance_spectra_of_some_double_join.tex:89`), obtained from
`R(G)` by adding an edge between two new edge-vertices whenever the corresponding edges of `G`
share an endpoint. -/
def totalGraph (G : SimpleGraph V) : SimpleGraph (G.edgeSet ⊕ V) where
  Adj x y :=
    match x, y with
    | Sum.inl e₁, Sum.inl e₂ => G.lineGraph.Adj e₁ e₂
    | Sum.inl e, Sum.inr v => v ∈ (e : Sym2 V)
    | Sum.inr v, Sum.inl e => v ∈ (e : Sym2 V)
    | Sum.inr v₁, Sum.inr v₂ => G.Adj v₁ v₂
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact G.lineGraph.adj_symm h
    · exact h
    · exact h
    · exact G.adj_symm h⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl e => exact G.lineGraph.loopless.irrefl e h
    | inr v => exact G.loopless.irrefl v h⟩

/-- `[S(G)]^{\overline{K_m}}_{\overline{K_n}} = S(G)`
(`Distance_spectra_of_some_double_join.tex:89`). -/
@[simp]
theorem mergedSubdivision_bot_bot (G : SimpleGraph V) :
    mergedSubdivision G ⊥ ⊥ = subdivisionGraph G := by
  ext x y
  cases x <;> cases y <;> rfl

/-- `[S(G)]^{\overline{K_m}}_G = R(G)` (`Distance_spectra_of_some_double_join.tex:89`). -/
@[simp]
theorem mergedSubdivision_bot_self (G : SimpleGraph V) :
    mergedSubdivision G ⊥ G = triangleSubdivisionGraph G := by
  ext x y
  cases x <;> cases y <;> rfl

/-- `[S(G)]^{L(G)}_{\overline{K_n}} = Q(G)` (`Distance_spectra_of_some_double_join.tex:89`). -/
@[simp]
theorem mergedSubdivision_lineGraph_bot (G : SimpleGraph V) :
    mergedSubdivision G G.lineGraph ⊥ = lineSubdivisionGraph G := by
  ext x y
  cases x <;> cases y <;> rfl

/-- `[S(G)]^{L(G)}_G = T(G)` (`Distance_spectra_of_some_double_join.tex:89`). -/
@[simp]
theorem mergedSubdivision_lineGraph_self (G : SimpleGraph V) :
    mergedSubdivision G G.lineGraph G = totalGraph G := by
  ext x y
  cases x <;> cases y <;> rfl

end MergedSubdivision

/-! ### 3. Double join of merged subdivision graphs (Definition 1.1) -/

section DoubleJoin

variable {V V₁ V₂ : Type*}

/-- Adjacency relation for `doubleJoin G H₁ H₂ G₁ G₂`. -/
def doubleJoinAdj (G : SimpleGraph V) (H₁ : SimpleGraph G.edgeSet) (H₂ : SimpleGraph V)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    ((G.edgeSet ⊕ V) ⊕ (V₁ ⊕ V₂)) → ((G.edgeSet ⊕ V) ⊕ (V₁ ⊕ V₂)) → Prop
  | Sum.inl a, Sum.inl b => (mergedSubdivision G H₁ H₂).Adj a b
  | Sum.inl (Sum.inl _), Sum.inr (Sum.inl _) => True
  | Sum.inl (Sum.inl _), Sum.inr (Sum.inr _) => False
  | Sum.inl (Sum.inr _), Sum.inr (Sum.inl _) => False
  | Sum.inl (Sum.inr _), Sum.inr (Sum.inr _) => True
  | Sum.inr (Sum.inl _), Sum.inl (Sum.inl _) => True
  | Sum.inr (Sum.inl _), Sum.inl (Sum.inr _) => False
  | Sum.inr (Sum.inr _), Sum.inl (Sum.inl _) => False
  | Sum.inr (Sum.inr _), Sum.inl (Sum.inr _) => True
  | Sum.inr (Sum.inl u₁), Sum.inr (Sum.inl w₁) => G₁.Adj u₁ w₁
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => False
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => False
  | Sum.inr (Sum.inr u₂), Sum.inr (Sum.inr w₂) => G₂.Adj u₂ w₂

/-- **Definition 1.1** (`Distance_spectra_of_some_double_join.tex:91-94`): The **double join**
`[S(G)]^{H₁}_{H₂} ∨ {G₁∘, G₂•}` of the `(H₁, H₂)`-merged subdivision graph `[S(G)]^{H₁}_{H₂}`
with `G₁` and `G₂`, obtained by taking disjoint copies of `[S(G)]^{H₁}_{H₂}`, `G₁`, and `G₂`,
joining every vertex of `G` (`Sum.inl (Sum.inr v)`) with all vertices of `G₂`
(`Sum.inr (Sum.inr u₂)`), and joining every new edge-vertex (`Sum.inl (Sum.inl e)`) with all
vertices of `G₁` (`Sum.inr (Sum.inl u₁)`). -/
def doubleJoin (G : SimpleGraph V) (H₁ : SimpleGraph G.edgeSet) (H₂ : SimpleGraph V)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    SimpleGraph ((G.edgeSet ⊕ V) ⊕ (V₁ ⊕ V₂)) where
  Adj := doubleJoinAdj G H₁ H₂ G₁ G₂
  symm := ⟨fun x y h ↦ by
    rcases x with (e | v) | (u₁ | u₂) <;> rcases y with (f | w) | (w₁ | w₂)
    · exact H₁.adj_symm h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact H₂.adj_symm h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact G₁.adj_symm h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact G₂.adj_symm h⟩
  loopless := ⟨fun x h ↦ by
    rcases x with (e | v) | (u₁ | u₂)
    · exact H₁.loopless.irrefl e h
    · exact H₂.loopless.irrefl v h
    · exact G₁.loopless.irrefl u₁ h
    · exact G₂.loopless.irrefl u₂ h⟩

/-- Decidable adjacency for `doubleJoin`. -/
scoped instance instDecidableRelDoubleJoinAdj (G : SimpleGraph V) (H₁ : SimpleGraph G.edgeSet)
    (H₂ : SimpleGraph V) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableEq V]
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    DecidableRel (doubleJoin G H₁ H₂ G₁ G₂).Adj := fun x y ↦ by
  rcases x with a | (u₁ | u₂)
  · rcases y with b | (w₁ | w₂)
    · exact inferInstanceAs (Decidable ((mergedSubdivision G H₁ H₂).Adj a b))
    · cases a with
      | inl _ => exact isTrue trivial
      | inr _ => exact isFalse not_false
    · cases a with
      | inl _ => exact isFalse not_false
      | inr _ => exact isTrue trivial
  · rcases y with (f | w) | (w₁ | w₂)
    · exact isTrue trivial
    · exact isFalse not_false
    · exact inferInstanceAs (Decidable (G₁.Adj u₁ w₁))
    · exact isFalse not_false
  · rcases y with (f | w) | (w₁ | w₂)
    · exact isFalse not_false
    · exact isTrue trivial
    · exact isFalse not_false
    · exact inferInstanceAs (Decidable (G₂.Adj u₂ w₂))

@[simp]
theorem doubleJoin_adj_inl_inl (G : SimpleGraph V) (H₁ : SimpleGraph G.edgeSet) (H₂ : SimpleGraph V)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (a b : G.edgeSet ⊕ V) :
    (doubleJoin G H₁ H₂ G₁ G₂).Adj (Sum.inl a) (Sum.inl b) ↔
      (mergedSubdivision G H₁ H₂).Adj a b :=
  Iff.rfl

@[simp]
theorem doubleJoin_adj_edge_g1 (G : SimpleGraph V) (H₁ : SimpleGraph G.edgeSet) (H₂ : SimpleGraph V)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (e : G.edgeSet) (u₁ : V₁) :
    (doubleJoin G H₁ H₂ G₁ G₂).Adj (Sum.inl (Sum.inl e)) (Sum.inr (Sum.inl u₁)) :=
  trivial

@[simp]
theorem doubleJoin_adj_g1_edge (G : SimpleGraph V) (H₁ : SimpleGraph G.edgeSet) (H₂ : SimpleGraph V)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u₁ : V₁) (e : G.edgeSet) :
    (doubleJoin G H₁ H₂ G₁ G₂).Adj (Sum.inr (Sum.inl u₁)) (Sum.inl (Sum.inl e)) :=
  trivial

@[simp]
theorem doubleJoin_not_adj_edge_g2 (G : SimpleGraph V) (H₁ : SimpleGraph G.edgeSet)
    (H₂ : SimpleGraph V) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (e : G.edgeSet) (u₂ : V₂) :
    ¬(doubleJoin G H₁ H₂ G₁ G₂).Adj (Sum.inl (Sum.inl e)) (Sum.inr (Sum.inr u₂)) :=
  not_false

@[simp]
theorem doubleJoin_not_adj_g2_edge (G : SimpleGraph V) (H₁ : SimpleGraph G.edgeSet)
    (H₂ : SimpleGraph V) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u₂ : V₂) (e : G.edgeSet) :
    ¬(doubleJoin G H₁ H₂ G₁ G₂).Adj (Sum.inr (Sum.inr u₂)) (Sum.inl (Sum.inl e)) :=
  not_false

@[simp]
theorem doubleJoin_not_adj_vert_g1 (G : SimpleGraph V) (H₁ : SimpleGraph G.edgeSet)
    (H₂ : SimpleGraph V) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v : V) (u₁ : V₁) :
    ¬(doubleJoin G H₁ H₂ G₁ G₂).Adj (Sum.inl (Sum.inr v)) (Sum.inr (Sum.inl u₁)) :=
  not_false

@[simp]
theorem doubleJoin_not_adj_g1_vert (G : SimpleGraph V) (H₁ : SimpleGraph G.edgeSet)
    (H₂ : SimpleGraph V) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u₁ : V₁) (v : V) :
    ¬(doubleJoin G H₁ H₂ G₁ G₂).Adj (Sum.inr (Sum.inl u₁)) (Sum.inl (Sum.inr v)) :=
  not_false

@[simp]
theorem doubleJoin_adj_vert_g2 (G : SimpleGraph V) (H₁ : SimpleGraph G.edgeSet) (H₂ : SimpleGraph V)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v : V) (u₂ : V₂) :
    (doubleJoin G H₁ H₂ G₁ G₂).Adj (Sum.inl (Sum.inr v)) (Sum.inr (Sum.inr u₂)) :=
  trivial

@[simp]
theorem doubleJoin_adj_g2_vert (G : SimpleGraph V) (H₁ : SimpleGraph G.edgeSet) (H₂ : SimpleGraph V)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u₂ : V₂) (v : V) :
    (doubleJoin G H₁ H₂ G₁ G₂).Adj (Sum.inr (Sum.inr u₂)) (Sum.inl (Sum.inr v)) :=
  trivial

@[simp]
theorem doubleJoin_adj_g1_g1 (G : SimpleGraph V) (H₁ : SimpleGraph G.edgeSet) (H₂ : SimpleGraph V)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u₁ w₁ : V₁) :
    (doubleJoin G H₁ H₂ G₁ G₂).Adj (Sum.inr (Sum.inl u₁)) (Sum.inr (Sum.inl w₁)) ↔ G₁.Adj u₁ w₁ :=
  Iff.rfl

@[simp]
theorem doubleJoin_not_adj_g1_g2 (G : SimpleGraph V) (H₁ : SimpleGraph G.edgeSet)
    (H₂ : SimpleGraph V) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u₁ : V₁) (u₂ : V₂) :
    ¬(doubleJoin G H₁ H₂ G₁ G₂).Adj (Sum.inr (Sum.inl u₁)) (Sum.inr (Sum.inr u₂)) :=
  not_false

@[simp]
theorem doubleJoin_not_adj_g2_g1 (G : SimpleGraph V) (H₁ : SimpleGraph G.edgeSet)
    (H₂ : SimpleGraph V) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u₂ : V₂) (u₁ : V₁) :
    ¬(doubleJoin G H₁ H₂ G₁ G₂).Adj (Sum.inr (Sum.inr u₂)) (Sum.inr (Sum.inl u₁)) :=
  not_false

@[simp]
theorem doubleJoin_adj_g2_g2 (G : SimpleGraph V) (H₁ : SimpleGraph G.edgeSet) (H₂ : SimpleGraph V)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u₂ w₂ : V₂) :
    (doubleJoin G H₁ H₂ G₁ G₂).Adj (Sum.inr (Sum.inr u₂)) (Sum.inr (Sum.inr w₂)) ↔ G₂.Adj u₂ w₂ :=
  Iff.rfl

/-- Enumeration of the four classical unary subdivision-type operators `F ∈ {S, R, Q, T}`
(`Distance_spectra_of_some_double_join.tex:89`). -/
inductive SubdivisionOperator : Type
  | S
  | R
  | Q
  | T
  deriving DecidableEq, Repr

/-- Action of `F ∈ {S, R, Q, T}` on a simple graph `G`. -/
def SubdivisionOperator.apply (F : SubdivisionOperator) (G : SimpleGraph V) :
    SimpleGraph (G.edgeSet ⊕ V) :=
  match F with
  | .S => subdivisionGraph G
  | .R => triangleSubdivisionGraph G
  | .Q => lineSubdivisionGraph G
  | .T => totalGraph G

/-- Tian–He–Cui's classical double join `G^F ∨ {G₁•, G₂∘}`
(`Distance_spectra_of_some_double_join.tex:89-90`), joining every original vertex of `G` in `F(G)`
with `G₁` and every new edge-vertex of `F(G)` with `G₂`. -/
def classicalDoubleJoin (F : SubdivisionOperator) (G : SimpleGraph V)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    SimpleGraph ((G.edgeSet ⊕ V) ⊕ (V₂ ⊕ V₁)) where
  Adj x y :=
    match x, y with
    | Sum.inl a, Sum.inl b => (F.apply G).Adj a b
    | Sum.inl (Sum.inl _), Sum.inr (Sum.inl _) => True
    | Sum.inl (Sum.inl _), Sum.inr (Sum.inr _) => False
    | Sum.inl (Sum.inr _), Sum.inr (Sum.inl _) => False
    | Sum.inl (Sum.inr _), Sum.inr (Sum.inr _) => True
    | Sum.inr (Sum.inl _), Sum.inl (Sum.inl _) => True
    | Sum.inr (Sum.inl _), Sum.inl (Sum.inr _) => False
    | Sum.inr (Sum.inr _), Sum.inl (Sum.inl _) => False
    | Sum.inr (Sum.inr _), Sum.inl (Sum.inr _) => True
    | Sum.inr (Sum.inl u₂), Sum.inr (Sum.inl w₂) => G₂.Adj u₂ w₂
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => False
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => False
    | Sum.inr (Sum.inr u₁), Sum.inr (Sum.inr w₁) => G₁.Adj u₁ w₁
  symm := ⟨fun x y h ↦ by
    rcases x with (e | v) | (u₂ | u₁) <;> rcases y with (f | w) | (w₂ | w₁)
    · exact (F.apply G).adj_symm h
    · exact (F.apply G).adj_symm h
    · exact h
    · exact h
    · exact (F.apply G).adj_symm h
    · exact (F.apply G).adj_symm h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact G₂.adj_symm h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact G₁.adj_symm h⟩
  loopless := ⟨fun x h ↦ by
    rcases x with a | (u₂ | u₁)
    · exact (F.apply G).loopless.irrefl a h
    · exact G₂.loopless.irrefl u₂ h
    · exact G₁.loopless.irrefl u₁ h⟩

/-- Every classical double join `G^F ∨ {G₁•, G₂∘}` (`F ∈ {S, R, Q, T}`) is a special case of
`[S(G)]^{H₁}_{H₂} ∨ {G₂∘, G₁•}` (`Distance_spectra_of_some_double_join.tex:100`). -/
theorem classicalDoubleJoin_eq_doubleJoin (F : SubdivisionOperator) (G : SimpleGraph V)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    ∃ (H₁ : SimpleGraph G.edgeSet) (H₂ : SimpleGraph V),
      classicalDoubleJoin F G G₁ G₂ = doubleJoin G H₁ H₂ G₂ G₁ := by
  cases F with
  | S =>
    refine ⟨⊥, ⊥, ?_⟩
    ext x y
    rcases x with (e | v) | (u₂ | u₁) <;> rcases y with (f | w) | (w₂ | w₁) <;> rfl
  | R =>
    refine ⟨⊥, G, ?_⟩
    ext x y
    rcases x with (e | v) | (u₂ | u₁) <;> rcases y with (f | w) | (w₂ | w₁) <;> rfl
  | Q =>
    refine ⟨G.lineGraph, ⊥, ?_⟩
    ext x y
    rcases x with (e | v) | (u₂ | u₁) <;> rcases y with (f | w) | (w₂ | w₁) <;> rfl
  | T =>
    refine ⟨G.lineGraph, G, ?_⟩
    ext x y
    rcases x with (e | v) | (u₂ | u₁) <;> rcases y with (f | w) | (w₂ | w₁) <;> rfl

end DoubleJoin

/-! ### 4. Distance spectrum, distance energy, and distance equienergetic graphs -/

section DistanceEnergy

variable {W W₁ W₂ : Type*} [Fintype W] [DecidableEq W] [Fintype W₁] [DecidableEq W₁]
  [Fintype W₂] [DecidableEq W₂]

/-- The **distance spectrum** of a finite simple graph `G`
(`Distance_spectra_of_some_double_join.tex:87`), represented as the multiset of real eigenvalues
(roots with multiplicity of the characteristic polynomial) of `G.distanceMatrix ℝ`. -/
noncomputable def distanceSpectrum (G : SimpleGraph W) : Multiset ℝ :=
  (G.distanceMatrix ℝ).charpoly.roots

/-- Definitional unfolding of `distanceSpectrum`. -/
@[simp]
theorem distanceSpectrum_def (G : SimpleGraph W) :
    distanceSpectrum G = (G.distanceMatrix ℝ).charpoly.roots :=
  rfl

/-- The **distance energy** `ℰ_D(G)` of a finite simple graph `G`
(`Distance_spectra_of_some_double_join.tex:101`), defined as the sum of absolute values of all
eigenvalues of `G.distanceMatrix ℝ`. -/
noncomputable def distanceEnergy (G : SimpleGraph W) : ℝ :=
  (G.isHermitian_distanceMatrix ℝ).energy

/-- The distance energy `ℰ_D(G)` coincides with `charpolyEnergy` of `G.distanceMatrix ℝ` (the sum
of `|λ|` over `λ ∈ distanceSpectrum G`). -/
theorem distanceEnergy_eq_charpolyEnergy (G : SimpleGraph W) :
    distanceEnergy G = (G.distanceMatrix ℝ).charpolyEnergy :=
  (G.isHermitian_distanceMatrix ℝ).energy_eq_charpolyEnergy

/-- Expressing `distanceEnergy G` directly as `(distanceSpectrum G).map abs |>.sum`. -/
theorem distanceEnergy_eq_sum_abs_distanceSpectrum (G : SimpleGraph W) :
    distanceEnergy G = ((distanceSpectrum G).map abs).sum := by
  rw [distanceEnergy_eq_charpolyEnergy, Matrix.charpolyEnergy_def, distanceSpectrum_def]

/-- Two finite simple graphs `G₁` and `G₂` are **distance equienergetic**
(`Distance_spectra_of_some_double_join.tex:101`) if they have the same order and equal distance
energies. -/
def IsDistanceEquienergetic (G₁ : SimpleGraph W₁) (G₂ : SimpleGraph W₂) : Prop :=
  Fintype.card W₁ = Fintype.card W₂ ∧ distanceEnergy G₁ = distanceEnergy G₂

@[simp]
theorem isDistanceEquienergetic_iff (G₁ : SimpleGraph W₁) (G₂ : SimpleGraph W₂) :
    IsDistanceEquienergetic G₁ G₂ ↔
      Fintype.card W₁ = Fintype.card W₂ ∧ distanceEnergy G₁ = distanceEnergy G₂ :=
  Iff.rfl

/-- Graph isomorphisms preserve `distanceSpectrum`. -/
theorem Iso.distanceSpectrum_eq {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (e : G₁ ≃g G₂) :
    distanceSpectrum G₁ = distanceSpectrum G₂ := by
  rw [distanceSpectrum_def, distanceSpectrum_def, ← e.reindex_distanceMatrix ℝ,
    Matrix.charpoly_reindex]

/-- Graph isomorphisms preserve `distanceEnergy`. -/
theorem Iso.distanceEnergy_eq {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (e : G₁ ≃g G₂) :
    distanceEnergy G₁ = distanceEnergy G₂ := by
  rw [distanceEnergy_eq_sum_abs_distanceSpectrum, distanceEnergy_eq_sum_abs_distanceSpectrum,
    Iso.distanceSpectrum_eq e]

end DistanceEnergy

/-! ### 5. Matrix notations and partitioned block matrix `𝒫[A, B, C, D, M, s, k, l]` -/

section PartitionedMatrixDefs

/-- The all-ones vector `𝟏_ι` (`Distance_spectra_of_some_double_join.tex:108`). -/
def onesVec (ι : Type*) : ι → ℝ :=
  fun _ ↦ 1

@[simp]
theorem onesVec_apply (ι : Type*) (i : ι) : onesVec ι i = 1 :=
  rfl

/-- Explicit function unfolding of `onesVec`. -/
theorem onesVec_def (ι : Type*) : onesVec ι = fun _ ↦ 1 :=
  rfl

/-- The all-ones `ι × κ` matrix `J_{ι × κ}` (`Distance_spectra_of_some_double_join.tex:108`). -/
def onesMatrix (ι κ : Type*) : Matrix ι κ ℝ :=
  Matrix.of fun _ _ ↦ 1

@[simp]
theorem onesMatrix_apply (ι κ : Type*) (i : ι) (j : κ) : onesMatrix ι κ i j = 1 :=
  rfl

/-- The `i`-th standard basis vector `e_{i, n}` of `ℝ^n`
(`Distance_spectra_of_some_double_join.tex:108`). -/
def stdBasisVec (n : ℕ) (i : Fin n) : Fin n → ℝ :=
  Pi.single i 1

@[simp]
theorem stdBasisVec_apply (n : ℕ) (i j : Fin n) :
    stdBasisVec n i j = if j = i then 1 else 0 :=
  Pi.single_apply i (1 : ℝ) j

/-- The `m × n` matrix `J'_{m × n} = e_{1, m} e_{1, n}^T` whose `(0, 0)`-entry is `1` and all
other entries are `0` (`Distance_spectra_of_some_double_join.tex:108`). -/
def firstCornerMatrix (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 else 0

@[simp]
theorem firstCornerMatrix_apply (m n : ℕ) (i : Fin m) (j : Fin n) :
    firstCornerMatrix m n i j = if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 else 0 :=
  rfl

/-- Expressing `firstCornerMatrix m n` as the outer product `e_{0, m} e_{0, n}^T` when
`0 < m` and `0 < n`. -/
theorem firstCornerMatrix_eq_vecMulVec {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    firstCornerMatrix m n = Matrix.vecMulVec (stdBasisVec m ⟨0, hm⟩) (stdBasisVec n ⟨0, hn⟩) := by
  ext i j
  simp only [firstCornerMatrix_apply, Matrix.vecMulVec_apply, stdBasisVec_apply, Fin.ext_iff]
  by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0 <;> simp [hi, hj]

/-- Membership in `𝒮_ι(r)` (`Distance_spectra_of_some_double_join.tex:108`): real symmetric
matrices over `ι` whose every row sum equals the constant `r`. -/
def IsConstRowSumSymm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (r : ℝ) : Prop :=
  A.IsSymm ∧ A *ᵥ onesVec ι = r • onesVec ι

@[simp]
theorem isConstRowSumSymm_iff {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (r : ℝ) :
    IsConstRowSumSymm A r ↔ A.IsSymm ∧ A *ᵥ onesVec ι = r • onesVec ι :=
  Iff.rfl

/-- The `m × n` rectangular diagonal matrix `M'_{m × n}` with diagonal entries `σ j` at `(j, j)`
for `j : Fin n` (`Distance_spectra_of_some_double_join.tex:121`). -/
def rectDiag (m n : ℕ) (σ : Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then σ j else 0

@[simp]
theorem rectDiag_apply (m n : ℕ) (σ : Fin n → ℝ) (i : Fin m) (j : Fin n) :
    rectDiag m n σ i j = if (i : ℕ) = (j : ℕ) then σ j else 0 :=
  rfl

/-- **Definition 2.1** (`Distance_spectra_of_some_double_join.tex:112-118`): The `4 × 4`
block-partitioned matrix `𝒫[A, B, C, D, M, s, k, l]` of total order `(m + n) + (p + q)`. -/
def partitionedMatrix {m n p q : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin p) ℝ) (D : Matrix (Fin q) (Fin q) ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) (s k l : ℝ) :
    Matrix ((Fin m ⊕ Fin n) ⊕ (Fin p ⊕ Fin q)) ((Fin m ⊕ Fin n) ⊕ (Fin p ⊕ Fin q)) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks A M Mᵀ B)
    (Matrix.fromBlocks (s • onesMatrix (Fin m) (Fin p)) (k • onesMatrix (Fin m) (Fin q))
      (k • onesMatrix (Fin n) (Fin p)) (s • onesMatrix (Fin n) (Fin q)))
    (Matrix.fromBlocks (s • onesMatrix (Fin p) (Fin m)) (k • onesMatrix (Fin p) (Fin n))
      (k • onesMatrix (Fin q) (Fin m)) (s • onesMatrix (Fin q) (Fin n)))
    (Matrix.fromBlocks C (l • onesMatrix (Fin p) (Fin q))
      (l • onesMatrix (Fin q) (Fin p)) D)

/-- Explicit `fromBlocks` unfolding of `partitionedMatrix`. -/
@[simp]
theorem partitionedMatrix_def {m n p q : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin p) ℝ) (D : Matrix (Fin q) (Fin q) ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) (s k l : ℝ) :
    partitionedMatrix A B C D M s k l =
      Matrix.fromBlocks
        (Matrix.fromBlocks A M Mᵀ B)
        (Matrix.fromBlocks (s • onesMatrix (Fin m) (Fin p)) (k • onesMatrix (Fin m) (Fin q))
          (k • onesMatrix (Fin n) (Fin p)) (s • onesMatrix (Fin n) (Fin q)))
        (Matrix.fromBlocks (s • onesMatrix (Fin p) (Fin m)) (k • onesMatrix (Fin p) (Fin n))
          (k • onesMatrix (Fin q) (Fin m)) (s • onesMatrix (Fin q) (Fin n)))
        (Matrix.fromBlocks C (l • onesMatrix (Fin p) (Fin q))
          (l • onesMatrix (Fin q) (Fin p)) D) :=
  rfl

/-- Condition (a) of **Definition 2.1** (`Distance_spectra_of_some_double_join.tex:120-122`):
a singular value decomposition `M = U M' Vᵀ` whose left and right orthogonal columns `X_i = U e_i`
and `Y_j = V e_j` simultaneously diagonalize `A` and `B`, with `σ 0 ≠ 0`, `M 𝟏_n = t 𝟏_m`, and
`Y_0 = (1 / √n) 𝟏_n`. -/
structure SharedSVDDecomposition {m n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) where
  /-- Left `m × m` orthogonal matrix `U` whose columns `X_i` are orthonormal eigenvectors
  of `A`. -/
  U : Matrix (Fin m) (Fin m) ℝ
  /-- Right `n × n` orthogonal matrix `V` whose columns `Y_j` are orthonormal eigenvectors
  of `B`. -/
  V : Matrix (Fin n) (Fin n) ℝ
  /-- Diagonal values `(m_1, m_2, …, m_n)` of `M'_{m × n}`. -/
  σ : Fin n → ℝ
  /-- Eigenvalues `(a_1, a_2, …, a_m)` of `A` along columns of `U`. -/
  aEig : Fin m → ℝ
  /-- Eigenvalues `(b_1, b_2, …, b_n)` of `B` along columns of `V`. -/
  bEig : Fin n → ℝ
  /-- Constant row-sum scalar `t` satisfying `M 𝟏_n = t 𝟏_m`. -/
  t : ℝ
  /-- `U` is orthogonal. -/
  u_orth : U ∈ Matrix.orthogonalGroup (Fin m) ℝ
  /-- `V` is orthogonal. -/
  v_orth : V ∈ Matrix.orthogonalGroup (Fin n) ℝ
  /-- The leading singular value `m_1` is nonzero (`m_1 ≠ 0`). -/
  sigma_zero_ne_zero : σ ⟨0, hn⟩ ≠ 0
  /-- Factorization `M = U M'_{m × n} Vᵀ`. -/
  svd_eq : M = U * rectDiag m n σ * Vᵀ
  /-- Each column `X_i` of `U` is an eigenvector of `A` with eigenvalue `aEig i`. -/
  a_eigvec : ∀ i : Fin m, A *ᵥ (fun r ↦ U r i) = aEig i • (fun r ↦ U r i)
  /-- Each column `Y_j` of `V` is an eigenvector of `B` with eigenvalue `bEig j`. -/
  b_eigvec : ∀ j : Fin n, B *ᵥ (fun r ↦ V r j) = bEig j • (fun r ↦ V r j)
  /-- Constant row-sum identity `M 𝟏_n = t 𝟏_m`. -/
  mul_ones : M *ᵥ onesVec (Fin n) = t • onesVec (Fin m)
  /-- First right singular vector `Y_1 = (1 / √n) 𝟏_n`. -/
  first_col_v : (fun r ↦ V r ⟨0, hn⟩) = ((1 : ℝ) / Real.sqrt n) • onesVec (Fin n)

/-- Projection lemma for `SharedSVDDecomposition.sigma_zero_ne_zero`. -/
theorem SharedSVDDecomposition.sigma_zero_ne {m n : ℕ} {hn : 0 < n}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    {M : Matrix (Fin m) (Fin n) ℝ} (svd : SharedSVDDecomposition hn A B M) :
    svd.σ ⟨0, hn⟩ ≠ 0 :=
  svd.sigma_zero_ne_zero

/-- The explicit degree-`4` polynomial `f(x)` of **Theorem 2.3**
(`Distance_spectra_of_some_double_join.tex:142-144`). -/
noncomputable def partitionedQuarticPoly (a b c d : ℝ) (m n p q : ℕ) (s k l t m₁ : ℝ) : ℝ[X] :=
  let mr : ℝ := m
  let nr : ℝ := n
  let pr : ℝ := p
  let qr : ℝ := q
  let c3 : ℝ := -(a + b + c + d)
  let c2 : ℝ :=
    (a + b) * (c + d) + a * b + c * d - k ^ 2 * (mr * qr + nr * pr) -
      s ^ 2 * (mr * pr + nr * qr) - l ^ 2 * pr * qr - m₁ ^ 2
  let c1 : ℝ :=
    -c * d * (a + b) - a * b * (c + d) +
      s ^ 2 * (pr * mr * (b + d) + nr * qr * (a + c)) +
      k ^ 2 * (nr * pr * (a + d) + qr * mr * (b + c)) +
      l ^ 2 * pr * qr * (a + b) -
      2 * k * s * (l * pr * qr * (mr + nr) + mr * t * (pr + qr)) +
      m₁ ^ 2 * (c + d)
  let c0 : ℝ :=
    nr * pr * qr * mr * (s ^ 4 + k ^ 4) -
      s ^ 2 * (nr * a * c * qr + b * d * pr * mr + 2 * l * pr * qr * mr * t) -
      k ^ 2 * (nr * a * d * pr + 2 * l * pr * qr * mr * t + b * c * qr * mr) -
      2 * nr * k ^ 2 * pr * qr * mr * s ^ 2 -
      l ^ 2 * (a * b * pr * qr - m₁ ^ 2 * pr * qr) +
      2 * mr * k * s * t * (c * qr + d * pr) +
      2 * k * pr * qr * s * l * (nr * a + mr * b) -
      c * d * m₁ ^ 2 + a * b * c * d
  Polynomial.X ^ 4 + Polynomial.C c3 * Polynomial.X ^ 3 +
    Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X + Polynomial.C c0

/-- Explicit polynomial unfolding of `partitionedQuarticPoly`. -/
theorem partitionedQuarticPoly_def (a b c d : ℝ) (m n p q : ℕ) (s k l t m₁ : ℝ) :
    partitionedQuarticPoly a b c d m n p q s k l t m₁ =
      let mr : ℝ := m
      let nr : ℝ := n
      let pr : ℝ := p
      let qr : ℝ := q
      let c3 : ℝ := -(a + b + c + d)
      let c2 : ℝ :=
        (a + b) * (c + d) + a * b + c * d - k ^ 2 * (mr * qr + nr * pr) -
          s ^ 2 * (mr * pr + nr * qr) - l ^ 2 * pr * qr - m₁ ^ 2
      let c1 : ℝ :=
        -c * d * (a + b) - a * b * (c + d) +
          s ^ 2 * (pr * mr * (b + d) + nr * qr * (a + c)) +
          k ^ 2 * (nr * pr * (a + d) + qr * mr * (b + c)) +
          l ^ 2 * pr * qr * (a + b) -
          2 * k * s * (l * pr * qr * (mr + nr) + mr * t * (pr + qr)) +
          m₁ ^ 2 * (c + d)
      let c0 : ℝ :=
        nr * pr * qr * mr * (s ^ 4 + k ^ 4) -
          s ^ 2 * (nr * a * c * qr + b * d * pr * mr + 2 * l * pr * qr * mr * t) -
          k ^ 2 * (nr * a * d * pr + 2 * l * pr * qr * mr * t + b * c * qr * mr) -
          2 * nr * k ^ 2 * pr * qr * mr * s ^ 2 -
          l ^ 2 * (a * b * pr * qr - m₁ ^ 2 * pr * qr) +
          2 * mr * k * s * t * (c * qr + d * pr) +
          2 * k * pr * qr * s * l * (nr * a + mr * b) -
          c * d * m₁ ^ 2 + a * b * c * d
      Polynomial.X ^ 4 + Polynomial.C c3 * Polynomial.X ^ 3 +
        Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X + Polynomial.C c0 :=
  rfl

/-- Monicity of `partitionedQuarticPoly`. -/
theorem monic_partitionedQuarticPoly (a b c d : ℝ) (m n p q : ℕ) (s k l t m₁ : ℝ) :
    (partitionedQuarticPoly a b c d m n p q s k l t m₁).Monic := by
  have hmonic (c3 c2 c1 c0 : ℝ) :
      (Polynomial.X ^ 4 + Polynomial.C c3 * Polynomial.X ^ 3 +
        Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X +
        Polynomial.C c0).Monic := by
    rw [add_assoc (Polynomial.X ^ 4), add_assoc (Polynomial.X ^ 4), add_assoc (Polynomial.X ^ 4)]
    apply Polynomial.monic_X_pow_add
    compute_degree!
  exact hmonic _ _ _ _

/-- The `4 × 4` **quotient matrix** of `𝒫[A, B, C, D, M, s, k, l]` from **Remark 2.4**
(`Distance_spectra_of_some_double_join.tex:224-226`). -/
noncomputable def partitionedQuotientMatrix (a b c d : ℝ) (m n p q : ℕ) (s k l t : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  !![a, t, s * p, k * q;
     t * m / n, b, k * p, s * q;
     s * m, k * n, c, l * q;
     k * m, s * n, l * p, d]

@[simp]
theorem partitionedQuotientMatrix_zero_zero (a b c d : ℝ) (m n p q : ℕ) (s k l t : ℝ) :
    partitionedQuotientMatrix a b c d m n p q s k l t 0 0 = a :=
  rfl

/-- Explicit `4 × 4` matrix literal unfolding of `partitionedQuotientMatrix`. -/
theorem partitionedQuotientMatrix_def (a b c d : ℝ) (m n p q : ℕ) (s k l t : ℝ) :
    partitionedQuotientMatrix a b c d m n p q s k l t =
      !![a, t, s * p, k * q;
         t * m / n, b, k * p, s * q;
         s * m, k * n, c, l * q;
         k * m, s * n, l * p, d] :=
  rfl

end PartitionedMatrixDefs

/-! ### 6. Cycle-partition families `𝒫_n` and `C(𝒫_n)` (Section 4) -/

section CyclePartitions

/-- Membership in the partition set `𝒫_n` (`Distance_spectra_of_some_double_join.tex:386`):
a nonempty tuple `parts = [n_1, …, n_k]` of integers `n_i ≥ 3` summing to `n`. -/
def IsCyclePartition (n : ℕ) (parts : List ℕ) : Prop :=
  parts ≠ [] ∧ (∀ c ∈ parts, 3 ≤ c) ∧ parts.sum = n

@[simp]
theorem isCyclePartition_iff (n : ℕ) (parts : List ℕ) :
    IsCyclePartition n parts ↔ parts ≠ [] ∧ (∀ c ∈ parts, 3 ≤ c) ∧ parts.sum = n :=
  Iff.rfl

/-- Vertex type `Σ i : Fin parts.length, Fin (parts.get i)` of the disjoint union of cycles
`⋃_{i=1}^k C_{n_i}`. -/
abbrev CycleUnionVertex (parts : List ℕ) : Type :=
  Σ i : Fin parts.length, Fin (parts.get i)

/-- The disjoint union of cycles `⋃_{i=1}^k C_{n_i}` associated to `parts = [n_1, …, n_k]`
(`Distance_spectra_of_some_double_join.tex:386`). -/
def cycleUnionGraph (parts : List ℕ) : SimpleGraph (CycleUnionVertex parts) where
  Adj u v := ∃ h : u.1 = v.1, (SimpleGraph.cycleGraph (parts.get u.1)).Adj u.2 (h ▸ v.2)
  symm := ⟨by
    rintro ⟨i, ui⟩ ⟨j, vj⟩ ⟨h, hadj⟩
    dsimp only at h hadj
    subst h
    exact ⟨rfl, (SimpleGraph.cycleGraph (parts.get i)).adj_symm hadj⟩⟩
  loopless := ⟨fun u ⟨_, hadj⟩ ↦ (SimpleGraph.cycleGraph (parts.get u.1)).loopless.irrefl u.2 hadj⟩

/-- Decidable adjacency for `cycleUnionGraph`. -/
scoped instance instDecidableRelCycleUnionGraphAdj (parts : List ℕ) :
    DecidableRel (cycleUnionGraph parts).Adj := fun u v ↦
  if h : u.1 = v.1 then
    decidable_of_iff ((SimpleGraph.cycleGraph (parts.get u.1)).Adj u.2 (h ▸ v.2))
      ⟨fun hadj ↦ ⟨h, hadj⟩, fun ⟨h', hadj⟩ ↦ Subsingleton.elim h' h ▸ hadj⟩
  else
    isFalse fun ⟨h', _⟩ ↦ h h'

@[simp]
theorem cycleUnionGraph_adj_mk (parts : List ℕ) (i : Fin parts.length) (x y : Fin (parts.get i)) :
    (cycleUnionGraph parts).Adj ⟨i, x⟩ ⟨i, y⟩ ↔
      (SimpleGraph.cycleGraph (parts.get i)).Adj x y :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨rfl, h⟩⟩

/-- Membership of a finite simple graph `G` in the cycle-partition family `C(𝒫_n)`
(`Distance_spectra_of_some_double_join.tex:386`): `G` is isomorphic to `⋃_{i=1}^k C_{n_i}` for
some `(n_1, …, n_k) ∈ 𝒫_n`. -/
def InCycleUnionFamily (n : ℕ) {W : Type*} (G : SimpleGraph W) : Prop :=
  ∃ parts : List ℕ, IsCyclePartition n parts ∧ Nonempty (G ≃g cycleUnionGraph parts)

@[simp]
theorem inCycleUnionFamily_iff (n : ℕ) {W : Type*} (G : SimpleGraph W) :
    InCycleUnionFamily n G ↔
      ∃ parts : List ℕ, IsCyclePartition n parts ∧ Nonempty (G ≃g cycleUnionGraph parts) :=
  Iff.rfl

end CyclePartitions

end Papers.arxiv_2209_11440
