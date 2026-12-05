module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Bahmanian, "Ryser's Theorem for
   $\rho$-latin Rectangles", arXiv:2201.04793, https://arxiv.org/abs/2201.04793. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_04793.MissingCounts
public import PaperLib.Combinatorics.GraphFactor.Multigraph

/-!
# Auxiliary Bipartite Graphs and Condition `(colorcon3)`

Formalizes the auxiliary bipartite graphs $\Gamma_1$, $\Gamma_2$, and $\Gamma$ with their degree
and cross-multiplicity identities from Section 4, together with condition `(colorcon3)`
(`HasAuxSubgraph`) and its equivalences with biadjacency matrices and row/column spanning subgraphs
$\Theta_1 \le_s \Gamma_1$, $\Theta_2 \le_s \Gamma_2$ from Amin Bahmanian's "Ryser's Theorem for
$\rho$-latin Rectangles" (`arXiv:2201.04793`, 2022-01-13).

## Main declarations

- `Papers.arxiv_2201_04793.auxRowAdj`, `auxColAdj`, `auxAdj`, `auxRowGraph`, `auxColGraph`,
  `auxGraph`: biadjacency matrices and canonical bipartite graphs $\Gamma_1$, $\Gamma_2$, $\Gamma$.
- `Papers.arxiv_2201_04793.auxRowLeft`, `auxRowRight`, `auxColLeft`, `auxColRight`,
  `auxGraphLeft`, `auxGraphRight`: vertex-subset embeddings into `V(auxRowGraph L)`,
  `V(auxColGraph L)`, and `V(auxGraph L)`, together with degree and cross-multiplicity bridges.
- `Papers.arxiv_2201_04793.HasAuxSubgraph`, `hasAuxSubgraph_def`, `hasAuxSubgraph_iff`,
  `hasAuxSubgraph_iff_exists_matrices`, `hasAuxSubgraph_iff_exists_rowColSubgraphs`: condition
  `(colorcon3)` and its matrix and split-subgraph characterizations.

## Source correspondence

`Ryser_s_Theorem_and_Latinized_Rectangles.tex` (`arXiv:2201.04793`):
- Section 4 (lines 317–328, 425): `auxRowGraph`, `auxColGraph`, `auxGraph`, and their degree and
  cross-multiplicity formulas.
- Section 4 (lines 371–380, 425–434): `HasAuxSubgraph`, `hasAuxSubgraph_iff_exists_matrices`, and
  `hasAuxSubgraph_iff_exists_rowColSubgraphs`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_04793

open LatinSquare
open scoped Graph

/-! ### Spanning-subgraph degree and biadjacency helpers -/

section SpanningSubgraphHelpers

/-- Left-vertex degree of a spanning subgraph `H ≤s Graph.ofBiadjMatrix A` equals the sum of its
edge multiplicities to all right vertices. -/
lemma degree_of_isSpanningSubgraph_ofBiadjMatrix_inl {X Y : Type*} [Finite X] [Fintype Y]
    {A : Matrix X Y ℕ} {H : Graph (X ⊕ Y) (X × Y × ℕ)} (hH : H ≤s Graph.ofBiadjMatrix A) (x : X) :
    H.degree (.inl x) = ∑ y : Y, H.edgeMultiplicity (.inl x) (.inr y) := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have hfinG : Finite E(Graph.ofBiadjMatrix A) := (Graph.finite_edgeSet_ofBiadjMatrix A).to_subtype
  have hfinH : Finite E(H) :=
    ((Graph.finite_edgeSet_ofBiadjMatrix A).subset hH.le.edgeSet_mono).to_subtype
  let x' : V(Graph.ofBiadjMatrix A) :=
    ⟨.inl x, (Graph.vertexSet_ofBiadjMatrix A).symm ▸ Set.mem_univ _⟩
  have hx' : x' ∈ Graph.ofBiadjMatrixLeftFinset A :=
    (Graph.mem_ofBiadjMatrixLeftFinset_iff A x').mpr ⟨x, rfl⟩
  rw [(Graph.isBipartition_ofBiadjMatrix A).degree_of_le_left_eq_betweenEdgeCount hH.le hx',
    show x'.1 = .inl x from rfl]
  have hR_img : Subtype.val '' (Graph.ofBiadjMatrixRightFinset A : Set V(Graph.ofBiadjMatrix A)) =
      Subtype.val '' ((Finset.univ.image fun y : Y ↦
        (⟨.inr y, hH.vertexSet_eq.symm ▸ (Graph.vertexSet_ofBiadjMatrix A).symm ▸ Set.mem_univ _⟩ :
          V(H))) : Set V(H)) := by
    ext v
    simp only [Set.mem_image, Finset.mem_coe, Graph.mem_ofBiadjMatrixRightFinset_iff,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨w, ⟨y, hy⟩, rfl⟩; exact ⟨_, ⟨y, rfl⟩, hy.symm⟩
    · rintro ⟨w, ⟨y, rfl⟩, rfl⟩
      exact ⟨⟨.inr y, (Graph.vertexSet_ofBiadjMatrix A).symm ▸ Set.mem_univ _⟩, ⟨y, rfl⟩, rfl⟩
  rw [hR_img, H.betweenEdgeCount_singleton_left_eq_sum_edgeMultiplicity]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj (congrArg Subtype.val h))]
  · intro b hb
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
    exact Sum.inl_ne_inr

/-- Right-vertex degree of a spanning subgraph `H ≤s Graph.ofBiadjMatrix A` equals the sum of its
edge multiplicities from all left vertices. -/
lemma degree_of_isSpanningSubgraph_ofBiadjMatrix_inr {X Y : Type*} [Fintype X] [Finite Y]
    {A : Matrix X Y ℕ} {H : Graph (X ⊕ Y) (X × Y × ℕ)} (hH : H ≤s Graph.ofBiadjMatrix A) (y : Y) :
    H.degree (.inr y) = ∑ x : X, H.edgeMultiplicity (.inl x) (.inr y) := by
  classical
  have : Fintype Y := Fintype.ofFinite Y
  have hfinG : Finite E(Graph.ofBiadjMatrix A) := (Graph.finite_edgeSet_ofBiadjMatrix A).to_subtype
  have hfinH : Finite E(H) :=
    ((Graph.finite_edgeSet_ofBiadjMatrix A).subset hH.le.edgeSet_mono).to_subtype
  let y' : V(Graph.ofBiadjMatrix A) :=
    ⟨.inr y, (Graph.vertexSet_ofBiadjMatrix A).symm ▸ Set.mem_univ _⟩
  have hy' : y' ∈ Graph.ofBiadjMatrixRightFinset A :=
    (Graph.mem_ofBiadjMatrixRightFinset_iff A y').mpr ⟨y, rfl⟩
  rw [(Graph.isBipartition_ofBiadjMatrix A).degree_of_le_right_eq_betweenEdgeCount hH.le hy',
    show y'.1 = .inr y from rfl]
  have hL_img : Subtype.val '' (Graph.ofBiadjMatrixLeftFinset A : Set V(Graph.ofBiadjMatrix A)) =
      Subtype.val '' ((Finset.univ.image fun x : X ↦
        (⟨.inl x, hH.vertexSet_eq.symm ▸ (Graph.vertexSet_ofBiadjMatrix A).symm ▸ Set.mem_univ _⟩ :
          V(H))) : Set V(H)) := by
    ext v
    simp only [Set.mem_image, Finset.mem_coe, Graph.mem_ofBiadjMatrixLeftFinset_iff,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨w, ⟨x, hx⟩, rfl⟩; exact ⟨_, ⟨x, rfl⟩, hx.symm⟩
    · rintro ⟨w, ⟨x, rfl⟩, rfl⟩
      exact ⟨⟨.inl x, (Graph.vertexSet_ofBiadjMatrix A).symm ▸ Set.mem_univ _⟩, ⟨x, rfl⟩, rfl⟩
  rw [hL_img, H.betweenEdgeCount_singleton_right_eq_sum_edgeMultiplicity]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj (congrArg Subtype.val h))]
  · intro a ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    exact Sum.inl_ne_inr

private lemma edgeMultiplicity_le_of_isSpanningSubgraph_ofBiadjMatrix {X Y : Type*} [Finite X]
    [Finite Y] {A : Matrix X Y ℕ} {H : Graph (X ⊕ Y) (X × Y × ℕ)}
    (hH : H ≤s Graph.ofBiadjMatrix A) (x : X) (y : Y) :
    H.edgeMultiplicity (.inl x) (.inr y) ≤ A x y := by
  have : Fintype X := Fintype.ofFinite X
  have : Fintype Y := Fintype.ofFinite Y
  rw [← Graph.edgeMultiplicity_ofBiadjMatrix_inl_inr A x y]
  exact Graph.edgeMultiplicity_mono hH.le (Graph.finite_edgeSet_ofBiadjMatrix A) (.inl x) (.inr y)

private lemma exists_isSpanningSubgraph_ofBiadjMatrix_iff {X Y : Type*} [Finite X] [Finite Y]
    (A B : Matrix X Y ℕ) :
    (∃ H : Graph (X ⊕ Y) (X × Y × ℕ), H ≤s Graph.ofBiadjMatrix A ∧
        ∀ x y, H.edgeMultiplicity (.inl x) (.inr y) = B x y) ↔
      ∀ x y, B x y ≤ A x y := by
  constructor
  · rintro ⟨H, hH, hmult⟩ x y
    rw [← hmult x y]; exact edgeMultiplicity_le_of_isSpanningSubgraph_ofBiadjMatrix hH x y
  · intro hle
    let E₀ : Set (X × Y × ℕ) := {e | e.2.2 < B e.1 e.2.1}
    refine ⟨(Graph.ofBiadjMatrix A).restrict E₀, ⟨Graph.restrict_le, rfl⟩, fun x y ↦ ?_⟩
    rw [Graph.edgeMultiplicity_def]
    have hlink :
        ((Graph.ofBiadjMatrix A).restrict E₀).linkEdgeSet (.inl x) (.inr y) =
          (fun m : ℕ ↦ (x, y, m)) '' ((Finset.range (B x y) : Finset ℕ) : Set ℕ) := by
      ext ⟨x', y', m⟩
      simp only [Graph.mem_linkEdgeSet_iff, Graph.restrict_isLink, E₀, Set.mem_ofPred_eq,
        Graph.isLink_ofBiadjMatrix_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false,
        or_false, Set.mem_image, Finset.mem_coe, Finset.mem_range, Prod.mk.injEq]
      constructor
      · rintro ⟨hmB, _, rfl, rfl⟩; exact ⟨m, hmB, rfl, rfl, rfl⟩
      · rintro ⟨m', hm', rfl, rfl, rfl⟩; exact ⟨hm', lt_of_lt_of_le hm' (hle x y), rfl, rfl⟩
    rw [hlink, Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2),
      Set.ncard_coe_finset, Finset.card_range]

end SpanningSubgraphHelpers

/-! ### Auxiliary Bipartite Graphs `Γ₁`, `Γ₂`, `Γ` -/

section AuxGraphs

/-- Biadjacency matrix of the row-symbol auxiliary bipartite graph `Γ₁`: entry `(i, ℓ)` is `1`
when symbol `ℓ` is missing from row `i` of `L`, and `0` otherwise. -/
def auxRowAdj {r s k : ℕ} (L : Fin r → Fin s → Fin k) : Matrix (Fin r) (Fin k) ℕ :=
  Matrix.of fun i ℓ ↦ if ∀ j : Fin s, L i j ≠ ℓ then 1 else 0

/-- Definitional unfolding of `auxRowAdj`. -/
lemma auxRowAdj_def {r s k : ℕ} (L : Fin r → Fin s → Fin k) :
    auxRowAdj L = Matrix.of fun i ℓ ↦ if ∀ j : Fin s, L i j ≠ ℓ then 1 else 0 := (rfl)

/-- Entry `(i, ℓ)` of `auxRowAdj L`. -/
@[simp, grind =]
lemma auxRowAdj_apply {r s k : ℕ} (L : Fin r → Fin s → Fin k) (i : Fin r) (ℓ : Fin k) :
    auxRowAdj L i ℓ = if ∀ j : Fin s, L i j ≠ ℓ then 1 else 0 := (rfl)

/-- Biadjacency matrix of the column-symbol auxiliary bipartite graph `Γ₂`: entry `(j, ℓ)` is `1`
when symbol `ℓ` is missing from column `j` of `L`, and `0` otherwise. -/
def auxColAdj {r s k : ℕ} (L : Fin r → Fin s → Fin k) : Matrix (Fin s) (Fin k) ℕ :=
  Matrix.of fun j ℓ ↦ if ∀ i : Fin r, L i j ≠ ℓ then 1 else 0

/-- Definitional unfolding of `auxColAdj`. -/
lemma auxColAdj_def {r s k : ℕ} (L : Fin r → Fin s → Fin k) :
    auxColAdj L = Matrix.of fun j ℓ ↦ if ∀ i : Fin r, L i j ≠ ℓ then 1 else 0 := (rfl)

/-- Entry `(j, ℓ)` of `auxColAdj L`. -/
@[simp, grind =]
lemma auxColAdj_apply {r s k : ℕ} (L : Fin r → Fin s → Fin k) (j : Fin s) (ℓ : Fin k) :
    auxColAdj L j ℓ = if ∀ i : Fin r, L i j ≠ ℓ then 1 else 0 := (rfl)

/-- Biadjacency matrix of the combined auxiliary bipartite graph `Γ` on
`(Fin r ⊕ Fin s) × Fin k`. -/
def auxAdj {r s k : ℕ} (L : Fin r → Fin s → Fin k) : Matrix (Fin r ⊕ Fin s) (Fin k) ℕ :=
  Matrix.of fun u ℓ ↦ Sum.elim (auxRowAdj L · ℓ) (auxColAdj L · ℓ) u

/-- Definitional unfolding of `auxAdj`. -/
lemma auxAdj_def {r s k : ℕ} (L : Fin r → Fin s → Fin k) :
    auxAdj L = Matrix.of fun u ℓ ↦ Sum.elim (auxRowAdj L · ℓ) (auxColAdj L · ℓ) u := (rfl)

/-- Left-row entry `(.inl i, ℓ)` of `auxAdj L`. -/
@[simp, grind =]
lemma auxAdj_apply_inl {r s k : ℕ} (L : Fin r → Fin s → Fin k) (i : Fin r) (ℓ : Fin k) :
    auxAdj L (.inl i) ℓ = auxRowAdj L i ℓ := (rfl)

/-- Left-column entry `(.inr j, ℓ)` of `auxAdj L`. -/
@[simp, grind =]
lemma auxAdj_apply_inr {r s k : ℕ} (L : Fin r → Fin s → Fin k) (j : Fin s) (ℓ : Fin k) :
    auxAdj L (.inr j) ℓ = auxColAdj L j ℓ := (rfl)

/-- The row-symbol auxiliary bipartite graph `Γ₁ = Graph.ofBiadjMatrix (auxRowAdj L)`. -/
abbrev auxRowGraph {r s k : ℕ} (L : Fin r → Fin s → Fin k) :
    Graph (Fin r ⊕ Fin k) (Fin r × Fin k × ℕ) :=
  Graph.ofBiadjMatrix (auxRowAdj L)

/-- Definitional unfolding of `auxRowGraph`. -/
lemma auxRowGraph_def {r s k : ℕ} (L : Fin r → Fin s → Fin k) :
    auxRowGraph L = Graph.ofBiadjMatrix (auxRowAdj L) := (rfl)

/-- The column-symbol auxiliary bipartite graph `Γ₂ = Graph.ofBiadjMatrix (auxColAdj L)`. -/
abbrev auxColGraph {r s k : ℕ} (L : Fin r → Fin s → Fin k) :
    Graph (Fin s ⊕ Fin k) (Fin s × Fin k × ℕ) :=
  Graph.ofBiadjMatrix (auxColAdj L)

/-- Definitional unfolding of `auxColGraph`. -/
lemma auxColGraph_def {r s k : ℕ} (L : Fin r → Fin s → Fin k) :
    auxColGraph L = Graph.ofBiadjMatrix (auxColAdj L) := (rfl)

/-- The combined auxiliary bipartite graph `Γ = Graph.ofBiadjMatrix (auxAdj L)`. -/
abbrev auxGraph {r s k : ℕ} (L : Fin r → Fin s → Fin k) :
    Graph ((Fin r ⊕ Fin s) ⊕ Fin k) ((Fin r ⊕ Fin s) × Fin k × ℕ) :=
  Graph.ofBiadjMatrix (auxAdj L)

/-- Definitional unfolding of `auxGraph`. -/
lemma auxGraph_def {r s k : ℕ} (L : Fin r → Fin s → Fin k) :
    auxGraph L = Graph.ofBiadjMatrix (auxAdj L) := (rfl)

private def biadjLeftEmb {X Y : Type*} (A : Matrix X Y ℕ) : X ↪ V(Graph.ofBiadjMatrix A) :=
  ⟨fun x ↦ ⟨.inl x, (Graph.vertexSet_ofBiadjMatrix A).symm ▸ Set.mem_univ _⟩,
    fun _ _ h ↦ Sum.inl.inj (congrArg Subtype.val h)⟩

private def biadjRightEmb {X Y : Type*} (A : Matrix X Y ℕ) : Y ↪ V(Graph.ofBiadjMatrix A) :=
  ⟨fun y ↦ ⟨.inr y, (Graph.vertexSet_ofBiadjMatrix A).symm ▸ Set.mem_univ _⟩,
    fun _ _ h ↦ Sum.inr.inj (congrArg Subtype.val h)⟩

private lemma betweenEdgeCount_ofBiadjMatrix_inr {X Y : Type*} [Finite X] [Finite Y]
    (A : Matrix X Y ℕ) (S : Finset X) (y : Y) :
    (Graph.ofBiadjMatrix A).betweenEdgeCount {.inr y}
        (Subtype.val '' (S.map (biadjLeftEmb A) : Set V(Graph.ofBiadjMatrix A))) =
      ∑ x ∈ S, A x y := by
  have : Finite E(Graph.ofBiadjMatrix A) := (Graph.finite_edgeSet_ofBiadjMatrix A).to_subtype
  rw [Graph.betweenEdgeCount_singleton_left_eq_sum_edgeMultiplicity, Finset.sum_map]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    change (Graph.ofBiadjMatrix A).edgeMultiplicity (.inr y) (.inl x) = A x y
    exact Graph.edgeMultiplicity_ofBiadjMatrix_inr_inl A y x
  · intro b hb
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hb
    exact Sum.inr_ne_inl

private lemma betweenEdgeCount_ofBiadjMatrix_inl {X Y : Type*} [Finite X] [Finite Y]
    (A : Matrix X Y ℕ) (T : Finset Y) (x : X) :
    (Graph.ofBiadjMatrix A).betweenEdgeCount {.inl x}
        (Subtype.val '' (T.map (biadjRightEmb A) : Set V(Graph.ofBiadjMatrix A))) =
      ∑ y ∈ T, A x y := by
  have : Finite E(Graph.ofBiadjMatrix A) := (Graph.finite_edgeSet_ofBiadjMatrix A).to_subtype
  rw [Graph.betweenEdgeCount_singleton_left_eq_sum_edgeMultiplicity, Finset.sum_map]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    change (Graph.ofBiadjMatrix A).edgeMultiplicity (.inl x) (.inr y) = A x y
    exact Graph.edgeMultiplicity_ofBiadjMatrix_inl_inr A x y
  · intro b hb
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hb
    exact Sum.inl_ne_inr

private lemma betweenEdgeCount_ofBiadjMatrix_map {X Y : Type*} [Finite X] [Finite Y]
    (A : Matrix X Y ℕ) (S : Finset X) (T : Finset Y) :
    (Graph.ofBiadjMatrix A).betweenEdgeCount
        (Subtype.val '' (S.map (biadjLeftEmb A) : Set V(Graph.ofBiadjMatrix A)))
        (Subtype.val '' (T.map (biadjRightEmb A) : Set V(Graph.ofBiadjMatrix A))) =
      ∑ x ∈ S, ∑ y ∈ T, A x y := by
  have : Finite E(Graph.ofBiadjMatrix A) := (Graph.finite_edgeSet_ofBiadjMatrix A).to_subtype
  have hdisj : Disjoint (S.map (biadjLeftEmb A)) (T.map (biadjRightEmb A)) :=
    Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv₁
      obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hv₂
      exact Sum.inr_ne_inl (congrArg Subtype.val hy)
  rw [Graph.betweenEdgeCount_eq_sum_sum_edgeMultiplicity hdisj, Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  change (Graph.ofBiadjMatrix A).edgeMultiplicity (.inl x) (.inr y) = A x y
  exact Graph.edgeMultiplicity_ofBiadjMatrix_inl_inr A x y

/-- Embedding of a row subset `I : Finset (Fin r)` into `V(auxRowGraph L)`. -/
def auxRowLeft {r s k : ℕ} (L : Fin r → Fin s → Fin k) (I : Finset (Fin r)) :
    Finset V(auxRowGraph L) := I.map (biadjLeftEmb (auxRowAdj L))

/-- Embedding of a symbol subset `K : Finset (Fin k)` into `V(auxRowGraph L)`. -/
def auxRowRight {r s k : ℕ} (L : Fin r → Fin s → Fin k) (K : Finset (Fin k)) :
    Finset V(auxRowGraph L) := K.map (biadjRightEmb (auxRowAdj L))

/-- Embedding of a column subset `J : Finset (Fin s)` into `V(auxColGraph L)`. -/
def auxColLeft {r s k : ℕ} (L : Fin r → Fin s → Fin k) (J : Finset (Fin s)) :
    Finset V(auxColGraph L) := J.map (biadjLeftEmb (auxColAdj L))

/-- Embedding of a symbol subset `K : Finset (Fin k)` into `V(auxColGraph L)`. -/
def auxColRight {r s k : ℕ} (L : Fin r → Fin s → Fin k) (K : Finset (Fin k)) :
    Finset V(auxColGraph L) := K.map (biadjRightEmb (auxColAdj L))

/-- Embedding of row and column subsets `I : Finset (Fin r)` and `J : Finset (Fin s)` into
`V(auxGraph L)`. -/
def auxGraphLeft {r s k : ℕ} (L : Fin r → Fin s → Fin k)
    (I : Finset (Fin r)) (J : Finset (Fin s)) : Finset V(auxGraph L) :=
  (I.disjSum J).map (biadjLeftEmb (auxAdj L))

/-- Embedding of a symbol subset `K : Finset (Fin k)` into `V(auxGraph L)`. -/
def auxGraphRight {r s k : ℕ} (L : Fin r → Fin s → Fin k) (K : Finset (Fin k)) :
    Finset V(auxGraph L) := K.map (biadjRightEmb (auxAdj L))

/-- Membership characterization for `auxRowLeft L I`. -/
@[simp, grind =]
lemma mem_auxRowLeft_iff {r s k : ℕ} (L : Fin r → Fin s → Fin k) (I : Finset (Fin r))
    (v : V(auxRowGraph L)) : v ∈ auxRowLeft L I ↔ ∃ i ∈ I, v.1 = .inl i := by
  simp only [auxRowLeft, Finset.mem_map, biadjLeftEmb, Subtype.ext_iff]
  exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, hi, h.symm⟩, fun ⟨i, hi, h⟩ ↦ ⟨i, hi, h.symm⟩⟩

/-- Membership characterization for `auxRowRight L K`. -/
@[simp, grind =]
lemma mem_auxRowRight_iff {r s k : ℕ} (L : Fin r → Fin s → Fin k) (K : Finset (Fin k))
    (v : V(auxRowGraph L)) : v ∈ auxRowRight L K ↔ ∃ ℓ ∈ K, v.1 = .inr ℓ := by
  simp only [auxRowRight, Finset.mem_map, biadjRightEmb, Subtype.ext_iff]
  exact ⟨fun ⟨ℓ, hℓ, h⟩ ↦ ⟨ℓ, hℓ, h.symm⟩, fun ⟨ℓ, hℓ, h⟩ ↦ ⟨ℓ, hℓ, h.symm⟩⟩

/-- Membership characterization for `auxColLeft L J`. -/
@[simp, grind =]
lemma mem_auxColLeft_iff {r s k : ℕ} (L : Fin r → Fin s → Fin k) (J : Finset (Fin s))
    (v : V(auxColGraph L)) : v ∈ auxColLeft L J ↔ ∃ j ∈ J, v.1 = .inl j := by
  simp only [auxColLeft, Finset.mem_map, biadjLeftEmb, Subtype.ext_iff]
  exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨j, hj, h.symm⟩, fun ⟨j, hj, h⟩ ↦ ⟨j, hj, h.symm⟩⟩

/-- Membership characterization for `auxColRight L K`. -/
@[simp, grind =]
lemma mem_auxColRight_iff {r s k : ℕ} (L : Fin r → Fin s → Fin k) (K : Finset (Fin k))
    (v : V(auxColGraph L)) : v ∈ auxColRight L K ↔ ∃ ℓ ∈ K, v.1 = .inr ℓ := by
  simp only [auxColRight, Finset.mem_map, biadjRightEmb, Subtype.ext_iff]
  exact ⟨fun ⟨ℓ, hℓ, h⟩ ↦ ⟨ℓ, hℓ, h.symm⟩, fun ⟨ℓ, hℓ, h⟩ ↦ ⟨ℓ, hℓ, h.symm⟩⟩

/-- Membership characterization for `auxGraphLeft L I J`. -/
@[simp, grind =]
lemma mem_auxGraphLeft_iff {r s k : ℕ} (L : Fin r → Fin s → Fin k)
    (I : Finset (Fin r)) (J : Finset (Fin s)) (v : V(auxGraph L)) :
    v ∈ auxGraphLeft L I J ↔ (∃ i ∈ I, v.1 = .inl (.inl i)) ∨ (∃ j ∈ J, v.1 = .inl (.inr j)) := by
  simp only [auxGraphLeft, Finset.mem_map, Finset.mem_disjSum, biadjLeftEmb, Subtype.ext_iff]
  constructor
  · rintro ⟨i | j, hu, h⟩
    · exact Or.inl ⟨i, by simpa using hu, h.symm⟩
    · exact Or.inr ⟨j, by simpa using hu, h.symm⟩
  · rintro (⟨i, hi, h⟩ | ⟨j, hj, h⟩)
    · exact ⟨.inl i, by simpa using hi, h.symm⟩
    · exact ⟨.inr j, by simpa using hj, h.symm⟩

/-- Membership characterization for `auxGraphRight L K`. -/
@[simp, grind =]
lemma mem_auxGraphRight_iff {r s k : ℕ} (L : Fin r → Fin s → Fin k) (K : Finset (Fin k))
    (v : V(auxGraph L)) : v ∈ auxGraphRight L K ↔ ∃ ℓ ∈ K, v.1 = .inr ℓ := by
  simp only [auxGraphRight, Finset.mem_map, biadjRightEmb, Subtype.ext_iff]
  exact ⟨fun ⟨ℓ, hℓ, h⟩ ↦ ⟨ℓ, hℓ, h.symm⟩, fun ⟨ℓ, hℓ, h⟩ ↦ ⟨ℓ, hℓ, h.symm⟩⟩

/-- Cardinality of `auxRowLeft L I`. -/
@[simp] lemma card_auxRowLeft {r s k : ℕ} (L : Fin r → Fin s → Fin k) (I : Finset (Fin r)) :
    (auxRowLeft L I).card = I.card := Finset.card_map _

/-- Cardinality of `auxRowRight L K`. -/
@[simp] lemma card_auxRowRight {r s k : ℕ} (L : Fin r → Fin s → Fin k) (K : Finset (Fin k)) :
    (auxRowRight L K).card = K.card := Finset.card_map _

/-- Cardinality of `auxColLeft L J`. -/
@[simp] lemma card_auxColLeft {r s k : ℕ} (L : Fin r → Fin s → Fin k) (J : Finset (Fin s)) :
    (auxColLeft L J).card = J.card := Finset.card_map _

/-- Cardinality of `auxColRight L K`. -/
@[simp] lemma card_auxColRight {r s k : ℕ} (L : Fin r → Fin s → Fin k) (K : Finset (Fin k)) :
    (auxColRight L K).card = K.card := Finset.card_map _

/-- Cardinality of `auxGraphLeft L I J`. -/
@[simp] lemma card_auxGraphLeft {r s k : ℕ} (L : Fin r → Fin s → Fin k)
    (I : Finset (Fin r)) (J : Finset (Fin s)) :
    (auxGraphLeft L I J).card = I.card + J.card := by simp [auxGraphLeft]

/-- Cardinality of `auxGraphRight L K`. -/
@[simp] lemma card_auxGraphRight {r s k : ℕ} (L : Fin r → Fin s → Fin k) (K : Finset (Fin k)) :
    (auxGraphRight L K).card = K.card := Finset.card_map _

/-- `auxRowLeft L Finset.univ` equals the canonical left bipartition class of `auxRowGraph L`. -/
lemma auxRowLeft_univ {r s k : ℕ} (L : Fin r → Fin s → Fin k) :
    auxRowLeft L Finset.univ = Graph.ofBiadjMatrixLeftFinset (auxRowAdj L) := by
  ext v; simp [Graph.mem_ofBiadjMatrixLeftFinset_iff]

/-- `auxRowRight L Finset.univ` equals the canonical right bipartition class of `auxRowGraph L`. -/
lemma auxRowRight_univ {r s k : ℕ} (L : Fin r → Fin s → Fin k) :
    auxRowRight L Finset.univ = Graph.ofBiadjMatrixRightFinset (auxRowAdj L) := by
  ext v; simp [Graph.mem_ofBiadjMatrixRightFinset_iff]

/-- `auxColLeft L Finset.univ` equals the canonical left bipartition class of `auxColGraph L`. -/
lemma auxColLeft_univ {r s k : ℕ} (L : Fin r → Fin s → Fin k) :
    auxColLeft L Finset.univ = Graph.ofBiadjMatrixLeftFinset (auxColAdj L) := by
  ext v; simp [Graph.mem_ofBiadjMatrixLeftFinset_iff]

/-- `auxColRight L Finset.univ` equals the canonical right bipartition class of `auxColGraph L`. -/
lemma auxColRight_univ {r s k : ℕ} (L : Fin r → Fin s → Fin k) :
    auxColRight L Finset.univ = Graph.ofBiadjMatrixRightFinset (auxColAdj L) := by
  ext v; simp [Graph.mem_ofBiadjMatrixRightFinset_iff]

/-- `auxGraphLeft L Finset.univ Finset.univ` equals the canonical left bipartition class of
`auxGraph L`. -/
lemma auxGraphLeft_univ {r s k : ℕ} (L : Fin r → Fin s → Fin k) :
    auxGraphLeft L Finset.univ Finset.univ = Graph.ofBiadjMatrixLeftFinset (auxAdj L) := by
  ext v
  rw [mem_auxGraphLeft_iff, Graph.mem_ofBiadjMatrixLeftFinset_iff]
  constructor
  · rintro (⟨i, _, hi⟩ | ⟨j, _, hj⟩)
    · exact ⟨.inl i, hi⟩
    · exact ⟨.inr j, hj⟩
  · rintro ⟨i | j, h⟩
    · exact Or.inl ⟨i, Finset.mem_univ _, h⟩
    · exact Or.inr ⟨j, Finset.mem_univ _, h⟩

/-- `auxGraphRight L Finset.univ` equals the canonical right bipartition class of `auxGraph L`. -/
lemma auxGraphRight_univ {r s k : ℕ} (L : Fin r → Fin s → Fin k) :
    auxGraphRight L Finset.univ = Graph.ofBiadjMatrixRightFinset (auxAdj L) := by
  ext v; simp [Graph.mem_ofBiadjMatrixRightFinset_iff]

/-- In a Latin rectangle `L`, every row vertex `i` has degree `k - s` in `auxRowGraph L`. -/
theorem auxRowGraph_degree_inl {r s k : ℕ} {L : Fin r → Fin s → Fin k}
    (hL : IsLatinRectangle L) (i : Fin r) : (auxRowGraph L).degree (.inl i) = k - s := by
  rw [Graph.degree_ofBiadjMatrix_inl]
  simp_rw [auxRowAdj_apply, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  simpa [missingSymsInRow_def] using missingSymsInRow_univ_eq hL i

/-- In a Latin rectangle `L`, every symbol vertex `ℓ` has degree `r - symbolOcc L ℓ` in
`auxRowGraph L`. -/
theorem auxRowGraph_degree_inr {r s k : ℕ} {L : Fin r → Fin s → Fin k}
    (hL : IsLatinRectangle L) (ℓ : Fin k) :
    (auxRowGraph L).degree (.inr ℓ) = r - symbolOcc L ℓ := by
  rw [Graph.degree_ofBiadjMatrix_inr]
  simp_rw [auxRowAdj_apply, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  simpa [missingRowsForSym_def] using missingRowsForSym_univ_eq hL ℓ

/-- In a Latin rectangle `L`, every column vertex `j` has degree `k - r` in `auxColGraph L`. -/
theorem auxColGraph_degree_inl {r s k : ℕ} {L : Fin r → Fin s → Fin k}
    (hL : IsLatinRectangle L) (j : Fin s) : (auxColGraph L).degree (.inl j) = k - r := by
  rw [Graph.degree_ofBiadjMatrix_inl]
  simp_rw [auxColAdj_apply, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  simpa [missingSymsInCol_def] using missingSymsInCol_univ_eq hL j

/-- In a Latin rectangle `L`, every symbol vertex `ℓ` has degree `s - symbolOcc L ℓ` in
`auxColGraph L`. -/
theorem auxColGraph_degree_inr {r s k : ℕ} {L : Fin r → Fin s → Fin k}
    (hL : IsLatinRectangle L) (ℓ : Fin k) :
    (auxColGraph L).degree (.inr ℓ) = s - symbolOcc L ℓ := by
  rw [Graph.degree_ofBiadjMatrix_inr]
  simp_rw [auxColAdj_apply, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  simpa [missingColsForSym_def] using missingColsForSym_univ_eq hL ℓ

/-- In a Latin rectangle `L`, every row vertex `.inl (.inl i)` has degree `k - s` in
`auxGraph L`. -/
theorem auxGraph_degree_inl_inl {r s k : ℕ} {L : Fin r → Fin s → Fin k}
    (hL : IsLatinRectangle L) (i : Fin r) : (auxGraph L).degree (.inl (.inl i)) = k - s := by
  rw [Graph.degree_ofBiadjMatrix_inl]; simp_rw [auxAdj_apply_inl]
  rw [← Graph.degree_ofBiadjMatrix_inl (auxRowAdj L) i]; exact auxRowGraph_degree_inl hL i

/-- In a Latin rectangle `L`, every column vertex `.inl (.inr j)` has degree `k - r` in
`auxGraph L`. -/
theorem auxGraph_degree_inl_inr {r s k : ℕ} {L : Fin r → Fin s → Fin k}
    (hL : IsLatinRectangle L) (j : Fin s) : (auxGraph L).degree (.inl (.inr j)) = k - r := by
  rw [Graph.degree_ofBiadjMatrix_inl]; simp_rw [auxAdj_apply_inr]
  rw [← Graph.degree_ofBiadjMatrix_inl (auxColAdj L) j]; exact auxColGraph_degree_inl hL j

/-- In a Latin rectangle `L`, every symbol vertex `.inr ℓ` has degree
`(r - symbolOcc L ℓ) + (s - symbolOcc L ℓ)` in `auxGraph L`. -/
theorem auxGraph_degree_inr {r s k : ℕ} {L : Fin r → Fin s → Fin k}
    (hL : IsLatinRectangle L) (ℓ : Fin k) :
    (auxGraph L).degree (.inr ℓ) = (r - symbolOcc L ℓ) + (s - symbolOcc L ℓ) := by
  rw [Graph.degree_ofBiadjMatrix_inr, Fintype.sum_sum_type]
  simp_rw [auxAdj_apply_inl, auxAdj_apply_inr]
  rw [← Graph.degree_ofBiadjMatrix_inr (auxRowAdj L) ℓ,
    ← Graph.degree_ofBiadjMatrix_inr (auxColAdj L) ℓ]
  exact congrArg₂ (· + ·) (auxRowGraph_degree_inr hL ℓ) (auxColGraph_degree_inr hL ℓ)

/-- Cross-multiplicity from symbol `ℓ` to row subset `auxRowLeft L I` in `auxRowGraph L`. -/
theorem auxRowGraph_betweenEdgeCount_inr {r s k : ℕ} (L : Fin r → Fin s → Fin k)
    (I : Finset (Fin r)) (ℓ : Fin k) :
    (auxRowGraph L).betweenEdgeCount {.inr ℓ}
        (Subtype.val '' (auxRowLeft L I : Set V(auxRowGraph L))) =
      missingRowsForSym L I ℓ := by
  rw [auxRowLeft, betweenEdgeCount_ofBiadjMatrix_inr, missingRowsForSym_def]
  simp_rw [auxRowAdj_apply, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  convert rfl

/-- Cross-multiplicity from row `i` to symbol subset `auxRowRight L K` in `auxRowGraph L`. -/
theorem auxRowGraph_betweenEdgeCount_inl {r s k : ℕ} (L : Fin r → Fin s → Fin k)
    (K : Finset (Fin k)) (i : Fin r) :
    (auxRowGraph L).betweenEdgeCount {.inl i}
        (Subtype.val '' (auxRowRight L K : Set V(auxRowGraph L))) =
      missingSymsInRow L K i := by
  rw [auxRowRight, betweenEdgeCount_ofBiadjMatrix_inl, missingSymsInRow_def]
  simp_rw [auxRowAdj_apply, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  convert rfl

/-- Total edges between `auxRowLeft L I` and `auxRowRight L K` in `auxRowGraph L`. -/
theorem auxRowGraph_betweenEdgeCount {r s k : ℕ} (L : Fin r → Fin s → Fin k)
    (I : Finset (Fin r)) (K : Finset (Fin k)) :
    (auxRowGraph L).betweenEdgeCount (Subtype.val '' (auxRowLeft L I : Set V(auxRowGraph L)))
        (Subtype.val '' (auxRowRight L K : Set V(auxRowGraph L))) =
      missingRowsSyms L I K := by
  rw [auxRowLeft, auxRowRight, betweenEdgeCount_ofBiadjMatrix_map, missingRowsSyms_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← betweenEdgeCount_ofBiadjMatrix_inl]
  exact auxRowGraph_betweenEdgeCount_inl L K i

/-- Cross-multiplicity from symbol `ℓ` to column subset `auxColLeft L J` in `auxColGraph L`. -/
theorem auxColGraph_betweenEdgeCount_inr {r s k : ℕ} (L : Fin r → Fin s → Fin k)
    (J : Finset (Fin s)) (ℓ : Fin k) :
    (auxColGraph L).betweenEdgeCount {.inr ℓ}
        (Subtype.val '' (auxColLeft L J : Set V(auxColGraph L))) =
      missingColsForSym L J ℓ := by
  rw [auxColLeft, betweenEdgeCount_ofBiadjMatrix_inr, missingColsForSym_def]
  simp_rw [auxColAdj_apply, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  convert rfl

/-- Cross-multiplicity from column `j` to symbol subset `auxColRight L K` in `auxColGraph L`. -/
theorem auxColGraph_betweenEdgeCount_inl {r s k : ℕ} (L : Fin r → Fin s → Fin k)
    (K : Finset (Fin k)) (j : Fin s) :
    (auxColGraph L).betweenEdgeCount {.inl j}
        (Subtype.val '' (auxColRight L K : Set V(auxColGraph L))) =
      missingSymsInCol L K j := by
  rw [auxColRight, betweenEdgeCount_ofBiadjMatrix_inl, missingSymsInCol_def]
  simp_rw [auxColAdj_apply, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  convert rfl

/-- Total edges between `auxColLeft L J` and `auxColRight L K` in `auxColGraph L`. -/
theorem auxColGraph_betweenEdgeCount {r s k : ℕ} (L : Fin r → Fin s → Fin k)
    (J : Finset (Fin s)) (K : Finset (Fin k)) :
    (auxColGraph L).betweenEdgeCount (Subtype.val '' (auxColLeft L J : Set V(auxColGraph L)))
        (Subtype.val '' (auxColRight L K : Set V(auxColGraph L))) =
      missingColsSyms L J K := by
  rw [auxColLeft, auxColRight, betweenEdgeCount_ofBiadjMatrix_map, missingColsSyms_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← betweenEdgeCount_ofBiadjMatrix_inl]
  exact auxColGraph_betweenEdgeCount_inl L K j

/-- Cross-multiplicity from symbol `ℓ` to `auxGraphLeft L I J` in `auxGraph L`. -/
theorem auxGraph_betweenEdgeCount_inr {r s k : ℕ} (L : Fin r → Fin s → Fin k)
    (I : Finset (Fin r)) (J : Finset (Fin s)) (ℓ : Fin k) :
    (auxGraph L).betweenEdgeCount {.inr ℓ}
        (Subtype.val '' (auxGraphLeft L I J : Set V(auxGraph L))) =
      missingRowsForSym L I ℓ + missingColsForSym L J ℓ := by
  rw [auxGraphLeft, betweenEdgeCount_ofBiadjMatrix_inr, Finset.sum_disjSum, missingRowsForSym_def,
    missingColsForSym_def]
  simp_rw [auxAdj_apply_inl, auxAdj_apply_inr, auxRowAdj_apply, auxColAdj_apply,
    ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  convert rfl

/-- Cross-multiplicity from row `.inl (.inl i)` to `auxGraphRight L K` in `auxGraph L`. -/
theorem auxGraph_betweenEdgeCount_inl_inl {r s k : ℕ} (L : Fin r → Fin s → Fin k)
    (K : Finset (Fin k)) (i : Fin r) :
    (auxGraph L).betweenEdgeCount {.inl (.inl i)}
        (Subtype.val '' (auxGraphRight L K : Set V(auxGraph L))) =
      missingSymsInRow L K i := by
  rw [auxGraphRight, betweenEdgeCount_ofBiadjMatrix_inl, missingSymsInRow_def]
  simp_rw [auxAdj_apply_inl, auxRowAdj_apply, ← Finset.sum_filter, Finset.sum_const,
    smul_eq_mul, mul_one]
  convert rfl

/-- Cross-multiplicity from column `.inl (.inr j)` to `auxGraphRight L K` in `auxGraph L`. -/
theorem auxGraph_betweenEdgeCount_inl_inr {r s k : ℕ} (L : Fin r → Fin s → Fin k)
    (K : Finset (Fin k)) (j : Fin s) :
    (auxGraph L).betweenEdgeCount {.inl (.inr j)}
        (Subtype.val '' (auxGraphRight L K : Set V(auxGraph L))) =
      missingSymsInCol L K j := by
  rw [auxGraphRight, betweenEdgeCount_ofBiadjMatrix_inl, missingSymsInCol_def]
  simp_rw [auxAdj_apply_inr, auxColAdj_apply, ← Finset.sum_filter, Finset.sum_const,
    smul_eq_mul, mul_one]
  convert rfl

/-- Total edges between `auxGraphLeft L I J` and `auxGraphRight L K` in `auxGraph L`. -/
theorem auxGraph_betweenEdgeCount {r s k : ℕ} (L : Fin r → Fin s → Fin k)
    (I : Finset (Fin r)) (J : Finset (Fin s)) (K : Finset (Fin k)) :
    (auxGraph L).betweenEdgeCount (Subtype.val '' (auxGraphLeft L I J : Set V(auxGraph L)))
        (Subtype.val '' (auxGraphRight L K : Set V(auxGraph L))) =
      missingRowsSyms L I K + missingColsSyms L J K := by
  rw [auxGraphLeft, auxGraphRight, betweenEdgeCount_ofBiadjMatrix_map, Finset.sum_disjSum,
    missingRowsSyms_def, missingColsSyms_def]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) (Finset.sum_congr rfl fun j _ ↦ ?_)
  · rw [← betweenEdgeCount_ofBiadjMatrix_inl]; exact auxGraph_betweenEdgeCount_inl_inl L K i
  · rw [← betweenEdgeCount_ofBiadjMatrix_inl]; exact auxGraph_betweenEdgeCount_inl_inr L K j

end AuxGraphs

/-! ### Condition `(colorcon3)` (`HasAuxSubgraph`) and Split Characterizations -/

section AuxSubgraph

/-- Condition `(colorcon3)` of Section 4: existence of a spanning subgraph `Θ ≤s auxGraph L`
meeting the degree and row/column multiplicity constraints. -/
def HasAuxSubgraph (r s n k : ℕ) (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k) : Prop :=
  ∃ Θ : Graph ((Fin r ⊕ Fin s) ⊕ Fin k) ((Fin r ⊕ Fin s) × Fin k × ℕ),
    Θ ≤s auxGraph L ∧
    (∀ i : Fin r, Θ.degree (.inl (.inl i)) = n - s) ∧
    (∀ j : Fin s, Θ.degree (.inl (.inr j)) = n - r) ∧
    (∀ ℓ : Fin k, Θ.degree (.inr ℓ) ≤ ρ ℓ - symbolOcc L ℓ) ∧
    (∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ + r ≤
      (∑ i : Fin r, Θ.edgeMultiplicity (.inl (.inl i)) (.inr ℓ)) + n) ∧
    (∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ + s ≤
      (∑ j : Fin s, Θ.edgeMultiplicity (.inl (.inr j)) (.inr ℓ)) + n)

/-- Definitional unfolding of `HasAuxSubgraph`. -/
lemma hasAuxSubgraph_def (r s n k : ℕ) (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k) :
    HasAuxSubgraph r s n k ρ L =
      (∃ Θ : Graph ((Fin r ⊕ Fin s) ⊕ Fin k) ((Fin r ⊕ Fin s) × Fin k × ℕ),
        Θ ≤s auxGraph L ∧
        (∀ i : Fin r, Θ.degree (.inl (.inl i)) = n - s) ∧
        (∀ j : Fin s, Θ.degree (.inl (.inr j)) = n - r) ∧
        (∀ ℓ : Fin k, Θ.degree (.inr ℓ) ≤ ρ ℓ - symbolOcc L ℓ) ∧
        (∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ + r ≤
          (∑ i : Fin r, Θ.edgeMultiplicity (.inl (.inl i)) (.inr ℓ)) + n) ∧
        (∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ + s ≤
          (∑ j : Fin s, Θ.edgeMultiplicity (.inl (.inr j)) (.inr ℓ)) + n)) := (rfl)

/-- Characterization of `HasAuxSubgraph`. -/
@[simp, grind =]
lemma hasAuxSubgraph_iff {r s n k : ℕ} {ρ : Fin k → ℕ} {L : Fin r → Fin s → Fin k} :
    HasAuxSubgraph r s n k ρ L ↔
      ∃ Θ : Graph ((Fin r ⊕ Fin s) ⊕ Fin k) ((Fin r ⊕ Fin s) × Fin k × ℕ),
        Θ ≤s auxGraph L ∧
        (∀ i : Fin r, Θ.degree (.inl (.inl i)) = n - s) ∧
        (∀ j : Fin s, Θ.degree (.inl (.inr j)) = n - r) ∧
        (∀ ℓ : Fin k, Θ.degree (.inr ℓ) ≤ ρ ℓ - symbolOcc L ℓ) ∧
        (∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ + r ≤
          (∑ i : Fin r, Θ.edgeMultiplicity (.inl (.inl i)) (.inr ℓ)) + n) ∧
        (∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ + s ≤
          (∑ j : Fin s, Θ.edgeMultiplicity (.inl (.inr j)) (.inr ℓ)) + n) := by
  exact Iff.rfl

/-- Equivalence between `HasAuxSubgraph` and existence of biadjacency matrices `A₁, A₂` bounded by
`auxRowAdj L` and `auxColAdj L` meeting the five degree and row/column sum constraints. -/
theorem hasAuxSubgraph_iff_exists_matrices (r s n k : ℕ) (ρ : Fin k → ℕ)
    (L : Fin r → Fin s → Fin k) :
    HasAuxSubgraph r s n k ρ L ↔
      ∃ (A₁ : Matrix (Fin r) (Fin k) ℕ) (A₂ : Matrix (Fin s) (Fin k) ℕ),
        (∀ i ℓ, A₁ i ℓ ≤ auxRowAdj L i ℓ) ∧
        (∀ j ℓ, A₂ j ℓ ≤ auxColAdj L j ℓ) ∧
        (∀ i : Fin r, ∑ ℓ : Fin k, A₁ i ℓ = n - s) ∧
        (∀ j : Fin s, ∑ ℓ : Fin k, A₂ j ℓ = n - r) ∧
        (∀ ℓ : Fin k, (∑ i : Fin r, A₁ i ℓ) + (∑ j : Fin s, A₂ j ℓ) ≤ ρ ℓ - symbolOcc L ℓ) ∧
        (∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ + r ≤ (∑ i : Fin r, A₁ i ℓ) + n) ∧
        (∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ + s ≤ (∑ j : Fin s, A₂ j ℓ) + n) := by
  rw [hasAuxSubgraph_iff]
  constructor
  · rintro ⟨Θ, hΘ, hdegI, hdegJ, hdegK, hlowI, hlowJ⟩
    refine ⟨Matrix.of fun i ℓ ↦ Θ.edgeMultiplicity (.inl (.inl i)) (.inr ℓ),
      Matrix.of fun j ℓ ↦ Θ.edgeMultiplicity (.inl (.inr j)) (.inr ℓ),
      fun i ℓ ↦ edgeMultiplicity_le_of_isSpanningSubgraph_ofBiadjMatrix hΘ (.inl i) ℓ,
      fun j ℓ ↦ edgeMultiplicity_le_of_isSpanningSubgraph_ofBiadjMatrix hΘ (.inr j) ℓ,
      fun i ↦ by simpa [degree_of_isSpanningSubgraph_ofBiadjMatrix_inl hΘ (.inl i)] using hdegI i,
      fun j ↦ by simpa [degree_of_isSpanningSubgraph_ofBiadjMatrix_inl hΘ (.inr j)] using hdegJ j,
      fun ℓ ↦ by
        have h := hdegK ℓ
        rw [degree_of_isSpanningSubgraph_ofBiadjMatrix_inr hΘ ℓ, Fintype.sum_sum_type] at h
        exact h,
      hlowI, hlowJ⟩
  · rintro ⟨A₁, A₂, hA₁, hA₂, hrowI, hrowJ, hsumK, hlowI, hlowJ⟩
    let B : Matrix (Fin r ⊕ Fin s) (Fin k) ℕ :=
      Matrix.of fun u ℓ ↦ Sum.elim (A₁ · ℓ) (A₂ · ℓ) u
    obtain ⟨Θ, hΘ, hmult⟩ := (exists_isSpanningSubgraph_ofBiadjMatrix_iff (auxAdj L) B).mpr
      (fun u ℓ ↦ u.casesOn (fun i ↦ hA₁ i ℓ) (fun j ↦ hA₂ j ℓ))
    refine ⟨Θ, hΘ,
      fun i ↦ by
        rw [degree_of_isSpanningSubgraph_ofBiadjMatrix_inl hΘ (.inl i)]
        simpa [B, hmult] using hrowI i,
      fun j ↦ by
        rw [degree_of_isSpanningSubgraph_ofBiadjMatrix_inl hΘ (.inr j)]
        simpa [B, hmult] using hrowJ j,
      fun ℓ ↦ by
        rw [degree_of_isSpanningSubgraph_ofBiadjMatrix_inr hΘ ℓ, Fintype.sum_sum_type]
        simpa [B, hmult] using hsumK ℓ,
      fun ℓ ↦ by simpa [B, hmult] using hlowI ℓ,
      fun ℓ ↦ by simpa [B, hmult] using hlowJ ℓ⟩

/-- Equivalence between `HasAuxSubgraph` and existence of row and column spanning subgraphs
`Θ₁ ≤s auxRowGraph L` and `Θ₂ ≤s auxColGraph L` satisfying the five conditions of Section 4. -/
theorem hasAuxSubgraph_iff_exists_rowColSubgraphs (r s n k : ℕ) (ρ : Fin k → ℕ)
    (L : Fin r → Fin s → Fin k) :
    HasAuxSubgraph r s n k ρ L ↔
      ∃ (Θ₁ : Graph (Fin r ⊕ Fin k) (Fin r × Fin k × ℕ))
        (Θ₂ : Graph (Fin s ⊕ Fin k) (Fin s × Fin k × ℕ)),
        Θ₁ ≤s auxRowGraph L ∧ Θ₂ ≤s auxColGraph L ∧
        (∀ i : Fin r, Θ₁.degree (.inl i) = n - s) ∧
        (∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ + r ≤ Θ₁.degree (.inr ℓ) + n) ∧
        (∀ j : Fin s, Θ₂.degree (.inl j) = n - r) ∧
        (∀ ℓ : Fin k, ρ ℓ - symbolOcc L ℓ + s ≤ Θ₂.degree (.inr ℓ) + n) ∧
        (∀ ℓ : Fin k, Θ₁.degree (.inr ℓ) + Θ₂.degree (.inr ℓ) ≤ ρ ℓ - symbolOcc L ℓ) := by
  rw [hasAuxSubgraph_iff_exists_matrices]
  constructor
  · rintro ⟨A₁, A₂, hA₁, hA₂, hrowI, hrowJ, hsumK, hlowI, hlowJ⟩
    obtain ⟨Θ₁, hΘ₁, hmult₁⟩ :=
      (exists_isSpanningSubgraph_ofBiadjMatrix_iff (auxRowAdj L) A₁).mpr hA₁
    obtain ⟨Θ₂, hΘ₂, hmult₂⟩ :=
      (exists_isSpanningSubgraph_ofBiadjMatrix_iff (auxColAdj L) A₂).mpr hA₂
    refine ⟨Θ₁, Θ₂, hΘ₁, hΘ₂,
      fun i ↦ by
        rw [degree_of_isSpanningSubgraph_ofBiadjMatrix_inl hΘ₁ i]
        simpa [hmult₁] using hrowI i,
      fun ℓ ↦ by
        rw [degree_of_isSpanningSubgraph_ofBiadjMatrix_inr hΘ₁ ℓ]
        simpa [hmult₁] using hlowI ℓ,
      fun j ↦ by
        rw [degree_of_isSpanningSubgraph_ofBiadjMatrix_inl hΘ₂ j]
        simpa [hmult₂] using hrowJ j,
      fun ℓ ↦ by
        rw [degree_of_isSpanningSubgraph_ofBiadjMatrix_inr hΘ₂ ℓ]
        simpa [hmult₂] using hlowJ ℓ,
      fun ℓ ↦ by
        rw [degree_of_isSpanningSubgraph_ofBiadjMatrix_inr hΘ₁ ℓ,
          degree_of_isSpanningSubgraph_ofBiadjMatrix_inr hΘ₂ ℓ]
        simpa [hmult₁, hmult₂] using hsumK ℓ⟩
  · rintro ⟨Θ₁, Θ₂, hΘ₁, hΘ₂, hdegI, hlowI, hdegJ, hlowJ, hsumK⟩
    refine ⟨Matrix.of fun i ℓ ↦ Θ₁.edgeMultiplicity (.inl i) (.inr ℓ),
      Matrix.of fun j ℓ ↦ Θ₂.edgeMultiplicity (.inl j) (.inr ℓ),
      fun i ℓ ↦ edgeMultiplicity_le_of_isSpanningSubgraph_ofBiadjMatrix hΘ₁ i ℓ,
      fun j ℓ ↦ edgeMultiplicity_le_of_isSpanningSubgraph_ofBiadjMatrix hΘ₂ j ℓ,
      fun i ↦ by simpa [degree_of_isSpanningSubgraph_ofBiadjMatrix_inl hΘ₁ i] using hdegI i,
      fun j ↦ by simpa [degree_of_isSpanningSubgraph_ofBiadjMatrix_inl hΘ₂ j] using hdegJ j,
      fun ℓ ↦ by simpa [degree_of_isSpanningSubgraph_ofBiadjMatrix_inr hΘ₁ ℓ,
        degree_of_isSpanningSubgraph_ofBiadjMatrix_inr hΘ₂ ℓ] using hsumK ℓ,
      fun ℓ ↦ by simpa [degree_of_isSpanningSubgraph_ofBiadjMatrix_inr hΘ₁ ℓ] using hlowI ℓ,
      fun ℓ ↦ by simpa [degree_of_isSpanningSubgraph_ofBiadjMatrix_inr hΘ₂ ℓ] using hlowJ ℓ⟩

end AuxSubgraph

end Papers.arxiv_2201_04793
