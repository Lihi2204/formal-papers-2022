module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Muranov, A. Szczepkowska, V. Vershinin,
   "Homology of weighted path complexes and directed hypergraphs", arXiv:2204.07813,
   https://arxiv.org/abs/2204.07813. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Hypergraph.Basic
public import PaperLib.Combinatorics.Hypergraph.Defs
public import Papers.arxiv_2204_07813.PathComplex
public import Papers.arxiv_2204_07813.WeightedPathHomology
public import Papers.arxiv_2204_07813.WeightedHomotopy
public import Papers.arxiv_2204_07813.DirectedHypergraph

/-!
# Vertex-Weighted Hypergraph Path Homology Functors and Homotopy Invariance

This module formalizes the second half of Section 3 (, Proposition 3.9, Equation (3.2),
Lemma 3.10, and Theorem 3.11) of Muranov, Szczepkowska, and Vershinin (`arXiv:2204.07813`)
under standard Lean axioms:

1. **Path complex functors `\mathfrak{C}`, `\mathfrak{B}`, `\mathfrak{H}^2 \circ \mathfrak{E}`
   and their vertex-weighted counterparts `\mathfrak{C}^v`, `\mathfrak{B}^v`,
   `[\mathfrak{H}^2 \circ \mathfrak{E}]^v`**:
   - `DirectedHypergraph.toChoicePathComplex` (`\mathfrak{C}(G)`),
   - `DirectedHypergraph.toBoldPathComplex` (`\mathfrak{B}(G)`),
   - `DirectedHypergraph.toUndirectedHypergraph` (`\mathfrak{E}(G)`),
     `hypergraphDensityTwoPathComplex` (`\mathfrak{H}^2(H)`), and
     `DirectedHypergraph.toDensityTwoPathComplex` (`(\mathfrak{H}^2 \circ \mathfrak{E})(G)`),
   - `WeightedDirectedHypergraph.toChoiceWeightedPathComplex`,
     `WeightedDirectedHypergraph.toBoldWeightedPathComplex`,
     `WeightedDirectedHypergraph.toDensityTwoWeightedPathComplex`,
   - `VertexWeightedHom.mapChoiceWeightedPathComplex`,
     `VertexWeightedHom.mapBoldWeightedPathComplex`,
     `VertexWeightedHom.mapDensityTwoWeightedPathComplex`, and `proposition_3_9`.
2. **Vertex-weighted path homology theories (Equation (3.2))**:
   - `choiceVertexWeightedHomology` (`H_*^{\mathbf{c/v}}`),
   - `boldVertexWeightedHomology` (`H_*^{\mathbf{b/v}}`),
   - `densityTwoVertexWeightedHomology` (`H_*^{2/v}`), together with induced homomorphisms.
3. **Cylinder and box-product comparison**:
   - Canonical inclusion `WeightedDirectedHypergraph.iotaVertexWeighted` for `\mathfrak{C}^v`,
     the sharp isomorphism `lemma_3_10_i` when all origin/end vertex sets are singletons
     (plus naturality `lemma_3_10_i_natural` and a concrete finite counterexample when a
     hyperedge end has size at least `2`),
   - Inclusion `WeightedDirectedHypergraph.lambdaVertexWeighted` (`\lambda^v`, `lemma_3_10_ii`),
   - Inclusion `WeightedDirectedHypergraph.muVertexWeighted` (`\mu^v`, `lemma_3_10_iii`).
4. **Homotopy invariance**:
   - `theorem_3_11_choice`, `theorem_3_11_bold`, `theorem_3_11_densityTwo`, and `theorem_3_11`.

## Main declarations

- `Papers.arxiv_2204_07813.DirectedHypergraph.toChoicePathComplex`
- `Papers.arxiv_2204_07813.DirectedHypergraph.toBoldPathComplex`
- `Papers.arxiv_2204_07813.DirectedHypergraph.toUndirectedHypergraph`
- `Papers.arxiv_2204_07813.hypergraphDensityTwoPathComplex`
- `Papers.arxiv_2204_07813.DirectedHypergraph.toDensityTwoPathComplex`
- `Papers.arxiv_2204_07813.WeightedDirectedHypergraph.toChoiceWeightedPathComplex`
- `Papers.arxiv_2204_07813.WeightedDirectedHypergraph.toBoldWeightedPathComplex`
- `Papers.arxiv_2204_07813.WeightedDirectedHypergraph.toDensityTwoWeightedPathComplex`
- `Papers.arxiv_2204_07813.proposition_3_9`
- `Papers.arxiv_2204_07813.choiceVertexWeightedHomology`,
  `Papers.arxiv_2204_07813.boldVertexWeightedHomology`,
  `Papers.arxiv_2204_07813.densityTwoVertexWeightedHomology`
- `Papers.arxiv_2204_07813.lemma_3_10_i`, `Papers.arxiv_2204_07813.lemma_3_10_ii`,
  `Papers.arxiv_2204_07813.lemma_3_10_iii`
- `Papers.arxiv_2204_07813.theorem_3_11_choice`,
  `Papers.arxiv_2204_07813.theorem_3_11_bold`,
  `Papers.arxiv_2204_07813.theorem_3_11_densityTwo`,
  `Papers.arxiv_2204_07813.theorem_3_11`
-/

@[expose] public section

namespace Papers.arxiv_2204_07813

universe u v

open CategoryTheory

section CylinderFunctoriality

private lemma mapElemPath_sum_map_cylBridge {V W : Type*} (f : V → W) {m : ℕ}
    (p : ElemPath V m) (k : Fin (m + 1)) :
    mapElemPath (Sum.map f f) (PathComplex.cylBridge p k) =
      PathComplex.cylBridge (mapElemPath f p) k := by
  ext j
  simp only [mapElemPath_apply]
  by_cases hj : j.val ≤ k.val
  · rw [PathComplex.cylBridge_of_le p k hj, PathComplex.cylBridge_of_le (mapElemPath f p) k hj]
    rfl
  · have hj' : k.val < j.val := Nat.lt_of_not_ge hj
    rw [PathComplex.cylBridge_of_gt p k hj', PathComplex.cylBridge_of_gt (mapElemPath f p) k hj']
    rfl

/-- Functorial action of the cylinder construction `\Pi \mapsto \Pi^\uparrow` on morphisms of
path complexes. -/
def PathComplex.Hom.cylinder {V W : Type*} {P : PathComplex V} {Q : PathComplex W}
    (f : PathComplex.Hom P Q) : PathComplex.Hom P.cylinder Q.cylinder where
  toFun := Sum.map f.toFun f.toFun
  map_path {n q} hq := by
    rcases hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨m, p, k, hp, hm, hq⟩
    · exact PathComplex.inl_mem_cylinderPaths Q (f.map_path hp)
    · exact PathComplex.inr_mem_cylinderPaths Q (f.map_path hp)
    · subst hm
      have hq_eq : q = PathComplex.cylBridge p k := funext hq
      subst hq_eq
      rw [mapElemPath_sum_map_cylBridge]
      exact PathComplex.cylBridge_mem_cylinderPaths Q (f.map_path hp) k

/-- Functorial action of the weighted cylinder construction
`\Pi^\delta \mapsto {\Pi^\uparrow}^\delta` on morphisms of weighted path complexes. -/
def WeightedPathComplex.Hom.cylinder {V W R : Type*} [CommRing R]
    {P : WeightedPathComplex V R} {Q : WeightedPathComplex W R}
    (f : WeightedPathComplex.Hom P Q) :
    WeightedPathComplex.Hom P.cylinder Q.cylinder where
  toHom := f.toHom.cylinder
  weight_comp x := by cases x <;> exact f.weight_comp _

end CylinderFunctoriality

section PathComplexFunctors

namespace DirectedHypergraph

/-! ### The choice path complex functor `\mathfrak{C}` -/

/-- The path complex `\mathfrak{C}(G) = (V, P_G^c)` associated to a directed hypergraph `G`:
an elementary path `(i_0 \dots i_n)` belongs to `P_G^c` iff for every step `k`, either
`i_k = i_{k+1}` or there exists a directed hyperedge `e = (A \to B) \in E_G` with `i_k \in A`
and `i_{k+1} \in B`. -/
def toChoicePathComplex {V : Type*} [Fintype V] (G : DirectedHypergraph V) : PathComplex V where
  paths n :=
    { p | ∀ k : Fin n, p k.castSucc = p k.succ ∨
        ∃ e ∈ G.edges, p k.castSucc ∈ e.1 ∧ p k.succ ∈ e.2 }
  singleton_mem _ k := Fin.elim0 k
  init_mem hp k := by simpa [Fin.init] using hp k.castSucc
  tail_mem hp k := by simpa [Fin.tail] using hp k.succ

/-- Membership characterization for elementary paths in `\mathfrak{C}(G)`. -/
@[simp, grind =]
lemma mem_toChoicePathComplex_paths {V : Type*} [Fintype V] (G : DirectedHypergraph V)
    {n : ℕ} (p : ElemPath V n) :
    p ∈ G.toChoicePathComplex.paths n ↔
      ∀ k : Fin n, p k.castSucc = p k.succ ∨
        ∃ e ∈ G.edges, p k.castSucc ∈ e.1 ∧ p k.succ ∈ e.2 :=
  Iff.rfl

/-- Functorial action `\mathfrak{C}(f) : \mathfrak{C}(G) \to \mathfrak{C}(H)` of a morphism
`f : G \to H` of directed hypergraphs. -/
def Hom.mapChoicePathComplex {V W : Type*} [Fintype V] [Fintype W]
    {G : DirectedHypergraph V} {H : DirectedHypergraph W} (f : Hom G H) :
    PathComplex.Hom G.toChoicePathComplex H.toChoicePathComplex where
  toFun := f.toVertex
  map_path {n p} hp k := by
    rcases hp k with heq | ⟨e, he, h1, h2⟩
    · exact Or.inl (congrArg f.toVertex heq)
    · exact Or.inr ⟨(f.toVertex '' e.1, f.toVertex '' e.2), f.image_mem_edges he,
        ⟨p k.castSucc, h1, rfl⟩, ⟨p k.succ, h2, rfl⟩⟩

/-! ### The bold path complex functor `\mathfrak{B}` -/

/-- Membership predicate for elementary paths in `\mathfrak{B}(G)`: either `p` lies wholly
inside the origin `A` or wholly inside the end `B` of some directed hyperedge `(A \to B) \in E_G`,
or `p` decomposes along a chain `(A_0 \to B_0), \dots, (A_r \to B_r)` with
`B_m \cap A_{m+1} \ne \emptyset` and strictly increasing jump indices `s_0 < \dots < s_r < n`. -/
def BoldPathMem {V : Type*} [Fintype V] (G : DirectedHypergraph V) {n : ℕ}
    (p : ElemPath V n) : Prop :=
  (∃ e ∈ G.edges, (∀ j : Fin (n + 1), p j ∈ e.1) ∨ (∀ j : Fin (n + 1), p j ∈ e.2)) ∨
  (∃ (r : ℕ) (e : Fin (r + 1) → G.edges) (s : Fin (r + 1) → Fin n),
    StrictMono s ∧
    (∀ m : Fin r, ((e m.castSucc).1.2 ∩ (e m.succ).1.1).Nonempty) ∧
    (∀ j : Fin (n + 1), j.val ≤ (s 0).val → p j ∈ (e 0).1.1) ∧
    (∀ (m : Fin r) (j : Fin (n + 1)),
      (s m.castSucc).val < j.val → j.val ≤ (s m.succ).val →
        p j ∈ (e m.castSucc).1.2 ∩ (e m.succ).1.1) ∧
    (∀ j : Fin (n + 1), (s (Fin.last r)).val < j.val → p j ∈ (e (Fin.last r)).1.2))

/-- Singleton paths belong to `\mathfrak{B}(G)`. -/
lemma boldPathMem_singleton {V : Type*} [Fintype V] (G : DirectedHypergraph V) (v : V) :
    BoldPathMem G (fun _ : Fin 1 ↦ v) := by
  rcases G.cover_vertices v with ⟨e, he, hv1 | hv2⟩
  · exact Or.inl ⟨e, he, Or.inl fun _ ↦ hv1⟩
  · exact Or.inl ⟨e, he, Or.inr fun _ ↦ hv2⟩

/-- Front truncation `Fin.init` preserves membership in `\mathfrak{B}(G)`. -/
lemma boldPathMem_init {V : Type*} [Fintype V] (G : DirectedHypergraph V)
    {n : ℕ} {p : ElemPath V (n + 1)} (hp : BoldPathMem G p) :
    BoldPathMem G (Fin.init p) := by
  rcases hp with ⟨e, he, h1 | h2⟩ | ⟨r, e, s, hs_mono, hinter, hfirst, hmid, hlast⟩
  · exact Or.inl ⟨e, he, Or.inl fun j ↦ h1 j.castSucc⟩
  · exact Or.inl ⟨e, he, Or.inr fun j ↦ h2 j.castSucc⟩
  · by_cases hsn : (s (Fin.last r)).val < n
    · refine Or.inr ⟨r, e, fun k ↦
        ⟨(s k).val, Nat.lt_of_le_of_lt (hs_mono.monotone (Fin.le_last k)) hsn⟩,
        fun _ _ hab ↦ hs_mono hab, hinter, fun j hj ↦ hfirst j.castSucc hj,
        fun m j hj1 hj2 ↦ hmid m j.castSucc hj1 hj2, fun j hj ↦ hlast j.castSucc hj⟩
    · have hsn_eq : (s (Fin.last r)).val = n := by have := (s (Fin.last r)).isLt; omega
      cases r with
      | zero =>
        refine Or.inl ⟨(e 0).1, (e 0).2, Or.inl fun j ↦ hfirst j.castSucc ?_⟩
        have hjlt := j.isLt
        change j.val ≤ (s (Fin.last 0)).val; omega
      | succ r' =>
        refine Or.inr ⟨r', fun k ↦ e k.castSucc,
          fun k ↦ ⟨(s k.castSucc).val, by have := hs_mono (Fin.castSucc_lt_last k); omega⟩,
          fun _ _ hab ↦ hs_mono (Fin.castSucc_lt_castSucc_iff.mpr hab),
          fun m ↦ hinter m.castSucc, fun j hj ↦ hfirst j.castSucc hj,
          fun m j hj1 hj2 ↦ hmid m.castSucc j.castSucc hj1 hj2, ?_⟩
        intro j hj
        have h2 : j.castSucc.val ≤ (s (Fin.last r').succ).val := by
          have hlast_eq : (Fin.last r').succ = Fin.last (r' + 1) := Fin.succ_last r'
          have hjlt := j.isLt
          rw [hlast_eq, hsn_eq]; simp only [Fin.val_castSucc]; omega
        exact (hmid (Fin.last r') j.castSucc hj h2).1

/-- Back truncation `Fin.tail` preserves membership in `\mathfrak{B}(G)`. -/
lemma boldPathMem_tail {V : Type*} [Fintype V] (G : DirectedHypergraph V)
    {n : ℕ} {p : ElemPath V (n + 1)} (hp : BoldPathMem G p) :
    BoldPathMem G (Fin.tail p) := by
  rcases hp with ⟨e, he, h1 | h2⟩ | ⟨r, e, s, hs_mono, hinter, hfirst, hmid, hlast⟩
  · exact Or.inl ⟨e, he, Or.inl fun j ↦ h1 j.succ⟩
  · exact Or.inl ⟨e, he, Or.inr fun j ↦ h2 j.succ⟩
  · by_cases hs0 : 0 < (s 0).val
    · refine Or.inr ⟨r, e, fun k ↦ ⟨(s k).val - 1, by have := (s k).isLt; omega⟩,
        fun a b hab ↦ by
          have := hs_mono.monotone (Fin.zero_le a); have := hs_mono hab
          change (s a).val - 1 < (s b).val - 1; omega,
        hinter,
        fun j hj ↦ hfirst j.succ
          (by change j.val ≤ (s 0).val - 1 at hj; simp only [Fin.val_succ]; omega),
        fun m j hj1 hj2 ↦ hmid m j.succ
          (by have := hs_mono.monotone (Fin.zero_le m.castSucc)
              change (s m.castSucc).val - 1 < j.val at hj1; simp only [Fin.val_succ]; omega)
          (by have := hs_mono.monotone (Fin.zero_le m.succ)
              change j.val ≤ (s m.succ).val - 1 at hj2; simp only [Fin.val_succ]; omega),
        fun j hj ↦ hlast j.succ
          (by have := hs_mono.monotone (Fin.zero_le (Fin.last r))
              change (s (Fin.last r)).val - 1 < j.val at hj; simp only [Fin.val_succ]; omega)⟩
    · have hs0_eq : (s 0).val = 0 := by omega
      cases r with
      | zero =>
        refine Or.inl ⟨(e 0).1, (e 0).2, Or.inr fun j ↦ hlast j.succ ?_⟩
        change (s (Fin.last 0)).val < j.val + 1
        have h0 : Fin.last 0 = (0 : Fin 1) := rfl; rw [h0]; omega
      | succ r' =>
        refine Or.inr ⟨r', fun k ↦ e k.succ,
          fun k ↦ ⟨(s k.succ).val - 1, by
            have := hs_mono (Fin.succ_pos k); have := (s k.succ).isLt; omega⟩,
          fun a b hab ↦ by
            have := hs_mono (Fin.succ_pos a); have := hs_mono (Fin.succ_lt_succ_iff.mpr hab)
            change (s a.succ).val - 1 < (s b.succ).val - 1; omega,
          fun m ↦ hinter m.succ,
          fun j hj ↦ (hmid 0 j.succ
            (by change (s 0).val < j.val + 1; omega)
            (by have := hs_mono (Fin.succ_pos 0)
                change j.val ≤ (s (0 : Fin (r' + 1)).succ).val - 1 at hj
                change j.val + 1 ≤ (s (0 : Fin (r' + 1)).succ).val; omega)).2,
          fun m j hj1 hj2 ↦ hmid m.succ j.succ
            (by have := hs_mono (Fin.succ_pos m.castSucc)
                change (s m.castSucc.succ).val - 1 < j.val at hj1
                rw [show m.castSucc.succ = m.succ.castSucc from Fin.ext rfl] at hj1
                simp only [Fin.val_succ]; omega)
            (by have := hs_mono (Fin.succ_pos m.succ)
                change j.val ≤ (s m.succ.succ).val - 1 at hj2
                simp only [Fin.val_succ]; omega),
          fun j hj ↦ hlast j.succ (by
            have := hs_mono (Fin.succ_pos (Fin.last r'))
            have hlast_eq : (Fin.last r').succ = Fin.last (r' + 1) := Fin.succ_last r'
            change (s (Fin.last r').succ).val - 1 < j.val at hj
            rw [hlast_eq] at hj; simp only [Fin.val_succ]; omega)⟩

/-- The bold path complex `\mathfrak{B}(G) = (V, P_G^b)` associated to a directed hypergraph
`G`. -/
def toBoldPathComplex {V : Type*} [Fintype V] (G : DirectedHypergraph V) : PathComplex V where
  paths _ := { p | BoldPathMem G p }
  singleton_mem := boldPathMem_singleton G
  init_mem hp := boldPathMem_init G hp
  tail_mem hp := boldPathMem_tail G hp

/-- Membership characterization for elementary paths in `\mathfrak{B}(G)`. -/
@[simp]
lemma mem_toBoldPathComplex_paths {V : Type*} [Fintype V] (G : DirectedHypergraph V)
    {n : ℕ} (p : ElemPath V n) :
    p ∈ G.toBoldPathComplex.paths n ↔ BoldPathMem G p :=
  Iff.rfl

/-- Functorial action `\mathfrak{B}(f) : \mathfrak{B}(G) \to \mathfrak{B}(H)` of a morphism
`f : G \to H` of directed hypergraphs. -/
def Hom.mapBoldPathComplex {V W : Type*} [Fintype V] [Fintype W]
    {G : DirectedHypergraph V} {H : DirectedHypergraph W} (f : Hom G H) :
    PathComplex.Hom G.toBoldPathComplex H.toBoldPathComplex where
  toFun := f.toVertex
  map_path {n p} hp := by
    have hmem : ∀ {e : G.edges} {x : V},
        (x ∈ e.1.1 → f.toVertex x ∈ (f.toEdge e).1.1) ∧
        (x ∈ e.1.2 → f.toVertex x ∈ (f.toEdge e).1.2) := fun {e x} ↦ by
      rw [f.toEdge_val]; exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun hx ↦ ⟨x, hx, rfl⟩⟩
    rcases hp with ⟨e, he, h1 | h2⟩ | ⟨r, e, s, hs_mono, hinter, hfirst, hmid, hlast⟩
    · exact Or.inl ⟨(f.toEdge ⟨e, he⟩).1, (f.toEdge ⟨e, he⟩).2, Or.inl fun j ↦ hmem.1 (h1 j)⟩
    · exact Or.inl ⟨(f.toEdge ⟨e, he⟩).1, (f.toEdge ⟨e, he⟩).2, Or.inr fun j ↦ hmem.2 (h2 j)⟩
    · refine Or.inr ⟨r, fun k ↦ f.toEdge (e k), s, hs_mono,
        fun m ↦ let ⟨x, hx1, hx2⟩ := hinter m; ⟨f.toVertex x, hmem.2 hx1, hmem.1 hx2⟩,
        fun j hj ↦ hmem.1 (hfirst j hj),
        fun m j hj1 hj2 ↦ let h := hmid m j hj1 hj2; ⟨hmem.2 h.1, hmem.1 h.2⟩,
        fun j hj ↦ hmem.2 (hlast j hj)⟩

/-! ### The forgetful hypergraph functor `\mathfrak{E}` and density-two functor `\mathfrak{H}^2` -/

/-- The underlying undirected hypergraph `\mathfrak{E}(G) = (V, E^e)` of a directed hypergraph
`G = (V, E)`, whose hyperedges are the unions `A \cup B` for `(A \to B) \in E`. -/
def toUndirectedHypergraph {V : Type*} [Fintype V] (G : DirectedHypergraph V) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := { C | ∃ e ∈ G.edges, C = e.1 ∪ e.2 }
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

end DirectedHypergraph

/-- The path complex of density two `\mathfrak{H}^2(H) = (V, P_H^2)` associated to an
undirected hypergraph `H` on vertex type `V`: an elementary path `(i_0 \dots i_n)` lies in `P_H^2`
iff every two consecutive vertices `i_k, i_{k+1}` belong to a common hyperedge `C \in E(H)`. -/
def hypergraphDensityTwoPathComplex {V : Type*} (H : Hypergraph V) : PathComplex V where
  paths n :=
    { p | ∀ k : Fin n, ∃ C ∈ H.edgeSet, p k.castSucc ∈ C ∧ p k.succ ∈ C }
  singleton_mem _ k := Fin.elim0 k
  init_mem hp k := by simpa [Fin.init] using hp k.castSucc
  tail_mem hp k := by simpa [Fin.tail] using hp k.succ

/-- Membership characterization for elementary paths in `\mathfrak{H}^2(H)`. -/
@[simp, grind =]
lemma mem_hypergraphDensityTwoPathComplex_paths {V : Type*} (H : Hypergraph V)
    {n : ℕ} (p : ElemPath V n) :
    p ∈ (hypergraphDensityTwoPathComplex H).paths n ↔
      ∀ k : Fin n, ∃ C ∈ H.edgeSet, p k.castSucc ∈ C ∧ p k.succ ∈ C :=
  Iff.rfl

namespace DirectedHypergraph

/-- The composite path complex `(\mathfrak{H}^2 \circ \mathfrak{E})(G)` of a directed
hypergraph `G`. -/
def toDensityTwoPathComplex {V : Type*} [Fintype V] (G : DirectedHypergraph V) : PathComplex V :=
  hypergraphDensityTwoPathComplex G.toUndirectedHypergraph

/-- Membership characterization for elementary paths in `(\mathfrak{H}^2 \circ \mathfrak{E})(G)`. -/
@[simp]
lemma mem_toDensityTwoPathComplex_paths {V : Type*} [Fintype V] (G : DirectedHypergraph V)
    {n : ℕ} (p : ElemPath V n) :
    p ∈ G.toDensityTwoPathComplex.paths n ↔
      ∀ k : Fin n, ∃ e ∈ G.edges, p k.castSucc ∈ e.1 ∪ e.2 ∧ p k.succ ∈ e.1 ∪ e.2 :=
  ⟨fun h k ↦ by rcases h k with ⟨_, ⟨e, he, rfl⟩, h1, h2⟩; exact ⟨e, he, h1, h2⟩,
   fun h k ↦ by rcases h k with ⟨e, he, h1, h2⟩; exact ⟨_, ⟨e, he, rfl⟩, h1, h2⟩⟩

/-- Functorial action `(\mathfrak{H}^2 \circ \mathfrak{E})(f)` of a morphism `f : G \to H` of
directed hypergraphs. -/
def Hom.mapDensityTwoPathComplex {V W : Type*} [Fintype V] [Fintype W]
    {G : DirectedHypergraph V} {H : DirectedHypergraph W} (f : Hom G H) :
    PathComplex.Hom G.toDensityTwoPathComplex H.toDensityTwoPathComplex where
  toFun := f.toVertex
  map_path {n p} hp := by
    rw [mem_toDensityTwoPathComplex_paths] at hp ⊢
    intro k
    rcases hp k with ⟨e, he, h1, h2⟩
    refine ⟨(f.toVertex '' e.1, f.toVertex '' e.2), f.image_mem_edges he, ?_, ?_⟩
    · rw [← Set.image_union]; exact ⟨p k.castSucc, h1, rfl⟩
    · rw [← Set.image_union]; exact ⟨p k.succ, h2, rfl⟩

end DirectedHypergraph

end PathComplexFunctors

section WeightedFunctorsAndProp39

namespace WeightedDirectedHypergraph

/-- The vertex-weighted choice path complex `\mathfrak{C}^v(G^\delta)`. -/
def toChoiceWeightedPathComplex {V R : Type*} [Fintype V] [CommRing R]
    (G : WeightedDirectedHypergraph V R) : WeightedPathComplex V R where
  toPathComplex := G.toDirectedHypergraph.toChoicePathComplex
  weight := G.weight

/-- The vertex-weighted bold path complex `\mathfrak{B}^v(G^\delta)`. -/
def toBoldWeightedPathComplex {V R : Type*} [Fintype V] [CommRing R]
    (G : WeightedDirectedHypergraph V R) : WeightedPathComplex V R where
  toPathComplex := G.toDirectedHypergraph.toBoldPathComplex
  weight := G.weight

/-- The vertex-weighted density-two path complex
`[\mathfrak{H}^2 \circ \mathfrak{E}]^v(G^\delta)`. -/
def toDensityTwoWeightedPathComplex {V R : Type*} [Fintype V] [CommRing R]
    (G : WeightedDirectedHypergraph V R) : WeightedPathComplex V R where
  toPathComplex := G.toDirectedHypergraph.toDensityTwoPathComplex
  weight := G.weight

end WeightedDirectedHypergraph

namespace VertexWeightedHom

/-- Proposition 3.9 (, `\mathfrak{C}^v`): induced morphism of weighted path
complexes `\mathfrak{C}^v(f) : \mathfrak{C}^v(G^\delta) \to \mathfrak{C}^v(H^\delta)`. -/
def mapChoiceWeightedPathComplex {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    (f : VertexWeightedHom G H) :
    WeightedPathComplex.Hom G.toChoiceWeightedPathComplex H.toChoiceWeightedPathComplex where
  toHom := f.toHom.mapChoicePathComplex
  weight_comp := f.vertex_weighted

@[simp]
lemma mapChoiceWeightedPathComplex_id {V R : Type*} [Fintype V] [CommRing R]
    (G : WeightedDirectedHypergraph V R) :
    (VertexWeightedHom.id G).mapChoiceWeightedPathComplex =
      WeightedPathComplex.Hom.id G.toChoiceWeightedPathComplex := by ext; rfl

@[simp]
lemma mapChoiceWeightedPathComplex_comp {U V W R : Type*} [Fintype U] [Fintype V] [Fintype W]
    [CommRing R] {G : WeightedDirectedHypergraph U R} {H : WeightedDirectedHypergraph V R}
    {K : WeightedDirectedHypergraph W R} (g : VertexWeightedHom H K) (f : VertexWeightedHom G H) :
    (g.comp f).mapChoiceWeightedPathComplex =
      g.mapChoiceWeightedPathComplex.comp f.mapChoiceWeightedPathComplex := by ext; rfl

/-- Proposition 3.9 (, `\mathfrak{B}^v`): induced morphism of weighted path
complexes `\mathfrak{B}^v(f) : \mathfrak{B}^v(G^\delta) \to \mathfrak{B}^v(H^\delta)`. -/
def mapBoldWeightedPathComplex {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    (f : VertexWeightedHom G H) :
    WeightedPathComplex.Hom G.toBoldWeightedPathComplex H.toBoldWeightedPathComplex where
  toHom := f.toHom.mapBoldPathComplex
  weight_comp := f.vertex_weighted

@[simp]
lemma mapBoldWeightedPathComplex_id {V R : Type*} [Fintype V] [CommRing R]
    (G : WeightedDirectedHypergraph V R) :
    (VertexWeightedHom.id G).mapBoldWeightedPathComplex =
      WeightedPathComplex.Hom.id G.toBoldWeightedPathComplex := by ext; rfl

@[simp]
lemma mapBoldWeightedPathComplex_comp {U V W R : Type*} [Fintype U] [Fintype V] [Fintype W]
    [CommRing R] {G : WeightedDirectedHypergraph U R} {H : WeightedDirectedHypergraph V R}
    {K : WeightedDirectedHypergraph W R} (g : VertexWeightedHom H K) (f : VertexWeightedHom G H) :
    (g.comp f).mapBoldWeightedPathComplex =
      g.mapBoldWeightedPathComplex.comp f.mapBoldWeightedPathComplex := by ext; rfl

/-- Proposition 3.9 (, `[\mathfrak{H}^2 \circ \mathfrak{E}]^v`): induced morphism
of weighted path complexes
`[\mathfrak{H}^2 \circ \mathfrak{E}]^v(f) : [\mathfrak{H}^2 \circ \mathfrak{E}]^v(G^\delta) \to
[\mathfrak{H}^2 \circ \mathfrak{E}]^v(H^\delta)`. -/
def mapDensityTwoWeightedPathComplex {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    (f : VertexWeightedHom G H) :
    WeightedPathComplex.Hom G.toDensityTwoWeightedPathComplex
      H.toDensityTwoWeightedPathComplex where
  toHom := f.toHom.mapDensityTwoPathComplex
  weight_comp := f.vertex_weighted

@[simp]
lemma mapDensityTwoWeightedPathComplex_id {V R : Type*} [Fintype V] [CommRing R]
    (G : WeightedDirectedHypergraph V R) :
    (VertexWeightedHom.id G).mapDensityTwoWeightedPathComplex =
      WeightedPathComplex.Hom.id G.toDensityTwoWeightedPathComplex := by ext; rfl

@[simp]
lemma mapDensityTwoWeightedPathComplex_comp {U V W R : Type*} [Fintype U] [Fintype V] [Fintype W]
    [CommRing R] {G : WeightedDirectedHypergraph U R} {H : WeightedDirectedHypergraph V R}
    {K : WeightedDirectedHypergraph W R} (g : VertexWeightedHom H K) (f : VertexWeightedHom G H) :
    (g.comp f).mapDensityTwoWeightedPathComplex =
      g.mapDensityTwoWeightedPathComplex.comp f.mapDensityTwoWeightedPathComplex := by ext; rfl

end VertexWeightedHom

/-- Proposition 3.9: `\mathfrak{C}^v`, `\mathfrak{B}^v`, and
`[\mathfrak{H}^2 \circ \mathfrak{E}]^v` define functors from the category `\mathcal{DH}^v` of
vertex-weighted directed hypergraphs to the category `\mathcal{P}^\delta` of weighted path
complexes. -/
theorem proposition_3_9 {U V W R : Type*} [Fintype U] [Fintype V] [Fintype W] [CommRing R]
    (G : WeightedDirectedHypergraph U R) (H : WeightedDirectedHypergraph V R)
    (K : WeightedDirectedHypergraph W R)
    (f : VertexWeightedHom G H) (g : VertexWeightedHom H K) :
    ((VertexWeightedHom.id G).mapChoiceWeightedPathComplex =
        WeightedPathComplex.Hom.id G.toChoiceWeightedPathComplex ∧
      (g.comp f).mapChoiceWeightedPathComplex =
        g.mapChoiceWeightedPathComplex.comp f.mapChoiceWeightedPathComplex) ∧
    ((VertexWeightedHom.id G).mapBoldWeightedPathComplex =
        WeightedPathComplex.Hom.id G.toBoldWeightedPathComplex ∧
      (g.comp f).mapBoldWeightedPathComplex =
        g.mapBoldWeightedPathComplex.comp f.mapBoldWeightedPathComplex) ∧
    ((VertexWeightedHom.id G).mapDensityTwoWeightedPathComplex =
        WeightedPathComplex.Hom.id G.toDensityTwoWeightedPathComplex ∧
      (g.comp f).mapDensityTwoWeightedPathComplex =
        g.mapDensityTwoWeightedPathComplex.comp f.mapDensityTwoWeightedPathComplex) :=
  ⟨⟨VertexWeightedHom.mapChoiceWeightedPathComplex_id G,
      VertexWeightedHom.mapChoiceWeightedPathComplex_comp g f⟩,
   ⟨VertexWeightedHom.mapBoldWeightedPathComplex_id G,
      VertexWeightedHom.mapBoldWeightedPathComplex_comp g f⟩,
   ⟨VertexWeightedHom.mapDensityTwoWeightedPathComplex_id G,
      VertexWeightedHom.mapDensityTwoWeightedPathComplex_comp g f⟩⟩

/-! ### Vertex-weighted homology groups (Equation (3.2)) -/

/-- Weighted path homology
`H_n^{\mathbf{c/v}}(G^\delta) := H_n^{\mathbf{w}}(\mathfrak{C}^v(G^\delta))`
(Equation (3.2)). -/
noncomputable def choiceVertexWeightedHomology {V : Type u} {R : Type v} [Fintype V] [CommRing R]
    (G : WeightedDirectedHypergraph V R) (n : ℕ) : ModuleCat.{max u v, v} R :=
  weightedPathHomology G.toChoiceWeightedPathComplex n

/-- Induced homomorphism
`f_*^v : H_n^{\mathbf{c/v}}(G^\delta) \to H_n^{\mathbf{c/v}}(H^\delta)`. -/
noncomputable def choiceVertexWeightedHomologyMap {V W : Type u} {R : Type v}
    [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    (f : VertexWeightedHom G H) (n : ℕ) :
    choiceVertexWeightedHomology G n ⟶ choiceVertexWeightedHomology H n :=
  weightedPathHomologyMap f.mapChoiceWeightedPathComplex n

/-- Weighted bold path homology
`H_n^{\mathbf{b/v}}(G^\delta) := H_n^{\mathbf{w}}(\mathfrak{B}^v(G^\delta))` (Equation (3.2)). -/
noncomputable def boldVertexWeightedHomology {V : Type u} {R : Type v} [Fintype V] [CommRing R]
    (G : WeightedDirectedHypergraph V R) (n : ℕ) : ModuleCat.{max u v, v} R :=
  weightedPathHomology G.toBoldWeightedPathComplex n

/-- Induced homomorphism
`f_*^v : H_n^{\mathbf{b/v}}(G^\delta) \to H_n^{\mathbf{b/v}}(H^\delta)`. -/
noncomputable def boldVertexWeightedHomologyMap {V W : Type u} {R : Type v}
    [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    (f : VertexWeightedHom G H) (n : ℕ) :
    boldVertexWeightedHomology G n ⟶ boldVertexWeightedHomology H n :=
  weightedPathHomologyMap f.mapBoldWeightedPathComplex n

/-- Weighted non-directed path homology of density two
`H_n^{2/v}(G^\delta) := H_n^{\mathbf{w}}([\mathfrak{H}^2 \circ \mathfrak{E}]^v(G^\delta))`
(Equation (3.2)). -/
noncomputable def densityTwoVertexWeightedHomology {V : Type u} {R : Type v}
    [Fintype V] [CommRing R] (G : WeightedDirectedHypergraph V R) (n : ℕ) :
    ModuleCat.{max u v, v} R :=
  weightedPathHomology G.toDensityTwoWeightedPathComplex n

/-- Induced homomorphism
`f_*^v : H_n^{2/v}(G^\delta) \to H_n^{2/v}(H^\delta)`. -/
noncomputable def densityTwoVertexWeightedHomologyMap {V W : Type u} {R : Type v}
    [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    (f : VertexWeightedHom G H) (n : ℕ) :
    densityTwoVertexWeightedHomology G n ⟶ densityTwoVertexWeightedHomology H n :=
  weightedPathHomologyMap f.mapDensityTwoWeightedPathComplex n

end WeightedFunctorsAndProp39

section Lemma310

/-! ### Functoriality of `G \mapsto G \Box I_1` -/

/-- Functorial action of `- \Box I_1` on morphisms of directed hypergraphs. -/
def DirectedHypergraph.Hom.boxProdLine1 {V W : Type*} [Fintype V] [Fintype W]
    {G : DirectedHypergraph V} {H : DirectedHypergraph W} (f : DirectedHypergraph.Hom G H) :
    DirectedHypergraph.Hom G.boxProdLine1 H.boxProdLine1 where
  toVertex := Prod.map f.toVertex _root_.id
  toEdge e :=
    ⟨((Prod.map f.toVertex _root_.id) '' e.1.1,
      (Prod.map f.toVertex _root_.id) '' e.1.2), by
      have himg : ∀ (S : Set V) (k : Fin 2),
          (Prod.map f.toVertex _root_.id) '' (S ×ˢ ({k} : Set (Fin 2))) =
            (f.toVertex '' S) ×ˢ ({k} : Set (Fin 2)) := fun S k ↦ by
        ext ⟨w, l⟩
        simp only [Set.mem_image, Set.mem_prod, Set.mem_singleton_iff, Prod.exists,
          Prod.map_apply, id_eq]
        exact ⟨by rintro ⟨a, b, ⟨ha, rfl⟩, hpair⟩; injection hpair with h1 h2
                  exact ⟨⟨a, ha, h1⟩, h2.symm⟩,
               by rintro ⟨⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, l, ⟨ha, rfl⟩, rfl⟩⟩
      rcases e.2 with ⟨A, B, i, hAB, heq⟩ | ⟨A, i, j, hA, hij, heq⟩
      · rw [heq, himg A i, himg B i]
        exact H.prod_singleton_mem_boxProdLine1_edges (f.image_mem_edges hAB) i
      · rw [heq, himg A i, himg A j]
        exact H.step_mem_boxProdLine1_edges
          (hA.elim (fun ⟨B, hAB⟩ ↦ Or.inl ⟨f.toVertex '' B, f.image_mem_edges hAB⟩)
            (fun ⟨B, hBA⟩ ↦ Or.inr ⟨f.toVertex '' B, f.image_mem_edges hBA⟩)) hij⟩
  phi_comp e := by ext <;> rfl

/-- Functorial action of `- \Box I_1` on vertex-weighted morphisms of weighted directed
hypergraphs. -/
def VertexWeightedHom.boxProdLine1 {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    (f : VertexWeightedHom G H) :
    VertexWeightedHom G.boxProdLine1 H.boxProdLine1 where
  toHom := f.toHom.boxProdLine1
  vertex_weighted p := f.vertex_weighted p.1

/-! ### Lemma 3.10(i): `\mathfrak{C}^v` on `G^\delta \Box I_1` vs cylinder -/

private lemma cylBridge_step_rel {V : Type*} {m : ℕ} (p : ElemPath V m) (k : Fin (m + 1))
    (j : Fin (m + 1)) :
    (∃ (j' : Fin m) (i : Fin 2),
      mapElemPath (sumEquivProdFin2 V) (PathComplex.cylBridge p k) j.castSucc =
        (p j'.castSucc, i) ∧
      mapElemPath (sumEquivProdFin2 V) (PathComplex.cylBridge p k) j.succ =
        (p j'.succ, i)) ∨
    (mapElemPath (sumEquivProdFin2 V) (PathComplex.cylBridge p k) j.castSucc = (p k, 0) ∧
     mapElemPath (sumEquivProdFin2 V) (PathComplex.cylBridge p k) j.succ = (p k, 1)) := by
  by_cases hj1 : j.succ.val ≤ k.val
  · have hj0 : j.castSucc.val ≤ k.val := by simp at hj1 ⊢; omega
    have hj1' : j.val + 1 ≤ k.val := hj1
    refine Or.inl ⟨⟨j.val, by omega⟩, 0, ?_, ?_⟩
    · rw [mapElemPath_apply, PathComplex.cylBridge_of_le p k hj0]; rfl
    · rw [mapElemPath_apply, PathComplex.cylBridge_of_le p k hj1]; rfl
  · by_cases hj0 : j.castSucc.val ≤ k.val
    · have hj1' : k.val < j.succ.val := Nat.lt_of_not_ge hj1
      have hjk : j.val = k.val := by simp at hj0 hj1'; omega
      refine Or.inr ⟨?_, ?_⟩
      · rw [mapElemPath_apply, PathComplex.cylBridge_of_le p k hj0,
          show (⟨j.castSucc.val, Nat.lt_of_le_of_lt hj0 k.isLt⟩ : Fin (m + 1)) = k from
            Fin.ext hjk]
        rfl
      · rw [mapElemPath_apply, PathComplex.cylBridge_of_gt p k hj1',
          show (⟨j.succ.val - 1, by omega⟩ : Fin (m + 1)) = k by ext; simp [hjk]]
        rfl
    · have hj0' : k.val < j.castSucc.val := Nat.lt_of_not_ge hj0
      have hj1' : k.val < j.succ.val := Nat.lt_of_not_ge hj1
      have hjm := j.isLt; have hj0'' : k.val < j.val := hj0'
      let j' : Fin m := ⟨j.val - 1, by omega⟩
      refine Or.inl ⟨j', 1, ?_, ?_⟩
      · rw [mapElemPath_apply, PathComplex.cylBridge_of_gt p k hj0']; rfl
      · rw [mapElemPath_apply, PathComplex.cylBridge_of_gt p k hj1',
          show (⟨j.succ.val - 1, by omega⟩ : Fin (m + 1)) = j'.succ by ext; simp [j']; omega]
        rfl

/-- Forward path preservation for `sumEquivProdFin2` from `\mathfrak{C}(G)^\uparrow` to
`\mathfrak{C}(G \Box I_1)`. -/
lemma cylinderChoicePaths_map_sumEquivProdFin2 {V : Type*} [Fintype V]
    (G : DirectedHypergraph V) {n : ℕ} {q : ElemPath (V ⊕ V) n}
    (hq : q ∈ G.toChoicePathComplex.cylinder.paths n) :
    mapElemPath (sumEquivProdFin2 V) q ∈ G.boxProdLine1.toChoicePathComplex.paths n := by
  rcases hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨m, p, k, hp, hm, hq⟩
  · exact G.inlHom.mapChoicePathComplex.map_path hp
  · exact G.inrHom.mapChoicePathComplex.map_path hp
  · subst hm
    have hq_eq : q = PathComplex.cylBridge p k := funext hq
    subst hq_eq
    rw [DirectedHypergraph.mem_toChoicePathComplex_paths] at hp ⊢
    intro j
    rcases cylBridge_step_rel p k j with ⟨j', i, h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]
      rcases hp j' with heq | ⟨e, he, ha, hb⟩
      · exact Or.inl (Prod.ext heq rfl)
      · exact Or.inr ⟨(e.1 ×ˢ ({i} : Set (Fin 2)), e.2 ×ˢ ({i} : Set (Fin 2))),
          G.prod_singleton_mem_boxProdLine1_edges he i, ⟨ha, rfl⟩, ⟨hb, rfl⟩⟩
    · rw [h0, h1]
      rcases G.cover_vertices (p k) with ⟨e, he, hpk1 | hpk2⟩
      · refine Or.inr ⟨(e.1 ×ˢ ({0} : Set (Fin 2)), e.1 ×ˢ ({1} : Set (Fin 2))),
          G.step_mem_boxProdLine1_edges (Or.inl ⟨e.2, he⟩) ⟨rfl, rfl⟩,
          ⟨hpk1, rfl⟩, ⟨hpk1, rfl⟩⟩
      · refine Or.inr ⟨(e.2 ×ˢ ({0} : Set (Fin 2)), e.2 ×ˢ ({1} : Set (Fin 2))),
          G.step_mem_boxProdLine1_edges (Or.inr ⟨e.1, he⟩) ⟨rfl, rfl⟩,
          ⟨hpk2, rfl⟩, ⟨hpk2, rfl⟩⟩

/-- Canonical inclusion `[[\mathfrak{C}^v(G^\delta)]^\uparrow]^\delta \hookrightarrow
\mathfrak{C}^v(G^\delta \Box I_1)` sending `\mathrm{inl}\,v \mapsto (v, 0)` and
`\mathrm{inr}\,v \mapsto (v, 1)`. -/
def WeightedDirectedHypergraph.iotaVertexWeighted {V R : Type*} [Fintype V] [CommRing R]
    (G : WeightedDirectedHypergraph V R) :
    WeightedPathComplex.Hom G.toChoiceWeightedPathComplex.cylinder
      G.boxProdLine1.toChoiceWeightedPathComplex where
  toFun := sumEquivProdFin2 V
  map_path := cylinderChoicePaths_map_sumEquivProdFin2 G.toDirectedHypergraph
  weight_comp x := by cases x <;> rfl

lemma WeightedDirectedHypergraph.iotaVertexWeighted_injective {V R : Type*} [Fintype V]
    [CommRing R] (G : WeightedDirectedHypergraph V R) :
    Function.Injective G.iotaVertexWeighted :=
  (sumEquivProdFin2 V).injective

lemma WeightedDirectedHypergraph.iotaVertexWeighted_mapElemPath_injective {V R : Type*}
    [Fintype V] [CommRing R] (G : WeightedDirectedHypergraph V R) (n : ℕ) :
    Function.Injective (mapElemPath (G.iotaVertexWeighted : V ⊕ V → V × Fin 2) (n := n)) :=
  fun _ _ h ↦ funext fun j ↦ (sumEquivProdFin2 V).injective (congrFun h j)

lemma WeightedDirectedHypergraph.iotaVertexWeighted_comp_inl {V R : Type*} [Fintype V]
    [CommRing R] (G : WeightedDirectedHypergraph V R) :
    G.iotaVertexWeighted.comp G.toChoiceWeightedPathComplex.inlHom =
      G.inlVertexHom.mapChoiceWeightedPathComplex := by
  ext1; rfl

lemma WeightedDirectedHypergraph.iotaVertexWeighted_comp_inr {V R : Type*} [Fintype V]
    [CommRing R] (G : WeightedDirectedHypergraph V R) :
    G.iotaVertexWeighted.comp G.toChoiceWeightedPathComplex.inrHom =
      G.inrVertexHom.mapChoiceWeightedPathComplex := by
  ext1; rfl

lemma WeightedDirectedHypergraph.iotaVertexWeighted_natural {V W R : Type*} [Fintype V]
    [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    (f : VertexWeightedHom G H) :
    (f.boxProdLine1.mapChoiceWeightedPathComplex).comp G.iotaVertexWeighted =
      H.iotaVertexWeighted.comp (f.mapChoiceWeightedPathComplex.cylinder) := by
  ext1; funext x; cases x <;> rfl

private lemma extendLastChoicePath {V : Type*} [Fintype V] (G : DirectedHypergraph V)
    {n : ℕ} {p : ElemPath V n} (hp : p ∈ G.toChoicePathComplex.paths n)
    {v : V} (hv : p (Fin.last n) = v ∨ ∃ e ∈ G.edges, p (Fin.last n) ∈ e.1 ∧ v ∈ e.2) :
    Fin.lastCases v p ∈ G.toChoicePathComplex.paths (n + 1) := by
  rw [DirectedHypergraph.mem_toChoicePathComplex_paths] at hp ⊢
  intro j
  refine Fin.lastCases ?_ ?_ j
  · simp only [Fin.succ_last, Fin.lastCases_last, Fin.lastCases_castSucc]; exact hv
  · intro i
    have hc1 : i.castSucc.castSucc = (i.castSucc).castSucc := rfl
    have hc2 : i.castSucc.succ = (i.succ).castSucc := rfl
    rw [hc1, hc2, Fin.lastCases_castSucc, Fin.lastCases_castSucc]; exact hp i

private lemma map_symm_lastCases_inl {V : Type*} {n : ℕ} {r : ElemPath (V × Fin 2) (n + 1)}
    {p : ElemPath V n} (hpeq : mapElemPath (sumEquivProdFin2 V).symm (Fin.init r) =
      mapElemPath Sum.inl p) (hlast_i : (r (Fin.last n).succ).2 = 0) :
    mapElemPath (sumEquivProdFin2 V).symm r =
      mapElemPath Sum.inl (Fin.lastCases (r (Fin.last n).succ).1 p) := by
  ext j
  refine Fin.lastCases ?_ (fun i ↦ by
    simpa [mapElemPath_apply, Fin.init, Fin.lastCases_castSucc] using congrFun hpeq i) j
  have hr0 : r (Fin.last (n + 1)) = ((r (Fin.last n).succ).1, 0) := by
    rw [← Fin.succ_last]; exact Prod.ext rfl hlast_i
  simp only [mapElemPath_apply, hr0, Fin.lastCases_last]; rfl

private lemma map_symm_lastCases_inr {V : Type*} {n : ℕ} {r : ElemPath (V × Fin 2) (n + 1)}
    {p : ElemPath V n} (hpeq : mapElemPath (sumEquivProdFin2 V).symm (Fin.init r) =
      mapElemPath Sum.inr p) (hlast_i : (r (Fin.last n).succ).2 = 1) :
    mapElemPath (sumEquivProdFin2 V).symm r =
      mapElemPath Sum.inr (Fin.lastCases (r (Fin.last n).succ).1 p) := by
  ext j
  refine Fin.lastCases ?_ (fun i ↦ by
    simpa [mapElemPath_apply, Fin.init, Fin.lastCases_castSucc] using congrFun hpeq i) j
  have hr1 : r (Fin.last (n + 1)) = ((r (Fin.last n).succ).1, 1) := by
    rw [← Fin.succ_last]; exact Prod.ext rfl hlast_i
  simp only [mapElemPath_apply, hr1, Fin.lastCases_last]; rfl

private lemma boxProdLine1_step_layer1 {V : Type*} [Fintype V] (G : DirectedHypergraph V)
    {v : V} {w : V × Fin 2}
    (hstep : (v, (1 : Fin 2)) = w ∨
      ∃ E ∈ G.boxProdLine1.edges, (v, (1 : Fin 2)) ∈ E.1 ∧ w ∈ E.2) :
    (v = w.1 ∨ ∃ e ∈ G.edges, v ∈ e.1 ∧ w.1 ∈ e.2) ∧ w.2 = 1 := by
  rcases hstep with heq | ⟨E, hE, hE1, hE2⟩
  · exact ⟨Or.inl (congrArg Prod.fst heq), (congrArg Prod.snd heq).symm⟩
  · rcases hE with ⟨A, B, i, hAB, heqE⟩ | ⟨A, i, j, _, hij, heqE⟩
    · rw [heqE] at hE1 hE2
      rcases hE1 with ⟨hvA, hi1⟩; rcases hE2 with ⟨hwB, hi_eq⟩
      simp only [Set.mem_singleton_iff] at hi1 hi_eq; subst hi1
      exact ⟨Or.inr ⟨(A, B), hAB, hvA, hwB⟩, hi_eq⟩
    · rw [heqE] at hE1; rcases hij with ⟨rfl, _⟩; rcases hE1 with ⟨_, h10⟩
      simp only [Set.mem_singleton_iff] at h10; exact False.elim (one_ne_zero h10)

/-- Backward path preservation for `(sumEquivProdFin2 V).symm` when all sets in
`\mathbf{P}_{01}(G)` are subsingletons. -/
lemma boxProdLine1ChoicePaths_map_symm {V : Type*} [Fintype V]
    (G : DirectedHypergraph V) (hsub : ∀ A ∈ G.incidentSetSet, A.Subsingleton) :
    ∀ {n : ℕ} {r : ElemPath (V × Fin 2) n},
      r ∈ G.boxProdLine1.toChoicePathComplex.paths n →
        mapElemPath (sumEquivProdFin2 V).symm r ∈ G.toChoicePathComplex.cylinder.paths n
  | 0, r, _ => by
    rcases h0 : r 0 with ⟨v, i⟩
    fin_cases i
    · rw [show mapElemPath (sumEquivProdFin2 V).symm r = mapElemPath Sum.inl (fun _ : Fin 1 ↦ v) by
        ext j; fin_cases j; simp [mapElemPath_apply, sumEquivProdFin2, h0]]
      exact PathComplex.inl_mem_cylinderPaths _ (G.toChoicePathComplex.singleton_mem v)
    · rw [show mapElemPath (sumEquivProdFin2 V).symm r = mapElemPath Sum.inr (fun _ : Fin 1 ↦ v) by
        ext j; fin_cases j; simp [mapElemPath_apply, sumEquivProdFin2, h0]]
      exact PathComplex.inr_mem_cylinderPaths _ (G.toChoicePathComplex.singleton_mem v)
  | n + 1, r, hr => by
    rw [DirectedHypergraph.mem_toChoicePathComplex_paths] at hr
    have ih := boxProdLine1ChoicePaths_map_symm G hsub (r := Fin.init r) fun j ↦ by
      simpa [Fin.init] using hr j.castSucc
    have hlast := hr (Fin.last n)
    rcases ih with ⟨p, hp, hpeq⟩ | ⟨p, hp, hpeq⟩ | ⟨m, p, k, hp, hm, hkeq⟩
    · have h0 : r (Fin.last n).castSucc = (p (Fin.last n), 0) := by
        have h := congrArg (sumEquivProdFin2 V) (congrFun hpeq (Fin.last n))
        dsimp only [mapElemPath_apply, Fin.init] at h
        rwa [(sumEquivProdFin2 V).apply_symm_apply] at h
      rw [h0] at hlast
      rcases hlast with hlast_eq | ⟨E, hE, hE1, hE2⟩
      · rw [map_symm_lastCases_inl hpeq (congrArg Prod.snd hlast_eq).symm]
        exact PathComplex.inl_mem_cylinderPaths _
          (extendLastChoicePath G hp (Or.inl (congrArg Prod.fst hlast_eq)))
      · rcases hE with ⟨A, B, i, hAB, heqE⟩ | ⟨A, i, j, hA, hij, heqE⟩
        · rw [heqE] at hE1 hE2; rcases hE1 with ⟨hpA, hi0⟩; rcases hE2 with ⟨hrB, hi_eq⟩
          simp only [Set.mem_singleton_iff] at hi0 hi_eq; subst hi0
          rw [map_symm_lastCases_inl hpeq hi_eq]
          exact PathComplex.inl_mem_cylinderPaths _
            (extendLastChoicePath G hp (Or.inr ⟨(A, B), hAB, hpA, hrB⟩))
        · rw [heqE] at hE1 hE2; rcases hij with ⟨rfl, rfl⟩
          rcases hE1 with ⟨hpA, _⟩; rcases hE2 with ⟨hrA, hj1⟩
          simp only [Set.mem_singleton_iff] at hj1
          have hv : (r (Fin.last n).succ).1 = p (Fin.last n) := hsub A hA hrA hpA
          have heq : mapElemPath (sumEquivProdFin2 V).symm r =
              PathComplex.cylBridge p (Fin.last n) := by
            ext l; refine Fin.lastCases ?_ ?_ l
            · rw [PathComplex.cylBridge_of_gt p (Fin.last n) (by simp [Fin.last])]
              have hr1 : r (Fin.last (n + 1)) = (p (Fin.last n), 1) := by
                rw [← Fin.succ_last]; exact Prod.ext hv hj1
              simp only [mapElemPath_apply, hr1]; rfl
            · intro l₀; rw [PathComplex.cylBridge_of_le p (Fin.last n) (by dsimp [Fin.last]; omega)]
              simpa [mapElemPath_apply, Fin.init] using congrFun hpeq l₀
          rw [heq]; exact PathComplex.cylBridge_mem_cylinderPaths _ hp (Fin.last n)
    · have h1 : r (Fin.last n).castSucc = (p (Fin.last n), 1) := by
        have h := congrArg (sumEquivProdFin2 V) (congrFun hpeq (Fin.last n))
        dsimp only [mapElemPath_apply, Fin.init] at h
        rwa [(sumEquivProdFin2 V).apply_symm_apply] at h
      rw [h1] at hlast
      have hstep := boxProdLine1_step_layer1 G hlast
      rw [map_symm_lastCases_inr hpeq hstep.2]
      exact PathComplex.inr_mem_cylinderPaths _ (extendLastChoicePath G hp hstep.1)
    · subst hm
      have hlast_gt : k.val < (Fin.last (m + 1)).val := by dsimp [Fin.last]; omega
      have h1 : r (Fin.last (m + 1)).castSucc = (p (Fin.last m), 1) := by
        have h := congrArg (sumEquivProdFin2 V) (hkeq (Fin.last (m + 1)))
        rw [PathComplex.cylBridge_of_gt p k hlast_gt] at h
        dsimp only [mapElemPath_apply, Fin.init] at h
        rwa [(sumEquivProdFin2 V).apply_symm_apply] at h
      rw [h1] at hlast
      have hstep := boxProdLine1_step_layer1 G hlast
      let p' : ElemPath V (m + 1) := Fin.lastCases (r (Fin.last (m + 1)).succ).1 p
      have hp' : p' ∈ G.toChoicePathComplex.paths (m + 1) := extendLastChoicePath G hp hstep.1
      have heq : mapElemPath (sumEquivProdFin2 V).symm r = PathComplex.cylBridge p' k.castSucc := by
        ext j; refine Fin.lastCases ?_ ?_ j
        · rw [PathComplex.cylBridge_of_gt p' k.castSucc (by simp; omega)]
          have hr1 : r (Fin.last (m + 2)) = ((r (Fin.last (m + 1)).succ).1, 1) := by
            rw [← Fin.succ_last]; exact Prod.ext rfl hstep.2
          simp only [mapElemPath_apply, hr1]
          rw [show (⟨(Fin.last (m + 2)).val - 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) by
            ext; simp]
          simp only [p', Fin.lastCases_last]; rfl
        · intro i
          have hi := hkeq i; dsimp only [mapElemPath_apply, Fin.init] at hi ⊢; rw [hi]
          refine Fin.lastCases ?_ ?_ i
          · rw [PathComplex.cylBridge_of_gt p k (by dsimp [Fin.last]; omega),
              PathComplex.cylBridge_of_gt p' k.castSucc (by simp; omega)]
            simp only [Sum.inr.injEq, p']
            rw [show (⟨(Fin.last (m + 1)).castSucc.val - 1, by omega⟩ : Fin (m + 2)) =
              (Fin.last m).castSucc by ext; simp, Fin.lastCases_castSucc]; rfl
          · intro i₀
            by_cases hik : i₀.castSucc.val ≤ k.val
            · rw [PathComplex.cylBridge_of_le p k hik,
                PathComplex.cylBridge_of_le p' k.castSucc (by dsimp at hik ⊢; omega)]
              simp only [Sum.inl.injEq, p']
              rw [show (⟨i₀.castSucc.castSucc.val, i₀.castSucc.isLt⟩ : Fin (m + 2)) =
                i₀.castSucc from Fin.ext rfl, Fin.lastCases_castSucc]; rfl
            · have hik' : k.val < i₀.castSucc.val := Nat.lt_of_not_ge hik
              rw [PathComplex.cylBridge_of_gt p k hik',
                PathComplex.cylBridge_of_gt p' k.castSucc (by dsimp at hik' ⊢; omega)]
              simp only [Sum.inr.injEq, p']
              rw [show (⟨i₀.castSucc.castSucc.val - 1, by omega⟩ : Fin (m + 2)) =
                (⟨i₀.castSucc.val - 1, by omega⟩ : Fin (m + 1)).castSucc from Fin.ext rfl,
                Fin.lastCases_castSucc]
      rw [heq]; exact PathComplex.cylBridge_mem_cylinderPaths _ hp' k.castSucc

/-- Lemma 3.10(i): when every origin and end vertex set in
`\mathbf{P}_{01}(G)` is a subsingleton (so `G` has digraph-type arrows), the weighted path
complexes `\mathfrak{C}^v(G^\delta \Box I_1)` and `[[\mathfrak{C}^v(G^\delta)]^\uparrow]^\delta`
are naturally isomorphic via `(V \times \mathrm{Fin}\,2) \simeq (V \oplus V)`. -/
def lemma_3_10_i {V R : Type*} [Fintype V] [CommRing R]
    (G : WeightedDirectedHypergraph V R)
    (hsub : ∀ A ∈ G.incidentSetSet, A.Subsingleton) :
    WeightedPathComplex.Iso (G.boxProdLine1.toChoiceWeightedPathComplex)
      (G.toChoiceWeightedPathComplex.cylinder) where
  hom :=
    { toFun := (sumEquivProdFin2 V).symm
      map_path := boxProdLine1ChoicePaths_map_symm G.toDirectedHypergraph hsub
      weight_comp := fun ⟨v, i⟩ ↦ by fin_cases i <;> rfl }
  inv := G.iotaVertexWeighted
  inv_comp_hom := by ext1; funext x; exact (sumEquivProdFin2 V).apply_symm_apply x
  hom_comp_inv := by ext1; funext x; exact (sumEquivProdFin2 V).symm_apply_apply x

/-- Naturality of `lemma_3_10_i` with respect to vertex-weighted morphisms. -/
lemma lemma_3_10_i_natural {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    (f : VertexWeightedHom G H)
    (hG : ∀ A ∈ G.incidentSetSet, A.Subsingleton)
    (hH : ∀ A ∈ H.incidentSetSet, A.Subsingleton) :
    (f.mapChoiceWeightedPathComplex.cylinder).comp (lemma_3_10_i G hG).hom =
      (lemma_3_10_i H hH).hom.comp (f.boxProdLine1.mapChoiceWeightedPathComplex) := by
  ext1; funext ⟨v, i⟩; fin_cases i <;> rfl

/-- Three-vertex directed hypergraph `G = (\{0, 1, 2\}, \{(\{0, 1\}, \{2\})\})` with unit weights,
witnessing that `\mathfrak{C}^v(G^\delta \Box I_1)` and
`[[\mathfrak{C}^v(G^\delta)]^\uparrow]^\delta` need not be isomorphic when an arrow end has
more than one vertex. -/
def counterexample310iHypergraph : WeightedDirectedHypergraph (Fin 3) ℤ where
  edges := {({0, 1}, {2})}
  nonempty_orig e he := by rcases Set.mem_singleton_iff.mp he with rfl; exact ⟨0, by simp⟩
  nonempty_end e he := by rcases Set.mem_singleton_iff.mp he with rfl; exact ⟨2, by simp⟩
  disjoint_ends e he := by
    rcases Set.mem_singleton_iff.mp he with rfl; rw [Set.disjoint_singleton_right]; simp
  cover_vertices v := ⟨({0, 1}, {2}), Set.mem_singleton _, by fin_cases v <;> simp⟩
  weight _ := 1

/-- Non-isomorphism witness for `counterexample310iHypergraph`: `((0, 0), (1, 1))` is an
elementary `1`-path in `\mathfrak{C}^v(G^\delta \Box I_1)` (giving `15` elementary `1`-paths),
whereas `[[\mathfrak{C}^v(G^\delta)]^\uparrow]^\delta` has only `13` elementary `1`-paths, so no
bijection on vertices can preserve elementary `1`-paths. -/
theorem counterexample310i_not_iso :
    IsEmpty (WeightedPathComplex.Iso
      counterexample310iHypergraph.boxProdLine1.toChoiceWeightedPathComplex
      counterexample310iHypergraph.toChoiceWeightedPathComplex.cylinder) := by
  classical
  refine ⟨fun e ↦ ?_⟩
  let P := counterexample310iHypergraph.boxProdLine1.toChoiceWeightedPathComplex
  let Q := counterexample310iHypergraph.toChoiceWeightedPathComplex.cylinder
  have h1 : P.paths 1 ≃ Q.paths 1 :=
    { toFun := fun p ↦ ⟨mapElemPath e.hom p.1, e.hom.map_path p.2⟩
      invFun := fun q ↦ ⟨mapElemPath e.inv q.1, e.inv.map_path q.2⟩
      left_inv := fun p ↦ Subtype.ext (funext fun j ↦
        congrArg (fun φ ↦ φ.toFun (p.1 j)) e.inv_comp_hom)
      right_inv := fun q ↦ Subtype.ext (funext fun j ↦
        congrArg (fun φ ↦ φ.toFun (q.1 j)) e.hom_comp_inv) }
  let ι : Q.paths 1 → P.paths 1 := fun q ↦
    ⟨mapElemPath counterexample310iHypergraph.iotaVertexWeighted q.1,
      counterexample310iHypergraph.iotaVertexWeighted.map_path q.2⟩
  have hinj : Function.Injective ι := fun q₁ q₂ h ↦ Subtype.ext
    (counterexample310iHypergraph.iotaVertexWeighted_mapElemPath_injective 1
      (congrArg Subtype.val h))
  let p₀ : ElemPath (Fin 3 × Fin 2) 1 := fun j ↦ if j = 0 then (0, 0) else (1, 1)
  have hp₀ : p₀ ∈ P.paths 1 := by
    intro k; fin_cases k
    refine Or.inr ⟨({0, 1} ×ˢ ({0} : Set (Fin 2)), {0, 1} ×ˢ ({1} : Set (Fin 2))),
      counterexample310iHypergraph.toDirectedHypergraph.step_mem_boxProdLine1_edges
        (Or.inl ⟨{2}, Set.mem_singleton _⟩) ⟨rfl, rfl⟩,
      ⟨by simp [p₀], rfl⟩, ⟨by simp [p₀], rfl⟩⟩
  have hnot_surj : ¬ Function.Surjective ι := by
    intro hsurj
    rcases hsurj ⟨p₀, hp₀⟩ with ⟨⟨q, hq⟩, hq_eq⟩
    have hq0 : q 0 = Sum.inl 0 :=
      (sumEquivProdFin2 (Fin 3)).injective (congrFun (congrArg Subtype.val hq_eq) 0)
    have hq1 : q 1 = Sum.inr 1 :=
      (sumEquivProdFin2 (Fin 3)).injective (congrFun (congrArg Subtype.val hq_eq) 1)
    rcases hq with ⟨p, _, rfl⟩ | ⟨p, _, rfl⟩ | ⟨m, p, k, _, hm, hq_br⟩
    · simp [mapElemPath_apply] at hq1
    · simp [mapElemPath_apply] at hq0
    · cases hm
      fin_cases k
      have h0 := hq_br 0; have h1' := hq_br 1; dsimp at h0 h1'
      rw [PathComplex.cylBridge_of_le p 0 (le_refl 0), hq0] at h0
      rw [PathComplex.cylBridge_of_gt p 0 (by decide : (0 : Fin 2).val < (1 : Fin 2).val),
        hq1] at h1'
      exact absurd ((Sum.inl.inj h0.symm).symm.trans (Sum.inr.inj h1'.symm)) (by decide)
  have hlt := Fintype.card_lt_of_injective_not_surjective ι hinj hnot_surj
  have hcard := Fintype.card_congr h1
  omega

/-! ### Lemma 3.10(ii): `\lambda^v` for `\mathfrak{B}^v` -/

private lemma bold_lt_k_of_lt_card {r m : ℕ} {s : Fin (r + 1) → Fin m} (hs : StrictMono s)
    (k : Fin (m + 1)) {t : Fin (r + 1)}
    (ht : t.val < (Finset.univ.filter fun u : Fin (r + 1) ↦ (s u).val < k.val).card) :
    (s t).val < k.val := by
  by_contra hnk
  have hle : k.val ≤ (s t).val := Nat.le_of_not_gt hnk
  have hcard := Finset.card_le_card
    (s := Finset.univ.filter fun u : Fin (r + 1) ↦ (s u).val < k.val)
    (t := Finset.Iio t) fun u hu ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio] at hu ⊢
      exact hs.lt_iff_lt.mp (Nat.lt_of_lt_of_le hu hle)
  simp only [Fin.card_Iio] at hcard; omega

private lemma bold_k_le_of_card_le {r m : ℕ} {s : Fin (r + 1) → Fin m} (hs : StrictMono s)
    (k : Fin (m + 1)) {t : Fin (r + 1)}
    (ht : (Finset.univ.filter fun u : Fin (r + 1) ↦ (s u).val < k.val).card ≤ t.val) :
    k.val ≤ (s t).val := by
  by_contra hnk
  have hlt : (s t).val < k.val := Nat.lt_of_not_ge hnk
  have hcard := Finset.card_le_card (s := Finset.Iic t)
    (t := Finset.univ.filter fun u : Fin (r + 1) ↦ (s u).val < k.val) fun u hu ↦ by
      simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact Nat.lt_of_le_of_lt (hs.monotone hu) hlt
  simp only [Fin.card_Iic] at hcard; omega

private lemma bold_inc_cylBridge {V : Type*} [Fintype V] (G : DirectedHypergraph V)
    {m : ℕ} {p : ElemPath V m} {S : Set V} (hS : S ∈ G.incidentSetSet)
    (hpS : ∀ j : Fin (m + 1), p j ∈ S) (k : Fin (m + 1)) :
    DirectedHypergraph.BoldPathMem G.boxProdLine1
      (mapElemPath (sumEquivProdFin2 V) (PathComplex.cylBridge p k)) := by
  let E : G.boxProdLine1.edges :=
    ⟨(S ×ˢ ({0} : Set (Fin 2)), S ×ˢ ({1} : Set (Fin 2))),
      G.step_mem_boxProdLine1_edges hS ⟨rfl, rfl⟩⟩
  refine Or.inr ⟨0, fun _ ↦ E, fun _ ↦ k, fun _ _ hab ↦ absurd hab (by omega),
    fun m₀ ↦ Fin.elim0 m₀,
    fun j hj ↦ by rw [mapElemPath_apply, PathComplex.cylBridge_of_le p k hj]
                  exact ⟨hpS ⟨j.val, Nat.lt_of_le_of_lt hj k.isLt⟩, rfl⟩,
    fun m₀ ↦ Fin.elim0 m₀,
    fun j hj ↦ by rw [mapElemPath_apply, PathComplex.cylBridge_of_gt p k hj]
                  exact ⟨hpS ⟨j.val - 1, by omega⟩, rfl⟩⟩

/-- Cylinder bridge preservation from `\mathfrak{B}(G)` into `\mathfrak{B}(G \Box I_1)`. -/
lemma cylBridge_mem_boxProdLine1_bold {V : Type*} [Fintype V]
    (G : DirectedHypergraph V) {m : ℕ} {p : ElemPath V m}
    (hp : DirectedHypergraph.BoldPathMem G p) (k : Fin (m + 1)) :
    DirectedHypergraph.BoldPathMem G.boxProdLine1
      (mapElemPath (sumEquivProdFin2 V) (PathComplex.cylBridge p k)) := by
  rcases hp with ⟨e, he, h1 | h2⟩ | ⟨r, e, s, hs_mono, hinter, hfirst, hmid, hlast⟩
  · exact bold_inc_cylBridge G (Or.inl ⟨e.2, he⟩) h1 k
  · exact bold_inc_cylBridge G (Or.inr ⟨e.1, he⟩) h2 k
  · classical
    let c : ℕ := (Finset.univ.filter fun u : Fin (r + 1) ↦ (s u).val < k.val).card
    have hc_le : c ≤ r + 1 := by
      simpa using Finset.card_filter_le Finset.univ (fun u : Fin (r + 1) ↦ (s u).val < k.val)
    let C : Set V := if hc0 : c = 0 then (e 0).1.1 else (e ⟨c - 1, by omega⟩).1.2
    have hC_inc : C ∈ G.incidentSetSet := by
      dsimp [C]; split_ifs with hc0
      · exact Or.inl ⟨(e 0).1.2, (e 0).2⟩
      · exact Or.inr ⟨(e ⟨c - 1, by omega⟩).1.1, (e ⟨c - 1, by omega⟩).2⟩
    let vEdge : G.boxProdLine1.edges :=
      ⟨(C ×ˢ ({0} : Set (Fin 2)), C ×ˢ ({1} : Set (Fin 2))),
        G.step_mem_boxProdLine1_edges hC_inc ⟨rfl, rfl⟩⟩
    let e' : Fin (r + 2) → G.boxProdLine1.edges := fun u ↦
      if hu : u.val < c then
        ⟨((e ⟨u.val, by omega⟩).1.1 ×ˢ ({0} : Set (Fin 2)),
          (e ⟨u.val, by omega⟩).1.2 ×ˢ ({0} : Set (Fin 2))),
          G.prod_singleton_mem_boxProdLine1_edges (e ⟨u.val, by omega⟩).2 0⟩
      else if huc : u.val = c then vEdge
      else
        ⟨((e ⟨u.val - 1, by omega⟩).1.1 ×ˢ ({1} : Set (Fin 2)),
          (e ⟨u.val - 1, by omega⟩).1.2 ×ˢ ({1} : Set (Fin 2))),
          G.prod_singleton_mem_boxProdLine1_edges (e ⟨u.val - 1, by omega⟩).2 1⟩
    let s' : Fin (r + 2) → Fin (m + 1) := fun u ↦
      if hu : u.val < c then ⟨(s ⟨u.val, by omega⟩).val, Nat.lt_succ_of_lt (s _).isLt⟩
      else if huc : u.val = c then k
      else ⟨(s ⟨u.val - 1, by omega⟩).val + 1, Nat.succ_lt_succ (s _).isLt⟩
    have hs_lt : ∀ {u : Fin (r + 2)} (_ : u.val < c),
        (s' u).val = (s ⟨u.val, by omega⟩).val := fun hu ↦ by dsimp [s']; split_ifs; rfl
    have hs_eq : ∀ {u : Fin (r + 2)} (_ : u.val = c),
        (s' u).val = k.val := fun huc ↦ by dsimp [s']; split_ifs <;> [omega; rfl]
    have hs_gt : ∀ {u : Fin (r + 2)} (_ : c < u.val),
        (s' u).val = (s ⟨u.val - 1, by omega⟩).val + 1 := fun hcu ↦ by
      dsimp [s']; split_ifs <;> [omega; omega; rfl]
    have he_lt : ∀ {u : Fin (r + 2)} (_ : u.val < c),
        (e' u).1 = ((e ⟨u.val, by omega⟩).1.1 ×ˢ ({0} : Set (Fin 2)),
          (e ⟨u.val, by omega⟩).1.2 ×ˢ ({0} : Set (Fin 2))) := fun hu ↦ by
      dsimp [e']; split_ifs; rfl
    have he_eq : ∀ {u : Fin (r + 2)} (_ : u.val = c),
        (e' u).1 = (C ×ˢ ({0} : Set (Fin 2)), C ×ˢ ({1} : Set (Fin 2))) := fun huc ↦ by
      dsimp [e', vEdge]; split_ifs <;> [omega; rfl]
    have he_gt : ∀ {u : Fin (r + 2)} (_ : c < u.val),
        (e' u).1 = ((e ⟨u.val - 1, by omega⟩).1.1 ×ˢ ({1} : Set (Fin 2)),
          (e ⟨u.val - 1, by omega⟩).1.2 ×ˢ ({1} : Set (Fin 2))) := fun hcu ↦ by
      dsimp [e']; split_ifs <;> [omega; omega; rfl]
    have hs'_mono : StrictMono s' := by
      intro a b hab; change (s' a).val < (s' b).val
      by_cases ha1 : a.val < c
      · rw [hs_lt ha1]
        by_cases hb1 : b.val < c
        · rw [hs_lt hb1]
          exact hs_mono (show (⟨a.val, by omega⟩ : Fin (r + 1)) < ⟨b.val, by omega⟩ from hab)
        · by_cases hb2 : b.val = c
          · rw [hs_eq hb2]; exact bold_lt_k_of_lt_card hs_mono k (t := ⟨a.val, by omega⟩) ha1
          · rw [hs_gt (by omega)]
            have h1 := bold_lt_k_of_lt_card hs_mono k (t := ⟨a.val, by omega⟩) ha1
            have h2 := bold_k_le_of_card_le hs_mono k (t := ⟨b.val - 1, by omega⟩)
              (by dsimp only; omega)
            omega
      · by_cases ha2 : a.val = c
        · rw [hs_eq ha2, hs_gt (by omega)]
          have h2 := bold_k_le_of_card_le hs_mono k (t := ⟨b.val - 1, by omega⟩)
            (by dsimp only; omega)
          omega
        · rw [hs_gt (by omega), hs_gt (by omega)]
          have h12 := hs_mono (show (⟨a.val - 1, by omega⟩ : Fin (r + 1)) < ⟨b.val - 1, by omega⟩
            from by simp [Fin.lt_def]; omega)
          change (s ⟨a.val - 1, by omega⟩).val < (s ⟨b.val - 1, by omega⟩).val at h12; omega
    have hinter' : ∀ u : Fin (r + 1), ((e' u.castSucc).1.2 ∩ (e' u.succ).1.1).Nonempty := by
      intro u
      by_cases hu1 : u.val < c
      · rw [congrArg Prod.snd (he_lt hu1)]
        by_cases hu2 : u.val + 1 < c
        · rw [congrArg Prod.fst (he_lt hu2)]
          rcases hinter ⟨u.val, by omega⟩ with ⟨x, hx1, hx2⟩
          exact ⟨(x, 0), ⟨hx1, rfl⟩, ⟨hx2, rfl⟩⟩
        · have hcu : c = u.val + 1 := by omega
          have hC_eq : C = (e ⟨u.val, by omega⟩).1.2 := by
            dsimp [C]; split_ifs with hc0
            · omega
            · rw [show (⟨c - 1, by omega⟩ : Fin (r + 1)) = ⟨u.val, by omega⟩ by ext; dsimp; omega]
          rw [congrArg Prod.fst (he_eq (by simp [Fin.val_succ, hcu])), hC_eq]
          rcases G.nonempty_end (e ⟨u.val, by omega⟩).1 (e ⟨u.val, by omega⟩).2 with ⟨x, hx⟩
          exact ⟨(x, 0), ⟨hx, rfl⟩, ⟨hx, rfl⟩⟩
      · by_cases huc : u.val = c
        · rw [congrArg Prod.snd (he_eq huc),
            congrArg Prod.fst (he_gt (by simp [Fin.val_succ, huc]))]
          by_cases hc0 : c = 0
          · have hC_eq : C = (e 0).1.1 := by dsimp [C]; split_ifs; rfl
            rw [hC_eq, show e ⟨u.succ.val - 1, by omega⟩ = e 0 from
              congrArg e (Fin.ext (by simp [Fin.val_succ, huc, hc0]))]
            rcases G.nonempty_orig (e 0).1 (e 0).2 with ⟨x, hx⟩
            exact ⟨(x, 1), ⟨hx, rfl⟩, ⟨hx, rfl⟩⟩
          · have hC_eq : C = (e ⟨c - 1, by omega⟩).1.2 := by dsimp [C]; split_ifs; rfl
            rw [hC_eq]
            let c' : Fin r := ⟨c - 1, by omega⟩
            rcases hinter c' with ⟨x, hx1, hx2⟩
            rw [show c'.succ = ⟨u.succ.val - 1, by omega⟩ by
              ext; simp [c', Fin.val_succ, huc]; omega] at hx2
            exact ⟨(x, 1), ⟨hx1, rfl⟩, ⟨hx2, rfl⟩⟩
        · rw [congrArg Prod.snd (he_gt (by simp only [Fin.val_castSucc]; omega)),
            congrArg Prod.fst (he_gt (by simp [Fin.val_succ]; omega))]
          let m₀ : Fin r := ⟨u.val - 1, by omega⟩
          rcases hinter m₀ with ⟨x, hx1, hx2⟩
          rw [show m₀.succ = ⟨u.succ.val - 1, by omega⟩ by
            ext; simp [m₀, Fin.val_succ]; omega] at hx2
          exact ⟨(x, 1), ⟨hx1, rfl⟩, ⟨hx2, rfl⟩⟩
    have hle_mem : ∀ {j : Fin (m + 2)} {S : Set V} (hjk : j.val ≤ k.val),
        p ⟨j.val, Nat.lt_of_le_of_lt hjk k.isLt⟩ ∈ S →
          mapElemPath (sumEquivProdFin2 V) (PathComplex.cylBridge p k) j ∈
            S ×ˢ ({0} : Set (Fin 2)) := fun hjk hpS ↦ by
      rw [mapElemPath_apply, PathComplex.cylBridge_of_le p k hjk]; exact ⟨hpS, rfl⟩
    have hgt_mem : ∀ {j : Fin (m + 2)} {S : Set V} (hjk : k.val < j.val),
        p ⟨j.val - 1, by omega⟩ ∈ S →
          mapElemPath (sumEquivProdFin2 V) (PathComplex.cylBridge p k) j ∈
            S ×ˢ ({1} : Set (Fin 2)) := fun hjk hpS ↦ by
      rw [mapElemPath_apply, PathComplex.cylBridge_of_gt p k hjk]; exact ⟨hpS, rfl⟩
    have hfirst' : ∀ j : Fin (m + 2), j.val ≤ (s' 0).val →
        mapElemPath (sumEquivProdFin2 V) (PathComplex.cylBridge p k) j ∈ (e' 0).1.1 := by
      intro j hj
      by_cases hc0 : 0 < c
      · rw [hs_lt (u := 0) hc0] at hj
        have hk0 := bold_lt_k_of_lt_card hs_mono k (t := 0) hc0
        have hjk : j.val ≤ k.val := by change j.val ≤ (s 0).val at hj; omega
        rw [congrArg Prod.fst (he_lt hc0)]
        exact hle_mem hjk (hfirst ⟨j.val, Nat.lt_of_le_of_lt hjk k.isLt⟩ hj)
      · have hc_zero : c = 0 := by omega
        rw [hs_eq (u := 0) hc_zero.symm] at hj
        have hC0 : C = (e 0).1.1 := by dsimp [C]; split_ifs; rfl
        have hk_le := bold_k_le_of_card_le hs_mono k (t := 0) (by omega)
        rw [congrArg Prod.fst (he_eq hc_zero.symm), hC0]
        exact hle_mem hj (hfirst ⟨j.val, Nat.lt_of_le_of_lt hj k.isLt⟩ (by dsimp only; omega))
    have hmid' : ∀ (u : Fin (r + 1)) (j : Fin (m + 2)),
        (s' u.castSucc).val < j.val → j.val ≤ (s' u.succ).val →
          mapElemPath (sumEquivProdFin2 V) (PathComplex.cylBridge p k) j ∈
            (e' u.castSucc).1.2 ∩ (e' u.succ).1.1 := by
      intro u j hj1 hj2
      by_cases hu1 : u.val < c
      · by_cases hu2 : u.val + 1 < c
        · rw [hs_lt (u := u.castSucc) hu1] at hj1; rw [hs_lt (u := u.succ) hu2] at hj2
          have hk_gt := bold_lt_k_of_lt_card hs_mono k (t := ⟨u.val + 1, by omega⟩) hu2
          have hjk : j.val ≤ k.val := by
            change j.val ≤ (s ⟨u.val + 1, by omega⟩).val at hj2; omega
          rw [congrArg Prod.snd (he_lt hu1), congrArg Prod.fst (he_lt hu2)]
          let m₀ : Fin r := ⟨u.val, by omega⟩
          have hm0_cast : m₀.castSucc = ⟨u.val, by omega⟩ := rfl
          have hm0_succ : m₀.succ = ⟨u.val + 1, by omega⟩ := rfl
          have hm := hmid m₀ ⟨j.val, Nat.lt_of_le_of_lt hjk k.isLt⟩
            (by rw [hm0_cast]; exact hj1) (by rw [hm0_succ]; exact hj2)
          exact ⟨hle_mem hjk hm.1, hle_mem hjk hm.2⟩
        · have hcu : c = u.val + 1 := by omega
          rw [hs_lt (u := u.castSucc) hu1] at hj1; rw [hs_eq (u := u.succ) hcu.symm] at hj2
          have hC_eq : C = (e ⟨u.val, by omega⟩).1.2 := by
            dsimp [C]; split_ifs with hc0
            · omega
            · rw [show (⟨c - 1, by omega⟩ : Fin (r + 1)) = ⟨u.val, by omega⟩ by ext; dsimp; omega]
          rw [congrArg Prod.snd (he_lt hu1), congrArg Prod.fst (he_eq hcu.symm), hC_eq]
          have hmem : p ⟨j.val, Nat.lt_of_le_of_lt hj2 k.isLt⟩ ∈ (e ⟨u.val, by omega⟩).1.2 := by
            by_cases hur : u.val < r
            · let m₀ : Fin r := ⟨u.val, hur⟩
              have hm0_cast : m₀.castSucc = ⟨u.val, by omega⟩ := rfl
              have hk_le := bold_k_le_of_card_le hs_mono k (t := m₀.succ) (by dsimp [m₀]; omega)
              exact (hmid m₀ ⟨j.val, Nat.lt_of_le_of_lt hj2 k.isLt⟩
                (by rw [hm0_cast]; exact hj1) (by dsimp only; omega)).1
            · have hlast_idx : (⟨u.val, by omega⟩ : Fin (r + 1)) = Fin.last r := by
                ext; simp; omega
              have hj_gt : (s (Fin.last r)).val < j.val := by rw [← hlast_idx]; exact hj1
              rw [hlast_idx]
              exact hlast ⟨j.val, Nat.lt_of_le_of_lt hj2 k.isLt⟩ hj_gt
          exact ⟨hle_mem hj2 hmem, hle_mem hj2 hmem⟩
      · by_cases huc : u.val = c
        · have hcu_succ : c < u.succ.val := by simp [Fin.val_succ, huc]
          rw [hs_eq (u := u.castSucc) huc] at hj1
          have hidx : (⟨u.succ.val - 1, by omega⟩ : Fin (r + 1)) = ⟨c, by omega⟩ := by
            ext; simp [Fin.val_succ, huc]
          rw [hs_gt (u := u.succ) hcu_succ, hidx] at hj2
          have hj_le : j.val - 1 ≤ (s ⟨c, by omega⟩).val := by omega
          rw [congrArg Prod.snd (he_eq huc), congrArg Prod.fst (he_gt hcu_succ), hidx]
          by_cases hc0 : c = 0
          · have hz_idx : (⟨c, by omega⟩ : Fin (r + 1)) = 0 := by ext; simp [hc0]
            have hC_eq : C = (e 0).1.1 := by dsimp [C]; split_ifs; rfl
            rw [hz_idx] at hj_le ⊢; rw [hC_eq]
            have hmem := hfirst ⟨j.val - 1, by omega⟩ hj_le
            exact ⟨hgt_mem hj1 hmem, hgt_mem hj1 hmem⟩
          · have hC_eq : C = (e ⟨c - 1, by omega⟩).1.2 := by dsimp [C]; split_ifs; rfl
            rw [hC_eq]
            let m₀ : Fin r := ⟨c - 1, by omega⟩
            have hm0_cast : m₀.castSucc = ⟨c - 1, by omega⟩ := rfl
            have hm0_succ : m₀.succ = ⟨c, by omega⟩ := by ext; dsimp [m₀]; omega
            have hlt_c := bold_lt_k_of_lt_card hs_mono k (t := m₀.castSucc) (by dsimp [m₀]; omega)
            have hm := hmid m₀ ⟨j.val - 1, by omega⟩
              (by dsimp only; omega) (by rw [hm0_succ]; exact hj_le)
            rw [hm0_cast] at hm; rw [hm0_succ] at hm
            exact ⟨hgt_mem hj1 hm.1, hgt_mem hj1 hm.2⟩
        · have hcu : c < u.val := by omega
          have hcu_succ : c < u.succ.val := by simp [Fin.val_succ]; omega
          rw [hs_gt (u := u.castSucc) hcu] at hj1
          have hidx : (⟨u.succ.val - 1, by omega⟩ : Fin (r + 1)) = ⟨u.val, by omega⟩ := by
            ext; simp [Fin.val_succ]
          rw [hs_gt (u := u.succ) hcu_succ, hidx] at hj2
          have hk_le := bold_k_le_of_card_le hs_mono k (t := ⟨u.val - 1, by omega⟩)
            (by dsimp only; omega)
          change (s ⟨u.val - 1, by omega⟩).val + 1 < j.val at hj1
          change j.val ≤ (s ⟨u.val, by omega⟩).val + 1 at hj2
          have hjk : k.val < j.val := by omega
          rw [congrArg Prod.snd (he_gt hcu), congrArg Prod.fst (he_gt hcu_succ), hidx]
          let m₀ : Fin r := ⟨u.val - 1, by omega⟩
          have hm0_cast : m₀.castSucc = ⟨u.val - 1, by omega⟩ := rfl
          have hm0_succ : m₀.succ = ⟨u.val, by omega⟩ := by ext; dsimp [m₀]; omega
          have hm := hmid m₀ ⟨j.val - 1, by omega⟩
            (by rw [hm0_cast]; dsimp only; omega) (by rw [hm0_succ]; dsimp only; omega)
          rw [hm0_cast] at hm; rw [hm0_succ] at hm
          exact ⟨hgt_mem hjk hm.1, hgt_mem hjk hm.2⟩
    have hlast' : ∀ j : Fin (m + 2), (s' (Fin.last (r + 1))).val < j.val →
        mapElemPath (sumEquivProdFin2 V) (PathComplex.cylBridge p k) j ∈
          (e' (Fin.last (r + 1))).1.2 := by
      intro j hj
      by_cases h2 : (Fin.last (r + 1)).val = c
      · rw [hs_eq (u := Fin.last (r + 1)) h2] at hj
        have hlast_idx : (⟨c - 1, by omega⟩ : Fin (r + 1)) = Fin.last r := by
          ext; simp [Fin.last] at h2 ⊢; omega
        have hC_eq : C = (e (Fin.last r)).1.2 := by
          dsimp [C]; split_ifs with hc0
          · simp [Fin.val_last] at h2; omega
          · rw [hlast_idx]
        have hlt_c := bold_lt_k_of_lt_card hs_mono k (t := Fin.last r)
          (by simp [Fin.last] at h2 ⊢; omega)
        rw [congrArg Prod.snd (he_eq h2), hC_eq]
        exact hgt_mem hj (hlast ⟨j.val - 1, by omega⟩ (by dsimp only; omega))
      · have hgt : c < (Fin.last (r + 1)).val := by simp [Fin.val_last] at h2 ⊢; omega
        have hlast_idx : (⟨(Fin.last (r + 1)).val - 1, by omega⟩ : Fin (r + 1)) = Fin.last r := by
          ext; simp [Fin.last]
        rw [hs_gt (u := Fin.last (r + 1)) hgt, hlast_idx] at hj
        have hk_le := bold_k_le_of_card_le hs_mono k (t := Fin.last r)
          (by simp [Fin.last] at h2 ⊢; omega)
        have hjk : k.val < j.val := by omega
        rw [congrArg Prod.snd (he_gt hgt), hlast_idx]
        exact hgt_mem hjk (hlast ⟨j.val - 1, by omega⟩ (by dsimp only; omega))
    exact Or.inr ⟨r + 1, e', s', hs'_mono, hinter', hfirst', hmid', hlast'⟩

/-- Lemma 3.10(ii) (, `\lambda^v`): the canonical inclusion of weighted path
complexes `[[\mathfrak{B}^v(G^\delta)]^\uparrow]^\delta \hookrightarrow
\mathfrak{B}^v(G^\delta \Box I_1)` sending `\mathrm{inl}\,v \mapsto (v, 0)` and
`\mathrm{inr}\,v \mapsto (v, 1)`. -/
def WeightedDirectedHypergraph.lambdaVertexWeighted {V R : Type*} [Fintype V] [CommRing R]
    (G : WeightedDirectedHypergraph V R) :
    WeightedPathComplex.Hom G.toBoldWeightedPathComplex.cylinder
      G.boxProdLine1.toBoldWeightedPathComplex where
  toFun := sumEquivProdFin2 V
  map_path {n q} hq := by
    rcases hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨m, p, k, hp, hm, hq⟩
    · exact G.inlHom.mapBoldPathComplex.map_path hp
    · exact G.inrHom.mapBoldPathComplex.map_path hp
    · subst hm
      have hq_eq : q = PathComplex.cylBridge p k := funext hq
      subst hq_eq
      exact cylBridge_mem_boxProdLine1_bold G.toDirectedHypergraph hp k
  weight_comp x := by cases x <;> rfl

/-- Lemma 3.10(ii): `\lambda^v` is injective on vertices and elementary paths,
and its restrictions along `i_\bullet` and `j_\bullet` coincide with `\mathfrak{B}^v(i)` and
`\mathfrak{B}^v(j)`. -/
theorem lemma_3_10_ii {V R : Type*} [Fintype V] [CommRing R]
    (G : WeightedDirectedHypergraph V R) :
    Function.Injective G.lambdaVertexWeighted ∧
    (∀ n : ℕ, Function.Injective
      (mapElemPath (G.lambdaVertexWeighted : V ⊕ V → V × Fin 2) (n := n))) ∧
    G.lambdaVertexWeighted.comp G.toBoldWeightedPathComplex.inlHom =
      G.inlVertexHom.mapBoldWeightedPathComplex ∧
    G.lambdaVertexWeighted.comp G.toBoldWeightedPathComplex.inrHom =
      G.inrVertexHom.mapBoldWeightedPathComplex :=
  ⟨(sumEquivProdFin2 V).injective,
   fun _ _ _ h ↦ funext fun j ↦ (sumEquivProdFin2 V).injective (congrFun h j),
   by ext1; rfl, by ext1; rfl⟩

lemma WeightedDirectedHypergraph.lambdaVertexWeighted_natural {V W R : Type*} [Fintype V]
    [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    (f : VertexWeightedHom G H) :
    (f.boxProdLine1.mapBoldWeightedPathComplex).comp G.lambdaVertexWeighted =
      H.lambdaVertexWeighted.comp (f.mapBoldWeightedPathComplex.cylinder) := by
  ext1; funext x; cases x <;> rfl

/-! ### Lemma 3.10(iii): `\mu^v` for `[\mathfrak{H}^2 \circ \mathfrak{E}]^v` -/

/-- Cylinder bridge preservation from `(\mathfrak{H}^2 \circ \mathfrak{E})(G)` into
`(\mathfrak{H}^2 \circ \mathfrak{E})(G \Box I_1)`. -/
lemma cylBridge_mem_boxProdLine1_densityTwo {V : Type*} [Fintype V]
    (G : DirectedHypergraph V) {m : ℕ} {p : ElemPath V m}
    (hp : p ∈ G.toDensityTwoPathComplex.paths m) (k : Fin (m + 1)) :
    mapElemPath (sumEquivProdFin2 V) (PathComplex.cylBridge p k) ∈
      G.boxProdLine1.toDensityTwoPathComplex.paths (m + 1) := by
  rw [DirectedHypergraph.mem_toDensityTwoPathComplex_paths] at hp ⊢
  intro j
  rcases cylBridge_step_rel p k j with ⟨j', i, h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1]
    rcases hp j' with ⟨e, he, ha, hb⟩
    exact ⟨(e.1 ×ˢ ({i} : Set (Fin 2)), e.2 ×ˢ ({i} : Set (Fin 2))),
      G.prod_singleton_mem_boxProdLine1_edges he i,
      ha.elim (fun h ↦ Or.inl ⟨h, rfl⟩) (fun h ↦ Or.inr ⟨h, rfl⟩),
      hb.elim (fun h ↦ Or.inl ⟨h, rfl⟩) (fun h ↦ Or.inr ⟨h, rfl⟩)⟩
  · rw [h0, h1]
    rcases G.cover_vertices (p k) with ⟨e, he, hpk | hpk⟩
    · exact ⟨(e.1 ×ˢ ({0} : Set (Fin 2)), e.1 ×ˢ ({1} : Set (Fin 2))),
        G.step_mem_boxProdLine1_edges (Or.inl ⟨e.2, he⟩) ⟨rfl, rfl⟩,
        Or.inl ⟨hpk, rfl⟩, Or.inr ⟨hpk, rfl⟩⟩
    · exact ⟨(e.2 ×ˢ ({0} : Set (Fin 2)), e.2 ×ˢ ({1} : Set (Fin 2))),
        G.step_mem_boxProdLine1_edges (Or.inr ⟨e.1, he⟩) ⟨rfl, rfl⟩,
        Or.inl ⟨hpk, rfl⟩, Or.inr ⟨hpk, rfl⟩⟩

/-- Lemma 3.10(iii) (, `\mu^v`): the canonical inclusion of weighted path
complexes `[[[\mathfrak{H}^2 \circ \mathfrak{E}]^v(G^\delta)]^\uparrow]^\delta \hookrightarrow
[\mathfrak{H}^2 \circ \mathfrak{E}]^v(G^\delta \Box I_1)` sending `\mathrm{inl}\,v \mapsto (v, 0)`
and `\mathrm{inr}\,v \mapsto (v, 1)`. -/
def WeightedDirectedHypergraph.muVertexWeighted {V R : Type*} [Fintype V] [CommRing R]
    (G : WeightedDirectedHypergraph V R) :
    WeightedPathComplex.Hom G.toDensityTwoWeightedPathComplex.cylinder
      G.boxProdLine1.toDensityTwoWeightedPathComplex where
  toFun := sumEquivProdFin2 V
  map_path {n q} hq := by
    rcases hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨m, p, k, hp, hm, hq⟩
    · exact G.inlHom.mapDensityTwoPathComplex.map_path hp
    · exact G.inrHom.mapDensityTwoPathComplex.map_path hp
    · subst hm
      have hq_eq : q = PathComplex.cylBridge p k := funext hq
      subst hq_eq
      exact cylBridge_mem_boxProdLine1_densityTwo G.toDirectedHypergraph hp k
  weight_comp x := by cases x <;> rfl

/-- Lemma 3.10(iii): `\mu^v` is injective on vertices and elementary paths,
and its restrictions along `i_\bullet` and `j_\bullet` coincide with
`[\mathfrak{H}^2 \circ \mathfrak{E}]^v(i)` and
`[\mathfrak{H}^2 \circ \mathfrak{E}]^v(j)`. -/
theorem lemma_3_10_iii {V R : Type*} [Fintype V] [CommRing R]
    (G : WeightedDirectedHypergraph V R) :
    Function.Injective G.muVertexWeighted ∧
    (∀ n : ℕ, Function.Injective
      (mapElemPath (G.muVertexWeighted : V ⊕ V → V × Fin 2) (n := n))) ∧
    G.muVertexWeighted.comp G.toDensityTwoWeightedPathComplex.inlHom =
      G.inlVertexHom.mapDensityTwoWeightedPathComplex ∧
    G.muVertexWeighted.comp G.toDensityTwoWeightedPathComplex.inrHom =
      G.inrVertexHom.mapDensityTwoWeightedPathComplex :=
  ⟨(sumEquivProdFin2 V).injective,
   fun _ _ _ h ↦ funext fun j ↦ (sumEquivProdFin2 V).injective (congrFun h j),
   by ext1; rfl, by ext1; rfl⟩

lemma WeightedDirectedHypergraph.muVertexWeighted_natural {V W R : Type*} [Fintype V]
    [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    (f : VertexWeightedHom G H) :
    (f.boxProdLine1.mapDensityTwoWeightedPathComplex).comp G.muVertexWeighted =
      H.muVertexWeighted.comp (f.mapDensityTwoWeightedPathComplex.cylinder) := by
  ext1; funext x; cases x <;> rfl

end Lemma310

section Theorem311

private lemma weightedHomotopic_of_map
    {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    (Φ_G : WeightedPathComplex V R) (Φ_H : WeightedPathComplex W R)
    (Φ_cyl : WeightedPathComplex (V × Fin 2) R)
    (mapΦ_GH : VertexWeightedHom G H → WeightedPathComplex.Hom Φ_G Φ_H)
    (mapΦ_cylG : VertexWeightedHom G G.boxProdLine1 → WeightedPathComplex.Hom Φ_G Φ_cyl)
    (mapΦ_cylH : VertexWeightedHom G.boxProdLine1 H → WeightedPathComplex.Hom Φ_cyl Φ_H)
    (hcomp : ∀ (ψ : VertexWeightedHom G.boxProdLine1 H) (φ : VertexWeightedHom G G.boxProdLine1),
      mapΦ_GH (ψ.comp φ) = (mapΦ_cylH ψ).comp (mapΦ_cylG φ))
    (η : WeightedPathComplex.Hom Φ_G.cylinder Φ_cyl)
    (hinl : η.comp Φ_G.inlHom = mapΦ_cylG G.inlVertexHom)
    (hinr : η.comp Φ_G.inrHom = mapΦ_cylG G.inrVertexHom)
    {f g : VertexWeightedHom G H} (hfg : VertexWeightedHomotopic f g) :
    WeightedHomotopic (mapΦ_GH f) (mapΦ_GH g) := by
  induction hfg with
  | rel _ _ hstep =>
    rcases hstep with ⟨F, hF0, hF1⟩
    refine Relation.EqvGen.rel _ _ ⟨(mapΦ_cylH F).comp η, ?_, ?_⟩
    · rw [WeightedPathComplex.Hom.comp_assoc, hinl, ← hcomp, hF0]
    · rw [WeightedPathComplex.Hom.comp_assoc, hinr, ← hcomp, hF1]
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- Theorem 3.11 (, `\chi = \mathbf{c}`): if `f^v, g^v : G_1^\delta \to G_2^\delta`
are vertex-weighted homotopic morphisms and `\delta_{V_1}(v)` is invertible in `R` for every
`v \in V_1`, then `f_*^v = g_*^v : H_n^{\mathbf{c/v}}(G_1^\delta) \to
H_n^{\mathbf{c/v}}(G_2^\delta)` for all `n \ge 0`. -/
theorem theorem_3_11_choice {V₁ V₂ : Type u} {R : Type v} [Fintype V₁] [Fintype V₂] [CommRing R]
    {G₁ : WeightedDirectedHypergraph V₁ R} {G₂ : WeightedDirectedHypergraph V₂ R}
    {f g : VertexWeightedHom G₁ G₂}
    (hfg : VertexWeightedHomotopic f g)
    (hunit : ∀ v : V₁, IsUnit (G₁.weight v))
    (n : ℕ) :
    choiceVertexWeightedHomologyMap f n = choiceVertexWeightedHomologyMap g n :=
  theorem_2_6 (weightedHomotopic_of_map G₁.toChoiceWeightedPathComplex
    G₂.toChoiceWeightedPathComplex G₁.boxProdLine1.toChoiceWeightedPathComplex
    (fun φ ↦ φ.mapChoiceWeightedPathComplex) (fun φ ↦ φ.mapChoiceWeightedPathComplex)
    (fun φ ↦ φ.mapChoiceWeightedPathComplex) VertexWeightedHom.mapChoiceWeightedPathComplex_comp
    G₁.iotaVertexWeighted G₁.iotaVertexWeighted_comp_inl G₁.iotaVertexWeighted_comp_inr hfg)
    hunit n

/-- Theorem 3.11 (, `\chi = \mathbf{b}`): if `f^v, g^v : G_1^\delta \to G_2^\delta`
are vertex-weighted homotopic morphisms and `\delta_{V_1}(v)` is invertible in `R` for every
`v \in V_1`, then `f_*^v = g_*^v : H_n^{\mathbf{b/v}}(G_1^\delta) \to
H_n^{\mathbf{b/v}}(G_2^\delta)` for all `n \ge 0`. -/
theorem theorem_3_11_bold {V₁ V₂ : Type u} {R : Type v} [Fintype V₁] [Fintype V₂] [CommRing R]
    {G₁ : WeightedDirectedHypergraph V₁ R} {G₂ : WeightedDirectedHypergraph V₂ R}
    {f g : VertexWeightedHom G₁ G₂}
    (hfg : VertexWeightedHomotopic f g)
    (hunit : ∀ v : V₁, IsUnit (G₁.weight v))
    (n : ℕ) :
    boldVertexWeightedHomologyMap f n = boldVertexWeightedHomologyMap g n :=
  theorem_2_6 (weightedHomotopic_of_map G₁.toBoldWeightedPathComplex
    G₂.toBoldWeightedPathComplex G₁.boxProdLine1.toBoldWeightedPathComplex
    (fun φ ↦ φ.mapBoldWeightedPathComplex) (fun φ ↦ φ.mapBoldWeightedPathComplex)
    (fun φ ↦ φ.mapBoldWeightedPathComplex) VertexWeightedHom.mapBoldWeightedPathComplex_comp
    G₁.lambdaVertexWeighted (lemma_3_10_ii G₁).2.2.1 (lemma_3_10_ii G₁).2.2.2 hfg)
    hunit n

/-- Theorem 3.11 (, `\chi = 2`): if `f^v, g^v : G_1^\delta \to G_2^\delta`
are vertex-weighted homotopic morphisms and `\delta_{V_1}(v)` is invertible in `R` for every
`v \in V_1`, then `f_*^v = g_*^v : H_n^{2/v}(G_1^\delta) \to H_n^{2/v}(G_2^\delta)` for all
`n \ge 0`. -/
theorem theorem_3_11_densityTwo {V₁ V₂ : Type u} {R : Type v} [Fintype V₁] [Fintype V₂]
    [CommRing R] {G₁ : WeightedDirectedHypergraph V₁ R} {G₂ : WeightedDirectedHypergraph V₂ R}
    {f g : VertexWeightedHom G₁ G₂}
    (hfg : VertexWeightedHomotopic f g)
    (hunit : ∀ v : V₁, IsUnit (G₁.weight v))
    (n : ℕ) :
    densityTwoVertexWeightedHomologyMap f n = densityTwoVertexWeightedHomologyMap g n :=
  theorem_2_6 (weightedHomotopic_of_map G₁.toDensityTwoWeightedPathComplex
    G₂.toDensityTwoWeightedPathComplex G₁.boxProdLine1.toDensityTwoWeightedPathComplex
    (fun φ ↦ φ.mapDensityTwoWeightedPathComplex) (fun φ ↦ φ.mapDensityTwoWeightedPathComplex)
    (fun φ ↦ φ.mapDensityTwoWeightedPathComplex)
    VertexWeightedHom.mapDensityTwoWeightedPathComplex_comp
    G₁.muVertexWeighted (lemma_3_10_iii G₁).2.2.1 (lemma_3_10_iii G₁).2.2.2 hfg)
    hunit n

/-- Theorem 3.11: if `f^v, g^v : G_1^\delta \to G_2^\delta` are vertex-weighted
homotopic morphisms and `\delta_{V_1}(v)` is invertible in `R` for every `v \in V_1`, then the
induced homomorphisms `f_*^v, g_*^v : H_n^{\chi/\mathbf{v}}(G_1^\delta) \to
H_n^{\chi/\mathbf{v}}(G_2^\delta)` coincide for `\chi \in \{\mathbf{c}, \mathbf{b}, 2\}` and
all `n \ge 0`. -/
theorem theorem_3_11 {V₁ V₂ : Type u} {R : Type v} [Fintype V₁] [Fintype V₂] [CommRing R]
    {G₁ : WeightedDirectedHypergraph V₁ R} {G₂ : WeightedDirectedHypergraph V₂ R}
    {f g : VertexWeightedHom G₁ G₂}
    (hfg : VertexWeightedHomotopic f g)
    (hunit : ∀ v : V₁, IsUnit (G₁.weight v))
    (n : ℕ) :
    choiceVertexWeightedHomologyMap f n = choiceVertexWeightedHomologyMap g n ∧
      boldVertexWeightedHomologyMap f n = boldVertexWeightedHomologyMap g n ∧
      densityTwoVertexWeightedHomologyMap f n = densityTwoVertexWeightedHomologyMap g n :=
  ⟨theorem_3_11_choice hfg hunit n,
   theorem_3_11_bold hfg hunit n,
   theorem_3_11_densityTwo hfg hunit n⟩

/-- Non-vacuity witness for Theorem 3.11: on the directed hypergraph
`G = (\{0, 1, 2\}, \{(\{0, 1\}, \{2\})\})` with unit weights over `\mathbb{Z}`, the distinct
vertex-weighted morphisms `i_\bullet, j_\bullet : G^\delta \to G^\delta \Box I_1` are
vertex-weighted homotopic via `\mathrm{id}_{G^\delta \Box I_1}` and induce equal homomorphisms
on `H_n^{\mathbf{c/v}}`, `H_n^{\mathbf{b/v}}`, and `H_n^{2/v}` for every `n \ge 0`. -/
theorem theorem_3_11_nonvacuity_witness :
    counterexample310iHypergraph.inlVertexHom ≠ counterexample310iHypergraph.inrVertexHom ∧
    VertexWeightedHomotopic counterexample310iHypergraph.inlVertexHom
      counterexample310iHypergraph.inrVertexHom ∧
    ∀ n : ℕ,
      choiceVertexWeightedHomologyMap counterexample310iHypergraph.inlVertexHom n =
        choiceVertexWeightedHomologyMap counterexample310iHypergraph.inrVertexHom n ∧
      boldVertexWeightedHomologyMap counterexample310iHypergraph.inlVertexHom n =
        boldVertexWeightedHomologyMap counterexample310iHypergraph.inrVertexHom n ∧
      densityTwoVertexWeightedHomologyMap counterexample310iHypergraph.inlVertexHom n =
        densityTwoVertexWeightedHomologyMap counterexample310iHypergraph.inrVertexHom n := by
  have hhom : VertexWeightedHomotopic counterexample310iHypergraph.inlVertexHom
      counterexample310iHypergraph.inrVertexHom :=
    Relation.EqvGen.rel _ _ ⟨VertexWeightedHom.id counterexample310iHypergraph.boxProdLine1,
      VertexWeightedHom.id_comp _, VertexWeightedHom.id_comp _⟩
  refine ⟨fun h ↦ absurd (congrArg (fun φ ↦ (φ.toVertex 0).2) h) (by decide),
    hhom, theorem_3_11 hhom fun _ ↦ isUnit_one⟩

end Theorem311

end Papers.arxiv_2204_07813
