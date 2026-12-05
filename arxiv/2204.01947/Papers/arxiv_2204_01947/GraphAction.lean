module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gordon F. Royle, Cheryl E. Praeger, S. P.
   Glasby, Saul D. Freedman, Alice Devillers, "Tournaments and Even Graphs are Equinumerous",
   arXiv:2204.01947, https://arxiv.org/abs/2204.01947, DOI:
   https://doi.org/10.1007/s10801-022-01197-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Tournament
public import PaperLib.GroupTheory.Perm.FirstReturn.Basic
public import Mathlib.Algebra.Order.Group.End

/-!
# Permutation Actions on Simple Graphs and Digraphs, and Counting Unlabelled Graphs

This module formalizes the permutation-group action setup for counting unlabelled graphs and
tournaments from Royle, Praeger, Glasby, Freedman, and Devillers, *Tournaments and Even Graphs
are Equinumerous* (`tournaments-arxiv.tex`, Sections 1–2), inside
`Papers.arxiv_2204_01947`:

1. **Cauchy–Frobenius orbit counting**: rational averaging form
   `Papers.arxiv_2204_01947.card_orbitRel_quotient_eq_average_fixedBy` of the orbit-counting
   theorem.
2. **Simple-graph actions, edge-pair permutations, and graph counting**:
   - `Papers.arxiv_2204_01947.EdgePair`: unordered pairs `{u, v}` of distinct vertices;
   - `Papers.arxiv_2204_01947.instMulActionPermSimpleGraph`: scoped left action
     `g • G := G.comap ⇑g⁻¹` of `Equiv.Perm V` on `SimpleGraph V`, with
     `graph_perm_smul_def`, `graph_perm_smul_adj`, `graph_perm_smul_adj_apply`,
     `graph_perm_smul_eq_map`, `mem_edgeSet_perm_smul`, `edgeSet_perm_smul`, and
     `graphPermSmulIso`;
   - `Papers.arxiv_2204_01947.edgePerm` and `Papers.arxiv_2204_01947.edgePermHom`: induced
     permutation of `EdgePair V`;
   - `Papers.arxiv_2204_01947.GraphIsoClass`,
     `Papers.arxiv_2204_01947.nonempty_graphIso_iff_orbitRel`,
     `Papers.arxiv_2204_01947.graphIsoClass_mk_eq_iff`,
     `Papers.arxiv_2204_01947.stabilizerEquivGraphIso`, and
     `Papers.arxiv_2204_01947.card_graphOrbit_mul_card_iso_eq_factorial`: identification of
     `Equiv.Perm V`-orbits with graph isomorphism classes and stabilizers with graph automorphism
     groups `G ≃g G`;
   - `Papers.arxiv_2204_01947.fixedByGraphEquiv` and
     `Papers.arxiv_2204_01947.card_fixedBy_graph`: identification of `g`-fixed simple graphs
     with Boolean colourings of `edgePerm g`-orbits, yielding `|fix(g)| = 2 ^ o(edgePerm g)`;
   - `Papers.arxiv_2204_01947.card_graphIsoClass_mul_factorial`,
     `Papers.arxiv_2204_01947.card_graphIsoClass_eq_average`, and
     `Papers.arxiv_2204_01947.card_graphIsoClass_eq_average_fin`: unlabelled graph counting
     formulas `(1 / |V|!) * ∑ g, 2 ^ o(edgePerm g)` and `(1 / n!) * ∑ g, 2 ^ o(edgePerm g)`;
   - `Papers.arxiv_2204_01947.orbitCount_edgePerm_finRotate_four` and
     `Papers.arxiv_2204_01947.card_fixedBy_graph_finRotate_four`: concrete `Fin 4` illustration
     for the 4-cycle `(0 1 2 3)`, which has `2` edge-pair orbits and `4` fixed graphs.
3. **Digraph actions and tournament invariance**:
   - `Papers.arxiv_2204_01947.instMulActionPermDigraph`: scoped left action
     `g • D := ⟨fun u v ↦ D.Adj (g⁻¹ u) (g⁻¹ v)⟩` of `Equiv.Perm V` on `Digraph V`, with
     `digraph_perm_smul_def`, `digraph_perm_smul_adj`, `digraph_perm_smul_adj_apply`,
     `digraph_perm_smul_reverse`, `toSimpleGraphInclusive_perm_smul`, `digraphPermSmulIso`,
     `perm_smul_isLoopless_iff`, `perm_smul_isOriented_iff`, `perm_smul_isTournament_iff`, and
     `perm_smul_isOrientationOf_iff`;
   - `Papers.arxiv_2204_01947.DigraphIsoClass`,
     `Papers.arxiv_2204_01947.nonempty_digraphIso_iff_orbitRel`,
     `Papers.arxiv_2204_01947.digraphIsoClass_mk_eq_iff`, and
     `Papers.arxiv_2204_01947.stabilizerEquivDigraphIso`: identification of
     `Equiv.Perm V`-orbits with digraph isomorphism classes and stabilizers with digraph
     automorphism groups `D.Iso D`.

## Main declarations

- `Papers.arxiv_2204_01947.card_orbitRel_quotient_eq_average_fixedBy`
- `Papers.arxiv_2204_01947.EdgePair`, `Papers.arxiv_2204_01947.instMulActionPermSimpleGraph`,
  `Papers.arxiv_2204_01947.edgePerm`, `Papers.arxiv_2204_01947.edgePermHom`,
  `Papers.arxiv_2204_01947.GraphIsoClass`,
  `Papers.arxiv_2204_01947.nonempty_graphIso_iff_orbitRel`,
  `Papers.arxiv_2204_01947.stabilizerEquivGraphIso`,
  `Papers.arxiv_2204_01947.fixedByGraphEquiv`, `Papers.arxiv_2204_01947.card_fixedBy_graph`,
  `Papers.arxiv_2204_01947.card_graphIsoClass_mul_factorial`,
  `Papers.arxiv_2204_01947.card_graphIsoClass_eq_average`,
  `Papers.arxiv_2204_01947.card_graphIsoClass_eq_average_fin`,
  `Papers.arxiv_2204_01947.orbitCount_edgePerm_finRotate_four`,
  `Papers.arxiv_2204_01947.card_fixedBy_graph_finRotate_four`
- `Papers.arxiv_2204_01947.instMulActionPermDigraph`,
  `Papers.arxiv_2204_01947.DigraphIsoClass`,
  `Papers.arxiv_2204_01947.nonempty_digraphIso_iff_orbitRel`,
  `Papers.arxiv_2204_01947.stabilizerEquivDigraphIso`,
  `Papers.arxiv_2204_01947.perm_smul_isTournament_iff`

## Source correspondence

- `tournaments-arxiv.tex` (`arXiv:2204.01947`), Sections 1–2:
  - Section 1 (`\section{Introduction}`): graphs, automorphisms, tournaments, and unlabelled
    isomorphism classes.
  - Section 2: `Papers.arxiv_2204_01947.EdgePair`,
    `Papers.arxiv_2204_01947.instMulActionPermSimpleGraph`,
    `Papers.arxiv_2204_01947.edgePerm`, `Papers.arxiv_2204_01947.GraphIsoClass`,
    `Papers.arxiv_2204_01947.nonempty_graphIso_iff_orbitRel`,
    `Papers.arxiv_2204_01947.stabilizerEquivGraphIso`.
  - Theorem :
    `Papers.arxiv_2204_01947.card_orbitRel_quotient_eq_average_fixedBy`.
  - Fixed-graph counting and Eq. `\eqref{exp:graphs}`:
    `Papers.arxiv_2204_01947.fixedByGraphEquiv`,
    `Papers.arxiv_2204_01947.card_fixedBy_graph`,
    `Papers.arxiv_2204_01947.card_graphIsoClass_mul_factorial`,
    `Papers.arxiv_2204_01947.card_graphIsoClass_eq_average`,
    `Papers.arxiv_2204_01947.card_graphIsoClass_eq_average_fin`.
  - Four-vertex example `(1, 2, 3, 4)`:
    `Papers.arxiv_2204_01947.orbitCount_edgePerm_finRotate_four`,
    `Papers.arxiv_2204_01947.card_fixedBy_graph_finRotate_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_01947

section CauchyFrobenius

open MulAction

/-- **Cauchy–Frobenius theorem (orbit-counting formula)** in `ℚ`: the number of orbits of a finite
group `G` acting on a finite type `Ω` equals `(1 / |G|) * ∑ g : G, |fixedBy Ω g|`. -/
theorem card_orbitRel_quotient_eq_average_fixedBy {G Ω : Type*} [Group G] [MulAction G Ω]
    [Fintype G] [∀ g : G, Fintype (fixedBy Ω g)] [Fintype (orbitRel.Quotient G Ω)] :
    (Fintype.card (orbitRel.Quotient G Ω) : ℚ) =
      (1 / (Fintype.card G : ℚ)) * ∑ g : G, (Fintype.card (fixedBy Ω g) : ℚ) := by
  have hsum :
      (∑ g : G, (Fintype.card (fixedBy Ω g) : ℚ)) =
        (Fintype.card (orbitRel.Quotient G Ω) : ℚ) * (Fintype.card G : ℚ) := by
    exact_mod_cast sum_card_fixedBy_eq_card_orbits_mul_card_group G Ω
  have hG : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hsum, one_div, mul_comm, mul_assoc, mul_inv_cancel₀ hG, mul_one]

end CauchyFrobenius

section SimpleGraphAction

variable {V : Type*}

/-- Unordered pairs `{u, v}` of distinct vertices of `V`, representing potential edges of a
simple graph on `V`. -/
abbrev EdgePair (V : Type*) : Type _ := {e : Sym2 V // ¬ e.IsDiag}

/-- Left permutation action on simple graphs: `g • G` has edge `{g u, g v}` iff `G` has edge
`{u, v}`, defined contravariantly via `G.comap ⇑g⁻¹`. -/
scoped instance instMulActionPermSimpleGraph : MulAction (Equiv.Perm V) (SimpleGraph V) where
  smul g G := G.comap ⇑g⁻¹
  one_smul G := by ext u v; rfl
  mul_smul g₁ g₂ G := by ext u v; rfl

/-- Definitional unfolding of the permutation action on `SimpleGraph V`. -/
lemma graph_perm_smul_def (g : Equiv.Perm V) (G : SimpleGraph V) :
    g • G = G.comap ⇑g⁻¹ := rfl

/-- Adjacency characterization for the permutation action on `SimpleGraph V`. -/
@[scoped simp, scoped grind =]
theorem graph_perm_smul_adj (g : Equiv.Perm V) (G : SimpleGraph V) (u v : V) :
    (g • G).Adj u v ↔ G.Adj (g⁻¹ u) (g⁻¹ v) := .rfl

/-- Applying `g` to both vertices recovers adjacency in `G` under `g • G`. -/
theorem graph_perm_smul_adj_apply (g : Equiv.Perm V) (G : SimpleGraph V) (u v : V) :
    (g • G).Adj (g u) (g v) ↔ G.Adj u v := by simp

/-- The permutation action `g • G` coincides with `G.map g.toEmbedding`. -/
theorem graph_perm_smul_eq_map (g : Equiv.Perm V) (G : SimpleGraph V) :
    g • G = G.map g.toEmbedding := SimpleGraph.comap_symm G g

/-- Membership in `(g • G).edgeSet` corresponds to pulling back along `g⁻¹`. -/
@[scoped simp]
theorem mem_edgeSet_perm_smul (g : Equiv.Perm V) (G : SimpleGraph V) (e : Sym2 V) :
    e ∈ (g • G).edgeSet ↔ e.map ⇑g⁻¹ ∈ G.edgeSet := by
  induction e using Sym2.ind; rfl

/-- The edge set of `g • G` is the image of `G.edgeSet` under `Sym2.map ⇑g`. -/
theorem edgeSet_perm_smul (g : Equiv.Perm V) (G : SimpleGraph V) :
    (g • G).edgeSet = Sym2.map ⇑g '' G.edgeSet := by
  rw [graph_perm_smul_eq_map, SimpleGraph.edgeSet_map]; rfl

/-- Graph isomorphism `G ≃g (g • G)` induced by a vertex permutation `g`. -/
def graphPermSmulIso (g : Equiv.Perm V) (G : SimpleGraph V) : G ≃g (g • G) where
  toEquiv := g
  map_rel_iff' := by simp

/-- Definitional unfolding of `graphPermSmulIso`. -/
lemma graphPermSmulIso_def (g : Equiv.Perm V) (G : SimpleGraph V) :
    graphPermSmulIso g G = ⟨g, by simp⟩ := by rfl

/-- Evaluating `graphPermSmulIso g G` at a vertex returns `g v`. -/
@[scoped simp]
theorem graphPermSmulIso_apply (g : Equiv.Perm V) (G : SimpleGraph V) (v : V) :
    graphPermSmulIso g G v = g v := by rfl

/-- Evaluating `(graphPermSmulIso g G).symm` at a vertex returns `g⁻¹ v`. -/
@[scoped simp]
theorem graphPermSmulIso_symm_apply (g : Equiv.Perm V) (G : SimpleGraph V) (v : V) :
    (graphPermSmulIso g G).symm v = g⁻¹ v := by rfl

/-- The permutation of unordered distinct vertex pairs `EdgePair V` induced by `g : Equiv.Perm V`.
-/
def edgePerm (g : Equiv.Perm V) : Equiv.Perm (EdgePair V) where
  toFun e := ⟨e.1.map ⇑g, (Sym2.isDiag_map g.injective).not.mpr e.2⟩
  invFun e := ⟨e.1.map ⇑g⁻¹, (Sym2.isDiag_map g⁻¹.injective).not.mpr e.2⟩
  left_inv e := Subtype.ext (by simp [Sym2.map_map])
  right_inv e := Subtype.ext (by simp [Sym2.map_map])

/-- Definitional unfolding of `edgePerm`. -/
lemma edgePerm_def (g : Equiv.Perm V) :
    edgePerm g =
      ⟨fun e ↦ ⟨e.1.map ⇑g, (Sym2.isDiag_map g.injective).not.mpr e.2⟩,
       fun e ↦ ⟨e.1.map ⇑g⁻¹, (Sym2.isDiag_map g⁻¹.injective).not.mpr e.2⟩,
       fun e ↦ Subtype.ext (by simp [Sym2.map_map]),
       fun e ↦ Subtype.ext (by simp [Sym2.map_map])⟩ := by rfl

/-- Applying `edgePerm g` to a distinct vertex pair maps its endpoints by `g`. -/
@[scoped simp]
theorem edgePerm_apply (g : Equiv.Perm V) (e : EdgePair V) :
    edgePerm g e = ⟨e.1.map ⇑g, (Sym2.isDiag_map g.injective).not.mpr e.2⟩ := by rfl

/-- The identity vertex permutation induces the identity permutation on `EdgePair V`. -/
@[scoped simp]
theorem edgePerm_one : edgePerm (1 : Equiv.Perm V) = 1 := by ext ⟨e, he⟩; simp

/-- `edgePerm` preserves permutation multiplication. -/
theorem edgePerm_mul (g₁ g₂ : Equiv.Perm V) :
    edgePerm (g₁ * g₂) = edgePerm g₁ * edgePerm g₂ := by ext ⟨e, he⟩; simp [Sym2.map_map]

/-- Inverting `edgePerm g` agrees with `edgePerm g⁻¹`. -/
@[scoped simp]
theorem edgePerm_inv (g : Equiv.Perm V) : (edgePerm g)⁻¹ = edgePerm g⁻¹ := by ext ⟨e, he⟩; rfl

/-- Group homomorphism `Equiv.Perm V →* Equiv.Perm (EdgePair V)` induced by vertex permutations.
-/
def edgePermHom (V : Type*) : Equiv.Perm V →* Equiv.Perm (EdgePair V) where
  toFun := edgePerm
  map_one' := edgePerm_one
  map_mul' := edgePerm_mul

/-- Definitional unfolding of `edgePermHom`. -/
lemma edgePermHom_def (V : Type*) :
    edgePermHom V = { toFun := edgePerm, map_one' := edgePerm_one, map_mul' := edgePerm_mul } := by
  rfl

/-- Applying `edgePermHom V` to `g` yields `edgePerm g`. -/
@[scoped simp]
theorem edgePermHom_apply (g : Equiv.Perm V) : edgePermHom V g = edgePerm g := by rfl

/-- Isomorphism classes (unlabelled graphs) on `V` as orbits of `Equiv.Perm V` on
`SimpleGraph V`. -/
abbrev GraphIsoClass (V : Type*) : Type _ :=
  MulAction.orbitRel.Quotient (Equiv.Perm V) (SimpleGraph V)

/-- Noncomputable finiteness of `MulAction.fixedBy (SimpleGraph V) g` over a finite vertex type.
-/
noncomputable scoped instance instFintypeFixedByGraph [Fintype V] (g : Equiv.Perm V) :
    Fintype (MulAction.fixedBy (SimpleGraph V) g) := Fintype.ofFinite _

/-- Noncomputable finiteness of `GraphIsoClass V` over a finite vertex type. -/
noncomputable scoped instance instFintypeGraphIsoClass [Fintype V] :
    Fintype (GraphIsoClass V) := Fintype.ofFinite _

/-- Two simple graphs on `V` are isomorphic if and only if they lie in the same `Equiv.Perm V`
orbit. -/
theorem nonempty_graphIso_iff_orbitRel {G H : SimpleGraph V} :
    Nonempty (G ≃g H) ↔ MulAction.orbitRel (Equiv.Perm V) (SimpleGraph V) G H := by
  constructor
  · rintro ⟨φ⟩
    refine ⟨φ.toEquiv⁻¹, ?_⟩
    ext u v
    change (φ.toEquiv⁻¹ • H).Adj u v ↔ G.Adj u v
    simpa [graph_perm_smul_adj] using φ.map_rel_iff
  · rintro ⟨g, hg⟩
    change g • H = G at hg
    refine ⟨⟨g⁻¹, fun {u v} ↦ ?_⟩⟩
    have hadj : (g • H).Adj u v ↔ G.Adj u v := by rw [hg]
    simpa only [graph_perm_smul_adj, Equiv.Perm.coe_inv] using hadj

/-- Two simple graphs represent the same `GraphIsoClass V` element if and only if they are
isomorphic. -/
theorem graphIsoClass_mk_eq_iff {G H : SimpleGraph V} :
    (Quotient.mk (MulAction.orbitRel (Equiv.Perm V) (SimpleGraph V)) G : GraphIsoClass V) =
      Quotient.mk _ H ↔ Nonempty (G ≃g H) :=
  Quotient.eq.trans nonempty_graphIso_iff_orbitRel.symm

/-- Multiplicative isomorphism between the `Equiv.Perm V`-stabilizer of `G` and the graph
automorphism group `G ≃g G`. -/
def stabilizerEquivGraphIso (G : SimpleGraph V) :
    MulAction.stabilizer (Equiv.Perm V) G ≃* (G ≃g G) where
  toFun g := ⟨g.1, fun {u v} ↦ by
    have hst : (g.1 • G).Adj (g.1 u) (g.1 v) ↔ G.Adj (g.1 u) (g.1 v) := by
      rw [MulAction.mem_stabilizer_iff.mp g.2]
    simpa only [graph_perm_smul_adj, Equiv.Perm.coe_inv, Equiv.symm_apply_apply] using hst.symm⟩
  invFun φ := ⟨φ.toEquiv, by
    ext u v
    change (φ.toEquiv • G).Adj u v ↔ G.Adj u v
    simp only [graph_perm_smul_adj, Equiv.Perm.coe_inv]
    exact (φ.map_rel_iff (a := φ.symm u) (b := φ.symm v)).symm.trans
      (by simp only [RelIso.apply_symm_apply])⟩
  left_inv g := Subtype.ext (Equiv.ext fun _ ↦ rfl)
  right_inv φ := RelIso.ext fun _ ↦ rfl
  map_mul' g₁ g₂ := RelIso.ext fun _ ↦ rfl

/-- Definitional unfolding of `stabilizerEquivGraphIso`. -/
lemma stabilizerEquivGraphIso_def (G : SimpleGraph V)
    (g : MulAction.stabilizer (Equiv.Perm V) G) :
    (stabilizerEquivGraphIso G g).toEquiv = g.1 := Equiv.ext fun _ ↦ rfl

/-- Applying `stabilizerEquivGraphIso G g` to a vertex `v` gives `g.1 v`. -/
@[scoped simp]
theorem stabilizerEquivGraphIso_apply (G : SimpleGraph V)
    (g : MulAction.stabilizer (Equiv.Perm V) G) (v : V) :
    stabilizerEquivGraphIso G g v = g.1 v := by rfl

/-- The inverse of `stabilizerEquivGraphIso G` sends an automorphism `φ : G ≃g G` to its
underlying vertex permutation. -/
@[scoped simp]
theorem stabilizerEquivGraphIso_symm_apply (G : SimpleGraph V) (φ : G ≃g G) (v : V) :
    ((stabilizerEquivGraphIso G).symm φ : Equiv.Perm V) v = φ v := by rfl

/-- Orbit-stabilizer theorem for simple graphs: the orbit size of `G` times `|G ≃g G|` equals
`|V|!`. -/
theorem card_graphOrbit_mul_card_iso_eq_factorial [Fintype V] (G : SimpleGraph V)
    [Fintype (MulAction.orbit (Equiv.Perm V) G)] [Fintype (G ≃g G)] :
    Fintype.card (MulAction.orbit (Equiv.Perm V) G) * Fintype.card (G ≃g G) =
      (Fintype.card V).factorial := by
  classical
  rw [← Fintype.card_perm, ← Fintype.card_congr (stabilizerEquivGraphIso G).toEquiv]
  exact MulAction.card_orbit_mul_card_stabilizer_eq_card_group (Equiv.Perm V) G

/-- Simple graphs fixed by `g` correspond bijectively to Boolean colourings of the cycle orbits of
`edgePerm g` on `EdgePair V`. -/
noncomputable def fixedByGraphEquiv (g : Equiv.Perm V) :
    MulAction.fixedBy (SimpleGraph V) g ≃
      (Quotient (Equiv.Perm.SameCycle.setoid (edgePerm g)) → Bool) := by
  classical
  refine
    { toFun := fun G ↦
        (TauCeti.invariantColouringEquiv (edgePerm g)).symm
          ⟨fun e ↦ decide (e.1 ∈ G.1.edgeSet), funext fun e ↦ ?_⟩
      invFun := fun c ↦
        ⟨{ Adj := fun u v ↦
            ∃ h : u ≠ v, c (Quotient.mk _ ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩) = true
           symm.symm := fun u v ⟨h, hc⟩ ↦ ⟨h.symm, by simpa [Sym2.eq_swap] using hc⟩
           loopless.irrefl := fun u ⟨h, _⟩ ↦ h rfl }, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have hG : g • G.1 = G.1 := G.2
    have hmem : (edgePerm g e).1 ∈ G.1.edgeSet ↔ e.1 ∈ G.1.edgeSet := by
      conv_lhs => rw [← hG]
      rw [mem_edgeSet_perm_smul, edgePerm_apply, Sym2.map_map]; simp
    simp only [Function.comp_apply]
    rw [decide_eq_decide]
    exact hmem
  · ext u v; simp only [graph_perm_smul_adj]
    constructor
    · rintro ⟨hne, hc⟩
      have hne' : u ≠ v := fun h ↦ hne (by simp [h])
      have hsc : (edgePerm g).SameCycle ⟨s(g⁻¹ u, g⁻¹ v), Sym2.mk_isDiag_iff.not.mpr hne⟩
          ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr hne'⟩ :=
        ⟨1, Subtype.ext (by simp [Sym2.map_mk])⟩
      exact ⟨hne', by rwa [← Quotient.sound (s := Equiv.Perm.SameCycle.setoid (edgePerm g)) hsc]⟩
    · rintro ⟨hne, hc⟩
      have hne' : g⁻¹ u ≠ g⁻¹ v := g⁻¹.injective.ne hne
      have hsc : (edgePerm g).SameCycle ⟨s(g⁻¹ u, g⁻¹ v), Sym2.mk_isDiag_iff.not.mpr hne'⟩
          ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr hne⟩ :=
        ⟨1, Subtype.ext (by simp [Sym2.map_mk])⟩
      exact ⟨hne', by rwa [Quotient.sound (s := Equiv.Perm.SameCycle.setoid (edgePerm g)) hsc]⟩
  · intro G; ext u v
    simp only [TauCeti.invariantColouringEquiv_symm_apply, decide_eq_true_eq,
      SimpleGraph.mem_edgeSet]
    exact ⟨fun ⟨_, hadj⟩ ↦ hadj, fun hadj ↦ ⟨G.1.ne_of_adj hadj, hadj⟩⟩
  · intro c; ext q
    induction q using Quotient.inductionOn with
    | _ e =>
      rcases e with ⟨⟨u, v⟩, huv⟩
      have hne : u ≠ v := Sym2.mk_isDiag_iff.not.mp huv
      simp only [TauCeti.invariantColouringEquiv_symm_apply, SimpleGraph.mem_edgeSet]
      exact Bool.eq_iff_iff.mpr (by simpa using ⟨fun ⟨_, hc⟩ ↦ hc, fun hc ↦ ⟨hne, hc⟩⟩)

/-- Evaluating `fixedByGraphEquiv g G` on the orbit of `e` tests whether `e` is an edge of `G`. -/
@[scoped simp]
theorem fixedByGraphEquiv_apply (g : Equiv.Perm V) (G : MulAction.fixedBy (SimpleGraph V) g)
    (e : EdgePair V) : fixedByGraphEquiv g G (Quotient.mk _ e) = true ↔ e.1 ∈ G.1.edgeSet := by
  classical
  change ((TauCeti.invariantColouringEquiv (edgePerm g)).symm
    ⟨fun e ↦ decide (e.1 ∈ G.1.edgeSet), _⟩) (Quotient.mk _ e) = true ↔ _
  simp

/-- Adjacency in the graph reconstructed by `(fixedByGraphEquiv g).symm c`. -/
@[scoped simp]
theorem fixedByGraphEquiv_symm_apply_adj (g : Equiv.Perm V)
    (c : Quotient (Equiv.Perm.SameCycle.setoid (edgePerm g)) → Bool) (u v : V) :
    ((fixedByGraphEquiv g).symm c).1.Adj u v ↔
      ∃ h : u ≠ v, c (Quotient.mk _ ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩) = true := by
  rfl

/-- Number of simple graphs on a finite vertex type `V` fixed by `g : Equiv.Perm V`. -/
theorem card_fixedBy_graph [Fintype V] (g : Equiv.Perm V) :
    Fintype.card (MulAction.fixedBy (SimpleGraph V) g) =
      2 ^ TauCeti.orbitCount (edgePerm g) := by
  classical
  rw [Fintype.card_congr (fixedByGraphEquiv g), Fintype.card_fun, Fintype.card_bool,
    TauCeti.orbitCount_def, Nat.card_eq_fintype_card]

/-- Counting unlabelled simple graphs (integer product form): `|GraphIsoClass V| * |V|!` equals the
sum over `g : Equiv.Perm V` of `2 ^ o(edgePerm g)`. -/
theorem card_graphIsoClass_mul_factorial [Fintype V] [DecidableEq V] :
    Fintype.card (GraphIsoClass V) * (Fintype.card V).factorial =
      ∑ g : Equiv.Perm V, 2 ^ TauCeti.orbitCount (edgePerm g) := by
  classical
  calc
    Fintype.card (GraphIsoClass V) * (Fintype.card V).factorial
        = Fintype.card (GraphIsoClass V) * Fintype.card (Equiv.Perm V) := by rw [Fintype.card_perm]
    _ = ∑ g : Equiv.Perm V, Fintype.card (MulAction.fixedBy (SimpleGraph V) g) :=
          (MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
            (Equiv.Perm V) (SimpleGraph V)).symm
    _ = ∑ g : Equiv.Perm V, 2 ^ TauCeti.orbitCount (edgePerm g) :=
          Finset.sum_congr rfl fun g _ ↦ card_fixedBy_graph g

/-- Counting unlabelled simple graphs (rational averaging form):
`|GraphIsoClass V| = (1 / |V|!) * ∑ g : Equiv.Perm V, 2 ^ o(edgePerm g)`. -/
theorem card_graphIsoClass_eq_average [Fintype V] [DecidableEq V] :
    (Fintype.card (GraphIsoClass V) : ℚ) =
      (1 / ((Fintype.card V).factorial : ℚ)) *
        ∑ g : Equiv.Perm V, (2 : ℚ) ^ TauCeti.orbitCount (edgePerm g) := by
  classical
  rw [card_orbitRel_quotient_eq_average_fixedBy
      (G := Equiv.Perm V) (Ω := SimpleGraph V),
    Fintype.card_perm]
  simp_rw [card_fixedBy_graph]
  push_cast
  rfl

/-- Counting unlabelled simple graphs on `Fin n` (rational averaging form):
`|GraphIsoClass (Fin n)| = (1 / n!) * ∑ g : Equiv.Perm (Fin n), 2 ^ o(edgePerm g)`. -/
theorem card_graphIsoClass_eq_average_fin (n : ℕ) :
    (Fintype.card (GraphIsoClass (Fin n)) : ℚ) =
      (1 / (n.factorial : ℚ)) *
        ∑ g : Equiv.Perm (Fin n), (2 : ℚ) ^ TauCeti.orbitCount (edgePerm g) := by
  simpa only [Fintype.card_fin] using card_graphIsoClass_eq_average (V := Fin n)

/-- Concrete `Fin 4` example: the 4-cycle `finRotate 4` partitions `EdgePair (Fin 4)` into `2`
orbits (the 4-cycle `{0,1},{1,2},{2,3},{3,0}` and the 2-cycle `{0,2},{1,3}`). -/
theorem orbitCount_edgePerm_finRotate_four :
    TauCeti.orbitCount (edgePerm (finRotate 4)) = 2 := by
  let σ := edgePerm (finRotate 4)
  let orb : EdgePair (Fin 4) → Bool := fun e ↦ decide (e.1 = s(0, 2) ∨ e.1 = s(1, 3))
  have horb : ∀ e : EdgePair (Fin 4), orb (σ e) = orb e := by
    rintro ⟨⟨u, v⟩, huv⟩
    fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | simp [orb, σ]
  let e01 : EdgePair (Fin 4) := ⟨s(0, 1), by decide⟩
  let e02 : EdgePair (Fin 4) := ⟨s(0, 2), by decide⟩
  have hbij : Quotient (Equiv.Perm.SameCycle.setoid σ) ≃ Bool :=
    { toFun := Quotient.lift orb fun _ _ h ↦ h.apply_eq_of_apply_eq horb
      invFun := fun b ↦ if b then Quotient.mk _ e02 else Quotient.mk _ e01
      left_inv := fun q ↦ Quotient.inductionOn q fun e ↦ by
        rcases e with ⟨⟨u, v⟩, huv⟩
        fin_cases u <;> fin_cases v <;>
          first
          | exact absurd rfl huv
          | exact Quotient.sound ⟨(0 : ℤ), Subtype.ext (by dsimp [σ, e01, e02]; decide)⟩
          | exact Quotient.sound ⟨(1 : ℤ), Subtype.ext (by dsimp [σ, e01, e02]; decide)⟩
          | exact Quotient.sound ⟨(2 : ℤ), Subtype.ext (by dsimp [σ, e01, e02]; decide)⟩
          | exact Quotient.sound ⟨(3 : ℤ), Subtype.ext (by dsimp [σ, e01, e02]; decide)⟩
      right_inv := by rintro (_ | _) <;> rfl }
  rw [TauCeti.orbitCount_def, Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Concrete `Fin 4` example: exactly `4` simple graphs on `Fin 4` are fixed by `finRotate 4`. -/
theorem card_fixedBy_graph_finRotate_four :
    Fintype.card (MulAction.fixedBy (SimpleGraph (Fin 4)) (finRotate 4)) = 4 := by
  rw [card_fixedBy_graph, orbitCount_edgePerm_finRotate_four]
  norm_num

end SimpleGraphAction

section DigraphAction

variable {V : Type*}

/-- Left permutation action on digraphs: `g • D` has arc `(g u, g v)` iff `D` has arc `(u, v)`.
-/
scoped instance instMulActionPermDigraph : MulAction (Equiv.Perm V) (Digraph V) where
  smul g D := ⟨fun u v ↦ D.Adj (g⁻¹ u) (g⁻¹ v)⟩
  one_smul D := by ext u v; rfl
  mul_smul g₁ g₂ D := by ext u v; rfl

/-- Definitional unfolding of the permutation action on `Digraph V`. -/
lemma digraph_perm_smul_def (g : Equiv.Perm V) (D : Digraph V) :
    g • D = ⟨fun u v ↦ D.Adj (g⁻¹ u) (g⁻¹ v)⟩ := rfl

/-- Adjacency characterization for the permutation action on `Digraph V`. -/
@[scoped simp, scoped grind =]
theorem digraph_perm_smul_adj (g : Equiv.Perm V) (D : Digraph V) (u v : V) :
    (g • D).Adj u v ↔ D.Adj (g⁻¹ u) (g⁻¹ v) := .rfl

/-- Applying `g` to both endpoints recovers adjacency in `D` under `g • D`. -/
theorem digraph_perm_smul_adj_apply (g : Equiv.Perm V) (D : Digraph V) (u v : V) :
    (g • D).Adj (g u) (g v) ↔ D.Adj u v := by simp

/-- The permutation action commutes with arc reversal. -/
@[scoped simp]
theorem digraph_perm_smul_reverse (g : Equiv.Perm V) (D : Digraph V) :
    (g • D).reverse = g • D.reverse := rfl

/-- The permutation action commutes with taking the inclusive underlying simple graph. -/
@[scoped simp]
theorem toSimpleGraphInclusive_perm_smul (g : Equiv.Perm V) (D : Digraph V) :
    (g • D).toSimpleGraphInclusive = g • D.toSimpleGraphInclusive := by
  ext u v
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, digraph_perm_smul_adj,
    graph_perm_smul_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]

/-- Digraph isomorphism `D.Iso (g • D)` induced by a vertex permutation `g`. -/
def digraphPermSmulIso (g : Equiv.Perm V) (D : Digraph V) : D.Iso (g • D) where
  toEquiv := g
  map_rel_iff' := by simp

/-- Definitional unfolding of `digraphPermSmulIso`. -/
lemma digraphPermSmulIso_def (g : Equiv.Perm V) (D : Digraph V) :
    digraphPermSmulIso g D = ⟨g, by simp⟩ := by rfl

/-- Evaluating `digraphPermSmulIso g D` at a vertex returns `g v`. -/
@[scoped simp]
theorem digraphPermSmulIso_apply (g : Equiv.Perm V) (D : Digraph V) (v : V) :
    digraphPermSmulIso g D v = g v := by rfl

/-- Evaluating `(digraphPermSmulIso g D).symm` at a vertex returns `g⁻¹ v`. -/
@[scoped simp]
theorem digraphPermSmulIso_symm_apply (g : Equiv.Perm V) (D : Digraph V) (v : V) :
    (digraphPermSmulIso g D).symm v = g⁻¹ v := by rfl

/-- The permutation action preserves and reflects looplessness. -/
@[scoped simp]
theorem perm_smul_isLoopless_iff (g : Equiv.Perm V) (D : Digraph V) :
    (g • D).IsLoopless ↔ D.IsLoopless := (digraphPermSmulIso g D).isLoopless_iff.symm

/-- The permutation action preserves and reflects asymmetry (`IsOriented`). -/
@[scoped simp]
theorem perm_smul_isOriented_iff (g : Equiv.Perm V) (D : Digraph V) :
    (g • D).IsOriented ↔ D.IsOriented := (digraphPermSmulIso g D).isOriented_iff.symm

/-- The permutation action preserves and reflects tournaments (`IsTournament`). -/
@[scoped simp]
theorem perm_smul_isTournament_iff (g : Equiv.Perm V) (D : Digraph V) :
    (g • D).IsTournament ↔ D.IsTournament := (digraphPermSmulIso g D).isTournament_iff.symm

/-- The permutation action preserves `IsOrientationOf`. -/
theorem perm_smul_isOrientationOf_iff (g : Equiv.Perm V) (D : Digraph V) (G : SimpleGraph V) :
    (g • D).IsOrientationOf (g • G) ↔ D.IsOrientationOf G := by
  simp [Digraph.isOrientationOf_iff]

/-- Isomorphism classes of digraphs on `V` as orbits of `Equiv.Perm V` on `Digraph V`. -/
abbrev DigraphIsoClass (V : Type*) : Type _ :=
  MulAction.orbitRel.Quotient (Equiv.Perm V) (Digraph V)

/-- There are finitely many digraphs on a finite vertex type. -/
scoped instance instFiniteDigraph [Finite V] : Finite (Digraph V) :=
  Finite.of_injective Digraph.Adj fun _ _ ↦ Digraph.ext

/-- Noncomputable finiteness of `MulAction.fixedBy (Digraph V) g` over a finite vertex type. -/
noncomputable scoped instance instFintypeFixedByDigraph [Fintype V] (g : Equiv.Perm V) :
    Fintype (MulAction.fixedBy (Digraph V) g) := Fintype.ofFinite _

/-- Noncomputable finiteness of `DigraphIsoClass V` over a finite vertex type. -/
noncomputable scoped instance instFintypeDigraphIsoClass [Fintype V] :
    Fintype (DigraphIsoClass V) := Fintype.ofFinite _

/-- Two digraphs on `V` are isomorphic if and only if they lie in the same `Equiv.Perm V` orbit.
-/
theorem nonempty_digraphIso_iff_orbitRel {D E : Digraph V} :
    Nonempty (D.Iso E) ↔ MulAction.orbitRel (Equiv.Perm V) (Digraph V) D E := by
  constructor
  · rintro ⟨φ⟩
    refine ⟨φ.toEquiv⁻¹, ?_⟩
    ext u v
    change (φ.toEquiv⁻¹ • E).Adj u v ↔ D.Adj u v
    simpa [digraph_perm_smul_adj] using φ.map_rel_iff
  · rintro ⟨g, hg⟩
    change g • E = D at hg
    refine ⟨⟨g⁻¹, fun {u v} ↦ ?_⟩⟩
    have hadj : (g • E).Adj u v ↔ D.Adj u v := by rw [hg]
    simpa only [digraph_perm_smul_adj, Equiv.Perm.coe_inv] using hadj

/-- Two digraphs represent the same `DigraphIsoClass V` element if and only if they are
isomorphic. -/
theorem digraphIsoClass_mk_eq_iff {D E : Digraph V} :
    (Quotient.mk (MulAction.orbitRel (Equiv.Perm V) (Digraph V)) D : DigraphIsoClass V) =
      Quotient.mk _ E ↔ Nonempty (D.Iso E) :=
  Quotient.eq.trans nonempty_digraphIso_iff_orbitRel.symm

/-- Multiplicative isomorphism between the `Equiv.Perm V`-stabilizer of `D` and the digraph
automorphism group `D.Iso D`. -/
def stabilizerEquivDigraphIso (D : Digraph V) :
    MulAction.stabilizer (Equiv.Perm V) D ≃* D.Iso D where
  toFun g := ⟨g.1, fun {u v} ↦ by
    have hst : (g.1 • D).Adj (g.1 u) (g.1 v) ↔ D.Adj (g.1 u) (g.1 v) := by
      rw [MulAction.mem_stabilizer_iff.mp g.2]
    simpa only [digraph_perm_smul_adj, Equiv.Perm.coe_inv, Equiv.symm_apply_apply] using hst.symm⟩
  invFun φ := ⟨φ.toEquiv, by
    ext u v
    change (φ.toEquiv • D).Adj u v ↔ D.Adj u v
    simp only [digraph_perm_smul_adj, Equiv.Perm.coe_inv]
    exact (φ.map_rel_iff (a := φ.symm u) (b := φ.symm v)).symm.trans
      (by simp only [RelIso.apply_symm_apply])⟩
  left_inv g := Subtype.ext (Equiv.ext fun _ ↦ rfl)
  right_inv φ := RelIso.ext fun _ ↦ rfl
  map_mul' g₁ g₂ := RelIso.ext fun _ ↦ rfl

/-- Definitional unfolding of `stabilizerEquivDigraphIso`. -/
lemma stabilizerEquivDigraphIso_def (D : Digraph V)
    (g : MulAction.stabilizer (Equiv.Perm V) D) :
    (stabilizerEquivDigraphIso D g).toEquiv = g.1 := Equiv.ext fun _ ↦ rfl

/-- Applying `stabilizerEquivDigraphIso D g` to a vertex `v` gives `g.1 v`. -/
@[scoped simp]
theorem stabilizerEquivDigraphIso_apply (D : Digraph V)
    (g : MulAction.stabilizer (Equiv.Perm V) D) (v : V) :
    stabilizerEquivDigraphIso D g v = g.1 v := by rfl

/-- The inverse of `stabilizerEquivDigraphIso D` sends an automorphism `φ : D.Iso D` to its
underlying vertex permutation. -/
@[scoped simp]
theorem stabilizerEquivDigraphIso_symm_apply (D : Digraph V) (φ : D.Iso D) (v : V) :
    ((stabilizerEquivDigraphIso D).symm φ : Equiv.Perm V) v = φ v := by rfl

end DigraphAction

end Papers.arxiv_2204_01947
