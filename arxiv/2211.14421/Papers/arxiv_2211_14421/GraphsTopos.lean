module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. E. Sánchez-Guevara, R. A. Zúñiga-Rojas,
   "Introducci\'on a la teor\'ia de categor\'ias, l\'ogica y topos elementales para una mente
   curiosa", arXiv:2211.14421, https://arxiv.org/abs/2211.14421. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Logic.ClassifierAlgebra
public import PaperLib.CategoryTheory.Logic.ElementaryTopos
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Sites.Closed
public import Mathlib.CategoryTheory.Subobject.Classifier.Defs
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Data.Fintype.Card

import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Subfunctor.Subobject
import Mathlib.CategoryTheory.Topos.Sheaf
import Papers.arxiv_2211_14421.ElementaryTopoi

/-!
# The Five-Valued Graph Topos and Failure of Excluded Middle (arXiv:2211.14421)

This module formalizes the concrete graph-topos construction and non-classical logic theorem from
the Abstract and Subsection 3.2 (`lines 975–1008`) of J. E. Sánchez-Guevara and R. A. Zúñiga-Rojas,
*"Introducci\'on a la teor\'ia de categor\'ias, l\'ogica y topos elementales para una mente
curiosa"* (`arXiv:2211.14421`), proved under standard Lean axioms.

## Main declarations

- **Category of directed multigraphs (`GraphTopos` and `DirectedGraph`)**:
  `GraphTopos`, `DirectedGraph`, `DirectedGraph.Hom`, `instCategoryDirectedGraph`,
  `directedGraphEquivalenceGraphTopos`, `graphTopos_isElementaryTopos`,
  `graphTopos_isHeytingCategory`.
- **Explicit 5-valued subobject classifier (`omegaGraph`)**:
  `OmegaVertex`, `OmegaEdge`, `omegaVertex_card`, `omegaEdge_card`, `omegaGraphSrc`,
  `omegaGraphTgt`, `omegaGraph`, `trueGraphMor`, `chiGraph`, `chiGraph_isPullback`,
  `chiGraph_uniq`, `graphClassifier`, `omegaGraphIsoSieves`,
  `graphClassifier_hom_presheafClassifier`.
- **Edge truth algebra and failure of excluded middle**:
  `arrowGraph`, `instHeytingAlgebraOmegaEdge`, `subobjectArrowGraphOrderIsoOmegaEdge`,
  `subobject_arrowGraph_card`, `omegaEdge_intermediate_bounds`, `graphTopos_not_lem_intermediate`,
  `exists_not_em_graphTopos`, `exists_not_dne_graphTopos`,
  `subobjectTerminalGraphToposOrderIsoFin3`, `exists_not_em_terminal_graphTopos`.

## Source correspondence

- Source TeX (`arXiv:2211.14421`):
  `Sanchez-Zunniga-Articulo-Teoria-de-Cat-y-Topos-para-Filo-Arxiv.tex`:
  - `Abstract` (`lines 296–301`, `311–315`): non-classical elementary topos of graphs with three
    intermediate truth values beyond false and true (`exists_not_em_graphTopos`,
    `exists_not_dne_graphTopos`, `exists_not_em_terminal_graphTopos`).
  - `Subsection 3.2` (`lines 975–983`): category of directed multigraphs and graph morphisms as
    the presheaf topos `GraphTopos` equivalent to `DirectedGraph`
    (`directedGraphEquivalenceGraphTopos`, `graphTopos_isElementaryTopos`,
    `graphTopos_isHeytingCategory`).
  - `Subsection 3.2` (`lines 984–1002`, `fig-cat-09`): the five truth states `(1)`–`(5)` of an
    edge relative to a subgraph (`OmegaEdge`, `omegaGraph`, `trueGraphMor`, `chiGraph`,
    `graphClassifier`, `omegaGraphIsoSieves`).
  - `Subsection 3.2` (`lines 1005–1008`): five-element truth algebra on the generic arrow graph
    `arrowGraph` (`subobjectArrowGraphOrderIsoOmegaEdge`), the three strict intermediate truth
    values (`omegaEdge_intermediate_bounds`), and failure of excluded middle and double negation
    elimination (`graphTopos_not_lem_intermediate`, `exists_not_em_graphTopos`,
    `exists_not_dne_graphTopos`, `exists_not_em_terminal_graphTopos`).

-/

@[expose] public section

namespace Papers.arxiv_2211_14421

open CategoryTheory CategoryTheory.Limits Opposite

/-! ### 1. Category of Directed Multigraphs (`GraphTopos` and `DirectedGraph`) -/

section DirectedMultigraphs

/-- Presheaf category of directed multigraphs (quivers): a presheaf `G : GraphTopos` has vertex set
`G.obj (.op .zero)`, edge set `G.obj (.op .one)`, source map `G.map (.op .left)`, and target map
`G.map (.op .right)`. -/
abbrev GraphTopos : Type 1 := Limits.WalkingParallelPairᵒᵖ ⥤ Type 0

/-- Bundled directed multigraph consisting of a vertex type `V`, an edge type `E`, and source and
target incidence functions `src, tgt : E → V`. -/
structure DirectedGraph : Type 1 where
  /-- Vertex set of the directed multigraph. -/
  V : Type 0
  /-- Edge set of the directed multigraph. -/
  E : Type 0
  /-- Source vertex map assigning to each edge its starting vertex. -/
  src : E → V
  /-- Target vertex map assigning to each edge its ending vertex. -/
  tgt : E → V

namespace DirectedGraph

/-- Morphism of directed multigraphs preserving source and target incidence. -/
@[ext]
structure Hom (G H : DirectedGraph) : Type 0 where
  /-- Action on vertices. -/
  mapV : G.V → H.V
  /-- Action on edges. -/
  mapE : G.E → H.E
  /-- Compatibility with source vertices. -/
  mapV_src : ∀ e : G.E, mapV (G.src e) = H.src (mapE e)
  /-- Compatibility with target vertices. -/
  mapV_tgt : ∀ e : G.E, mapV (G.tgt e) = H.tgt (mapE e)

/-- Category structure on `DirectedGraph` with incidence-preserving graph homomorphisms. -/
instance instCategoryDirectedGraph : Category.{0} DirectedGraph where
  Hom := Hom
  id G :=
    { mapV := id
      mapE := id
      mapV_src := fun _ ↦ rfl
      mapV_tgt := fun _ ↦ rfl }
  comp f g :=
    { mapV := g.mapV ∘ f.mapV
      mapE := g.mapE ∘ f.mapE
      mapV_src := fun e ↦ by simp [f.mapV_src, g.mapV_src]
      mapV_tgt := fun e ↦ by simp [f.mapV_tgt, g.mapV_tgt] }
  id_comp _ := by ext <;> rfl
  comp_id _ := by ext <;> rfl
  assoc _ _ _ := by ext <;> rfl

/-- Vertex map of the identity morphism on a `DirectedGraph`. -/
@[simp, grind =]
theorem id_mapV (G : DirectedGraph) (v : G.V) : (𝟙 G : Hom G G).mapV v = v := rfl

/-- Edge map of the identity morphism on a `DirectedGraph`. -/
@[simp, grind =]
theorem id_mapE (G : DirectedGraph) (e : G.E) : (𝟙 G : Hom G G).mapE e = e := rfl

/-- Vertex map of a composition of `DirectedGraph` morphisms. -/
@[simp, grind =]
theorem comp_mapV {G H K : DirectedGraph} (f : G ⟶ H) (g : H ⟶ K) (v : G.V) :
    (f ≫ g).mapV v = g.mapV (f.mapV v) := rfl

/-- Edge map of a composition of `DirectedGraph` morphisms. -/
@[simp, grind =]
theorem comp_mapE {G H K : DirectedGraph} (f : G ⟶ H) (g : H ⟶ K) (e : G.E) :
    (f ≫ g).mapE e = g.mapE (f.mapE e) := rfl

end DirectedGraph

/-- Object evaluation for `directedGraphToGraphTopos`. -/
def directedGraphObj (G : DirectedGraph) : Limits.WalkingParallelPair → Type 0
  | .zero => G.V
  | .one => G.E

/-- Morphism evaluation for `directedGraphToGraphTopos`. -/
def directedGraphMap (G : DirectedGraph) {x y : Limits.WalkingParallelPair} :
    (x ⟶ y) → (directedGraphObj G y ⟶ directedGraphObj G x)
  | .id _ => 𝟙 _
  | .left => ↾G.src
  | .right => ↾G.tgt

/-- Embedding functor sending a bundled `DirectedGraph` to its presheaf representation in
`GraphTopos`. -/
def directedGraphToGraphTopos : DirectedGraph ⥤ GraphTopos where
  obj G :=
    { obj := fun x ↦ directedGraphObj G x.unop
      map := fun f ↦ directedGraphMap G f.unop
      map_id := fun x ↦ by rcases x with ⟨_ | _⟩ <;> rfl
      map_comp := fun {x y z} f g ↦ by
        rcases x with ⟨x₀⟩
        rcases y with ⟨y₀⟩
        rcases z with ⟨z₀⟩
        let f' : y₀ ⟶ x₀ := f.unop
        let g' : z₀ ⟶ y₀ := g.unop
        have hfg : (f ≫ g).unop = g' ≫ f' := rfl
        change directedGraphMap G (f ≫ g).unop = directedGraphMap G f' ≫ directedGraphMap G g'
        rw [hfg]
        cases f' with
        | left =>
          cases g' with
          | id => rfl
        | right =>
          cases g' with
          | id => rfl
        | id =>
          cases g' with
          | left => rfl
          | right => rfl
          | id =>
            cases x₀ <;> rfl }
  map {G H} φ :=
    { app := fun x ↦ match x with
        | ⟨.zero⟩ => ↾φ.mapV
        | ⟨.one⟩ => ↾φ.mapE
      naturality := fun {x y} f ↦ by
        rcases x with ⟨x₀⟩
        rcases y with ⟨y₀⟩
        let f' : y₀ ⟶ x₀ := f.unop
        have hf : f = Quiver.Hom.op f' := rfl
        rw [hf]
        cases f' with
        | left =>
          exact ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun e ↦ φ.mapV_src e
        | right =>
          exact ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun e ↦ φ.mapV_tgt e
        | id =>
          cases x₀ <;> rfl }
  map_id _ := NatTrans.ext (funext fun x ↦ by rcases x with ⟨_ | _⟩ <;> rfl)
  map_comp _ _ := NatTrans.ext (funext fun x ↦ by rcases x with ⟨_ | _⟩ <;> rfl)

/-- Functor extracting vertex/edge data and incidence maps from a presheaf in `GraphTopos`. -/
def graphToposToDirectedGraph : GraphTopos ⥤ DirectedGraph where
  obj F :=
    { V := F.obj (.op .zero)
      E := F.obj (.op .one)
      src := F.map (Quiver.Hom.op Limits.WalkingParallelPairHom.left)
      tgt := F.map (Quiver.Hom.op Limits.WalkingParallelPairHom.right) }
  map η :=
    { mapV := η.app (.op .zero)
      mapE := η.app (.op .one)
      mapV_src := fun e ↦
        NatTrans.naturality_apply η (Quiver.Hom.op Limits.WalkingParallelPairHom.left) e
      mapV_tgt := fun e ↦
        NatTrans.naturality_apply η (Quiver.Hom.op Limits.WalkingParallelPairHom.right) e }
  map_id _ := DirectedGraph.Hom.ext rfl rfl
  map_comp _ _ := DirectedGraph.Hom.ext rfl rfl

/-- Explicit categorical equivalence between bundled directed multigraphs `DirectedGraph` and the
presheaf category `GraphTopos`. -/
def directedGraphEquivalenceGraphTopos : DirectedGraph ≌ GraphTopos where
  functor := directedGraphToGraphTopos
  inverse := graphToposToDirectedGraph
  unitIso := NatIso.ofComponents
    (fun G ↦
      { hom :=
          { mapV := id
            mapE := id
            mapV_src := fun _ ↦ rfl
            mapV_tgt := fun _ ↦ rfl }
        inv :=
          { mapV := id
            mapE := id
            mapV_src := fun _ ↦ rfl
            mapV_tgt := fun _ ↦ rfl }
        hom_inv_id := DirectedGraph.Hom.ext rfl rfl
        inv_hom_id := DirectedGraph.Hom.ext rfl rfl })
    (fun _ ↦ DirectedGraph.Hom.ext rfl rfl)
  counitIso := NatIso.ofComponents
    (fun F ↦
      { hom :=
          { app := fun x ↦ match x with
              | ⟨.zero⟩ => 𝟙 (F.obj (.op .zero))
              | ⟨.one⟩ => 𝟙 (F.obj (.op .one))
            naturality := fun {x y} f ↦ by
              rcases x with ⟨x₀⟩
              rcases y with ⟨y₀⟩
              let f' : y₀ ⟶ x₀ := f.unop
              have hf : f = Quiver.Hom.op f' := rfl
              rw [hf]
              cases f' with
              | left => rfl
              | right => rfl
              | id =>
                cases x₀
                · change 𝟙 (F.obj (.op .zero)) ≫ 𝟙 _ =
                    𝟙 _ ≫ F.map (𝟙 (Opposite.op Limits.WalkingParallelPair.zero))
                  simp
                · change 𝟙 (F.obj (.op .one)) ≫ 𝟙 _ =
                    𝟙 _ ≫ F.map (𝟙 (Opposite.op Limits.WalkingParallelPair.one))
                  simp }
        inv :=
          { app := fun x ↦ match x with
              | ⟨.zero⟩ => 𝟙 (F.obj (.op .zero))
              | ⟨.one⟩ => 𝟙 (F.obj (.op .one))
            naturality := fun {x y} f ↦ by
              rcases x with ⟨x₀⟩
              rcases y with ⟨y₀⟩
              let f' : y₀ ⟶ x₀ := f.unop
              have hf : f = Quiver.Hom.op f' := rfl
              rw [hf]
              cases f' with
              | left => rfl
              | right => rfl
              | id =>
                cases x₀
                · change F.map (𝟙 (Opposite.op Limits.WalkingParallelPair.zero)) ≫ 𝟙 _ =
                    𝟙 _ ≫ 𝟙 (F.obj (.op .zero))
                  simp
                · change F.map (𝟙 (Opposite.op Limits.WalkingParallelPair.one)) ≫ 𝟙 _ =
                    𝟙 _ ≫ 𝟙 (F.obj (.op .one))
                  simp }
        hom_inv_id := NatTrans.ext (funext fun x ↦ by rcases x with ⟨_ | _⟩ <;> rfl)
        inv_hom_id := NatTrans.ext (funext fun x ↦ by rcases x with ⟨_ | _⟩ <;> rfl) })
    (fun η ↦ NatTrans.ext (funext fun x ↦ by rcases x with ⟨_ | _⟩ <;> rfl))
  functor_unitIso_comp G := NatTrans.ext (funext fun x ↦ by rcases x with ⟨_ | _⟩ <;> rfl)

/-- Vertex type of `directedGraphEquivalenceGraphTopos.functor.obj G` is `G.V`. -/
@[grind =]
theorem directedGraphEquivalence_functor_obj_zero (G : DirectedGraph) :
    (directedGraphEquivalenceGraphTopos.functor.obj G).obj (.op .zero) = G.V := rfl

/-- Edge type of `directedGraphEquivalenceGraphTopos.functor.obj G` is `G.E`. -/
@[grind =]
theorem directedGraphEquivalence_functor_obj_one (G : DirectedGraph) :
    (directedGraphEquivalenceGraphTopos.functor.obj G).obj (.op .one) = G.E := rfl

/-- Source map of `directedGraphEquivalenceGraphTopos.functor.obj G` is `G.src`. -/
@[simp, grind =]
theorem directedGraphEquivalence_functor_map_left (G : DirectedGraph) (e : G.E) :
    (directedGraphEquivalenceGraphTopos.functor.obj G).map
      (Quiver.Hom.op Limits.WalkingParallelPairHom.left) e = G.src e := rfl

/-- Target map of `directedGraphEquivalenceGraphTopos.functor.obj G` is `G.tgt`. -/
@[simp, grind =]
theorem directedGraphEquivalence_functor_map_right (G : DirectedGraph) (e : G.E) :
    (directedGraphEquivalenceGraphTopos.functor.obj G).map
      (Quiver.Hom.op Limits.WalkingParallelPairHom.right) e = G.tgt e := rfl

/-- `GraphTopos` is an elementary topos. -/
theorem graphTopos_isElementaryTopos : IsElementaryTopos GraphTopos :=
  presheaf_isElementaryTopos

/-- `GraphTopos` is a Heyting category. -/
theorem graphTopos_isHeytingCategory : IsHeytingCategory GraphTopos :=
  CategoryTheory.instIsHeytingCategoryPresheaf

end DirectedMultigraphs

/-! ### 2. Explicit Five-Valued Subobject Classifier `omegaGraph` -/

section SubobjectClassifierGraph

/-- Truth values for vertices in the graph topos: `falseV` (vertex not in subgraph) and `trueV`
(vertex in subgraph). -/
inductive OmegaVertex : Type
  | falseV
  | trueV
  deriving DecidableEq

/-- `Fintype` instance on the two-element vertex truth-value type `OmegaVertex`. -/
instance : Fintype OmegaVertex where
  elems := {.falseV, .trueV}
  complete v := by cases v <;> simp

/-- `OmegaVertex` has cardinality `2`. -/
theorem omegaVertex_card : Fintype.card OmegaVertex = 2 := rfl

/-- Five truth values for edges relative to a subgraph:
`neither` (neither endpoint nor edge), `srcOnly` (source only), `tgtOnly` (target only),
`bothEndsOnly` (both endpoints, not the edge), and `inSubgraph` (entire edge and endpoints). -/
inductive OmegaEdge : Type
  | neither
  | srcOnly
  | tgtOnly
  | bothEndsOnly
  | inSubgraph
  deriving DecidableEq

/-- `Fintype` instance on the five-element edge truth-value type `OmegaEdge`. -/
instance : Fintype OmegaEdge where
  elems := {.neither, .srcOnly, .tgtOnly, .bothEndsOnly, .inSubgraph}
  complete e := by cases e <;> simp

/-- `OmegaEdge` has cardinality `5`. -/
theorem omegaEdge_card : Fintype.card OmegaEdge = 5 := rfl

/-- Source vertex truth value of an edge truth state in `OmegaEdge`. -/
def omegaGraphSrc : OmegaEdge → OmegaVertex
  | .neither => .falseV
  | .srcOnly => .trueV
  | .tgtOnly => .falseV
  | .bothEndsOnly => .trueV
  | .inSubgraph => .trueV

/-- Target vertex truth value of an edge truth state in `OmegaEdge`. -/
def omegaGraphTgt : OmegaEdge → OmegaVertex
  | .neither => .falseV
  | .srcOnly => .falseV
  | .tgtOnly => .trueV
  | .bothEndsOnly => .trueV
  | .inSubgraph => .trueV

@[simp, grind =] theorem omegaGraphSrc_neither : omegaGraphSrc .neither = .falseV := rfl
@[simp, grind =] theorem omegaGraphSrc_srcOnly : omegaGraphSrc .srcOnly = .trueV := rfl
@[simp, grind =] theorem omegaGraphSrc_tgtOnly : omegaGraphSrc .tgtOnly = .falseV := rfl
@[simp, grind =] theorem omegaGraphSrc_bothEndsOnly : omegaGraphSrc .bothEndsOnly = .trueV := rfl
@[simp, grind =] theorem omegaGraphSrc_inSubgraph : omegaGraphSrc .inSubgraph = .trueV := rfl

@[simp, grind =] theorem omegaGraphTgt_neither : omegaGraphTgt .neither = .falseV := rfl
@[simp, grind =] theorem omegaGraphTgt_srcOnly : omegaGraphTgt .srcOnly = .falseV := rfl
@[simp, grind =] theorem omegaGraphTgt_tgtOnly : omegaGraphTgt .tgtOnly = .trueV := rfl
@[simp, grind =] theorem omegaGraphTgt_bothEndsOnly : omegaGraphTgt .bothEndsOnly = .trueV := rfl
@[simp, grind =] theorem omegaGraphTgt_inSubgraph : omegaGraphTgt .inSubgraph = .trueV := rfl

/-- An edge truth value outside `inSubgraph` is uniquely determined by its `(src, tgt)` vertex
truth pair. -/
theorem omegaEdge_eq_of_ne_inSubgraph {a b : OmegaEdge} (ha : a ≠ .inSubgraph)
    (hb : b ≠ .inSubgraph) (hs : omegaGraphSrc a = omegaGraphSrc b)
    (ht : omegaGraphTgt a = omegaGraphTgt b) : a = b := by
  cases a <;> cases b <;> simp_all

/-- Bundled `DirectedGraph` realization of the five-valued subobject classifier graph. -/
def omegaDirectedGraph : DirectedGraph where
  V := OmegaVertex
  E := OmegaEdge
  src := omegaGraphSrc
  tgt := omegaGraphTgt

/-- Object evaluation for `omegaGraph`. -/
def omegaGraphObj : Limits.WalkingParallelPair → Type 0
  | .zero => OmegaVertex
  | .one => OmegaEdge

/-- Morphism evaluation for `omegaGraph`. -/
def omegaGraphMap {x y : Limits.WalkingParallelPair} :
    (x ⟶ y) → (omegaGraphObj y ⟶ omegaGraphObj x)
  | .id _ => 𝟙 _
  | .left => ↾omegaGraphSrc
  | .right => ↾omegaGraphTgt

/-- Explicit five-valued subobject classifier graph `Ω_Grph` in `GraphTopos`, with two vertices
(`OmegaVertex`) and five edges (`OmegaEdge`). -/
def omegaGraph : GraphTopos where
  obj x := omegaGraphObj x.unop
  map f := omegaGraphMap f.unop
  map_id x := by rcases x with ⟨_ | _⟩ <;> rfl
  map_comp {x y z} f g := by
    rcases x with ⟨x₀⟩
    rcases y with ⟨y₀⟩
    rcases z with ⟨z₀⟩
    let f' : y₀ ⟶ x₀ := f.unop
    let g' : z₀ ⟶ y₀ := g.unop
    have hfg : (f ≫ g).unop = g' ≫ f' := rfl
    change omegaGraphMap (f ≫ g).unop = omegaGraphMap f' ≫ omegaGraphMap g'
    rw [hfg]
    cases f' with
    | left => cases g' with | id => rfl
    | right => cases g' with | id => rfl
    | id =>
      cases g' with
      | left => rfl
      | right => rfl
      | id => cases x₀ <;> rfl

/-- Definitional vertex type of `omegaGraph` is `OmegaVertex`. -/
@[grind =]
theorem omegaGraph_obj_zero : omegaGraph.obj (.op .zero) = OmegaVertex := rfl

/-- Definitional edge type of `omegaGraph` is `OmegaEdge`. -/
@[grind =]
theorem omegaGraph_obj_one : omegaGraph.obj (.op .one) = OmegaEdge := rfl

/-- Source map of `omegaGraph` evaluates as `omegaGraphSrc`. -/
@[simp, grind =]
theorem omegaGraph_map_left (e : OmegaEdge) :
    omegaGraph.map (Quiver.Hom.op Limits.WalkingParallelPairHom.left) e = omegaGraphSrc e := rfl

/-- Target map of `omegaGraph` evaluates as `omegaGraphTgt`. -/
@[simp, grind =]
theorem omegaGraph_map_right (e : OmegaEdge) :
    omegaGraph.map (Quiver.Hom.op Limits.WalkingParallelPairHom.right) e = omegaGraphTgt e := rfl

/-- The bundled classifier graph `omegaDirectedGraph` embeds to `omegaGraph` via
`directedGraphEquivalenceGraphTopos`. -/
def omegaDirectedGraphIso :
    directedGraphEquivalenceGraphTopos.functor.obj omegaDirectedGraph ≅ omegaGraph :=
  NatIso.ofComponents
    (fun x ↦ match x with | ⟨.zero⟩ => Iso.refl _ | ⟨.one⟩ => Iso.refl _)
    (fun {x y} f ↦ by
      rcases x with ⟨x₀⟩
      rcases y with ⟨y₀⟩
      let f' : y₀ ⟶ x₀ := f.unop
      have hf : f = Quiver.Hom.op f' := rfl
      rw [hf]
      cases f' with
      | left => rfl
      | right => rfl
      | id => cases x₀ <;> rfl)

/-- The truth arrow `⊤_ GraphTopos ⟶ omegaGraph`, selecting the vertex `trueV` and the edge
`inSubgraph`. -/
noncomputable def trueGraphMor : ⊤_ GraphTopos ⟶ omegaGraph where
  app x := match x with
    | ⟨.zero⟩ => ↾fun _ ↦ .trueV
    | ⟨.one⟩ => ↾fun _ ↦ .inSubgraph
  naturality {x y} f := by
    rcases x with ⟨x₀⟩
    rcases y with ⟨y₀⟩
    let f' : y₀ ⟶ x₀ := f.unop
    have hf : f = Quiver.Hom.op f' := rfl
    rw [hf]
    cases f' with
    | left => rfl
    | right => rfl
    | id => cases x₀ <;> rfl

/-- Evaluation of `trueGraphMor` on vertices gives `OmegaVertex.trueV`. -/
@[simp, grind =]
theorem trueGraphMor_app_zero (t : (⊤_ GraphTopos).obj (.op .zero)) :
    trueGraphMor.app (.op .zero) t = .trueV := rfl

/-- Evaluation of `trueGraphMor` on edges gives `OmegaEdge.inSubgraph`. -/
@[simp, grind =]
theorem trueGraphMor_app_one (t : (⊤_ GraphTopos).obj (.op .one)) :
    trueGraphMor.app (.op .one) t = .inSubgraph := rfl

/-- Vertex component of `chiGraph m`. -/
noncomputable def chiGraphVertex {U A : GraphTopos} (m : U ⟶ A)
    (v : A.obj (.op .zero)) : OmegaVertex := by
  classical
  exact if v ∈ Set.range (m.app (.op .zero)) then .trueV else .falseV

/-- Edge component of `chiGraph m`, recording the 5-valued subgraph membership state. -/
noncomputable def chiGraphEdge {U A : GraphTopos} (m : U ⟶ A)
    (e : A.obj (.op .one)) : OmegaEdge := by
  classical
  exact
    if e ∈ Set.range (m.app (.op .one)) then .inSubgraph
    else if A.map (Quiver.Hom.op Limits.WalkingParallelPairHom.left) e ∈
        Set.range (m.app (.op .zero)) then
      if A.map (Quiver.Hom.op Limits.WalkingParallelPairHom.right) e ∈
          Set.range (m.app (.op .zero)) then .bothEndsOnly
      else .srcOnly
    else
      if A.map (Quiver.Hom.op Limits.WalkingParallelPairHom.right) e ∈
          Set.range (m.app (.op .zero)) then .tgtOnly
      else .neither

private lemma chiGraphEdge_src {U A : GraphTopos} (m : U ⟶ A) (e : A.obj (.op .one)) :
    omegaGraphSrc (chiGraphEdge m e) =
      chiGraphVertex m (A.map (Quiver.Hom.op Limits.WalkingParallelPairHom.left) e) := by
  classical
  unfold chiGraphEdge chiGraphVertex
  by_cases he : e ∈ Set.range (m.app (.op .one))
  · rcases he with ⟨u, rfl⟩
    have hmem : A.map (Quiver.Hom.op Limits.WalkingParallelPairHom.left) (m.app (.op .one) u) ∈
        Set.range (m.app (.op .zero)) :=
      ⟨U.map (Quiver.Hom.op Limits.WalkingParallelPairHom.left) u,
        NatTrans.naturality_apply m (Quiver.Hom.op Limits.WalkingParallelPairHom.left) u⟩
    simp [hmem]
  · by_cases hl : A.map (Quiver.Hom.op Limits.WalkingParallelPairHom.left) e ∈
        Set.range (m.app (.op .zero)) <;>
      by_cases hr : A.map (Quiver.Hom.op Limits.WalkingParallelPairHom.right) e ∈
        Set.range (m.app (.op .zero)) <;>
      simp [he, hl, hr]

private lemma chiGraphEdge_tgt {U A : GraphTopos} (m : U ⟶ A) (e : A.obj (.op .one)) :
    omegaGraphTgt (chiGraphEdge m e) =
      chiGraphVertex m (A.map (Quiver.Hom.op Limits.WalkingParallelPairHom.right) e) := by
  classical
  unfold chiGraphEdge chiGraphVertex
  by_cases he : e ∈ Set.range (m.app (.op .one))
  · rcases he with ⟨u, rfl⟩
    have hmem : A.map (Quiver.Hom.op Limits.WalkingParallelPairHom.right) (m.app (.op .one) u) ∈
        Set.range (m.app (.op .zero)) :=
      ⟨U.map (Quiver.Hom.op Limits.WalkingParallelPairHom.right) u,
        NatTrans.naturality_apply m (Quiver.Hom.op Limits.WalkingParallelPairHom.right) u⟩
    simp [hmem]
  · by_cases hl : A.map (Quiver.Hom.op Limits.WalkingParallelPairHom.left) e ∈
        Set.range (m.app (.op .zero)) <;>
      by_cases hr : A.map (Quiver.Hom.op Limits.WalkingParallelPairHom.right) e ∈
        Set.range (m.app (.op .zero)) <;>
      simp [he, hl, hr]

/-- Explicit five-valued characteristic morphism `χ_m : A ⟶ omegaGraph` of a graph monomorphism
`m : U ⟶ A`. -/
noncomputable def chiGraph {U A : GraphTopos} (m : U ⟶ A) : A ⟶ omegaGraph where
  app x := match x with
    | ⟨.zero⟩ => ↾chiGraphVertex m
    | ⟨.one⟩ => ↾chiGraphEdge m
  naturality {x y} f := by
    rcases x with ⟨x₀⟩
    rcases y with ⟨y₀⟩
    let f' : y₀ ⟶ x₀ := f.unop
    have hf : f = Quiver.Hom.op f' := rfl
    rw [hf]
    cases f' with
    | left =>
      exact ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun e ↦ (chiGraphEdge_src m e).symm
    | right =>
      exact ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun e ↦ (chiGraphEdge_tgt m e).symm
    | id =>
      cases x₀
      · change A.map (𝟙 (Opposite.op Limits.WalkingParallelPair.zero)) ≫ ↾chiGraphVertex m =
          ↾chiGraphVertex m ≫ omegaGraph.map (𝟙 (Opposite.op Limits.WalkingParallelPair.zero))
        simp [omegaGraph_obj_zero]
      · change A.map (𝟙 (Opposite.op Limits.WalkingParallelPair.one)) ≫ ↾chiGraphEdge m =
          ↾chiGraphEdge m ≫ omegaGraph.map (𝟙 (Opposite.op Limits.WalkingParallelPair.one))
        simp [omegaGraph_obj_one]

/-- A vertex `v` of `A` maps to `trueV` under `chiGraph m` iff `v` lies in the vertex image of
`m`. -/
@[simp, grind =]
theorem chiGraph_app_zero_eq_trueV_iff {U A : GraphTopos} (m : U ⟶ A)
    (v : A.obj (.op .zero)) :
    (chiGraph m).app (.op .zero) v = OmegaVertex.trueV ↔
      v ∈ Set.range (m.app (.op .zero)) := by
  classical
  change chiGraphVertex m v = .trueV ↔ _
  unfold chiGraphVertex
  split_ifs with h <;> simp [h]

/-- A vertex `v` of `A` maps to `falseV` under `chiGraph m` iff `v` is outside the vertex image of
`m`. -/
@[simp, grind =]
theorem chiGraph_app_zero_eq_falseV_iff {U A : GraphTopos} (m : U ⟶ A)
    (v : A.obj (.op .zero)) :
    (chiGraph m).app (.op .zero) v = OmegaVertex.falseV ↔
      v ∉ Set.range (m.app (.op .zero)) := by
  classical
  change chiGraphVertex m v = .falseV ↔ _
  unfold chiGraphVertex
  split_ifs with h <;> simp [h]

private lemma chiGraphEdge_eq_iff {U A : GraphTopos} (m : U ⟶ A) (e : A.obj (.op .one))
    (P : OmegaEdge → Prop) :
    P ((chiGraph m).app (.op .one) e) ↔
      (e ∈ Set.range (m.app (.op .one)) ∧ P .inSubgraph) ∨
      (e ∉ Set.range (m.app (.op .one)) ∧
        A.map (Quiver.Hom.op Limits.WalkingParallelPairHom.left) e ∈
          Set.range (m.app (.op .zero)) ∧
        A.map (Quiver.Hom.op Limits.WalkingParallelPairHom.right) e ∈
          Set.range (m.app (.op .zero)) ∧ P .bothEndsOnly) ∨
      (e ∉ Set.range (m.app (.op .one)) ∧
        A.map (Quiver.Hom.op Limits.WalkingParallelPairHom.left) e ∈
          Set.range (m.app (.op .zero)) ∧
        A.map (Quiver.Hom.op Limits.WalkingParallelPairHom.right) e ∉
          Set.range (m.app (.op .zero)) ∧ P .srcOnly) ∨
      (e ∉ Set.range (m.app (.op .one)) ∧
        A.map (Quiver.Hom.op Limits.WalkingParallelPairHom.left) e ∉
          Set.range (m.app (.op .zero)) ∧
        A.map (Quiver.Hom.op Limits.WalkingParallelPairHom.right) e ∈
          Set.range (m.app (.op .zero)) ∧ P .tgtOnly) ∨
      (e ∉ Set.range (m.app (.op .one)) ∧
        A.map (Quiver.Hom.op Limits.WalkingParallelPairHom.left) e ∉
          Set.range (m.app (.op .zero)) ∧
        A.map (Quiver.Hom.op Limits.WalkingParallelPairHom.right) e ∉
          Set.range (m.app (.op .zero)) ∧ P .neither) := by
  classical
  change P (chiGraphEdge m e) ↔ _
  unfold chiGraphEdge
  by_cases he : e ∈ Set.range (m.app (.op .one)) <;>
    by_cases hl : A.map (Quiver.Hom.op Limits.WalkingParallelPairHom.left) e ∈
      Set.range (m.app (.op .zero)) <;>
    by_cases hr : A.map (Quiver.Hom.op Limits.WalkingParallelPairHom.right) e ∈
      Set.range (m.app (.op .zero)) <;>
    simp [he, hl, hr]

/-- An edge `e` of `A` maps to `inSubgraph` under `chiGraph m` iff `e` lies in the edge image of
`m`. -/
@[simp, grind =]
theorem chiGraph_app_one_eq_inSubgraph_iff {U A : GraphTopos} (m : U ⟶ A)
    (e : A.obj (.op .one)) :
    (chiGraph m).app (.op .one) e = OmegaEdge.inSubgraph ↔
      e ∈ Set.range (m.app (.op .one)) := by
  simpa [omegaGraph_obj_one] using chiGraphEdge_eq_iff m e (· = .inSubgraph)

/-- An edge `e` of `A` maps to `bothEndsOnly` under `chiGraph m` iff `e` is not in the edge image
of `m` while both its source and target lie in the vertex image of `m`. -/
@[simp, grind =]
theorem chiGraph_app_one_eq_bothEndsOnly_iff {U A : GraphTopos} (m : U ⟶ A)
    (e : A.obj (.op .one)) :
    (chiGraph m).app (.op .one) e = OmegaEdge.bothEndsOnly ↔
      e ∉ Set.range (m.app (.op .one)) ∧
        A.map (Quiver.Hom.op Limits.WalkingParallelPairHom.left) e ∈
          Set.range (m.app (.op .zero)) ∧
        A.map (Quiver.Hom.op Limits.WalkingParallelPairHom.right) e ∈
          Set.range (m.app (.op .zero)) := by
  simpa [omegaGraph_obj_one] using chiGraphEdge_eq_iff m e (· = .bothEndsOnly)

/-- An edge `e` of `A` maps to `srcOnly` under `chiGraph m` iff `e` is not in the edge image of
`m`, its source is in the vertex image, and its target is not. -/
@[simp, grind =]
theorem chiGraph_app_one_eq_srcOnly_iff {U A : GraphTopos} (m : U ⟶ A)
    (e : A.obj (.op .one)) :
    (chiGraph m).app (.op .one) e = OmegaEdge.srcOnly ↔
      e ∉ Set.range (m.app (.op .one)) ∧
        A.map (Quiver.Hom.op Limits.WalkingParallelPairHom.left) e ∈
          Set.range (m.app (.op .zero)) ∧
        A.map (Quiver.Hom.op Limits.WalkingParallelPairHom.right) e ∉
          Set.range (m.app (.op .zero)) := by
  simpa [omegaGraph_obj_one] using chiGraphEdge_eq_iff m e (· = .srcOnly)

/-- An edge `e` of `A` maps to `tgtOnly` under `chiGraph m` iff `e` is not in the edge image of
`m`, its source is not in the vertex image, and its target is in the vertex image. -/
@[simp, grind =]
theorem chiGraph_app_one_eq_tgtOnly_iff {U A : GraphTopos} (m : U ⟶ A)
    (e : A.obj (.op .one)) :
    (chiGraph m).app (.op .one) e = OmegaEdge.tgtOnly ↔
      e ∉ Set.range (m.app (.op .one)) ∧
        A.map (Quiver.Hom.op Limits.WalkingParallelPairHom.left) e ∉
          Set.range (m.app (.op .zero)) ∧
        A.map (Quiver.Hom.op Limits.WalkingParallelPairHom.right) e ∈
          Set.range (m.app (.op .zero)) := by
  simpa [omegaGraph_obj_one] using chiGraphEdge_eq_iff m e (· = .tgtOnly)

/-- An edge `e` of `A` maps to `neither` under `chiGraph m` iff `e` and both its endpoints lie
outside the subgraph `m`. -/
@[simp, grind =]
theorem chiGraph_app_one_eq_neither_iff {U A : GraphTopos} (m : U ⟶ A)
    (e : A.obj (.op .one)) :
    (chiGraph m).app (.op .one) e = OmegaEdge.neither ↔
      e ∉ Set.range (m.app (.op .one)) ∧
        A.map (Quiver.Hom.op Limits.WalkingParallelPairHom.left) e ∉
          Set.range (m.app (.op .zero)) ∧
        A.map (Quiver.Hom.op Limits.WalkingParallelPairHom.right) e ∉
          Set.range (m.app (.op .zero)) := by
  simpa [omegaGraph_obj_one] using chiGraphEdge_eq_iff m e (· = .neither)

private lemma terminal_obj_subsingleton (X : Limits.WalkingParallelPairᵒᵖ)
    (a b : (⊤_ GraphTopos).obj X) : a = b := by
  let eT : ⊤_ GraphTopos ≅ (Functor.const Limits.WalkingParallelPairᵒᵖ).obj PUnit.{1} :=
    terminalIsTerminal.uniqueUpToIso (Functor.isTerminalConst _ Types.isTerminalPUnit)
  have hinj : Function.Injective (eT.hom.app X) :=
    (mono_iff_injective (eT.hom.app X)).mp inferInstance
  exact hinj rfl

/-- The characteristic morphism `chiGraph m` forms a pullback square with `m` and
`trueGraphMor`. -/
theorem chiGraph_isPullback {U A : GraphTopos} (m : U ⟶ A) [Mono m] :
    IsPullback m (terminal.from U) (chiGraph m) trueGraphMor := by
  refine IsPullback.of_forall_isPullback_app fun X ↦ ?_
  rw [Types.isPullback_iff]
  rcases X with ⟨_ | _⟩
  · refine ⟨ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun u ↦ ?_,
      fun u₁ u₂ ⟨hm, _⟩ ↦ (mono_iff_injective (m.app (.op .zero))).mp inferInstance hm,
      fun v t hvt ↦ ?_⟩
    · change (chiGraph m).app (.op .zero) (m.app (.op .zero) u) = OmegaVertex.trueV
      rw [chiGraph_app_zero_eq_trueV_iff]
      exact ⟨u, rfl⟩
    · have hv : (chiGraph m).app (.op .zero) v = OmegaVertex.trueV := hvt
      obtain ⟨u, hu⟩ := (chiGraph_app_zero_eq_trueV_iff m v).mp hv
      exact ⟨u, hu, terminal_obj_subsingleton (.op .zero) _ _⟩
  · refine ⟨ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun u ↦ ?_,
      fun u₁ u₂ ⟨hm, _⟩ ↦ (mono_iff_injective (m.app (.op .one))).mp inferInstance hm,
      fun e t het ↦ ?_⟩
    · change (chiGraph m).app (.op .one) (m.app (.op .one) u) = OmegaEdge.inSubgraph
      rw [chiGraph_app_one_eq_inSubgraph_iff]
      exact ⟨u, rfl⟩
    · have he : (chiGraph m).app (.op .one) e = OmegaEdge.inSubgraph := het
      obtain ⟨u, hu⟩ := (chiGraph_app_one_eq_inSubgraph_iff m e).mp he
      exact ⟨u, hu, terminal_obj_subsingleton (.op .one) _ _⟩

/-- Uniqueness of the characteristic morphism `chiGraph m` into `omegaGraph`. -/
theorem chiGraph_uniq {U A : GraphTopos} (m : U ⟶ A)
    (χ' : A ⟶ omegaGraph) (hχ' : IsPullback m (terminal.from U) χ' trueGraphMor) :
    χ' = chiGraph m := by
  let eT : ⊤_ GraphTopos ≅ (Functor.const Limits.WalkingParallelPairᵒᵖ).obj PUnit.{1} :=
    terminalIsTerminal.uniqueUpToIso (Functor.isTerminalConst _ Types.isTerminalPUnit)
  have h0 : ∀ v : A.obj (.op .zero),
      χ'.app (.op .zero) v = (chiGraph m).app (.op .zero) v := fun v ↦ by
    have hpb := hχ'.app (.op .zero)
    rw [Types.isPullback_iff] at hpb
    obtain ⟨hw, _, hex⟩ := hpb
    have htrue : (χ'.app (.op .zero) v : OmegaVertex) = .trueV ↔
        v ∈ Set.range (m.app (.op .zero)) := by
      constructor
      · intro hv
        let t0 : (⊤_ GraphTopos).obj (.op .zero) := eT.inv.app (.op .zero) PUnit.unit
        obtain ⟨u, hu, _⟩ := hex v t0 hv
        exact ⟨u, hu⟩
      · rintro ⟨u, rfl⟩
        exact ConcreteCategory.congr_hom hw u
    by_cases hv : v ∈ Set.range (m.app (.op .zero))
    · change (χ'.app (.op .zero) v : OmegaVertex) = _
      rw [htrue.mpr hv, (chiGraph_app_zero_eq_trueV_iff m v).mpr hv]
    · have h1 : (χ'.app (.op .zero) v : OmegaVertex) = .falseV := by
        cases hc : (χ'.app (.op .zero) v : OmegaVertex)
        · rfl
        · exact absurd (htrue.mp hc) hv
      change (χ'.app (.op .zero) v : OmegaVertex) = _
      rw [h1, (chiGraph_app_zero_eq_falseV_iff m v).mpr hv]
  ext X x
  rcases X with ⟨_ | _⟩
  · exact h0 x
  · have hpb := hχ'.app (.op .one)
    rw [Types.isPullback_iff] at hpb
    obtain ⟨hw, _, hex⟩ := hpb
    have hin : (χ'.app (.op .one) x : OmegaEdge) = .inSubgraph ↔
        x ∈ Set.range (m.app (.op .one)) := by
      constructor
      · intro he
        let t1 : (⊤_ GraphTopos).obj (.op .one) := eT.inv.app (.op .one) PUnit.unit
        obtain ⟨u, hu, _⟩ := hex x t1 he
        exact ⟨u, hu⟩
      · rintro ⟨u, rfl⟩
        exact ConcreteCategory.congr_hom hw u
    by_cases hx : x ∈ Set.range (m.app (.op .one))
    · have h1 : (χ'.app (.op .one) x : OmegaEdge) = .inSubgraph := hin.mpr hx
      have h2 : ((chiGraph m).app (.op .one) x : OmegaEdge) = .inSubgraph :=
        (chiGraph_app_one_eq_inSubgraph_iff m x).mpr hx
      exact h1.trans h2.symm
    · have hne1 : (χ'.app (.op .one) x : OmegaEdge) ≠ .inSubgraph := fun hc ↦ hx (hin.mp hc)
      have hne2 : ((chiGraph m).app (.op .one) x : OmegaEdge) ≠ .inSubgraph := fun hc ↦
        hx ((chiGraph_app_one_eq_inSubgraph_iff m x).mp hc)
      have hs : omegaGraphSrc (χ'.app (.op .one) x) =
          omegaGraphSrc ((chiGraph m).app (.op .one) x) := by
        have hs1 :=
          (NatTrans.naturality_apply χ' (Quiver.Hom.op Limits.WalkingParallelPairHom.left) x).symm
        have hs2 := (NatTrans.naturality_apply (chiGraph m)
          (Quiver.Hom.op Limits.WalkingParallelPairHom.left) x).symm
        change omegaGraphSrc (χ'.app (.op .one) x) =
          χ'.app (.op .zero) (A.map (Quiver.Hom.op Limits.WalkingParallelPairHom.left) x) at hs1
        change omegaGraphSrc ((chiGraph m).app (.op .one) x) =
          (chiGraph m).app (.op .zero)
            (A.map (Quiver.Hom.op Limits.WalkingParallelPairHom.left) x) at hs2
        rw [hs1, hs2, h0]
      have ht : omegaGraphTgt (χ'.app (.op .one) x) =
          omegaGraphTgt ((chiGraph m).app (.op .one) x) := by
        have ht1 := (NatTrans.naturality_apply χ'
          (Quiver.Hom.op Limits.WalkingParallelPairHom.right) x).symm
        have ht2 := (NatTrans.naturality_apply (chiGraph m)
          (Quiver.Hom.op Limits.WalkingParallelPairHom.right) x).symm
        change omegaGraphTgt (χ'.app (.op .one) x) =
          χ'.app (.op .zero) (A.map (Quiver.Hom.op Limits.WalkingParallelPairHom.right) x) at ht1
        change omegaGraphTgt ((chiGraph m).app (.op .one) x) =
          (chiGraph m).app (.op .zero)
            (A.map (Quiver.Hom.op Limits.WalkingParallelPairHom.right) x) at ht2
        rw [ht1, ht2, h0]
      exact omegaEdge_eq_of_ne_inSubgraph hne1 hne2 hs ht

/-- Explicit five-valued `Subobject.Classifier GraphTopos` with truth-value object `omegaGraph` and
truth arrow `trueGraphMor`. -/
noncomputable def graphClassifier : Subobject.Classifier GraphTopos :=
  Subobject.Classifier.mkOfTerminalΩ₀ (⊤_ GraphTopos) terminalIsTerminal
    omegaGraph trueGraphMor (fun m _ ↦ chiGraph m)
    (fun m _ ↦ chiGraph_isPullback m) (fun m _ ↦ chiGraph_uniq m)

/-- The truth-value object `graphClassifier.Ω` is definitionally `omegaGraph`. -/
@[simp, grind =]
theorem graphClassifier_Ω : graphClassifier.Ω = omegaGraph := rfl

/-- The domain `graphClassifier.Ω₀` is definitionally `⊤_ GraphTopos`. -/
@[simp, grind =]
theorem graphClassifier_Ω₀ : graphClassifier.Ω₀ = ⊤_ GraphTopos := rfl

/-- The truth arrow `graphClassifier.truth` is definitionally `trueGraphMor`. -/
@[simp, grind =]
theorem graphClassifier_truth : graphClassifier.truth = trueGraphMor := rfl

/-- The characteristic morphism `graphClassifier.χ m` is definitionally `chiGraph m`. -/
@[simp, grind =]
theorem graphClassifier_χ {U A : GraphTopos} (m : U ⟶ A) [Mono m] :
    graphClassifier.χ m = chiGraph m := rfl

/-- Conversion from `OmegaVertex` to sieves on `Limits.WalkingParallelPair.zero`. -/
def omegaVertexToSieve : OmegaVertex → Sieve Limits.WalkingParallelPair.zero
  | .falseV => ⊥
  | .trueV => ⊤

/-- Conversion from sieves on `Limits.WalkingParallelPair.zero` to `OmegaVertex`. -/
noncomputable def sieveToOmegaVertex (S : Sieve Limits.WalkingParallelPair.zero) : OmegaVertex := by
  classical
  exact if S.arrows (𝟙 Limits.WalkingParallelPair.zero) then .trueV else .falseV

/-- Conversion from `OmegaEdge` to sieves on `Limits.WalkingParallelPair.one`. -/
def omegaEdgeToSieve (e : OmegaEdge) : Sieve Limits.WalkingParallelPair.one where
  arrows Y f :=
    match Y with
    | .zero =>
      (f = Limits.WalkingParallelPairHom.left ∧ omegaGraphSrc e = .trueV) ∨
      (f = Limits.WalkingParallelPairHom.right ∧ omegaGraphTgt e = .trueV)
    | .one => e = .inSubgraph
  downward_closed := by
    intro Y Z f hf g
    cases Y with
    | zero =>
      cases Z with
      | zero =>
        cases g
        exact hf
      | one => cases g
    | one =>
      cases f
      cases Z with
      | zero =>
        cases g <;> cases e <;> simp_all
      | one =>
        cases g
        exact hf

/-- Conversion from sieves on `Limits.WalkingParallelPair.one` to `OmegaEdge`. -/
noncomputable def sieveToOmegaEdge (S : Sieve Limits.WalkingParallelPair.one) : OmegaEdge := by
  classical
  exact
    if S.arrows (𝟙 Limits.WalkingParallelPair.one) then .inSubgraph
    else if S.arrows Limits.WalkingParallelPairHom.left then
      if S.arrows Limits.WalkingParallelPairHom.right then .bothEndsOnly
      else .srcOnly
    else
      if S.arrows Limits.WalkingParallelPairHom.right then .tgtOnly
      else .neither

/-- Equivalence `OmegaVertex ≃ Sieve Limits.WalkingParallelPair.zero`. -/
noncomputable def omegaVertexEquivSieveZero :
    OmegaVertex ≃ Sieve Limits.WalkingParallelPair.zero where
  toFun := omegaVertexToSieve
  invFun := sieveToOmegaVertex
  left_inv v := by
    classical
    cases v <;> simp [omegaVertexToSieve, sieveToOmegaVertex]
  right_inv S := by
    classical
    refine Sieve.ext fun Y f ↦ ?_
    cases Y with
    | zero =>
      cases f with
      | id =>
        dsimp [omegaVertexToSieve, sieveToOmegaVertex]
        split_ifs with h <;> simp [h]
    | one => cases f

/-- Equivalence `OmegaEdge ≃ Sieve Limits.WalkingParallelPair.one`. -/
noncomputable def omegaEdgeEquivSieveOne :
    OmegaEdge ≃ Sieve Limits.WalkingParallelPair.one where
  toFun := omegaEdgeToSieve
  invFun := sieveToOmegaEdge
  left_inv e := by
    classical
    cases e <;> simp [omegaEdgeToSieve, sieveToOmegaEdge]
  right_inv S := by
    classical
    refine Sieve.ext fun Y f ↦ ?_
    cases Y with
    | zero =>
      cases f with
      | left =>
        dsimp [omegaEdgeToSieve, sieveToOmegaEdge]
        split_ifs with hid hl hr hr'
        · simpa using S.downward_closed hid Limits.WalkingParallelPairHom.left
        · simp [hl]
        · simp [hl]
        · simp [hl]
        · simp [hl]
      | right =>
        dsimp [omegaEdgeToSieve, sieveToOmegaEdge]
        split_ifs with hid hl hr hr'
        · simpa using S.downward_closed hid Limits.WalkingParallelPairHom.right
        · simp [hr]
        · simp [hr]
        · simp [hr']
        · simp [hr']
    | one =>
      cases f with
      | id =>
        dsimp [omegaEdgeToSieve, sieveToOmegaEdge]
        split_ifs with hid hl hr hr' <;> simp [hid]

/-- Canonical isomorphism `omegaGraph ≅ Functor.sieves Limits.WalkingParallelPair` identifying the
5-valued classifier graph with the presheaf of sieves on `Limits.WalkingParallelPair`. -/
noncomputable def omegaGraphIsoSieves :
    omegaGraph ≅ Functor.sieves Limits.WalkingParallelPair :=
  NatIso.ofComponents
    (fun x ↦ match x with
      | ⟨.zero⟩ => omegaVertexEquivSieveZero.toIso
      | ⟨.one⟩ => omegaEdgeEquivSieveOne.toIso)
    (fun {x y} f ↦ by
      rcases x with ⟨x₀⟩
      rcases y with ⟨y₀⟩
      let f' : y₀ ⟶ x₀ := f.unop
      have hf : f = Quiver.Hom.op f' := rfl
      rw [hf]
      cases f' with
      | left =>
        refine ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun e ↦ ?_
        refine Sieve.ext fun Y g ↦ ?_
        change (omegaVertexToSieve (omegaGraphSrc e)).arrows g ↔
          (omegaEdgeToSieve e).arrows (g ≫ Limits.WalkingParallelPairHom.left)
        cases Y with
        | zero =>
          cases g with
          | id => cases e <;> simp [omegaVertexToSieve, omegaEdgeToSieve]
        | one => cases g
      | right =>
        refine ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun e ↦ ?_
        refine Sieve.ext fun Y g ↦ ?_
        change (omegaVertexToSieve (omegaGraphTgt e)).arrows g ↔
          (omegaEdgeToSieve e).arrows (g ≫ Limits.WalkingParallelPairHom.right)
        cases Y with
        | zero =>
          cases g with
          | id => cases e <;> simp [omegaVertexToSieve, omegaEdgeToSieve]
        | one => cases g
      | id =>
        cases x₀
        · refine ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun v ↦ ?_
          change omegaVertexToSieve v =
            (omegaVertexToSieve v).pullback (𝟙 Limits.WalkingParallelPair.zero)
          simp
        · refine ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun e ↦ ?_
          change omegaEdgeToSieve e =
            (omegaEdgeToSieve e).pullback (𝟙 Limits.WalkingParallelPair.one)
          simp)

/-- Vertex component of `omegaGraphIsoSieves.hom`. -/
@[simp, grind =]
theorem omegaGraphIsoSieves_hom_app_zero (v : OmegaVertex) :
    omegaGraphIsoSieves.hom.app (.op .zero) v = omegaVertexToSieve v := rfl

/-- Edge component of `omegaGraphIsoSieves.hom`. -/
@[simp, grind =]
theorem omegaGraphIsoSieves_hom_app_one (e : OmegaEdge) :
    omegaGraphIsoSieves.hom.app (.op .one) e = omegaEdgeToSieve e := rfl

/-- Vertex component of `omegaGraphIsoSieves.inv`. -/
@[simp, grind =]
theorem omegaGraphIsoSieves_inv_app_zero (S : Sieve Limits.WalkingParallelPair.zero) :
    omegaGraphIsoSieves.inv.app (.op .zero) S = sieveToOmegaVertex S := rfl

/-- Edge component of `omegaGraphIsoSieves.inv`. -/
@[simp, grind =]
theorem omegaGraphIsoSieves_inv_app_one (S : Sieve Limits.WalkingParallelPair.one) :
    omegaGraphIsoSieves.inv.app (.op .one) S = sieveToOmegaEdge S := rfl

/-- The canonical classifier morphism from `graphClassifier` to Mathlib's presheaf classifier
`Presheaf.classifier Limits.WalkingParallelPair` equals `omegaGraphIsoSieves.hom`. -/
theorem graphClassifier_hom_presheafClassifier :
    graphClassifier.hom (Presheaf.classifier Limits.WalkingParallelPair) =
      omegaGraphIsoSieves.hom := by
  let eT : ⊤_ GraphTopos ≅ (Functor.const Limits.WalkingParallelPairᵒᵖ).obj PUnit.{1} :=
    terminalIsTerminal.uniqueUpToIso (Functor.isTerminalConst _ Types.isTerminalPUnit)
  symm
  refine (Presheaf.classifier Limits.WalkingParallelPair).uniq graphClassifier.truth
    (χ₀' := eT.hom) ?_
  refine IsPullback.of_forall_isPullback_app fun X ↦ ?_
  rw [Types.isPullback_iff]
  rcases X with ⟨_ | _⟩
  · refine ⟨ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun _ ↦ ?_,
      fun t₁ t₂ _ ↦ terminal_obj_subsingleton (.op .zero) t₁ t₂,
      fun v s hvs ↦ ⟨eT.inv.app (.op .zero) PUnit.unit, ?_, by cases s; rfl⟩⟩
    · rfl
    · change omegaVertexToSieve v = ⊤ at hvs
      cases v
      · have hmem : (omegaVertexToSieve .falseV).arrows (𝟙 Limits.WalkingParallelPair.zero) := by
          rw [hvs]
          trivial
        simp [omegaVertexToSieve] at hmem
      · rfl
  · refine ⟨ConcreteCategory.ext <| TypeCat.Fun.ext <| funext fun _ ↦ ?_,
      fun t₁ t₂ _ ↦ terminal_obj_subsingleton (.op .one) t₁ t₂,
      fun e s hes ↦ ⟨eT.inv.app (.op .one) PUnit.unit, ?_, by cases s; rfl⟩⟩
    · refine Sieve.ext fun Y g ↦ ?_
      change (omegaEdgeToSieve .inSubgraph).arrows g ↔ (⊤ : Sieve _).arrows g
      cases Y <;> cases g <;> simp [omegaEdgeToSieve]
    · change omegaEdgeToSieve e = ⊤ at hes
      have hmem : (omegaEdgeToSieve e).arrows (𝟙 Limits.WalkingParallelPair.one) := by
        rw [hes]
        trivial
      cases e <;> simp [omegaEdgeToSieve] at hmem
      rfl

end SubobjectClassifierGraph

/-! ### 3. Edge Truth Algebra and Failure of Excluded Middle -/

section EdgeTruthAlgebraAndNonClassicality

/-- The generic directed edge graph `v₀ → v₁` in `GraphTopos`, given by the Yoneda presheaf
`yoneda.obj Limits.WalkingParallelPair.one`. -/
def arrowGraph : GraphTopos := yoneda.obj Limits.WalkingParallelPair.one

/-- Source vertex `v₀` of `arrowGraph`. -/
def arrowGraphVertex₀ : arrowGraph.obj (.op .zero) := Limits.WalkingParallelPairHom.left

/-- Target vertex `v₁` of `arrowGraph`. -/
def arrowGraphVertex₁ : arrowGraph.obj (.op .zero) := Limits.WalkingParallelPairHom.right

/-- Unique directed edge `e : v₀ → v₁` of `arrowGraph`. -/
def arrowGraphEdge : arrowGraph.obj (.op .one) := 𝟙 Limits.WalkingParallelPair.one

/-- Source of `arrowGraphEdge` is `arrowGraphVertex₀`. -/
@[simp, grind =]
theorem arrowGraph_src :
    arrowGraph.map (Quiver.Hom.op Limits.WalkingParallelPairHom.left) arrowGraphEdge =
      arrowGraphVertex₀ := rfl

/-- Target of `arrowGraphEdge` is `arrowGraphVertex₁`. -/
@[simp, grind =]
theorem arrowGraph_tgt :
    arrowGraph.map (Quiver.Hom.op Limits.WalkingParallelPairHom.right) arrowGraphEdge =
      arrowGraphVertex₁ := rfl

/-- The two vertices `arrowGraphVertex₀` and `arrowGraphVertex₁` of `arrowGraph` are distinct. -/
theorem arrowGraphVertex₀_ne_arrowGraphVertex₁ : arrowGraphVertex₀ ≠ arrowGraphVertex₁ := by
  intro h
  cases h

/-- Componentwise Boolean encoding of `OmegaEdge` in `Bool × Bool × Bool` matching subgraph
inclusion `(src ∈ B, tgt ∈ B, edge ∈ B)`. -/
def omegaEdgeToTriple : OmegaEdge → Bool × Bool × Bool
  | .neither => (false, false, false)
  | .srcOnly => (true, false, false)
  | .tgtOnly => (false, true, false)
  | .bothEndsOnly => (true, true, false)
  | .inSubgraph => (true, true, true)

/-- Injectivity of `omegaEdgeToTriple`. -/
theorem omegaEdgeToTriple_injective : Function.Injective omegaEdgeToTriple := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

/-- Componentwise inclusion partial order on `OmegaEdge`:
`neither ≤ srcOnly, tgtOnly ≤ bothEndsOnly ≤ inSubgraph`. -/
instance instPartialOrderOmegaEdge : PartialOrder OmegaEdge :=
  PartialOrder.lift omegaEdgeToTriple omegaEdgeToTriple_injective

/-- Decidability of `≤` on `OmegaEdge`. -/
instance instDecidableLeOmegaEdge : DecidableRel (· ≤ · : OmegaEdge → OmegaEdge → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (omegaEdgeToTriple a ≤ omegaEdgeToTriple b))

/-- Decidability of `<` on `OmegaEdge`. -/
instance instDecidableLtOmegaEdge : DecidableRel (· < · : OmegaEdge → OmegaEdge → Prop) :=
  fun a b ↦ decidable_of_iff (a ≤ b ∧ ¬ b ≤ a) lt_iff_le_not_ge.symm

/-- Join operation on `OmegaEdge`. -/
def omegaEdgeSup : OmegaEdge → OmegaEdge → OmegaEdge
  | .inSubgraph, _ => .inSubgraph
  | _, .inSubgraph => .inSubgraph
  | .bothEndsOnly, _ => .bothEndsOnly
  | _, .bothEndsOnly => .bothEndsOnly
  | .srcOnly, .tgtOnly => .bothEndsOnly
  | .tgtOnly, .srcOnly => .bothEndsOnly
  | .srcOnly, _ => .srcOnly
  | _, .srcOnly => .srcOnly
  | .tgtOnly, _ => .tgtOnly
  | _, .tgtOnly => .tgtOnly
  | .neither, .neither => .neither

/-- Meet operation on `OmegaEdge`. -/
def omegaEdgeInf : OmegaEdge → OmegaEdge → OmegaEdge
  | .neither, _ => .neither
  | _, .neither => .neither
  | .srcOnly, .tgtOnly => .neither
  | .tgtOnly, .srcOnly => .neither
  | .srcOnly, _ => .srcOnly
  | _, .srcOnly => .srcOnly
  | .tgtOnly, _ => .tgtOnly
  | _, .tgtOnly => .tgtOnly
  | .bothEndsOnly, _ => .bothEndsOnly
  | _, .bothEndsOnly => .bothEndsOnly
  | .inSubgraph, .inSubgraph => .inSubgraph

/-- Heyting implication on `OmegaEdge`. -/
def omegaEdgeHimp (a b : OmegaEdge) : OmegaEdge :=
  if a ≤ b then .inSubgraph
  else match a, b with
    | .inSubgraph, b => b
    | .bothEndsOnly, b => b
    | .srcOnly, _ => .tgtOnly
    | .tgtOnly, _ => .srcOnly
    | .neither, _ => .inSubgraph

/-- Heyting pseudocomplement on `OmegaEdge`. -/
def omegaEdgeCompl : OmegaEdge → OmegaEdge
  | .neither => .inSubgraph
  | .srcOnly => .tgtOnly
  | .tgtOnly => .srcOnly
  | .bothEndsOnly => .neither
  | .inSubgraph => .neither

/-- Five-element Heyting algebra structure on `OmegaEdge` under subgraph inclusion. -/
instance instHeytingAlgebraOmegaEdge : HeytingAlgebra OmegaEdge where
  sup := omegaEdgeSup
  le_sup_left a b := by cases a <;> cases b <;> decide
  le_sup_right a b := by cases a <;> cases b <;> decide
  sup_le a b c hab hbc := by cases a <;> cases b <;> cases c <;> revert hab hbc <;> decide
  inf := omegaEdgeInf
  inf_le_left a b := by cases a <;> cases b <;> decide
  inf_le_right a b := by cases a <;> cases b <;> decide
  le_inf a b c hab hac := by cases a <;> cases b <;> cases c <;> revert hab hac <;> decide
  top := .inSubgraph
  le_top a := by cases a <;> decide
  bot := .neither
  bot_le a := by cases a <;> decide
  himp := omegaEdgeHimp
  le_himp_iff a b c := by cases a <;> cases b <;> cases c <;> decide
  compl := omegaEdgeCompl
  himp_bot a := by cases a <;> rfl

/-- Characterization of `≤` on `OmegaEdge` in terms of endpoint truth values and edge membership. -/
theorem omegaEdge_le_iff (a b : OmegaEdge) :
    a ≤ b ↔
      (omegaGraphSrc a = .trueV → omegaGraphSrc b = .trueV) ∧
        (omegaGraphTgt a = .trueV → omegaGraphTgt b = .trueV) ∧
        (a = .inSubgraph → b = .inSubgraph) := by
  cases a <;> cases b <;> decide

@[simp, grind =] theorem omegaEdge_bot : (⊥ : OmegaEdge) = .neither := rfl
@[simp, grind =] theorem omegaEdge_top : (⊤ : OmegaEdge) = .inSubgraph := rfl
@[simp, grind =] theorem omegaEdge_compl_neither : OmegaEdge.neitherᶜ = .inSubgraph := rfl
@[simp, grind =] theorem omegaEdge_compl_srcOnly : OmegaEdge.srcOnlyᶜ = .tgtOnly := rfl
@[simp, grind =] theorem omegaEdge_compl_tgtOnly : OmegaEdge.tgtOnlyᶜ = .srcOnly := rfl
@[simp, grind =] theorem omegaEdge_compl_bothEndsOnly : OmegaEdge.bothEndsOnlyᶜ = .neither := rfl
@[simp, grind =] theorem omegaEdge_compl_inSubgraph : OmegaEdge.inSubgraphᶜ = .neither := rfl

private lemma walkingParallelPair_hom_zero_one (v : Limits.WalkingParallelPair.zero ⟶
    Limits.WalkingParallelPair.one) :
    v = Limits.WalkingParallelPairHom.left ∨ v = Limits.WalkingParallelPairHom.right := by
  cases v
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma walkingParallelPair_hom_one_one (e : Limits.WalkingParallelPair.one ⟶
    Limits.WalkingParallelPair.one) :
    e = 𝟙 Limits.WalkingParallelPair.one := by
  cases e
  rfl

/-- Order isomorphism `Subobject arrowGraph ≃o OmegaEdge` identifying the subobject lattice of the
generic directed arrow graph with the five-element Heyting algebra `OmegaEdge`. -/
noncomputable def subobjectArrowGraphOrderIsoOmegaEdge : Subobject arrowGraph ≃o OmegaEdge where
  toFun S := (chiGraph S.arrow).app (.op .one) arrowGraphEdge
  invFun e := graphClassifier.predEquiv arrowGraph
    ((yonedaEquiv (C := Limits.WalkingParallelPair) (X := .one) (F := omegaGraph)).symm e :
      arrowGraph ⟶ graphClassifier.Ω)
  left_inv S := by
    let φ : arrowGraph ⟶ omegaGraph := chiGraph S.arrow
    let φY : yoneda.obj Limits.WalkingParallelPair.one ⟶ omegaGraph := φ
    have h1 : (yonedaEquiv (C := Limits.WalkingParallelPair) (X := .one) (F := omegaGraph)).symm
        (yonedaEquiv φY) = φY := Equiv.symm_apply_apply _ φY
    change graphClassifier.predEquiv arrowGraph
      ((yonedaEquiv (C := Limits.WalkingParallelPair) (X := .one) (F := omegaGraph)).symm
        (yonedaEquiv φY)) = S
    rw [h1]
    change graphClassifier.predEquiv arrowGraph (graphClassifier.χ S.arrow) = S
    rw [Subobject.Classifier.predEquiv_χ, Subobject.mk_arrow]
  right_inv e := by
    let φ : arrowGraph ⟶ graphClassifier.Ω :=
      (yonedaEquiv (C := Limits.WalkingParallelPair) (X := .one) (F := omegaGraph)).symm e
    let m := (graphClassifier.predEquiv arrowGraph φ).arrow
    have hχ : (chiGraph m : arrowGraph ⟶ omegaGraph) = φ :=
      Subobject.Classifier.χ_predEquiv_arrow graphClassifier φ
    change yonedaEquiv ((chiGraph m : arrowGraph ⟶ omegaGraph) :
      yoneda.obj Limits.WalkingParallelPair.one ⟶ omegaGraph) = e
    rw [hχ]
    exact Equiv.apply_symm_apply _ e
  map_rel_iff' {S₁ S₂} := by
    have hsub : S₁ ≤ S₂ ↔
        (∀ v : arrowGraph.obj (.op .zero),
          v ∈ Set.range (S₁.arrow.app (.op .zero)) →
            v ∈ Set.range (S₂.arrow.app (.op .zero))) ∧
        (∀ e : arrowGraph.obj (.op .one),
          e ∈ Set.range (S₁.arrow.app (.op .one)) →
            e ∈ Set.range (S₂.arrow.app (.op .one))) := by
      rw [← (Subfunctor.orderIsoSubobject arrowGraph).symm.le_iff_le, Subfunctor.le_def]
      constructor
      · intro h
        exact ⟨fun v hv ↦ h (.op .zero) hv, fun e he ↦ h (.op .one) he⟩
      · rintro ⟨h0, h1⟩ X x hx
        rcases X with ⟨_ | _⟩
        · exact h0 x hx
        · exact h1 x hx
    rw [hsub]
    have hsrc : ∀ (S : Subobject arrowGraph),
        omegaGraphSrc ((chiGraph S.arrow).app (.op .one) arrowGraphEdge) = .trueV ↔
          arrowGraphVertex₀ ∈ Set.range (S.arrow.app (.op .zero)) := fun S ↦ by
      have hnat := (NatTrans.naturality_apply (chiGraph S.arrow)
        (Quiver.Hom.op Limits.WalkingParallelPairHom.left) arrowGraphEdge).symm
      change omegaGraphSrc ((chiGraph S.arrow).app (.op .one) arrowGraphEdge) =
        (chiGraph S.arrow).app (.op .zero)
          (arrowGraph.map (Quiver.Hom.op Limits.WalkingParallelPairHom.left) arrowGraphEdge)
          at hnat
      have hs0 := chiGraph_app_zero_eq_trueV_iff S.arrow arrowGraphVertex₀
      rw [hnat, arrowGraph_src]
      exact hs0
    have htgt : ∀ (S : Subobject arrowGraph),
        omegaGraphTgt ((chiGraph S.arrow).app (.op .one) arrowGraphEdge) = .trueV ↔
          arrowGraphVertex₁ ∈ Set.range (S.arrow.app (.op .zero)) := fun S ↦ by
      have hnat := (NatTrans.naturality_apply (chiGraph S.arrow)
        (Quiver.Hom.op Limits.WalkingParallelPairHom.right) arrowGraphEdge).symm
      change omegaGraphTgt ((chiGraph S.arrow).app (.op .one) arrowGraphEdge) =
        (chiGraph S.arrow).app (.op .zero)
          (arrowGraph.map (Quiver.Hom.op Limits.WalkingParallelPairHom.right) arrowGraphEdge)
          at hnat
      have ht0 := chiGraph_app_zero_eq_trueV_iff S.arrow arrowGraphVertex₁
      rw [hnat, arrowGraph_tgt]
      exact ht0
    have hin : ∀ (S : Subobject arrowGraph),
        ((chiGraph S.arrow).app (.op .one) arrowGraphEdge : OmegaEdge) = .inSubgraph ↔
          arrowGraphEdge ∈ Set.range (S.arrow.app (.op .one)) := fun S ↦
      chiGraph_app_one_eq_inSubgraph_iff S.arrow arrowGraphEdge
    let e₁ : OmegaEdge := (chiGraph S₁.arrow).app (.op .one) arrowGraphEdge
    let e₂ : OmegaEdge := (chiGraph S₂.arrow).app (.op .one) arrowGraphEdge
    change (e₁ ≤ e₂) ↔ _
    rw [omegaEdge_le_iff]
    have hsrc1 : omegaGraphSrc e₁ = .trueV ↔ _ := hsrc S₁
    have hsrc2 : omegaGraphSrc e₂ = .trueV ↔ _ := hsrc S₂
    have htgt1 : omegaGraphTgt e₁ = .trueV ↔ _ := htgt S₁
    have htgt2 : omegaGraphTgt e₂ = .trueV ↔ _ := htgt S₂
    have hin1 : e₁ = .inSubgraph ↔ _ := hin S₁
    have hin2 : e₂ = .inSubgraph ↔ _ := hin S₂
    rw [hsrc1, hsrc2, htgt1, htgt2, hin1, hin2]
    constructor
    · rintro ⟨hl, hr, he⟩
      refine ⟨fun v hv ↦ ?_, fun e hhe ↦ ?_⟩
      · rcases walkingParallelPair_hom_zero_one v with rfl | rfl
        · exact hl hv
        · exact hr hv
      · rcases walkingParallelPair_hom_one_one e with rfl
        exact he hhe
    · rintro ⟨h0, h1⟩
      exact ⟨h0 arrowGraphVertex₀, h0 arrowGraphVertex₁, h1 arrowGraphEdge⟩

/-- Forward evaluation of `subobjectArrowGraphOrderIsoOmegaEdge`. -/
@[simp, grind =]
theorem subobjectArrowGraphOrderIsoOmegaEdge_apply (S : Subobject arrowGraph) :
    subobjectArrowGraphOrderIsoOmegaEdge S =
      ((chiGraph S.arrow).app (.op .one) arrowGraphEdge : OmegaEdge) :=
  rfl

/-- Backward evaluation of `subobjectArrowGraphOrderIsoOmegaEdge`. -/
@[simp, grind =]
theorem subobjectArrowGraphOrderIsoOmegaEdge_symm_apply (e : OmegaEdge) :
    subobjectArrowGraphOrderIsoOmegaEdge.symm e =
      graphClassifier.predEquiv arrowGraph
        ((yonedaEquiv (C := Limits.WalkingParallelPair) (X := .one) (F := omegaGraph)).symm e :
          arrowGraph ⟶ graphClassifier.Ω) :=
  rfl

/-- `Fintype` instance on `Subobject arrowGraph` transported from `OmegaEdge`. -/
noncomputable instance instFintypeSubobjectArrowGraph : Fintype (Subobject arrowGraph) :=
  Fintype.ofEquiv OmegaEdge subobjectArrowGraphOrderIsoOmegaEdge.symm.toEquiv

/-- The subobject lattice `Subobject arrowGraph` has exact cardinality `5`. -/
theorem subobject_arrowGraph_card : Fintype.card (Subobject arrowGraph) = 5 := by
  rw [Fintype.card_congr subobjectArrowGraphOrderIsoOmegaEdge.toEquiv, omegaEdge_card]

/-- Characterization of the three intermediate truth values in `OmegaEdge` strictly between `⊥`
(`neither`) and `⊤` (`inSubgraph`). -/
theorem omegaEdge_between_bot_top_iff (e : OmegaEdge) :
    (⊥ < e ∧ e < ⊤) ↔ (e = .srcOnly ∨ e = .tgtOnly ∨ e = .bothEndsOnly) := by
  cases e <;> decide

/-- The three intermediate edge truth values `srcOnly`, `tgtOnly`, and `bothEndsOnly` lie strictly
between `⊥` and `⊤`, both in `OmegaEdge` and in `Subobject arrowGraph`. -/
theorem omegaEdge_intermediate_bounds :
    ((⊥ : OmegaEdge) < .srcOnly ∧ OmegaEdge.srcOnly < ⊤) ∧
      ((⊥ : OmegaEdge) < .tgtOnly ∧ OmegaEdge.tgtOnly < ⊤) ∧
      ((⊥ : OmegaEdge) < .bothEndsOnly ∧ OmegaEdge.bothEndsOnly < ⊤) ∧
      ((⊥ : Subobject arrowGraph) < subobjectArrowGraphOrderIsoOmegaEdge.symm .srcOnly ∧
        subobjectArrowGraphOrderIsoOmegaEdge.symm .srcOnly < ⊤) ∧
      ((⊥ : Subobject arrowGraph) < subobjectArrowGraphOrderIsoOmegaEdge.symm .tgtOnly ∧
        subobjectArrowGraphOrderIsoOmegaEdge.symm .tgtOnly < ⊤) ∧
      ((⊥ : Subobject arrowGraph) < subobjectArrowGraphOrderIsoOmegaEdge.symm .bothEndsOnly ∧
        subobjectArrowGraphOrderIsoOmegaEdge.symm .bothEndsOnly < ⊤) := by
  have hb : ∀ e : OmegaEdge, (⊥ : OmegaEdge) < e →
      (⊥ : Subobject arrowGraph) < subobjectArrowGraphOrderIsoOmegaEdge.symm e := fun e he ↦ by
    rw [← map_bot subobjectArrowGraphOrderIsoOmegaEdge.symm]
    exact subobjectArrowGraphOrderIsoOmegaEdge.symm.strictMono he
  have ht : ∀ e : OmegaEdge, e < ⊤ →
      subobjectArrowGraphOrderIsoOmegaEdge.symm e < (⊤ : Subobject arrowGraph) := fun e he ↦ by
    rw [← map_top subobjectArrowGraphOrderIsoOmegaEdge.symm]
    exact subobjectArrowGraphOrderIsoOmegaEdge.symm.strictMono he
  have h1 : (⊥ : OmegaEdge) < .srcOnly ∧ OmegaEdge.srcOnly < ⊤ := by decide
  have h2 : (⊥ : OmegaEdge) < .tgtOnly ∧ OmegaEdge.tgtOnly < ⊤ := by decide
  have h3 : (⊥ : OmegaEdge) < .bothEndsOnly ∧ OmegaEdge.bothEndsOnly < ⊤ := by decide
  exact ⟨h1, h2, h3, ⟨hb _ h1.1, ht _ h1.2⟩, ⟨hb _ h2.1, ht _ h2.2⟩, ⟨hb _ h3.1, ht _ h3.2⟩⟩

/-- Every intermediate truth value (`srcOnly`, `tgtOnly`, `bothEndsOnly`) in `Subobject arrowGraph`
fails the law of excluded middle `S ⊔ Sᶜ = ⊤`. -/
theorem graphTopos_not_lem_intermediate (e : OmegaEdge) (he_bot : ⊥ < e) (he_top : e < ⊤) :
    let S := subobjectArrowGraphOrderIsoOmegaEdge.symm e
    S ⊔ Sᶜ ≠ ⊤ := by
  intro S htop
  have h1 : e ⊔ eᶜ = ⊤ := by
    have h2 := congrArg subobjectArrowGraphOrderIsoOmegaEdge htop
    rw [map_sup, map_compl, map_top, OrderIso.apply_symm_apply] at h2
    exact h2
  cases e <;> revert he_bot he_top h1 <;> decide

/-- The graph topos `GraphTopos` does not satisfy the law of excluded middle on `arrowGraph`:
there exists `S : Subobject arrowGraph` with `S ⊔ Sᶜ ≠ ⊤`. -/
theorem exists_not_em_graphTopos : ∃ S : Subobject arrowGraph, S ⊔ Sᶜ ≠ ⊤ :=
  ⟨subobjectArrowGraphOrderIsoOmegaEdge.symm .srcOnly,
    graphTopos_not_lem_intermediate .srcOnly (by decide) (by decide)⟩

/-- Double negation elimination fails in `GraphTopos`, witnessed by the intermediate truth value
`bothEndsOnly` (`Sᶜᶜ ≠ S`). -/
theorem exists_not_dne_graphTopos : ∃ S : Subobject arrowGraph, Sᶜᶜ ≠ S := by
  refine ⟨subobjectArrowGraphOrderIsoOmegaEdge.symm .bothEndsOnly, fun hdne ↦ ?_⟩
  have h1 := congrArg subobjectArrowGraphOrderIsoOmegaEdge hdne
  simp only [map_compl, OrderIso.apply_symm_apply] at h1
  exact absurd h1 (by decide)

/-- Order isomorphism `Subobject (⊤_ GraphTopos) ≃o Fin 3` identifying subobjects of the terminal
single-vertex loop graph with the three-element Heyting chain `Fin 3` (`⊥ < vertex-only < ⊤`). -/
noncomputable def subobjectTerminalGraphToposOrderIsoFin3 :
    Subobject (⊤_ GraphTopos) ≃o Fin 3 := by
  classical
  let P : GraphTopos := (Functor.const Limits.WalkingParallelPairᵒᵖ).obj PUnit.{1}
  let eT : ⊤_ GraphTopos ≅ P :=
    terminalIsTerminal.uniqueUpToIso (Functor.isTerminalConst _ Types.isTerminalPUnit)
  have eSub : Subobject (⊤_ GraphTopos) ≃o Subobject P :=
    OrderIso.ofHomInv
      ⟨(Subobject.pullback eT.inv).obj, (Subobject.pullback eT.inv).monotone⟩
      ⟨(Subobject.pullback eT.hom).obj, (Subobject.pullback eT.hom).monotone⟩
      (OrderHom.ext _ _ <| funext fun S ↦ by
        change (Subobject.pullback eT.inv).obj ((Subobject.pullback eT.hom).obj S) = S
        rw [← Subobject.pullback_comp, eT.inv_hom_id, Subobject.pullback_id])
      (OrderHom.ext _ _ <| funext fun S ↦ by
        change (Subobject.pullback eT.hom).obj ((Subobject.pullback eT.inv).obj S) = S
        rw [← Subobject.pullback_comp, eT.hom_inv_id, Subobject.pullback_id])
  let toFin : Subfunctor P → Fin 3 := fun G ↦
    if PUnit.unit ∈ G.obj (.op .one) then 2
    else if PUnit.unit ∈ G.obj (.op .zero) then 1 else 0
  let ofFin : Fin 3 → Subfunctor P := fun k ↦
    { obj := fun X ↦ match X with
        | ⟨.zero⟩ => { _u | 0 < k.val }
        | ⟨.one⟩ => { _u | 1 < k.val }
      map := fun {X Y} f _ hx ↦ by
        rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩ <;> dsimp at hx ⊢
        · exact hx
        · cases f.unop
        · exact lt_trans (by decide : 0 < 1) hx
        · exact hx }
  have hmono : ∀ (G : Subfunctor P),
      PUnit.unit ∈ G.obj (.op .one) → PUnit.unit ∈ G.obj (.op .zero) :=
    fun G h1 ↦ G.map (Quiver.Hom.op Limits.WalkingParallelPairHom.left) h1
  have hmon_ofFin : Monotone ofFin := fun k₁ k₂ hk X _ hx ↦ by
    rcases X with ⟨_ | _⟩ <;> dsimp [ofFin] at hx ⊢
    · exact lt_of_lt_of_le hx (Fin.le_def.mp hk)
    · exact lt_of_lt_of_le hx (Fin.le_def.mp hk)
  have hmon_toFin : Monotone toFin := fun G₁ G₂ h ↦ by
    dsimp [toFin]
    split_ifs with h11 h21 h20 h10 h21' h20'
    · decide
    · exact (h21 (h (.op .one) h11)).elim
    · exact (h21 (h (.op .one) h11)).elim
    · decide
    · decide
    · exact (h20' (h (.op .zero) h10)).elim
    all_goals decide
  have hleft : ∀ G : Subfunctor P, ofFin (toFin G) = G := fun G ↦ by
    ext ⟨i⟩ ⟨⟩
    dsimp [toFin, ofFin]
    split_ifs with h1 h0
    · cases i
      · exact ⟨fun _ ↦ hmono G h1, fun _ ↦ by decide⟩
      · exact ⟨fun _ ↦ h1, fun _ ↦ by decide⟩
    · cases i
      · exact ⟨fun _ ↦ h0, fun _ ↦ by decide⟩
      · exact ⟨fun hi ↦ absurd hi (by decide), fun hx ↦ (h1 hx).elim⟩
    · cases i
      · exact ⟨fun hi ↦ absurd hi (by decide), fun hx ↦ (h0 hx).elim⟩
      · exact ⟨fun hi ↦ absurd hi (by decide), fun hx ↦ (h1 hx).elim⟩
  have hright : ∀ k : Fin 3, toFin (ofFin k) = k := fun k ↦ by
    dsimp [toFin, ofFin]
    fin_cases k
    · split_ifs with h1 h0
      · exact absurd (show 1 < 0 from h1) (by decide)
      · exact absurd (show 0 < 0 from h0) (by decide)
      · rfl
    · split_ifs with h1 h0
      · exact absurd (show 1 < 1 from h1) (by decide)
      · rfl
      · exact (h0 (show 0 < 1 by decide)).elim
    · split_ifs with h1
      · rfl
      · exact (h1 (show 1 < 2 by decide)).elim
      · exact (h1 (show 1 < 2 by decide)).elim
  exact eSub.trans ((Subfunctor.orderIsoSubobject P).symm.trans
    (OrderIso.ofHomInv ⟨toFin, hmon_toFin⟩ ⟨ofFin, hmon_ofFin⟩
      (OrderHom.ext _ _ <| funext hright) (OrderHom.ext _ _ <| funext hleft)))

/-- Even on the terminal graph `⊤_ GraphTopos`, excluded middle fails: there exists a subobject
`S : Subobject (⊤_ GraphTopos)` (the vertex-only subgraph of the single-vertex loop graph)
satisfying `S ⊔ Sᶜ ≠ ⊤`. -/
theorem exists_not_em_terminal_graphTopos :
    ∃ S : Subobject (⊤_ GraphTopos), S ⊔ Sᶜ ≠ ⊤ := by
  let e := subobjectTerminalGraphToposOrderIsoFin3
  refine ⟨e.symm 1, fun htop ↦ ?_⟩
  have hcompl : (e.symm 1)ᶜ ≤ e.symm 1 := by
    rcases le_total (e (e.symm 1)ᶜ) 1 with hle | hle
    · exact e.le_symm_apply.mpr hle
    · have hbot : e.symm 1 ≤ ⊥ := (inf_eq_left.mpr (e.symm_apply_le.mpr hle)).symm.trans_le
        (inf_compl_eq_bot (a := e.symm 1)).le
      exact absurd (e.map_rel_iff.mpr hbot) (by rw [e.apply_symm_apply, map_bot]; decide)
  rw [sup_eq_left.mpr hcompl] at htop
  exact absurd (congrArg e htop) (by rw [e.apply_symm_apply, map_top]; decide)

end EdgeTruthAlgebraAndNonClassicality

end Papers.arxiv_2211_14421
