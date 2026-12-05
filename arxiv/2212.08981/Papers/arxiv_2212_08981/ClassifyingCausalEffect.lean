module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sridhar Mahadevan, "A Layered Architecture
   for Universal Causality", arXiv:2212.08981 (v1), https://arxiv.org/abs/2212.08981. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.Op
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.CategoryTheory.Elements
public import Mathlib.Data.Fin.Rev
public import Mathlib.Topology.Category.TopCat.Adjunctions
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Op
public import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj
public import Papers.arxiv_2212_08981.CDUSyntax
public import Papers.arxiv_2212_08981.Defs
public import Papers.arxiv_2212_08981.SimplicialSurgery

/-!
# Classifying Spaces, Homotopy Colimits, and Topological Causal Effects

This module formalizes the homotopical and singular-homological causal-effect constructions of
Sridhar Mahadevan, *A Layered Architecture for Universal Causality* (`arXiv:2212.08981v1`), stated
on canonical `Mathlib`, `TauCeti`, and `Papers.arxiv_2212_08981` carriers under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2212_08981.classifyingSpace`, `classifyingSpaceMap`: The classifying space
  $|N_\bullet \mathcal{C}|$ of a category $\mathcal{C}$ realized via `SSet.toTop` and
  `CategoryTheory.nerve`, together with functoriality preserving identities and compositions.
* `Papers.arxiv_2212_08981.causalHocolim`, `causalHocolimMap`: The homotopy colimit
  $|N_\bullet(\int \delta)|$ attached to the Grothendieck category of elements of a set-valued
  functor $\delta : \mathcal{C} \to \mathbf{Set}$, with functoriality along natural
  transformations.
* `Papers.arxiv_2212_08981.stdSimplex_range_weights`, `stdSimplex_nonneg_coords_errata_witness`,
  `causalSingularSimplexEquiv`, `singularSimplex_face_apply`, `stdSimplex_face_weights_self`,
  `stdSimplex_face_weights_succAbove`: Coordinate simplex weight characterization, counterexample
  showing why nonnegativity $0 \le t_i$ is needed in the definition of $|\Delta_n|$, singular
  $n$-simplices as continuous maps from `Convexity.StdSimplex ℝ (Fin (n + 1))`, and face coordinate
  insertion.
* `Papers.arxiv_2212_08981.causalSingularChainComplex`, `causalSingularHomology`,
  `isZero_discreteSpaceSingularHomology_succ`, `imsetThreeSpace`, `card_imsetThreeSubsets`,
  `imsetThreeSingularHomologyZeroIntIso`, `imsetThreeSingularHomologyZeroRealIso`: Integral
  singular chain complex and singular homology groups of $|N_\bullet \mathcal{C}|$, together with
  singular homology computations for discrete topological spaces and the $8$-element three-variable
  imset space over $\mathbb{Z}$ and $\mathbb{R}$.
* `Papers.arxiv_2212_08981.classifyingSpaceDiscreteIso`, `nerveOrdinalIsoStdSimplex`,
  `classifyingSpaceOrdinalIsoTopSimplex`, `dagCDUClassifyingSpace`, `cduClassifyingSpaceMap`,
  `composedHocolim`: Concrete realizations identifying $|N_\bullet \mathcal{C}_X|$ with the discrete
  topology on $X$, $N_\bullet [n]$ with $\Delta[n]$, $|N_\bullet [n]|$ with the topological
  $n$-simplex, and instantiating classifying spaces and homotopy colimits on `SynCat D` and CDU
  symmetric monoidal categories.
* `Papers.arxiv_2212_08981.HasClassifyingCausalEffect`, `HasHocolimCausalEffect`,
  `sSetToTopOpIso`, `classifyingSpaceOpIso`,
  `hasClassifyingCausalEffect_edgeDeletion`, `hasHocolimCausalEffect_edgeDeletion`,
  `hasHocolimCausalEffect_sameCategory_datasets`,
  `isEmpty_equiv_intervenedCollider_causalFork`,
  `not_forall_catNonEquiv_iff_hasClassifyingCausalEffect`,
  `not_forall_catNonEquiv_iff_hasHocolimCausalEffect`: Causally non-isomorphic effects on
  classifying spaces and homotopy colimits, the canonical homeomorphism $|N_\bullet C^{\mathrm{op}}|
  \cong |N_\bullet C|$, positive causal effects under edge deletion and dataset split, and explicit
  counterexamples refuting the printed $\mathcal{C}_1 \not\cong \mathcal{C}_0 \iff$ topological
  non-isomorphism biconditionals in Definitions 32–33.

## Source correspondence

* `uci.tex`, lines 1181–1222 (standard topological $n$-simplex,
  singular $n$-simplices and face maps, singular chain complex and singular homology groups of
  $|N_\bullet \mathcal{C}|$, and discrete imset space homology over $\mathbb{Z}$ and $\mathbb{R}$).
* `uci.tex`, lines 1223–1256 (classifying space $|N_\bullet
  \mathcal{C}|$, homotopy colimit $|N_\bullet(\int \delta)|$, discrete category classifying space,
  ordinal poset $[n]$ nerve and classifying space, and CDU category classifying space and homotopy
  colimit).
* `uci.tex`, lines 281 and 1258–1274 (causally non-isomorphic
  effects on classifying spaces and homotopy colimits, edge-deletion surgery, and observational
  arrow-reversal invariance).
-/

public section

namespace Papers.arxiv_2212_08981

open CategoryTheory Limits Opposite Convexity
open scoped Simplicial

universe w w' v v₁ v₂ u u₁ u₂

/-! ### Classifying space of a category and homotopy colimit of a dataset functor -/

section ClassifyingSpaceAndHocolim

private lemma nerveMap_id_eq (C : Type u) [Category.{v} C] :
    CategoryTheory.nerveMap (𝟭 C) = 𝟙 (CategoryTheory.nerve C) :=
  rfl

private lemma nerveMap_comp_eq {C D E : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    (F : C ⥤ D) (G : D ⥤ E) :
    CategoryTheory.nerveMap (F ⋙ G) =
      CategoryTheory.nerveMap F ≫ CategoryTheory.nerveMap G :=
  rfl

/-- The *classifying space* $|N_\bullet \mathcal{C}|$ of a causal category $\mathcal{C}$, defined
as the geometric realization (`SSet.toTop`) of the nerve `CategoryTheory.nerve C`. -/
@[expose]
noncomputable def classifyingSpace (C : Type u) [Category.{v} C] : TopCat.{max u v} :=
  SSet.toTop.obj (CategoryTheory.nerve C)

lemma classifyingSpace_def (C : Type u) [Category.{v} C] :
    classifyingSpace C = SSet.toTop.obj (CategoryTheory.nerve C) := by rfl

/-- The continuous morphism $|N_\bullet F| : |N_\bullet \mathcal{C}| \to |N_\bullet \mathcal{D}|$
between classifying spaces induced by a functor $F : \mathcal{C} \to \mathcal{D}$. -/
noncomputable def classifyingSpaceMap {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) : classifyingSpace C ⟶ classifyingSpace D :=
  SSet.toTop.map (CategoryTheory.nerveMap F)

lemma classifyingSpaceMap_def {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C ⥤ D) :
    classifyingSpaceMap F = SSet.toTop.map (CategoryTheory.nerveMap F) := by rfl

/-- `classifyingSpaceMap` preserves identity functors. -/
@[simp]
theorem classifyingSpaceMap_id (C : Type u) [Category.{v} C] :
    classifyingSpaceMap (𝟭 C) = 𝟙 (classifyingSpace C) := by
  rw [classifyingSpaceMap_def, nerveMap_id_eq, CategoryTheory.Functor.map_id]
  rfl

/-- `classifyingSpaceMap` preserves composition of functors. -/
@[simp, reassoc]
theorem classifyingSpaceMap_comp {C D E : Type u} [Category.{v} C] [Category.{v} D]
    [Category.{v} E] (F : C ⥤ D) (G : D ⥤ E) :
    classifyingSpaceMap (F ⋙ G) = classifyingSpaceMap F ≫ classifyingSpaceMap G := by
  rw [classifyingSpaceMap_def, classifyingSpaceMap_def, classifyingSpaceMap_def, nerveMap_comp_eq,
    CategoryTheory.Functor.map_comp]
  rfl

/-- Strict mutually inverse functors between categories induce an isomorphism between their
classifying spaces. -/
noncomputable def classifyingSpaceIsoOfStrictEquiv {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) (G : D ⥤ C) (hFG : F ⋙ G = 𝟭 C) (hGF : G ⋙ F = 𝟭 D) :
    classifyingSpace C ≅ classifyingSpace D where
  hom := classifyingSpaceMap F
  inv := classifyingSpaceMap G
  hom_inv_id := by rw [← classifyingSpaceMap_comp, hFG, classifyingSpaceMap_id]
  inv_hom_id := by rw [← classifyingSpaceMap_comp, hGF, classifyingSpaceMap_id]

/-- The *homotopy colimit* $|N_\bullet(\int \delta)|$ of a causal category $\mathcal{C}$ equipped
with a set-valued dataset functor $\delta : \mathcal{C} \to \mathbf{Set}$, realized as the
geometric realization of the nerve of the Grothendieck category of elements `δ.Elements`. -/
@[expose]
noncomputable def causalHocolim {C : Type u} [Category.{v} C] (δ : C ⥤ Type w) :
    TopCat.{max u v w} :=
  SSet.toTop.obj (CategoryTheory.nerve δ.Elements)

lemma causalHocolim_def {C : Type u} [Category.{v} C] (δ : C ⥤ Type w) :
    causalHocolim δ = SSet.toTop.obj (CategoryTheory.nerve δ.Elements) := by rfl

/-- The homotopy colimit `causalHocolim δ` coincides with the classifying space of the category of
elements `δ.Elements`. -/
theorem causalHocolim_eq_classifyingSpace_elements {C : Type u} [Category.{v} C]
    (δ : C ⥤ Type w) :
    causalHocolim δ = classifyingSpace δ.Elements := by rfl

/-- Functorial map $|N_\bullet(\int \delta_1)| \to |N_\bullet(\int \delta_2)|$ on homotopy colimits
induced by a natural transformation $\alpha : \delta_1 \longrightarrow \delta_2$ via
`NatTrans.mapElements`. -/
noncomputable def causalHocolimMap {C : Type u} [Category.{v} C] {δ₁ δ₂ : C ⥤ Type w}
    (α : δ₁ ⟶ δ₂) : causalHocolim δ₁ ⟶ causalHocolim δ₂ :=
  classifyingSpaceMap (NatTrans.mapElements α)

lemma causalHocolimMap_def {C : Type u} [Category.{v} C] {δ₁ δ₂ : C ⥤ Type w} (α : δ₁ ⟶ δ₂) :
    causalHocolimMap α = classifyingSpaceMap (NatTrans.mapElements α) := by rfl

private lemma mapElements_id_eq {C : Type u} [Category.{v} C] (δ : C ⥤ Type w) :
    NatTrans.mapElements (𝟙 δ) = 𝟭 δ.Elements :=
  rfl

private lemma mapElements_comp_eq {C : Type u} [Category.{v} C] {δ₁ δ₂ δ₃ : C ⥤ Type w}
    (α : δ₁ ⟶ δ₂) (β : δ₂ ⟶ δ₃) :
    NatTrans.mapElements (α ≫ β) = NatTrans.mapElements α ⋙ NatTrans.mapElements β :=
  rfl

/-- `causalHocolimMap` sends the identity natural transformation to the identity morphism. -/
@[simp]
theorem causalHocolimMap_id {C : Type u} [Category.{v} C] (δ : C ⥤ Type w) :
    causalHocolimMap (𝟙 δ) = 𝟙 (causalHocolim δ) := by
  rw [causalHocolimMap_def, mapElements_id_eq, classifyingSpaceMap_id]
  rfl

/-- `causalHocolimMap` preserves vertical composition of natural transformations. -/
@[simp, reassoc]
theorem causalHocolimMap_comp {C : Type u} [Category.{v} C] {δ₁ δ₂ δ₃ : C ⥤ Type w}
    (α : δ₁ ⟶ δ₂) (β : δ₂ ⟶ δ₃) :
    causalHocolimMap (α ≫ β) = causalHocolimMap α ≫ causalHocolimMap β := by
  rw [causalHocolimMap_def, causalHocolimMap_def, causalHocolimMap_def, mapElements_comp_eq,
    classifyingSpaceMap_comp]
  rfl

/-- Naturally isomorphic dataset functors $\delta_1 \cong \delta_2$ have isomorphic homotopy
colimits. -/
noncomputable def causalHocolimIsoOfNatIso {C : Type u} [Category.{v} C] {δ₁ δ₂ : C ⥤ Type w}
    (e : δ₁ ≅ δ₂) : causalHocolim δ₁ ≅ causalHocolim δ₂ where
  hom := causalHocolimMap e.hom
  inv := causalHocolimMap e.inv
  hom_inv_id := by rw [← causalHocolimMap_comp, e.hom_inv_id, causalHocolimMap_id]
  inv_hom_id := by rw [← causalHocolimMap_comp, e.inv_hom_id, causalHocolimMap_id]

/-- Canonical projection $|N_\bullet(\int \delta)| \to |N_\bullet \mathcal{C}|$ induced by the
Grothendieck forgetful functor `Functor.Elements.π δ` when values live in `Type u`. -/
noncomputable def causalHocolimProj {C : Type u} [Category.{v} C] (δ : C ⥤ Type u) :
    causalHocolim δ ⟶ classifyingSpace C :=
  classifyingSpaceMap (Functor.Elements.π δ)

lemma causalHocolimProj_def {C : Type u} [Category.{v} C] (δ : C ⥤ Type u) :
    causalHocolimProj δ = classifyingSpaceMap (Functor.Elements.π δ) := by rfl

end ClassifyingSpaceAndHocolim

/-! ### Topological simplices, singular simplices, singular homology, and discrete imset space -/

section SingularHomologyAndImsets

/-- Coordinate characterization of the standard topological $n$-simplex
`Convexity.StdSimplex ℝ (Fin (n + 1))`: its weight vectors are precisely the nonnegative tuples
$(t_0, \dots, t_n) \in \mathbb{R}^{n + 1}$ whose coordinates sum to $1$. -/
theorem stdSimplex_range_weights (n : ℕ) :
    Set.range (fun z : StdSimplex ℝ (Fin (n + 1)) ↦ (z.weights : Fin (n + 1) → ℝ)) =
      (⋂ i : Fin (n + 1), { t | 0 ≤ t i }) ∩ { t | ∑ i : Fin (n + 1), t i = 1 } :=
  StdSimplex.range_toFun_comp_weights

/-- Errata witness for the omission of nonnegativity $0 \le t_i$ in `uci.tex:1187`: the tuple
`(-1, 2)` sums to $1$ (`(-1 : ℝ) + 2 = 1`) yet cannot occur as `z.weights` of any point
`z : StdSimplex ℝ (Fin 2)`. -/
theorem stdSimplex_nonneg_coords_errata_witness :
    (∑ i : Fin 2, (![(-1 : ℝ), 2] : Fin 2 → ℝ) i = 1) ∧
      (∀ z : StdSimplex ℝ (Fin 2), (z.weights : Fin 2 → ℝ) ≠ ![(-1 : ℝ), 2]) := by
  refine ⟨by norm_num [Fin.sum_univ_two], fun z hz ↦ ?_⟩
  have h0 : 0 ≤ z.weights 0 := z.nonneg 0
  have hneg : z.weights 0 = -1 := congrFun hz 0
  linarith

/-- Bijection identifying the singular $n$-simplices of the classifying space $|N_\bullet C|$ with
continuous maps $\sigma : |\Delta_n| \to |N_\bullet C|$ from `StdSimplex ℝ (Fin (n + 1))`. -/
noncomputable def causalSingularSimplexEquiv (C : Type u) [Category.{v} C] (n : ℕ) :
    (TopCat.toSSet.obj (classifyingSpace C)) _⦋n⦌ ≃
      C(StdSimplex ℝ (Fin (n + 1)), classifyingSpace C) :=
  TopCat.toSSetObjEquiv (classifyingSpace C) (op ⦋n⦌)

@[simp]
lemma causalSingularSimplexEquiv_apply (C : Type u) [Category.{v} C] (n : ℕ)
    (σ : (TopCat.toSSet.obj (classifyingSpace C)) _⦋n⦌) :
    causalSingularSimplexEquiv C n σ =
      TopCat.toSSetObjEquiv (classifyingSpace C) (op ⦋n⦌) σ := by
  rfl

/-- Evaluating the $i$-th singular face $d_i \sigma$ of a singular $(n + 1)$-simplex $\sigma$ on a
point $z \in |\Delta_n|$ composes $\sigma$ with the $i$-th coface map `StdSimplex.map i.succAbove`.
-/
theorem singularSimplex_face_apply (X : TopCat.{u}) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌) (i : Fin (n + 2)) (z : StdSimplex ℝ (Fin (n + 1))) :
    TopCat.toSSetObjEquiv X (op ⦋n⦌) ((TopCat.toSSet.obj X).δ i σ) z =
      TopCat.toSSetObjEquiv X (op ⦋n + 1⦌) σ (StdSimplex.map i.succAbove z) :=
  TopCat.toSSetObjEquiv_δ_apply σ i z

/-- The $i$-th topological coface map `StdSimplex.map i.succAbove` inserts $0$ at coordinate $i$.
-/
theorem stdSimplex_face_weights_self {n : ℕ} (i : Fin (n + 2))
    (z : StdSimplex ℝ (Fin (n + 1))) :
    (StdSimplex.map i.succAbove z).weights i = 0 := by
  rw [StdSimplex.weights_map]
  exact Finsupp.mapDomain_of_notMem_range z.weights i (by simp)

/-- The $i$-th topological coface map `StdSimplex.map i.succAbove` places coordinate $j$ of $z$ at
index `i.succAbove j`, realizing $(t_0, \dots, t_{n-1}) \mapsto (t_0, \dots, t_{i-1}, 0, t_i,
\dots, t_{n-1})$. -/
theorem stdSimplex_face_weights_succAbove {n : ℕ} (i : Fin (n + 2))
    (z : StdSimplex ℝ (Fin (n + 1))) (j : Fin (n + 1)) :
    (StdSimplex.map i.succAbove z).weights (i.succAbove j) = z.weights j := by
  rw [StdSimplex.weights_map, Finsupp.mapDomain_apply]
  simp only [Finsupp.single_apply, Fin.succAbove_right_injective.eq_iff, Finsupp.sum_ite_eq',
    Finsupp.mem_support_iff, ne_eq, ite_not, ite_eq_right_iff]
  exact Eq.symm

/-- The integral singular chain complex $\mathbb{Z}(\mathrm{Sing}_\bullet(|N_\bullet \mathcal{C}|))$
of the classifying space of a category $\mathcal{C}$, valued in `AddCommGrpCat.{max u v}`. -/
@[expose]
noncomputable def causalSingularChainComplex (C : Type u) [Category.{v} C] :
    ChainComplex AddCommGrpCat.{max u v} ℕ :=
  ((AlgebraicTopology.singularChainComplexFunctor AddCommGrpCat.{max u v}).obj
    (AddCommGrpCat.of (ULift.{max u v} ℤ))).obj (classifyingSpace C)

lemma causalSingularChainComplex_def (C : Type u) [Category.{v} C] :
    causalSingularChainComplex C =
      ((AlgebraicTopology.singularChainComplexFunctor AddCommGrpCat.{max u v}).obj
        (AddCommGrpCat.of (ULift.{max u v} ℤ))).obj (classifyingSpace C) := by rfl

/-- On each singular $(n + 1)$-simplex generator $\sigma$, the boundary differential
$\partial : C_{n + 1} \to C_n$ of `causalSingularChainComplex C` acts by the alternating sum
$\sum_{i = 0}^{n + 1} (-1)^i d_i \sigma$. -/
theorem causalSingularChainComplex_d_on_generator (C : Type u) [Category.{v} C] {n : ℕ}
    (σ : (TopCat.toSSet.obj (classifyingSpace C)) _⦋n + 1⦌) :
    SSet.ιChainComplex (TopCat.toSSet.obj (classifyingSpace C))
        (R := AddCommGrpCat.of (ULift.{max u v} ℤ)) σ ≫
        (causalSingularChainComplex C).d (n + 1) n =
      ∑ i : Fin (n + 2),
        (-1) ^ i.val •
          SSet.ιChainComplex (TopCat.toSSet.obj (classifyingSpace C))
            (R := AddCommGrpCat.of (ULift.{max u v} ℤ))
            ((TopCat.toSSet.obj (classifyingSpace C)).δ i σ) :=
  SSet.ιChainComplex_d (TopCat.toSSet.obj (classifyingSpace C))
    (AddCommGrpCat.of (ULift.{max u v} ℤ)) σ

/-- The $n$-th integral singular homology group $H_n(|N_\bullet \mathcal{C}|; \mathbb{Z})$ of the
classifying space of a category $\mathcal{C}$. -/
@[expose]
noncomputable def causalSingularHomology (C : Type u) [Category.{v} C] (n : ℕ) :
    AddCommGrpCat.{max u v} :=
  ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{max u v} n).obj
    (AddCommGrpCat.of (ULift.{max u v} ℤ))).obj (classifyingSpace C)

lemma causalSingularHomology_def (C : Type u) [Category.{v} C] (n : ℕ) :
    causalSingularHomology C n =
      ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{max u v} n).obj
        (AddCommGrpCat.of (ULift.{max u v} ℤ))).obj (classifyingSpace C) := by rfl

/-- `causalSingularHomology C n` is the $n$-th homology object of `causalSingularChainComplex C`.
-/
theorem causalSingularHomology_eq_chainComplex_homology (C : Type u) [Category.{v} C] (n : ℕ) :
    causalSingularHomology C n = (causalSingularChainComplex C).homology n := by rfl

/-- Chain map on integral singular chain complexes induced by a functor $F : \mathcal{C} \to
\mathcal{D}$. -/
noncomputable def causalSingularChainComplexMap {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) : causalSingularChainComplex C ⟶ causalSingularChainComplex D :=
  ((AlgebraicTopology.singularChainComplexFunctor AddCommGrpCat.{max u v}).obj
    (AddCommGrpCat.of (ULift.{max u v} ℤ))).map (classifyingSpaceMap F)

lemma causalSingularChainComplexMap_def {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) :
    causalSingularChainComplexMap F =
      ((AlgebraicTopology.singularChainComplexFunctor AddCommGrpCat.{max u v}).obj
        (AddCommGrpCat.of (ULift.{max u v} ℤ))).map (classifyingSpaceMap F) := by rfl

/-- Induced homomorphism $H_n(|N_\bullet F|; \mathbb{Z})$ on integral singular homology groups. -/
noncomputable def causalSingularHomologyMap {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) (n : ℕ) : causalSingularHomology C n ⟶ causalSingularHomology D n :=
  ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{max u v} n).obj
    (AddCommGrpCat.of (ULift.{max u v} ℤ))).map (classifyingSpaceMap F)

lemma causalSingularHomologyMap_def {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) (n : ℕ) :
    causalSingularHomologyMap F n =
      ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{max u v} n).obj
        (AddCommGrpCat.of (ULift.{max u v} ℤ))).map (classifyingSpaceMap F) := by rfl

@[simp]
theorem causalSingularHomologyMap_id (C : Type u) [Category.{v} C] (n : ℕ) :
    causalSingularHomologyMap (𝟭 C) n = 𝟙 (causalSingularHomology C n) := by
  rw [causalSingularHomologyMap_def, classifyingSpaceMap_id, CategoryTheory.Functor.map_id]
  rfl

@[simp, reassoc]
theorem causalSingularHomologyMap_comp {C D E : Type u} [Category.{v} C] [Category.{v} D]
    [Category.{v} E] (F : C ⥤ D) (G : D ⥤ E) (n : ℕ) :
    causalSingularHomologyMap (F ⋙ G) n =
      causalSingularHomologyMap F n ≫ causalSingularHomologyMap G n := by
  rw [causalSingularHomologyMap_def, causalSingularHomologyMap_def, causalSingularHomologyMap_def,
    classifyingSpaceMap_comp, CategoryTheory.Functor.map_comp]
  rfl

/-- Zeroth singular homology of a discrete topological space `TopCat.discrete.obj α` with
coefficients in `R : A` is isomorphic to the coproduct $\bigoplus_{x : \alpha} R$. -/
noncomputable def discreteSpaceSingularHomologyZeroIso
    {A : Type u} [Category.{v} A] [Preadditive A] [HasCoproducts.{w} A] [CategoryWithHomology A]
    (α : Type w) (R : A) :
    ((AlgebraicTopology.singularHomologyFunctor A 0).obj R).obj (TopCat.discrete.obj α) ≅
      ∐ fun _ : α ↦ R :=
  AlgebraicTopology.singularHomologyFunctorZeroOfTotallyDisconnectedSpace A R
    (TopCat.discrete.obj α)

/-- Positive-degree singular homology $H_{n + 1}(X; R)$ of a discrete topological space
`X = TopCat.discrete.obj α` vanishes (`Limits.IsZero`). -/
theorem isZero_discreteSpaceSingularHomology_succ
    {A : Type u} [Category.{v} A] [Preadditive A] [HasCoproducts.{w} A] [CategoryWithHomology A]
    (α : Type w) (R : A) (n : ℕ) :
    Limits.IsZero
      (((AlgebraicTopology.singularHomologyFunctor A (n + 1)).obj R).obj
        (TopCat.discrete.obj α)) :=
  AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace A (n + 1) R
    (TopCat.discrete.obj α) (Nat.succ_ne_zero n)

/-- The finite discrete topological space on the $8$-element subset lattice `Finset (Fin 3)` of
subsets of three causal variables $N = \{a, b, c\}$ underlying a three-variable imset. -/
def imsetThreeSpace : TopCat.{0} :=
  TopCat.discrete.obj (Finset (Fin 3))

lemma imsetThreeSpace_def : imsetThreeSpace = TopCat.discrete.obj (Finset (Fin 3)) := by rfl

/-- The subset domain `Finset (Fin 3)` of a three-variable imset has cardinality $8$. -/
theorem card_imsetThreeSubsets : Fintype.card (Finset (Fin 3)) = 8 := by decide

/-- Integral zeroth singular homology $H_0(X; \mathbb{Z})$ of the three-variable discrete imset
space `imsetThreeSpace` is isomorphic to the $8$-fold coproduct $\bigoplus_{S \subseteq N}
\mathbb{Z}$. -/
noncomputable def imsetThreeSingularHomologyZeroIntIso :
    ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} 0).obj
      (AddCommGrpCat.of ℤ)).obj imsetThreeSpace ≅
      ∐ fun _ : Finset (Fin 3) ↦ AddCommGrpCat.of ℤ :=
  discreteSpaceSingularHomologyZeroIso (Finset (Fin 3)) (AddCommGrpCat.of ℤ)

/-- Integral singular homology $H_{n + 1}(X; \mathbb{Z})$ of `imsetThreeSpace` vanishes in every
positive degree $n + 1 \ge 1$. -/
theorem isZero_imsetThreeSingularHomology_succ_int (n : ℕ) :
    Limits.IsZero
      (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} (n + 1)).obj
        (AddCommGrpCat.of ℤ)).obj imsetThreeSpace) :=
  isZero_discreteSpaceSingularHomology_succ (Finset (Fin 3)) (AddCommGrpCat.of ℤ) n

/-- Real-coefficient zeroth singular homology $H_0(X; \mathbb{R})$ of the three-variable discrete
imset space `imsetThreeSpace` in `ModuleCat.{0} ℝ`, identified with the $8$-dimensional real vector
space `Finset (Fin 3) →₀ ℝ`. -/
noncomputable def imsetThreeSingularHomologyZeroRealIso :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) 0).obj
      (ModuleCat.of ℝ ℝ)).obj imsetThreeSpace ≅
      ModuleCat.of ℝ (Finset (Fin 3) →₀ ℝ) :=
  discreteSpaceSingularHomologyZeroIso (Finset (Fin 3)) (ModuleCat.of ℝ ℝ) ≪≫
    colimit.isoColimitCocone ⟨_, ModuleCat.finsuppCoconeIsColimit ℝ ℝ (Finset (Fin 3))⟩

/-- Real-coefficient singular homology $H_{n + 1}(X; \mathbb{R})$ of `imsetThreeSpace` in
`ModuleCat.{0} ℝ` vanishes in every positive degree $n + 1 \ge 1$. -/
theorem isZero_imsetThreeSingularHomology_succ_real (n : ℕ) :
    Limits.IsZero
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) (n + 1)).obj
        (ModuleCat.of ℝ ℝ)).obj imsetThreeSpace) :=
  isZero_discreteSpaceSingularHomology_succ (Finset (Fin 3)) (ModuleCat.of ℝ ℝ) n

end SingularHomologyAndImsets

/-! ### Concrete classifying spaces: discrete categories, ordinal posets, and CDU categories -/

section ConcreteClassifyingSpaces

private def nerveDiscreteLevelEquiv (X : Type u) (Δ : SimplexCategoryᵒᵖ) :
    (CategoryTheory.nerve (Discrete X)).obj Δ ≃ X where
  toFun F := (F.obj 0).as
  invFun x := (CategoryTheory.Functor.const _).obj (Discrete.mk x)
  left_inv F := by
    refine ComposableArrows.ext (fun i ↦ ?_) (fun i _ ↦ by subsingleton)
    exact Discrete.ext (Discrete.eq_of_hom (F.map (homOfLE (Fin.zero_le i))))
  right_inv _ := rfl

/-- The nerve of a discrete category `Discrete X` is naturally isomorphic to the constant
simplicial set `(Functor.const SimplexCategoryᵒᵖ).obj X`. -/
def nerveDiscreteIsoConst (X : Type u) :
    CategoryTheory.nerve (Discrete X) ≅ (CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj X :=
  NatIso.ofComponents (fun Δ ↦ (nerveDiscreteLevelEquiv X Δ).toIso) (fun {Δ₁ Δ₂} θ ↦ by
    ext F
    exact (Discrete.eq_of_hom (F.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))))).symm)

private def constSSetHomEquiv (X : Type u) (K : SSet.{u}) :
    ((CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj X ⟶ K) ≃ (X → K _⦋0⦌) where
  toFun α x := α.app (op ⦋0⦌) x
  invFun g :=
    { app Δ := ↾fun x ↦ K.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op (g x)
      naturality {Δ₁ Δ₂} θ := by
        ext x
        dsimp
        rw [← ConcreteCategory.comp_apply, ← K.map_comp]
        congr 2 }
  left_inv α := by
    ext Δ x
    have hnat := α.naturality_apply (SimplexCategory.const Δ.unop ⦋0⦌ 0).op x
    simpa using hnat.symm
  right_inv g := by
    ext x
    have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
    simp [hid]

private def discreteTopHomEquiv (X : Type u) (Y : TopCat.{u}) :
    (TopCat.discrete.obj X ⟶ Y) ≃ (X → Y) where
  toFun f := f.hom
  invFun f := TopCat.ofHom (X := TopCat.discrete.obj X) ⟨f, continuous_bot⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma discreteTopHomEquiv_comp (X : Type u) {Y₁ Y₂ : TopCat.{u}}
    (f : TopCat.discrete.obj X ⟶ Y₁) (g : Y₁ ⟶ Y₂) (x : X) :
    discreteTopHomEquiv X Y₂ (f ≫ g) x = g (discreteTopHomEquiv X Y₁ f x) :=
  rfl

private noncomputable def classifyingSpaceDiscreteHomEquiv (X : Type u) (Y : TopCat.{u}) :
    (classifyingSpace (Discrete X) ⟶ Y) ≃ (TopCat.discrete.obj X ⟶ Y) :=
  (Iso.homCongr (SSet.toTop.mapIso (nerveDiscreteIsoConst X)) (Iso.refl Y)).trans <|
    (sSetTopAdj.homEquiv ((CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj X) Y).trans <|
      (constSSetHomEquiv X (TopCat.toSSet.obj Y)).trans <|
        (Equiv.piCongrRight fun _ ↦ TopCat.toSSetObj₀Equiv).trans
          (discreteTopHomEquiv X Y).symm

private lemma classifyingSpaceDiscreteHomEquiv_naturality (X : Type u) {Y₁ Y₂ : TopCat.{u}}
    (h : classifyingSpace (Discrete X) ⟶ Y₁) (g : Y₁ ⟶ Y₂) :
    classifyingSpaceDiscreteHomEquiv X Y₂ (h ≫ g) =
      classifyingSpaceDiscreteHomEquiv X Y₁ h ≫ g := by
  apply (discreteTopHomEquiv X Y₂).injective
  ext x
  rw [discreteTopHomEquiv_comp]
  simp only [classifyingSpaceDiscreteHomEquiv]
  rfl

/-- For any type `X`, the classifying space `classifyingSpace (Discrete X)` of the discrete
category on `X` is canonically isomorphic in `TopCat.{u}` to `TopCat.discrete.obj X`. -/
noncomputable def classifyingSpaceDiscreteIso (X : Type u) :
    classifyingSpace (Discrete X) ≅ TopCat.discrete.obj X :=
  Coyoneda.ext (classifyingSpace (Discrete X)) (TopCat.discrete.obj X)
    (fun {Y} ↦ classifyingSpaceDiscreteHomEquiv X Y)
    (fun {Y} ↦ (classifyingSpaceDiscreteHomEquiv X Y).symm)
    (fun _ ↦ (classifyingSpaceDiscreteHomEquiv X _).symm_apply_apply _)
    (fun _ ↦ (classifyingSpaceDiscreteHomEquiv X _).apply_symm_apply _)
    (fun {Y₁ Y₂} f g ↦ by
      apply (classifyingSpaceDiscreteHomEquiv X Y₂).injective
      rw [(classifyingSpaceDiscreteHomEquiv X Y₂).apply_symm_apply,
        classifyingSpaceDiscreteHomEquiv_naturality,
        (classifyingSpaceDiscreteHomEquiv X Y₁).apply_symm_apply])

/-- Homeomorphism between `classifyingSpace (Discrete X)` and `TopCat.discrete.obj X`. -/
noncomputable def classifyingSpaceDiscreteHomeo (X : Type u) :
    classifyingSpace (Discrete X) ≃ₜ TopCat.discrete.obj X :=
  TopCat.homeoOfIso (classifyingSpaceDiscreteIso X)

/-- The classifying space of any discrete category `Discrete X` carries the discrete topology. -/
theorem discreteTopology_classifyingSpace_discrete (X : Type u) :
    DiscreteTopology (classifyingSpace (Discrete X)) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  have hEq : ({x} : Set (classifyingSpace (Discrete X))) =
      classifyingSpaceDiscreteHomeo X ⁻¹' {classifyingSpaceDiscreteHomeo X x} := by
    ext z
    simp [(classifyingSpaceDiscreteHomeo X).injective.eq_iff]
  rw [hEq]
  exact (isOpen_discrete _).preimage (classifyingSpaceDiscreteHomeo X).continuous

/-- Order isomorphism between the universe-lifted finite ordinal `ULift.{u} (Fin (n + 1))` and
`Fin (n + 1)`. -/
def uliftFinOrderIso (n : ℕ) : ULift.{u} (Fin (n + 1)) ≃o Fin (n + 1) where
  toEquiv := Equiv.ulift
  map_rel_iff' := Iff.rfl

/-- Yoneda representability of the nerve of the finite ordinal poset `ULift.{u} (Fin (n + 1))` by
`⦋n⦌ : SimplexCategory`. -/
def nerveOrdinalRepresentableBy (n : ℕ) :
    (CategoryTheory.nerve (ULift.{u} (Fin (n + 1)))).RepresentableBy ⦋n⦌ :=
  CategoryTheory.nerve.representableBy (ULift.{u} (Fin (n + 1))) (uliftFinOrderIso n)

/-- Isomorphism in `SSet.{u}` between the nerve of the finite ordinal poset
`ULift.{u} (Fin (n + 1))` and the standard simplicial $n$-simplex `Δ[n]`. -/
noncomputable def nerveOrdinalIsoStdSimplex (n : ℕ) :
    CategoryTheory.nerve (ULift.{u} (Fin (n + 1))) ≅ (Δ[n] : SSet.{u}) :=
  ((CategoryTheory.Functor.RepresentableBy.equivUliftYonedaIso
    (CategoryTheory.nerve (ULift.{u} (Fin (n + 1)))) ⦋n⦌)
      (nerveOrdinalRepresentableBy.{u} n)).symm

/-- Isomorphism in `TopCat.{u}` between the classifying space of the finite ordinal poset
`ULift.{u} (Fin (n + 1))` and the topological $n$-simplex `SimplexCategory.toTop.obj ⦋n⦌`. -/
noncomputable def classifyingSpaceOrdinalIsoTopSimplex (n : ℕ) :
    classifyingSpace (ULift.{u} (Fin (n + 1))) ≅ SimplexCategory.toTop.{u}.obj ⦋n⦌ :=
  SSet.toTop.mapIso (nerveOrdinalIsoStdSimplex.{u} n) ≪≫ SSet.toTopSimplex.{u}.app ⦋n⦌

/-- Homeomorphism between the classifying space of `ULift.{u} (Fin (n + 1))` and the standard
topological $n$-simplex `Convexity.StdSimplex ℝ (Fin (n + 1))`. -/
noncomputable def classifyingSpaceOrdinalHomeoStdSimplex (n : ℕ) :
    classifyingSpace (ULift.{u} (Fin (n + 1))) ≃ₜ StdSimplex ℝ (Fin (n + 1)) :=
  (TopCat.homeoOfIso (SSet.toTop.mapIso (nerveOrdinalIsoStdSimplex.{u} n))).trans
    (SimplexCategory.toTopHomeo ⦋n⦌)

/-- The classifying space of any nonempty finite ordinal poset `ULift.{u} (Fin (n + 1))` is
path-connected. -/
instance instPathConnectedClassifyingSpaceOrdinal (n : ℕ) :
    PathConnectedSpace (classifyingSpace (ULift.{u} (Fin (n + 1)))) :=
  (classifyingSpaceOrdinalHomeoStdSimplex.{u} n).symm.surjective.pathConnectedSpace
    (classifyingSpaceOrdinalHomeoStdSimplex.{u} n).symm.continuous

/-- Bundled identity CDU functor on a CDU symmetric monoidal category `C`. -/
def cduFunctorId (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] [CDUCategory C] :
    CDUFunctor C C where
  toFunctor := 𝟭 C

@[simp]
lemma cduFunctorId_toFunctor (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [CDUCategory C] :
    (cduFunctorId C).toFunctor = 𝟭 C := by rfl

/-- Bundled composition of CDU functors `F : CDUFunctor C D` and `G : CDUFunctor D E`. -/
def cduFunctorComp
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [CDUCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D] [CDUCategory D]
    {E : Type w} [Category.{w'} E] [MonoidalCategory.{w'} E] [CDUCategory E]
    (F : CDUFunctor C D) (G : CDUFunctor D E) : CDUFunctor C E where
  toFunctor := F.toFunctor ⋙ G.toFunctor

@[simp]
lemma cduFunctorComp_toFunctor
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [CDUCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D] [CDUCategory D]
    {E : Type w} [Category.{w'} E] [MonoidalCategory.{w'} E] [CDUCategory E]
    (F : CDUFunctor C D) (G : CDUFunctor D E) :
    (cduFunctorComp F G).toFunctor = F.toFunctor ⋙ G.toFunctor := by rfl

/-- The $n$-simplices of the nerve of the syntactic CDU category `SynCat D` encoding a directed
graph `D` are sequences of composable morphisms of length $n$ (`ComposableArrows (SynCat D) n`). -/
theorem dagCDUNerve_simplices_eq {V : Type u} [Fintype V] [LinearOrder V] (D : Digraph V)
    (n : ℕ) :
    (CategoryTheory.nerve (SynCat D)) _⦋n⦌ = ComposableArrows (SynCat D) n := by rfl

/-- The classifying space $|N_\bullet \mathbf{Syn}_D|$ of the syntactic CDU symmetric monoidal
category encoding a finite causal graph `D : Digraph V`. -/
@[expose]
noncomputable def dagCDUClassifyingSpace {V : Type u} [Fintype V] [LinearOrder V]
    (D : Digraph V) : TopCat.{u} :=
  classifyingSpace (SynCat D)

lemma dagCDUClassifyingSpace_def {V : Type u} [Fintype V] [LinearOrder V] (D : Digraph V) :
    dagCDUClassifyingSpace D = classifyingSpace (SynCat D) := by rfl

/-- Any CDU functor `F : CDUFunctor C D` (for instance $F : \mathbf{Syn}_G \to \mathbf{FinStoch}$)
induces a continuous map between the classifying spaces of `C` and `D`. -/
noncomputable def cduClassifyingSpaceMap
    {C D : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CDUCategory C]
    [Category.{v} D] [MonoidalCategory.{v} D] [CDUCategory D]
    (F : CDUFunctor C D) : classifyingSpace C ⟶ classifyingSpace D :=
  classifyingSpaceMap F.toFunctor

lemma cduClassifyingSpaceMap_def
    {C D : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CDUCategory C]
    [Category.{v} D] [MonoidalCategory.{v} D] [CDUCategory D]
    (F : CDUFunctor C D) :
    cduClassifyingSpaceMap F = classifyingSpaceMap F.toFunctor := by rfl

@[simp]
theorem cduClassifyingSpaceMap_id (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [CDUCategory C] :
    cduClassifyingSpaceMap (cduFunctorId C) = 𝟙 (classifyingSpace C) := by
  rw [cduClassifyingSpaceMap_def, cduFunctorId_toFunctor, classifyingSpaceMap_id]

@[simp, reassoc]
theorem cduClassifyingSpaceMap_comp
    {C D E : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CDUCategory C]
    [Category.{v} D] [MonoidalCategory.{v} D] [CDUCategory D]
    [Category.{v} E] [MonoidalCategory.{v} E] [CDUCategory E]
    (F : CDUFunctor C D) (G : CDUFunctor D E) :
    cduClassifyingSpaceMap (cduFunctorComp F G) =
      cduClassifyingSpaceMap F ≫ cduClassifyingSpaceMap G := by
  rw [cduClassifyingSpaceMap_def, cduClassifyingSpaceMap_def, cduClassifyingSpaceMap_def,
    cduFunctorComp_toFunctor, classifyingSpaceMap_comp]

/-- Homotopy colimit $|N_\bullet(\int (U \circ \mathcal{F} \circ \delta))|$ of a category `C`
(such as a CDU category `SynCat G`) equipped with a dataset functor `δ : C ⥤ Type w`, a semantic
functor `F : Type w ⥤ D` into a target category `D` (such as `FinStoch`), and a set-valued carrier
functor `U : D ⥤ Type w'`. -/
@[expose]
noncomputable def composedHocolim
    {C : Type u} [Category.{v} C] {D : Type u₁} [Category.{v₁} D]
    (δ : C ⥤ Type w) (F : Type w ⥤ D) (U : D ⥤ Type w') : TopCat.{max u v w'} :=
  causalHocolim (δ ⋙ F ⋙ U)

lemma composedHocolim_def
    {C : Type u} [Category.{v} C] {D : Type u₁} [Category.{v₁} D]
    (δ : C ⥤ Type w) (F : Type w ⥤ D) (U : D ⥤ Type w') :
    composedHocolim δ F U = causalHocolim (δ ⋙ F ⋙ U) := by rfl

/-- Covariant state-carrier functor `FinStoch.{u} ⥤ Type u` sending each finite state space `A` to
its stochastic states `𝟙_ FinStoch.{u} ⟶ A` (`coyoneda.obj (op (𝟙_ FinStoch.{u}))`). -/
noncomputable def finStochStateFunctor : FinStoch.{u} ⥤ Type u :=
  coyoneda.obj (op (MonoidalCategory.tensorUnit FinStoch.{u}))

/-- Natural transformations $\alpha : \delta_1 \longrightarrow \delta_2$ between dataset functors
induce continuous maps on `composedHocolim`, preserving identities and compositions. -/
noncomputable def composedHocolimMap
    {C : Type u} [Category.{v} C] {D : Type u₁} [Category.{v₁} D]
    {δ₁ δ₂ : C ⥤ Type w} (α : δ₁ ⟶ δ₂) (F : Type w ⥤ D) (U : D ⥤ Type w') :
    composedHocolim δ₁ F U ⟶ composedHocolim δ₂ F U :=
  causalHocolimMap (CategoryTheory.Functor.whiskerRight α (F ⋙ U))

lemma composedHocolimMap_def
    {C : Type u} [Category.{v} C] {D : Type u₁} [Category.{v₁} D]
    {δ₁ δ₂ : C ⥤ Type w} (α : δ₁ ⟶ δ₂) (F : Type w ⥤ D) (U : D ⥤ Type w') :
    composedHocolimMap α F U =
      causalHocolimMap (CategoryTheory.Functor.whiskerRight α (F ⋙ U)) := by rfl

@[simp]
theorem composedHocolimMap_id
    {C : Type u} [Category.{v} C] {D : Type u₁} [Category.{v₁} D]
    (δ : C ⥤ Type w) (F : Type w ⥤ D) (U : D ⥤ Type w') :
    composedHocolimMap (𝟙 δ) F U = 𝟙 (composedHocolim δ F U) := by
  rw [composedHocolimMap_def, CategoryTheory.Functor.whiskerRight_id', causalHocolimMap_id]
  rfl

@[simp, reassoc]
theorem composedHocolimMap_comp
    {C : Type u} [Category.{v} C] {D : Type u₁} [Category.{v₁} D]
    {δ₁ δ₂ δ₃ : C ⥤ Type w} (α : δ₁ ⟶ δ₂) (β : δ₂ ⟶ δ₃) (F : Type w ⥤ D) (U : D ⥤ Type w') :
    composedHocolimMap (α ≫ β) F U =
      composedHocolimMap α F U ≫ composedHocolimMap β F U := by
  rw [composedHocolimMap_def, composedHocolimMap_def, composedHocolimMap_def,
    CategoryTheory.Functor.whiskerRight_comp, causalHocolimMap_comp]
  rfl

private def pullbackElementsFunctor {C D : Type u} [Category.{v} C] [Category.{v} D]
    (Φ : C ⥤ D) (δ : D ⥤ Type w) : (Φ ⋙ δ).Elements ⥤ δ.Elements where
  obj e := CategoryTheory.Functor.elementsMk δ (Φ.obj e.obj) e.val
  map f := CategoryTheory.Functor.Elements.homMk (Φ.map f.hom) f.map_val

/-- Covariant functoriality of `causalHocolim` along a CDU functor `Φ : CDUFunctor C D` pulling back
a dataset functor `δ : D ⥤ Type w` to `Φ.toFunctor ⋙ δ`. -/
noncomputable def cduPullbackHocolimMap
    {C D : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CDUCategory C]
    [Category.{v} D] [MonoidalCategory.{v} D] [CDUCategory D]
    (Φ : CDUFunctor C D) (δ : D ⥤ Type w) :
    causalHocolim (Φ.toFunctor ⋙ δ) ⟶ causalHocolim δ :=
  classifyingSpaceMap (pullbackElementsFunctor Φ.toFunctor δ)

end ConcreteClassifyingSpaces

/-! ### Causally non-isomorphic effects on classifying spaces and homotopy colimits -/

section CausalEffectDefinitionsAndSurgery

/-- A *causally non-isomorphic effect* exists between a treatment category $\mathcal{C}_1$ and a
control category $\mathcal{C}_0$ on classifying spaces if $|N_\bullet \mathcal{C}_1| \not\cong
|N_\bullet \mathcal{C}_0|$ in `TopCat`. -/
def HasClassifyingCausalEffect (C₁ : Type u) [Category.{v} C₁]
    (C₀ : Type u) [Category.{v} C₀] : Prop :=
  IsEmpty (classifyingSpace C₁ ≅ classifyingSpace C₀)

lemma hasClassifyingCausalEffect_def (C₁ : Type u) [Category.{v} C₁]
    (C₀ : Type u) [Category.{v} C₀] :
    HasClassifyingCausalEffect C₁ C₀ =
      IsEmpty (classifyingSpace C₁ ≅ classifyingSpace C₀) := by
  rfl

@[simp]
lemma hasClassifyingCausalEffect_iff {C₁ : Type u} [Category.{v} C₁]
    {C₀ : Type u} [Category.{v} C₀] :
    HasClassifyingCausalEffect C₁ C₀ ↔
      IsEmpty (classifyingSpace C₁ ≅ classifyingSpace C₀) := by
  rfl

/-- `HasClassifyingCausalEffect C₁ C₀` coincides with `IsCausalNonIsomorphicEffect` applied to the
control and treatment classifying spaces in `TopCat`. -/
theorem hasClassifyingCausalEffect_iff_isCausalNonIsomorphicEffect
    (C₁ : Type u) [Category.{v} C₁] (C₀ : Type u) [Category.{v} C₀] :
    HasClassifyingCausalEffect C₁ C₀ ↔
      IsCausalNonIsomorphicEffect (classifyingSpace C₀) (classifyingSpace C₁) := by
  simp

/-- Left-and-right invertibility characterization: `HasClassifyingCausalEffect C₁ C₀` holds if and
only if there is no continuous map $f : |N_\bullet \mathcal{C}_1| \to |N_\bullet \mathcal{C}_0|$
that is both left-invertible and right-invertible (`IsBothInvertible f`). -/
theorem hasClassifyingCausalEffect_iff_not_exists_isBothInvertible
    (C₁ : Type u) [Category.{v} C₁] (C₀ : Type u) [Category.{v} C₀] :
    HasClassifyingCausalEffect C₁ C₀ ↔
      ¬ ∃ f : classifyingSpace C₁ ⟶ classifyingSpace C₀, IsBothInvertible f := by
  rw [exists_isBothInvertible_iff_nonempty_iso, not_nonempty_iff, hasClassifyingCausalEffect_iff]

/-- Homeomorphism characterization: `HasClassifyingCausalEffect C₁ C₀` holds if and only if
`classifyingSpace C₁` and `classifyingSpace C₀` are not homeomorphic. -/
theorem hasClassifyingCausalEffect_iff_isEmpty_homeo
    (C₁ : Type u) [Category.{v} C₁] (C₀ : Type u) [Category.{v} C₀] :
    HasClassifyingCausalEffect C₁ C₀ ↔
      IsEmpty (classifyingSpace C₁ ≃ₜ classifyingSpace C₀) :=
  ⟨fun h ↦ ⟨fun e ↦ h.false (TopCat.isoOfHomeo e)⟩,
   fun h ↦ ⟨fun e ↦ h.false (TopCat.homeoOfIso e)⟩⟩

/-- Homological obstruction criterion: if the integral singular homology groups of
$|N_\bullet \mathcal{C}_1|$ and $|N_\bullet \mathcal{C}_0|$ fail to be isomorphic in some degree
$n$, then `HasClassifyingCausalEffect C₁ C₀` holds. -/
theorem hasClassifyingCausalEffect_of_singularHomology_not_iso
    {C₁ C₀ : Type u} [Category.{v} C₁] [Category.{v} C₀] (n : ℕ)
    (h : IsEmpty (causalSingularHomology C₁ n ≅ causalSingularHomology C₀ n)) :
    HasClassifyingCausalEffect C₁ C₀ :=
  ⟨fun e ↦ h.false (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{max u v} n).obj
    (AddCommGrpCat.of (ULift.{max u v} ℤ))).mapIso e)⟩

/-- A *causally non-isomorphic effect* exists on homotopy colimits between a treatment dataset
functor $\delta_1 : \mathcal{C}_1 \to \mathbf{Set}$ and a control dataset functor
$\delta_0 : \mathcal{C}_0 \to \mathbf{Set}$ if $|N_\bullet(\int \delta_1)| \not\cong
|N_\bullet(\int \delta_0)|$ in `TopCat`. -/
def HasHocolimCausalEffect {C₁ C₀ : Type u} [Category.{v} C₁] [Category.{v} C₀]
    (δ₁ : C₁ ⥤ Type w) (δ₀ : C₀ ⥤ Type w) : Prop :=
  IsEmpty (causalHocolim δ₁ ≅ causalHocolim δ₀)

lemma hasHocolimCausalEffect_def {C₁ C₀ : Type u} [Category.{v} C₁] [Category.{v} C₀]
    (δ₁ : C₁ ⥤ Type w) (δ₀ : C₀ ⥤ Type w) :
    HasHocolimCausalEffect δ₁ δ₀ = IsEmpty (causalHocolim δ₁ ≅ causalHocolim δ₀) := by rfl

@[simp]
lemma hasHocolimCausalEffect_iff {C₁ C₀ : Type u} [Category.{v} C₁] [Category.{v} C₀]
    {δ₁ : C₁ ⥤ Type w} {δ₀ : C₀ ⥤ Type w} :
    HasHocolimCausalEffect δ₁ δ₀ ↔ IsEmpty (causalHocolim δ₁ ≅ causalHocolim δ₀) := by rfl

/-- `HasHocolimCausalEffect δ₁ δ₀` is equivalent to `HasClassifyingCausalEffect` on the categories
of elements `δ₁.Elements` and `δ₀.Elements`. -/
theorem hasHocolimCausalEffect_iff_elements {C₁ C₀ : Type u} [Category.{v} C₁] [Category.{v} C₀]
    (δ₁ : C₁ ⥤ Type w) (δ₀ : C₀ ⥤ Type w) :
    HasHocolimCausalEffect δ₁ δ₀ ↔ HasClassifyingCausalEffect δ₁.Elements δ₀.Elements := by rfl

/-- Left-and-right invertibility characterization: `HasHocolimCausalEffect δ₁ δ₀` holds if and only
if there is no continuous map $f : |N_\bullet(\int \delta_1)| \to |N_\bullet(\int \delta_0)|$ that
is both left-invertible and right-invertible (`IsBothInvertible f`). -/
theorem hasHocolimCausalEffect_iff_not_exists_isBothInvertible
    {C₁ C₀ : Type u} [Category.{v} C₁] [Category.{v} C₀]
    (δ₁ : C₁ ⥤ Type w) (δ₀ : C₀ ⥤ Type w) :
    HasHocolimCausalEffect δ₁ δ₀ ↔
      ¬ ∃ f : causalHocolim δ₁ ⟶ causalHocolim δ₀, IsBothInvertible f := by
  rw [exists_isBothInvertible_iff_nonempty_iso, not_nonempty_iff, hasHocolimCausalEffect_iff]

/-- Specialization to a fixed causal category $\mathcal{C}$ with treatment and placebo dataset
functors $\delta_1, \delta_0 : \mathcal{C} \to \mathbf{Set}$: naturally isomorphic datasets produce
no homotopy-colimit causal effect. -/
theorem not_hasHocolimCausalEffect_of_natIso {C : Type u} [Category.{v} C]
    {δ₁ δ₂ : C ⥤ Type w} (e : δ₁ ≅ δ₂) :
    ¬ HasHocolimCausalEffect δ₁ δ₂ :=
  fun h ↦ h.false (causalHocolimIsoOfNatIso e)

private lemma not_connectedSpace_topCatDiscrete_uliftBool :
    ¬ ConnectedSpace (TopCat.discrete.obj (ULift.{u} Bool)) := by
  intro hConn
  let s : Set (TopCat.discrete.obj (ULift.{u} Bool)) := {ULift.up true}
  have hs : IsClopen s := ⟨isClosed_discrete s, isOpen_discrete s⟩
  rcases isClopen_iff.mp hs with hEmpty | hUniv
  · exact Set.notMem_empty (ULift.up true) (hEmpty ▸ rfl)
  · have hMem : (ULift.up false : TopCat.discrete.obj (ULift.{u} Bool)) ∈ s :=
      hUniv ▸ Set.mem_univ _
    exact Bool.false_ne_true (congrArg ULift.down hMem)

/-- **Positive classifying-space causal effect under edge-deletion surgery**: deleting the directed
arrow in the two-variable causal model `ULift.{u} (Fin 2)` ($X \to Y$) to form the edgeless two-node
category `Discrete (ULift.{u} Bool)` ($X \quad Y$) produces a causally non-isomorphic effect on
classifying spaces, disconnecting a path-connected $1$-simplex into a two-point discrete space. -/
theorem hasClassifyingCausalEffect_edgeDeletion :
    HasClassifyingCausalEffect (Discrete (ULift.{u} Bool)) (ULift.{u} (Fin 2)) := by
  refine ⟨fun e ↦ not_connectedSpace_topCatDiscrete_uliftBool.{u} ?_⟩
  let h : classifyingSpace (ULift.{u} (Fin 2)) ≃ₜ TopCat.discrete.obj (ULift.{u} Bool) :=
    TopCat.homeoOfIso (e.symm ≪≫ classifyingSpaceDiscreteIso (ULift.{u} Bool))
  exact h.surjective.connectedSpace h.continuous

private def constUnitElementsToBase (C : Type u) [SmallCategory C] :
    ((CategoryTheory.Functor.const C).obj (ULift.{u} Unit)).Elements ⥤ C where
  obj e := e.obj
  map f := f.hom

private def baseToConstUnitElements (C : Type u) [SmallCategory C] :
    C ⥤ ((CategoryTheory.Functor.const C).obj (ULift.{u} Unit)).Elements where
  obj x := CategoryTheory.Functor.elementsMk _ x (ULift.up ())
  map f := CategoryTheory.Functor.Elements.homMk f rfl

private noncomputable def constUnitHocolimIso (C : Type u) [SmallCategory C] :
    classifyingSpace ((CategoryTheory.Functor.const C).obj (ULift.{u} Unit)).Elements ≅
      classifyingSpace C :=
  classifyingSpaceIsoOfStrictEquiv (constUnitElementsToBase C) (baseToConstUnitElements C)
    rfl rfl

/-- **Positive homotopy-colimit causal effect under edge-deletion surgery**: on a two-variable
causal system, deleting the arrow $X \to Y$ while retaining unit fibers produces non-isomorphic
homotopy colimits $|N_\bullet(\int \delta_1)| \not\cong |N_\bullet(\int \delta_0)|$. -/
theorem hasHocolimCausalEffect_edgeDeletion :
    HasHocolimCausalEffect
      ((CategoryTheory.Functor.const (Discrete (ULift.{u} Bool))).obj (ULift.{u} Unit))
      ((CategoryTheory.Functor.const (ULift.{u} (Fin 2))).obj (ULift.{u} Unit)) := by
  refine ⟨fun e ↦ hasClassifyingCausalEffect_edgeDeletion.{u}.false ?_⟩
  let e' :
      classifyingSpace
          ((CategoryTheory.Functor.const (Discrete (ULift.{u} Bool))).obj
            (ULift.{u} Unit)).Elements ≅
        classifyingSpace
          ((CategoryTheory.Functor.const (ULift.{u} (Fin 2))).obj
            (ULift.{u} Unit)).Elements := e
  exact (constUnitHocolimIso (Discrete (ULift.{u} Bool))).symm ≪≫ e' ≪≫
    constUnitHocolimIso (ULift.{u} (Fin 2))

private def twoRegimeProjBool :
    ((CategoryTheory.Functor.const (ULift.{u} (Fin 2))).obj (ULift.{u} Bool)).Elements ⥤
      Discrete (ULift.{u} Bool) where
  obj e := Discrete.mk e.val
  map {x y} f := Discrete.eqToHom (by simpa using f.map_val)

private def twoRegimeSecBool :
    Discrete (ULift.{u} Bool) ⥤
      ((CategoryTheory.Functor.const (ULift.{u} (Fin 2))).obj (ULift.{u} Bool)).Elements where
  obj b := CategoryTheory.Functor.elementsMk _ (ULift.up 0) b.as
  map {b₁ b₂} f := by
    rcases b₁ with ⟨v₁⟩
    rcases b₂ with ⟨v₂⟩
    exact CategoryTheory.Functor.Elements.homMk (𝟙 (ULift.up 0)) (Discrete.eq_of_hom f)

/-- **Positive homotopy-colimit causal effect across treatment vs placebo datasets on a fixed
category**: on the fixed two-variable causal category `ULift.{u} (Fin 2)` ($X \to Y$), a treatment
dataset with a single unified outcome trajectory (`ULift Unit`) and a control dataset splitting
into two disjoint outcome trajectories (`ULift Bool`) have non-isomorphic homotopy colimits. -/
theorem hasHocolimCausalEffect_sameCategory_datasets :
    HasHocolimCausalEffect
      ((CategoryTheory.Functor.const (ULift.{u} (Fin 2))).obj (ULift.{u} Unit))
      ((CategoryTheory.Functor.const (ULift.{u} (Fin 2))).obj (ULift.{u} Bool)) := by
  refine ⟨fun e ↦ not_connectedSpace_topCatDiscrete_uliftBool.{u} ?_⟩
  have hSecRet :
      twoRegimeSecBool.{u} ⋙ twoRegimeProjBool.{u} = 𝟭 (Discrete (ULift.{u} Bool)) :=
    CategoryTheory.Functor.ext (fun b ↦ Discrete.ext rfl) (fun _ _ _ ↦ by subsingleton)
  let e' :
      classifyingSpace
          ((CategoryTheory.Functor.const (ULift.{u} (Fin 2))).obj (ULift.{u} Unit)).Elements ≅
        classifyingSpace
          ((CategoryTheory.Functor.const (ULift.{u} (Fin 2))).obj (ULift.{u} Bool)).Elements := e
  let e₁ :
      classifyingSpace (ULift.{u} (Fin 2)) ≅
        classifyingSpace
          ((CategoryTheory.Functor.const (ULift.{u} (Fin 2))).obj (ULift.{u} Bool)).Elements :=
    (constUnitHocolimIso (ULift.{u} (Fin 2))).symm ≪≫ e'
  let q : classifyingSpace (ULift.{u} (Fin 2)) ⟶ TopCat.discrete.obj (ULift.{u} Bool) :=
    e₁.hom ≫ classifyingSpaceMap twoRegimeProjBool.{u} ≫
      (classifyingSpaceDiscreteIso (ULift.{u} Bool)).hom
  let s : TopCat.discrete.obj (ULift.{u} Bool) ⟶ classifyingSpace (ULift.{u} (Fin 2)) :=
    (classifyingSpaceDiscreteIso (ULift.{u} Bool)).inv ≫
      classifyingSpaceMap twoRegimeSecBool.{u} ≫ e₁.inv
  have hsq : s ≫ q = 𝟙 (TopCat.discrete.obj (ULift.{u} Bool)) := by
    simp only [s, q, Category.assoc]
    rw [Iso.inv_hom_id_assoc, ← classifyingSpaceMap_comp_assoc, hSecRet, classifyingSpaceMap_id,
      Category.id_comp, Iso.inv_hom_id]
  have hSurj : Function.Surjective q := fun y ↦ ⟨s y, congr($hsq y)⟩
  exact hSurj.connectedSpace q.hom.continuous

private def ordinalOpToOrdinal (n : ℕ) :
    (ULift.{u} (Fin (n + 1)))ᵒᵖ ⥤ ULift.{u} (Fin (n + 1)) where
  obj x := ULift.up (Fin.rev x.unop.down)
  map {x y} f :=
    have hle : (ULift.up (Fin.rev x.unop.down) : ULift.{u} (Fin (n + 1))) ≤
        ULift.up (Fin.rev y.unop.down) :=
      Fin.rev_le_rev.mpr (leOfHom (X := ULift.{u} (Fin (n + 1))) f.unop)
    homOfLE hle

private def ordinalToOrdinalOp (n : ℕ) :
    ULift.{u} (Fin (n + 1)) ⥤ (ULift.{u} (Fin (n + 1)))ᵒᵖ where
  obj x := op (ULift.up (Fin.rev x.down))
  map {x y} f :=
    have hle : (ULift.up (Fin.rev y.down) : ULift.{u} (Fin (n + 1))) ≤
        ULift.up (Fin.rev x.down) :=
      Fin.rev_le_rev.mpr (leOfHom (X := ULift.{u} (Fin (n + 1))) f)
    (homOfLE hle).op

/-- Reversing all arrows in the finite ordinal poset `ULift.{u} (Fin (n + 1))` preserves its
classifying space up to canonical isomorphism via order-reversal `Fin.rev`. -/
noncomputable def classifyingSpaceOrdinalOpIso (n : ℕ) :
    classifyingSpace (ULift.{u} (Fin (n + 1)))ᵒᵖ ≅ classifyingSpace (ULift.{u} (Fin (n + 1))) :=
  classifyingSpaceIsoOfStrictEquiv (ordinalOpToOrdinal n) (ordinalToOrdinalOp n)
    (CategoryTheory.Functor.ext
      (fun x ↦ Opposite.unop_injective (ULift.down_injective (Fin.rev_rev x.unop.down)))
      (fun _ _ _ ↦ Quiver.Hom.unop_inj (Subsingleton.elim _ _)))
    (CategoryTheory.Functor.ext
      (fun x ↦ ULift.down_injective (Fin.rev_rev x.down))
      (fun _ _ _ ↦ Subsingleton.elim _ _))

/-- **Absence of classifying-space causal effect under arrow reversal**: reversing all causal arrows
between the serial model $A \to B \to C$ (`ULift.{u} (Fin 3)`) and the reverse serial model
$C \to B \to A$ (`(ULift.{u} (Fin 3))ᵒᵖ`) induces an isomorphism of classifying spaces and therefore
produces no causally non-isomorphic classifying-space effect. -/
theorem not_hasClassifyingCausalEffect_arrowReversal :
    ¬ HasClassifyingCausalEffect (ULift.{u} (Fin 3))ᵒᵖ (ULift.{u} (Fin 3)) :=
  fun h ↦ h.false (classifyingSpaceOrdinalOpIso 2)

private noncomputable def stdSimplexRev {n : ℕ}
    (w : StdSimplex ℝ (Fin (n + 1))) : StdSimplex ℝ (Fin (n + 1)) :=
  StdSimplex.map Fin.rev w

private lemma stdSimplexRev_involutive {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) :
    stdSimplexRev (stdSimplexRev w) = w := by
  dsimp [stdSimplexRev]
  rw [← StdSimplex.map_comp]
  have hrr : (Fin.rev ∘ Fin.rev : Fin (n + 1) → Fin (n + 1)) = id := funext Fin.rev_rev
  rw [hrr, StdSimplex.map_id]

private lemma continuous_stdSimplexRev (n : ℕ) :
    Continuous (stdSimplexRev (n := n)) :=
  StdSimplex.continuous_map ℝ Fin.rev

private lemma stdSimplexRev_map_rev {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌)
    (w : StdSimplex ℝ (Fin (m + 1))) :
    stdSimplexRev (StdSimplex.map θ w) =
      StdSimplex.map (SimplexCategory.rev.map θ) (stdSimplexRev w) := by
  dsimp [stdSimplexRev]
  rw [← StdSimplex.map_comp, ← StdSimplex.map_comp]
  congr 1
  funext i
  exact congrArg Fin.rev (congrArg θ (Fin.rev_rev i).symm)

private noncomputable def opToRealizeHom (X : SSet.{u}) :
    SSet.toTop.obj X.op ⟶ SSet.toTop.obj X :=
  (sSetTopAdj.homEquiv X.op (SSet.toTop.obj X)).symm
    { app Δ := ↾fun x ↦ (TopCat.toSSetObjEquiv (SSet.toTop.obj X) Δ).symm <|
        (TopCat.toSSetObjEquiv (SSet.toTop.obj X) Δ
          ((sSetTopAdj.unit.app X).app Δ (SSet.opObjEquiv x))).comp
        ⟨stdSimplexRev, continuous_stdSimplexRev Δ.unop.len⟩
      naturality {Δ₁ Δ₂} θ := by
        rcases Δ₁ with ⟨Δ₁⟩
        rcases Δ₂ with ⟨Δ₂⟩
        let φ : Δ₂ ⟶ Δ₁ := θ.unop
        have hθ : θ = φ.op := rfl
        rw [hθ]
        ext x
        apply (TopCat.toSSetObjEquiv (SSet.toTop.obj X) (op Δ₂)).injective
        ext w
        dsimp
        have hx : X.op.map φ.op x =
            SSet.opObjEquiv.symm
              (X.map (SimplexCategory.rev.map φ).op (SSet.opObjEquiv x)) := rfl
        rw [hx, Equiv.apply_symm_apply]
        change (TopCat.toSSetObjEquiv (SSet.toTop.obj X) (op Δ₂)
          ((sSetTopAdj.unit.app X).app (op Δ₂)
            (X.map (SimplexCategory.rev.map φ).op (SSet.opObjEquiv x))))
            (stdSimplexRev w) =
          TopCat.toSSetObjEquiv (SSet.toTop.obj X) (op Δ₂)
            ((TopCat.toSSet.obj (SSet.toTop.obj X)).map φ.op
              ((TopCat.toSSetObjEquiv (SSet.toTop.obj X) (op Δ₁)).symm
                ((TopCat.toSSetObjEquiv (SSet.toTop.obj X) (op Δ₁)
                  ((sSetTopAdj.unit.app X).app (op Δ₁) (SSet.opObjEquiv x))).comp
                  ⟨stdSimplexRev, continuous_stdSimplexRev Δ₁.len⟩))) w
        rw [TopCat.toSSetObjEquiv_symm_naturality φ, Equiv.apply_symm_apply]
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
        rw [← SSet.toTopObjMk_def (X.map (SimplexCategory.rev.map φ).op (SSet.opObjEquiv x))
          (stdSimplexRev w)]
        rw [← SSet.toTopObjMk_def (SSet.opObjEquiv x) (stdSimplexRev (StdSimplex.map φ w))]
        rw [SSet.toTopObjMk_map, stdSimplexRev_map_rev] }

private lemma opToRealizeHom_toTopObjMk (X : SSet.{u}) {n : ℕ}
    (x : X.op _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
    opToRealizeHom X (SSet.toTopObjMk x w) =
      SSet.toTopObjMk (SSet.opObjEquiv x) (stdSimplexRev w) := by
  rw [SSet.apply_toTopObjMk]
  change TopCat.toSSetObjEquiv _ _ ((sSetTopAdj.homEquiv X.op _
    ((sSetTopAdj.homEquiv X.op _).symm _)).app _ x) w = _
  rw [Equiv.apply_symm_apply]
  dsimp
  rw [Equiv.apply_symm_apply]
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [← SSet.toTopObjMk_def]

private noncomputable def realizeToOpHom (X : SSet.{u}) :
    SSet.toTop.obj X ⟶ SSet.toTop.obj X.op :=
  (sSetTopAdj.homEquiv X (SSet.toTop.obj X.op)).symm
    { app Δ := ↾fun x ↦ (TopCat.toSSetObjEquiv (SSet.toTop.obj X.op) Δ).symm <|
        (TopCat.toSSetObjEquiv (SSet.toTop.obj X.op) Δ
          ((sSetTopAdj.unit.app X.op).app Δ (SSet.opObjEquiv.symm x))).comp
        ⟨stdSimplexRev, continuous_stdSimplexRev Δ.unop.len⟩
      naturality {Δ₁ Δ₂} θ := by
        rcases Δ₁ with ⟨Δ₁⟩
        rcases Δ₂ with ⟨Δ₂⟩
        let φ : Δ₂ ⟶ Δ₁ := θ.unop
        have hθ : θ = φ.op := rfl
        rw [hθ]
        ext x
        apply (TopCat.toSSetObjEquiv (SSet.toTop.obj X.op) (op Δ₂)).injective
        ext w
        dsimp
        rw [Equiv.apply_symm_apply]
        change (TopCat.toSSetObjEquiv (SSet.toTop.obj X.op) (op Δ₂)
          ((sSetTopAdj.unit.app X.op).app (op Δ₂)
            (SSet.opObjEquiv.symm (X.map φ.op x)))) (stdSimplexRev w) =
          TopCat.toSSetObjEquiv (SSet.toTop.obj X.op) (op Δ₂)
            ((TopCat.toSSet.obj (SSet.toTop.obj X.op)).map φ.op
              ((TopCat.toSSetObjEquiv (SSet.toTop.obj X.op) (op Δ₁)).symm
                ((TopCat.toSSetObjEquiv (SSet.toTop.obj X.op) (op Δ₁)
                  ((sSetTopAdj.unit.app X.op).app (op Δ₁) (SSet.opObjEquiv.symm x))).comp
                  ⟨stdSimplexRev, continuous_stdSimplexRev Δ₁.len⟩))) w
        rw [TopCat.toSSetObjEquiv_symm_naturality φ, Equiv.apply_symm_apply]
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
        rw [← SSet.toTopObjMk_def (SSet.opObjEquiv.symm (X.map φ.op x)) (stdSimplexRev w)]
        rw [← SSet.toTopObjMk_def (SSet.opObjEquiv.symm x)
          (stdSimplexRev (StdSimplex.map φ w))]
        have hmap : SSet.opObjEquiv.symm (X.map φ.op x) =
            X.op.map (SimplexCategory.rev.map φ).op (SSet.opObjEquiv.symm x) := by
          change _ = SSet.opObjEquiv.symm
            (X.map (SimplexCategory.rev.map (SimplexCategory.rev.map φ)).op
              (SSet.opObjEquiv (SSet.opObjEquiv.symm x)))
          rw [SimplexCategory.rev_map_rev_map, Equiv.apply_symm_apply]
        rw [hmap, SSet.toTopObjMk_map, stdSimplexRev_map_rev] }

private lemma realizeToOpHom_toTopObjMk (X : SSet.{u}) {n : ℕ}
    (x : X _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
    realizeToOpHom X (SSet.toTopObjMk x w) =
      SSet.toTopObjMk (SSet.opObjEquiv.symm x) (stdSimplexRev w) := by
  rw [SSet.apply_toTopObjMk]
  change TopCat.toSSetObjEquiv _ _ ((sSetTopAdj.homEquiv X _
    ((sSetTopAdj.homEquiv X _).symm _)).app _ x) w = _
  rw [Equiv.apply_symm_apply]
  dsimp
  rw [Equiv.apply_symm_apply]
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [← SSet.toTopObjMk_def]

/-- Canonical homeomorphism $|X^{\mathrm{op}}| \cong |X|$ in `TopCat.{u}` reversing barycentric
coordinates on every simplex of a simplicial set `X : SSet.{u}`. -/
noncomputable def sSetToTopOpIso (X : SSet.{u}) :
    SSet.toTop.obj X.op ≅ SSet.toTop.obj X where
  hom := opToRealizeHom X
  inv := realizeToOpHom X
  hom_inv_id := SSet.toTop_hom_ext fun _ x w ↦ by
    change realizeToOpHom X (opToRealizeHom X (SSet.toTopObjMk x w)) = SSet.toTopObjMk x w
    rw [opToRealizeHom_toTopObjMk, realizeToOpHom_toTopObjMk, stdSimplexRev_involutive]
    rfl
  inv_hom_id := SSet.toTop_hom_ext fun _ x w ↦ by
    change opToRealizeHom X (realizeToOpHom X (SSet.toTopObjMk x w)) = SSet.toTopObjMk x w
    rw [realizeToOpHom_toTopObjMk, opToRealizeHom_toTopObjMk, stdSimplexRev_involutive]
    rfl

/-- Canonical isomorphism $|N_\bullet \mathcal{C}^{\mathrm{op}}| \cong |N_\bullet \mathcal{C}|$
in `TopCat.{max u v}` for any category $\mathcal{C}$, obtained from
`CategoryTheory.nerve.opIso` and `sSetToTopOpIso`. -/
noncomputable def classifyingSpaceOpIso (C : Type u) [Category.{v} C] :
    classifyingSpace Cᵒᵖ ≅ classifyingSpace C :=
  SSet.toTop.mapIso (CategoryTheory.nerve.opIso C) ≪≫ sSetToTopOpIso (CategoryTheory.nerve C)

private def intervenedColliderToForkOp :
    ULift.{u} IntervenedColliderPoset ⥤ (ULift.{u} CausalForkPoset)ᵒᵖ where
  obj x := op (ULift.up (match x.down with
    | .nodeB => CausalForkPoset.nodeA
    | .nodeA => CausalForkPoset.nodeC
    | .nodeC => CausalForkPoset.nodeB))
  map {x y} f := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    have hle : x ≤ y := leOfHom (X := ULift.{u} IntervenedColliderPoset) f
    refine (homOfLE (X := ULift.{u} CausalForkPoset) ?_).op
    rcases x with _ | _ | _ <;> rcases y with _ | _ | _
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      | (change _ = _ ∨ _ at hle; simp at hle)

private def forkOpToIntervenedCollider :
    (ULift.{u} CausalForkPoset)ᵒᵖ ⥤ ULift.{u} IntervenedColliderPoset where
  obj x := ULift.up (match x.unop.down with
    | .nodeB => IntervenedColliderPoset.nodeC
    | .nodeA => IntervenedColliderPoset.nodeB
    | .nodeC => IntervenedColliderPoset.nodeA)
  map {x y} f := by
    rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩
    have hle : y ≤ x := leOfHom (X := ULift.{u} CausalForkPoset) f.unop
    refine homOfLE (X := ULift.{u} IntervenedColliderPoset) ?_
    rcases x with _ | _ | _ <;> rcases y with _ | _ | _
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      | (change _ = _ ∨ _ at hle; simp at hle)

/-- Strict isomorphism in `TopCat.{u}` between the classifying space of the intervened collider
$B \to C \leftarrow A$ and the classifying space of the causal fork $A \leftarrow B \to C$. -/
noncomputable def classifyingSpace_intervenedCollider_iso_causalFork :
    classifyingSpace (ULift.{u} IntervenedColliderPoset) ≅
      classifyingSpace (ULift.{u} CausalForkPoset) :=
  classifyingSpaceIsoOfStrictEquiv intervenedColliderToForkOp forkOpToIntervenedCollider
    (CategoryTheory.Functor.ext
      (fun x ↦ ULift.down_injective (by rcases x with ⟨_ | _ | _⟩ <;> rfl))
      (fun _ _ _ ↦ Subsingleton.elim _ _))
    (CategoryTheory.Functor.ext
      (fun x ↦ Opposite.unop_injective (ULift.down_injective (by
        rcases x with ⟨⟨_ | _ | _⟩⟩ <;> rfl)))
      (fun _ _ _ ↦ Quiver.Hom.unop_inj (Subsingleton.elim _ _))) ≪≫
    classifyingSpaceOpIso (ULift.{u} CausalForkPoset)

/-- The intervened collider category $B \to C \leftarrow A$ and causal fork category
$A \leftarrow B \to C$ are non-equivalent (`IsEmpty` on equivalences): the intervened collider has
a terminal object (`nodeC`) receiving morphisms from all three objects, whereas the fork has no
terminal object. -/
theorem isEmpty_equiv_intervenedCollider_causalFork :
    IsEmpty (ULift.{u} IntervenedColliderPoset ≌ ULift.{v} CausalForkPoset) := by
  refine ⟨fun E ↦ ?_⟩
  let fB : ULift.up.{u} IntervenedColliderPoset.nodeB ⟶
      ULift.up.{u} IntervenedColliderPoset.nodeC :=
    homOfLE (Or.inr (Or.inl ⟨rfl, rfl⟩))
  let fA : ULift.up.{u} IntervenedColliderPoset.nodeA ⟶
      ULift.up.{u} IntervenedColliderPoset.nodeC :=
    homOfLE (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have invB : ∀ x : ULift.{u} IntervenedColliderPoset,
      Nonempty (x ⟶ ULift.up.{u} IntervenedColliderPoset.nodeC) := fun x ↦ by
    rcases x with ⟨_ | _ | _⟩
    · exact ⟨fB⟩
    · exact ⟨fA⟩
    · exact ⟨𝟙 _⟩
  have hasTermFork : ∀ y : ULift.{v} CausalForkPoset,
      Nonempty (y ⟶ E.functor.obj (ULift.up.{u} IntervenedColliderPoset.nodeC)) := fun y ↦ by
    obtain ⟨h⟩ := invB (E.inverse.obj y)
    exact ⟨E.counitIso.inv.app y ≫ E.functor.map h⟩
  obtain ⟨hA⟩ := hasTermFork (ULift.up CausalForkPoset.nodeA)
  obtain ⟨hC⟩ := hasTermFork (ULift.up CausalForkPoset.nodeC)
  have hleA : CausalForkPoset.nodeA ≤
      (E.functor.obj (ULift.up.{u} IntervenedColliderPoset.nodeC)).down :=
    leOfHom (X := ULift.{v} CausalForkPoset) hA
  have hleC : CausalForkPoset.nodeC ≤
      (E.functor.obj (ULift.up.{u} IntervenedColliderPoset.nodeC)).down :=
    leOfHom (X := ULift.{v} CausalForkPoset) hC
  rcases hT : (E.functor.obj (ULift.up.{u} IntervenedColliderPoset.nodeC)).down with _ | _ | _ <;>
    simp_all [LE.le]

/-- Refutation of the biconditional asserted in Definition 32 (`uci.tex:1265`): even for small
three-object causal categories (`u = v`), categorical non-equivalence
`IsEmpty (C₁ ≌ C₀)` does **not** hold if and only if `HasClassifyingCausalEffect C₁ C₀`.
Indeed, `ULift IntervenedColliderPoset` ($B \to C \leftarrow A$) and `ULift CausalForkPoset`
($A \leftarrow B \to C$) are non-equivalent yet have isomorphic classifying spaces, so
`¬ HasClassifyingCausalEffect`. -/
theorem not_forall_catNonEquiv_iff_hasClassifyingCausalEffect :
    ¬ (∀ (C₁ C₀ : Type u) [Category.{u} C₁] [Category.{u} C₀],
        IsEmpty (C₁ ≌ C₀) ↔ HasClassifyingCausalEffect C₁ C₀) := by
  intro H
  have hEff : HasClassifyingCausalEffect (ULift.{u} IntervenedColliderPoset)
      (ULift.{u} CausalForkPoset) :=
    (H (ULift.{u} IntervenedColliderPoset) (ULift.{u} CausalForkPoset)).mp
      isEmpty_equiv_intervenedCollider_causalFork
  exact hEff.false classifyingSpace_intervenedCollider_iso_causalFork

/-- Refutation of the biconditional asserted in Definition 33 (`uci.tex:1271`): for homotopy
colimits, `HasHocolimCausalEffect δ₁ δ₀` can hold even when the underlying causal categories
`C₁` and `C₀` are strictly equal (hence equivalent), as witnessed by
`hasHocolimCausalEffect_sameCategory_datasets`. -/
theorem not_forall_catNonEquiv_iff_hasHocolimCausalEffect :
    ¬ (∀ (C₁ C₀ : Type u) [Category.{u} C₁] [Category.{u} C₀]
        (δ₁ : C₁ ⥤ Type u) (δ₀ : C₀ ⥤ Type u),
        IsEmpty (C₁ ≌ C₀) ↔ HasHocolimCausalEffect δ₁ δ₀) := by
  intro H
  let C : Type u := ULift.{u} (Fin 2)
  have hNonEquiv : IsEmpty (C ≌ C) :=
    (H C C
      ((CategoryTheory.Functor.const C).obj (ULift.{u} Unit))
      ((CategoryTheory.Functor.const C).obj (ULift.{u} Bool))).mpr
      hasHocolimCausalEffect_sameCategory_datasets
  exact hNonEquiv.false (CategoryTheory.Equivalence.refl)

end CausalEffectDefinitionsAndSurgery

end Papers.arxiv_2212_08981
