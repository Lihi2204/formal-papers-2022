module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sridhar Mahadevan, "Unifying Causal
   Inference and Reinforcement Learning using Higher-Order Category Theory", arXiv:2209.06262
   (v1), https://arxiv.org/abs/2209.06262. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Quasicategory.StrictSegal
public import PaperLib.Probability.GraphicalModel.Graphoid
public import PaperLib.Statistics.Causal.DSeparation
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Universal Causal Models, Causal Horns, Separoids, Imsets, and Classifying Spaces

Formalization of the universal causal inference theory from Mahadevan's
*Unifying Causal Inference and Reinforcement Learning using Higher-Order Category Theory*
(`arXiv:2209.06262v1`, Section 5) under standard Lean axioms.

## Main declarations

* **Universal Causal Framework and Concrete Instantiations**:
  - `UniversalCausalFramework`, `UniversalCausalFramework.interventionEffect`:
    category-theoretic universal causal framework bundling causal, construction, intervention,
    observation, and evaluation categories and functors (`constructFunctor`, `interventionFunctor`,
    `obsFunctor`, `evalFunctor`).
  - `CovidActivity`, `ballgame`, `walking`, `eatingOut`, `hiking`, `exposure`,
    `walkingIntervention`, `covidUniversalCausal`: the COVID-19 activity/exposure categorical
    model with Cartesian-product construction, comma-category interventions, coyoneda
    observations, and finitely-supported measure pushforward evaluation.
  - `simplicialTopUniversalCausal`, `simplicialUniversalCausal`,
    `simplicialUniversalCausal_construct_nerve`, `simplicialUniversalCausal_obsObj_nerve`:
    simplicial and DAG intervention frameworks with `nerveFunctor` constructions,
    `SimplexCategory` face/degeneracy interventions, representable observation functors,
    geometric realization, and singular homology evaluation.
* **Causal Horns and Inner Horn Filling**:
  - `CausalHorn`, `threeSimplex_missingFace_comp`, `threeSimplexMissingFace`,
    `threeSimplexCausalHorn`, `threeSimplexCausalFiller`,
    `existsUnique_threeSimplexCausalFiller`, `threeSimplex_finFour_causalFiller_witness`,
    `nerve_existsUnique_innerHorn`: causal horns `Λ[n, i] ⟶ nerve C`, explicit 3-simplex
    `Λ[3, 2]` horn extension reconstructing the missing `(0, 1, 3)` face and unique 3-simplex
    filler in any category, and the general universe-polymorphic unique inner-horn filler on
    `nerve C`.
* **Separoids and Strong Separoids**:
  - `IsSeparoid`, `IsStrongSeparoid`, `IsSeparoid.mono_left`, `IsSeparoid.mono_right`,
    `IsSeparoid.trivial_bot`: lattice-theoretic separoid and strong separoid axioms (`P1`–`P6`)
    over the preorder category `Preorder.smallCategory S`.
  - `IsSeparoid.of_isSemiGraphoid`, `IsStrongSeparoid.of_isGraphoid`,
    `instIsStrongSeparoidSeparates`, `isSemiGraphoid_isDSeparated`,
    `instIsSeparoidIsDSeparated`, `exists_isSeparoid_not_isStrongSeparoid`: bridges connecting
    separoids to `ProbabilityTheory.IsSemiGraphoid`, `ProbabilityTheory.IsGraphoid`,
    `SimpleGraph.Separates`, and `Digraph.IsDSeparated`, plus strictness separation showing `P6`
    is independent of `P1`–`P5`.
* **Integer-Valued Multisets (Imsets), 3-Variable Equivalence Classes, and Outer Horns**:
  - `Imset`, `StructuralImset`, `Imset.toStructuralImset`, `deltaImset`,
    `imset_eq_sum_deltaImset`, `elemImset`, `sum_elemImset_eq_zero`, `parentsFinset`,
    `dagStandardImset`, `sum_dagStandardImset_eq_zero`: combinatorial, elementary, structural, and
    standard DAG imsets with zero-sum conservation.
  - `chainThreeDigraph`, `revChainThreeDigraph`, `forkThreeDigraph`, `forkAtZeroThreeDigraph`,
    `colliderThreeDigraph`, `emptyThreeDigraph`, `singleEdgeThreeDigraph`, `completeThreeDigraph`,
    `dagStandardImset_chainThreeDigraph_eq_elemImset`,
    `dagStandardImset_colliderThreeDigraph_eq_elemImset`,
    `isDSeparated_colliderThreeDigraph_empty`,
    `not_isDSeparated_colliderThreeDigraph_given_collider`: 3-variable acyclic digraphs with exact
    standard-imset formulas, elementary imset identities, Markov equivalence class identification,
    genuine collider $d$-separation contrast, and `Digraph.IsDSeparated` correspondence.
  - `ReachObj`, `outerHorn₂₂`, `outerHorn₂₂_filler_nonempty_hom`,
    `not_exists_filler_outerHorn₂₂_colliderThreeDigraph`,
    `exists_filler_outerHorn₂₂_completeThreeDigraph`: outer-horn `Λ[2, 2]` non-fillability witness
    on the reachability preorder of the collider DAG vs. fillability on the complete DAG.
* **Adjoint Functors, Classifying Space, and Singular Homology**:
  - `causalClassifyingSpace`, `causalClassifyingSpaceFunctor`,
    `causal_nerveFunctor_fullyFaithful`, `isIso_nerveAdjunction_counit`,
    `isIso_nerveAdjunction_unit_nerve`: lossless embedding of causal categories via `nerveFunctor`
    and its adjunction with `hoFunctor`.
  - `imsetLatticeSpace`, `totallyDisconnectedSpace_imsetLatticeSpace`,
    `isZero_singularHomology_imsetLatticeSpace_int`,
    `isZero_singularHomology_imsetLatticeSpace_real`,
    `singularHomologyZeroIso_imsetLatticeSpace_int`,
    `finrank_singularHomologyZero_imsetLatticeSpace_real`: singular homology of the 8-element
    discrete subset lattice over `{a, b, c}` in integer and real coefficients.

## Source correspondence

- `uci.tex`:
  - Section 5 (`Universal Causal Model`): `UniversalCausalFramework`,
    `CovidActivity`, `exposure`, `walkingIntervention`, `covidUniversalCausal`,
    `simplicialTopUniversalCausal`, `simplicialUniversalCausal`,
    `simplicialUniversalCausal_construct_nerve`, `simplicialUniversalCausal_obsObj_nerve`.
  - Section 5.1 (`Causal Horns`): `CausalHorn`, `threeSimplex_missingFace_comp`,
    `threeSimplexMissingFace`, `threeSimplexCausalHorn`, `threeSimplexCausalFiller`,
    `existsUnique_threeSimplexCausalFiller`, `threeSimplex_finFour_causalFiller_witness`,
    `nerve_existsUnique_innerHorn`.
  - Section 5.2 (`Separoids`): `IsSeparoid`, `IsStrongSeparoid`, `IsSeparoid.trivial_bot`,
    `IsSeparoid.of_isSemiGraphoid`, `IsStrongSeparoid.of_isGraphoid`,
    `instIsStrongSeparoidSeparates`, `instIsSeparoidIsDSeparated`,
    `exists_isSeparoid_not_isStrongSeparoid`.
  - Section 5.3 (`Imsets`): `Imset`, `StructuralImset`, `deltaImset`, `imset_eq_sum_deltaImset`,
    `elemImset`, `sum_elemImset_eq_zero`, `dagStandardImset`, `sum_dagStandardImset_eq_zero`, the
    3-variable DAG imset calculations and collider $d$-separation on `Fin 3`, and the outer-horn
    `Λ[2, 2]` fillability contrast (`ReachObj`, `outerHorn₂₂`).
  - Section 5.4 (`Adjoint Functors` and lossless nerve): `causalClassifyingSpace`,
    `causalClassifyingSpaceFunctor`, `isIso_nerveAdjunction_counit`,
    `isIso_nerveAdjunction_unit_nerve`.
  - Section 5.5 (`Classifying Spaces and Singular Homology`): `imsetLatticeSpace`,
    `isZero_singularHomology_imsetLatticeSpace_int`,
    `isZero_singularHomology_imsetLatticeSpace_real`,
    `singularHomologyZeroIso_imsetLatticeSpace_int`,
    `finrank_singularHomologyZero_imsetLatticeSpace_real`.

## Formalization Notes

None.
-/

@[expose] public section

open CategoryTheory Opposite Limits

namespace Papers.arxiv_2209_06262

/-! ### 1. Universal Causal Framework and Concrete Instantiations -/

section UniversalCausalFramework

universe u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ u₅ v₅

/-- A universal causal framework bundling a causal category `CausalCat`, construction category
`ConstructionCat` with `constructFunctor` into `CausalCat`, intervention category `InterventionCat`
with `interventionFunctor`, observation category `ObsCat` with `obsFunctor`, and evaluation
category `EvalCat` with `evalFunctor`. -/
structure UniversalCausalFramework where
  /-- The underlying causal category whose objects and arrows encode causal variables and
  mechanisms. -/
  CausalCat : Type u₁
  /-- Categorical structure on `CausalCat`. -/
  [causalCategory : Category.{v₁} CausalCat]
  /-- Category of construction objects used to build causal models from elementary parts. -/
  ConstructionCat : Type u₂
  /-- Categorical structure on `ConstructionCat`. -/
  [constructionCategory : Category.{v₂} ConstructionCat]
  /-- Functor realizing construction objects inside `CausalCat`. -/
  constructFunctor : ConstructionCat ⥤ CausalCat
  /-- The category of experimental designs / interventions. -/
  InterventionCat : Type u₃
  /-- Categorical structure on `InterventionCat`. -/
  [interventionCategory : Category.{v₃} InterventionCat]
  /-- Functor realizing experimental designs inside the causal category. -/
  interventionFunctor : InterventionCat ⥤ CausalCat
  /-- The category in which observations take values. -/
  ObsCat : Type u₄
  /-- Categorical structure on `ObsCat`. -/
  [obsCategory : Category.{v₄} ObsCat]
  /-- Covariant observation functor assigning state spaces or measurements to causal objects. -/
  obsFunctor : CausalCat ⥤ ObsCat
  /-- The category in which causal evaluations (e.g., probability laws or homology) live. -/
  EvalCat : Type u₅
  /-- Categorical structure on `EvalCat`. -/
  [evalCategory : Category.{v₅} EvalCat]
  /-- Covariant evaluation functor assigning interventional outcomes to causal objects. -/
  evalFunctor : CausalCat ⥤ EvalCat

attribute [scoped instance] UniversalCausalFramework.causalCategory
  UniversalCausalFramework.constructionCategory
  UniversalCausalFramework.interventionCategory
  UniversalCausalFramework.obsCategory
  UniversalCausalFramework.evalCategory

open scoped Papers.arxiv_2209_06262

namespace UniversalCausalFramework

/-- Composite functor sending an intervention to its evaluated causal outcome. -/
def interventionEvalFunctor (U : UniversalCausalFramework) : U.InterventionCat ⥤ U.EvalCat :=
  U.interventionFunctor ⋙ U.evalFunctor

/-- Definitional unfolding of `interventionEvalFunctor`. -/
lemma interventionEvalFunctor_def (U : UniversalCausalFramework) :
    U.interventionEvalFunctor = U.interventionFunctor ⋙ U.evalFunctor := rfl

/-- Evaluation of an experimental intervention object in `U.EvalCat`. -/
def interventionEffect (U : UniversalCausalFramework) (X : U.InterventionCat) : U.EvalCat :=
  U.interventionEvalFunctor.obj X

/-- Definitional unfolding of `interventionEffect`. -/
lemma interventionEffect_def (U : UniversalCausalFramework) (X : U.InterventionCat) :
    U.interventionEffect X = U.evalFunctor.obj (U.interventionFunctor.obj X) := rfl

/-- Composite functor sending an intervention to its observed state space. -/
def interventionObsFunctor (U : UniversalCausalFramework) : U.InterventionCat ⥤ U.ObsCat :=
  U.interventionFunctor ⋙ U.obsFunctor

/-- Definitional unfolding of `interventionObsFunctor`. -/
lemma interventionObsFunctor_def (U : UniversalCausalFramework) :
    U.interventionObsFunctor = U.interventionFunctor ⋙ U.obsFunctor := rfl

end UniversalCausalFramework

end UniversalCausalFramework

section CovidInstantiation

/-- The four activities in the COVID-19 exposure model: ballgame (`0`), walking (`1`), eating out
(`2`), and hiking (`3`). -/
abbrev CovidActivity : Type 0 := Fin 4

/-- Activity `0`: attending a ballgame. -/
def ballgame : CovidActivity := 0

/-- Activity `1`: walking outdoors. -/
def walking : CovidActivity := 1

/-- Activity `2`: eating out. -/
def eatingOut : CovidActivity := 2

/-- Activity `3`: hiking. -/
def hiking : CovidActivity := 3

/-- The causal mechanism `exposure : CovidActivity → Bool` mapping `ballgame` and `eatingOut` to
`true` (positive) and `walking` and `hiking` to `false` (negative). -/
def exposure : CovidActivity → Bool
  | 0 => true
  | 1 => false
  | 2 => true
  | 3 => false

/-- Definitional equations for `exposure`. -/
@[simp, grind =] lemma exposure_ballgame : exposure ballgame = true := rfl
/-- Evaluation of `exposure` on `walking`. -/
@[simp, grind =] lemma exposure_walking : exposure walking = false := rfl
/-- Evaluation of `exposure` on `eatingOut`. -/
@[simp, grind =] lemma exposure_eatingOut : exposure eatingOut = true := rfl
/-- Evaluation of `exposure` on `hiking`. -/
@[simp, grind =] lemma exposure_hiking : exposure hiking = false := rfl

/-- The point intervention `1 → CovidActivity` selecting `walking`. -/
def walkingIntervention : PUnit → CovidActivity := fun _ ↦ walking

/-- Definitional unfolding of `walkingIntervention`. -/
lemma walkingIntervention_def : walkingIntervention = fun _ ↦ walking := rfl

/-- Pointwise evaluation of `walkingIntervention`. -/
@[simp, grind =] lemma walkingIntervention_apply (u : PUnit) :
    walkingIntervention u = walking := rfl

/-- The free `ℝ`-vector-space / signed-measure pushforward functor `Type 0 ⥤ ModuleCat.{0} ℝ`,
sending a type `X` to `X →₀ ℝ` and a map `f : X ⟶ Y` to linear pushforward `Finsupp.lmapDomain`. -/
noncomputable def freeRealMeasureFunctor : Type 0 ⥤ ModuleCat.{0} ℝ where
  obj X := ModuleCat.of ℝ (X →₀ ℝ)
  map f := ModuleCat.ofHom (Finsupp.lmapDomain ℝ ℝ f)
  map_id _ := by
    ext x
    simp
  map_comp _ _ := by
    ext x
    simp

/-- Action of `freeRealMeasureFunctor` on a point-mass distribution `Finsupp.single x c`. -/
@[simp] lemma freeRealMeasureFunctor_map_single {X Y : Type 0} (f : X → Y) (x : X) (c : ℝ) :
    freeRealMeasureFunctor.map (↾f) (Finsupp.single x c) = Finsupp.single (f x) c :=
  Finsupp.mapDomain_single

/-- Universal causal framework instantiation for the COVID-19 activity/exposure model, using
`Type 0` as `CausalCat`, Cartesian product on `Type 0 × Type 0` as `constructFunctor`, the comma
category `Under PUnit` as `InterventionCat`, `coyoneda.obj (op PUnit)` as `obsFunctor`, and
`freeRealMeasureFunctor` as `evalFunctor`. -/
noncomputable abbrev covidUniversalCausal : UniversalCausalFramework where
  CausalCat := Type 0
  ConstructionCat := Type 0 × Type 0
  constructFunctor := { obj := fun p ↦ p.1 × p.2, map := fun f ↦ ↾Prod.map f.1 f.2 }
  InterventionCat := Under PUnit.{1}
  interventionFunctor := Under.forget PUnit.{1}
  ObsCat := Type 0
  obsFunctor := coyoneda.obj (op PUnit.{1})
  EvalCat := ModuleCat.{0} ℝ
  evalFunctor := freeRealMeasureFunctor

/-- The `Under PUnit` object witnessing the `walkingIntervention` into `CovidActivity`. -/
def covidWalkingInterventionObj : covidUniversalCausal.InterventionCat :=
  Under.mk (↾walkingIntervention : PUnit.{1} ⟶ CovidActivity)

/-- The `Under PUnit` object representing the induced test outcome under `walkingIntervention`. -/
def covidNegativeOutcomeObj : covidUniversalCausal.InterventionCat :=
  Under.mk (↾(exposure ∘ walkingIntervention) : PUnit.{1} ⟶ Bool)

/-- The `Under PUnit` morphism representing `exposure` acting after `walkingIntervention`. -/
def covidExposureUnderHom : covidWalkingInterventionObj ⟶ covidNegativeOutcomeObj :=
  Under.homMk (↾exposure : CovidActivity ⟶ Bool) rfl

/-- Applying `covidUniversalCausal.obsFunctor` to `↾exposure` maps `↾walkingIntervention` to the
constant `false` observation. -/
theorem covidUniversalCausal_obsFunctor_walking :
    covidUniversalCausal.obsFunctor.map (↾exposure : CovidActivity ⟶ Bool)
        (↾walkingIntervention) =
      ↾(fun _ ↦ false) := rfl

/-- Evaluating `covidUniversalCausal.evalFunctor.map (↾exposure)` on the point-mass distribution
at `walking` yields the point-mass distribution at `false`. -/
theorem covidUniversalCausal_eval_walking :
    covidUniversalCausal.evalFunctor.map (↾exposure : CovidActivity ⟶ Bool)
        (Finsupp.single walking (1 : ℝ)) =
      Finsupp.single false (1 : ℝ) := by
  change freeRealMeasureFunctor.map (↾exposure) (Finsupp.single walking (1 : ℝ)) = _
  simp
  rfl

/-- Evaluating `covidUniversalCausal.evalFunctor.map (↾exposure)` on the point-mass distribution
at `ballgame` yields the point-mass distribution at `true`. -/
theorem covidUniversalCausal_eval_ballgame :
    covidUniversalCausal.evalFunctor.map (↾exposure : CovidActivity ⟶ Bool)
        (Finsupp.single ballgame (1 : ℝ)) =
      Finsupp.single true (1 : ℝ) := by
  change freeRealMeasureFunctor.map (↾exposure) (Finsupp.single ballgame (1 : ℝ)) = _
  simp
  rfl

/-- Evaluating the `Under PUnit` morphism `covidExposureUnderHom` via `interventionEvalFunctor`
agrees with pushing forward along `exposure`. -/
theorem covidUniversalCausal_interventionEval_walking :
    covidUniversalCausal.interventionEvalFunctor.map covidExposureUnderHom
        (Finsupp.single walking (1 : ℝ)) =
      Finsupp.single false (1 : ℝ) := by
  change freeRealMeasureFunctor.map (↾exposure) (Finsupp.single walking (1 : ℝ)) = _
  simp
  rfl

end CovidInstantiation

section SimplicialInstantiation

open scoped Simplicial

/-- Simplicial universal causal framework with `CausalCat = SSet.{0}`, `nerveFunctor` construction
from `Cat.{0, 0}`, `SimplexCategory` face and degeneracy interventions (`SSet.stdSimplex`),
representable observation functor `coyoneda.obj (op K)`, and geometric-realization classifying-space
evaluation into `TopCat.{0}`. -/
noncomputable def simplicialTopUniversalCausal (K : SSet.{0}) : UniversalCausalFramework where
  CausalCat := SSet.{0}
  ConstructionCat := Cat.{0, 0}
  constructFunctor := nerveFunctor.{0, 0}
  InterventionCat := SimplexCategory
  interventionFunctor := SSet.stdSimplex.{0}
  ObsCat := Type 0
  obsFunctor := coyoneda.obj (op K)
  EvalCat := TopCat.{0}
  evalFunctor := SSet.toTop.{0}

/-- Simplicial universal causal framework with `nerveFunctor` construction and `k`-th integral
singular homology of the geometric realization as the evaluation functor into `ModuleCat.{0} ℤ`. -/
noncomputable def simplicialUniversalCausal (K : SSet.{0}) (k : ℕ) :
    UniversalCausalFramework where
  CausalCat := SSet.{0}
  ConstructionCat := Cat.{0, 0}
  constructFunctor := nerveFunctor.{0, 0}
  InterventionCat := SimplexCategory
  interventionFunctor := SSet.stdSimplex.{0}
  ObsCat := Type 0
  obsFunctor := coyoneda.obj (op K)
  EvalCat := ModuleCat.{0} ℤ
  evalFunctor := SSet.toTop.{0} ⋙
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ))

/-- In `simplicialUniversalCausal K k`, `constructFunctor` maps any small category `C` to its
nerve `nerve C`. -/
lemma simplicialUniversalCausal_construct_nerve (K : SSet.{0}) (k : ℕ) (C : Cat.{0, 0}) :
    (simplicialUniversalCausal K k).constructFunctor.obj C = nerve C := rfl

/-- In `simplicialUniversalCausal Δ[n] k`, the observation functor applied to a causal simplicial
set `X` identifies with `n`-simplices of `X` via `SSet.yonedaEquiv`. -/
def simplicialUniversalCausal_obsEquiv (n k : ℕ) (X : SSet.{0}) :
    (simplicialUniversalCausal Δ[n] k).obsFunctor.obj X ≃ X _⦋n⦌ :=
  SSet.yonedaEquiv

/-- In `simplicialUniversalCausal K k`, a coface map `SimplexCategory.δ i` acts via
`SSet.stdSimplex.δ i` on `CausalCat`. -/
@[simp] lemma simplicialUniversalCausal_δ (K : SSet.{0}) (k : ℕ) {n : ℕ} (i : Fin (n + 2)) :
    (simplicialUniversalCausal K k).interventionFunctor.map (SimplexCategory.δ i) =
      SSet.stdSimplex.δ i := rfl

/-- In `simplicialUniversalCausal K k`, a codegeneracy map `SimplexCategory.σ i` acts via
`SSet.stdSimplex.σ i` on `CausalCat`. -/
@[simp] lemma simplicialUniversalCausal_σ (K : SSet.{0}) (k : ℕ) {n : ℕ} (i : Fin (n + 1)) :
    (simplicialUniversalCausal K k).interventionFunctor.map (SimplexCategory.σ i) =
      SSet.stdSimplex.σ i := rfl

/-- The positive-degree integral singular homology evaluation of the `0`-simplex intervention
`⦋0⦌` in `simplicialUniversalCausal K k` vanishes (`k ≠ 0`). -/
theorem simplicialUniversalCausal_isZero_eval_zero (K : SSet.{0}) {k : ℕ} (hk : k ≠ 0) :
    IsZero ((simplicialUniversalCausal K k).interventionEffect ⦋0⦌) := by
  change IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
    (ModuleCat.of ℤ ℤ)).obj (SSet.toTop.{0}.obj Δ[0]))
  have hsub : Subsingleton (SSet.toTop.{0}.obj Δ[0]) := by
    have h0 : Subsingleton (SimplexCategory.toTop.obj ⦋0⦌) :=
      ⟨fun ⟨x⟩ ⟨y⟩ ↦ congrArg ULift.up (Subsingleton.elim x y)⟩
    exact (TopCat.homeoOfIso (SSet.toTopSimplex.app ⦋0⦌)).toEquiv.subsingleton
  exact AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat.{0} ℤ) k (ModuleCat.of ℤ ℤ) (SSet.toTop.{0}.obj Δ[0]) hk

end SimplicialInstantiation

/-! ### 2. Causal Horns and 3-Simplex Horn Filling -/

section CausalHorns

open scoped Simplicial

universe u v

/-- A causal `n`-horn at vertex `i` in a causal category `C` is a simplicial map from the horn
`Λ[n, i]` into the nerve `nerve C`. -/
abbrev CausalHorn (C : Type u) [Category.{v} C] (n : ℕ) (i : Fin (n + 1)) : Type (max u v) :=
  (Λ[n, i] : SSet.{max u v}) ⟶ nerve C

/-- Definitional unfolding of `CausalHorn`. -/
lemma causalHorn_def (C : Type u) [Category.{v} C] (n : ℕ) (i : Fin (n + 1)) :
    CausalHorn C n i = ((Λ[n, i] : SSet.{max u v}) ⟶ nerve C) := rfl

section ThreeSimplexFiller

variable {C : Type u} [Category.{v} C]
variable {x₀ x₁ x₂ x₃ : C}

private lemma δ_comp_yonedaEquiv_symm_nerve {n : ℕ} (i : Fin (n + 2))
    (x : ComposableArrows C (n + 1)) :
    SSet.stdSimplex.δ i ≫ (SSet.yonedaEquiv (X := nerve C) (n := ⦋n + 1⦌)).symm x =
      (SSet.yonedaEquiv (X := nerve C) (n := ⦋n⦌)).symm ((nerve C).δ i x) :=
  SSet.stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve C) x i

/-- Coherence of the missing `(0, 1, 3)` 2-simplex face deduced from `(0, 1, 2)`, `(1, 2, 3)`, and
`(0, 2, 3)`. -/
theorem threeSimplex_missingFace_comp (f₀₁ : x₀ ⟶ x₁) (f₁₂ : x₁ ⟶ x₂) (f₂₃ : x₂ ⟶ x₃)
    (f₀₂ : x₀ ⟶ x₂) (f₀₃ : x₀ ⟶ x₃) (f₁₃ : x₁ ⟶ x₃)
    (h₀₂ : f₀₁ ≫ f₁₂ = f₀₂) (h₀₃ : f₀₂ ≫ f₂₃ = f₀₃) (h₁₃ : f₁₂ ≫ f₂₃ = f₁₃) :
    f₀₁ ≫ f₁₃ = f₀₃ := by
  rw [← h₁₃, ← Category.assoc, h₀₂, h₀₃]

/-- The reconstructed missing `(0, 1, 3)` 2-simplex face `Δ[2] ⟶ nerve C` opposite vertex `2`. -/
def threeSimplexMissingFace (f₀₁ : x₀ ⟶ x₁) (f₁₃ : x₁ ⟶ x₃) :
    (Δ[2] : SSet.{max u v}) ⟶ nerve C :=
  (SSet.yonedaEquiv (X := nerve C) (n := ⦋2⦌)).symm (ComposableArrows.mk₂ f₀₁ f₁₃)

/-- Definitional unfolding of `threeSimplexMissingFace`. -/
lemma threeSimplexMissingFace_def (f₀₁ : x₀ ⟶ x₁) (f₁₃ : x₁ ⟶ x₃) :
    threeSimplexMissingFace f₀₁ f₁₃ =
      (SSet.yonedaEquiv (X := nerve C) (n := ⦋2⦌)).symm (ComposableArrows.mk₂ f₀₁ f₁₃) := rfl

/-- The `1`-st face (diagonal `(0, 3)` edge) of `threeSimplexMissingFace` equals `f₀₃`. -/
theorem threeSimplexMissingFace_δ₁ (f₀₁ : x₀ ⟶ x₁) (f₁₂ : x₁ ⟶ x₂) (f₂₃ : x₂ ⟶ x₃)
    (f₀₂ : x₀ ⟶ x₂) (f₀₃ : x₀ ⟶ x₃) (f₁₃ : x₁ ⟶ x₃)
    (h₀₂ : f₀₁ ≫ f₁₂ = f₀₂) (h₀₃ : f₀₂ ≫ f₂₃ = f₀₃) (h₁₃ : f₁₂ ≫ f₂₃ = f₁₃) :
    SSet.stdSimplex.δ 1 ≫ threeSimplexMissingFace f₀₁ f₁₃ =
      (SSet.yonedaEquiv (X := nerve C) (n := ⦋1⦌)).symm (ComposableArrows.mk₁ f₀₃) := by
  rw [threeSimplexMissingFace_def, δ_comp_yonedaEquiv_symm_nerve,
    nerve.δ₁_mk₂_eq, threeSimplex_missingFace_comp f₀₁ f₁₂ f₂₃ f₀₂ f₀₃ f₁₃ h₀₂ h₀₃ h₁₃]

/-- The causal inner horn `Λ[3, 2] ⟶ nerve C` assembled from the three observed 2-simplices
`f₁₂₃ = (f₁₂, f₂₃)`, `f₀₂₃ = (f₀₂, f₂₃)`, and `f₀₁₂ = (f₀₁, f₁₂)`. -/
noncomputable def threeSimplexCausalHorn (f₀₁ : x₀ ⟶ x₁) (f₁₂ : x₁ ⟶ x₂) (f₂₃ : x₂ ⟶ x₃)
    (f₀₂ : x₀ ⟶ x₂) (h₀₂ : f₀₁ ≫ f₁₂ = f₀₂) : CausalHorn C 3 2 :=
  SSet.horn₃₂.desc
    ((SSet.yonedaEquiv (X := nerve C) (n := ⦋2⦌)).symm (ComposableArrows.mk₂ f₁₂ f₂₃))
    ((SSet.yonedaEquiv (X := nerve C) (n := ⦋2⦌)).symm (ComposableArrows.mk₂ f₀₂ f₂₃))
    ((SSet.yonedaEquiv (X := nerve C) (n := ⦋2⦌)).symm (ComposableArrows.mk₂ f₀₁ f₁₂))
    (by
      rw [δ_comp_yonedaEquiv_symm_nerve, δ_comp_yonedaEquiv_symm_nerve,
        nerve.δ₂_mk₂_eq, nerve.δ₁_mk₂_eq, h₀₂])
    (by
      rw [δ_comp_yonedaEquiv_symm_nerve, δ_comp_yonedaEquiv_symm_nerve,
        nerve.δ₂_mk₂_eq, nerve.δ₀_mk₂_eq])
    (by
      rw [δ_comp_yonedaEquiv_symm_nerve, δ_comp_yonedaEquiv_symm_nerve,
        nerve.δ₀_mk₂_eq, nerve.δ₀_mk₂_eq])

/-- The canonical 3-simplex filler `Δ[3] ⟶ nerve C` extending `threeSimplexCausalHorn`. -/
def threeSimplexCausalFiller (f₀₁ : x₀ ⟶ x₁) (f₁₂ : x₁ ⟶ x₂) (f₂₃ : x₂ ⟶ x₃) :
    (Δ[3] : SSet.{max u v}) ⟶ nerve C :=
  (SSet.yonedaEquiv (X := nerve C) (n := ⦋3⦌)).symm (ComposableArrows.mk₃ f₀₁ f₁₂ f₂₃)

/-- Definitional unfolding of `threeSimplexCausalFiller`. -/
lemma threeSimplexCausalFiller_def (f₀₁ : x₀ ⟶ x₁) (f₁₂ : x₁ ⟶ x₂) (f₂₃ : x₂ ⟶ x₃) :
    threeSimplexCausalFiller f₀₁ f₁₂ f₂₃ =
      (SSet.yonedaEquiv (X := nerve C) (n := ⦋3⦌)).symm
        (ComposableArrows.mk₃ f₀₁ f₁₂ f₂₃) := rfl

private lemma nerve_δ₀_mk₃ (f₀₁ : x₀ ⟶ x₁) (f₁₂ : x₁ ⟶ x₂) (f₂₃ : x₂ ⟶ x₃) :
    (nerve C).δ 0 (ComposableArrows.mk₃ f₀₁ f₁₂ f₂₃) = ComposableArrows.mk₂ f₁₂ f₂₃ :=
  rfl

private lemma nerve_δ₁_mk₃ (f₀₁ : x₀ ⟶ x₁) (f₁₂ : x₁ ⟶ x₂) (f₂₃ : x₂ ⟶ x₃) :
    (nerve C).δ 1 (ComposableArrows.mk₃ f₀₁ f₁₂ f₂₃) =
      ComposableArrows.mk₂ (f₀₁ ≫ f₁₂) f₂₃ :=
  ComposableArrows.ext₂_of_arrow rfl rfl

private lemma nerve_δ₂_mk₃ (f₀₁ : x₀ ⟶ x₁) (f₁₂ : x₁ ⟶ x₂) (f₂₃ : x₂ ⟶ x₃) :
    (nerve C).δ 2 (ComposableArrows.mk₃ f₀₁ f₁₂ f₂₃) =
      ComposableArrows.mk₂ f₀₁ (f₁₂ ≫ f₂₃) :=
  ComposableArrows.ext₂_of_arrow rfl rfl

private lemma nerve_δ₃_mk₃ (f₀₁ : x₀ ⟶ x₁) (f₁₂ : x₁ ⟶ x₂) (f₂₃ : x₂ ⟶ x₃) :
    (nerve C).δ 3 (ComposableArrows.mk₃ f₀₁ f₁₂ f₂₃) = ComposableArrows.mk₂ f₀₁ f₁₂ :=
  ComposableArrows.ext₂_of_arrow rfl rfl

/-- Face `2` of `threeSimplexCausalFiller` equals the missing 2-simplex `threeSimplexMissingFace`.
-/
theorem δ₂_threeSimplexCausalFiller (f₀₁ : x₀ ⟶ x₁) (f₁₂ : x₁ ⟶ x₂) (f₂₃ : x₂ ⟶ x₃)
    (f₁₃ : x₁ ⟶ x₃) (h₁₃ : f₁₂ ≫ f₂₃ = f₁₃) :
    SSet.stdSimplex.δ 2 ≫ threeSimplexCausalFiller f₀₁ f₁₂ f₂₃ =
      threeSimplexMissingFace f₀₁ f₁₃ := by
  rw [threeSimplexCausalFiller_def, δ_comp_yonedaEquiv_symm_nerve,
    nerve_δ₂_mk₃, h₁₃, threeSimplexMissingFace_def]

/-- Restricting `threeSimplexCausalFiller` to `Λ[3, 2]` recovers `threeSimplexCausalHorn`. -/
theorem horn_ι_comp_threeSimplexCausalFiller (f₀₁ : x₀ ⟶ x₁) (f₁₂ : x₁ ⟶ x₂) (f₂₃ : x₂ ⟶ x₃)
    (f₀₂ : x₀ ⟶ x₂) (h₀₂ : f₀₁ ≫ f₁₂ = f₀₂) :
    Λ[3, 2].ι ≫ threeSimplexCausalFiller f₀₁ f₁₂ f₂₃ =
      threeSimplexCausalHorn f₀₁ f₁₂ f₂₃ f₀₂ h₀₂ := by
  refine SSet.horn.hom_ext' fun j hj ↦ ?_
  fin_cases j
  · change SSet.horn₃₂.ι₀ ≫ Λ[3, 2].ι ≫ threeSimplexCausalFiller f₀₁ f₁₂ f₂₃ =
      SSet.horn₃₂.ι₀ ≫ threeSimplexCausalHorn f₀₁ f₁₂ f₂₃ f₀₂ h₀₂
    rw [threeSimplexCausalHorn, SSet.horn₃₂.ι₀_desc, ← Category.assoc,
      SSet.horn.ι_ι, threeSimplexCausalFiller_def, δ_comp_yonedaEquiv_symm_nerve,
      nerve_δ₀_mk₃]
  · change SSet.horn₃₂.ι₁ ≫ Λ[3, 2].ι ≫ threeSimplexCausalFiller f₀₁ f₁₂ f₂₃ =
      SSet.horn₃₂.ι₁ ≫ threeSimplexCausalHorn f₀₁ f₁₂ f₂₃ f₀₂ h₀₂
    rw [threeSimplexCausalHorn, SSet.horn₃₂.ι₁_desc, ← Category.assoc,
      SSet.horn.ι_ι, threeSimplexCausalFiller_def, δ_comp_yonedaEquiv_symm_nerve,
      nerve_δ₁_mk₃, h₀₂]
  · exact absurd rfl hj
  · change SSet.horn₃₂.ι₃ ≫ Λ[3, 2].ι ≫ threeSimplexCausalFiller f₀₁ f₁₂ f₂₃ =
      SSet.horn₃₂.ι₃ ≫ threeSimplexCausalHorn f₀₁ f₁₂ f₂₃ f₀₂ h₀₂
    rw [threeSimplexCausalHorn, SSet.horn₃₂.ι₃_desc, ← Category.assoc,
      SSet.horn.ι_ι, threeSimplexCausalFiller_def, δ_comp_yonedaEquiv_symm_nerve,
      nerve_δ₃_mk₃]

/-- Existence and uniqueness of the 3-simplex filler extending `threeSimplexCausalHorn` (and
restricting on face `2` to `threeSimplexMissingFace`). -/
theorem existsUnique_threeSimplexCausalFiller (f₀₁ : x₀ ⟶ x₁) (f₁₂ : x₁ ⟶ x₂) (f₂₃ : x₂ ⟶ x₃)
    (f₀₂ : x₀ ⟶ x₂) (f₁₃ : x₁ ⟶ x₃) (h₀₂ : f₀₁ ≫ f₁₂ = f₀₂) (h₁₃ : f₁₂ ≫ f₂₃ = f₁₃) :
    ∃! σ : (Δ[3] : SSet.{max u v}) ⟶ nerve C,
      Λ[3, 2].ι ≫ σ = threeSimplexCausalHorn f₀₁ f₁₂ f₂₃ f₀₂ h₀₂ ∧
        SSet.stdSimplex.δ 2 ≫ σ = threeSimplexMissingFace f₀₁ f₁₃ := by
  refine ⟨threeSimplexCausalFiller f₀₁ f₁₂ f₂₃,
    ⟨horn_ι_comp_threeSimplexCausalFiller f₀₁ f₁₂ f₂₃ f₀₂ h₀₂,
      δ₂_threeSimplexCausalFiller f₀₁ f₁₂ f₂₃ f₁₃ h₁₃⟩, ?_⟩
  rintro τ ⟨hτ, -⟩
  apply SSet.yonedaEquiv.injective
  apply (Nerve.strictSegal C).spineInjective
  ext i
  dsimp only [SSet.StrictSegal.spineEquiv, Equiv.coe_fn_mk, SSet.spine_arrow]
  rw [SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_naturality]
  have hfac : ∀ (i : Fin 3) (k : Fin 2) (j : Fin 4) (hj : j ≠ 2),
      SimplexCategory.mkOfSucc i = SimplexCategory.mkOfSucc k ≫ SimplexCategory.δ j →
      SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.mkOfSucc i) ≫ τ) =
        SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.mkOfSucc i) ≫
          threeSimplexCausalFiller f₀₁ f₁₂ f₂₃) := by
    intro i k j hj hjk
    congr 1
    have hmap : SSet.stdSimplex.map (SimplexCategory.mkOfSucc i) =
        SSet.stdSimplex.map (SimplexCategory.mkOfSucc k) ≫ SSet.horn.ι 2 j hj ≫ Λ[3, 2].ι := by
      rw [SSet.horn.ι_ι]
      change SSet.stdSimplex.map _ = SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _
      rw [← SSet.stdSimplex.map_comp, hjk]
    rw [hmap]
    simp only [Category.assoc, hτ, ← horn_ι_comp_threeSimplexCausalFiller f₀₁ f₁₂ f₂₃ f₀₂ h₀₂]
  fin_cases i
  · exact hfac 0 0 3 (by decide) (by ext a; fin_cases a <;> rfl)
  · exact hfac 1 0 0 (by decide) (by ext a; fin_cases a <;> rfl)
  · exact hfac 2 1 0 (by decide) (by ext a; fin_cases a <;> rfl)

end ThreeSimplexFiller

/-- Every inner causal horn `Λ[n, i] ⟶ nerve C` (`0 < i < Fin.last n`) in a small category `C`
admits a unique `n`-simplex filler `Δ[n] ⟶ nerve C`. -/
theorem nerve_existsUnique_innerHorn (C : Type u) [SmallCategory C] {n : ℕ} (i : Fin (n + 1))
    (h0 : 0 < i) (hl : i < Fin.last n) (σ₀ : CausalHorn C n i) :
    ∃! σ : (Δ[n] : SSet.{u}) ⟶ nerve C, Λ[n, i].ι ≫ σ = σ₀ :=
  (SSet.isStrictSegal_iff_existsUnique_innerHorn (nerve C)).mp inferInstance i h0 hl σ₀

/-- Non-degenerate 4-object causal poset witness (`Fin 4`) realizing `threeSimplexCausalHorn` and
its unique 3-simplex filler recovering the missing `(0, 1, 3)` face. -/
theorem threeSimplex_finFour_causalFiller_witness :
    let f₀₁ : (0 : Fin 4) ⟶ 1 := homOfLE (by decide)
    let f₁₂ : (1 : Fin 4) ⟶ 2 := homOfLE (by decide)
    let f₂₃ : (2 : Fin 4) ⟶ 3 := homOfLE (by decide)
    let f₀₂ : (0 : Fin 4) ⟶ 2 := homOfLE (by decide)
    let f₁₃ : (1 : Fin 4) ⟶ 3 := homOfLE (by decide)
    ∃! σ : Δ[3] ⟶ nerve (Fin 4),
      Λ[3, 2].ι ≫ σ = threeSimplexCausalHorn f₀₁ f₁₂ f₂₃ f₀₂ rfl ∧
        SSet.stdSimplex.δ 2 ≫ σ = threeSimplexMissingFace f₀₁ f₁₃ :=
  existsUnique_threeSimplexCausalFiller _ _ _ _ _ rfl rfl

/-- In `simplicialUniversalCausal Λ[n, i] k`, the observation functor evaluated on `nerve C` is
the type of causal `n`-horns `CausalHorn C n i`. -/
theorem simplicialUniversalCausal_obsObj_nerve (C : Type 0) [SmallCategory C] (n k : ℕ)
    (i : Fin (n + 1)) :
    (simplicialUniversalCausal Λ[n, i] k).obsFunctor.obj (nerve C) = CausalHorn C n i :=
  rfl

end CausalHorns

/-! ### 3. Separoids and Strong Separoids -/

section Separoids

/-- A separoid is a join semi-lattice `(S, ≤, ⊔)` equipped with a ternary conditional independence
relation `ci` satisfying Dawid's axioms `P1`–`P5`. -/
class IsSeparoid (S : Type*) [SemilatticeSup S] (ci : S → S → S → Prop) : Prop where
  /-- `P1`: `x` is independent of `y` given `x`. -/
  p1 : ∀ x y : S, ci x y x
  /-- `P2`: symmetry in the first two arguments. -/
  p2 : ∀ ⦃x y z : S⦄, ci x y z → ci y x z
  /-- `P3`: right decomposition under `w ≤ y`. -/
  p3 : ∀ ⦃x y z w : S⦄, ci x y z → w ≤ y → ci x w z
  /-- `P4`: join-absorption into the conditioning slot for `w ≤ y`. -/
  p4 : ∀ ⦃x y z w : S⦄, ci x y z → w ≤ y → ci x y (z ⊔ w)
  /-- `P5`: contraction along the join `y ⊔ w`. -/
  p5 : ∀ ⦃x y z w : S⦄, ci x y z → ci x w (y ⊔ z) → ci x (y ⊔ w) z

/-- A strong separoid is a lattice `(S, ≤, ⊔, ⊓)` with a separoid relation satisfying `P6`
(intersection over bounded-below conditioning elements). -/
class IsStrongSeparoid (S : Type*) [Lattice S] (ci : S → S → S → Prop) : Prop extends
    IsSeparoid S ci where
  /-- `P6`: intersection in the conditioning slot when `z ≤ y` and `w ≤ y`. -/
  p6 : ∀ ⦃x y z w : S⦄, z ≤ y → w ≤ y → ci x y z → ci x y w → ci x y (z ⊓ w)

namespace IsSeparoid

/-- Left decomposition (`w ≤ x`) derived from `P2` and `P3`. -/
theorem mono_left {S : Type*} [SemilatticeSup S] {ci : S → S → S → Prop} [IsSeparoid S ci]
    ⦃x y z w : S⦄ (h : ci x y z) (hw : w ≤ x) : ci w y z :=
  p2 (p3 (p2 h) hw)

/-- Right decomposition (`w ≤ y`), restating `P3`. -/
theorem mono_right {S : Type*} [SemilatticeSup S] {ci : S → S → S → Prop} [IsSeparoid S ci]
    ⦃x y z w : S⦄ (h : ci x y z) (hw : w ≤ y) : ci x w z :=
  p3 h hw

/-- Functorial transport along morphisms in the preorder category `Preorder.smallCategory S`. -/
theorem of_hom_le {S : Type*} [SemilatticeSup S] {ci : S → S → S → Prop} [IsSeparoid S ci]
    {x x' y y' z : S} (fx : x' ⟶ x) (fy : y' ⟶ y) (h : ci x y z) : ci x' y' z :=
  mono_left (mono_right h (leOfHom fy)) (leOfHom fx)

/-- Triviality of the bottom element `⊥` in a bounded-below separoid: `ci x ⊥ z` holds for all
`x` and `z`. -/
theorem trivial_bot {S : Type*} [SemilatticeSup S] [OrderBot S] {ci : S → S → S → Prop}
    [IsSeparoid S ci] (x z : S) : ci x ⊥ z := by
  have h1 : ci ⊥ (x ⊔ z) ⊥ := p1 ⊥ (x ⊔ z)
  have h2 : ci ⊥ (x ⊔ z) (⊥ ⊔ z) := p4 h1 le_sup_right
  rw [bot_sup_eq] at h2
  exact p2 (p3 h2 le_sup_left)

end IsSeparoid

/-- Every `ProbabilityTheory.IsSemiGraphoid` on `Set V` satisfying `P1` (`∀ A B, I A B A`) is a
separoid on `Set V`. -/
theorem IsSeparoid.of_isSemiGraphoid {V : Type*} {I : Set V → Set V → Set V → Prop}
    (hI : ProbabilityTheory.IsSemiGraphoid I) (hP1 : ∀ A B, I A B A) :
    IsSeparoid (Set V) I where
  p1 := hP1
  p2 _ _ _ h := hI.symm h
  p3 _ _ _ _ h hw := hI.mono_right hw h
  p4 x y z w h hw := by
    have hwu : I x (y \ w) (z ∪ w) := hI.weak_union (by rwa [Set.sdiff_union_of_subset hw])
    have hp1 : I x w (y ∪ z) := hI.symm (hI.mono_left (hw.trans Set.subset_union_left) (hP1 _ _))
    have heq : y ∪ z = (y \ w) ∪ (z ∪ w) := by
      ext a
      simp only [Set.mem_union, Set.mem_sdiff]
      tauto
    rw [heq] at hp1
    have hc := hI.contraction hwu hp1
    rwa [Set.sdiff_union_of_subset hw] at hc
  p5 _ _ _ _ h₁ h₂ := hI.contraction h₁ h₂

/-- Every `ProbabilityTheory.IsGraphoid` on `Set V` satisfying `P1` (`∀ A B, I A B A`) is a
strong separoid on `Set V`. -/
theorem IsStrongSeparoid.of_isGraphoid {V : Type*} {I : Set V → Set V → Set V → Prop}
    (hI : ProbabilityTheory.IsGraphoid I) (hP1 : ∀ A B, I A B A) :
    IsStrongSeparoid (Set V) I := by
  have hsep : IsSeparoid (Set V) I := IsSeparoid.of_isSemiGraphoid hI.isSemiGraphoid hP1
  refine { toIsSeparoid := hsep, p6 := ?_ }
  intro x y z w hz hw hxz hxw
  let c : Set V := z ∩ w
  let z' : Set V := z \ w
  let w' : Set V := w \ z
  let u : Set V := y \ (z ∪ w)
  have hcz : c ∪ z' = z := Set.inter_union_sdiff z w
  have hcw : c ∪ w' = w := by
    change z ∩ w ∪ (w \ z) = w
    rw [Set.inter_comm z w]
    exact Set.inter_union_sdiff w z
  have h1' : I x w' (c ∪ z') := by
    rw [hcz]
    exact hI.isSemiGraphoid.mono_right (Set.sdiff_subset.trans hw) hxz
  have h2' : I x z' (c ∪ w') := by
    rw [hcw]
    exact hI.isSemiGraphoid.mono_right (Set.sdiff_subset.trans hz) hxw
  have hdisj : Disjoint z' w' := Set.disjoint_left.mpr fun _ ha hb ↦ hb.2 ha.1
  have hzw' : I x (z' ∪ w') c := hI.intersection hdisj h2' h1'
  have huw : u ∪ w' ⊆ y := Set.union_subset Set.sdiff_subset (Set.sdiff_subset.trans hw)
  have hu0 : I x u (z ∪ w') := hI.isSemiGraphoid.weak_union (hI.isSemiGraphoid.mono_right huw hxz)
  have hzw_eq : z ∪ w' = (z' ∪ w') ∪ c := by
    ext a
    simp only [z', w', c, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  rw [hzw_eq] at hu0
  have hyc : I x (y \ c) c := by
    have heq : (z' ∪ w') ∪ u = y \ c := by
      ext a
      simp only [z', w', u, c, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
      tauto
    rw [← heq]
    exact hI.isSemiGraphoid.contraction hzw' hu0
  have hc_sub : c ⊆ y := Set.inter_subset_left.trans hz
  have hxc : I x c ((y \ c) ∪ c) := by
    rw [Set.sdiff_union_of_subset hc_sub]
    exact hI.isSemiGraphoid.symm (hI.isSemiGraphoid.mono_left hc_sub (hP1 y x))
  have hres := hI.isSemiGraphoid.contraction hyc hxc
  rwa [Set.sdiff_union_of_subset hc_sub] at hres

/-- Undirected graph separation `SimpleGraph.SetSeparates` forms a strong separoid on `Set V`. -/
instance instIsStrongSeparoidSeparates {V : Type*} (G : SimpleGraph V) :
    IsStrongSeparoid (Set V) G.SetSeparates :=
  IsStrongSeparoid.of_isGraphoid G.isGraphoid_separates
    (fun _ _ _ hx _ _ p ↦ ⟨_, p.start_mem_support, hx⟩)

/-- Directed $d$-separation `Digraph.IsDSeparated` on any digraph `D` forms a
`ProbabilityTheory.IsSemiGraphoid`. -/
theorem isSemiGraphoid_isDSeparated {V : Type*} (D : Digraph V) :
    ProbabilityTheory.IsSemiGraphoid D.IsDSeparated :=
  ⟨fun _ _ ⟨_, _, _, hy, _, _⟩ ↦ hy,
    fun _ _ _ h ↦ Digraph.IsDSeparated.symm h,
    fun _ _ _ _ h ↦ Digraph.IsDSeparated.mono_right h Set.subset_union_left,
    fun _ _ _ _ h ↦ Digraph.IsDSeparated.weak_union h,
    fun _ _ _ _ h1 h2 ↦ Digraph.IsDSeparated.contraction h1 (by rwa [Set.union_comm])⟩

/-- Directed $d$-separation `Digraph.IsDSeparated` on any digraph `D` forms a separoid on `Set V`.
-/
instance instIsSeparoidIsDSeparated {V : Type*} (D : Digraph V) :
    IsSeparoid (Set V) D.IsDSeparated :=
  IsSeparoid.of_isSemiGraphoid (isSemiGraphoid_isDSeparated D) fun _ _ ⟨_, hx, _, _, _, hw⟩ ↦
    hw.start_notMem hx

/-- Axiom `P6` (`IsStrongSeparoid`) is strictly stronger than `P1`–`P5` (`IsSeparoid`): the
deterministic-copy conditional independence relation `C.Nonempty ∨ A = ∅ ∨ B = ∅` on
`Set (Fin 3)` satisfies `IsSeparoid` while violating `P6`. -/
theorem exists_isSeparoid_not_isStrongSeparoid :
    ∃ ci : Set (Fin 3) → Set (Fin 3) → Set (Fin 3) → Prop,
      IsSeparoid (Set (Fin 3)) ci ∧ ¬ IsStrongSeparoid (Set (Fin 3)) ci := by
  let ci : Set (Fin 3) → Set (Fin 3) → Set (Fin 3) → Prop :=
    fun A B C ↦ C.Nonempty ∨ A = ∅ ∨ B = ∅
  refine ⟨ci, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x _
    rcases Set.eq_empty_or_nonempty x with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
  · rintro x y z (h | h | h)
    exacts [Or.inl h, Or.inr (Or.inr h), Or.inr (Or.inl h)]
  · rintro x y z w (h | h | rfl) hw
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Set.subset_empty_iff.mp hw))
  · rintro x y z w (h | h | h) _
    · exact Or.inl (h.mono Set.subset_union_left)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro x y z w (h1 | h1 | rfl) h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · rcases h2 with h2 | h2 | rfl
      · rw [Set.empty_union] at h2
        exact Or.inl h2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Set.empty_union _))
  · intro hstrong
    have hp6 := hstrong.p6 (x := ({0} : Set (Fin 3))) (y := {1, 2}) (z := {1}) (w := {2})
      (by simp) (by simp) (Or.inl ⟨1, rfl⟩) (Or.inl ⟨2, rfl⟩)
    have hinter : ({1} : Set (Fin 3)) ⊓ {2} = ∅ := by
      ext a
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨rfl, h12⟩
      exact absurd h12 (by decide)
    rw [hinter] at hp6
    rcases hp6 with ⟨a, ha⟩ | h0 | h12
    · exact ha
    · exact Set.singleton_ne_empty 0 h0
    · exact absurd (congrArg ((1 : Fin 3) ∈ ·) h12) (by simp)

end Separoids

/-! ### 4. Integer-Valued Multisets (Imsets) and 3-Variable Equivalence Classes -/

section Imsets

/-- An integer-valued multiset (imset) on a vertex type `V` is a map `Finset V → ℤ`. -/
abbrev Imset (V : Type*) : Type _ := Finset V → ℤ

/-- Definitional unfolding of `Imset`. -/
lemma imset_def (V : Type*) : Imset V = (Finset V → ℤ) := rfl

/-- Indicator imset `δ_A` assigning `1` to `A` and `0` to all other subsets of `V`. -/
def deltaImset {V : Type*} [DecidableEq V] (A : Finset V) : Imset V :=
  fun B ↦ if B = A then 1 else 0

/-- Definitional unfolding of `deltaImset`. -/
lemma deltaImset_def {V : Type*} [DecidableEq V] (A : Finset V) :
    deltaImset A = fun B ↦ if B = A then 1 else 0 := rfl

/-- Pointwise evaluation of `deltaImset`. -/
@[simp, grind =] lemma deltaImset_apply {V : Type*} [DecidableEq V] (A B : Finset V) :
    deltaImset A B = if B = A then 1 else 0 := rfl

/-- Evaluation of `deltaImset A` at `A` equals `1`. -/
lemma deltaImset_self {V : Type*} [DecidableEq V] (A : Finset V) :
    deltaImset A A = 1 := by simp

/-- The sum of `deltaImset A` over all subsets `B : Finset V` equals `1`. -/
theorem sum_deltaImset {V : Type*} [Fintype V] [DecidableEq V] (A : Finset V) :
    ∑ B : Finset V, deltaImset A B = 1 := by
  simp [deltaImset_apply]

/-- Combinatorial imset expansion: every imset `u` equals `∑ A, u A • δ_A`. -/
theorem imset_eq_sum_deltaImset {V : Type*} [Fintype V] [DecidableEq V] (u : Imset V) :
    u = ∑ A : Finset V, u A • deltaImset A := by
  ext B
  simp [deltaImset_apply]

/-- Elementary imset `u_{a, b | A} = δ_{a, b, A} - δ_{a, A} - δ_{b, A} + δ_A`. -/
def elemImset {V : Type*} [DecidableEq V] (a b : V) (A : Finset V) : Imset V :=
  deltaImset ({a, b} ∪ A) - deltaImset ({a} ∪ A) - deltaImset ({b} ∪ A) + deltaImset A

/-- Definitional unfolding of `elemImset`. -/
lemma elemImset_def {V : Type*} [DecidableEq V] (a b : V) (A : Finset V) :
    elemImset a b A =
      deltaImset ({a, b} ∪ A) - deltaImset ({a} ∪ A) - deltaImset ({b} ∪ A) + deltaImset A := rfl

/-- Every elementary imset has zero total mass over all subsets of `V`. -/
theorem sum_elemImset_eq_zero {V : Type*} [Fintype V] [DecidableEq V] (a b : V) (A : Finset V) :
    ∑ B : Finset V, elemImset a b A B = 0 := by
  simp only [elemImset_def, Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, sum_deltaImset]
  ring

/-- A rational-valued structural imset on a vertex type `V` is a map `Finset V → ℚ`. -/
abbrev StructuralImset (V : Type*) : Type _ := Finset V → ℚ

/-- Canonical embedding of an integer-valued imset into rational-valued structural imsets. -/
def Imset.toStructuralImset {V : Type*} (u : Imset V) : StructuralImset V :=
  fun A ↦ (u A : ℚ)

/-- Pointwise evaluation of `Imset.toStructuralImset`. -/
@[simp, grind =] lemma Imset.toStructuralImset_apply {V : Type*} (u : Imset V) (A : Finset V) :
    u.toStructuralImset A = (u A : ℚ) := rfl

/-- Finite parent set `Pa(i)` of vertex `i` in a digraph `D`. -/
def parentsFinset {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (i : V) :
    Finset V :=
  Finset.univ.filter (fun p ↦ D.Adj p i)

/-- Membership characterization for `parentsFinset`. -/
@[simp, grind =] lemma mem_parentsFinset_iff {V : Type*} [Fintype V] (D : Digraph V)
    [DecidableRel D.Adj] (i p : V) :
    p ∈ parentsFinset D i ↔ D.Adj p i := by
  simp [parentsFinset]

/-- Standard imset `u_G = δ_V - δ_∅ + ∑ i, (δ_{Pa(i)} - δ_{i ∪ Pa(i)})` of a digraph `D`. -/
def dagStandardImset {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] : Imset V :=
  deltaImset Finset.univ - deltaImset ∅ +
    ∑ i : V, (deltaImset (parentsFinset D i) - deltaImset (insert i (parentsFinset D i)))

/-- Definitional unfolding of `dagStandardImset`. -/
lemma dagStandardImset_def {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] :
    dagStandardImset D =
      deltaImset Finset.univ - deltaImset ∅ +
        ∑ i : V, (deltaImset (parentsFinset D i) - deltaImset (insert i (parentsFinset D i))) :=
  rfl

/-- Total mass conservation: the sum of `dagStandardImset D A` over all subsets `A : Finset V` is
always `0`. -/
theorem sum_dagStandardImset_eq_zero {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] :
    ∑ A : Finset V, dagStandardImset D A = 0 := by
  simp only [dagStandardImset_def, Pi.add_apply, Pi.sub_apply, Finset.sum_apply,
    Finset.sum_add_distrib]
  rw [Finset.sum_sub_distrib, sum_deltaImset, sum_deltaImset, sub_self, zero_add,
    Finset.sum_comm]
  simp [Finset.sum_sub_distrib]

section ThreeVariableDags

private lemma isAcyclic_of_rank_lt {V : Type*} {D : Digraph V} (r : V → ℕ)
    (hr : ∀ {u v : V}, D.Adj u v → r u < r v) : D.IsAcyclic := by
  have hlt : ∀ {u v : V}, Relation.TransGen D.Adj u v → r u < r v := by
    intro u v h
    induction h with
    | single h1 => exact hr h1
    | tail _ h2 ih => exact ih.trans (hr h2)
  exact fun v hv ↦ Nat.lt_irrefl (r v) (hlt hv)

/-- The 3-variable chain DAG `0 → 1 → 2` (`a → b → c`). -/
def chainThreeDigraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)

/-- Adjacency characterization for `chainThreeDigraph`. -/
@[simp, grind =] theorem chainThreeDigraph_adj (u v : Fin 3) :
    chainThreeDigraph.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) := .rfl

/-- Decidable adjacency instance for `chainThreeDigraph`. -/
instance instDecidableRelChainThreeDigraph : DecidableRel chainThreeDigraph.Adj :=
  fun u v ↦ decidable_of_iff ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)) (chainThreeDigraph_adj u v).symm

/-- `chainThreeDigraph` is acyclic. -/
theorem isAcyclic_chainThreeDigraph : chainThreeDigraph.IsAcyclic :=
  isAcyclic_of_rank_lt (fun | 0 => 0 | 1 => 1 | 2 => 2)
    (by rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)

/-- The 3-variable reversed chain DAG `2 → 1 → 0` (`c → b → a`). -/
def revChainThreeDigraph : Digraph (Fin 3) where
  Adj u v := (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 0)

/-- Adjacency characterization for `revChainThreeDigraph`. -/
@[simp, grind =] theorem revChainThreeDigraph_adj (u v : Fin 3) :
    revChainThreeDigraph.Adj u v ↔ (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := .rfl

/-- Decidable adjacency instance for `revChainThreeDigraph`. -/
instance instDecidableRelRevChainThreeDigraph : DecidableRel revChainThreeDigraph.Adj :=
  fun u v ↦ decidable_of_iff ((u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 0))
    (revChainThreeDigraph_adj u v).symm

/-- `revChainThreeDigraph` is acyclic. -/
theorem isAcyclic_revChainThreeDigraph : revChainThreeDigraph.IsAcyclic :=
  isAcyclic_of_rank_lt (fun | 2 => 0 | 1 => 1 | 0 => 2)
    (by rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)

/-- The 3-variable fork DAG `0 ← 1 → 2` (`a ← b → c`). -/
def forkThreeDigraph : Digraph (Fin 3) where
  Adj u v := (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2)

/-- Adjacency characterization for `forkThreeDigraph`. -/
@[simp, grind =] theorem forkThreeDigraph_adj (u v : Fin 3) :
    forkThreeDigraph.Adj u v ↔ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) := .rfl

/-- Decidable adjacency instance for `forkThreeDigraph`. -/
instance instDecidableRelForkThreeDigraph : DecidableRel forkThreeDigraph.Adj :=
  fun u v ↦ decidable_of_iff ((u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2)) (forkThreeDigraph_adj u v).symm

/-- `forkThreeDigraph` is acyclic. -/
theorem isAcyclic_forkThreeDigraph : forkThreeDigraph.IsAcyclic :=
  isAcyclic_of_rank_lt (fun | 1 => 0 | 0 => 1 | 2 => 1)
    (by rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)

/-- The 3-variable fork DAG at `0`: `1 ← 0 → 2` (`b ← a → c`), representing the `b - a - c`
Markov equivalence class. -/
def forkAtZeroThreeDigraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2)

/-- Adjacency characterization for `forkAtZeroThreeDigraph`. -/
@[simp, grind =] theorem forkAtZeroThreeDigraph_adj (u v : Fin 3) :
    forkAtZeroThreeDigraph.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) := .rfl

/-- Decidable adjacency instance for `forkAtZeroThreeDigraph`. -/
instance instDecidableRelForkAtZeroThreeDigraph : DecidableRel forkAtZeroThreeDigraph.Adj :=
  fun u v ↦ decidable_of_iff ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2))
    (forkAtZeroThreeDigraph_adj u v).symm

/-- `forkAtZeroThreeDigraph` is acyclic. -/
theorem isAcyclic_forkAtZeroThreeDigraph : forkAtZeroThreeDigraph.IsAcyclic :=
  isAcyclic_of_rank_lt (fun | 0 => 0 | 1 => 1 | 2 => 1)
    (by rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)

/-- The 3-variable collider DAG `0 → 2 ← 1` (`a → c ← b`). -/
def colliderThreeDigraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2)

/-- Adjacency characterization for `colliderThreeDigraph`. -/
@[simp, grind =] theorem colliderThreeDigraph_adj (u v : Fin 3) :
    colliderThreeDigraph.Adj u v ↔ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) := .rfl

/-- Decidable adjacency instance for `colliderThreeDigraph`. -/
instance instDecidableRelColliderThreeDigraph : DecidableRel colliderThreeDigraph.Adj :=
  fun u v ↦ decidable_of_iff ((u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2))
    (colliderThreeDigraph_adj u v).symm

/-- `colliderThreeDigraph` is acyclic. -/
theorem isAcyclic_colliderThreeDigraph : colliderThreeDigraph.IsAcyclic :=
  isAcyclic_of_rank_lt (fun | 0 => 0 | 1 => 0 | 2 => 1)
    (by rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)

/-- The empty 3-variable DAG on `Fin 3`. -/
def emptyThreeDigraph : Digraph (Fin 3) where
  Adj _ _ := False

/-- Adjacency characterization for `emptyThreeDigraph`. -/
@[simp, grind =] theorem emptyThreeDigraph_adj (u v : Fin 3) :
    emptyThreeDigraph.Adj u v ↔ False := .rfl

/-- Decidable adjacency instance for `emptyThreeDigraph`. -/
instance instDecidableRelEmptyThreeDigraph : DecidableRel emptyThreeDigraph.Adj :=
  fun _ _ ↦ Decidable.isFalse id

/-- `emptyThreeDigraph` is acyclic. -/
theorem isAcyclic_emptyThreeDigraph : emptyThreeDigraph.IsAcyclic :=
  fun _ hv ↦ by
    obtain ⟨_, h, -⟩ := Relation.TransGen.head'_iff.mp hv
    exact h

/-- The single-edge 3-variable DAG `0 → 2` (`a → c`). -/
def singleEdgeThreeDigraph : Digraph (Fin 3) where
  Adj u v := u = 0 ∧ v = 2

/-- Adjacency characterization for `singleEdgeThreeDigraph`. -/
@[simp, grind =] theorem singleEdgeThreeDigraph_adj (u v : Fin 3) :
    singleEdgeThreeDigraph.Adj u v ↔ u = 0 ∧ v = 2 := .rfl

/-- Decidable adjacency instance for `singleEdgeThreeDigraph`. -/
instance instDecidableRelSingleEdgeThreeDigraph : DecidableRel singleEdgeThreeDigraph.Adj :=
  fun u v ↦ decidable_of_iff (u = 0 ∧ v = 2) (singleEdgeThreeDigraph_adj u v).symm

/-- `singleEdgeThreeDigraph` is acyclic. -/
theorem isAcyclic_singleEdgeThreeDigraph : singleEdgeThreeDigraph.IsAcyclic :=
  isAcyclic_of_rank_lt (fun | 0 => 0 | 1 => 1 | 2 => 2)
    (by rintro u v ⟨rfl, rfl⟩; decide)

/-- The complete 3-variable DAG `1 → 0`, `1 → 2`, `0 → 2` (`b → a`, `b → c`, `a → c`). -/
def completeThreeDigraph : Digraph (Fin 3) where
  Adj u v := (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2)

/-- Adjacency characterization for `completeThreeDigraph`. -/
@[simp, grind =] theorem completeThreeDigraph_adj (u v : Fin 3) :
    completeThreeDigraph.Adj u v ↔
      (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2) := .rfl

/-- Decidable adjacency instance for `completeThreeDigraph`. -/
instance instDecidableRelCompleteThreeDigraph : DecidableRel completeThreeDigraph.Adj :=
  fun u v ↦ decidable_of_iff ((u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2))
    (completeThreeDigraph_adj u v).symm

/-- `completeThreeDigraph` is acyclic. -/
theorem isAcyclic_completeThreeDigraph : completeThreeDigraph.IsAcyclic :=
  isAcyclic_of_rank_lt (fun | 1 => 0 | 0 => 1 | 2 => 2)
    (by rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)

/-- Closed-form standard imset for `chainThreeDigraph`: `δ_{0,1,2} - δ_{0,1} - δ_{1,2} + δ_1`. -/
theorem dagStandardImset_chainThreeDigraph :
    dagStandardImset chainThreeDigraph =
      deltaImset {0, 1, 2} - deltaImset {0, 1} - deltaImset {1, 2} + deltaImset {1} := by
  ext A
  revert A
  decide

/-- The standard imset of `chainThreeDigraph` equals the elementary imset `elemImset 0 2 {1}`. -/
theorem dagStandardImset_chainThreeDigraph_eq_elemImset :
    dagStandardImset chainThreeDigraph = elemImset (0 : Fin 3) 2 {1} := by
  ext A
  revert A
  decide

/-- `chainThreeDigraph` and `revChainThreeDigraph` lie in the same Markov equivalence class (they
have identical standard imsets). -/
theorem dagStandardImset_chain_eq_revChain :
    dagStandardImset chainThreeDigraph = dagStandardImset revChainThreeDigraph := by
  ext A
  revert A
  decide

/-- `chainThreeDigraph` and `forkThreeDigraph` lie in the same Markov equivalence class (they have
identical standard imsets). -/
theorem dagStandardImset_chain_eq_fork :
    dagStandardImset chainThreeDigraph = dagStandardImset forkThreeDigraph := by
  ext A
  revert A
  decide

/-- Closed-form standard imset for `forkAtZeroThreeDigraph`:
`δ_0 - δ_{0,1} - δ_{0,2} + δ_{0,1,2}`. -/
theorem dagStandardImset_forkAtZeroThreeDigraph :
    dagStandardImset forkAtZeroThreeDigraph =
      deltaImset {0} - deltaImset {0, 1} - deltaImset {0, 2} + deltaImset {0, 1, 2} := by
  ext A
  revert A
  decide

/-- Closed-form standard imset for `colliderThreeDigraph`: `δ_∅ - δ_0 - δ_1 + δ_{0,1}`. -/
theorem dagStandardImset_colliderThreeDigraph :
    dagStandardImset colliderThreeDigraph =
      deltaImset ∅ - deltaImset {0} - deltaImset {1} + deltaImset {0, 1} := by
  ext A
  revert A
  decide

/-- The standard imset of `colliderThreeDigraph` equals the elementary imset `elemImset 0 1 ∅`. -/
theorem dagStandardImset_colliderThreeDigraph_eq_elemImset :
    dagStandardImset colliderThreeDigraph = elemImset (0 : Fin 3) 1 ∅ := by
  ext A
  revert A
  decide

/-- The chain Markov equivalence class is distinct from the collider DAG in standard imset space. -/
theorem dagStandardImset_chain_ne_collider :
    dagStandardImset chainThreeDigraph ≠ dagStandardImset colliderThreeDigraph := by
  intro h
  have h0 : dagStandardImset chainThreeDigraph (∅ : Finset (Fin 3)) =
      dagStandardImset colliderThreeDigraph (∅ : Finset (Fin 3)) := congrFun h ∅
  revert h0
  decide

/-- Closed-form standard imset for `emptyThreeDigraph`: `2δ_∅ - δ_0 - δ_1 - δ_2 + δ_{0,1,2}`. -/
theorem dagStandardImset_emptyThreeDigraph :
    dagStandardImset emptyThreeDigraph =
      (2 : ℤ) • deltaImset ∅ - deltaImset {0} - deltaImset {1} - deltaImset {2} +
        deltaImset {0, 1, 2} := by
  ext A
  revert A
  decide

/-- Closed-form standard imset for `singleEdgeThreeDigraph`: `δ_∅ - δ_1 - δ_{0,2} + δ_{0,1,2}`. -/
theorem dagStandardImset_singleEdgeThreeDigraph :
    dagStandardImset singleEdgeThreeDigraph =
      deltaImset ∅ - deltaImset {1} - deltaImset {0, 2} + deltaImset {0, 1, 2} := by
  ext A
  revert A
  decide

/-- The complete DAG `completeThreeDigraph` encodes no conditional independences and has standard
imset `0`. -/
theorem dagStandardImset_completeThreeDigraph :
    dagStandardImset completeThreeDigraph = 0 := by
  ext A
  revert A
  decide

/-- In `chainThreeDigraph`, `{0}` and `{2}` are $d$-separated given `{1}`. -/
theorem isDSeparated_chainThreeDigraph :
    chainThreeDigraph.IsDSeparated {0} {2} {1} := by
  rw [Digraph.isDSeparated_iff_isMoralSeparated]
  intro x hx y hy hxA hyA p
  rw [Set.mem_singleton_iff] at hx hy
  subst hx hy
  cases p with
  | @cons _ b _ hadj q =>
    simp only [Digraph.moralGraph_adj, Digraph.induce_adj, chainThreeDigraph_adj] at hadj
    have hb1 : b.1 = 1 := by
      rcases hadj with ⟨hne, h | h | ⟨_, h1, h2⟩⟩
      · rcases h with ⟨_, hb1⟩ | ⟨h01, _⟩
        · exact hb1
        · exact absurd h01 (by decide)
      · rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
      · rcases h1 with ⟨_, _⟩ | ⟨h01, _⟩
        · rcases h2 with ⟨hb0, _⟩ | ⟨hb1, _⟩
          · exact absurd (Subtype.ext hb0.symm : (⟨0, hxA⟩ : _) = b) hne
          · exact hb1
        · exact absurd h01 (by decide)
    exact ⟨b, List.mem_cons_of_mem _ q.start_mem_support, by simp [hb1]⟩

/-- In `revChainThreeDigraph`, `{0}` and `{2}` are $d$-separated given `{1}`. -/
theorem isDSeparated_revChainThreeDigraph :
    revChainThreeDigraph.IsDSeparated {0} {2} {1} := by
  rw [Digraph.isDSeparated_iff_isMoralSeparated]
  intro x hx y hy hxA hyA p
  rw [Set.mem_singleton_iff] at hx hy
  subst hx hy
  cases p with
  | @cons _ b _ hadj q =>
    simp only [Digraph.moralGraph_adj, Digraph.induce_adj, revChainThreeDigraph_adj] at hadj
    have hb1 : b.1 = 1 := by
      rcases hadj with ⟨_, h | h | ⟨_, h1, _⟩⟩
      · rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
      · rcases h with ⟨_, h⟩ | ⟨hb1, _⟩
        · exact absurd h (by decide)
        · exact hb1
      · rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
    exact ⟨b, List.mem_cons_of_mem _ q.start_mem_support, by simp [hb1]⟩

/-- In `forkThreeDigraph`, `{0}` and `{2}` are $d$-separated given `{1}`. -/
theorem isDSeparated_forkThreeDigraph :
    forkThreeDigraph.IsDSeparated {0} {2} {1} := by
  rw [Digraph.isDSeparated_iff_isMoralSeparated]
  intro x hx y hy hxA hyA p
  rw [Set.mem_singleton_iff] at hx hy
  subst hx hy
  cases p with
  | @cons _ b _ hadj q =>
    simp only [Digraph.moralGraph_adj, Digraph.induce_adj, forkThreeDigraph_adj] at hadj
    have hb1 : b.1 = 1 := by
      rcases hadj with ⟨_, h | h | ⟨_, h1, _⟩⟩
      · rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
      · rcases h with ⟨hb1, _⟩ | ⟨_, h⟩
        · exact hb1
        · exact absurd h (by decide)
      · rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
    exact ⟨b, List.mem_cons_of_mem _ q.start_mem_support, by simp [hb1]⟩

/-- In `colliderThreeDigraph`, `{0}` and `{2}` are not $d$-separated given `{1}` (direct edge
`0 → 2`). -/
theorem not_isDSeparated_colliderThreeDigraph :
    ¬ colliderThreeDigraph.IsDSeparated {0} {2} {1} := fun h ↦
  h ⟨0, rfl, 2, rfl, .consFwd (Or.inl ⟨rfl, rfl⟩) .nil, by decide, by decide⟩

/-- In `colliderThreeDigraph` (`0 → 2 ← 1`), the parents `{0}` and `{1}` are marginally
$d$-separated given `∅`. -/
theorem isDSeparated_colliderThreeDigraph_empty :
    colliderThreeDigraph.IsDSeparated {0} {1} ∅ := by
  rintro ⟨x, hx, y, hy, w, hw⟩
  rw [Set.mem_singleton_iff] at hx hy
  subst hx hy
  cases w with
  | consBwd h _ => rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
  | consFwd h rest =>
    rcases h with ⟨_, rfl⟩ | ⟨h0, _⟩
    · cases rest with
      | consFwd h2 _ => rcases h2 with ⟨h2, _⟩ | ⟨h2, _⟩ <;> exact absurd h2 (by decide)
      | consBwd h2 rest' =>
        have hanc := ((Digraph.SignedWalk.isActive_consFwd_consBwd _ h2 rest').mp hw).2.1
        rw [Digraph.ancestorSet_empty] at hanc
        exact hanc
    · exact absurd h0 (by decide)

/-- In `colliderThreeDigraph` (`0 → 2 ← 1`), conditioning on the collider `{2}` opens the active
path `0 → 2 ← 1`, so `{0}` and `{1}` are not $d$-separated given `{2}`. -/
theorem not_isDSeparated_colliderThreeDigraph_given_collider :
    ¬ colliderThreeDigraph.IsDSeparated {0} {1} {2} := fun h ↦
  h ⟨0, rfl, 1, rfl,
    .consFwd (Or.inl ⟨rfl, rfl⟩) (.consBwd (Or.inr ⟨rfl, rfl⟩) .nil),
    by simp, Digraph.subset_ancestorSet _ _ rfl, by simp⟩

section OuterHornWitness

open scoped Simplicial

/-- Vertices of a digraph `D` viewed as objects of its reachability preorder category, with
morphisms given by directed paths `Relation.ReflTransGen D.Adj`. -/
structure ReachObj {V : Type*} (D : Digraph V) where
  /-- Underlying vertex of `D`. -/
  val : V

/-- Reachability preorder on `ReachObj D` induced by `Relation.ReflTransGen D.Adj`. -/
instance instPreorderReachObj {V : Type*} (D : Digraph V) : Preorder (ReachObj D) where
  le x y := Relation.ReflTransGen D.Adj x.val y.val
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans

/-- Outer causal horn `Λ[2, 2] ⟶ nerve C` assembled from converging arrows `f₀₂ : x₀ ⟶ x₂`
and `f₁₂ : x₁ ⟶ x₂`. -/
noncomputable def outerHorn₂₂ {C : Type*} [Category* C] {x₀ x₁ x₂ : C}
    (f₀₂ : x₀ ⟶ x₂) (f₁₂ : x₁ ⟶ x₂) : CausalHorn C 2 2 :=
  SSet.horn₂₂.isPushout.desc
    ((SSet.yonedaEquiv (X := nerve C) (n := ⦋1⦌)).symm (ComposableArrows.mk₁ f₀₂))
    ((SSet.yonedaEquiv (X := nerve C) (n := ⦋1⦌)).symm (ComposableArrows.mk₁ f₁₂))
    (by
      rw [δ_comp_yonedaEquiv_symm_nerve, δ_comp_yonedaEquiv_symm_nerve]
      congr 1
      exact ComposableArrows.ext₀ rfl)

/-- Any `Δ[2]` filler of `outerHorn₂₂ f₀₂ f₁₂` yields a morphism `x₀ ⟶ x₁` in `C`. -/
theorem outerHorn₂₂_filler_nonempty_hom {C : Type*} [Category* C] {x₀ x₁ x₂ : C}
    (f₀₂ : x₀ ⟶ x₂) (f₁₂ : x₁ ⟶ x₂) {σ : (Δ[2] : SSet) ⟶ nerve C}
    (hσ : Λ[2, 2].ι ≫ σ = outerHorn₂₂ f₀₂ f₁₂) : Nonempty (x₀ ⟶ x₁) := by
  let y : ComposableArrows C 2 := SSet.yonedaEquiv σ
  have h02 : (nerve C).δ 1 y = ComposableArrows.mk₁ f₀₂ := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← δ_comp_yonedaEquiv_symm_nerve, Equiv.symm_apply_apply,
      ← SSet.horn.ι_ι (i := (2 : Fin 3)) (j := 1) (by decide), Category.assoc, hσ,
      outerHorn₂₂, SSet.horn₂₂.isPushout.inl_desc]
  have h12 : (nerve C).δ 0 y = ComposableArrows.mk₁ f₁₂ := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← δ_comp_yonedaEquiv_symm_nerve, Equiv.symm_apply_apply,
      ← SSet.horn.ι_ι (i := (2 : Fin 3)) (j := 0) (by decide), Category.assoc, hσ,
      outerHorn₂₂, SSet.horn₂₂.isPushout.inr_desc]
  have hx0 : y.obj 0 = x₀ := by
    simpa [nerve.δ_obj] using congrArg (fun z ↦ z.obj 0) h02
  have hx1 : y.obj 1 = x₁ := by
    simpa [nerve.δ_obj] using congrArg (fun z ↦ z.obj 0) h12
  exact ⟨eqToHom hx0.symm ≫ y.map' 0 1 ≫ eqToHom hx1⟩

/-- In the reachability preorder of `colliderThreeDigraph` (`0 → 2 ← 1`), the outer causal horn
`Λ[2, 2]` formed by `0 ⟶ 2` and `1 ⟶ 2` admits no `Δ[2]` filler (there is no arrow `0 ⟶ 1`). -/
theorem not_exists_filler_outerHorn₂₂_colliderThreeDigraph :
    let f₀₂ : (⟨0⟩ : ReachObj colliderThreeDigraph) ⟶ ⟨2⟩ :=
      homOfLE (Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩))
    let f₁₂ : (⟨1⟩ : ReachObj colliderThreeDigraph) ⟶ ⟨2⟩ :=
      homOfLE (Relation.ReflTransGen.single (Or.inr ⟨rfl, rfl⟩))
    ¬ ∃ σ : (Δ[2] : SSet.{0}) ⟶ nerve (ReachObj colliderThreeDigraph),
      Λ[2, 2].ι ≫ σ = outerHorn₂₂ f₀₂ f₁₂ := by
  rintro f₀₂ f₁₂ ⟨σ, hσ⟩
  obtain ⟨g⟩ := outerHorn₂₂_filler_nonempty_hom f₀₂ f₁₂ hσ
  cases leOfHom g with
  | tail _ h => rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)

/-- In contrast, in the reachability preorder of `completeThreeDigraph` (`1 → 0`, `1 → 2`, `0 → 2`),
the outer causal horn `Λ[2, 2]` formed by `1 ⟶ 2` and `0 ⟶ 2` admits a `Δ[2]` filler via `1 ⟶ 0`.
-/
theorem exists_filler_outerHorn₂₂_completeThreeDigraph :
    let f₁₂ : (⟨1⟩ : ReachObj completeThreeDigraph) ⟶ ⟨2⟩ :=
      homOfLE (Relation.ReflTransGen.single (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    let f₀₂ : (⟨0⟩ : ReachObj completeThreeDigraph) ⟶ ⟨2⟩ :=
      homOfLE (Relation.ReflTransGen.single (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    ∃ σ : (Δ[2] : SSet.{0}) ⟶ nerve (ReachObj completeThreeDigraph),
      Λ[2, 2].ι ≫ σ = outerHorn₂₂ f₁₂ f₀₂ := by
  intro f₁₂ f₀₂
  let f₁₀ : (⟨1⟩ : ReachObj completeThreeDigraph) ⟶ ⟨0⟩ :=
    homOfLE (Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩))
  refine ⟨(SSet.yonedaEquiv (X := nerve _) (n := ⦋2⦌)).symm (ComposableArrows.mk₂ f₁₀ f₀₂), ?_⟩
  refine SSet.horn₂₂.isPushout.hom_ext ?_ ?_
  · rw [← Category.assoc, SSet.horn.ι_ι, δ_comp_yonedaEquiv_symm_nerve,
      nerve.δ₁_mk₂_eq, outerHorn₂₂, SSet.horn₂₂.isPushout.inl_desc]
    rfl
  · rw [← Category.assoc, SSet.horn.ι_ι, δ_comp_yonedaEquiv_symm_nerve,
      nerve.δ₀_mk₂_eq, outerHorn₂₂, SSet.horn₂₂.isPushout.inr_desc]

end OuterHornWitness

end ThreeVariableDags

end Imsets

/-! ### 5. Adjoint Functors, Classifying Space, and Singular Homology -/

section ClassifyingSpaceAndHomology

universe u v

/-- The classifying space `|nerve C|` of a category `C`, constructed as the geometric realization
`SSet.toTop.obj (nerve C)`. -/
noncomputable def causalClassifyingSpace (C : Type u) [Category.{v} C] : TopCat.{max u v} :=
  SSet.toTop.obj (nerve C)

/-- Definitional unfolding of `causalClassifyingSpace`. -/
lemma causalClassifyingSpace_def (C : Type u) [Category.{v} C] :
    causalClassifyingSpace C = SSet.toTop.obj (nerve C) := rfl

/-- The classifying-space functor `Cat.{v, u} ⥤ TopCat.{max u v}` obtained by composing
`nerveFunctor` with geometric realization `SSet.toTop`. -/
noncomputable def causalClassifyingSpaceFunctor : Cat.{v, u} ⥤ TopCat.{max u v} :=
  nerveFunctor.{v, u} ⋙ SSet.toTop.{max u v}

/-- `nerveFunctor` is full and faithful, giving a lossless simplicial encoding of small categories.
-/
theorem causal_nerveFunctor_fullyFaithful :
    nerveFunctor.{u, u}.Full ∧ nerveFunctor.{u, u}.Faithful :=
  ⟨inferInstance, inferInstance⟩

/-- The counit of `CategoryTheory.nerveAdjunction` (`hoFunctor ⊣ nerveFunctor`) is an
isomorphism. -/
theorem isIso_nerveAdjunction_counit : IsIso nerveAdjunction.counit.{u} :=
  inferInstance

/-- On any nerve `nerve C`, the unit of `CategoryTheory.nerveAdjunction` is an isomorphism. -/
theorem isIso_nerveAdjunction_unit_nerve (C : Type u) [SmallCategory C] :
    IsIso (nerveAdjunction.unit.app (nerve C)) :=
  (SSet.isStrictSegal_iff_isIso_nerveAdjunction_unit (nerve C)).mp inferInstance

section ImsetLatticeHomology

/-- The 8-element discrete topological space on `Finset (Fin 3)`, representing the subset lattice
over `{a, b, c}`. -/
def imsetLatticeSpace : TopCat.{0} :=
  TopCat.discrete.obj (Finset (Fin 3))

/-- Definitional unfolding of `imsetLatticeSpace`. -/
lemma imsetLatticeSpace_def :
    imsetLatticeSpace = TopCat.discrete.obj (Finset (Fin 3)) := rfl

/-- `imsetLatticeSpace` inherits decidable equality from `Finset (Fin 3)`. -/
instance instDecidableEqImsetLatticeSpace : DecidableEq imsetLatticeSpace :=
  inferInstanceAs (DecidableEq (Finset (Fin 3)))

/-- `imsetLatticeSpace` inherits finiteness from `Finset (Fin 3)`. -/
instance instFintypeImsetLatticeSpace : Fintype imsetLatticeSpace :=
  inferInstanceAs (Fintype (Finset (Fin 3)))

/-- `imsetLatticeSpace` has discrete topology. -/
instance instDiscreteTopologyImsetLatticeSpace : DiscreteTopology imsetLatticeSpace :=
  inferInstanceAs (DiscreteTopology (TopCat.discrete.obj (Finset (Fin 3))))

/-- `imsetLatticeSpace` has cardinality `8`. -/
theorem imsetLatticeSpace_card : Fintype.card imsetLatticeSpace = 8 := by
  decide

/-- `imsetLatticeSpace` is totally disconnected. -/
theorem totallyDisconnectedSpace_imsetLatticeSpace :
    TotallyDisconnectedSpace imsetLatticeSpace :=
  inferInstance

/-- All positive-degree integral singular homology groups of `imsetLatticeSpace` vanish. -/
theorem isZero_singularHomology_imsetLatticeSpace_int {k : ℕ} (hk : k ≠ 0) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj imsetLatticeSpace) :=
  AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat.{0} ℤ) k (ModuleCat.of ℤ ℤ) imsetLatticeSpace hk

/-- All positive-degree real singular homology groups of `imsetLatticeSpace` vanish. -/
theorem isZero_singularHomology_imsetLatticeSpace_real {k : ℕ} (hk : k ≠ 0) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj
      (ModuleCat.of ℝ ℝ)).obj imsetLatticeSpace) :=
  AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat.{0} ℝ) k (ModuleCat.of ℝ ℝ) imsetLatticeSpace hk

/-- The `0`-th integral singular homology of `imsetLatticeSpace` is isomorphic to the coproduct of
`imsetLatticeSpace`-many copies of `ℤ`. -/
noncomputable def singularHomologyZeroIso_imsetLatticeSpace_int :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
      (ModuleCat.of ℤ ℤ)).obj imsetLatticeSpace) ≅
      ∐ fun _ : imsetLatticeSpace ↦ ModuleCat.of ℤ ℤ :=
  AlgebraicTopology.singularHomologyFunctorZeroOfTotallyDisconnectedSpace
    (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) imsetLatticeSpace

/-- The `0`-th real singular homology of `imsetLatticeSpace` has vector-space dimension `8`. -/
theorem finrank_singularHomologyZero_imsetLatticeSpace_real :
    Module.finrank ℝ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) 0).obj
      (ModuleCat.of ℝ ℝ)).obj imsetLatticeSpace) = 8 := by
  let e₀ := AlgebraicTopology.singularHomologyFunctorZeroOfTotallyDisconnectedSpace
    (ModuleCat.{0} ℝ) (ModuleCat.of ℝ ℝ) imsetLatticeSpace
  let e₁ : (∐ fun _ : imsetLatticeSpace ↦ ModuleCat.of ℝ ℝ) ≅
      ModuleCat.of ℝ (imsetLatticeSpace →₀ ℝ) :=
    (coproductIsCoproduct _).coconePointUniqueUpToIso
      (ModuleCat.finsuppCoconeIsColimit ℝ ℝ imsetLatticeSpace)
  rw [(e₀ ≪≫ e₁).toLinearEquiv.finrank_eq, Module.finrank_finsupp_self, imsetLatticeSpace_card]

end ImsetLatticeHomology

end ClassifyingSpaceAndHomology

end Papers.arxiv_2209_06262
