module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Paquet, "Bi-invariance for Uniform
   Strategies on Event Structures", arXiv:2212.07976 (v1), https://arxiv.org/abs/2212.07976,
   DOI: https://doi.org/10.46298/entics.10498. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07976.Strategies

/-!
# Uniform Strategies and Bi-Invariance Algebras

This module formalizes uniform strategies, weak maps of uniform strategies, the category
`UStrat(A)`, and the commuting forgetful/algebra functors into `BiInvariantAlgebra A.distLaw`
and Eilenberg--Moore algebras for the lifted monad `A.distLaw.toDistributiveLaw.kleisliMonad`
from Hugo Paquet, "Bi-invariance for Uniform Strategies on Event Structures" (`arXiv:2212.07976v1`).

## Main declarations

- `negActStrategy`, `instMulActionNegStrategy`: Left action of `A.Neg` on `Strategy A` by
  post-composing strategy projections with negative game automorphisms.
- `Uniformity`, `Uniformity.toBiInvariantAlgebra`, `Uniformity.diagram_comm`,
  `Uniformity.assoc_posIndex`, `Uniformity.assoc_mapConfig`, `Uniformity.assoc_apply`,
  `Uniformity.left_inv_mapConfig`, `Uniformity.left_inv_apply`, `Uniformity.right_surj_distLaw`:
  Bi-invariance uniformity structures on strategies, induced algebras, unfolded diagram axioms,
  and event-level composition and inverse laws.
- `UniformStrategy`, `UniformStrategy.id`: Uniform strategies on `A` and the canonical identity
  benchmark.
- `UniformWeakMap`, `instCategoryUniformStrategy`: Weak maps of uniform strategies and the
  category `UniformStrategy A`.
- `forgetUniformStrategy`, `uniformToBiInvariantFunctor`,
  `uniformToBiInvariantFunctor_comp_forget`, `uniformToKleisliAlgebraFunctor`,
  `uniformToKleisliAlgebraFunctor_comp_forget`: Faithful functors into `Strategy A`,
  `BiInvariantAlgebra A.distLaw`, and Eilenberg--Moore algebras of the lifted Kleisli monad,
  commuting strictly with the forgetful functors to `Kleisli (writerTypeMonad A.Pos)`.
- `twoMoveBiGame`, `twoMoveBiUniformStrat`, `twoMoveBiEndo`: Concrete non-vacuity witness with
  nontrivial positive and negative symmetry groups, nontrivial `posIndex` responses, and a
  non-identity weak map of uniform strategies.

## Source correspondence

References `fscd.tex` (`arXiv:2212.07976v1`):
- `§4.1` (permutations of Opponent moves on strategies): `negActStrategy`, `negActStrategy_one`,
  `negActStrategy_mul`, `instMulActionNegStrategy`.
- `§4.2–§4.3` (bi-invariance algebras, uniform strategies, unfolded coherence diagrams):
  `Uniformity`, `Uniformity.toBiInvariantAlgebra`, `Uniformity.diagram_comm`,
  `Uniformity.assoc_posIndex`, `Uniformity.assoc_mapConfig`, `Uniformity.assoc_apply`,
  `Uniformity.left_inv_mapConfig`, `Uniformity.left_inv_apply`, `Uniformity.right_surj_distLaw`,
  `UniformStrategy`, `UniformStrategy.id`.
- `§4.3` (weak maps of uniform strategies, category `UStrat(A)`, forgetful square):
  `UniformWeakMap`, `UniformWeakMap.toAlgebraHom`, `instCategoryUniformStrategy`,
  `forgetUniformStrategy`, `uniformToBiInvariantFunctor`,
  `uniformToBiInvariantFunctor_comp_forget`, `uniformToKleisliAlgebraFunctor`,
  `uniformToKleisliAlgebraFunctor_comp_forget`.
-/

@[expose] public section

namespace Papers.arxiv_2212_07976

universe u

/-! ## Opponent action on strategies -/

section NegAction

/-- Left action of a negative symmetry `α : A.Neg` on a strategy `σ : Strategy A`, keeping the
underlying event structure `σ.es` and post-composing `σ.proj` with `A.negAct α`. -/
def negActStrategy {A : Game.{u}} (α : A.Neg) (σ : Strategy A) : Strategy A where
  es := σ.es
  proj := EventStructure.Hom.comp (A.negAct α).hom σ.proj
  isStrategy := σ.isStrategy.comp_aut (A.negAct α)

@[simp]
theorem negActStrategy_es {A : Game.{u}} (α : A.Neg) (σ : Strategy A) :
    (negActStrategy α σ).es = σ.es :=
  rfl

@[simp]
theorem negActStrategy_proj {A : Game.{u}} (α : A.Neg) (σ : Strategy A) :
    (negActStrategy α σ).proj = EventStructure.Hom.comp (A.negAct α).hom σ.proj :=
  rfl

/-- Pointwise evaluation of `(negActStrategy α σ).proj` on an event of `σ.es`. -/
theorem negActStrategy_proj_apply {A : Game.{u}} (α : A.Neg) (σ : Strategy A) (e : σ.es.Event) :
    (negActStrategy α σ).proj e = A.negAct α (σ.proj e) :=
  rfl

/-- Acting by `1 : A.Neg` leaves every strategy unchanged. -/
@[simp]
theorem negActStrategy_one {A : Game.{u}} (σ : Strategy A) :
    negActStrategy 1 σ = σ :=
  Strategy.ext_of_eq rfl (heq_of_eq (EventStructure.Hom.ext fun e ↦ by
    change A.negAct 1 (σ.proj e) = σ.proj e
    simp))

/-- Compatibility of `negActStrategy` with group multiplication in `A.Neg`. -/
@[simp]
theorem negActStrategy_mul {A : Game.{u}} (α₁ α₂ : A.Neg) (σ : Strategy A) :
    negActStrategy (α₁ * α₂) σ = negActStrategy α₁ (negActStrategy α₂ σ) :=
  Strategy.ext_of_eq rfl (heq_of_eq (EventStructure.Hom.ext fun e ↦ by
    change A.negAct (α₁ * α₂) (σ.proj e) = A.negAct α₁ (A.negAct α₂ (σ.proj e))
    simp [map_mul]))

/-- Left group action of `A.Neg` on `Strategy A` given by `negActStrategy`. -/
instance instMulActionNegStrategy (A : Game.{u}) : MulAction A.Neg (Strategy A) where
  smul := negActStrategy
  one_smul := negActStrategy_one
  mul_smul := negActStrategy_mul

@[simp]
theorem negActStrategy_smul_def {A : Game.{u}} (α : A.Neg) (σ : Strategy A) :
    α • σ = negActStrategy α σ :=
  rfl

end NegAction

/-! ## Uniformity structures and bi-invariance -/

/-- A uniformity structure on a strategy `σ : Strategy A` consists of weak maps
`map α : WeakStrategyMap (negActStrategy α σ) σ` for all `α : A.Neg` making `Config σ.es` a
bi-invariance algebra for `A.distLaw`. -/
@[ext]
structure Uniformity {A : Game.{u}} (σ : Strategy A) : Type u where
  /-- Local response weak map `α • σ → σ` for each negative symmetry `α : A.Neg`. -/
  map : ∀ α : A.Neg, WeakStrategyMap (negActStrategy α σ) σ
  /-- Unit axiom: the `1`-indexed map has trivial positive index and fixes configurations. -/
  unit : ∀ x : Config σ.es, ((map 1).posIndex x, (map 1).toHom.mapConfig x) = (1, x)
  /-- Associativity axiom twisted by `A.distLaw`. -/
  assoc : ∀ (α' α : A.Neg) (x : Config σ.es),
    let r₁ := ((map α).posIndex x, (map α).toHom.mapConfig x)
    let r₂ := A.distLaw (α', r₁.1)
    let r₃ := ((map r₂.2).posIndex r₁.2, (map r₂.2).toHom.mapConfig r₁.2)
    ((map (α' * α)).posIndex x, (map (α' * α)).toHom.mapConfig x) = (r₂.1 * r₃.1, r₃.2)

namespace Uniformity

/-- Extensionality for uniformity structures via equality of weak maps at each `α : A.Neg`. -/
theorem ext_apply {A : Game.{u}} {σ : Strategy A} {φ₁ φ₂ : Uniformity σ}
    (h : ∀ α : A.Neg, φ₁.map α = φ₂.map α) : φ₁ = φ₂ :=
  Uniformity.ext (funext h)

/-- The bi-invariance algebra on `Config σ.es` induced by a uniformity structure `φ`. -/
def toBiInvariantAlgebra {A : Game.{u}} {σ : Strategy A} (φ : Uniformity σ) :
    BiInvariantAlgebra A.distLaw where
  carrier := Config σ.es
  act p := ((φ.map p.1).posIndex p.2, (φ.map p.1).toHom.mapConfig p.2)
  unit := φ.unit
  assoc := φ.assoc

@[simp]
theorem toBiInvariantAlgebra_carrier {A : Game.{u}} {σ : Strategy A} (φ : Uniformity σ) :
    φ.toBiInvariantAlgebra.carrier = Config σ.es :=
  rfl

@[simp]
theorem toBiInvariantAlgebra_act {A : Game.{u}} {σ : Strategy A} (φ : Uniformity σ)
    (p : A.Neg × φ.toBiInvariantAlgebra.carrier) :
    φ.toBiInvariantAlgebra.act p = ((φ.map p.1).posIndex p.2, (φ.map p.1).toHom.mapConfig p.2) :=
  rfl

@[simp]
theorem map_one_posIndex {A : Game.{u}} {σ : Strategy A} (φ : Uniformity σ) (x : Config σ.es) :
    (φ.map 1).posIndex x = 1 :=
  congrArg Prod.fst (φ.unit x)

/-- `φ.map 1` fixes every finite configuration of `σ.es`. -/
@[simp]
theorem map_one_mapConfig {A : Game.{u}} {σ : Strategy A} (φ : Uniformity σ) (x : Config σ.es) :
    (φ.map 1).toHom.mapConfig x = x :=
  congrArg Prod.snd (φ.unit x)

/-- The underlying map of event structures of `φ.map 1` is the identity on `σ.es`. -/
theorem map_one_toHom {A : Game.{u}} {σ : Strategy A} (φ : Uniformity σ) :
    (φ.map 1).toHom = EventStructure.Hom.id σ.es :=
  hom_ext_of_mapConfig_eq (E := σ.es) (B := σ.es)
    fun x ↦ (φ.map_one_mapConfig x).trans (EventStructure.Hom.mapConfig_id σ.es x).symm

/-- Pointwise evaluation of `φ.map 1` is the identity on events of `σ.es`. -/
theorem map_one_apply {A : Game.{u}} {σ : Strategy A} (φ : Uniformity σ) (e : σ.es.Event) :
    φ.map 1 e = e :=
  (congrArg (fun (h : EventStructure.Hom σ.es σ.es) ↦ h e) φ.map_one_toHom).trans
    (EventStructure.Hom.id_apply σ.es e)

/-- Unfolded local projection diagram for `φ.map α` on events in `x`. -/
theorem diagram_comm {A : Game.{u}} {σ : Strategy A} (φ : Uniformity σ)
    (α : A.Neg) (x : Config σ.es) {e : σ.es.Event} (he : e ∈ x.1) :
    A.posAct ((φ.map α).posIndex x) (σ.proj (φ.map α e)) = A.negAct α (σ.proj e) :=
  (φ.map α).comm x e he

/-- Positive-index cocycle equation unfolded from `φ.assoc`. -/
theorem assoc_posIndex {A : Game.{u}} {σ : Strategy A} (φ : Uniformity σ)
    (α' α : A.Neg) (x : Config σ.es) :
    let r := A.distLaw (α', (φ.map α).posIndex x)
    (φ.map (α' * α)).posIndex x =
      r.1 * (φ.map r.2).posIndex ((φ.map α).toHom.mapConfig x) :=
  congrArg Prod.fst (φ.assoc α' α x)

/-- Configuration-level composition equation unfolded from `φ.assoc`. -/
theorem assoc_mapConfig {A : Game.{u}} {σ : Strategy A} (φ : Uniformity σ)
    (α' α : A.Neg) (x : Config σ.es) :
    let r := A.distLaw (α', (φ.map α).posIndex x)
    (φ.map (α' * α)).toHom.mapConfig x =
      (φ.map r.2).toHom.mapConfig ((φ.map α).toHom.mapConfig x) :=
  congrArg Prod.snd (φ.assoc α' α x)

/-- Event-level composition law on `x`: `(φ.map (α' * α)) e = (φ.map r.2) ((φ.map α) e)` for all
`e ∈ x.1`, where `r = A.distLaw (α', (φ.map α).posIndex x)`. -/
theorem assoc_apply {A : Game.{u}} {σ : Strategy A} (φ : Uniformity σ)
    (α' α : A.Neg) (x : Config σ.es) {e : σ.es.Event} (he : e ∈ x.1) :
    let r := A.distLaw (α', (φ.map α).posIndex x)
    (φ.map (α' * α)) e = (φ.map r.2) ((φ.map α) e) := by
  let y := (φ.map α).toHom.mapConfig x
  let r := A.distLaw (α', (φ.map α).posIndex x)
  let z := (φ.map (α' * α)).toHom.mapConfig x
  have hz : z = (φ.map r.2).toHom.mapConfig y := φ.assoc_mapConfig α' α x
  have hmem₁ : (φ.map (α' * α)) e ∈ z.1 := ⟨e, he, rfl⟩
  have hmem₂ : (φ.map r.2) ((φ.map α) e) ∈ z.1 := by
    rw [hz]
    exact ⟨(φ.map α) e, ⟨e, he, rfl⟩, rfl⟩
  refine σ.proj.injOn_config z hmem₁ hmem₂
    ((A.posAct ((φ.map (α' * α)).posIndex x)).injective ?_)
  have hlhs : A.posAct ((φ.map (α' * α)).posIndex x) (σ.proj ((φ.map (α' * α)) e)) =
      A.negAct α' (A.negAct α (σ.proj e)) := by
    rw [φ.diagram_comm (α' * α) x he, map_mul, EventStructure.Aut.mul_apply]
  have hy_mem : (φ.map α) e ∈ y.1 := ⟨e, he, rfl⟩
  have hpos : (φ.map (α' * α)).posIndex x = r.1 * (φ.map r.2).posIndex y :=
    φ.assoc_posIndex α' α x
  have hrhs : A.posAct ((φ.map (α' * α)).posIndex x) (σ.proj ((φ.map r.2) ((φ.map α) e))) =
      A.negAct α' (A.negAct α (σ.proj e)) := by
    rw [hpos, map_mul, EventStructure.Aut.mul_apply, φ.diagram_comm r.2 y hy_mem,
      ← A.act_dist α' ((φ.map α).posIndex x) (σ.proj ((φ.map α) e)),
      φ.diagram_comm α x he]
  exact hlhs.trans hrhs.symm

/-- Configuration-level left-inverse property for `φ.map α` on `x`, taking
`β = (A.distLaw (α⁻¹, (φ.map α).posIndex x)).2`. -/
theorem left_inv_mapConfig {A : Game.{u}} {σ : Strategy A} (φ : Uniformity σ)
    (α : A.Neg) (x : Config σ.es) :
    let β := (A.distLaw (α⁻¹, (φ.map α).posIndex x)).2
    (φ.map β).toHom.mapConfig ((φ.map α).toHom.mapConfig x) = x := by
  have h : (φ.map (A.distLaw (α⁻¹, (φ.map α).posIndex x)).2).toHom.mapConfig
      ((φ.map α).toHom.mapConfig x) = (φ.map (α⁻¹ * α)).toHom.mapConfig x :=
    (φ.assoc_mapConfig α⁻¹ α x).symm
  rwa [inv_mul_cancel, φ.map_one_mapConfig] at h

/-- Event-level left-inverse property for `φ.map α` on `x`, taking
`β = (A.distLaw (α⁻¹, (φ.map α).posIndex x)).2`. -/
theorem left_inv_apply {A : Game.{u}} {σ : Strategy A} (φ : Uniformity σ)
    (α : A.Neg) (x : Config σ.es) {e : σ.es.Event} (he : e ∈ x.1) :
    let β := (A.distLaw (α⁻¹, (φ.map α).posIndex x)).2
    (φ.map β) ((φ.map α) e) = e := by
  have h : (φ.map (A.distLaw (α⁻¹, (φ.map α).posIndex x)).2) ((φ.map α) e) =
      (φ.map (α⁻¹ * α)) e :=
    (φ.assoc_apply α⁻¹ α x he).symm
  rwa [inv_mul_cancel, φ.map_one_apply] at h

/-- Right surjectivity of the twisted `A.distLaw` index relative to `(φ.map α).posIndex x`:
choosing `α' = (A.distLaw (β_target, ((φ.map α).posIndex x)⁻¹)).2` yields second component
`β_target`. -/
theorem right_surj_distLaw {A : Game.{u}} {σ : Strategy A} (φ : Uniformity σ)
    (α β_target : A.Neg) (x : Config σ.es) :
    let α' := (A.distLaw (β_target, ((φ.map α).posIndex x)⁻¹)).2
    (A.distLaw (α', (φ.map α).posIndex x)).2 = β_target := by
  have h := A.distLaw.apply_mul_right β_target ((φ.map α).posIndex x)⁻¹ ((φ.map α).posIndex x)
  dsimp only at h
  rw [inv_mul_cancel, A.distLaw.apply_one_right] at h
  exact (Prod.ext_iff.mp h).2.symm

end Uniformity

/-! ## Uniform strategies and weak maps -/

/-- A uniform strategy on a game `A` is a strategy `toStrategy` equipped with a uniformity
structure `unif`. -/
structure UniformStrategy (A : Game.{u}) : Type (u + 1) where
  /-- The underlying strategy on `A`. -/
  toStrategy : Strategy A
  /-- The uniformity structure on `toStrategy`. -/
  unif : Uniformity toStrategy

namespace UniformStrategy

/-- The underlying event structure of a uniform strategy. -/
def es {A : Game.{u}} (σ : UniformStrategy A) : EventStructure.{u} :=
  σ.toStrategy.es

/-- The strategy projection map of a uniform strategy. -/
def proj {A : Game.{u}} (σ : UniformStrategy A) : EventStructure.Hom σ.es A.es :=
  σ.toStrategy.proj

/-- The weak map `α • σ → σ` associated with `α : A.Neg`. -/
def phiMap {A : Game.{u}} (σ : UniformStrategy A) (α : A.Neg) :
    WeakStrategyMap (negActStrategy α σ.toStrategy) σ.toStrategy :=
  σ.unif.map α

/-- The bi-invariance algebra on `Config σ.es` induced by `σ.unif`. -/
def toBiInvariantAlgebra {A : Game.{u}} (σ : UniformStrategy A) : BiInvariantAlgebra A.distLaw :=
  σ.unif.toBiInvariantAlgebra

theorem es_def {A : Game.{u}} (σ : UniformStrategy A) : σ.es = σ.toStrategy.es :=
  rfl

theorem proj_def {A : Game.{u}} (σ : UniformStrategy A) : σ.proj = σ.toStrategy.proj :=
  rfl

theorem phiMap_def {A : Game.{u}} (σ : UniformStrategy A) (α : A.Neg) :
    σ.phiMap α = σ.unif.map α :=
  rfl

theorem toBiInvariantAlgebra_def {A : Game.{u}} (σ : UniformStrategy A) :
    σ.toBiInvariantAlgebra = σ.unif.toBiInvariantAlgebra :=
  rfl

/-- The canonical uniform identity strategy on a game `A`, with `phiMap α` given globally by
`(A.negAct α).hom` and trivial positive response `1`. -/
def id (A : Game.{u}) : UniformStrategy A where
  toStrategy := Strategy.id A
  unif :=
    { map := fun α ↦
        { toHom := (A.negAct α).hom
          posIndex := fun _ ↦ 1
          comm := fun _ e _ ↦ by
            have h1 : A.posAct (1 : A.Pos) ((A.negAct α).hom e) = (A.negAct α).hom e := by
              rw [map_one]
              rfl
            exact h1 }
      unit := fun x ↦ by
        let x' : Config A.es := x
        change ((1 : A.Pos), (A.negAct 1).hom.mapConfig x') = (1, x')
        have h : (A.negAct 1).hom = EventStructure.Hom.id A.es := by
          rw [map_one]
          rfl
        rw [h, EventStructure.Hom.mapConfig_id]
      assoc := fun α' α x ↦ by
        let x' : Config A.es := x
        change ((1 : A.Pos), (A.negAct (α' * α)).hom.mapConfig x') =
          let r := A.distLaw (α', (1 : A.Pos))
          (r.1 * 1, (A.negAct r.2).hom.mapConfig ((A.negAct α).hom.mapConfig x'))
        rw [A.distLaw.apply_one_right]
        dsimp only
        rw [one_mul]
        refine Prod.ext rfl ?_
        have hmul : (A.negAct (α' * α)).hom =
            EventStructure.Hom.comp (A.negAct α').hom (A.negAct α).hom := by
          rw [map_mul]
          rfl
        rw [hmul, EventStructure.Hom.mapConfig_comp] }

@[simp]
theorem id_toStrategy (A : Game.{u}) : (UniformStrategy.id A).toStrategy = Strategy.id A :=
  rfl

@[simp]
theorem id_phiMap_toHom (A : Game.{u}) (α : A.Neg) :
    ((UniformStrategy.id A).phiMap α).toHom = (A.negAct α).hom :=
  rfl

@[simp]
theorem id_phiMap_posIndex (A : Game.{u}) (α : A.Neg)
    (x : Config (UniformStrategy.id A).es) :
    ((UniformStrategy.id A).phiMap α).posIndex x = 1 :=
  rfl

/-- Every game admits at least its uniform identity strategy. -/
instance instInhabited (A : Game.{u}) : Inhabited (UniformStrategy A) :=
  ⟨UniformStrategy.id A⟩

end UniformStrategy

/-- A weak map of uniform strategies `σ → τ` on `A` is a weak map `toWeakMap : σ.toStrategy →
τ.toStrategy` whose induced Kleisli map `Config σ.es → A.Pos × Config τ.es` is a morphism of
bi-invariance algebras `σ.toBiInvariantAlgebra ⟶ τ.toBiInvariantAlgebra`. -/
@[ext]
structure UniformWeakMap {A : Game.{u}} (σ τ : UniformStrategy A) : Type u where
  /-- The underlying weak map of strategies. -/
  toWeakMap : WeakStrategyMap σ.toStrategy τ.toStrategy
  /-- Algebra homomorphism equivariance of the induced Kleisli map modulo `A.distLaw`. -/
  comm : ∀ (α : A.Neg) (x : Config σ.toStrategy.es),
    let r₁ := (toWeakMap.posIndex x, toWeakMap.toHom.mapConfig x)
    let r₂ := A.distLaw (α, r₁.1)
    let r₃ := ((τ.unif.map r₂.2).posIndex r₁.2, (τ.unif.map r₂.2).toHom.mapConfig r₁.2)
    let s₁ := ((σ.unif.map α).posIndex x, (σ.unif.map α).toHom.mapConfig x)
    let s₂ := (toWeakMap.posIndex s₁.2, toWeakMap.toHom.mapConfig s₁.2)
    (r₂.1 * r₃.1, r₃.2) = (s₁.1 * s₂.1, s₂.2)

namespace UniformWeakMap

/-- Coerce a weak map of uniform strategies to its underlying function on events. -/
instance instCoeFun {A : Game.{u}} {σ τ : UniformStrategy A} :
    CoeFun (UniformWeakMap σ τ) (fun _ ↦ σ.toStrategy.es.Event → τ.toStrategy.es.Event) where
  coe f := f.toWeakMap

/-- Extensionality for weak maps of uniform strategies via event images and `posIndex`. -/
theorem ext_apply {A : Game.{u}} {σ τ : UniformStrategy A} {f g : UniformWeakMap σ τ}
    (htom : ∀ e : σ.toStrategy.es.Event, f e = g e)
    (hpos : ∀ x : Config σ.toStrategy.es, f.toWeakMap.posIndex x = g.toWeakMap.posIndex x) :
    f = g :=
  UniformWeakMap.ext (WeakStrategyMap.ext_apply htom hpos)

/-- The morphism in `BiInvariantAlgebra A.distLaw` induced by a weak map of uniform strategies.
-/
def toAlgebraHom {A : Game.{u}} {σ τ : UniformStrategy A} (f : UniformWeakMap σ τ) :
    σ.toBiInvariantAlgebra ⟶ τ.toBiInvariantAlgebra where
  toFun x := (f.toWeakMap.posIndex x, f.toWeakMap.toHom.mapConfig x)
  comm := f.comm

@[simp]
theorem toAlgebraHom_toFun {A : Game.{u}} {σ τ : UniformStrategy A} (f : UniformWeakMap σ τ)
    (x : Config σ.toStrategy.es) :
    f.toAlgebraHom.toFun x = (f.toWeakMap.posIndex x, f.toWeakMap.toHom.mapConfig x) :=
  rfl

section UniformWeakMapOps

open CategoryTheory

/-- Identity weak map of uniform strategies on `σ`. -/
protected def id {A : Game.{u}} (σ : UniformStrategy A) : UniformWeakMap σ σ where
  toWeakMap := 𝟙 σ.toStrategy
  comm α x := by
    dsimp only
    rw [WeakStrategyMap.id_posIndex, WeakStrategyMap.id_toHom,
      EventStructure.Hom.mapConfig_id, A.distLaw.apply_one_right]
    simp

/-- Composition of weak maps of uniform strategies (`f ≫ g`). -/
protected def comp {A : Game.{u}} {σ τ ρ : UniformStrategy A}
    (f : UniformWeakMap σ τ) (g : UniformWeakMap τ ρ) : UniformWeakMap σ ρ :=
  let f' : σ.toStrategy ⟶ τ.toStrategy := f.toWeakMap
  let g' : τ.toStrategy ⟶ ρ.toStrategy := g.toWeakMap
  let fg : WeakStrategyMap σ.toStrategy ρ.toStrategy := f' ≫ g'
  { toWeakMap := fg
    comm := fun α x ↦ by
      have h := (f.toAlgebraHom ≫ g.toAlgebraHom).comm α x
      dsimp only [toAlgebraHom, BiInvariantAlgebra.comp_toFun] at h
      change let r₁ := ((f' ≫ g').posIndex x, (f' ≫ g').toHom.mapConfig x)
        let r₂ := A.distLaw (α, r₁.1)
        let r₃ := ((ρ.unif.map r₂.2).posIndex r₁.2, (ρ.unif.map r₂.2).toHom.mapConfig r₁.2)
        let s₁ := ((σ.unif.map α).posIndex x, (σ.unif.map α).toHom.mapConfig x)
        let s₂ := ((f' ≫ g').posIndex s₁.2, (f' ≫ g').toHom.mapConfig s₁.2)
        (r₂.1 * r₃.1, r₃.2) = (s₁.1 * s₂.1, s₂.2)
      dsimp only
      rw [WeakStrategyMap.comp_posIndex f' g' x,
        WeakStrategyMap.comp_posIndex f' g' ((σ.unif.map α).toHom.mapConfig x),
        WeakStrategyMap.comp_toHom f' g']
      simp_rw [EventStructure.Hom.mapConfig_comp]
      exact h }

/-- Left identity law for composition of weak maps of uniform strategies. -/
protected theorem id_comp {A : Game.{u}} {σ τ : UniformStrategy A}
    (f : UniformWeakMap σ τ) :
    UniformWeakMap.comp (UniformWeakMap.id σ) f = f := by
  refine UniformWeakMap.ext ?_
  let f' : σ.toStrategy ⟶ τ.toStrategy := f.toWeakMap
  change 𝟙 σ.toStrategy ≫ f' = f'
  exact Category.id_comp f'

/-- Right identity law for composition of weak maps of uniform strategies. -/
protected theorem comp_id {A : Game.{u}} {σ τ : UniformStrategy A}
    (f : UniformWeakMap σ τ) :
    UniformWeakMap.comp f (UniformWeakMap.id τ) = f := by
  refine UniformWeakMap.ext ?_
  let f' : σ.toStrategy ⟶ τ.toStrategy := f.toWeakMap
  change f' ≫ 𝟙 τ.toStrategy = f'
  exact Category.comp_id f'

/-- Associativity law for composition of weak maps of uniform strategies. -/
protected theorem assoc {A : Game.{u}} {σ τ ρ δ : UniformStrategy A}
    (f : UniformWeakMap σ τ) (g : UniformWeakMap τ ρ) (h : UniformWeakMap ρ δ) :
    UniformWeakMap.comp (UniformWeakMap.comp f g) h =
      UniformWeakMap.comp f (UniformWeakMap.comp g h) := by
  refine UniformWeakMap.ext ?_
  let f' : σ.toStrategy ⟶ τ.toStrategy := f.toWeakMap
  let g' : τ.toStrategy ⟶ ρ.toStrategy := g.toWeakMap
  let h' : ρ.toStrategy ⟶ δ.toStrategy := h.toWeakMap
  change (f' ≫ g') ≫ h' = f' ≫ (g' ≫ h')
  exact Category.assoc f' g' h'

end UniformWeakMapOps

end UniformWeakMap

/-! ## Category `UStrat(A)` and functorial square -/

/-- Category `UStrat(A)` of uniform strategies on `A` and weak maps of uniform strategies. -/
instance instCategoryUniformStrategy (A : Game.{u}) :
    CategoryTheory.Category.{u} (UniformStrategy A) where
  Hom := UniformWeakMap
  id := UniformWeakMap.id
  comp := UniformWeakMap.comp
  id_comp := UniformWeakMap.id_comp
  comp_id := UniformWeakMap.comp_id
  assoc := UniformWeakMap.assoc

namespace UniformWeakMap

section CategoryAPI

open CategoryTheory

/-- Coerce a morphism in `UniformStrategy A` (`σ ⟶ τ`) to its underlying function on events. -/
instance instCoeFunHom {A : Game.{u}} {σ τ : UniformStrategy A} :
    CoeFun (σ ⟶ τ) (fun _ ↦ σ.toStrategy.es.Event → τ.toStrategy.es.Event) where
  coe f := f.toWeakMap

@[simp]
theorem id_toWeakMap {A : Game.{u}} (σ : UniformStrategy A) :
    (𝟙 σ : σ ⟶ σ).toWeakMap = 𝟙 σ.toStrategy :=
  rfl

@[simp]
theorem comp_toWeakMap {A : Game.{u}} {σ τ ρ : UniformStrategy A} (f : σ ⟶ τ) (g : τ ⟶ ρ) :
    (f ≫ g).toWeakMap =
      ((f.toWeakMap : σ.toStrategy ⟶ τ.toStrategy) ≫ g.toWeakMap :
        σ.toStrategy ⟶ ρ.toStrategy) :=
  rfl

@[simp]
theorem id_apply {A : Game.{u}} (σ : UniformStrategy A) (e : σ.toStrategy.es.Event) :
    (𝟙 σ : σ ⟶ σ) e = e :=
  rfl

@[simp]
theorem comp_apply {A : Game.{u}} {σ τ ρ : UniformStrategy A} (f : σ ⟶ τ) (g : τ ⟶ ρ)
    (e : σ.toStrategy.es.Event) :
    (f ≫ g) e = g (f e) :=
  rfl

@[simp]
theorem toAlgebraHom_id {A : Game.{u}} (σ : UniformStrategy A) :
    (𝟙 σ : σ ⟶ σ).toAlgebraHom = 𝟙 σ.toBiInvariantAlgebra := by
  ext x
  · rfl
  · let x' : Config σ.toStrategy.es := x
    change (𝟙 σ : σ ⟶ σ).toWeakMap.toHom.mapConfig x' = x'
    simp

@[simp]
theorem toAlgebraHom_comp {A : Game.{u}} {σ τ ρ : UniformStrategy A} (f : σ ⟶ τ) (g : τ ⟶ ρ) :
    (f ≫ g).toAlgebraHom = f.toAlgebraHom ≫ g.toAlgebraHom := by
  ext x
  · rfl
  · let x' : Config σ.toStrategy.es := x
    change (f ≫ g).toWeakMap.toHom.mapConfig x' =
      g.toWeakMap.toHom.mapConfig (f.toWeakMap.toHom.mapConfig x')
    rw [comp_toWeakMap, WeakStrategyMap.comp_toHom, EventStructure.Hom.mapConfig_comp]

end CategoryAPI

end UniformWeakMap

section Functors

open CategoryTheory

/-- The forgetful functor `UStrat(A) ⥤ Strat(A)` forgetting the uniformity structure. -/
def forgetUniformStrategy (A : Game.{u}) : UniformStrategy A ⥤ Strategy A where
  obj σ := σ.toStrategy
  map f := f.toWeakMap
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
theorem forgetUniformStrategy_obj (A : Game.{u}) (σ : UniformStrategy A) :
    (forgetUniformStrategy A).obj σ = σ.toStrategy :=
  rfl

@[simp]
theorem forgetUniformStrategy_map (A : Game.{u}) {σ τ : UniformStrategy A} (f : σ ⟶ τ) :
    (forgetUniformStrategy A).map f = f.toWeakMap :=
  rfl

/-- `forgetUniformStrategy A` is faithful. -/
instance instFaithfulForgetUniformStrategy (A : Game.{u}) :
    (forgetUniformStrategy A).Faithful where
  map_injective h := UniformWeakMap.ext h

/-- The canonical functor `UStrat(A) ⥤ BiInvariantAlgebra A.distLaw` sending `(σ, φ)` to its
induced bi-invariance algebra on `Config σ.es` and each weak map to its Kleisli algebra
homomorphism. -/
def uniformToBiInvariantFunctor (A : Game.{u}) :
    UniformStrategy A ⥤ BiInvariantAlgebra A.distLaw where
  obj σ := σ.toBiInvariantAlgebra
  map f := f.toAlgebraHom
  map_id σ := UniformWeakMap.toAlgebraHom_id σ
  map_comp f g := UniformWeakMap.toAlgebraHom_comp f g

@[simp]
theorem uniformToBiInvariantFunctor_obj (A : Game.{u}) (σ : UniformStrategy A) :
    (uniformToBiInvariantFunctor A).obj σ = σ.toBiInvariantAlgebra :=
  rfl

@[simp]
theorem uniformToBiInvariantFunctor_map (A : Game.{u}) {σ τ : UniformStrategy A} (f : σ ⟶ τ) :
    (uniformToBiInvariantFunctor A).map f = f.toAlgebraHom :=
  rfl

/-- `uniformToBiInvariantFunctor A` is faithful. -/
instance instFaithfulUniformToBiInvariantFunctor (A : Game.{u}) :
    (uniformToBiInvariantFunctor A).Faithful where
  map_injective {σ τ f g} h := by
    have hkl : (stratToKleisliFunctor A).map f.toWeakMap =
        (stratToKleisliFunctor A).map g.toWeakMap :=
      congrArg (BiInvariantAlgebra.forget A.distLaw).map h
    exact UniformWeakMap.ext ((stratToKleisliFunctor A).map_injective hkl)

/-- Strict commutativity of the forgetful square between `UStrat(A)`, `Strat(A)`,
`BiInvariantAlgebra A.distLaw`, and `Kleisli (writerTypeMonad A.Pos)`. -/
theorem uniformToBiInvariantFunctor_comp_forget (A : Game.{u}) :
    uniformToBiInvariantFunctor A ⋙ BiInvariantAlgebra.forget A.distLaw =
      forgetUniformStrategy A ⋙ stratToKleisliFunctor A :=
  rfl

/-- The canonical functor from `UStrat(A)` to Eilenberg--Moore algebras of the lifted Kleisli
monad `A.distLaw.toDistributiveLaw.kleisliMonad`. -/
def uniformToKleisliAlgebraFunctor (A : Game.{u}) :
    UniformStrategy A ⥤ A.distLaw.toDistributiveLaw.kleisliMonad.Algebra :=
  uniformToBiInvariantFunctor A ⋙
    (kleisliMonadAlgebraEquivBiInvariantAlgebra A.distLaw).inverse

/-- `uniformToKleisliAlgebraFunctor A` is faithful. -/
instance instFaithfulUniformToKleisliAlgebraFunctor (A : Game.{u}) :
    (uniformToKleisliAlgebraFunctor A).Faithful :=
  inferInstanceAs
    ((uniformToBiInvariantFunctor A ⋙
      (kleisliMonadAlgebraEquivBiInvariantAlgebra A.distLaw).inverse).Faithful)

/-- Strict commutativity of the Eilenberg--Moore forgetful square between `UStrat(A)`, `Strat(A)`,
`(A.distLaw.toDistributiveLaw.kleisliMonad).Algebra`, and `Kleisli (writerTypeMonad A.Pos)`. -/
theorem uniformToKleisliAlgebraFunctor_comp_forget (A : Game.{u}) :
    uniformToKleisliAlgebraFunctor A ⋙ A.distLaw.toDistributiveLaw.kleisliMonad.forget =
      forgetUniformStrategy A ⋙ stratToKleisliFunctor A :=
  rfl

end Functors

/-! ## Non-vacuity benchmark -/

section Benchmark

/-- Discrete event structure with four moves (`SwapEvent` with flat causal order and no conflict)
used to build a concrete uniform strategy with nontrivial positive responses. -/
def twoMoveBiES : EventStructure.{0} where
  Event := SwapEvent
  partialOrder :=
    { le := (· = ·)
      lt := fun _ _ ↦ False
      le_refl := fun _ ↦ rfl
      le_trans := fun _ _ _ ↦ Eq.trans
      lt_iff_le_not_ge := fun _ _ ↦ by simp [eq_comm]
      le_antisymm := fun _ _ h _ ↦ h }
  finite_causes _ := Set.finite_univ.subset (Set.subset_univ _)
  pol e := e.kind
  conflict _ _ := False
  conflict_irrefl _ h := h
  conflict_symm h := h
  conflict_hereditary _ h := h

/-- Automorphism of `twoMoveBiES` permuting the `side` of moves of polarity `k` by `σ`. -/
def twoMoveKindAut (k : Polarity) (σ : Equiv.Perm Bool) : EventStructure.Aut twoMoveBiES :=
  let e : twoMoveBiES.Event ≃ twoMoveBiES.Event :=
    { toFun := fun ev ↦ ⟨if ev.kind = k then σ ev.side else ev.side, ev.kind⟩
      invFun := fun ev ↦ ⟨if ev.kind = k then σ⁻¹ ev.side else ev.side, ev.kind⟩
      left_inv := fun ⟨s, k'⟩ ↦ by
        refine congrArg (SwapEvent.mk · k') ?_
        cases k' <;> cases k <;> simp
      right_inv := fun ⟨s, k'⟩ ↦ by
        refine congrArg (SwapEvent.mk · k') ?_
        cases k' <;> cases k <;> simp }
  EventStructure.Aut.ofOrderConflictEquiv e (fun _ ↦ rfl)
    (fun {e₁ e₂} ↦ by
      change e e₁ = e e₂ ↔ e₁ = e₂
      exact e.apply_eq_iff_eq)
    (fun {_ _} ↦ Iff.rfl)

@[simp]
theorem twoMoveKindAut_apply (k : Polarity) (σ : Equiv.Perm Bool) (ev : twoMoveBiES.Event) :
    twoMoveKindAut k σ ev = ⟨if ev.kind = k then σ ev.side else ev.side, ev.kind⟩ :=
  rfl

/-- Concrete game on `twoMoveBiES` with `Neg = Pos = Equiv.Perm Bool` acting separately on the
negative and positive move pairs. -/
def twoMoveBiGame : Game.{0} where
  es := twoMoveBiES
  Neg := Equiv.Perm Bool
  Pos := Equiv.Perm Bool
  negAct :=
    { toFun := twoMoveKindAut .neg
      map_one' := EventStructure.Aut.ext fun ev ↦ by
        rw [twoMoveKindAut_apply, EventStructure.Aut.one_apply]
        rcases ev with ⟨s, k⟩
        cases k <;> simp <;> rfl
      map_mul' := fun σ₁ σ₂ ↦ EventStructure.Aut.ext fun ev ↦ by
        rw [EventStructure.Aut.mul_apply, twoMoveKindAut_apply, twoMoveKindAut_apply,
          twoMoveKindAut_apply]
        rcases ev with ⟨s, k⟩
        cases k <;> simp <;> rfl }
  posAct :=
    { toFun := twoMoveKindAut .pos
      map_one' := EventStructure.Aut.ext fun ev ↦ by
        rw [twoMoveKindAut_apply, EventStructure.Aut.one_apply]
        rcases ev with ⟨s, k⟩
        cases k <;> simp <;> rfl
      map_mul' := fun σ₁ σ₂ ↦ EventStructure.Aut.ext fun ev ↦ by
        rw [EventStructure.Aut.mul_apply, twoMoveKindAut_apply, twoMoveKindAut_apply,
          twoMoveKindAut_apply]
        rcases ev with ⟨s, k⟩
        cases k <;> simp <;> rfl }
  isNegAction := fun σ x y hx hxy ev he ↦ by
    have hev : twoMoveKindAut .neg σ ev =
        ⟨if ev.kind = .neg then σ ev.side else ev.side, ev.kind⟩ :=
      twoMoveKindAut_apply .neg σ ev
    rcases ev with ⟨s, k⟩
    cases k with
    | neg =>
      refine hx ⟨s, .neg⟩ ?_
      by_contra hnx
      exact Polarity.noConfusion (hxy.2 ⟨s, .neg⟩ he hnx)
    | pos => simpa using hev
  isPosAction := fun σ x y hx hxy ev he ↦ by
    have hev : twoMoveKindAut .pos σ ev =
        ⟨if ev.kind = .pos then σ ev.side else ev.side, ev.kind⟩ :=
      twoMoveKindAut_apply .pos σ ev
    rcases ev with ⟨s, k⟩
    cases k with
    | neg => simpa using hev
    | pos =>
      refine hx ⟨s, .pos⟩ ?_
      by_contra hnx
      exact Polarity.noConfusion (hxy.2 ⟨s, .pos⟩ he hnx)
  distLaw := GroupDistLaw.trivial (Equiv.Perm Bool) (Equiv.Perm Bool)
  act_dist := fun α β ⟨s, k⟩ ↦ by cases k <;> rfl

/-- Automorphism of `twoMoveBiES` permuting the `side` of both negative and positive moves by `α`.
-/
def twoMoveBothAut (α : Equiv.Perm Bool) : EventStructure.Aut twoMoveBiES :=
  let e : twoMoveBiES.Event ≃ twoMoveBiES.Event :=
    { toFun := fun ev ↦ ⟨α ev.side, ev.kind⟩
      invFun := fun ev ↦ ⟨α⁻¹ ev.side, ev.kind⟩
      left_inv := fun ⟨s, k⟩ ↦ congrArg (SwapEvent.mk · k) (α.left_inv s)
      right_inv := fun ⟨s, k⟩ ↦ congrArg (SwapEvent.mk · k) (α.right_inv s) }
  EventStructure.Aut.ofOrderConflictEquiv e (fun _ ↦ rfl)
    (fun {e₁ e₂} ↦ by
      change e e₁ = e e₂ ↔ e₁ = e₂
      exact e.apply_eq_iff_eq)
    (fun {_ _} ↦ Iff.rfl)

@[simp]
theorem twoMoveBothAut_apply (α : Equiv.Perm Bool) (ev : twoMoveBiES.Event) :
    twoMoveBothAut α ev = ⟨α ev.side, ev.kind⟩ :=
  rfl

/-- Uniformity structure on `Strategy.id twoMoveBiGame` whose maps swap both negative and positive
moves and respond with nontrivial positive index `α⁻¹`. -/
def twoMoveBiUnif : Uniformity (Strategy.id twoMoveBiGame) where
  map := fun α ↦
    { toHom := (twoMoveBothAut α).hom
      posIndex := fun _ ↦ (α⁻¹ : Equiv.Perm Bool)
      comm := fun _ ⟨s, k⟩ _ ↦ by
        let α' : Equiv.Perm Bool := α
        cases k with
        | neg => rfl
        | pos =>
          change (⟨α'⁻¹ (α' s), .pos⟩ : SwapEvent) = ⟨s, .pos⟩
          simp }
  unit := fun x ↦ by
    let x' : Config twoMoveBiES := x
    change ((1 : Equiv.Perm Bool)⁻¹, (twoMoveBothAut 1).hom.mapConfig x') = (1, x')
    refine Prod.ext inv_one (Config.ext (Set.ext fun ev ↦ ?_))
    simp only [EventStructure.Hom.mem_mapConfig_iff, EventStructure.Aut.coe_hom,
      twoMoveBothAut_apply, Equiv.Perm.one_apply]
    exact ⟨fun ⟨e, he, h⟩ ↦ h ▸ he, fun he ↦ ⟨ev, he, rfl⟩⟩
  assoc := fun α' α x ↦ by
    let α₁ : Equiv.Perm Bool := α'
    let α₀ : Equiv.Perm Bool := α
    let x' : Config twoMoveBiES := x
    change ((α₁ * α₀)⁻¹, (twoMoveBothAut (α₁ * α₀)).hom.mapConfig x') =
      let r := GroupDistLaw.trivial (Equiv.Perm Bool) (Equiv.Perm Bool) (α₁, α₀⁻¹)
      (r.1 * r.2⁻¹, (twoMoveBothAut r.2).hom.mapConfig ((twoMoveBothAut α₀).hom.mapConfig x'))
    rw [GroupDistLaw.trivial_apply]
    dsimp only
    rw [mul_inv_rev]
    refine Prod.ext rfl (Config.ext (Set.ext fun ev ↦ ?_))
    simp only [EventStructure.Hom.mem_mapConfig_iff]
    constructor
    · rintro ⟨t, ht, heq⟩
      exact ⟨(twoMoveBothAut α₀).hom t, ⟨t, ht, rfl⟩, heq⟩
    · rintro ⟨u, ⟨t, ht, hu⟩, heq⟩
      refine ⟨t, ht, ?_⟩
      rw [← hu] at heq
      exact heq

/-- A uniform strategy on `twoMoveBiGame` with nontrivial positive response `α⁻¹`. -/
def twoMoveBiUniformStrat : UniformStrategy twoMoveBiGame :=
  ⟨Strategy.id twoMoveBiGame, twoMoveBiUnif⟩

private lemma permBool_eq_one_or_swap (σ : Equiv.Perm Bool) :
    σ = 1 ∨ σ = Equiv.swap false true := by
  by_cases h : σ false = false
  · left
    have ht : σ true = true := by
      rcases Bool.dichotomy (σ true) with hf | ht
      · exact False.elim (Bool.false_ne_true (σ.injective (h.trans hf.symm)))
      · exact ht
    ext b
    cases b <;> [exact h; exact ht]
  · right
    have hf : σ false = true := Bool.eq_true_of_not_eq_false h
    have ht : σ true = false := by
      rcases Bool.dichotomy (σ true) with ht' | ht'
      · exact ht'
      · exact False.elim (Bool.false_ne_true (σ.injective (hf.trans ht'.symm)))
    ext b
    cases b <;> [exact hf; exact ht]

private lemma permBool_mul_comm (a b : Equiv.Perm Bool) : a * b = b * a := by
  rcases permBool_eq_one_or_swap a with rfl | rfl <;>
    rcases permBool_eq_one_or_swap b with rfl | rfl <;> simp

/-- A non-identity weak endomorphism of `twoMoveBiUniformStrat` swapping the two positive moves.
-/
def twoMoveBiEndo : twoMoveBiUniformStrat ⟶ twoMoveBiUniformStrat where
  toWeakMap :=
    { toHom := (twoMoveBiGame.posAct (Equiv.swap false true)).hom
      posIndex := fun _ ↦ (Equiv.swap false true : Equiv.Perm Bool)
      comm := fun _ ⟨s, k⟩ _ ↦ by
        cases k with
        | neg => rfl
        | pos =>
          change (⟨Equiv.swap false true (Equiv.swap false true s), .pos⟩ : SwapEvent) =
            ⟨s, .pos⟩
          simp }
  comm := fun α x ↦ by
    let α' : Equiv.Perm Bool := α
    let β : Equiv.Perm Bool := Equiv.swap false true
    let x' : Config twoMoveBiES := x
    change let r₁ := (β, (twoMoveBiGame.posAct β).hom.mapConfig x')
      let r₂ := GroupDistLaw.trivial (Equiv.Perm Bool) (Equiv.Perm Bool) (α', r₁.1)
      let r₃ := ((r₂.2)⁻¹, (twoMoveBothAut r₂.2).hom.mapConfig r₁.2)
      let s₁ := (α'⁻¹, (twoMoveBothAut α').hom.mapConfig x')
      let s₂ := (β, (twoMoveBiGame.posAct β).hom.mapConfig s₁.2)
      (r₂.1 * r₃.1, r₃.2) = (s₁.1 * s₂.1, s₂.2)
    dsimp only
    rw [GroupDistLaw.trivial_apply]
    refine Prod.ext (permBool_mul_comm β α'⁻¹) (Config.ext (Set.ext fun ev ↦ ?_))
    have hperm : ∀ e : twoMoveBiES.Event,
        (twoMoveBothAut α').hom ((twoMoveBiGame.posAct β).hom e) =
          (twoMoveBiGame.posAct β).hom ((twoMoveBothAut α').hom e) := by
      rintro ⟨t, kt⟩
      cases kt with
      | neg => rfl
      | pos =>
        change (⟨α' (β t), .pos⟩ : SwapEvent) = ⟨β (α' t), .pos⟩
        exact congrArg (SwapEvent.mk · .pos)
          (DFunLike.congr_fun (permBool_mul_comm α' β) t)
    constructor
    · rintro ⟨u, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨(twoMoveBothAut α').hom t, ⟨t, ht, rfl⟩, (hperm t).symm⟩
    · rintro ⟨u, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨(twoMoveBiGame.posAct β).hom t, ⟨t, ht, rfl⟩, hperm t⟩

/-- `twoMoveBiUniformStrat` has a nontrivial positive response `posIndex ≠ 1` and admits a
non-identity endomorphism `twoMoveBiEndo ≠ 𝟙 _`. -/
theorem exists_nontrivial_uniformStrategy_and_hom :
    ((twoMoveBiUniformStrat.phiMap (Equiv.swap false true)).posIndex
        (Config.empty twoMoveBiUniformStrat.es) ≠ 1) ∧
      (twoMoveBiEndo ≠ (CategoryTheory.CategoryStruct.id twoMoveBiUniformStrat :
        twoMoveBiUniformStrat ⟶ twoMoveBiUniformStrat)) := by
  refine ⟨?_, ?_⟩
  · intro h
    let h' : (Equiv.swap false true : Equiv.Perm Bool)⁻¹ = 1 := h
    have hf := DFunLike.congr_fun h' false
    simp at hf
  · intro h
    let e0 : twoMoveBiUniformStrat.toStrategy.es.Event := (⟨false, .pos⟩ : SwapEvent)
    have h' := congrArg (fun (f : twoMoveBiUniformStrat ⟶ twoMoveBiUniformStrat) ↦ f e0) h
    change (⟨true, .pos⟩ : SwapEvent) = (⟨false, .pos⟩ : SwapEvent) at h'
    have hside := congrArg SwapEvent.side h'
    exact Bool.false_ne_true hside.symm

end Benchmark

end Papers.arxiv_2212_07976
