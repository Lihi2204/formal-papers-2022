module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Van Belle, "A categorical proof of
   the Carath\'eodory extension theorem", arXiv:2210.01720, https://arxiv.org/abs/2210.01720.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.CompleteLattice
public import Papers.arxiv_2210_01720.ErrataCounterexamples
public import Papers.arxiv_2210_01720.Extensions
public import Papers.arxiv_2210_01720.FiniteOuterPremeasures
public import Papers.arxiv_2210_01720.OuterPremeasures

import Mathlib.Data.Rat.Encodable
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The Carathéodory Extension Theorem (`arXiv:2210.01720`, Section 7)

Formalization of Section 7 of Ruben Van Belle, *"A categorical proof of the Carathéodory
extension theorem"* (`arXiv:2210.01720`), deriving the Carathéodory extension theorem and its
universal property from right extensions of transformations along `ι : F_ℬ → F_{σ(ℬ)}`, together
with a bridge to Mathlib's `MeasureTheory.Measure`, objectwise proper left extensions of colax
`Σ`-transformations, the counterexample showing left Carathéodory extensions need not exist, and
uniqueness of extensions for finite premeasures via the `π`-`λ` theorem. All results are proved
under standard Lean axioms.

## Main declarations
- `caratheodoryIncl`, `Premeasure.restrict`: strict inclusion `ι : F_ℬ → F_{σ(ℬ)}` (full and
  faithful on components) and restriction of premeasures `M(X, 𝒞) →o M(X, ℬ)`.
- `partSigmaTransOrderIsoOne`, `caratheodory_sigmaRan_one`: Proposition 7.1, identifying
  `[F_ℬ, G]^Σ` with zero-preserving order homomorphisms `F_ℬ 1 →o G 1` and showing
  `(Ran_ι τ)_1 = Ran_{ι_1} τ_1`.
- `caratheodory_laxRan_app_obj`, `caratheodory_isProperRightExtension_laxRan`: Proposition 7.2,
  explicit cover-infimum formula and properness for `Ran_ι` on lax `Σ`-transformations.
- `caratheodoryStrictRan`, `gc_caratheodoryStrictRestrict_strictRan`,
  `caratheodory_strictRan_isRightExtension`, `caratheodory_strictRan_isProper`: Theorem 7.3,
  existence and properness of right extensions of strict transformations along `ι`.
- `caratheodoryPremeasureRan`, `gc_premeasureRestrict_caratheodoryRan`,
  `caratheodory_premeasure_isProperRightExtension`, `caratheodory_premeasure_extension`,
  `sigmaPremeasureOrderIsoMeasure`, `caratheodory_extension_theorem`: Theorem 7.4 (Carathéodory
  extension theorem) on `Premeasure` and Mathlib's canonical `MeasureTheory.Measure`.
- `caratheodoryColaxLan`, `caratheodory_colaxLan_exists_objectwise_proper`: Proposition 7.5,
  existence, objectwiseness, and properness of left extensions of colax `Σ`-transformations.
- `ratInftyPremeasure`, `example76_no_left_extension`, `example76_no_left_extension_measure`:
  Example 7.6, non-existence of a left Carathéodory extension for the `{0, ∞}`-valued premeasure
  on the algebra of rational half-open intervals.
- `finite_premeasure_unique_extension`, `finite_premeasure_unique_premeasure_extension`:
  Remark 7.7, uniqueness of the measure extension of a finite premeasure via the `π`-`λ` theorem.

## Source correspondence
- Ruben Van Belle, *"A categorical proof of the Carathéodory extension theorem"*,
  `arXiv:2210.01720`, Section 7 (Propositions 7.1, 7.2, 7.5; Theorems 7.3, 7.4; Example 7.6;
  Remark 7.7).

## Source notes
- In Proposition 7.1, because `∅ ⇀ 1` lies in `Σ`, `[F_ℬ, G]^Σ` is order-isomorphic to the
  subposet of `F_ℬ 1 →o G 1` sending the empty partial indicator to `0`; since `Ran_{ι_1} τ_1`
  automatically vanishes on `∅`, `(Ran_ι τ)_1 = Ran_{ι_1} τ_1` holds unconditionally.
- In Proposition 7.5, `(partF X).map f` admits no left adjoint for non-surjective `f ∈ Σ`
  (see `erratum4_partF_no_leftAdjoint_of_inj`); the proposition itself holds unconditionally and
  is proved directly from the pointwise left Kan extension formula.
- In Remark 7.7, uniqueness of measure extensions holds for finite premeasures, while existence
  of a left Carathéodory extension does not hold in general (see
  `erratum5_finite_premeasure_no_leftExtension`).
-/

public section

namespace Papers.arxiv_2210_01720

open CategoryTheory Bicategory Limits Function
open scoped ENNReal MeasureTheory

attribute [local instance] StrictPosetFunctor.instPartialOrder
attribute [local instance] CountableFinSet.countable
attribute [local instance] CountablePreMble.countable
attribute [local instance] CountablePartFinSet.countable
attribute [local instance] CountablePartPreMble.countable
universe u

/-! ### Section 1: The Inclusion `ι : F_ℬ → F_{σ(ℬ)}` and Premeasure Restriction -/

section Setup

variable {X : Type u} {ℬ : Set (Set X)}

private def inclObj (hℬ : MeasureTheory.IsSetAlgebra ℬ) (A : CountablePartPreMble.{u})
    (x : (partF ⟨X, ℬ, hℬ⟩).obj A) :
    (partF ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩).obj A :=
  ⟨x.toFun, fun hS ↦ subset_sigmaAlgebra ℬ (x.preimage_mem hS)⟩

private def inclOrderHom (hℬ : MeasureTheory.IsSetAlgebra ℬ) (A : CountablePartPreMble.{u}) :
    (partF ⟨X, ℬ, hℬ⟩).obj A →o
      (partF ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩).obj A :=
  ⟨inclObj hℬ A, fun _ _ h ↦ h⟩

private lemma inclOrderHom_nat (hℬ : MeasureTheory.IsSetAlgebra ℬ)
    {A B : CountablePartPreMble.{u}} (f : A ⟶ B) (x : (partF ⟨X, ℬ, hℬ⟩).obj A) :
    (partF ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩).map f (inclOrderHom hℬ A x) =
      inclOrderHom hℬ B ((partF ⟨X, ℬ, hℬ⟩).map f x) :=
  PartPreMbleHom.ext fun p b ↦
    (PartPreMbleHom.mem_comp_iff (inclObj hℬ A x) f p b).trans
      (PartPreMbleHom.mem_comp_iff x f p b).symm

/-- The strict transformation `ι : F_ℬ → F_{σ(ℬ)}` induced by the inclusion `ℬ ⊆ σ(ℬ)`. -/
def caratheodoryIncl (hℬ : MeasureTheory.IsSetAlgebra ℬ) :
    StrictTrans
      (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor
      (partF ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩).toStrictPseudofunctor :=
  StrictTrans.ofPoset (inclOrderHom hℬ) (inclOrderHom_nat hℬ)

private lemma caratheodoryIncl_app_obj_eq (hℬ : MeasureTheory.IsSetAlgebra ℬ)
    (A : CountablePartPreMble.{u}) (x : (partF ⟨X, ℬ, hℬ⟩).obj A) :
    ((caratheodoryIncl hℬ).app A).toFunctor.obj x = inclObj hℬ A x :=
  StrictTrans.ofPoset_app_obj (inclOrderHom hℬ) (inclOrderHom_nat hℬ) A x

@[simp]
lemma caratheodoryIncl_app_obj_toFun (hℬ : MeasureTheory.IsSetAlgebra ℬ)
    (A : CountablePartPreMble.{u}) (x : (partF ⟨X, ℬ, hℬ⟩).obj A) :
    (((caratheodoryIncl hℬ).app A).toFunctor.obj x).toFun = x.toFun :=
  congrArg PartPreMbleHom.toFun (caratheodoryIncl_app_obj_eq hℬ A x)

private lemma caratheodoryIncl_hom_le {hℬ : MeasureTheory.IsSetAlgebra ℬ}
    {A : CountablePartPreMble.{u}} {x : (partF ⟨X, ℬ, hℬ⟩).obj A}
    {y : (partF ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩).obj A}
    (f : ((caratheodoryIncl hℬ).app A).toFunctor.obj x ⟶ y) : inclObj hℬ A x ≤ y := by
  let fx : (partF ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩).obj A :=
    ((caratheodoryIncl hℬ).app A).toFunctor.obj x
  have hf : fx ≤ y :=
    @leOfHom ((partF ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩).obj A) _ fx y f
  rwa [show fx = inclObj hℬ A x from caratheodoryIncl_app_obj_eq hℬ A x] at hf

private def caratheodoryIncl_le_hom {hℬ : MeasureTheory.IsSetAlgebra ℬ}
    {A : CountablePartPreMble.{u}} {x : (partF ⟨X, ℬ, hℬ⟩).obj A}
    {y : (partF ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩).obj A}
    (h : inclObj hℬ A x ≤ y) : ((caratheodoryIncl hℬ).app A).toFunctor.obj x ⟶ y :=
  let fx : (partF ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩).obj A :=
    ((caratheodoryIncl hℬ).app A).toFunctor.obj x
  @homOfLE ((partF ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩).obj A) _ fx y
    (by rwa [show fx = inclObj hℬ A x from caratheodoryIncl_app_obj_eq hℬ A x])

/-- Every component functor `ι_A : F_ℬ A ⥤ F_{σ(ℬ)} A` of `caratheodoryIncl` is full. -/
instance instFullCaratheodoryIncl (hℬ : MeasureTheory.IsSetAlgebra ℬ)
    (A : CountablePartPreMble.{u}) :
    ((caratheodoryIncl hℬ).app A).toFunctor.Full where
  map_surjective {x y} f := by
    have hle : inclObj hℬ A x ≤ inclObj hℬ A y := by
      have hf := caratheodoryIncl_hom_le f
      rwa [caratheodoryIncl_app_obj_eq hℬ A y] at hf
    exact ⟨@homOfLE ((partF ⟨X, ℬ, hℬ⟩).obj A) _ x y hle,
      StrictPosetFunctor.catOf_hom_eq _ _⟩

/-- Every component functor `ι_A : F_ℬ A ⥤ F_{σ(ℬ)} A` of `caratheodoryIncl` is faithful. -/
instance instFaithfulCaratheodoryIncl (hℬ : MeasureTheory.IsSetAlgebra ℬ)
    (A : CountablePartPreMble.{u}) :
    ((caratheodoryIncl hℬ).app A).toFunctor.Faithful where
  map_injective _ := StrictPosetFunctor.catOf_hom_eq _ _

lemma caratheodoryIncl_app_partResOne (hℬ : MeasureTheory.IsSetAlgebra ℬ)
    (B : Set X) (hB : B ∈ ℬ) :
    ((caratheodoryIncl hℬ).app onePartObj).toFunctor.obj
      (partResOne (X := ⟨X, ℬ, hℬ⟩) B hB) =
    partResOne (X := ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩)
      B (subset_sigmaAlgebra ℬ hB) := by
  let xB : (partF ⟨X, ℬ, hℬ⟩).obj onePartObj := partResOne (X := ⟨X, ℬ, hℬ⟩) B hB
  refine (caratheodoryIncl_app_obj_eq hℬ onePartObj xB).trans ?_
  refine PartPreMbleHom.ext fun p u ↦ ?_
  exact (mem_partResOne_iff (X := ⟨X, ℬ, hℬ⟩) B hB p u).trans
    (mem_partResOne_iff (X := ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩)
      B (subset_sigmaAlgebra ℬ hB) p u).symm

/-- Restrict a premeasure from a larger set algebra `𝒞` to a subalgebra `ℬ ⊆ 𝒞`. -/
def Premeasure.restrict {𝒞 : Set (Set X)} {hℬ : MeasureTheory.IsSetAlgebra ℬ}
    {h𝒞 : MeasureTheory.IsSetAlgebra 𝒞} (h : ℬ ⊆ 𝒞) :
    Premeasure X h𝒞 →o Premeasure X hℬ where
  toFun μ :=
    { toFun := fun B ↦ μ ⟨B.1, h B.2⟩
      map_empty := μ.map_empty
      m_iUnion := fun B hdisj hU ↦
        μ.m_iUnion (fun n ↦ ⟨(B n).1, h (B n).2⟩) hdisj (h hU) }
  monotone' _ _ hle B := hle ⟨B.1, h B.2⟩

@[simp]
lemma Premeasure.restrict_apply {𝒞 : Set (Set X)} {hℬ : MeasureTheory.IsSetAlgebra ℬ}
    {h𝒞 : MeasureTheory.IsSetAlgebra 𝒞} (h : ℬ ⊆ 𝒞)
    (μ : Premeasure X h𝒞) (B : { s : Set X // s ∈ ℬ }) :
    Premeasure.restrict (hℬ := hℬ) h μ B = μ ⟨B.1, h B.2⟩ := by
  rfl

lemma laxRestrict_caratheodoryIncl_toPartLaxTrans (hℬ : MeasureTheory.IsSetAlgebra ℬ)
    (μ : OuterPremeasure X (isSetAlgebra_sigmaAlgebra ℬ)) :
    LaxSigmaTrans.restrict (caratheodoryIncl hℬ) μ.toPartLaxTrans =
      (μ.restrict (hℬ := hℬ) (subset_sigmaAlgebra ℬ)).toPartLaxTrans := by
  refine LaxSigmaTrans.ext fun A x ↦ funext fun a ↦ ?_
  let x' : (partF ⟨X, ℬ, hℬ⟩).obj A := x
  have h1 := congrFun
    (LaxSigmaTrans.restrict_app_obj (caratheodoryIncl hℬ) μ.toPartLaxTrans A x) a
  have h2 := OuterPremeasure.toPartLaxTrans_app_obj μ A
    (((caratheodoryIncl hℬ).app A).toFunctor.obj x') a
  have h3 := OuterPremeasure.toPartLaxTrans_app_obj
    (μ.restrict (hℬ := hℬ) (subset_sigmaAlgebra ℬ)) A x' a
  rw [h1, h2, h3, OuterPremeasure.restrict_apply]
  congr 1
  exact Subtype.ext (congrArg (fun f : X →. A.carrier ↦ f.preimage {a})
    (caratheodoryIncl_app_obj_toFun hℬ A x'))

lemma strictRestrict_caratheodoryIncl_toPartStrictTrans (hℬ : MeasureTheory.IsSetAlgebra ℬ)
    (μ : Premeasure X (isSetAlgebra_sigmaAlgebra ℬ)) :
    StrictPosetTrans.restrict (caratheodoryIncl hℬ) μ.toPartStrictTrans =
      (Premeasure.restrict (hℬ := hℬ) (subset_sigmaAlgebra ℬ) μ).toPartStrictTrans := by
  refine StrictPosetTrans.ext fun A x ↦ funext fun a ↦ ?_
  let x' : (partF ⟨X, ℬ, hℬ⟩).obj A := x
  have h1 := congrFun
    (StrictPosetTrans.restrict_app_obj (caratheodoryIncl hℬ) μ.toPartStrictTrans A x) a
  have h2 := Premeasure.toPartStrictTrans_app_obj μ A
    (((caratheodoryIncl hℬ).app A).toFunctor.obj x') a
  have h3 := Premeasure.toPartStrictTrans_app_obj
    (Premeasure.restrict (hℬ := hℬ) (subset_sigmaAlgebra ℬ) μ) A x' a
  rw [h1, h2, h3, Premeasure.restrict_apply]
  congr 1
  exact Subtype.ext (congrArg (fun f : X →. A.carrier ↦ f.preimage {a})
    (caratheodoryIncl_app_obj_toFun hℬ A x'))

private lemma partResOne_eq_self {Y : PremeasurableSpace.{u}}
    (x : PartPreMbleHom Y onePartObj.{u}.toPremeasurableSpace) :
    partResOne (X := Y) (x.toFun.preimage {(⟨PUnit.unit⟩ : onePartObj.{u}.carrier)})
      (x.preimage_mem (onePartObj.singleton_mem ⟨PUnit.unit⟩)) = x := by
  refine PartPreMbleHom.ext fun p u ↦
    (mem_partResOne_iff _ _ p u).trans <| (PFun.mem_preimage _ _ _).trans ?_
  refine ⟨fun ⟨v, _, hp⟩ ↦ ?_, fun hp ↦ ⟨u, by cases u; rfl, hp⟩⟩
  cases u; cases v; exact hp

private lemma partResOne_le_iff {Y : PremeasurableSpace.{u}}
    {A B : Set Y.carrier} (hA : A ∈ Y.sets) (hB : B ∈ Y.sets) :
    partResOne (X := Y) A hA ≤ partResOne (X := Y) B hB ↔ A ⊆ B :=
  ⟨fun h p hp ↦ (mem_partResOne_iff B hB p ⟨PUnit.unit⟩).mp
      (h p ⟨PUnit.unit⟩ ((mem_partResOne_iff A hA p ⟨PUnit.unit⟩).mpr hp)),
   fun h p y hp ↦ (mem_partResOne_iff B hB p y).mpr (h ((mem_partResOne_iff A hA p y).mp hp))⟩

private lemma eval_iInf₂ {α : Type u} {ι : Sort*} {κ : ι → Sort*}
    (f : ∀ i, κ i → α → ℝ≥0∞) (a : α) :
    (⨅ (i : ι) (j : κ i), f i j) a = ⨅ (i : ι) (j : κ i), f i j a := by
  rw [iInf_apply]; exact iInf_congr fun i ↦ iInf_apply

private lemma eval_iSup₂ {α : Type u} {ι : Sort*} {κ : ι → Sort*}
    (f : ∀ i, κ i → α → ℝ≥0∞) (a : α) :
    (⨆ (i : ι) (j : κ i), f i j) a = ⨆ (i : ι) (j : κ i), f i j a := by
  rw [iSup_apply]; exact iSup_congr fun i ↦ iSup_apply

end Setup

/-! ### Section 2: Proposition 7.1 -/

section Proposition71

variable {X : Type u} {ℬ : Set (Set X)}

private noncomputable def sigmaTransOfOne (hℬ : MeasureTheory.IsSetAlgebra ℬ)
    (f : (partF ⟨X, ℬ, hℬ⟩).obj onePartObj →o partG.obj onePartObj)
    (hf0 : f (partResOne (X := ⟨X, ℬ, hℬ⟩) ∅ hℬ.empty_mem) ⟨PUnit.unit⟩ = 0) :
    SigmaTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG injPartMorphism where
  app A :=
    { obj := fun x a ↦
        let x' : (partF ⟨X, ℬ, hℬ⟩).obj A := x
        f (partResOne (X := ⟨X, ℬ, hℬ⟩) (x'.toFun.preimage {a})
          (x'.preimage_mem (A.singleton_mem a))) ⟨PUnit.unit⟩
      map := fun {x₁ x₂} h ↦
        @homOfLE (partG.obj A) _ _ _ fun a ↦ by
          let x₁' : (partF ⟨X, ℬ, hℬ⟩).obj A := x₁
          let x₂' : (partF ⟨X, ℬ, hℬ⟩).obj A := x₂
          have hle : x₁' ≤ x₂' := @leOfHom ((partF ⟨X, ℬ, hℬ⟩).obj A) _ x₁' x₂' h
          have hsub : x₁'.toFun.preimage {a} ⊆ x₂'.toFun.preimage {a} := fun p hp ↦ by
            obtain ⟨a', ha', hp'⟩ := (PFun.mem_preimage _ _ _).mp hp
            rw [Set.mem_singleton_iff.mp ha'] at hp'
            exact (PFun.mem_preimage _ _ _).mpr ⟨a, rfl, hle p a hp'⟩
          exact f.monotone ((partResOne_le_iff _ _).mpr hsub) ⟨PUnit.unit⟩
      map_id := fun _ ↦ StrictPosetFunctor.catOf_hom_eq _ _
      map_comp := fun _ _ ↦ StrictPosetFunctor.catOf_hom_eq _ _ }
  strict_mem := fun {A B g} hg x ↦ by
    have hg' := (injPartMorphism_iff g).mp hg
    let x' : (partF ⟨X, ℬ, hℬ⟩).obj A := x
    funext b
    change ∑' a : { a : A.carrier // b ∈ g.toFun a },
        f (partResOne (X := ⟨X, ℬ, hℬ⟩) (x'.toFun.preimage {a.1})
          (x'.preimage_mem (A.singleton_mem a.1))) ⟨PUnit.unit⟩ =
      f (partResOne (X := ⟨X, ℬ, hℬ⟩) ((x'.comp g).toFun.preimage {b})
        ((x'.comp g).preimage_mem (B.singleton_mem b))) ⟨PUnit.unit⟩
    by_cases hex : ∃ a₀ : A.carrier, b ∈ g.toFun a₀
    · obtain ⟨a₀, ha₀⟩ := hex
      rw [tsum_eq_single (⟨a₀, ha₀⟩ : { a : A.carrier // b ∈ g.toFun a })
        fun ⟨_, ha⟩ hne ↦ (hne (Subtype.ext (hg' ha ha₀))).elim]
      have hres : partResOne (X := ⟨X, ℬ, hℬ⟩) (x'.toFun.preimage {a₀})
          (x'.preimage_mem (A.singleton_mem a₀)) =
          partResOne (X := ⟨X, ℬ, hℬ⟩) ((x'.comp g).toFun.preimage {b})
            ((x'.comp g).preimage_mem (B.singleton_mem b)) := by
        refine PartPreMbleHom.ext fun p y ↦ ?_
        rw [mem_partResOne_iff, mem_partResOne_iff, PFun.mem_preimage, PFun.mem_preimage]
        refine ⟨fun ⟨a₁, ha₁, hpa⟩ ↦ ?_, fun ⟨b₁, hb₁, hpb⟩ ↦ ?_⟩
        · rw [Set.mem_singleton_iff.mp ha₁] at hpa
          exact ⟨b, rfl, (PartPreMbleHom.mem_comp_iff x' g p b).mpr ⟨a₀, hpa, ha₀⟩⟩
        · rw [Set.mem_singleton_iff.mp hb₁] at hpb
          obtain ⟨a, hpa, hab⟩ := (PartPreMbleHom.mem_comp_iff x' g p b).mp hpb
          exact ⟨a₀, rfl, hg' hab ha₀ ▸ hpa⟩
      exact congrFun (congrArg f hres) ⟨PUnit.unit⟩
    · have : IsEmpty { a : A.carrier // b ∈ g.toFun a } := ⟨fun ⟨a, ha⟩ ↦ hex ⟨a, ha⟩⟩
      rw [tsum_empty]
      have hempty : (x'.comp g).toFun.preimage {b} = ∅ := by
        ext p; simp only [PFun.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, not_exists]
        rintro b₁ ⟨rfl, hpb⟩
        obtain ⟨a, _, hab⟩ := (PartPreMbleHom.mem_comp_iff x' g p b₁).mp hpb
        exact hex ⟨a, hab⟩
      have hres : partResOne (X := ⟨X, ℬ, hℬ⟩) ((x'.comp g).toFun.preimage {b})
          ((x'.comp g).preimage_mem (B.singleton_mem b)) =
          partResOne (X := ⟨X, ℬ, hℬ⟩) ∅ hℬ.empty_mem :=
        PartPreMbleHom.ext fun p y ↦ by rw [mem_partResOne_iff, mem_partResOne_iff, hempty]
      rw [hres, hf0]

/-- Proposition 7.1 (order isomorphism): `[F_ℬ, G]^Σ` is order-isomorphic to the poset of
order-preserving maps `f : F_ℬ 1 →o G 1` that vanish on the empty partial indicator. -/
noncomputable def partSigmaTransOrderIsoOne (X : Type u) {ℬ : Set (Set X)}
    (hℬ : MeasureTheory.IsSetAlgebra ℬ) :
    SigmaTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG injPartMorphism ≃o
      { f : (partF ⟨X, ℬ, hℬ⟩).obj onePartObj →o partG.obj onePartObj //
          f (partResOne (X := ⟨X, ℬ, hℬ⟩) ∅ hℬ.empty_mem) ⟨PUnit.unit⟩ = 0 } where
  toFun τ :=
    ⟨⟨fun x ↦ (τ.app onePartObj).obj x,
      fun _ _ h ↦ leOfHom ((τ.app onePartObj).map
        (@homOfLE ((partF ⟨X, ℬ, hℬ⟩).obj onePartObj) _ _ _ h))⟩,
     empty_of_sigmaTrans τ⟩
  invFun f := sigmaTransOfOne hℬ f.1 f.2
  left_inv τ := SigmaTrans.ext fun A x ↦ funext fun a ↦ by
    let x' : (partF ⟨X, ℬ, hℬ⟩).obj A := x
    exact eval_of_sigmaTrans τ A x' a
  right_inv f := Subtype.ext <| OrderHom.ext _ _ <| funext fun x ↦ funext fun ⟨⟨⟩⟩ ↦
    congrFun (congrArg f.1 (partResOne_eq_self (Y := ⟨X, ℬ, hℬ⟩) x)) ⟨PUnit.unit⟩
  map_rel_iff' {τ₁ τ₂} := by
    refine ⟨fun h A x a ↦ ?_, fun h x ↦ h onePartObj x⟩
    let x' : (partF ⟨X, ℬ, hℬ⟩).obj A := x
    rw [← eval_of_sigmaTrans τ₁ A x' a, ← eval_of_sigmaTrans τ₂ A x' a]
    exact h (partResOne (X := ⟨X, ℬ, hℬ⟩) (x'.toFun.preimage {a})
      (x'.preimage_mem (A.singleton_mem a))) ⟨PUnit.unit⟩

/-- Proposition 7.1: For any `τ ∈ [F_ℬ, G]^Σ`, its right extension `Ran_ι τ` along
`ι : F_ℬ → F_{σ(ℬ)}` satisfies `(Ran_ι τ)_1 = Ran_{ι_1} (τ_1)`. -/
theorem caratheodory_sigmaRan_one (hℬ : MeasureTheory.IsSetAlgebra ℬ)
    (τ : SigmaTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG injPartMorphism) :
    (sigmaRan partG_preservesSupOn_inj (caratheodoryIncl hℬ) τ).app onePartObj =
      pointwiseRan ((caratheodoryIncl hℬ).app onePartObj).toFunctor (τ.app onePartObj) := by
  let ι := caratheodoryIncl hℬ
  let ran1 := pointwiseRan ((ι.app onePartObj).toFunctor) (τ.app onePartObj)
  let f : (partF ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩).obj onePartObj →o
      partG.obj onePartObj :=
    ⟨fun z ↦ ran1.obj z,
     fun _ _ h ↦ leOfHom (ran1.map
       (@homOfLE ((partF ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩).obj onePartObj)
         _ _ _ h))⟩
  have hf0 : f (partResOne (X := ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩)
      ∅ (isSetAlgebra_sigmaAlgebra ℬ).empty_mem) ⟨PUnit.unit⟩ = 0 := by
    have hcomp := pointwiseRan_comp_of_full ((ι.app onePartObj).toFunctor) (τ.app onePartObj)
      (partResOne (X := ⟨X, ℬ, hℬ⟩) ∅ hℬ.empty_mem)
    rw [caratheodoryIncl_app_partResOne] at hcomp
    change ran1.obj _ ⟨PUnit.unit⟩ = 0
    rw [hcomp]
    exact empty_of_sigmaTrans τ
  let η := sigmaTransOfOne (isSetAlgebra_sigmaAlgebra ℬ) f hf0
  have hη_one : ∀ z, (η.app onePartObj).obj z = ran1.obj z := fun z ↦ funext fun ⟨⟨⟩⟩ ↦
    congrFun (congrArg f (partResOne_eq_self
      (Y := ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩) z)) ⟨PUnit.unit⟩
  have hRight : IsRightExtension (SigmaTrans.restrict ι) τ η := by
    rw [isRightExtension_iff]
    refine ⟨SigmaTrans.le_iff.mpr fun A x a ↦ ?_, fun ζ hζ ↦ SigmaTrans.le_iff.mpr fun A x a ↦ ?_⟩
    · let x' : (partF ⟨X, ℬ, hℬ⟩).obj A := x
      rw [SigmaTrans.restrict_app_obj, ← eval_of_sigmaTrans η A (((ι.app A).toFunctor).obj x') a,
        ← eval_of_sigmaTrans τ A x' a]
      let B := x'.toFun.preimage {a}
      have hB : B ∈ ℬ := x'.preimage_mem (A.singleton_mem a)
      let b₀ : (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor.obj onePartObj :=
        partResOne (X := ⟨X, ℬ, hℬ⟩) B hB
      have hres : partResOne (X := ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩)
          ((((ι.app A).toFunctor).obj x').toFun.preimage {a})
          ((((ι.app A).toFunctor).obj x').preimage_mem (A.singleton_mem a)) =
          ((ι.app onePartObj).toFunctor).obj b₀ := by
        rw [caratheodoryIncl_app_partResOne]
        refine PartPreMbleHom.ext fun p u ↦ ?_
        rw [mem_partResOne_iff, mem_partResOne_iff,
          congrArg (fun g : X →. A.carrier ↦ g.preimage {a})
            (caratheodoryIncl_app_obj_toFun hℬ A x')]
      have h3 := congrFun (congrArg
        (fun z : (partF ⟨X, sigmaAlgebra ℬ,
            isSetAlgebra_sigmaAlgebra ℬ⟩).toStrictPseudofunctor.obj onePartObj ↦
          (η.app onePartObj).obj z) hres) ⟨PUnit.unit⟩
      rw [h3, hη_one]
      exact (congrFun (pointwiseRan_comp_of_full ((ι.app onePartObj).toFunctor)
        (τ.app onePartObj) b₀) ⟨PUnit.unit⟩).le
    · let x' : (partF ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩).obj A := x
      rw [← eval_of_sigmaTrans ζ A x' a, ← eval_of_sigmaTrans η A x' a]
      let z₀ : (partF ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩).toStrictPseudofunctor.obj
          onePartObj :=
        partResOne (X := ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩)
          (x'.toFun.preimage {a}) (x'.preimage_mem (A.singleton_mem a))
      change ((ζ.app onePartObj).obj z₀) ⟨PUnit.unit⟩ ≤ ((η.app onePartObj).obj z₀) ⟨PUnit.unit⟩
      rw [hη_one z₀]
      refine (le_pointwiseRan_iff ((ι.app onePartObj).toFunctor) (τ.app onePartObj)
        (ζ.app onePartObj)).mpr (fun y ↦ ?_) z₀ ⟨PUnit.unit⟩
      have h := SigmaTrans.le_iff.mp hζ onePartObj y
      rwa [SigmaTrans.restrict_app_obj] at h
  have heq : sigmaRan partG_preservesSupOn_inj ι τ = η :=
    (isRightExtension_sigmaRan partG_preservesSupOn_inj ι τ).unique hRight
  rw [heq]
  exact CategoryTheory.Functor.ext hη_one fun _ _ _ ↦ StrictPosetFunctor.catOf_hom_eq _ _

/-- Explicit infimum formula for `(Ran_ι τ)_1(A)` on any `A ∈ σ(ℬ)`. -/
lemma caratheodory_sigmaRan_one_apply (hℬ : MeasureTheory.IsSetAlgebra ℬ)
    (τ : SigmaTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG injPartMorphism)
    (A : Set X) (hA : A ∈ sigmaAlgebra ℬ) :
    ((sigmaRan partG_preservesSupOn_inj (caratheodoryIncl hℬ) τ).app onePartObj).obj
        (partResOne (X := ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩) A hA) ⟨PUnit.unit⟩ =
      ⨅ (B : { s : Set X // s ∈ ℬ }) (_ : A ⊆ B.1),
        ((τ.app onePartObj).obj (partResOne (X := ⟨X, ℬ, hℬ⟩) B.1 B.2)) ⟨PUnit.unit⟩ := by
  let xA : (partF ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩).toStrictPseudofunctor.obj
      onePartObj :=
    partResOne (X := ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩) A hA
  change ((sigmaRan partG_preservesSupOn_inj (caratheodoryIncl hℬ) τ).app onePartObj).obj
    xA ⟨PUnit.unit⟩ = _
  rw [caratheodory_sigmaRan_one hℬ τ]
  refine (congrFun (pointwiseRan_obj ((caratheodoryIncl hℬ).app onePartObj).toFunctor
    (τ.app onePartObj) xA) ⟨PUnit.unit⟩).trans ?_
  refine (eval_iInf₂ (fun (a : (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor.obj onePartObj)
      (_ : xA ⟶ ((caratheodoryIncl hℬ).app onePartObj).toFunctor.obj a) ↦
      ((τ.app onePartObj).obj a : onePartObj.carrier → ℝ≥0∞)) ⟨PUnit.unit⟩).trans ?_
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun B hAB ↦ ?_
    let b : (partF ⟨X, ℬ, hℬ⟩).obj onePartObj := partResOne (X := ⟨X, ℬ, hℬ⟩) B.1 B.2
    let xA' : (partF ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩).obj onePartObj := xA
    let fb : (partF ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩).obj onePartObj :=
      ((caratheodoryIncl hℬ).app onePartObj).toFunctor.obj b
    have hle : xA' ≤ fb := by
      have hfb : fb = partResOne (X := ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩)
          B.1 (subset_sigmaAlgebra ℬ B.2) := caratheodoryIncl_app_partResOne hℬ B.1 B.2
      rw [hfb]; exact (partResOne_le_iff _ _).mpr hAB
    exact iInf₂_le_of_le b (@homOfLE ((partF ⟨X, sigmaAlgebra ℬ,
      isSetAlgebra_sigmaAlgebra ℬ⟩).obj onePartObj) _ xA' fb hle) le_rfl
  · refine le_iInf₂ fun y hy ↦ ?_
    let y' : (partF ⟨X, ℬ, hℬ⟩).obj onePartObj := y
    let B : { s : Set X // s ∈ ℬ } :=
      ⟨y'.toFun.preimage {⟨PUnit.unit⟩}, y'.preimage_mem (onePartObj.singleton_mem ⟨PUnit.unit⟩)⟩
    have hy_eq : partResOne (X := ⟨X, ℬ, hℬ⟩) B.1 B.2 = y' := partResOne_eq_self y'
    let xA' : (partF ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩).obj onePartObj := xA
    let fy : (partF ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩).obj onePartObj :=
      ((caratheodoryIncl hℬ).app onePartObj).toFunctor.obj y'
    have hAB : A ⊆ B.1 := by
      have hle : xA' ≤ fy :=
        @leOfHom ((partF ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩).obj onePartObj)
          _ xA' fy hy
      have hfy : fy = partResOne (X := ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩)
          B.1 (subset_sigmaAlgebra ℬ B.2) := by
        change ((caratheodoryIncl hℬ).app onePartObj).toFunctor.obj y' = _
        rw [← hy_eq]; exact caratheodoryIncl_app_partResOne hℬ B.1 B.2
      rw [hfy] at hle; exact (partResOne_le_iff _ _).mp hle
    exact iInf₂_le_of_le B hAB (congrFun (congrArg (fun z : (partF ⟨X, ℬ, hℬ⟩).obj onePartObj ↦
      ((τ.app onePartObj).obj z : onePartObj.carrier → ℝ≥0∞)) hy_eq) ⟨PUnit.unit⟩).le

end Proposition71

/-! ### Section 3: Proposition 7.2 (Right Extensions of Lax `Σ`-Transformations) -/

section Proposition72

variable {X : Type u} {ℬ : Set (Set X)}

private def disjointify (f : ℕ → Set X) (n : ℕ) : Set X :=
  f n \ ⋃ i ∈ Finset.range n, f i

private lemma disjointify_subset (f : ℕ → Set X) (n : ℕ) : disjointify f n ⊆ f n :=
  Set.sdiff_subset

private lemma disjointify_mem (hℬ : MeasureTheory.IsSetAlgebra ℬ) {f : ℕ → Set X}
    (hf : ∀ n, f n ∈ ℬ) (n : ℕ) : disjointify f n ∈ ℬ :=
  hℬ.sdiff_mem (hf n) (hℬ.biUnion_mem (Finset.range n) fun i _ ↦ hf i)

private lemma disjointify_pairwise_disjoint (f : ℕ → Set X) :
    Pairwise (Disjoint on disjointify f) := by
  intro m n hmn
  wlog hlt : m < n generalizing m n
  · exact (this hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
  exact Set.disjoint_left.mpr fun p hpm hpn ↦
    hpn.2 (Set.mem_biUnion (Finset.mem_range.mpr hlt) hpm.1)

private lemma iUnion_disjointify (f : ℕ → Set X) : (⋃ n, disjointify f n) = ⋃ n, f n := by
  classical
  refine Set.Subset.antisymm (Set.iUnion_mono fun n ↦ disjointify_subset f n) fun p hp ↦ ?_
  have hex : ∃ n, p ∈ f n := Set.mem_iUnion.mp hp
  refine Set.mem_iUnion.mpr ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  simp only [Set.mem_iUnion, Finset.mem_range, not_exists]
  exact fun i hi ↦ Nat.find_min hex hi

private lemma tsum_inv_two_pow_succ : ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) = 1 := by
  have hshift : (fun n : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ (n + 1)) =
      fun n : ℕ ↦ (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ n := funext fun n ↦ pow_succ' _ n
  rw [hshift, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have h1 : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ :=
    ENNReal.sub_eq_of_eq_add (by simp) ENNReal.inv_two_add_inv_two.symm
  rw [h1, inv_inv]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

/-- Proposition 7.2 (explicit formula): For any lax `Σ`-transformation `l ∈ [F_ℬ, G]_l^Σ`,
the right extension `Ran_ι l` along `ι : F_ℬ → F_{σ(ℬ)}` is given by the `ℬ`-cover infimum. -/
theorem caratheodory_laxRan_app_obj (hℬ : MeasureTheory.IsSetAlgebra ℬ)
    (l : LaxSigmaTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG injPartMorphism)
    (A : CountablePartPreMble.{u})
    (x : (partF ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩).obj A) (a : A.carrier) :
    ((laxRan partG_preservesSupOn_inj (caratheodoryIncl hℬ) l).app A).obj x a =
      ⨅ (B_ : ℕ → { s : Set X // s ∈ ℬ })
        (_ : Pairwise (Disjoint on fun n ↦ (B_ n).1))
        (_ : x.toFun.preimage {a} ⊆ ⋃ n, (B_ n).1),
        ∑' n, ((l.app onePartObj).obj (partResOne (X := ⟨X, ℬ, hℬ⟩) (B_ n).1 (B_ n).2))
          ⟨PUnit.unit⟩ := by
  let ι := caratheodoryIncl hℬ
  let τ := sigmaRan partG_preservesSupOn_inj ι (LaxSigmaTrans.forget l)
  let evalτ : { s : Set X // s ∈ sigmaAlgebra ℬ } → ℝ≥0∞ := fun S ↦
    ((τ.app onePartObj).obj
      (partResOne (X := ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩) S.1 S.2)) ⟨PUnit.unit⟩
  let evalL : { s : Set X // s ∈ ℬ } → ℝ≥0∞ := fun B ↦
    ((l.app onePartObj).obj (partResOne (X := ⟨X, ℬ, hℬ⟩) B.1 B.2)) ⟨PUnit.unit⟩
  rw [laxRan_eq_rightAdjointLax_sigmaRan partG_preservesSupOn_inj ι l,
    part_rightAdjointLax_apply τ A x a]
  change (⨅ (A_ : ℕ → { s : Set X // s ∈ sigmaAlgebra ℬ })
    (_ : Pairwise (Disjoint on fun n ↦ (A_ n).1)) (_ : x.toFun.preimage {a} ⊆ ⋃ n, (A_ n).1),
    ∑' n, evalτ (A_ n)) = _
  have hforget_one : ∀ B : { s : Set X // s ∈ ℬ },
      (((LaxSigmaTrans.forget l).app onePartObj).obj
        (partResOne (X := ⟨X, ℬ, hℬ⟩) B.1 B.2)) ⟨PUnit.unit⟩ = evalL B := fun B ↦
    congrFun (LaxSigmaTrans.forget_app_obj l onePartObj
      (partResOne (X := ⟨X, ℬ, hℬ⟩) B.1 B.2)) ⟨PUnit.unit⟩
  refine le_antisymm ?_ ?_
  · refine le_iInf fun B_ ↦ le_iInf fun hdisj ↦ le_iInf fun hcov ↦ ?_
    let A_ : ℕ → { s : Set X // s ∈ sigmaAlgebra ℬ } :=
      fun n ↦ ⟨(B_ n).1, subset_sigmaAlgebra ℬ (B_ n).2⟩
    refine iInf_le_of_le A_ (iInf_le_of_le hdisj
      (iInf_le_of_le hcov (le_of_eq (tsum_congr fun n ↦ ?_))))
    have hcomp := congrFun (congrArg CategoryTheory.Functor.obj
      (caratheodory_sigmaRan_one hℬ (LaxSigmaTrans.forget l)))
      (partResOne (X := ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩) (A_ n).1 (A_ n).2)
    have hfull := pointwiseRan_comp_of_full ((ι.app onePartObj).toFunctor)
      ((LaxSigmaTrans.forget l).app onePartObj)
      (partResOne (X := ⟨X, ℬ, hℬ⟩) (B_ n).1 (B_ n).2)
    rw [caratheodoryIncl_app_partResOne] at hfull
    exact (congrFun (hcomp.trans hfull) ⟨PUnit.unit⟩).trans (hforget_one (B_ n))
  · refine le_iInf fun A_ ↦ le_iInf fun _ ↦ le_iInf fun hcov ↦ ?_
    by_cases htop : (∑' n, evalτ (A_ n)) = ⊤
    · rw [htop]; exact le_top
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hex : ∀ n, ∃ B : { s : Set X // s ∈ ℬ }, (A_ n).1 ⊆ B.1 ∧
          evalL B ≤ evalτ (A_ n) + (ε : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
        intro n
        have hne : evalτ (A_ n) ≠ ⊤ := fun h ↦ htop (tsum_eq_top_of_eq_top ⟨n, h⟩)
        have hpos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (n + 1) :=
          ENNReal.mul_pos (ENNReal.coe_pos.mpr hε).ne' (pow_ne_zero _ (by simp))
        have hlt : (⨅ (B : { s : Set X // s ∈ ℬ }) (_ : (A_ n).1 ⊆ B.1), evalL B) <
            evalτ (A_ n) + (ε : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
          have hrew : (⨅ (B : { s : Set X // s ∈ ℬ }) (_ : (A_ n).1 ⊆ B.1), evalL B) =
              evalτ (A_ n) := by
            rw [show evalτ (A_ n) = _ from
              caratheodory_sigmaRan_one_apply hℬ (LaxSigmaTrans.forget l) (A_ n).1 (A_ n).2]
            exact iInf_congr fun B ↦ iInf_congr fun _ ↦ (hforget_one B).symm
          rw [hrew]; exact ENNReal.lt_add_right hne hpos.ne'
        obtain ⟨B, hB⟩ := iInf_lt_iff.mp hlt
        obtain ⟨hAB, hle⟩ := iInf_lt_iff.mp hB
        exact ⟨B, hAB, le_of_lt hle⟩
      choose B_ hAB hBle using hex
      let D_ : ℕ → { s : Set X // s ∈ ℬ } := fun n ↦
        ⟨disjointify (fun k ↦ (B_ k).1) n, disjointify_mem hℬ (fun k ↦ (B_ k).2) n⟩
      have hD_cov : x.toFun.preimage {a} ⊆ ⋃ n, (D_ n).1 :=
        hcov.trans ((Set.iUnion_mono hAB).trans
          (iUnion_disjointify (fun k ↦ (B_ k).1)).symm.subset)
      have hε_sum : (∑' n : ℕ, (ε : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (n + 1)) = (ε : ℝ≥0∞) := by
        rw [ENNReal.tsum_mul_left, tsum_inv_two_pow_succ, mul_one]
      calc (⨅ (B_ : ℕ → { s : Set X // s ∈ ℬ }) (_ : Pairwise (Disjoint on fun n ↦ (B_ n).1))
              (_ : x.toFun.preimage {a} ⊆ ⋃ n, (B_ n).1), ∑' n, evalL (B_ n))
          ≤ ∑' n, evalL (D_ n) :=
            iInf_le_of_le D_ (iInf_le_of_le (disjointify_pairwise_disjoint _)
              (iInf_le_of_le hD_cov le_rfl))
        _ ≤ ∑' n, evalL (B_ n) :=
            tsum_le_tsum fun n ↦
              mono_of_sigmaTrans l.toSigmaTrans (Subtype.mk_le_mk.mpr (disjointify_subset _ n))
        _ ≤ ∑' n, (evalτ (A_ n) + (ε : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (n + 1)) := tsum_le_tsum hBle
        _ = (∑' n, evalτ (A_ n)) + ∑' n, (ε : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := tsum_add
        _ = (∑' n, evalτ (A_ n)) + ε := by rw [hε_sum]

/-- Proposition 7.2 (properness): The right extension `Ran_ι l` of every lax `Σ`-transformation
`l ∈ [F_ℬ, G]_l^Σ` along `ι : F_ℬ → F_{σ(ℬ)}` is proper. -/
theorem caratheodory_isProperRightExtension_laxRan (hℬ : MeasureTheory.IsSetAlgebra ℬ)
    (l : LaxSigmaTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG injPartMorphism) :
    IsProperRightExtension (LaxSigmaTrans.restrict (caratheodoryIncl hℬ)) l
      (laxRan partG_preservesSupOn_inj (caratheodoryIncl hℬ) l) := by
  refine isProperRightExtension_iff.mpr
    ⟨isRightExtension_laxRan partG_preservesSupOn_inj (caratheodoryIncl hℬ) l, ?_⟩
  refine LaxSigmaTrans.ext fun A x ↦ funext fun a ↦ ?_
  let x' : (partF ⟨X, ℬ, hℬ⟩).obj A := x
  have h1 := congrFun (LaxSigmaTrans.restrict_app_obj (caratheodoryIncl hℬ)
    (laxRan partG_preservesSupOn_inj (caratheodoryIncl hℬ) l) A x) a
  have h2 := caratheodory_laxRan_app_obj hℬ l A
    (((caratheodoryIncl hℬ).app A).toFunctor.obj x') a
  have h3 := part_rightAdjointLax_apply (LaxSigmaTrans.forget l) A x' a
  have h4 : ((rightAdjointLax partG_preservesSupOn_inj (LaxSigmaTrans.forget l)).app A).obj x' a =
      ((l.app A).obj x') a := by rw [rightAdjointLax_forget partG_preservesSupOn_inj l]
  rw [h1, h2, caratheodoryIncl_app_obj_toFun, ← h4, h3]
  exact iInf_congr fun B_ ↦ iInf_congr fun _ ↦ iInf_congr fun _ ↦ tsum_congr fun n ↦
    (congrFun (LaxSigmaTrans.forget_app_obj l onePartObj
      (partResOne (X := ⟨X, ℬ, hℬ⟩) (B_ n).1 (B_ n).2)) ⟨PUnit.unit⟩).symm

end Proposition72

/-! ### Section 4: Theorem 7.3 (Right Extensions of Strict Transformations) -/

section Theorem73

variable {X : Type u} {ℬ : Set (Set X)}

private lemma partNat_map_natToOne_eq {𝒞 : Set (Set X)} {h𝒞 : MeasureTheory.IsSetAlgebra 𝒞}
    (τ : SigmaTrans (partF ⟨X, 𝒞, h𝒞⟩).toStrictPseudofunctor partG injPartMorphism)
    (B : ℕ → { s : Set X // s ∈ 𝒞 }) (hdisj : Pairwise (Disjoint on fun n ↦ (B n).1))
    (hU : (⋃ n, (B n).1) ∈ 𝒞) :
    (partG.map natToOnePart ((τ.app natPartObj).obj (partNatSeqHom (hℬ := h𝒞) B hdisj hU)))
        ⟨PUnit.unit⟩ =
      ∑' n, ((τ.app onePartObj).obj (partResOne (X := ⟨X, 𝒞, h𝒞⟩) (B n).1 (B n).2))
        ⟨PUnit.unit⟩ := by
  let xNat := partNatSeqHom (hℬ := h𝒞) B hdisj hU
  let e : ℕ ≃ { a : natPartObj.{u}.carrier //
      (⟨PUnit.unit⟩ : onePartObj.{u}.carrier) ∈ natToOnePart.{u}.toFun a } :=
    ⟨fun n ↦ ⟨⟨n⟩, mem_natToOnePart_iff _ _⟩, fun a ↦ a.1.down, fun _ ↦ rfl, fun _ ↦ rfl⟩
  change ∑' a : { a : natPartObj.{u}.carrier //
      (⟨PUnit.unit⟩ : onePartObj.{u}.carrier) ∈ natToOnePart.{u}.toFun a },
      ((τ.app natPartObj).obj xNat) a.1 = _
  rw [← Equiv.tsum_eq e]
  refine tsum_congr fun n ↦ ?_
  have hpre : partResOne (X := ⟨X, 𝒞, h𝒞⟩) (xNat.toFun.preimage {⟨n⟩})
      (xNat.preimage_mem (natPartObj.singleton_mem ⟨n⟩)) =
      partResOne (X := ⟨X, 𝒞, h𝒞⟩) (B n).1 (B n).2 :=
    PartPreMbleHom.ext fun p u ↦ by
      rw [mem_partResOne_iff, mem_partResOne_iff, partNatSeqHom_preimage (hℬ := h𝒞) B hdisj hU n]
  exact (eval_of_sigmaTrans τ natPartObj xNat ⟨n⟩).symm.trans
    (congrFun (congrArg ((τ.app onePartObj).obj) hpre) ⟨PUnit.unit⟩)

private noncomputable def outerOfPartLax {𝒞 : Set (Set X)} {h𝒞 : MeasureTheory.IsSetAlgebra 𝒞}
    (l : LaxSigmaTrans (partF ⟨X, 𝒞, h𝒞⟩).toStrictPseudofunctor partG injPartMorphism) :
    OuterPremeasure X h𝒞 where
  toFun B := ((l.app onePartObj).obj (partResOne (X := ⟨X, 𝒞, h𝒞⟩) B.1 B.2)) ⟨PUnit.unit⟩
  mono _ _ hAB := mono_of_sigmaTrans l.toSigmaTrans hAB
  map_empty := empty_of_sigmaTrans l.toSigmaTrans
  subadd B hdisj hU := by
    let xNat := partNatSeqHom (hℬ := h𝒞) B hdisj hU
    have hlax : ((l.app onePartObj).obj (xNat.comp natToOnePart)) ⟨PUnit.unit⟩ ≤
        (partG.map natToOnePart ((l.app natPartObj).obj xNat)) ⟨PUnit.unit⟩ :=
      l.lax natToOnePart xNat ⟨PUnit.unit⟩
    rw [partNat_comp_natToOne (hℬ := h𝒞) B hdisj hU] at hlax
    exact hlax.trans_eq (partNat_map_natToOne_eq l.toSigmaTrans B hdisj hU)

private lemma toPartLaxTrans_outerOfPartLax {𝒞 : Set (Set X)} {h𝒞 : MeasureTheory.IsSetAlgebra 𝒞}
    (l : LaxSigmaTrans (partF ⟨X, 𝒞, h𝒞⟩).toStrictPseudofunctor partG injPartMorphism) :
    (outerOfPartLax l).toPartLaxTrans = l :=
  LaxSigmaTrans.ext fun A x ↦ funext fun a ↦
    (OuterPremeasure.toPartLaxTrans_app_obj (outerOfPartLax l) A x a).trans
      (eval_of_sigmaTrans l.toSigmaTrans A x a)

/-- Commutation of `laxBar` with restriction along `caratheodoryIncl`, deduced from Corollary C.3
(`outerPremeasure_bar_restrict_eq`) and Proposition 6.10 (`strictifyLax_toPartLaxTrans`). -/
lemma caratheodory_restrict_laxBar (hℬ : MeasureTheory.IsSetAlgebra ℬ)
    (l : LaxSigmaTrans
      (partF ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩).toStrictPseudofunctor
      partG injPartMorphism) :
    ColaxSigmaTrans.restrict (caratheodoryIncl hℬ)
      (laxBar partG_preservesNonemptyInfOn_inj
        (part_hasColaxTop ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩) l) =
    laxBar partG_preservesNonemptyInfOn_inj (part_hasColaxTop ⟨X, ℬ, hℬ⟩)
      (LaxSigmaTrans.restrict (caratheodoryIncl hℬ) l) := by
  let μ : OuterPremeasure X (isSetAlgebra_sigmaAlgebra ℬ) := outerOfPartLax l
  rw [← toPartLaxTrans_outerOfPartLax l, laxRestrict_caratheodoryIncl_toPartLaxTrans hℬ μ]
  let μB := μ.restrict (hℬ := hℬ) (subset_sigmaAlgebra ℬ)
  rw [← toColax_strictifyLax partG_preservesNonemptyInfOn_inj _ (part_satisfiesStrictness _)
      μ.toPartLaxTrans,
    ← toColax_strictifyLax partG_preservesNonemptyInfOn_inj _ (part_satisfiesStrictness _)
      μB.toPartLaxTrans,
    strictifyLax_toPartLaxTrans μ, strictifyLax_toPartLaxTrans μB]
  refine ColaxSigmaTrans.ext fun A x ↦ funext fun a ↦ ?_
  let x' : (partF ⟨X, ℬ, hℬ⟩).obj A := x
  have h1 := congrFun (ColaxSigmaTrans.restrict_app_obj (caratheodoryIncl hℬ)
    (StrictPosetTrans.toColax injPartMorphism μ.barPremeasure.toPartStrictTrans) A x) a
  have h2 := congrFun (StrictPosetTrans.toColax_app_obj (S := injPartMorphism)
    μ.barPremeasure.toPartStrictTrans A (((caratheodoryIncl hℬ).app A).toFunctor.obj x')) a
  have h3 := Premeasure.toPartStrictTrans_app_obj μ.barPremeasure A
    (((caratheodoryIncl hℬ).app A).toFunctor.obj x') a
  have h4 := congrFun (StrictPosetTrans.toColax_app_obj (S := injPartMorphism)
    μB.barPremeasure.toPartStrictTrans A x') a
  rw [h1, h2, h3, h4, Premeasure.toPartStrictTrans_app_obj μB.barPremeasure A x' a,
    OuterPremeasure.barPremeasure_apply, OuterPremeasure.barPremeasure_apply]
  have hsub : (⟨(((caratheodoryIncl hℬ).app A).toFunctor.obj x').toFun.preimage {a},
      (((caratheodoryIncl hℬ).app A).toFunctor.obj x').preimage_mem (A.singleton_mem a)⟩ :
      { s : Set X // s ∈ sigmaAlgebra ℬ }) =
      ⟨x'.toFun.preimage {a}, subset_sigmaAlgebra ℬ (x'.preimage_mem (A.singleton_mem a))⟩ :=
    Subtype.ext (congrArg (fun f : X →. A.carrier ↦ f.preimage {a})
      (caratheodoryIncl_app_obj_toFun hℬ A x'))
  rw [hsub]
  exact (outerPremeasure_bar_restrict_eq hℬ μ
    ⟨x'.toFun.preimage {a}, x'.preimage_mem (A.singleton_mem a)⟩).symm

/-- Right extension `Ran_ι : [F_ℬ, G]_s →o [F_{σ(ℬ)}, G]_s` of strict transformations along
`caratheodoryIncl`. -/
noncomputable def caratheodoryStrictRan (hℬ : MeasureTheory.IsSetAlgebra ℬ) :
    StrictPosetTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG →o
      StrictPosetTrans
        (partF ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩).toStrictPseudofunctor partG :=
  strictRan partG_preservesSupOn_inj partG_preservesNonemptyInfOn_inj
    (part_hasColaxTop ⟨X, ℬ, hℬ⟩)
    (part_hasColaxTop ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩)
    (part_satisfiesStrictness ⟨X, ℬ, hℬ⟩)
    (part_satisfiesStrictness ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩)
    (caratheodoryIncl hℬ) (caratheodory_restrict_laxBar hℬ)

/-- Theorem 7.3 (adjunction): `StrictPosetTrans.restrict (caratheodoryIncl hℬ)` is left adjoint
to `caratheodoryStrictRan hℬ`. -/
theorem gc_caratheodoryStrictRestrict_strictRan (hℬ : MeasureTheory.IsSetAlgebra ℬ) :
    GaloisConnection
      (StrictPosetTrans.restrict (G := partG) (caratheodoryIncl hℬ))
      (caratheodoryStrictRan hℬ) :=
  gc_strictRestrict_strictRan partG_preservesSupOn_inj partG_preservesNonemptyInfOn_inj
    (part_hasColaxTop ⟨X, ℬ, hℬ⟩)
    (part_hasColaxTop ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩)
    (part_satisfiesStrictness ⟨X, ℬ, hℬ⟩)
    (part_satisfiesStrictness ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩)
    (caratheodoryIncl hℬ) (caratheodory_restrict_laxBar hℬ)

/-- Theorem 7.3 (existence): Every strict transformation `τ ∈ [F_ℬ, G]_s` admits a right
extension along `caratheodoryIncl`. -/
theorem caratheodory_strictRan_isRightExtension (hℬ : MeasureTheory.IsSetAlgebra ℬ)
    (τ : StrictPosetTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG) :
    IsRightExtension (StrictPosetTrans.restrict (caratheodoryIncl hℬ)) τ
      (caratheodoryStrictRan hℬ τ) :=
  isRightExtension_of_gc (gc_caratheodoryStrictRestrict_strictRan hℬ) τ

/-- Theorem 7.3 (properness): The right extension `caratheodoryStrictRan hℬ τ` of every strict
transformation `τ ∈ [F_ℬ, G]_s` along `caratheodoryIncl` is proper. -/
theorem caratheodory_strictRan_isProper (hℬ : MeasureTheory.IsSetAlgebra ℬ)
    (τ : StrictPosetTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG) :
    IsProperRightExtension (StrictPosetTrans.restrict (caratheodoryIncl hℬ)) τ
      (caratheodoryStrictRan hℬ τ) :=
  isProperRightExtension_strictRan partG_preservesSupOn_inj partG_preservesNonemptyInfOn_inj
    (part_hasColaxTop ⟨X, ℬ, hℬ⟩)
    (part_hasColaxTop ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩)
    (part_satisfiesStrictness ⟨X, ℬ, hℬ⟩)
    (part_satisfiesStrictness ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩)
    (caratheodoryIncl hℬ) (caratheodory_restrict_laxBar hℬ) τ
    (caratheodory_isProperRightExtension_laxRan hℬ (StrictPosetTrans.toLax injPartMorphism τ))

end Theorem73

/-! ### Section 5: Theorem 7.4 (Carathéodory Extension Theorem) and Measure Bridge -/

section Theorem74

variable {X : Type u} {ℬ : Set (Set X)}

private noncomputable def premeasureOfPartStrict {𝒞 : Set (Set X)}
    {h𝒞 : MeasureTheory.IsSetAlgebra 𝒞}
    (τ : StrictPosetTrans (partF ⟨X, 𝒞, h𝒞⟩).toStrictPseudofunctor partG) :
    Premeasure X h𝒞 where
  toFun B := ((τ.app onePartObj).obj (partResOne (X := ⟨X, 𝒞, h𝒞⟩) B.1 B.2)) ⟨PUnit.unit⟩
  map_empty :=
    (congrFun (StrictPosetTrans.toSigma_app_obj (S := injPartMorphism) τ onePartObj
      (partResOne (X := ⟨X, 𝒞, h𝒞⟩) ∅ h𝒞.empty_mem)) ⟨PUnit.unit⟩).symm.trans
      (empty_of_sigmaTrans (StrictPosetTrans.toSigma injPartMorphism τ))
  m_iUnion B hdisj hU := by
    let xNat := partNatSeqHom (hℬ := h𝒞) B hdisj hU
    have hstr : (partG.map natToOnePart ((τ.app natPartObj).obj xNat)) ⟨PUnit.unit⟩ =
        ((τ.app onePartObj).obj (xNat.comp natToOnePart)) ⟨PUnit.unit⟩ :=
      congrFun (τ.strict natToOnePart xNat) ⟨PUnit.unit⟩
    rw [partNat_comp_natToOne (hℬ := h𝒞) B hdisj hU] at hstr
    rw [← hstr, ← StrictPosetTrans.toSigma_app_obj (S := injPartMorphism) τ natPartObj xNat]
    refine (partNat_map_natToOne_eq (StrictPosetTrans.toSigma injPartMorphism τ) B hdisj hU).trans
      (tsum_congr fun n ↦ congrFun (StrictPosetTrans.toSigma_app_obj (S := injPartMorphism) τ
        onePartObj (partResOne (X := ⟨X, 𝒞, h𝒞⟩) (B n).1 (B n).2)) ⟨PUnit.unit⟩)

private lemma toPartStrictTrans_premeasureOfPartStrict {𝒞 : Set (Set X)}
    {h𝒞 : MeasureTheory.IsSetAlgebra 𝒞}
    (τ : StrictPosetTrans (partF ⟨X, 𝒞, h𝒞⟩).toStrictPseudofunctor partG) :
    (premeasureOfPartStrict τ).toPartStrictTrans = τ :=
  StrictPosetTrans.ext fun A x ↦ funext fun a ↦ by
    let x' : (partF ⟨X, 𝒞, h𝒞⟩).obj A := x
    have h0 := Premeasure.toPartStrictTrans_app_obj (premeasureOfPartStrict τ) A x' a
    have h := eval_of_sigmaTrans (StrictPosetTrans.toSigma injPartMorphism τ) A x' a
    have h1 := congrFun (StrictPosetTrans.toSigma_app_obj (S := injPartMorphism) τ onePartObj
      (partResOne (X := ⟨X, 𝒞, h𝒞⟩) (x'.toFun.preimage {a})
        (x'.preimage_mem (A.singleton_mem a)))) ⟨PUnit.unit⟩
    have h2 := congrFun (StrictPosetTrans.toSigma_app_obj (S := injPartMorphism) τ A x) a
    exact h0.trans (h1.symm.trans (h.trans h2))

private lemma toPartStrictTrans_le_iff {𝒞 : Set (Set X)} {h𝒞 : MeasureTheory.IsSetAlgebra 𝒞}
    (μ ν : Premeasure X h𝒞) :
    μ.toPartStrictTrans ≤ ν.toPartStrictTrans ↔ μ ≤ ν := by
  refine ⟨fun h B ↦ ?_, fun h A x a ↦ by
    let x' : (partF ⟨X, 𝒞, h𝒞⟩).obj A := x
    exact (Premeasure.toPartStrictTrans_app_obj μ A x' a).trans_le
      ((h _).trans_eq (Premeasure.toPartStrictTrans_app_obj ν A x' a).symm)⟩
  let xB : (partF ⟨X, 𝒞, h𝒞⟩).obj onePartObj := partResOne (X := ⟨X, 𝒞, h𝒞⟩) B.1 B.2
  have hsub : (⟨xB.toFun.preimage {⟨PUnit.unit⟩},
      xB.preimage_mem (onePartObj.singleton_mem ⟨PUnit.unit⟩)⟩ : { s : Set X // s ∈ 𝒞 }) = B :=
    Subtype.ext (partResOne_preimage (X := ⟨X, 𝒞, h𝒞⟩) B.1 B.2)
  have h1 := (Premeasure.toPartStrictTrans_app_obj μ onePartObj xB ⟨PUnit.unit⟩).symm.trans_le
    ((h onePartObj xB ⟨PUnit.unit⟩).trans_eq
      (Premeasure.toPartStrictTrans_app_obj ν onePartObj xB ⟨PUnit.unit⟩))
  rwa [hsub] at h1

private lemma toPartStrictTrans_injective {𝒞 : Set (Set X)} {h𝒞 : MeasureTheory.IsSetAlgebra 𝒞}
    {μ ν : Premeasure X h𝒞} (h : μ.toPartStrictTrans = ν.toPartStrictTrans) : μ = ν :=
  le_antisymm ((toPartStrictTrans_le_iff μ ν).mp h.le) ((toPartStrictTrans_le_iff ν μ).mp h.ge)

/-- The right Carathéodory extension functor `M(X, ℬ) →o M(X, σ(ℬ))` on premeasures. -/
noncomputable def caratheodoryPremeasureRan (hℬ : MeasureTheory.IsSetAlgebra ℬ) :
    Premeasure X hℬ →o Premeasure X (isSetAlgebra_sigmaAlgebra ℬ) where
  toFun ρ := premeasureOfPartStrict (caratheodoryStrictRan hℬ ρ.toPartStrictTrans)
  monotone' _ _ h := by
    rw [← toPartStrictTrans_le_iff, toPartStrictTrans_premeasureOfPartStrict,
      toPartStrictTrans_premeasureOfPartStrict]
    exact (caratheodoryStrictRan hℬ).monotone ((toPartStrictTrans_le_iff _ _).mpr h)

/-- Restriction `M(X, σ(ℬ)) →o M(X, ℬ)` is left adjoint to `caratheodoryPremeasureRan hℬ`. -/
theorem gc_premeasureRestrict_caratheodoryRan (hℬ : MeasureTheory.IsSetAlgebra ℬ) :
    GaloisConnection
      (Premeasure.restrict (hℬ := hℬ) (h𝒞 := isSetAlgebra_sigmaAlgebra ℬ) (subset_sigmaAlgebra ℬ))
      (caratheodoryPremeasureRan hℬ) := fun μ ρ ↦ by
  have h1 : Premeasure.restrict (hℬ := hℬ) (subset_sigmaAlgebra ℬ) μ ≤ ρ ↔
      StrictPosetTrans.restrict (caratheodoryIncl hℬ) μ.toPartStrictTrans ≤
        ρ.toPartStrictTrans := by
    rw [strictRestrict_caratheodoryIncl_toPartStrictTrans hℬ μ]
    exact (toPartStrictTrans_le_iff _ _).symm
  have h2 : μ ≤ caratheodoryPremeasureRan hℬ ρ ↔
      μ.toPartStrictTrans ≤ caratheodoryStrictRan hℬ ρ.toPartStrictTrans := by
    rw [← toPartStrictTrans_le_iff]
    change μ.toPartStrictTrans ≤ (premeasureOfPartStrict
      (caratheodoryStrictRan hℬ ρ.toPartStrictTrans)).toPartStrictTrans ↔ _
    rw [toPartStrictTrans_premeasureOfPartStrict]
  rw [h1, h2]
  exact gc_caratheodoryStrictRestrict_strictRan hℬ μ.toPartStrictTrans ρ.toPartStrictTrans

/-- Theorem 7.4 (`Premeasure` form, proper right extension): `caratheodoryPremeasureRan hℬ ρ` is
the proper right extension of `ρ` along `Premeasure.restrict`. -/
theorem caratheodory_premeasure_isProperRightExtension (hℬ : MeasureTheory.IsSetAlgebra ℬ)
    (ρ : Premeasure X hℬ) :
    IsProperRightExtension
      (Premeasure.restrict (hℬ := hℬ) (h𝒞 := isSetAlgebra_sigmaAlgebra ℬ) (subset_sigmaAlgebra ℬ))
      ρ (caratheodoryPremeasureRan hℬ ρ) := by
  refine isProperRightExtension_iff.mpr
    ⟨isRightExtension_of_gc (gc_premeasureRestrict_caratheodoryRan hℬ) ρ,
      toPartStrictTrans_injective ?_⟩
  rw [← strictRestrict_caratheodoryIncl_toPartStrictTrans hℬ]
  have htrans : (caratheodoryPremeasureRan hℬ ρ).toPartStrictTrans =
      caratheodoryStrictRan hℬ ρ.toPartStrictTrans :=
    toPartStrictTrans_premeasureOfPartStrict _
  rw [htrans]
  exact (isProperRightExtension_iff.mp
    (caratheodory_strictRan_isProper hℬ ρ.toPartStrictTrans)).2

/-- Theorem 7.4 (`Premeasure` existence form): Every premeasure `ρ` on `(X, ℬ)` extends to a
measure `μ` on `(X, σ(ℬ))` satisfying `μ(B) = ρ(B)` for all `B ∈ ℬ` and the universal property
of the right Carathéodory extension. -/
theorem caratheodory_premeasure_extension (hℬ : MeasureTheory.IsSetAlgebra ℬ)
    (ρ : Premeasure X hℬ) :
    ∃ μ : Premeasure X (isSetAlgebra_sigmaAlgebra ℬ),
      IsProperRightExtension
        (Premeasure.restrict (hℬ := hℬ) (h𝒞 := isSetAlgebra_sigmaAlgebra ℬ)
          (subset_sigmaAlgebra ℬ)) ρ μ ∧
      ∀ B (hB : B ∈ ℬ), μ ⟨B, subset_sigmaAlgebra ℬ hB⟩ = ρ ⟨B, hB⟩ := by
  refine ⟨caratheodoryPremeasureRan hℬ ρ,
    caratheodory_premeasure_isProperRightExtension hℬ ρ, fun B hB ↦ ?_⟩
  exact congrArg (fun ν : Premeasure X hℬ ↦ ν ⟨B, hB⟩)
    (isProperRightExtension_iff.mp (caratheodory_premeasure_isProperRightExtension hℬ ρ)).2

end Theorem74

section MeasureBridge

private noncomputable def sigmaPremeasureToMeasure {X : Type u} {ℬ : Set (Set X)}
    (μ : Premeasure X (isSetAlgebra_sigmaAlgebra ℬ)) :
    @MeasureTheory.Measure X (MeasurableSpace.generateFrom ℬ) :=
  let _ : MeasurableSpace X := MeasurableSpace.generateFrom ℬ
  MeasureTheory.Measure.ofMeasurable
    (fun s hs ↦ μ ⟨s, mem_sigmaAlgebra_iff.mpr hs⟩)
    μ.map_empty
    (fun f hf hdisj ↦
      μ.m_iUnion (fun n ↦ ⟨f n, mem_sigmaAlgebra_iff.mpr (hf n)⟩) hdisj
        (mem_sigmaAlgebra_iff.mpr (MeasurableSet.iUnion hf)))

private lemma sigmaPremeasureToMeasure_apply {X : Type u} {ℬ : Set (Set X)}
    (μ : Premeasure X (isSetAlgebra_sigmaAlgebra ℬ)) (s : Set X) (hs : s ∈ sigmaAlgebra ℬ) :
    sigmaPremeasureToMeasure μ s = μ ⟨s, hs⟩ := by
  let _ : MeasurableSpace X := MeasurableSpace.generateFrom ℬ
  rw [sigmaPremeasureToMeasure]
  exact MeasureTheory.Measure.ofMeasurable_apply s (mem_sigmaAlgebra_iff.mp hs)

/-- Canonical order isomorphism between `Premeasure X (isSetAlgebra_sigmaAlgebra ℬ)` and
Mathlib's `@MeasureTheory.Measure X (MeasurableSpace.generateFrom ℬ)`. -/
noncomputable def sigmaPremeasureOrderIsoMeasure (X : Type u) (ℬ : Set (Set X)) :
    Premeasure X (isSetAlgebra_sigmaAlgebra ℬ) ≃o
      @MeasureTheory.Measure X (MeasurableSpace.generateFrom ℬ) where
  toFun := sigmaPremeasureToMeasure
  invFun ν :=
    let _ : MeasurableSpace X := MeasurableSpace.generateFrom ℬ
    { toFun := fun s ↦ ν s.1
      map_empty := MeasureTheory.measure_empty
      m_iUnion := fun f hdisj _ ↦
        MeasureTheory.measure_iUnion hdisj fun n ↦ mem_sigmaAlgebra_iff.mp (f n).2 }
  left_inv μ := by
    ext s
    exact sigmaPremeasureToMeasure_apply μ s.1 s.2
  right_inv ν := by
    let _ : MeasurableSpace X := MeasurableSpace.generateFrom ℬ
    exact MeasureTheory.Measure.ext fun s hs ↦
      sigmaPremeasureToMeasure_apply _ s (mem_sigmaAlgebra_iff.mpr hs)
  map_rel_iff' {μ₁ μ₂} := by
    let _ : MeasurableSpace X := MeasurableSpace.generateFrom ℬ
    change sigmaPremeasureToMeasure μ₁ ≤ sigmaPremeasureToMeasure μ₂ ↔ μ₁ ≤ μ₂
    rw [MeasureTheory.Measure.le_iff]
    refine ⟨fun h s ↦ ?_, fun h s hs ↦ ?_⟩
    · have h' := h s.1 (mem_sigmaAlgebra_iff.mp s.2)
      rwa [sigmaPremeasureToMeasure_apply μ₁ s.1 s.2,
        sigmaPremeasureToMeasure_apply μ₂ s.1 s.2] at h'
    · rw [sigmaPremeasureToMeasure_apply μ₁ s (mem_sigmaAlgebra_iff.mpr hs),
        sigmaPremeasureToMeasure_apply μ₂ s (mem_sigmaAlgebra_iff.mpr hs)]
      exact h ⟨s, mem_sigmaAlgebra_iff.mpr hs⟩

@[simp]
lemma sigmaPremeasureOrderIsoMeasure_apply {X : Type u} {ℬ : Set (Set X)}
    (μ : Premeasure X (isSetAlgebra_sigmaAlgebra ℬ)) (s : Set X)
    (hs : s ∈ sigmaAlgebra ℬ) :
    sigmaPremeasureOrderIsoMeasure X ℬ μ s = μ ⟨s, hs⟩ :=
  sigmaPremeasureToMeasure_apply μ s hs

@[simp]
lemma sigmaPremeasureOrderIsoMeasure_symm_apply {X : Type u} {ℬ : Set (Set X)}
    (ν : @MeasureTheory.Measure X (MeasurableSpace.generateFrom ℬ))
    (s : { s : Set X // s ∈ sigmaAlgebra ℬ }) :
    (sigmaPremeasureOrderIsoMeasure X ℬ).symm ν s = ν s.1 := by
  rfl

/-- Theorem 7.4 (Carathéodory extension theorem on canonical `MeasureTheory.Measure`):
For any premeasure `ρ` on a premeasurable space `(X, ℬ)`, there exists a measure `μ` on
`(X, σ(ℬ))` extending `ρ` on `ℬ` and characterized by the universal property of the right
Carathéodory extension. -/
theorem caratheodory_extension_theorem {X : Type u} {ℬ : Set (Set X)}
    (hℬ : MeasureTheory.IsSetAlgebra ℬ) (ρ : Premeasure X hℬ) :
    ∃ μ : @MeasureTheory.Measure X (MeasurableSpace.generateFrom ℬ),
      (∀ B (hB : B ∈ ℬ), μ B = ρ ⟨B, hB⟩) ∧
      ∀ ν : @MeasureTheory.Measure X (MeasurableSpace.generateFrom ℬ),
        (∀ B (hB : B ∈ ℬ), ν B ≤ ρ ⟨B, hB⟩) ↔ ν ≤ μ := by
  let μ₀ := caratheodoryPremeasureRan hℬ ρ
  refine ⟨sigmaPremeasureOrderIsoMeasure X ℬ μ₀, fun B hB ↦ ?_, fun ν ↦ ?_⟩
  · rw [sigmaPremeasureOrderIsoMeasure_apply μ₀ B (subset_sigmaAlgebra ℬ hB)]
    exact congrArg (fun η : Premeasure X hℬ ↦ η ⟨B, hB⟩)
      (isProperRightExtension_iff.mp (caratheodory_premeasure_isProperRightExtension hℬ ρ)).2
  · have hgc := gc_premeasureRestrict_caratheodoryRan hℬ
      ((sigmaPremeasureOrderIsoMeasure X ℬ).symm ν) ρ
    have hle : ν ≤ sigmaPremeasureOrderIsoMeasure X ℬ μ₀ ↔
        (sigmaPremeasureOrderIsoMeasure X ℬ).symm ν ≤ μ₀ := by
      rw [← (sigmaPremeasureOrderIsoMeasure X ℬ).map_rel_iff,
        (sigmaPremeasureOrderIsoMeasure X ℬ).apply_symm_apply]
    rw [hle, ← hgc]
    refine ⟨fun h ⟨B, hB⟩ ↦ ?_, fun h B hB ↦ ?_⟩
    · rw [Premeasure.restrict_apply, sigmaPremeasureOrderIsoMeasure_symm_apply]; exact h B hB
    · have h' := h ⟨B, hB⟩
      rwa [Premeasure.restrict_apply, sigmaPremeasureOrderIsoMeasure_symm_apply] at h'

end MeasureBridge

/-! ### Section 6: Proposition 7.5 (Left Extensions of Colax `Σ`-Transformations) -/

section Proposition75

variable {X : Type u} {ℬ : Set (Set X)}

private def emptyPartHom (hℬ : MeasureTheory.IsSetAlgebra ℬ)
    (A : CountablePartPreMble.{u}) :
    (partF ⟨X, ℬ, hℬ⟩).obj A :=
  let f : X →. A.carrier := fun _ ↦ Part.none
  ⟨f, fun {S} _ ↦ by
    have : f.preimage S = ∅ := by
      ext p; simp only [PFun.mem_preimage, Set.mem_empty_iff_false, iff_false, not_exists]
      exact fun a ⟨_, hp⟩ ↦ Part.notMem_none a hp
    rw [this]; exact hℬ.empty_mem⟩

private noncomputable def joinPartFun {A : CountablePartPreMble.{u}}
    (f₁ f₂ : X →. A.carrier) : X →. A.carrier := fun p ↦ by
  classical
  exact ⟨(f₁ p).Dom ∨ (f₂ p).Dom,
    fun h ↦ if h₁ : (f₁ p).Dom then (f₁ p).get h₁ else (f₂ p).get (h.resolve_left h₁)⟩

private lemma mem_joinPartFun_iff {A : CountablePartPreMble.{u}}
    {g f₁ f₂ : X →. A.carrier}
    (h₁ : ∀ p a, a ∈ f₁ p → a ∈ g p) (h₂ : ∀ p a, a ∈ f₂ p → a ∈ g p)
    (p : X) (a : A.carrier) :
    a ∈ joinPartFun f₁ f₂ p ↔ a ∈ f₁ p ∨ a ∈ f₂ p := by
  classical
  change a ∈ (⟨(f₁ p).Dom ∨ (f₂ p).Dom,
    fun h ↦ if h' : (f₁ p).Dom then (f₁ p).get h' else (f₂ p).get (h.resolve_left h')⟩ :
      Part A.carrier) ↔ _
  constructor
  · rintro ⟨hdom, rfl⟩
    by_cases h' : (f₁ p).Dom
    · left; simp only [h', ↓reduceDIte]; exact Part.get_mem h'
    · right; simp only [h', ↓reduceDIte]; exact Part.get_mem (hdom.resolve_left h')
  · rintro (ha₁ | ha₂)
    · have hdom₁ : (f₁ p).Dom := Part.dom_iff_mem.mpr ⟨a, ha₁⟩
      refine ⟨Or.inl hdom₁, ?_⟩
      simp only [hdom₁, ↓reduceDIte]; exact Part.mem_unique (Part.get_mem hdom₁) ha₁
    · have hdom₂ : (f₂ p).Dom := Part.dom_iff_mem.mpr ⟨a, ha₂⟩
      refine ⟨Or.inr hdom₂, ?_⟩
      by_cases h' : (f₁ p).Dom
      · simp only [h', ↓reduceDIte]; exact Part.mem_unique (h₁ p _ (Part.get_mem h')) (h₂ p _ ha₂)
      · simp only [h', ↓reduceDIte]; exact Part.mem_unique (Part.get_mem hdom₂) ha₂

private noncomputable def joinPartHom (hℬ : MeasureTheory.IsSetAlgebra ℬ)
    {A : CountablePartPreMble.{u}}
    {x : (partF ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩).obj A}
    {y₁ y₂ : (partF ⟨X, ℬ, hℬ⟩).obj A}
    (hy₁ : inclObj hℬ A y₁ ≤ x) (hy₂ : inclObj hℬ A y₂ ≤ x) :
    (partF ⟨X, ℬ, hℬ⟩).obj A where
  toFun := joinPartFun y₁.toFun y₂.toFun
  preimage_mem {S} hS := by
    have hpre : (joinPartFun y₁.toFun y₂.toFun).preimage S =
        y₁.toFun.preimage S ∪ y₂.toFun.preimage S := by
      ext p
      rw [PFun.mem_preimage, Set.mem_union, PFun.mem_preimage, PFun.mem_preimage]
      exact ⟨fun ⟨a, ha, h⟩ ↦ ((mem_joinPartFun_iff hy₁ hy₂ p a).mp h).elim
          (fun h₁ ↦ Or.inl ⟨a, ha, h₁⟩) (fun h₂ ↦ Or.inr ⟨a, ha, h₂⟩),
        fun h ↦ h.elim
          (fun ⟨a, ha, h₁⟩ ↦ ⟨a, ha, (mem_joinPartFun_iff hy₁ hy₂ p a).mpr (Or.inl h₁)⟩)
          (fun ⟨a, ha, h₂⟩ ↦ ⟨a, ha, (mem_joinPartFun_iff hy₁ hy₂ p a).mpr (Or.inr h₂)⟩)⟩
    rw [hpre]; exact hℬ.union_mem (y₁.preimage_mem hS) (y₂.preimage_mem hS)

private lemma joinPartHom_spec (hℬ : MeasureTheory.IsSetAlgebra ℬ)
    {A : CountablePartPreMble.{u}}
    {x : (partF ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩).obj A}
    {y₁ y₂ : (partF ⟨X, ℬ, hℬ⟩).obj A}
    (hy₁ : inclObj hℬ A y₁ ≤ x) (hy₂ : inclObj hℬ A y₂ ≤ x) :
    y₁ ≤ joinPartHom hℬ hy₁ hy₂ ∧ y₂ ≤ joinPartHom hℬ hy₁ hy₂ ∧
      inclObj hℬ A (joinPartHom hℬ hy₁ hy₂) ≤ x :=
  ⟨fun p a h ↦ (mem_joinPartFun_iff hy₁ hy₂ p a).mpr (Or.inl h),
   fun p a h ↦ (mem_joinPartFun_iff hy₁ hy₂ p a).mpr (Or.inr h),
   fun p a h ↦ ((mem_joinPartFun_iff hy₁ hy₂ p a).mp h).elim (hy₁ p a) (hy₂ p a)⟩

private lemma map_pointwiseLan_caratheodory (hℬ : MeasureTheory.IsSetAlgebra ℬ)
    (σ : ColaxSigmaTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG injPartMorphism)
    {A B : CountablePartPreMble.{u}} (f : A ⟶ B)
    (x : (partF ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩).obj A) :
    partG.map f
        ((pointwiseLan ((caratheodoryIncl hℬ).app A).toFunctor (σ.app A)).obj x) =
      ⨆ (y : (partF ⟨X, ℬ, hℬ⟩).obj A) (_ : inclObj hℬ A y ≤ x),
        partG.map f ((σ.app A).obj y) := by
  let x₀ : (partF ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩).toStrictPseudofunctor.obj A :=
    x
  let S : Set (partG.obj A) :=
    { p | ∃ y : (partF ⟨X, ℬ, hℬ⟩).obj A, inclObj hℬ A y ≤ x ∧ p = (σ.app A).obj y }
  have hS_sup : (pointwiseLan ((caratheodoryIncl hℬ).app A).toFunctor (σ.app A)).obj x₀ =
      sSup S := by
    rw [pointwiseLan_obj]
    refine le_antisymm (iSup₂_le fun y hy ↦ le_sSup ⟨y, caratheodoryIncl_hom_le hy, rfl⟩)
      (sSup_le ?_)
    rintro _ ⟨y, hy, rfl⟩
    exact le_iSup₂_of_le y (caratheodoryIncl_le_hom hy) le_rfl
  have hS_dir : IsKappaDirected Cardinal.aleph0.{u} S := by
    refine isKappaDirected_aleph0_iff.mpr ⟨⟨(σ.app A).obj (emptyPartHom hℬ A), emptyPartHom hℬ A,
      fun _ a hp ↦ False.elim (Part.notMem_none a hp), rfl⟩, ?_⟩
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
    obtain ⟨h1, h2, hx⟩ := joinPartHom_spec hℬ hy₁ hy₂
    exact ⟨(σ.app A).obj (joinPartHom hℬ hy₁ hy₂), ⟨joinPartHom hℬ hy₁ hy₂, hx, rfl⟩,
      leOfHom ((σ.app A).map (@homOfLE ((partF ⟨X, ℬ, hℬ⟩).obj A) _ _ _ h1)),
      leOfHom ((σ.app A).map (@homOfLE ((partF ⟨X, ℬ, hℬ⟩).obj A) _ _ _ h2))⟩
  change partG.map f ((pointwiseLan ((caratheodoryIncl hℬ).app A).toFunctor (σ.app A)).obj x₀) = _
  rw [hS_sup, (preservesKappaDirectedSup_iff.mp (partG_preservesDirectedSup f)) S hS_dir]
  refine le_antisymm (sSup_le ?_)
    (iSup₂_le fun y hy ↦ le_sSup ⟨(σ.app A).obj y, ⟨y, hy, rfl⟩, rfl⟩)
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  exact le_iSup₂_of_le y hy le_rfl

private def singleValPartHom (hℬ : MeasureTheory.IsSetAlgebra ℬ)
    {A : CountablePartPreMble.{u}} (S : Set X) (hS : S ∈ ℬ) (a₀ : A.carrier) :
    (partF ⟨X, ℬ, hℬ⟩).obj A :=
  let f : X →. A.carrier := fun p ↦ ⟨p ∈ S, fun _ ↦ a₀⟩
  ⟨f, fun {T} _ ↦ by
    by_cases h : a₀ ∈ T
    · have : f.preimage T = S := by
        ext p; rw [PFun.mem_preimage]
        exact ⟨fun ⟨_, _, hp, _⟩ ↦ hp, fun hp ↦ ⟨a₀, h, hp, rfl⟩⟩
      rwa [this]
    · have : f.preimage T = ∅ := by
        ext p; rw [PFun.mem_preimage]; simp only [Set.mem_empty_iff_false, iff_false, not_exists]
        rintro a ⟨haT, _, rfl⟩; exact h haT
      rw [this]; exact hℬ.empty_mem⟩

private lemma map_pointwiseLan_colax_le (hℬ : MeasureTheory.IsSetAlgebra ℬ)
    (σ : ColaxSigmaTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG injPartMorphism)
    {A B : CountablePartPreMble.{u}} (f : A ⟶ B)
    (x : (partF ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩).toStrictPseudofunctor.obj A) :
    partG.map f ((pointwiseLan ((caratheodoryIncl hℬ).app A).toFunctor (σ.app A)).obj x) ≤
      (pointwiseLan ((caratheodoryIncl hℬ).app B).toFunctor (σ.app B)).obj
        (((partF ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩).toStrictPseudofunctor.map
          f).toFunctor.obj x) := by
  let x' : (partF ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩).obj A := x
  rw [map_pointwiseLan_caratheodory hℬ σ f x', pointwiseLan_obj]
  refine iSup₂_le fun y hy ↦ (σ.colax f y).trans ?_
  let fy : (partF ⟨X, ℬ, hℬ⟩).obj B := (partF ⟨X, ℬ, hℬ⟩).map f y
  refine le_iSup₂_of_le fy (caratheodoryIncl_le_hom fun p b hpb ↦ ?_) le_rfl
  obtain ⟨a, hpa, hab⟩ := (PartPreMbleHom.mem_comp_iff y f p b).mp hpb
  exact (PartPreMbleHom.mem_comp_iff x' f p b).mpr ⟨a, hy p a hpa, hab⟩

/-- Direct pointwise left Kan extension `Lan_ι : [F_ℬ, G]_c^Σ →o [F_{σ(ℬ)}, G]_c^Σ` of colax
`Σ`-transformations along `caratheodoryIncl` (avoiding nonexistent left adjoints of
`(partF X).map f` for non-surjective `f ∈ Σ`). -/
noncomputable def caratheodoryColaxLan (hℬ : MeasureTheory.IsSetAlgebra ℬ) :
    ColaxSigmaTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG injPartMorphism →o
      ColaxSigmaTrans
        (partF ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩).toStrictPseudofunctor
        partG injPartMorphism where
  toFun σ :=
    { app := fun A ↦ pointwiseLan ((caratheodoryIncl hℬ).app A).toFunctor (σ.app A)
      strict_mem := fun {A B f} hf x ↦ by
        let ι := caratheodoryIncl hℬ
        have hf' := (injPartMorphism_iff f).mp hf
        let x' : (partF ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩).obj A := x
        refine le_antisymm (map_pointwiseLan_colax_le hℬ σ f x) fun b ↦ ?_
        let xf : (partF ⟨X, sigmaAlgebra ℬ,
            isSetAlgebra_sigmaAlgebra ℬ⟩).toStrictPseudofunctor.obj B := x'.comp f
        change ((pointwiseLan (ι.app B).toFunctor (σ.app B)).obj xf) b ≤
          (partG.map f ((pointwiseLan (ι.app A).toFunctor (σ.app A)).obj x)) b
        refine (congrFun (pointwiseLan_obj (ι.app B).toFunctor (σ.app B) xf) b).trans_le ?_
        refine (eval_iSup₂ (fun (z : (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor.obj B)
            (_ : (ι.app B).toFunctor.obj z ⟶ xf) ↦
            ((σ.app B).obj z : B.carrier → ℝ≥0∞)) b).trans_le ?_
        refine iSup₂_le fun z hz ↦ ?_
        let z' : (partF ⟨X, ℬ, hℬ⟩).obj B := z
        have hle : inclObj hℬ B z' ≤ x'.comp f := caratheodoryIncl_hom_le hz
        by_cases hex : ∃ a₀ : A.carrier, b ∈ f.toFun a₀
        · obtain ⟨a₀, ha₀⟩ := hex
          let S := z'.toFun.preimage {b}
          let y := singleValPartHom hℬ (A := A) S (z'.preimage_mem (B.singleton_mem b)) a₀
          have hyx : inclObj hℬ A y ≤ x' := by
            rintro p a ⟨hpS, rfl⟩
            obtain ⟨b₁, hb₁, hpb⟩ := (PFun.mem_preimage _ _ _).mp hpS
            rw [Set.mem_singleton_iff.mp hb₁] at hpb
            obtain ⟨a₁, hpa₁, hab⟩ := (PartPreMbleHom.mem_comp_iff x' f p b).mp (hle p b hpb)
            change a₀ ∈ x'.toFun p
            exact hf' hab ha₀ ▸ hpa₁
          have hy_pre : y.toFun.preimage {a₀} = S := by
            ext p; rw [PFun.mem_preimage]
            exact ⟨fun ⟨_, _, hpS, _⟩ ↦ hpS, fun hpS ↦ ⟨a₀, rfl, hpS, rfl⟩⟩
          have hres : partResOne (X := ⟨X, ℬ, hℬ⟩) (z'.toFun.preimage {b})
              (z'.preimage_mem (B.singleton_mem b)) =
              partResOne (X := ⟨X, ℬ, hℬ⟩) (y.toFun.preimage {a₀})
                (y.preimage_mem (A.singleton_mem a₀)) :=
            PartPreMbleHom.ext fun p u ↦ by rw [mem_partResOne_iff, mem_partResOne_iff, hy_pre]
          have hval : ((σ.app B).obj z') b = ((σ.app A).obj y) a₀ := by
            rw [← eval_of_sigmaTrans σ.toSigmaTrans B z' b,
              ← eval_of_sigmaTrans σ.toSigmaTrans A y a₀, hres]
          rw [hval, partG_map_apply]
          refine le_trans ?_ (le_tsum (f := fun a : { a : A.carrier // b ∈ f.toFun a } ↦
              ((pointwiseLan (ι.app A).toFunctor (σ.app A)).obj x) a.1) ⟨a₀, ha₀⟩)
          refine le_trans ?_ (congrFun (pointwiseLan_obj (ι.app A).toFunctor (σ.app A) x) a₀).ge
          refine le_trans ?_ (eval_iSup₂ (fun (w : (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor.obj A)
              (_ : (ι.app A).toFunctor.obj w ⟶ x) ↦
              ((σ.app A).obj w : A.carrier → ℝ≥0∞)) a₀).ge
          exact le_iSup₂_of_le y (caratheodoryIncl_le_hom hyx) le_rfl
        · have hempty : z'.toFun.preimage {b} = ∅ := by
            ext p; simp only [PFun.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
              iff_false, not_exists]
            rintro b₁ ⟨rfl, hpb⟩
            obtain ⟨a, _, hab⟩ := (PartPreMbleHom.mem_comp_iff x' f p b₁).mp (hle p b₁ hpb)
            exact hex ⟨a, hab⟩
          rw [← eval_of_sigmaTrans σ.toSigmaTrans B z' b]
          have hres : partResOne (X := ⟨X, ℬ, hℬ⟩) (z'.toFun.preimage {b})
              (z'.preimage_mem (B.singleton_mem b)) =
              partResOne (X := ⟨X, ℬ, hℬ⟩) ∅ hℬ.empty_mem :=
            PartPreMbleHom.ext fun p u ↦ by rw [mem_partResOne_iff, mem_partResOne_iff, hempty]
          rw [hres, empty_of_sigmaTrans σ.toSigmaTrans]
          exact zero_le
      colax := fun f x ↦ map_pointwiseLan_colax_le hℬ σ f x }
  monotone' _ _ h := ColaxSigmaTrans.le_iff.mpr fun A x ↦ by
    change (pointwiseLan ((caratheodoryIncl hℬ).app A).toFunctor _).obj x ≤
      (pointwiseLan ((caratheodoryIncl hℬ).app A).toFunctor _).obj x
    rw [pointwiseLan_obj, pointwiseLan_obj]
    exact iSup₂_le fun y hy ↦ (ColaxSigmaTrans.le_iff.mp h A y).trans (le_iSup₂_of_le y hy le_rfl)

private lemma pointwiseLan_partG_obj_eq (hℬ : MeasureTheory.IsSetAlgebra ℬ)
    (σ : ColaxSigmaTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG injPartMorphism)
    (A : CountablePartPreMble.{u})
    (y : (partF ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩).toStrictPseudofunctor.obj A) :
    (((caratheodoryColaxLan hℬ σ).app A).obj y) =
      (@pointwiseLan _ _ _ _ (partG.obj A) (CompleteFibers.instFiberCompleteLattice partG A)
        ((caratheodoryIncl hℬ).app A).toFunctor (σ.app A)).obj y := by
  let i := ((caratheodoryIncl hℬ).app A).toFunctor
  let L₁ := @pointwiseLan _ _ _ _ (partG.obj A) (instCompleteLatticePartG A) i (σ.app A)
  let L₂ := @pointwiseLan _ _ _ _ (partG.obj A)
    (CompleteFibers.instFiberCompleteLattice partG A) i (σ.app A)
  change L₁.obj y = L₂.obj y
  refine le_antisymm ?_ ?_
  · exact (@pointwiseLan_le_iff _ _ _ _ (partG.obj A)
      (instCompleteLatticePartG A) i (σ.app A) L₂).mpr
      ((@pointwiseLan_le_iff _ _ _ _ (partG.obj A)
        (CompleteFibers.instFiberCompleteLattice partG A) i (σ.app A) L₂).mp fun _ ↦ le_rfl) y
  · exact (@pointwiseLan_le_iff _ _ _ _ (partG.obj A)
      (CompleteFibers.instFiberCompleteLattice partG A) i (σ.app A) L₁).mpr
      ((@pointwiseLan_le_iff _ _ _ _ (partG.obj A)
        (instCompleteLatticePartG A) i (σ.app A) L₁).mp fun _ ↦ le_rfl) y

/-- Proposition 7.5: Left extensions along `ι : F_ℬ → F_{σ(ℬ)}` of colax `Σ`-transformations
exist and are objectwise and proper. -/
theorem caratheodory_colaxLan_exists_objectwise_proper (hℬ : MeasureTheory.IsSetAlgebra ℬ)
    (σ : ColaxSigmaTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG injPartMorphism) :
    ∃ η : ColaxSigmaTrans
      (partF ⟨X, sigmaAlgebra ℬ, isSetAlgebra_sigmaAlgebra ℬ⟩).toStrictPseudofunctor
      partG injPartMorphism,
      IsObjectwiseLeftExtension (caratheodoryIncl hℬ) σ.app η.app ∧
      IsProperLeftExtension (ColaxSigmaTrans.restrict (caratheodoryIncl hℬ)) σ η := by
  have hobj : IsObjectwiseLeftExtension (caratheodoryIncl hℬ) σ.app
      (caratheodoryColaxLan hℬ σ).app :=
    (isObjectwiseLeftExtension_iff (caratheodoryIncl hℬ) σ.app
      (caratheodoryColaxLan hℬ σ).app).mpr (pointwiseLan_partG_obj_eq hℬ σ)
  exact ⟨caratheodoryColaxLan hℬ σ, hobj, hobj.isProperLeftExtension_colax⟩

end Proposition75

/-! ### Section 7: Example 7.6 (Non-Existence of Left Carathéodory Extensions) -/

section Example76

/-- The premeasure on `(ℚ, ratIntervalAlg)` taking value `0` on `∅` and `∞` on every nonempty
set in `ratIntervalAlg`. -/
noncomputable def ratInftyPremeasure : Premeasure ℚ isSetAlgebra_ratIntervalAlg := ⊤

@[simp]
lemma ratInftyPremeasure_apply_empty :
    ratInftyPremeasure ⟨∅, isSetAlgebra_ratIntervalAlg.empty_mem⟩ = 0 :=
  Premeasure.top_apply_of_eq_empty rfl

lemma ratInftyPremeasure_apply_ne_empty {B : { s : Set ℚ // s ∈ ratIntervalAlg }}
    (h : B.1 ≠ ∅) : ratInftyPremeasure B = ⊤ :=
  Premeasure.top_apply_of_ne_empty h

private lemma ratIntervalAlg_infinite {B : Set ℚ} (hB : B ∈ ratIntervalAlg)
    (hne : B.Nonempty) : B.Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  let P : ℕ → Prop := fun n ↦
    ∃ F : Finset ℚ, F.card = n ∧ F.Nonempty ∧ (F : Set ℚ) ∈ ratIntervalAlg
  have hP : ∃ n, P n :=
    ⟨hfin.toFinset.card, hfin.toFinset, rfl, by simpa using hne, by simpa using hB⟩
  classical
  obtain ⟨F, hcard, ⟨x, hxF⟩, hFmem⟩ := Nat.find_spec hP
  obtain ⟨y, hyF, hyx⟩ := ratIntervalAlg_exists_ne hFmem ⟨x, hxF⟩ x
  have hsep : ∃ A ∈ ratIntervalAlg, ¬ (x ∈ A ↔ y ∈ A) := by
    by_contra hno
    push Not at hno
    let m : MeasurableSpace ℚ :=
      { MeasurableSet' := fun S ↦ x ∈ S ↔ y ∈ S
        measurableSet_empty := Iff.rfl
        measurableSet_compl := fun _ h ↦ not_congr h
        measurableSet_iUnion := fun _ hf ↦ by
          simp only [Set.mem_iUnion]; exact exists_congr fun n ↦ hf n }
    have hle : MeasurableSpace.generateFrom ratIntervalAlg ≤ m :=
      MeasurableSpace.generateFrom_le fun A hA ↦ hno A hA
    exact hyx ((hle _ (ratIntervalAlg_sigma_eq_univ {x})).mp rfl)
  obtain ⟨A, hA, hAxy⟩ := hsep
  have hsplit : ∃ C ∈ ratIntervalAlg, x ∈ C ∧ y ∉ C := by
    by_cases hxA : x ∈ A
    · exact ⟨A, hA, hxA, fun hyA ↦ hAxy ⟨fun _ ↦ hyA, fun _ ↦ hxA⟩⟩
    · have hyA : y ∈ A := by_contra fun hyA ↦
        hAxy ⟨fun h ↦ (hxA h).elim, fun h ↦ (hyA h).elim⟩
      exact ⟨Aᶜ, isSetAlgebra_ratIntervalAlg.compl_mem hA, hxA, fun h ↦ h hyA⟩
  obtain ⟨C, hC, hxC, hyC⟩ := hsplit
  let F' : Finset ℚ := F.filter (· ∈ C)
  have hF'_mem : (F' : Set ℚ) ∈ ratIntervalAlg := by
    rw [show (F' : Set ℚ) = (F : Set ℚ) ∩ C by ext q; simp [F']]
    exact isSetAlgebra_ratIntervalAlg.inter_mem hFmem hC
  have hF'_lt : F'.card < Nat.find hP := by
    rw [← hcard]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ F, ?_⟩)
    intro hEq; exact hyC (Finset.mem_filter.mp (hEq ▸ hyF)).2
  exact Nat.find_min hP hF'_lt ⟨F', rfl, ⟨x, Finset.mem_filter.mpr ⟨hxF, hxC⟩⟩, hF'_mem⟩

private noncomputable def ratScaledMeasure (r : ℝ≥0∞) :
    Premeasure ℚ (isSetAlgebra_sigmaAlgebra ratIntervalAlg) where
  toFun S := ∑' _ : S.1, r
  map_empty := tsum_empty
  m_iUnion B hdisj hU := by
    classical
    let U : Set ℚ := ⋃ n, (B n).1
    let e : U ≃ Σ n : ℕ, (B n).1 :=
      { toFun := fun q ↦
          let n := (Set.mem_iUnion.mp q.2).choose
          ⟨n, ⟨q.1, (Set.mem_iUnion.mp q.2).choose_spec⟩⟩
        invFun := fun s ↦ ⟨s.2.1, Set.mem_iUnion.mpr ⟨s.1, s.2.2⟩⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun ⟨n, ⟨q, hq⟩⟩ ↦ by
          have hmem : q ∈ U := Set.mem_iUnion.mpr ⟨n, hq⟩
          set m := (Set.mem_iUnion.mp hmem).choose
          have hmn : m = n := by_contra fun hne ↦
            Set.disjoint_left.mp (hdisj hne) (Set.mem_iUnion.mp hmem).choose_spec hq
          subst hmn; rfl }
    exact (Equiv.tsum_eq e (fun _ : Σ n : ℕ, (B n).1 ↦ r)).trans
      (tsum_sigma' (fun _ : Σ n : ℕ, (B n).1 ↦ r))

private lemma ratScaledMeasure_restrict_eq {r : ℝ≥0∞} (hr : 0 < r) :
    Premeasure.restrict (hℬ := isSetAlgebra_ratIntervalAlg)
      (h𝒞 := isSetAlgebra_sigmaAlgebra ratIntervalAlg)
      (subset_sigmaAlgebra ratIntervalAlg) (ratScaledMeasure r) = ratInftyPremeasure := by
  ext B
  rw [Premeasure.restrict_apply]
  by_cases hne : B.1.Nonempty
  · have : Infinite B.1 := (ratIntervalAlg_infinite B.2 hne).to_subtype
    rw [ratInftyPremeasure_apply_ne_empty hne.ne_empty]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hr.ne'
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hB : B = ⟨∅, isSetAlgebra_ratIntervalAlg.empty_mem⟩ := Subtype.ext hne
    rw [hB, ratInftyPremeasure_apply_empty]
    exact (ratScaledMeasure r).map_empty

/-- Example 7.6 (`Premeasure` form): The `{0, ∞}`-valued premeasure `ratInftyPremeasure` on
`(ℚ, ratIntervalAlg)` admits no left Carathéodory extension along `Premeasure.restrict`. -/
theorem example76_no_left_extension :
    ¬ ∃ μ : Premeasure ℚ (isSetAlgebra_sigmaAlgebra ratIntervalAlg),
      IsLeftExtension
        (Premeasure.restrict (hℬ := isSetAlgebra_ratIntervalAlg)
          (h𝒞 := isSetAlgebra_sigmaAlgebra ratIntervalAlg)
          (subset_sigmaAlgebra ratIntervalAlg))
        ratInftyPremeasure μ := by
  rintro ⟨μ, hleft⟩
  have hprop : IsProperLeftExtension
      (Premeasure.restrict (hℬ := isSetAlgebra_ratIntervalAlg)
        (h𝒞 := isSetAlgebra_sigmaAlgebra ratIntervalAlg)
        (subset_sigmaAlgebra ratIntervalAlg))
      ratInftyPremeasure μ :=
    (isProperLeftExtension_iff_isProperRightExtension hleft
      (isRightExtension_of_gc (gc_premeasureRestrict_caratheodoryRan isSetAlgebra_ratIntervalAlg)
        ratInftyPremeasure)).mpr
      (caratheodory_premeasure_isProperRightExtension isSetAlgebra_ratIntervalAlg
        ratInftyPremeasure)
  have hsingle : ∀ q : ℚ,
      μ ⟨{q}, mem_sigmaAlgebra_iff.mpr (ratIntervalAlg_sigma_eq_univ {q})⟩ = 0 := fun q ↦ by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun r hr _ ↦ ?_) zero_le
    rw [zero_add]
    have hμr : μ ≤ ratScaledMeasure (r : ℝ≥0∞) :=
      (isLeftExtension_iff.mp hleft).2 _
        (by rw [ratScaledMeasure_restrict_eq (ENNReal.coe_pos.mpr hr)])
    have hle := hμr ⟨{q}, mem_sigmaAlgebra_iff.mpr (ratIntervalAlg_sigma_eq_univ {q})⟩
    have hval : ratScaledMeasure (r : ℝ≥0∞)
        ⟨{q}, mem_sigmaAlgebra_iff.mpr (ratIntervalAlg_sigma_eq_univ {q})⟩ = (r : ℝ≥0∞) :=
      tsum_eq_single (⟨q, rfl⟩ : ({q} : Set ℚ)) fun ⟨_, hx⟩ hne ↦ (hne (Subtype.ext hx)).elim
    rwa [hval] at hle
  have huniv_eq : (⋃ q : ℚ, ({q} : Set ℚ)) = Set.univ := by ext q; simp
  have hμ_univ : μ ⟨Set.univ, (isSetAlgebra_sigmaAlgebra ratIntervalAlg).univ_mem⟩ = 0 := by
    have hm := μ.m_iUnion_countable
      (fun q : ℚ ↦ ⟨{q}, mem_sigmaAlgebra_iff.mpr (ratIntervalAlg_sigma_eq_univ {q})⟩)
      (fun _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (huniv_eq ▸ (isSetAlgebra_sigmaAlgebra ratIntervalAlg).univ_mem)
    rw [show (⟨Set.univ, (isSetAlgebra_sigmaAlgebra ratIntervalAlg).univ_mem⟩ :
          { s : Set ℚ // s ∈ sigmaAlgebra ratIntervalAlg }) =
          ⟨⋃ q : ℚ, ({q} : Set ℚ), huniv_eq ▸ (isSetAlgebra_sigmaAlgebra ratIntervalAlg).univ_mem⟩
        from Subtype.ext huniv_eq.symm, hm]
    simp [hsingle]
  have hrest_univ : μ ⟨Set.univ, (isSetAlgebra_sigmaAlgebra ratIntervalAlg).univ_mem⟩ = ⊤ := by
    have hEq := congrArg (fun ν : Premeasure ℚ isSetAlgebra_ratIntervalAlg ↦
      ν ⟨Set.univ, isSetAlgebra_ratIntervalAlg.univ_mem⟩) (isProperLeftExtension_iff.mp hprop).2
    rwa [Premeasure.restrict_apply, ratInftyPremeasure_apply_ne_empty Set.univ_nonempty.ne_empty]
      at hEq
  rw [hμ_univ] at hrest_univ
  exact ENNReal.zero_ne_top hrest_univ

/-- Example 7.6 (`MeasureTheory.Measure` form): `ratInftyPremeasure` admits no left extension in
`@MeasureTheory.Measure ℚ (MeasurableSpace.generateFrom ratIntervalAlg)`. -/
theorem example76_no_left_extension_measure :
    ¬ ∃ μ : @MeasureTheory.Measure ℚ (MeasurableSpace.generateFrom ratIntervalAlg),
      (∀ B (hB : B ∈ ratIntervalAlg), ratInftyPremeasure ⟨B, hB⟩ ≤ μ B) ∧
      ∀ ν : @MeasureTheory.Measure ℚ (MeasurableSpace.generateFrom ratIntervalAlg),
        (∀ B (hB : B ∈ ratIntervalAlg), ratInftyPremeasure ⟨B, hB⟩ ≤ ν B) → μ ≤ ν := by
  rintro ⟨μ, hge, hmin⟩
  refine example76_no_left_extension
    ⟨(sigmaPremeasureOrderIsoMeasure ℚ ratIntervalAlg).symm μ, ?_⟩
  rw [isLeftExtension_iff]
  refine ⟨fun ⟨B, hB⟩ ↦ ?_, fun ν hν ↦ ?_⟩
  · rw [Premeasure.restrict_apply, sigmaPremeasureOrderIsoMeasure_symm_apply]; exact hge B hB
  · have hle : μ ≤ sigmaPremeasureOrderIsoMeasure ℚ ratIntervalAlg ν :=
      hmin (sigmaPremeasureOrderIsoMeasure ℚ ratIntervalAlg ν) fun B hB ↦ by
        rw [sigmaPremeasureOrderIsoMeasure_apply ν B (subset_sigmaAlgebra ratIntervalAlg hB)]
        exact hν ⟨B, hB⟩
    rw [← (sigmaPremeasureOrderIsoMeasure ℚ ratIntervalAlg).map_rel_iff,
      (sigmaPremeasureOrderIsoMeasure ℚ ratIntervalAlg).apply_symm_apply]
    exact hle

end Example76

/-! ### Section 8: Remark 7.7 (Uniqueness of Extensions for Finite Premeasures) -/

section Remark77

variable {X : Type u} {ℬ : Set (Set X)}

/-- Remark 7.7 (`MeasureTheory.Measure` form): Every finite premeasure `ρ` on a premeasurable
space `(X, ℬ)` admits a unique measure extension `μ` on `(X, σ(ℬ))`, proved by the `π`-`λ`
theorem (`MeasureTheory.Measure.ext_of_generateFrom_of_iUnion`).

Note that uniqueness of extensions does not imply existence of a left Carathéodory extension for
finite premeasures (see `erratum5_finite_premeasure_no_leftExtension`). -/
theorem finite_premeasure_unique_extension (hℬ : MeasureTheory.IsSetAlgebra ℬ)
    (ρ : Premeasure X hℬ) (hfin : ρ ⟨Set.univ, hℬ.univ_mem⟩ < ⊤) :
    ∃! μ : @MeasureTheory.Measure X (MeasurableSpace.generateFrom ℬ),
      ∀ B (hB : B ∈ ℬ), μ B = ρ ⟨B, hB⟩ := by
  let _ : MeasurableSpace X := MeasurableSpace.generateFrom ℬ
  obtain ⟨μ, hμ, _⟩ := caratheodory_extension_theorem hℬ ρ
  refine ⟨μ, hμ, fun ν hν ↦ ?_⟩
  exact MeasureTheory.Measure.ext_of_generateFrom_of_iUnion ℬ (fun _ : ℕ ↦ Set.univ) rfl
    (fun s hs t ht _ ↦ hℬ.inter_mem hs ht) (Set.iUnion_const Set.univ) (fun _ ↦ hℬ.univ_mem)
    (fun _ ↦ by rw [hν Set.univ hℬ.univ_mem]; exact hfin.ne)
    (fun s hs ↦ (hν s hs).trans (hμ s hs).symm)

/-- Remark 7.7 (`Premeasure` form): Every finite premeasure `ρ` on `(X, ℬ)` admits a unique
extension `μ : Premeasure X (isSetAlgebra_sigmaAlgebra ℬ)` along `Premeasure.restrict`. -/
theorem finite_premeasure_unique_premeasure_extension (hℬ : MeasureTheory.IsSetAlgebra ℬ)
    (ρ : Premeasure X hℬ) (hfin : ρ ⟨Set.univ, hℬ.univ_mem⟩ < ⊤) :
    ∃! μ : Premeasure X (isSetAlgebra_sigmaAlgebra ℬ),
      Premeasure.restrict (hℬ := hℬ) (h𝒞 := isSetAlgebra_sigmaAlgebra ℬ)
        (subset_sigmaAlgebra ℬ) μ = ρ := by
  obtain ⟨μ, hμ, huniq⟩ := finite_premeasure_unique_extension hℬ ρ hfin
  refine ⟨(sigmaPremeasureOrderIsoMeasure X ℬ).symm μ, ?_, fun ν hν ↦ ?_⟩
  · ext B
    rw [Premeasure.restrict_apply, sigmaPremeasureOrderIsoMeasure_symm_apply]
    exact hμ B.1 B.2
  · have hνm : ∀ B (hB : B ∈ ℬ), sigmaPremeasureOrderIsoMeasure X ℬ ν B = ρ ⟨B, hB⟩ :=
      fun B hB ↦ by
        rw [sigmaPremeasureOrderIsoMeasure_apply ν B (subset_sigmaAlgebra ℬ hB)]
        exact congrArg (fun η : Premeasure X hℬ ↦ η ⟨B, hB⟩) hν
    exact (sigmaPremeasureOrderIsoMeasure X ℬ).injective (by
      rw [huniq (sigmaPremeasureOrderIsoMeasure X ℬ ν) hνm,
        (sigmaPremeasureOrderIsoMeasure X ℬ).apply_symm_apply])

end Remark77

end Papers.arxiv_2210_01720
