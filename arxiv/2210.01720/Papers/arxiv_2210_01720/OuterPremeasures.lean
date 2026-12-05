module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Van Belle, "A categorical proof of
   the Carathéodory extension theorem", arXiv:2210.01720, https://arxiv.org/abs/2210.01720.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_01720.MonadFormula
public import Papers.arxiv_2210_01720.PartPremeasures

import Mathlib.Basic.Countable.Basic
import Mathlib.CategoryTheory.Limits.HasLimits

/-!
# Strictification of Outer and Inner Premeasures

Formalizes the strictification results and explicit join/meet formulas of Section 6 of
`arXiv:2210.01720`: strictness and join formula for `(totalF X, totalG, ∅)`, strictness and
`OuterPremeasure.barPremeasure` for `(partF X, partG, Σ)`, completeness and join formula for
`Premeasure X hℬ`, the explicit cover-infimum formula for `rightAdjointLax` on `Σ`-transformations,
and `InnerPremeasure.underPremeasure` for inner premeasures, all under standard Lean axioms.

## Main declarations
- `instHasCompleteFibersTotalG`, `instHasCompleteFibersPartG`, `partG_preservesSupOn_inj`,
  `partG_preservesNonemptyInfOn_inj`, `part_hasColaxTop`: fiberwise completeness, join/meet
  preservation on injective partial maps, and the colax top transformation.
- `total_satisfiesStrictness`, `total_laxBar_app_obj`, `total_strictifyLax_premeasure_apply`:
  Proposition 6.5 (strictness and join formula on `CountablePreMble`).
- `part_weaklyFinal_laxLiftEqSliceIncl`, `part_satisfiesStrictness`, `part_laxBar_app_obj`,
  `OuterPremeasure.barPremeasure`, `OuterPremeasure.barPremeasure_apply`,
  `strictifyLax_toPartLaxTrans`, `OuterPremeasure.barPremeasure_le_iff`:
  Proposition 6.10 (strictness and `μ̄` formula on `CountablePartPreMble`).
- `premeasureSup`, `premeasure_iSup_isLUB`, `premeasureSup_apply`, `completeLatticePremeasure`:
  Proposition 6.11 (existence and explicit formula for arbitrary joins in `Premeasure X hℬ`).
- `part_rightAdjointLax_apply`: Proposition 6.12 (explicit formula for `R_l σ`).
- `InnerPremeasure.underPremeasure`, `InnerPremeasure.underPremeasure_apply`,
  `strictifyColax_toPartColaxTrans`, `InnerPremeasure.le_underPremeasure_iff`:
  Corollary 6.13 (strictification of inner premeasures to `μ̲`).

## Source correspondence
- Ruben Van Belle, *"A categorical proof of the Carathéodory extension theorem"*,
  `arXiv:2210.01720`, Section 6 (Proposition 6.5, Propositions 6.10–6.12, and Corollary 6.13),
  proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2210_01720

open CategoryTheory Bicategory Limits Function
open scoped ENNReal

attribute [local instance] StrictPosetFunctor.instPartialOrder
attribute [local instance] CountableFinSet.countable
attribute [local instance] CountablePreMble.countable
attribute [local instance] CountablePartFinSet.countable
attribute [local instance] CountablePartPreMble.countable
universe u

/-! ### Section 1: Fiber Completeness and `Σ`-Preservation Infrastructure -/

/-- `totalG` has complete fibers given by the pointwise complete lattice on `A → [0, ∞]`. -/
instance instHasCompleteFibersTotalG : HasCompleteFibers totalG.{u} :=
  HasCompleteFibers.of_supSet totalG fun A s ↦ @isLUB_sSup (A.carrier → ℝ≥0∞) _ s

/-- `partG` has complete fibers given by the pointwise complete lattice on `A → [0, ∞]`. -/
instance instHasCompleteFibersPartG : HasCompleteFibers partG.{u} :=
  HasCompleteFibers.of_supSet partG fun A s ↦ @isLUB_sSup (A.carrier → ℝ≥0∞) _ s

private lemma partG_fiber_iInf_apply {ι : Sort*} (A : CountablePartPreMble.{u})
    (f : ι → partG.obj A) (a : A.carrier) :
    (@iInf (partG.obj A) ι (CompleteFibers.instFiberCompleteLattice partG A).toInfSet f) a =
      ⨅ i, f i a := by
  let f₀ : ι → A.carrier → ℝ≥0∞ := f
  have h1 : @sInf (partG.obj A) (CompleteFibers.instFiberCompleteLattice partG A).toInfSet
      (Set.range f) = sInf (Set.range f₀) :=
    (@isGLB_sInf (partG.obj A)
      (CompleteFibers.instFiberCompleteLattice partG A).toCompleteSemilatticeInf
      (Set.range f)).unique (@isGLB_sInf (A.carrier → ℝ≥0∞) _ (Set.range f₀))
  change (@sInf (partG.obj A) (CompleteFibers.instFiberCompleteLattice partG A).toInfSet
    (Set.range f)) a = _
  rw [h1]
  exact iInf_apply (f := f₀)

private lemma monadSupFormula_total_apply {X : PremeasurableSpace.{u}}
    (τ₀ : SigmaTrans (totalF X).toStrictPseudofunctor totalG
      (MorphismSet.empty CountablePreMble.{u}))
    (A : CountablePreMble.{u}) (x : (totalF X).obj A) (a : A.carrier) :
    monadSupFormula τ₀ A x a =
      ⨆ (B : CountablePreMble.{u}) (g : B ⟶ A) (y : (totalF X).obj B)
        (_ : (totalF X).map g y ≤ x), totalG.map g ((τ₀.app B).obj y) a := by
  let _ := CompleteFibers.instFiberCompleteLattice totalG A
  refine le_antisymm ?_ ?_
  · have hle : monadSupFormula τ₀ A x ≤
        fun b ↦ ⨆ (B : CountablePreMble.{u}) (g : B ⟶ A) (y : (totalF X).obj B)
          (_ : (totalF X).map g y ≤ x), totalG.map g ((τ₀.app B).obj y) b := by
      rw [monadSupFormula_def]
      exact iSup_le fun B ↦ iSup_le fun g ↦ iSup_le fun y ↦ iSup_le fun hgy b ↦
        le_iSup_of_le B <| le_iSup_of_le g <| le_iSup_of_le y <| le_iSup_of_le hgy le_rfl
    exact hle a
  · refine iSup_le fun B ↦ iSup_le fun g ↦ iSup_le fun y ↦ iSup_le fun hgy ↦ ?_
    have hle : totalG.map g ((τ₀.app B).obj y) ≤ monadSupFormula τ₀ A x := by
      rw [monadSupFormula_def]
      exact le_iSup_of_le B <| le_iSup_of_le g <| le_iSup_of_le y <|
        le_iSup (fun _ : (totalF X).map g y ≤ x ↦ totalG.map g ((τ₀.app B).obj y)) hgy
    exact hle a

private lemma monadSupFormula_part_apply {X : PremeasurableSpace.{u}}
    (τ₀ : SigmaTrans (partF X).toStrictPseudofunctor partG injPartMorphism)
    (A : CountablePartPreMble.{u}) (x : (partF X).obj A) (a : A.carrier) :
    monadSupFormula τ₀ A x a =
      ⨆ (B : CountablePartPreMble.{u}) (g : B ⟶ A) (y : (partF X).obj B)
        (_ : (partF X).map g y ≤ x), partG.map g ((τ₀.app B).obj y) a := by
  let _ := CompleteFibers.instFiberCompleteLattice partG A
  refine le_antisymm ?_ ?_
  · have hle : monadSupFormula τ₀ A x ≤
        fun b ↦ ⨆ (B : CountablePartPreMble.{u}) (g : B ⟶ A) (y : (partF X).obj B)
          (_ : (partF X).map g y ≤ x), partG.map g ((τ₀.app B).obj y) b := by
      rw [monadSupFormula_def]
      exact iSup_le fun B ↦ iSup_le fun g ↦ iSup_le fun y ↦ iSup_le fun hgy b ↦
        le_iSup_of_le B <| le_iSup_of_le g <| le_iSup_of_le y <| le_iSup_of_le hgy le_rfl
    exact hle a
  · refine iSup_le fun B ↦ iSup_le fun g ↦ iSup_le fun y ↦ iSup_le fun hgy ↦ ?_
    have hle : partG.map g ((τ₀.app B).obj y) ≤ monadSupFormula τ₀ A x := by
      rw [monadSupFormula_def]
      exact le_iSup_of_le B <| le_iSup_of_le g <| le_iSup_of_le y <|
        le_iSup (fun _ : (partF X).map g y ≤ x ↦ partG.map g ((τ₀.app B).obj y)) hgy
    exact hle a

/-- `partG` preserves all joins along injective premeasurable partial maps. -/
lemma partG_preservesSupOn_inj : PreservesSupOn partG.{u} injPartMorphism where
  map_isLUB {A B f} hf s b hb := by
    have hbeq : b = sSup s := hb.unique (@isLUB_sSup (A.carrier → ℝ≥0∞) _ s)
    rw [hbeq, partG_preservesSup_inj hf s]
    exact @isLUB_sSup (B.carrier → ℝ≥0∞) _ (partG.map f '' s)

/-- `partG` preserves all nonempty meets along injective premeasurable partial maps. -/
lemma partG_preservesNonemptyInfOn_inj : PreservesNonemptyInfOn partG.{u} injPartMorphism where
  map_isGLB {A B f} hf s hs b hb := by
    have hbeq : b = sInf s := hb.unique (@isGLB_sInf (A.carrier → ℝ≥0∞) _ s)
    rw [hbeq, partG_preservesInf_inj hf hs]
    exact @isGLB_sInf (B.carrier → ℝ≥0∞) _ (partG.map f '' s)

/-- The strict transformation of the top premeasure provides a colax top element for
`(partF X, partG, Σ)`. -/
lemma part_hasColaxTop (X : PremeasurableSpace.{u}) :
    HasColaxTop (partF X).toStrictPseudofunctor partG injPartMorphism :=
  HasColaxTop.of_top
    (StrictPosetTrans.toColax injPartMorphism
      (⊤ : Premeasure X.carrier X.isSetAlgebra).toPartStrictTrans)
    (sigmaTrans_le_top_part (hℬ := X.isSetAlgebra))

/-! ### Section 2: Strictness and Join Formula on `CountablePreMble` -/

private lemma total_weaklyFinal_laxLiftEqSliceIncl (X : PremeasurableSpace.{u})
    (A : CountablePreMble.{u}) (x : (totalF X).obj A) :
    WeaklyFinal (laxLiftEqSliceIncl (totalF X) A x) := by
  refine (weaklyFinal_laxLiftEqSliceIncl_iff (totalF X) A x).mpr fun B g y hgy ↦ ?_
  have heq : (totalF X).map g y = x := hgy
  refine ⟨B, g, y, heq, 𝟙 B, ⟨homOfLE (by simp)⟩, ?_⟩
  simp

private lemma total_preservesKappaWidePullbacks (X : PremeasurableSpace.{u}) :
    PreservesKappaWidePullbacks (totalF X) Cardinal.aleph0.{u} := by
  refine preservesKappaWidePullbacks_of_hasLimits (fun I hI ↦ ?_) (fun I hI _ _ _ _ hc x y hxy ↦ ?_)
  · have : Finite I := Cardinal.lt_aleph0_iff_finite.mp hI
    exact CountablePreMble.hasFiniteWidePullbacks I
  · have : Finite I := Cardinal.lt_aleph0_iff_finite.mp hI
    exact totalF_preservesWidePullback X hc x y hxy

private lemma totalG_preservesKappaDirectedSup_fiber {A B : CountablePreMble.{u}} (f : A ⟶ B) :
    @PreservesKappaDirectedSup _ _ (fiberCompleteLattice totalG A) (fiberCompleteLattice totalG B)
      Cardinal.aleph0.{u} (totalG.map f) :=
  preservesKappaDirectedSup_toFiber f (instCompleteLatticeTotalG A) (instCompleteLatticeTotalG B)
    (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)
    (preservesKappaDirectedSup_iff.mpr (totalG_preservesDirectedSup f))

/-- The triple `(totalF X, totalG, ∅)` satisfies the strictness condition. -/
theorem total_satisfiesStrictness (X : PremeasurableSpace.{u}) :
    SatisfiesStrictness (F := (totalF X).toStrictPseudofunctor) (G := totalG)
      (S := MorphismSet.empty CountablePreMble.{u})
      preservesNonemptyInfOn_empty preservesInfOn_empty.hasColaxTop :=
  monadFormula_satisfiesStrictness_empty Cardinal.isRegular_aleph0
    (fun f ↦ totalG_preservesKappaDirectedSup_fiber f)
    (total_weaklyFinal_laxLiftEqSliceIncl X)
    (total_preservesKappaWidePullbacks X)

/-- Explicit join formula for `laxBar` on `(totalF X, totalG, ∅)`. -/
theorem total_laxBar_app_obj (X : PremeasurableSpace.{u})
    (l : LaxSigmaTrans (totalF X).toStrictPseudofunctor totalG
      (MorphismSet.empty CountablePreMble.{u}))
    (A : CountablePreMble.{u}) (x : (totalF X).obj A) :
    ((laxBar preservesNonemptyInfOn_empty preservesInfOn_empty.hasColaxTop l).app A).obj x =
      monadSupFormula (LaxSigmaTrans.forget l) A x :=
  monadFormula_app_obj Cardinal.isRegular_aleph0
    (fun f ↦ totalG_preservesKappaDirectedSup_fiber f)
    (total_weaklyFinal_laxLiftEqSliceIncl X)
    (total_preservesKappaWidePullbacks X) l A x

private abbrev twoTotalSpace : CountablePreMble.{u} :=
  CountablePreMble.ofCofinite (ULift.{u} (Fin 2))

private lemma preimage_fin2_set_mem {X : Type u} {ℬ : Set (Set X)}
    (hℬ : MeasureTheory.IsSetAlgebra ℬ) (g : X → ULift.{u} (Fin 2))
    (h1 : g ⁻¹' {⟨1⟩} ∈ ℬ) (S : Set (ULift.{u} (Fin 2))) : g ⁻¹' S ∈ ℬ := by
  by_cases h0 : (⟨0⟩ : ULift.{u} (Fin 2)) ∈ S <;> by_cases h1S : (⟨1⟩ : ULift.{u} (Fin 2)) ∈ S
  · have : S = Set.univ := by ext ⟨i⟩; fin_cases i <;> simp [h0, h1S]
    simpa [this] using hℬ.univ_mem
  · have : g ⁻¹' S = (g ⁻¹' {⟨1⟩})ᶜ := by
      ext x; rcases hx : g x with ⟨i⟩; fin_cases i <;> simp [hx, h0, h1S]
    rw [this]; exact hℬ.compl_mem h1
  · have : g ⁻¹' S = g ⁻¹' {⟨1⟩} := by
      ext x; rcases hx : g x with ⟨i⟩; fin_cases i <;> simp [hx, h0, h1S]
    rwa [this]
  · have : S = ∅ := by ext ⟨i⟩; fin_cases i <;> simp [h0, h1S]
    simpa [this] using hℬ.empty_mem

private noncomputable def totalIndHom {X : PremeasurableSpace.{u}}
    (S : Set X.carrier) (hS : S ∈ X.sets) :
    PremeasurableHom X twoTotalSpace.{u}.toPremeasurableSpace :=
  let g : X.carrier → ULift.{u} (Fin 2) := fun x ↦ by classical exact if x ∈ S then ⟨1⟩ else ⟨0⟩
  ⟨g, fun {T} _ ↦ by
    classical
    refine preimage_fin2_set_mem X.isSetAlgebra g ?_ T
    have : g ⁻¹' {⟨1⟩} = S := by ext x; by_cases hx : x ∈ S <;> simp [g, hx]
    rwa [this]⟩

private lemma totalIndHom_preimage {X : PremeasurableSpace.{u}}
    (S : Set X.carrier) (hS : S ∈ X.sets) :
    (totalIndHom S hS).toFun ⁻¹' {⟨1⟩} = S := by
  classical
  ext x
  change (if x ∈ S then (⟨1⟩ : ULift.{u} (Fin 2)) else ⟨0⟩) = ⟨1⟩ ↔ x ∈ S
  by_cases hx : x ∈ S <;> simp [hx]

private lemma premeasurableHom_two_eq_iff {X : PremeasurableSpace.{u}}
    {f g : PremeasurableHom X twoTotalSpace.{u}.toPremeasurableSpace} :
    f = g ↔ f.toFun ⁻¹' {⟨1⟩} = g.toFun ⁻¹' {⟨1⟩} := by
  refine ⟨fun h ↦ by subst h; rfl, fun h ↦ PremeasurableHom.ext fun x ↦ ?_⟩
  have hx : f.toFun x = ⟨1⟩ ↔ g.toFun x = ⟨1⟩ := Set.ext_iff.mp h x
  change f.toFun x = g.toFun x
  rcases hf : f.toFun x with ⟨i⟩
  rcases hg : g.toFun x with ⟨j⟩
  rw [hf, hg] at hx
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd (congrArg ULift.down (hx.mpr rfl)) (by decide)
  · exact absurd (congrArg ULift.down (hx.mp rfl)) (by decide)
  · rfl

/-- Explicit formula for the premeasure `μ^{λ̄}` corresponding to the strictification of a lax
transformation `l ∈ [totalF X, totalG]_l`. -/
theorem total_strictifyLax_premeasure_apply {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ}
    (l : LaxSigmaTrans (totalF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor totalG
      (MorphismSet.empty CountablePreMble.{u}))
    (μ : Premeasure X hℬ)
    (hμ : μ.toTotalStrictTrans =
      strictifyLax preservesNonemptyInfOn_empty preservesInfOn_empty.hasColaxTop
        (total_satisfiesStrictness ⟨X, ℬ, hℬ⟩) l)
    (B : { s : Set X // s ∈ ℬ }) :
    μ B =
      ⨆ (A : CountablePreMble.{u}) (S : Set A.carrier) (_ : S ∈ A.sets)
        (y : (totalF ⟨X, ℬ, hℬ⟩).obj A) (_ : y.toFun ⁻¹' S = B.1),
        ∑' a : S, ((l.app A).obj y) a.1 := by
  let τ := strictifyLax preservesNonemptyInfOn_empty preservesInfOn_empty.hasColaxTop
    (total_satisfiesStrictness ⟨X, ℬ, hℬ⟩) l
  let xB : (totalF ⟨X, ℬ, hℬ⟩).obj twoTotalSpace.{u} :=
    totalIndHom (X := ⟨X, ℬ, hℬ⟩) B.1 B.2
  have hμB : μ B = ((τ.app twoTotalSpace).obj xB) ⟨1⟩ := by
    have h1 := Premeasure.toTotalStrictTrans_app_obj μ twoTotalSpace xB ⟨1⟩
    have h2 : ((μ.toTotalStrictTrans.app twoTotalSpace).obj xB) ⟨1⟩ =
        ((τ.app twoTotalSpace).obj xB) ⟨1⟩ :=
      congrFun (congrArg (fun σ ↦ (σ.app twoTotalSpace).obj xB) hμ) ⟨1⟩
    rw [← h2, h1]
    congr 1; exact Subtype.ext (totalIndHom_preimage (X := ⟨X, ℬ, hℬ⟩) B.1 B.2).symm
  have hτbar : ((τ.app twoTotalSpace).obj xB) =
      ((laxBar preservesNonemptyInfOn_empty preservesInfOn_empty.hasColaxTop l).app
        twoTotalSpace).obj xB :=
    calc (τ.app twoTotalSpace).obj xB
        = (((StrictPosetTrans.toColax (MorphismSet.empty CountablePreMble.{u}) τ).app
            twoTotalSpace).obj xB) := (StrictPosetTrans.toColax_app_obj τ twoTotalSpace xB).symm
      _ = _ := by
          rw [toColax_strictifyLax preservesNonemptyInfOn_empty preservesInfOn_empty.hasColaxTop
            (total_satisfiesStrictness ⟨X, ℬ, hℬ⟩) l]
  have hbar : ((τ.app twoTotalSpace).obj xB) =
      monadSupFormula (LaxSigmaTrans.forget l) twoTotalSpace xB := by
    rw [hτbar, total_laxBar_app_obj]
  refine hμB.trans ((congrFun hbar ⟨1⟩).trans
    ((monadSupFormula_total_apply (LaxSigmaTrans.forget l) twoTotalSpace xB ⟨1⟩).trans ?_))
  refine le_antisymm ?_ ?_
  · refine iSup_le fun A ↦ iSup_le fun g ↦ iSup_le fun y ↦ iSup_le fun hgy ↦ ?_
    change (∑' a : { a : A.carrier // g a = ⟨1⟩ },
        (((LaxSigmaTrans.forget l).app A).obj y) a.1) ≤ _
    let S : Set A.carrier := g.toFun ⁻¹' {⟨1⟩}
    have hS : S ∈ A.sets := g.preimage_mem (twoTotalSpace.singleton_mem ⟨1⟩)
    have hpre : y.toFun ⁻¹' S = B.1 := by
      have heq : y.comp g = xB := hgy
      have h1 := (premeasurableHom_two_eq_iff.mp heq).trans
        (totalIndHom_preimage (X := ⟨X, ℬ, hℬ⟩) B.1 B.2)
      ext p
      have hpg : (y.comp g).toFun p = g.toFun (y.toFun p) := PremeasurableHom.comp_apply y g p
      have hp1 : (y.comp g).toFun p = ⟨1⟩ ↔ p ∈ B.1 := Set.ext_iff.mp h1 p
      change g.toFun (y.toFun p) = ⟨1⟩ ↔ p ∈ B.1
      rwa [← hpg]
    refine le_iSup_of_le A <| le_iSup_of_le S <| le_iSup_of_le hS <|
      le_iSup_of_le y <| le_iSup_of_le hpre ?_
    refine le_of_eq (tsum_congr fun a ↦ ?_)
    exact congrFun (LaxSigmaTrans.forget_app_obj l A y) a.1
  · refine iSup_le fun A ↦ iSup_le fun S ↦ iSup_le fun hS ↦ iSup_le fun y ↦ iSup_le fun hpre ↦ ?_
    let g : A ⟶ twoTotalSpace.{u} := totalIndHom (X := A.toPremeasurableSpace) S hS
    have hgy : (totalF ⟨X, ℬ, hℬ⟩).map g y ≤ xB := by
      change y.comp g = xB
      rw [premeasurableHom_two_eq_iff, totalIndHom_preimage (X := ⟨X, ℬ, hℬ⟩) B.1 B.2]
      have hg1 : g.toFun ⁻¹' {⟨1⟩} = S := totalIndHom_preimage (X := A.toPremeasurableSpace) S hS
      ext p
      have hp : (y.comp g).toFun p = g.toFun (y.toFun p) := PremeasurableHom.comp_apply y g p
      change (y.comp g).toFun p = ⟨1⟩ ↔ p ∈ B.1
      rw [hp]
      exact (Set.ext_iff.mp hg1 (y.toFun p)).trans (Set.ext_iff.mp hpre p)
    refine le_iSup_of_le A <| le_iSup_of_le g <| le_iSup_of_le y <| le_iSup_of_le hgy ?_
    change _ ≤ ∑' a : { a : A.carrier // g a = ⟨1⟩ },
        (((LaxSigmaTrans.forget l).app A).obj y) a.1
    let heqv : S ≃ { a : A.carrier // g a = ⟨1⟩ } :=
      { toFun := fun a ↦ ⟨a.1, (Set.ext_iff.mp (totalIndHom_preimage (X := A.toPremeasurableSpace)
          S hS) a.1).mpr a.2⟩
        invFun := fun a ↦ ⟨a.1, (Set.ext_iff.mp (totalIndHom_preimage (X := A.toPremeasurableSpace)
          S hS) a.1).mp a.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hfg : (∑' a : { a : A.carrier // g a = ⟨1⟩ },
        (((LaxSigmaTrans.forget l).app A).obj y) a.1) =
        ∑' a : { a : A.carrier // g a = ⟨1⟩ }, ((l.app A).obj y) a.1 :=
      tsum_congr fun a ↦ congrFun (LaxSigmaTrans.forget_app_obj l A y) a.1
    rw [hfg]
    exact le_of_eq ((tsum_congr (f := fun a : S ↦ ((l.app A).obj y) a.1)
      (g := fun a : S ↦ ((l.app A).obj y) (heqv a).1) fun _ ↦ rfl).trans
      (Equiv.tsum_eq heqv (fun a ↦ ((l.app A).obj y) a.1)))

/-! ### Section 3: Strictness and `OuterPremeasure.barPremeasure` on `CountablePartPreMble` -/

private noncomputable def partToOption {α : Type u} (p : Part α) : Option α := by
  classical exact if h : p.Dom then some (p.get h) else none

private lemma partToOption_eq_some {α : Type u} (p : Part α) (a : α) :
    partToOption p = some a ↔ a ∈ p := by
  classical
  simp only [partToOption]; split_ifs with h
  · exact ⟨fun ha ↦ Option.some.inj ha ▸ Part.get_mem h,
      fun ha ↦ congrArg some (Part.mem_unique (Part.get_mem h) ha)⟩
  · exact ⟨False.elim, fun ha ↦ (h (Part.dom_iff_mem.mpr ⟨a, ha⟩)).elim⟩

private lemma partToOption_eq_none {X A : PremeasurableSpace.{u}} (f : PartPreMbleHom X A)
    (p : X.carrier) : partToOption (f.toFun p) = none ↔ p ∉ f.toFun.preimage Set.univ := by
  classical
  simp only [partToOption, PFun.mem_preimage, Set.mem_univ, true_and]; split_ifs with h
  · exact ⟨False.elim, fun hn ↦ (hn ⟨(f.toFun p).get h, Part.get_mem h⟩).elim⟩
  · exact ⟨fun _ ⟨a, ha⟩ ↦ h (Part.dom_iff_mem.mpr ⟨a, ha⟩), fun _ ↦ rfl⟩

/-- Condition `(F1)` for `partF X`: the inclusion `(l'_A ↓ x)_= ↪ l'_A ↓ x` is weakly final. -/
lemma part_weaklyFinal_laxLiftEqSliceIncl (X : PremeasurableSpace.{u})
    (A : CountablePartPreMble.{u}) (x : (partF X).obj A) :
    WeaklyFinal (laxLiftEqSliceIncl (partF X) A x) := by
  refine (weaklyFinal_laxLiftEqSliceIncl_iff (partF X) A x).mpr fun C g y hgy ↦ ?_
  let DCarrier : Type u :=
    { d : Option C.carrier × Option A.carrier //
      ∀ c a, d.1 = some c → a ∈ g.toFun c → d.2 = some a }
  let oc : X.carrier → Option C.carrier := fun p ↦ partToOption (y.toFun p)
  let oa : X.carrier → Option A.carrier := fun p ↦ partToOption (x.toFun p)
  let φ : X.carrier → DCarrier := fun p ↦
    ⟨(oc p, oa p), fun c a hcy hga ↦
      (partToOption_eq_some _ a).mpr (hgy p a ((PartPreMbleHom.mem_comp_iff y g p a).mpr
        ⟨c, (partToOption_eq_some _ c).mp hcy, hga⟩))⟩
  let D : CountablePartPreMble.{u} :=
    { carrier := DCarrier
      sets := { S : Set DCarrier | φ ⁻¹' S ∈ X.sets }
      isSetAlgebra :=
        { empty_mem := by simpa using X.isSetAlgebra.empty_mem
          compl_mem := fun _ hS ↦ X.isSetAlgebra.compl_mem hS
          union_mem := fun _ _ hS hT ↦ X.isSetAlgebra.union_mem hS hT }
      countable := inferInstance
      singleton_mem := fun d ↦ by
        have hEq : φ ⁻¹' {d} = { p | oc p = d.1.1 } ∩ { p | oa p = d.1.2 } := by
          ext p; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
            Set.mem_ofPred_eq, φ]
          refine ⟨fun h ↦ ⟨congrArg (Prod.fst ∘ Subtype.val) h,
            congrArg (Prod.snd ∘ Subtype.val) h⟩, fun ⟨h1, h2⟩ ↦ Subtype.ext (Prod.ext h1 h2)⟩
        change φ ⁻¹' {d} ∈ X.sets; rw [hEq]
        refine X.isSetAlgebra.inter_mem ?_ ?_
        · cases d.1.1 with
          | none =>
            have hs : { p | oc p = none } = (y.toFun.preimage Set.univ)ᶜ :=
              Set.ext fun p ↦ partToOption_eq_none y p
            rw [hs]; exact X.isSetAlgebra.compl_mem (y.preimage_mem C.isSetAlgebra.univ_mem)
          | some c =>
            have hs : { p | oc p = some c } = y.toFun.preimage {c} :=
              Set.ext fun p ↦ by simp [oc, partToOption_eq_some, PFun.mem_preimage]
            rw [hs]; exact y.preimage_mem (C.singleton_mem c)
        · cases d.1.2 with
          | none =>
            have hs : { p | oa p = none } = (x.toFun.preimage Set.univ)ᶜ :=
              Set.ext fun p ↦ partToOption_eq_none x p
            rw [hs]; exact X.isSetAlgebra.compl_mem (x.preimage_mem A.isSetAlgebra.univ_mem)
          | some a =>
            have hs : { p | oa p = some a } = x.toFun.preimage {a} :=
              Set.ext fun p ↦ by simp [oa, partToOption_eq_some, PFun.mem_preimage]
            rw [hs]; exact x.preimage_mem (A.singleton_mem a) }
  let s : D ⟶ C :=
    { toFun := fun d ↦ Part.ofOption d.1.1
      preimage_mem := fun {T} hT ↦ by
        have hEq : φ ⁻¹' (PFun.preimage (fun d : DCarrier ↦ Part.ofOption d.1.1) T) =
            y.toFun.preimage T := Set.ext fun p ↦ by
          simp only [Set.mem_preimage, PFun.mem_preimage]
          exact exists_congr fun c ↦ and_congr_right fun _ ↦
            (Part.mem_ofOption (o := oc p) (a := c)).trans (partToOption_eq_some _ c)
        change φ ⁻¹' _ ∈ X.sets; rw [hEq]; exact y.preimage_mem hT }
  let g' : D ⟶ A :=
    { toFun := fun d ↦ Part.ofOption d.1.2
      preimage_mem := fun {U} hU ↦ by
        have hEq : φ ⁻¹' (PFun.preimage (fun d : DCarrier ↦ Part.ofOption d.1.2) U) =
            x.toFun.preimage U := Set.ext fun p ↦ by
          simp only [Set.mem_preimage, PFun.mem_preimage]
          exact exists_congr fun a ↦ and_congr_right fun _ ↦
            (Part.mem_ofOption (o := oa p) (a := a)).trans (partToOption_eq_some _ a)
        change φ ⁻¹' _ ∈ X.sets; rw [hEq]; exact x.preimage_mem hU }
  let y' : (partF X).obj D :=
    { toFun := (φ : X.carrier →. DCarrier)
      preimage_mem := fun {S} hS ↦ by rw [PFun.coe_preimage]; exact hS }
  have hcell : s.comp g ≤ g' := fun d a ha ↦ by
    obtain ⟨c, hcs, hga⟩ := (PartPreMbleHom.mem_comp_iff s g d a).mp ha
    exact Part.mem_ofOption.mpr (d.2 c a (Part.mem_ofOption.mp hcs) hga)
  have hcomp_g' : (partF X).map g' y' = x := PartPreMbleHom.ext fun p a ↦ by
    rw [partF_map_apply, PartPreMbleHom.mem_comp_iff]
    refine ⟨fun ⟨d, hd, hda⟩ ↦ ?_, fun ha ↦ ⟨φ p, Part.mem_some _,
      Part.mem_ofOption.mpr ((partToOption_eq_some _ a).mpr ha)⟩⟩
    have hd' : d = φ p := Part.mem_some_iff.mp hd
    subst hd'; exact (partToOption_eq_some _ a).mp (Part.mem_ofOption.mp hda)
  have hcomp_s : y ≤ (partF X).map s y' := fun p c hc ↦ by
    rw [partF_map_apply, PartPreMbleHom.mem_comp_iff]
    exact ⟨φ p, Part.mem_some _, Part.mem_ofOption.mpr ((partToOption_eq_some _ c).mpr hc)⟩
  exact ⟨D, g', y', hcomp_g', s, ⟨homOfLE hcell⟩, hcomp_s⟩

private lemma part_preservesKappaWidePullbacks (X : PremeasurableSpace.{u}) :
    PreservesKappaWidePullbacks (partF X) Cardinal.aleph0.{u} := by
  refine preservesKappaWidePullbacks_of_hasLimits (fun I hI ↦ ?_) (fun I hI _ _ _ _ hc x y hxy ↦ ?_)
  · have : Finite I := Cardinal.lt_aleph0_iff_finite.mp hI
    exact CountablePartPreMble.hasFiniteWidePullbacks I
  · have : Finite I := Cardinal.lt_aleph0_iff_finite.mp hI
    exact partF_preservesWidePullback X hc x y hxy

private lemma partG_preservesKappaDirectedSup_fiber {A B : CountablePartPreMble.{u}} (f : A ⟶ B) :
    @PreservesKappaDirectedSup _ _ (fiberCompleteLattice partG A) (fiberCompleteLattice partG B)
      Cardinal.aleph0.{u} (partG.map f) :=
  preservesKappaDirectedSup_toFiber f (instCompleteLatticePartG A) (instCompleteLatticePartG B)
    (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl) (partG_preservesDirectedSup f)

/-- The triple `(partF X, partG, Σ)` satisfies the strictness condition. -/
theorem part_satisfiesStrictness (X : PremeasurableSpace.{u}) :
    SatisfiesStrictness (F := (partF X).toStrictPseudofunctor) (G := partG)
      (S := injPartMorphism) partG_preservesNonemptyInfOn_inj (part_hasColaxTop X) :=
  monadFormula_satisfiesStrictness Cardinal.isRegular_aleph0
    (fun f ↦ partG_preservesKappaDirectedSup_fiber f)
    (part_weaklyFinal_laxLiftEqSliceIncl X)
    (part_preservesKappaWidePullbacks X)
    partG_preservesNonemptyInfOn_inj (part_hasColaxTop X)

/-- Explicit join formula for `laxBar` on `(partF X, partG, Σ)`. -/
theorem part_laxBar_app_obj (X : PremeasurableSpace.{u})
    (l : LaxSigmaTrans (partF X).toStrictPseudofunctor partG injPartMorphism)
    (A : CountablePartPreMble.{u}) (x : (partF X).obj A) :
    ((laxBar partG_preservesNonemptyInfOn_inj (part_hasColaxTop X) l).app A).obj x =
      monadSupFormula (LaxSigmaTrans.forget l) A x :=
  monadFormula_app_obj_of_sigma Cardinal.isRegular_aleph0
    (fun f ↦ partG_preservesKappaDirectedSup_fiber f)
    (part_weaklyFinal_laxLiftEqSliceIncl X)
    (part_preservesKappaWidePullbacks X)
    partG_preservesNonemptyInfOn_inj (part_hasColaxTop X) l A x

private lemma exists_nat_reindexing_part {X : Type u} {ℬ : Set (Set X)}
    (hℬ : MeasureTheory.IsSetAlgebra ℬ) {ι : Type*} [Countable ι]
    (B : ι → { s : Set X // s ∈ ℬ }) (hdisj : Pairwise (Disjoint on fun i ↦ (B i).1))
    (f : { s : Set X // s ∈ ℬ } → ℝ≥0∞) (hf0 : f ⟨∅, hℬ.empty_mem⟩ = 0) :
    ∃ B' : ℕ → { s : Set X // s ∈ ℬ },
      Pairwise (Disjoint on fun n ↦ (B' n).1) ∧
      (⋃ n, (B' n).1) = ⋃ i, (B i).1 ∧
      (∑' n, f (B' n)) = ∑' i, f (B i) := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let B' : ℕ → { s : Set X // s ∈ ℬ } := fun n ↦
    if h : ∃ i, e i = n then B h.choose else ⟨∅, hℬ.empty_mem⟩
  have hBe : ∀ i : ι, B' (e i) = B i := fun i ↦ by
    have hex : ∃ j, e j = e i := ⟨i, rfl⟩
    change (if h : ∃ j, e j = e i then B h.choose else ⟨∅, hℬ.empty_mem⟩) = B i
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact congrArg B (he hex.choose_spec)
  have hBne : ∀ n : ℕ, (¬ ∃ i, e i = n) → B' n = ⟨∅, hℬ.empty_mem⟩ := fun n hn ↦
    dite_eq_right_iff.mpr fun h ↦ (hn h).elim
  refine ⟨B', ?_, ?_, ?_⟩
  · intro m n hmn
    change Disjoint (B' m).1 (B' n).1
    by_cases hm : ∃ i, e i = m <;> by_cases hn : ∃ j, e j = n
    · obtain ⟨i, rfl⟩ := hm; obtain ⟨j, rfl⟩ := hn
      rw [hBe i, hBe j]
      exact hdisj (fun hij ↦ hmn (hij ▸ rfl))
    · rw [hBne n hn]; exact disjoint_bot_right
    · rw [hBne m hm]; exact disjoint_bot_left
    · rw [hBne m hm]; exact disjoint_bot_left
  · ext x
    simp only [Set.mem_iUnion]
    refine ⟨fun ⟨n, hxn⟩ ↦ ?_, fun ⟨i, hxi⟩ ↦ ⟨e i, hBe i ▸ hxi⟩⟩
    by_cases hn : ∃ i, e i = n
    · obtain ⟨i, rfl⟩ := hn; exact ⟨i, hBe i ▸ hxn⟩
    · rw [hBne n hn] at hxn; exact hxn.elim
  · refine tsum_eq_tsum_of_ne_zero_bij (fun i ↦ e i.1) ?_ ?_ ?_
    · intro a b h; exact Subtype.ext (he h)
    · intro n hn
      have hex : ∃ i, e i = n := by
        by_contra hnot
        have hzero : f (B' n) = 0 := by rw [hBne n hnot, hf0]
        exact hn hzero
      obtain ⟨i, rfl⟩ := hex
      refine ⟨⟨i, ?_⟩, rfl⟩
      rw [Function.mem_support] at hn ⊢
      rwa [hBe i] at hn
    · intro i; exact congrArg f (hBe i.1)

private noncomputable def strictToPremeasurePart {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ}
    (τ : StrictPosetTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG) :
    Premeasure X hℬ where
  toFun B := ((τ.app onePartObj).obj (partResOne (X := ⟨X, ℬ, hℬ⟩) B.1 B.2)) ⟨PUnit.unit⟩
  map_empty := by
    let x0 : (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor.obj onePartObj :=
      partResOne (X := ⟨X, ℬ, hℬ⟩) ∅ hℬ.empty_mem
    have h1 := congrFun (StrictPosetTrans.toSigma_app_obj (S := injPartMorphism) τ onePartObj x0)
      ⟨PUnit.unit⟩
    exact h1.symm.trans (empty_of_sigmaTrans (StrictPosetTrans.toSigma injPartMorphism τ))
  m_iUnion B hdisj hU := by
    let xNat : PartPreMbleHom ⟨X, ℬ, hℬ⟩ natPartObj.{u}.toPremeasurableSpace :=
      partNatSeqHom (hℬ := hℬ) B hdisj hU
    have hcomp : (((partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor.map natToOnePart).toFunctor.obj xNat) =
        partResOne (X := ⟨X, ℬ, hℬ⟩) (⋃ n, (B n).1) hU :=
      partNat_comp_natToOne B hdisj hU
    have hst := congrFun (τ.strict natToOnePart xNat) ⟨PUnit.unit⟩
    rw [hcomp] at hst
    rw [← hst]
    change ∑' a : { a : natPartObj.{u}.carrier //
        (⟨PUnit.unit⟩ : onePartObj.{u}.carrier) ∈ natToOnePart.toFun a },
      ((τ.app natPartObj).obj xNat) a.1 = _
    let e : ℕ ≃ { a : natPartObj.{u}.carrier //
        (⟨PUnit.unit⟩ : onePartObj.{u}.carrier) ∈ natToOnePart.toFun a } :=
      ⟨fun n ↦ ⟨⟨n⟩, mem_natToOnePart_iff _ _⟩, fun a ↦ a.1.down, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← Equiv.tsum_eq e]
    refine tsum_congr fun n ↦ ?_
    have hev := eval_of_sigmaTrans (StrictPosetTrans.toSigma injPartMorphism τ) natPartObj xNat ⟨n⟩
    have h1 := congrFun (StrictPosetTrans.toSigma_app_obj (S := injPartMorphism) τ natPartObj xNat)
      ⟨n⟩
    have hpre' : xNat.toFun.preimage {⟨n⟩} = (B n).1 := partNatSeqHom_preimage B hdisj hU n
    have hpre : partResOne (X := ⟨X, ℬ, hℬ⟩) (xNat.toFun.preimage {⟨n⟩})
        (xNat.preimage_mem (natPartObj.singleton_mem ⟨n⟩)) =
        partResOne (X := ⟨X, ℬ, hℬ⟩) (B n).1 (B n).2 := by
      apply PartPreMbleHom.ext; intro p u
      rw [mem_partResOne_iff, mem_partResOne_iff, hpre']
    have h2 := congrFun (StrictPosetTrans.toSigma_app_obj (S := injPartMorphism) τ onePartObj
      (partResOne (X := ⟨X, ℬ, hℬ⟩) (B n).1 (B n).2)) ⟨PUnit.unit⟩
    have h3 : (((StrictPosetTrans.toSigma injPartMorphism τ).app onePartObj).obj
        (partResOne (X := ⟨X, ℬ, hℬ⟩) (xNat.toFun.preimage {⟨n⟩})
          (xNat.preimage_mem (natPartObj.singleton_mem ⟨n⟩)))) ⟨PUnit.unit⟩ =
        (((StrictPosetTrans.toSigma injPartMorphism τ).app onePartObj).obj
          (partResOne (X := ⟨X, ℬ, hℬ⟩) (B n).1 (B n).2)) ⟨PUnit.unit⟩ :=
      congrFun (congrArg
        (fun z : (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor.obj onePartObj ↦
          ((StrictPosetTrans.toSigma injPartMorphism τ).app onePartObj).obj z) hpre) ⟨PUnit.unit⟩
    exact h1.symm.trans (hev.symm.trans (h3.trans h2))

private lemma toPartStrictTrans_strictToPremeasurePart {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ}
    (τ : StrictPosetTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG) :
    (strictToPremeasurePart τ).toPartStrictTrans = τ :=
  StrictPosetTrans.ext fun A x ↦ funext fun a₀ ↦ by
    let x' : (partF ⟨X, ℬ, hℬ⟩).obj A := x
    have h0 := Premeasure.toPartStrictTrans_app_obj (strictToPremeasurePart τ) A x' a₀
    let xa : (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor.obj onePartObj :=
      partResOne (X := ⟨X, ℬ, hℬ⟩) (x'.toFun.preimage {a₀}) (x'.preimage_mem (A.singleton_mem a₀))
    have h := eval_of_sigmaTrans (StrictPosetTrans.toSigma injPartMorphism τ) A x' a₀
    have h1 := congrFun (StrictPosetTrans.toSigma_app_obj (S := injPartMorphism) τ onePartObj xa)
      ⟨PUnit.unit⟩
    have h2 := congrFun (StrictPosetTrans.toSigma_app_obj (S := injPartMorphism) τ A x) a₀
    exact h0.trans (h1.symm.trans (h.trans h2))

private lemma partTrans_le_iff_of_eval {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ}
    {f g : { s : Set X // s ∈ ℬ } → ℝ≥0∞}
    {F G : (A : CountablePartPreMble.{u}) → (partF ⟨X, ℬ, hℬ⟩).obj A → A.carrier → ℝ≥0∞}
    (hF : ∀ A x a, F A x a = f ⟨x.toFun.preimage {a}, x.preimage_mem (A.singleton_mem a)⟩)
    (hG : ∀ A x a, G A x a = g ⟨x.toFun.preimage {a}, x.preimage_mem (A.singleton_mem a)⟩) :
    (∀ A x a, F A x a ≤ G A x a) ↔ (∀ B, f B ≤ g B) :=
  ⟨fun h B ↦ by
    let xB : PartPreMbleHom ⟨X, ℬ, hℬ⟩ onePartObj.{u}.toPremeasurableSpace :=
      partResOne (X := ⟨X, ℬ, hℬ⟩) B.1 B.2
    have hsub : (⟨xB.toFun.preimage {⟨PUnit.unit⟩},
        xB.preimage_mem (onePartObj.singleton_mem ⟨PUnit.unit⟩)⟩ : { s : Set X // s ∈ ℬ }) =
        B := Subtype.ext (partResOne_preimage (X := ⟨X, ℬ, hℬ⟩) B.1 B.2)
    have h4 := (hF onePartObj xB ⟨PUnit.unit⟩).symm.trans_le
      ((h onePartObj xB ⟨PUnit.unit⟩).trans_eq (hG onePartObj xB ⟨PUnit.unit⟩))
    rwa [hsub] at h4,
   fun h A x a ↦ (hF A x a).trans_le ((h _).trans_eq (hG A x a).symm)⟩

private lemma toPartStrictTrans_le_iff {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ} (μ ν : Premeasure X hℬ) :
    μ.toPartStrictTrans ≤ ν.toPartStrictTrans ↔ μ ≤ ν :=
  partTrans_le_iff_of_eval (Premeasure.toPartStrictTrans_app_obj μ)
    (Premeasure.toPartStrictTrans_app_obj ν)

private lemma strictToPremeasurePart_le_iff {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ}
    (τ : StrictPosetTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG)
    (ν : Premeasure X hℬ) : strictToPremeasurePart τ ≤ ν ↔ τ ≤ ν.toPartStrictTrans := by
  rw [← toPartStrictTrans_le_iff, toPartStrictTrans_strictToPremeasurePart]

private lemma le_strictToPremeasurePart_iff {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ} (ν : Premeasure X hℬ)
    (τ : StrictPosetTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG) :
    ν ≤ strictToPremeasurePart τ ↔ ν.toPartStrictTrans ≤ τ := by
  rw [← toPartStrictTrans_le_iff, toPartStrictTrans_strictToPremeasurePart]

/-- The premeasure `μ̄` obtained by strictifying an outer premeasure `μ` via `strictifyLax`. -/
noncomputable def OuterPremeasure.barPremeasure {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ} (μ : OuterPremeasure X hℬ) : Premeasure X hℬ :=
  strictToPremeasurePart
    (strictifyLax partG_preservesNonemptyInfOn_inj (part_hasColaxTop ⟨X, ℬ, hℬ⟩)
      (part_satisfiesStrictness ⟨X, ℬ, hℬ⟩) μ.toPartLaxTrans)

/-- Explicit formula for `laxBar` of an outer premeasure evaluated at `onePartObj`. -/
lemma part_laxBar_toPartLaxTrans_one {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ} (μ : OuterPremeasure X hℬ)
    (B : { s : Set X // s ∈ ℬ }) :
    ((laxBar partG_preservesNonemptyInfOn_inj (part_hasColaxTop ⟨X, ℬ, hℬ⟩)
      μ.toPartLaxTrans).app onePartObj).obj
        (partResOne (X := ⟨X, ℬ, hℬ⟩) B.1 B.2) ⟨PUnit.unit⟩ = μ.bar B := by
  let xB : (partF ⟨X, ℬ, hℬ⟩).obj onePartObj.{u} :=
    partResOne (X := ⟨X, ℬ, hℬ⟩) B.1 B.2
  refine (congrFun (part_laxBar_app_obj ⟨X, ℬ, hℬ⟩ μ.toPartLaxTrans onePartObj xB)
    ⟨PUnit.unit⟩).trans ((monadSupFormula_part_apply (LaxSigmaTrans.forget μ.toPartLaxTrans)
      onePartObj xB ⟨PUnit.unit⟩).trans ?_)
  rw [OuterPremeasure.bar_def]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun C ↦ iSup_le fun g ↦ iSup_le fun y ↦ iSup_le fun hgy ↦ ?_
    change (∑' c : { c : C.carrier // (⟨PUnit.unit⟩ : onePartObj.{u}.carrier) ∈ g.toFun c },
        (((LaxSigmaTrans.forget μ.toPartLaxTrans).app C).obj y) c.1) ≤ _
    let ι := { c : C.carrier // (⟨PUnit.unit⟩ : onePartObj.{u}.carrier) ∈ g.toFun c }
    let F : ι → { s : Set X // s ∈ ℬ } :=
      fun c ↦ ⟨y.toFun.preimage {c.1}, y.preimage_mem (C.singleton_mem c.1)⟩
    have hFdisj : Pairwise (Disjoint on fun c : ι ↦ (F c).1) := by
      intro c₁ c₂ hne
      change Disjoint (y.toFun.preimage {c₁.1}) (y.toFun.preimage {c₂.1})
      rw [Set.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨_, rfl, h1⟩ := (PFun.mem_preimage _ _ _).mp hp₁
      obtain ⟨_, rfl, h2⟩ := (PFun.mem_preimage _ _ _).mp hp₂
      exact hne (Subtype.ext (Part.mem_unique h1 h2))
    obtain ⟨B', hB'disj, hB'U, hB'sum⟩ := exists_nat_reindexing_part hℬ F hFdisj μ μ.map_empty
    have hB'sub : (⋃ n, (B' n).1) ⊆ B.1 := by
      rw [hB'U]
      intro p hp
      obtain ⟨⟨c, hgc⟩, hpc⟩ := Set.mem_iUnion.mp hp
      obtain ⟨c₁, hc₁, hpc'⟩ := (PFun.mem_preimage _ _ _).mp hpc
      have hc₁' : c₁ = c := hc₁
      rw [hc₁'] at hpc'
      have hcomp : (⟨PUnit.unit⟩ : onePartObj.{u}.carrier) ∈ (y.comp g).toFun p :=
        (PartPreMbleHom.mem_comp_iff y g p ⟨PUnit.unit⟩).mpr ⟨c, hpc', hgc⟩
      exact (mem_partResOne_iff (X := ⟨X, ℬ, hℬ⟩) B.1 B.2 p ⟨PUnit.unit⟩).mp
        (hgy p ⟨PUnit.unit⟩ hcomp)
    have hsum_eq : (∑' c : ι, (((LaxSigmaTrans.forget μ.toPartLaxTrans).app C).obj y) c.1) =
        ∑' n, μ (B' n) := by
      rw [hB'sum]
      refine tsum_congr fun c ↦ ?_
      have h1 := congrFun (LaxSigmaTrans.forget_app_obj μ.toPartLaxTrans C y) c.1
      exact h1.trans (OuterPremeasure.toPartLaxTrans_app_obj μ C y c.1)
    rw [hsum_eq]
    exact le_iSup_of_le B' <| le_iSup_of_le hB'disj <| le_iSup_of_le hB'sub le_rfl
  · refine iSup_le fun f ↦ iSup_le fun hdisj ↦ iSup_le fun hsub ↦ ?_
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    classical
    let fs : ℕ → { t : Set X // t ∈ ℬ } := fun n ↦ if n ∈ s then f n else ⟨∅, hℬ.empty_mem⟩
    have hfs_disj : Pairwise (Disjoint on fun n ↦ (fs n).1) := fun m n hmn ↦ by
      change Disjoint (fs m).1 (fs n).1
      simp only [fs]
      split_ifs with hm hn hn
      · exact hdisj hmn
      · exact disjoint_bot_right
      · exact disjoint_bot_left
      · exact disjoint_bot_left
    have hfs_Ueq : (⋃ n, (fs n).1) = ⋃ n ∈ s, (f n).1 := by
      ext p
      simp only [Set.mem_iUnion, fs]
      refine ⟨fun ⟨n, hpn⟩ ↦ ?_, fun ⟨n, hns, hpn⟩ ↦ ⟨n, by simp [hns, hpn]⟩⟩
      split_ifs at hpn with hns
      · exact ⟨n, hns, hpn⟩
      · exact hpn.elim
    have hfs_U : (⋃ n, (fs n).1) ∈ ℬ := by
      rw [hfs_Ueq]
      exact hℬ.biUnion_mem s fun n _ ↦ (f n).2
    let y : PartPreMbleHom ⟨X, ℬ, hℬ⟩ natPartObj.{u}.toPremeasurableSpace :=
      partNatSeqHom (hℬ := hℬ) fs hfs_disj hfs_U
    have hle : (partF ⟨X, ℬ, hℬ⟩).map natToOnePart y ≤ xB := by
      change y.comp natToOnePart ≤ xB
      rw [partNat_comp_natToOne]
      intro p u hu
      rw [mem_partResOne_iff] at hu ⊢
      apply hsub
      rw [hfs_Ueq] at hu
      obtain ⟨n, _, hpn⟩ := Set.mem_iUnion₂.mp hu
      exact Set.mem_iUnion.mpr ⟨n, hpn⟩
    refine le_iSup_of_le natPartObj.{u} <| le_iSup_of_le natToOnePart.{u} <|
      le_iSup_of_le y <| le_iSup_of_le hle ?_
    change _ ≤ ∑' a : { a : natPartObj.{u}.carrier //
          (⟨PUnit.unit⟩ : onePartObj.{u}.carrier) ∈ natToOnePart.toFun a },
        (((LaxSigmaTrans.forget μ.toPartLaxTrans).app natPartObj).obj y) a.1
    let e : ℕ ≃ { a : natPartObj.{u}.carrier //
        (⟨PUnit.unit⟩ : onePartObj.{u}.carrier) ∈ natToOnePart.toFun a } :=
      { toFun := fun n ↦ ⟨⟨n⟩, mem_natToOnePart_iff _ _⟩
        invFun := fun a ↦ a.1.down
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have htsum : (∑' a : { a : natPartObj.{u}.carrier //
          (⟨PUnit.unit⟩ : onePartObj.{u}.carrier) ∈ natToOnePart.toFun a },
          (((LaxSigmaTrans.forget μ.toPartLaxTrans).app natPartObj).obj y) a.1) =
        ∑' n : ℕ, μ (fs n) := by
      rw [← Equiv.tsum_eq e]
      refine tsum_congr fun n ↦ ?_
      have h1 := congrFun (LaxSigmaTrans.forget_app_obj μ.toPartLaxTrans natPartObj y) ⟨n⟩
      have h2 := OuterPremeasure.toPartLaxTrans_app_obj μ natPartObj y ⟨n⟩
      exact h1.trans (h2.trans
        (congrArg μ (Subtype.ext (partNatSeqHom_preimage fs hfs_disj hfs_U n))))
    rw [htsum]
    have hsum : ∑ n ∈ s, μ (f n) = ∑' n : ℕ, μ (fs n) := by
      rw [tsum_eq_sum (s := s)]
      · exact Finset.sum_congr rfl fun n hn ↦ by simp [fs, hn]
      · intro n hn
        simp only [fs]
        rw [ite_eq_right_iff.mpr fun h ↦ (hn h).elim]
        exact μ.map_empty
    exact le_of_eq hsum

/-- Evaluation of `μ.barPremeasure` recovers `μ.bar`. -/
@[simp]
lemma OuterPremeasure.barPremeasure_apply {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ} (μ : OuterPremeasure X hℬ)
    (B : { s : Set X // s ∈ ℬ }) : μ.barPremeasure B = μ.bar B := by
  let τ := strictifyLax partG_preservesNonemptyInfOn_inj (part_hasColaxTop ⟨X, ℬ, hℬ⟩)
    (part_satisfiesStrictness ⟨X, ℬ, hℬ⟩) μ.toPartLaxTrans
  let xB : PartPreMbleHom ⟨X, ℬ, hℬ⟩ onePartObj.{u}.toPremeasurableSpace :=
    partResOne (X := ⟨X, ℬ, hℬ⟩) B.1 B.2
  have h3 : (τ.app onePartObj).obj xB =
      ((laxBar partG_preservesNonemptyInfOn_inj (part_hasColaxTop ⟨X, ℬ, hℬ⟩)
        μ.toPartLaxTrans).app onePartObj).obj xB :=
    calc (τ.app onePartObj).obj xB
        = (((StrictPosetTrans.toColax injPartMorphism τ).app onePartObj).obj xB) :=
          (StrictPosetTrans.toColax_app_obj τ onePartObj xB).symm
      _ = _ := by
          rw [toColax_strictifyLax partG_preservesNonemptyInfOn_inj
            (part_hasColaxTop ⟨X, ℬ, hℬ⟩) (part_satisfiesStrictness ⟨X, ℬ, hℬ⟩) μ.toPartLaxTrans]
  change ((τ.app onePartObj).obj xB) ⟨PUnit.unit⟩ = μ.bar B
  rw [h3]
  exact part_laxBar_toPartLaxTrans_one μ B

/-- Under the correspondence between outer premeasures, premeasures, and `Σ`-transformations,
`strictifyLax` sends `μ.toPartLaxTrans` to `μ.barPremeasure.toPartStrictTrans`. -/
theorem strictifyLax_toPartLaxTrans {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ} (μ : OuterPremeasure X hℬ) :
    strictifyLax partG_preservesNonemptyInfOn_inj (part_hasColaxTop ⟨X, ℬ, hℬ⟩)
      (part_satisfiesStrictness ⟨X, ℬ, hℬ⟩) μ.toPartLaxTrans =
      μ.barPremeasure.toPartStrictTrans :=
  (toPartStrictTrans_strictToPremeasurePart _).symm

/-- Universal property of `OuterPremeasure.barPremeasure`: left adjoint to the inclusion
`Premeasure X hℬ ↪ OuterPremeasure X hℬ`. -/
lemma OuterPremeasure.barPremeasure_le_iff {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ} (μ : OuterPremeasure X hℬ) (ν : Premeasure X hℬ) :
    μ.barPremeasure ≤ ν ↔ μ ≤ ν.toOuterPremeasure := by
  have hgc := gc_strictifyLax_toLax partG_preservesNonemptyInfOn_inj
    (part_hasColaxTop ⟨X, ℬ, hℬ⟩) (part_satisfiesStrictness ⟨X, ℬ, hℬ⟩)
    μ.toPartLaxTrans ν.toPartStrictTrans
  have htolax : StrictPosetTrans.toLax injPartMorphism ν.toPartStrictTrans =
      ν.toOuterPremeasure.toPartLaxTrans :=
    LaxSigmaTrans.ext fun A x ↦ funext fun a ↦ by
      let x' : (partF ⟨X, ℬ, hℬ⟩).obj A := x
      exact (congrFun (StrictPosetTrans.toLax_app_obj (S := injPartMorphism)
          ν.toPartStrictTrans A x) a).trans
        ((Premeasure.toPartStrictTrans_app_obj ν A x' a).trans
          ((Premeasure.toOuterPremeasure_apply ν _).symm.trans
            (OuterPremeasure.toPartLaxTrans_app_obj ν.toOuterPremeasure A x' a).symm))
  rw [htolax] at hgc
  exact (strictToPremeasurePart_le_iff _ ν).trans <| hgc.trans <|
    partTrans_le_iff_of_eval (OuterPremeasure.toPartLaxTrans_app_obj μ)
      (OuterPremeasure.toPartLaxTrans_app_obj ν.toOuterPremeasure)

/-! ### Section 4: Completeness and Join Formula for `Premeasure X hℬ` -/

/-- The supremum of a family of premeasures, constructed by strictifying their pointwise outer
premeasure supremum. -/
noncomputable def premeasureSup {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ} {ι : Sort*} (μ : ι → Premeasure X hℬ) :
    Premeasure X hℬ :=
  strictToPremeasurePart
    (strictifyLax partG_preservesNonemptyInfOn_inj (part_hasColaxTop ⟨X, ℬ, hℬ⟩)
      (part_satisfiesStrictness ⟨X, ℬ, hℬ⟩)
      (pointwiseSupLax partG_preservesSupOn_inj fun i ↦ (μ i).toPartStrictTrans))

/-- `premeasureSup μ` is the least upper bound of the family `μ` in `Premeasure X hℬ`. -/
theorem premeasure_iSup_isLUB {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ} {ι : Sort*} (μ : ι → Premeasure X hℬ) :
    IsLUB (Set.range μ) (premeasureSup μ) := by
  have hlub := isLUB_strictifyLax_iSup partG_preservesSupOn_inj
    partG_preservesNonemptyInfOn_inj (part_hasColaxTop ⟨X, ℬ, hℬ⟩)
    (part_satisfiesStrictness ⟨X, ℬ, hℬ⟩) (fun i ↦ (μ i).toPartStrictTrans)
  refine ⟨?_, fun ν hν ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (le_strictToPremeasurePart_iff (μ i) _).mpr (hlub.1 ⟨i, rfl⟩)
  · refine (strictToPremeasurePart_le_iff _ ν).mpr (hlub.2 ?_)
    rintro _ ⟨i, rfl⟩
    intro A x a
    let x' : (partF ⟨X, ℬ, hℬ⟩).obj A := x
    exact (Premeasure.toPartStrictTrans_app_obj (μ i) A x' a).trans_le
      ((hν ⟨i, rfl⟩ _).trans_eq (Premeasure.toPartStrictTrans_app_obj ν A x' a).symm)

private noncomputable def pointwiseSupOuter {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ} {ι : Sort*} (μ : ι → Premeasure X hℬ) :
    OuterPremeasure X hℬ where
  toFun B := ⨆ i, μ i B
  mono _ _ hAB := iSup_mono fun i ↦ (μ i).mono hAB
  map_empty := le_antisymm (iSup_le fun i ↦ le_of_eq (μ i).map_empty) zero_le
  subadd B hdisj hU := by
    refine iSup_le fun i ↦ ?_
    calc μ i ⟨⋃ n, (B n).1, hU⟩
        = ∑' n, μ i (B n) := (μ i).m_iUnion B hdisj hU
      _ ≤ ∑' n, ⨆ j, μ j (B n) := tsum_le_tsum fun n ↦ le_iSup (fun j ↦ μ j (B n)) i

/-- Explicit formula for the join of a family of premeasures in `Premeasure X hℬ`. -/
theorem premeasureSup_apply {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ} {ι : Sort*} (μ : ι → Premeasure X hℬ)
    (B : { s : Set X // s ∈ ℬ }) :
    premeasureSup μ B =
      ⨆ (B_ : ℕ → { s : Set X // s ∈ ℬ }) (_ : Pairwise (Disjoint on fun n ↦ (B_ n).1))
        (_ : (⋃ n, (B_ n).1) ⊆ B.1), ∑' n, ⨆ i, μ i (B_ n) := by
  let ν := pointwiseSupOuter μ
  have hl : ν.toPartLaxTrans =
      pointwiseSupLax partG_preservesSupOn_inj (fun i ↦ (μ i).toPartStrictTrans) :=
    LaxSigmaTrans.ext fun A x ↦ funext fun a ↦ by
      let x' : PartPreMbleHom ⟨X, ℬ, hℬ⟩ A.toPremeasurableSpace := x
      let f : ι → A.carrier → ℝ≥0∞ := fun i ↦ ((μ i).toPartStrictTrans.app A).obj x
      have h1 := OuterPremeasure.toPartLaxTrans_app_obj ν A x' a
      have h2 := congrFun (pointwiseSupLax_app_obj_eq_iSup partG_preservesSupOn_inj
        (fun i ↦ (μ i).toPartStrictTrans) A (fun s ↦ @isLUB_sSup (A.carrier → ℝ≥0∞) _ s) x) a
      have h3 : (sSup (Set.range f)) a = ⨆ i, f i a := iSup_apply (f := f)
      have h4 : (⨆ i, μ i ⟨x'.toFun.preimage {a}, x'.preimage_mem (A.singleton_mem a)⟩) =
          ⨆ i, f i a :=
        iSup_congr fun i ↦ (Premeasure.toPartStrictTrans_app_obj (μ i) A x' a).symm
      exact h1.trans (h4.trans (h3.symm.trans h2.symm))
  have hEq : premeasureSup μ = ν.barPremeasure := by
    change strictToPremeasurePart (strictifyLax _ _ _ _) =
      strictToPremeasurePart (strictifyLax _ _ _ ν.toPartLaxTrans)
    rw [hl]
  rw [hEq, OuterPremeasure.barPremeasure_apply, OuterPremeasure.bar_def]
  rfl

/-- Complete lattice structure on `Premeasure X hℬ`. -/
@[instance_reducible]
noncomputable def completeLatticePremeasure (X : Type u) {ℬ : Set (Set X)}
    (hℬ : MeasureTheory.IsSetAlgebra ℬ) : CompleteLattice (Premeasure X hℬ) :=
  let : SupSet (Premeasure X hℬ) := ⟨fun S ↦ premeasureSup (fun s : S ↦ s.1)⟩
  completeLatticeOfSup (Premeasure X hℬ) fun S ↦ by
    change IsLUB S (premeasureSup (fun s : S ↦ s.1))
    have h := premeasure_iSup_isLUB (fun s : S ↦ s.1)
    simpa [Subtype.range_coe] using h

/-! ### Section 5: Explicit Formula for `R_l σ` and Inner Premeasure Strictification -/

private lemma tsum_inv_two_pow_succ_le_one : ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (k + 1) ≤ 1 := by
  have hpart : ∀ n : ℕ,
      (∑ k ∈ Finset.range n, (2 : ℝ≥0∞)⁻¹ ^ (k + 1)) + (2 : ℝ≥0∞)⁻¹ ^ n = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_assoc, pow_succ, ← mul_add, ENNReal.inv_two_add_inv_two,
        mul_one, ih]
  exact ENNReal.tsum_le_of_sum_range_le fun n ↦ le_self_add.trans_eq (hpart n)

private noncomputable def sigmaCoverInf {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ}
    (σ : SigmaTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG injPartMorphism)
    (B : { s : Set X // s ∈ ℬ }) : ℝ≥0∞ :=
  ⨅ (B_ : ℕ → { s : Set X // s ∈ ℬ }) (_ : Pairwise (Disjoint on fun n ↦ (B_ n).1))
    (_ : B.1 ⊆ ⋃ n, (B_ n).1),
    ∑' n, ((σ.app onePartObj).obj (partResOne (X := ⟨X, ℬ, hℬ⟩) (B_ n).1 (B_ n).2)) ⟨PUnit.unit⟩

private lemma sigmaCoverInf_mono {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ}
    (σ : SigmaTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG injPartMorphism) :
    Monotone (sigmaCoverInf σ) := fun _ _ hAB ↦
  le_iInf fun B_ ↦ le_iInf fun hdisj ↦ le_iInf fun hsub ↦
    iInf_le_of_le B_ <| iInf_le_of_le hdisj <| iInf_le_of_le (fun _ hx ↦ hsub (hAB hx)) le_rfl

private lemma sigmaCoverInf_empty {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ}
    (σ : SigmaTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG injPartMorphism) :
    sigmaCoverInf σ ⟨∅, hℬ.empty_mem⟩ = 0 := by
  refine le_antisymm ?_ zero_le
  refine iInf_le_of_le (fun _ ↦ ⟨∅, hℬ.empty_mem⟩) <|
    iInf_le_of_le (fun _ _ _ ↦ disjoint_bot_left) <|
    iInf_le_of_le (Set.empty_subset _) ?_
  simp [empty_of_sigmaTrans σ]

private lemma sigmaCoverInf_eq_comonadInfFormula {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ}
    (σ : SigmaTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG injPartMorphism)
    (A : CountablePartPreMble.{u}) (x : (partF ⟨X, ℬ, hℬ⟩).obj A) (a : A.carrier) :
    sigmaCoverInf σ ⟨x.toFun.preimage {a}, x.preimage_mem (A.singleton_mem a)⟩ =
      (comonadInfFormula σ A x) a := by
  let μσ : { s : Set X // s ∈ ℬ } → ℝ≥0∞ := fun B ↦
    ((σ.app onePartObj).obj (partResOne (X := ⟨X, ℬ, hℬ⟩) B.1 B.2)) ⟨PUnit.unit⟩
  rw [comonadInfFormula_def]
  simp_rw [partG_fiber_iInf_apply, partG_map_apply]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun C ↦ le_iInf fun g ↦ le_iInf fun y ↦ le_iInf fun hxy ↦ ?_
    let ι := { c : C.carrier // a ∈ g.toFun c }
    let F : ι → { s : Set X // s ∈ ℬ } :=
      fun c ↦ ⟨y.toFun.preimage {c.1}, y.preimage_mem (C.singleton_mem c.1)⟩
    have hFdisj : Pairwise (Disjoint on fun c : ι ↦ (F c).1) := by
      intro c₁ c₂ hne
      change Disjoint (y.toFun.preimage {c₁.1}) (y.toFun.preimage {c₂.1})
      rw [Set.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨_, rfl, h1⟩ := (PFun.mem_preimage _ _ _).mp hp₁
      obtain ⟨_, rfl, h2⟩ := (PFun.mem_preimage _ _ _).mp hp₂
      exact hne (Subtype.ext (Part.mem_unique h1 h2))
    obtain ⟨B', hB'disj, hB'U, hB'sum⟩ :=
      exists_nat_reindexing_part hℬ F hFdisj μσ (empty_of_sigmaTrans σ)
    have hB'sub : x.toFun.preimage {a} ⊆ ⋃ n, (B' n).1 := by
      rw [hB'U]
      intro p hp
      obtain ⟨a₁, ha₁, hpa⟩ := (PFun.mem_preimage _ _ _).mp hp
      have ha₁' : a₁ = a := ha₁
      subst ha₁'
      obtain ⟨c, hpc, hgca⟩ := (PartPreMbleHom.mem_comp_iff y g p a₁).mp (hxy p a₁ hpa)
      exact Set.mem_iUnion.mpr ⟨⟨c, hgca⟩, (PFun.mem_preimage _ _ _).mpr ⟨c, rfl, hpc⟩⟩
    have hsum_eq : (∑' c : ι, ((σ.app C).obj y) c.1) = ∑' n, μσ (B' n) := by
      rw [hB'sum]
      exact tsum_congr fun c ↦ (eval_of_sigmaTrans σ C y c.1).symm
    rw [hsum_eq]
    exact iInf_le_of_le B' <| iInf_le_of_le hB'disj <| iInf_le_of_le hB'sub le_rfl
  · refine le_iInf fun B_ ↦ le_iInf fun hdisj ↦ le_iInf fun hsub ↦ ?_
    classical
    let CCarrier : Type u := ULift.{u} ℕ ⊕ A.carrier
    let φ : X →. CCarrier := fun p ↦
      ⟨(x.toFun p).Dom, fun hp ↦
        if h : (x.toFun p).get hp = a then
          have hex : ∃ n, p ∈ (B_ n).1 :=
            Set.mem_iUnion.mp (hsub ((PFun.mem_preimage _ _ _).mpr
              ⟨a, rfl, h ▸ Part.get_mem hp⟩))
          Sum.inl ⟨hex.choose⟩
        else Sum.inr ((x.toFun p).get hp)⟩
    have hφ_inl : ∀ (p : X) (n : ℕ),
        Sum.inl ⟨n⟩ ∈ φ p ↔ p ∈ (B_ n).1 ∩ x.toFun.preimage {a} := fun p n ↦ by
      rw [Part.mem_mk_iff]
      refine ⟨fun ⟨hp, hEq⟩ ↦ ?_, fun ⟨hpn, hpa⟩ ↦ ?_⟩
      · by_cases h : (x.toFun p).get hp = a
        · have hEq' : Sum.inl ⟨(Set.mem_iUnion.mp (hsub ((PFun.mem_preimage _ _ _).mpr
              ⟨a, rfl, h ▸ Part.get_mem hp⟩))).choose⟩ = (Sum.inl ⟨n⟩ : CCarrier) := by
            simpa [h] using hEq
          have hcho : (Set.mem_iUnion.mp (hsub ((PFun.mem_preimage _ _ _).mpr
              ⟨a, rfl, h ▸ Part.get_mem hp⟩))).choose = n :=
            congrArg ULift.down (Sum.inl.inj hEq')
          have hmemB : p ∈ (B_ n).1 := hcho ▸ (Set.mem_iUnion.mp (hsub
            ((PFun.mem_preimage _ _ _).mpr ⟨a, rfl, h ▸ Part.get_mem hp⟩))).choose_spec
          exact ⟨hmemB, (PFun.mem_preimage _ _ _).mpr ⟨a, rfl, h ▸ Part.get_mem hp⟩⟩
        · simp [h] at hEq
      · obtain ⟨a₁, ha₁, hpa'⟩ := (PFun.mem_preimage _ _ _).mp hpa
        have ha₁' : a₁ = a := ha₁
        rw [ha₁'] at hpa'
        have hp : (x.toFun p).Dom := Part.dom_iff_mem.mpr ⟨a, hpa'⟩
        have hget : (x.toFun p).get hp = a := Part.mem_unique (Part.get_mem hp) hpa'
        refine ⟨hp, ?_⟩
        simp only [hget, ↓reduceDIte]
        congr 1; congr 1
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hne)
          (Set.mem_iUnion.mp (hsub ((PFun.mem_preimage _ _ _).mpr
            ⟨a, rfl, hget ▸ Part.get_mem hp⟩))).choose_spec hpn
    have hφ_inr : ∀ (p : X) (a' : A.carrier),
        Sum.inr a' ∈ φ p ↔ a' ≠ a ∧ p ∈ x.toFun.preimage {a'} := fun p a' ↦ by
      rw [Part.mem_mk_iff]
      refine ⟨fun ⟨hp, hEq⟩ ↦ ?_, fun ⟨hne, hpa'⟩ ↦ ?_⟩
      · by_cases h : (x.toFun p).get hp = a
        · simp [h] at hEq
        · have hEq' : Sum.inr ((x.toFun p).get hp) = (Sum.inr a' : CCarrier) := by
            simpa [h] using hEq
          have heq : (x.toFun p).get hp = a' := Sum.inr.inj hEq'
          exact ⟨heq ▸ h, (PFun.mem_preimage _ _ _).mpr ⟨a', rfl, heq ▸ Part.get_mem hp⟩⟩
      · obtain ⟨a₁, ha₁, hpa''⟩ := (PFun.mem_preimage _ _ _).mp hpa'
        have ha₁' : a₁ = a' := ha₁
        rw [ha₁'] at hpa''
        have hp : (x.toFun p).Dom := Part.dom_iff_mem.mpr ⟨a', hpa''⟩
        have hget : (x.toFun p).get hp = a' := Part.mem_unique (Part.get_mem hp) hpa''
        refine ⟨hp, ?_⟩
        rw [dite_eq_right_iff.mpr fun h ↦ (hne (hget.symm.trans h)).elim]
        exact congrArg Sum.inr hget
    have hφ_dom : φ.preimage Set.univ = x.toFun.preimage Set.univ := by
      ext p
      simp only [PFun.mem_preimage, Set.mem_univ, true_and]
      exact ⟨fun ⟨_, hc⟩ ↦ let hp := (Part.mem_mk_iff.mp hc).1
          ⟨(x.toFun p).get hp, Part.get_mem hp⟩,
        fun ⟨a', ha'⟩ ↦
          let hpx : (x.toFun p).Dom := Part.dom_iff_mem.mpr ⟨a', ha'⟩
          ⟨(φ p).get hpx, Part.get_mem (o := φ p) hpx⟩⟩
    let C : CountablePartPreMble.{u} :=
      { carrier := CCarrier
        sets := { S : Set CCarrier | φ.preimage S ∈ ℬ }
        isSetAlgebra :=
          { empty_mem := by
              change φ.preimage ∅ ∈ ℬ
              have h0 : φ.preimage ∅ = ∅ := by ext p; simp
              rw [h0]; exact hℬ.empty_mem
            compl_mem := fun S hS ↦ by
              change φ.preimage Sᶜ ∈ ℬ
              have hc : φ.preimage Sᶜ = x.toFun.preimage Set.univ \ φ.preimage S := by
                rw [← hφ_dom]; ext p; simp only [PFun.mem_preimage, Set.mem_compl_iff,
                  Set.mem_sdiff, Set.mem_univ, true_and]
                exact ⟨fun ⟨c, hcS, hpc⟩ ↦ ⟨⟨c, hpc⟩, fun ⟨c', hc'S, hpc'⟩ ↦
                    hcS (Part.mem_unique hpc hpc' ▸ hc'S)⟩,
                  fun ⟨⟨c, hpc⟩, hnot⟩ ↦ ⟨c, fun hcS ↦ hnot ⟨c, hcS, hpc⟩, hpc⟩⟩
              rw [hc]; exact hℬ.sdiff_mem (x.preimage_mem A.isSetAlgebra.univ_mem) hS
            union_mem := fun S T hS hT ↦ by
              change φ.preimage (S ∪ T) ∈ ℬ
              have hu : φ.preimage (S ∪ T) = φ.preimage S ∪ φ.preimage T := by
                ext p; simp only [PFun.mem_preimage, Set.mem_union]; aesop
              rw [hu]; exact hℬ.union_mem hS hT }
        countable := inferInstance
        singleton_mem := fun c ↦ by
          cases c with
          | inl n =>
            have hs : φ.preimage {Sum.inl n} = (B_ n.down).1 ∩ x.toFun.preimage {a} := by
              ext p; simp [PFun.mem_preimage, hφ_inl p n.down]
            change φ.preimage {Sum.inl n} ∈ ℬ
            rw [hs]; exact hℬ.inter_mem (B_ n.down).2 (x.preimage_mem (A.singleton_mem a))
          | inr a' =>
            change φ.preimage {Sum.inr a'} ∈ ℬ
            by_cases hne : a' = a
            · subst hne
              have hs : φ.preimage {Sum.inr a'} = ∅ := by
                ext p; simp [PFun.mem_preimage, hφ_inr p a']
              rw [hs]; exact hℬ.empty_mem
            · have hs : φ.preimage {Sum.inr a'} = x.toFun.preimage {a'} := by
                ext p; simp [PFun.mem_preimage, hφ_inr p a', hne]
              rw [hs]; exact x.preimage_mem (A.singleton_mem a') }
    let gFun : CCarrier →. A.carrier := fun c ↦ match c with
      | Sum.inl _ => Part.some a
      | Sum.inr a' => Part.some a'
    have hcomp_fun : ∀ p a', a' ∈ (gFun.comp φ) p ↔ a' ∈ x.toFun p := fun p a' ↦ by
      change a' ∈ (φ p).bind gFun ↔ a' ∈ x.toFun p
      rw [Part.mem_bind_iff]
      refine ⟨fun ⟨c, hpc, hca'⟩ ↦ ?_, fun hpa' ↦ ?_⟩
      · cases c with
        | inl n =>
          have h1 := (hφ_inl p n.down).mp hpc
          have h2 : a' = a := Part.mem_some_iff.mp (by simpa [gFun] using hca')
          subst h2
          obtain ⟨_, rfl, hx⟩ := (PFun.mem_preimage _ _ _).mp h1.2
          exact hx
        | inr a'' =>
          have h1 := (hφ_inr p a'').mp hpc
          have h2 : a' = a'' := Part.mem_some_iff.mp (by simpa [gFun] using hca')
          subst h2
          obtain ⟨_, rfl, hx⟩ := (PFun.mem_preimage _ _ _).mp h1.2
          exact hx
      · by_cases heq : a' = a
        · subst heq
          obtain ⟨n, hpn⟩ := Set.mem_iUnion.mp
            (hsub ((PFun.mem_preimage _ _ _).mpr ⟨a', rfl, hpa'⟩))
          exact ⟨Sum.inl ⟨n⟩, (hφ_inl p n).mpr
            ⟨hpn, (PFun.mem_preimage _ _ _).mpr ⟨a', rfl, hpa'⟩⟩, Part.mem_some _⟩
        · exact ⟨Sum.inr a', (hφ_inr p a').mpr
            ⟨heq, (PFun.mem_preimage _ _ _).mpr ⟨a', rfl, hpa'⟩⟩, Part.mem_some _⟩
    let g : C ⟶ A :=
      { toFun := gFun
        preimage_mem := fun {U} hU ↦ by
          change φ.preimage (gFun.preimage U) ∈ ℬ
          rw [← PFun.preimage_comp]
          have hEq : (gFun.comp φ).preimage U = x.toFun.preimage U := by
            ext p; simp only [PFun.mem_preimage, hcomp_fun]
          rw [hEq]; exact x.preimage_mem hU }
    let y : (partF ⟨X, ℬ, hℬ⟩).obj C :=
      { toFun := φ
        preimage_mem := fun hS ↦ hS }
    have hxy : x ≤ (partF ⟨X, ℬ, hℬ⟩).map g y := fun p a' hpa' ↦ by
      rw [partF_map_apply, PartPreMbleHom.mem_comp_iff]
      exact Part.mem_bind_iff.mp ((hcomp_fun p a').mpr hpa')
    refine iInf_le_of_le C <| iInf_le_of_le g <| iInf_le_of_le y <| iInf_le_of_le hxy ?_
    have hfib : ∀ c : { c : C.carrier // a ∈ g.toFun c },
        ((σ.app C).obj y) c.1 =
          match c.1 with
          | Sum.inl n => μσ ⟨(B_ n.down).1 ∩ x.toFun.preimage {a},
              hℬ.inter_mem (B_ n.down).2 (x.preimage_mem (A.singleton_mem a))⟩
          | Sum.inr _ => 0 := fun ⟨c, hgc⟩ ↦ by
      rw [← eval_of_sigmaTrans σ C y c]
      cases c with
      | inl n =>
        have hEq : partResOne (X := ⟨X, ℬ, hℬ⟩) (y.toFun.preimage {Sum.inl n})
            (y.preimage_mem (C.singleton_mem (Sum.inl n))) =
            partResOne (X := ⟨X, ℬ, hℬ⟩) ((B_ n.down).1 ∩ x.toFun.preimage {a})
              (hℬ.inter_mem (B_ n.down).2 (x.preimage_mem (A.singleton_mem a))) := by
          apply PartPreMbleHom.ext; intro p u
          simp only [mem_partResOne_iff, PFun.mem_preimage, Set.mem_singleton_iff, exists_eq_left,
            y, hφ_inl p n.down]
        exact congrFun (congrArg
          (fun z : (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor.obj onePartObj ↦
            (σ.app onePartObj).obj z) hEq) ⟨PUnit.unit⟩
      | inr a' =>
        have ha' : a = a' := Part.mem_some_iff.mp (by simpa [g, gFun] using hgc)
        subst ha'
        have h0 : partResOne (X := ⟨X, ℬ, hℬ⟩) (y.toFun.preimage {Sum.inr a})
            (y.preimage_mem (C.singleton_mem (Sum.inr a))) =
            partResOne (X := ⟨X, ℬ, hℬ⟩) ∅ hℬ.empty_mem := by
          apply PartPreMbleHom.ext; intro p u
          simp only [mem_partResOne_iff, PFun.mem_preimage, Set.mem_singleton_iff, exists_eq_left,
            Set.mem_empty_iff_false, y, hφ_inr p a, ne_eq, not_true_eq_false, false_and]
        rw [h0, empty_of_sigmaTrans σ]
    let emb : ℕ → { c : C.carrier // a ∈ g.toFun c } := fun n ↦ ⟨Sum.inl ⟨n⟩, Part.mem_some a⟩
    have hemb_inj : Function.Injective emb := fun m n h ↦
      congrArg ULift.down (Sum.inl.inj (congrArg Subtype.val h))
    have htsum_eq : (∑' c : { c : C.carrier // a ∈ g.toFun c }, ((σ.app C).obj y) c.1) =
        ∑' n : ℕ, μσ ⟨(B_ n).1 ∩ x.toFun.preimage {a},
          hℬ.inter_mem (B_ n).2 (x.preimage_mem (A.singleton_mem a))⟩ := by
      refine tsum_eq_tsum_of_ne_zero_bij (fun n ↦ emb n.1)
        (fun _ _ h ↦ Subtype.ext (hemb_inj h)) ?_ ?_
      · rintro ⟨c, hgc⟩ hc
        cases c with
        | inl n =>
          refine ⟨⟨n.down, ?_⟩, rfl⟩
          have h1 := hfib ⟨Sum.inl n, hgc⟩
          simpa [Function.mem_support, h1] using hc
        | inr a' =>
          have h1 := hfib ⟨Sum.inr a', hgc⟩
          simp [Function.mem_support, h1] at hc
      · intro n; exact hfib (emb n.1)
    rw [htsum_eq]
    exact tsum_le_tsum fun n ↦ mono_of_sigmaTrans σ Set.inter_subset_left

private lemma sigmaCoverInf_lax {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ}
    (σ : SigmaTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG injPartMorphism)
    {A B : CountablePartPreMble.{u}} (f : A ⟶ B) (x : (partF ⟨X, ℬ, hℬ⟩).obj A)
    (b : B.carrier) :
    sigmaCoverInf σ ⟨(x.comp f).toFun.preimage {b}, (x.comp f).preimage_mem (B.singleton_mem b)⟩ ≤
      ∑' a : { a : A.carrier // b ∈ f.toFun a },
        sigmaCoverInf σ ⟨x.toFun.preimage {a.1}, x.preimage_mem (A.singleton_mem a.1)⟩ := by
  classical
  let μσ : { s : Set X // s ∈ ℬ } → ℝ≥0∞ := fun S ↦
    ((σ.app onePartObj).obj (partResOne (X := ⟨X, ℬ, hℬ⟩) S.1 S.2)) ⟨PUnit.unit⟩
  let ι := { a : A.carrier // b ∈ f.toFun a }
  let Xa : ι → { s : Set X // s ∈ ℬ } :=
    fun a ↦ ⟨x.toFun.preimage {a.1}, x.preimage_mem (A.singleton_mem a.1)⟩
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin ↦ ?_
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  have hterm_lt : ∀ a : ι, sigmaCoverInf σ (Xa a) < ⊤ := fun a ↦
    lt_of_le_of_lt (le_tsum (fun i : ι ↦ sigmaCoverInf σ (Xa i)) a) hfin
  have hchoose : ∀ a : ι, ∃ B_ : ℕ → { s : Set X // s ∈ ℬ },
      Pairwise (Disjoint on fun n ↦ (B_ n).1) ∧ (Xa a).1 ⊆ ⋃ n, (B_ n).1 ∧
      (∑' n, μσ (B_ n)) ≤ sigmaCoverInf σ (Xa a) + (ε : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (e a + 1) := by
    intro a
    have hpos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (e a + 1) := by
      refine ENNReal.mul_pos (ENNReal.coe_pos.mpr hε).ne' ?_
      exact pow_ne_zero _ (by simp)
    have hlt : sigmaCoverInf σ (Xa a) <
        sigmaCoverInf σ (Xa a) + (ε : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (e a + 1) :=
      ENNReal.lt_add_right (hterm_lt a).ne hpos.ne'
    obtain ⟨B_, hB_⟩ := iInf_lt_iff.mp hlt
    obtain ⟨hdisj, hB_⟩ := iInf_lt_iff.mp hB_
    obtain ⟨hsub, hle⟩ := iInf_lt_iff.mp hB_
    exact ⟨B_, hdisj, hsub, hle.le⟩
  choose B_ hB_disj hB_sub hB_le using hchoose
  let C : ι × ℕ → { s : Set X // s ∈ ℬ } :=
    fun p ↦ ⟨(B_ p.1 p.2).1 ∩ (Xa p.1).1, hℬ.inter_mem (B_ p.1 p.2).2 (Xa p.1).2⟩
  have hC_disj : Pairwise (Disjoint on fun p : ι × ℕ ↦ (C p).1) := by
    rintro ⟨a₁, m₁⟩ ⟨a₂, m₂⟩ hne
    change Disjoint ((B_ a₁ m₁).1 ∩ (Xa a₁).1) ((B_ a₂ m₂).1 ∩ (Xa a₂).1)
    by_cases ha : a₁ = a₂
    · subst ha
      have hm : m₁ ≠ m₂ := fun hm ↦ hne (hm ▸ rfl)
      exact (hB_disj a₁ hm).mono Set.inter_subset_left Set.inter_subset_left
    · refine Disjoint.mono Set.inter_subset_right Set.inter_subset_right ?_
      rw [Set.disjoint_left]
      intro u hu₁ hu₂
      obtain ⟨_, rfl, h1⟩ := (PFun.mem_preimage _ _ _).mp hu₁
      obtain ⟨_, rfl, h2⟩ := (PFun.mem_preimage _ _ _).mp hu₂
      exact ha (Subtype.ext (Part.mem_unique h1 h2))
  obtain ⟨D, hD_disj, hD_U, hD_sum⟩ :=
    exists_nat_reindexing_part hℬ C hC_disj μσ (empty_of_sigmaTrans σ)
  have hD_sub : (x.comp f).toFun.preimage {b} ⊆ ⋃ n, (D n).1 := by
    rw [hD_U]
    intro u hu
    obtain ⟨b₁, hb₁, huf⟩ := (PFun.mem_preimage _ _ _).mp hu
    have hb₁' : b₁ = b := hb₁
    rw [hb₁'] at huf
    obtain ⟨a, hua, hfa⟩ := (PartPreMbleHom.mem_comp_iff x f u b).mp huf
    have huXa : u ∈ (Xa ⟨a, hfa⟩).1 := (PFun.mem_preimage _ _ _).mpr ⟨a, rfl, hua⟩
    obtain ⟨m, hum⟩ := Set.mem_iUnion.mp (hB_sub ⟨a, hfa⟩ huXa)
    exact Set.mem_iUnion.mpr ⟨(⟨a, hfa⟩, m), hum, huXa⟩
  have hε_sum : (∑' a : ι, (ε : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (e a + 1)) ≤ ε := by
    calc ∑' a : ι, (ε : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (e a + 1)
        ≤ ∑' k : ℕ, (ε : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (k + 1) :=
          tsum_comp_le_tsum_of_injective he (fun k ↦ (ε : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (k + 1))
      _ = (ε : ℝ≥0∞) * ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := ENNReal.tsum_mul_left
      _ ≤ (ε : ℝ≥0∞) * 1 := mul_le_mul_right tsum_inv_two_pow_succ_le_one _
      _ = ε := mul_one _
  calc sigmaCoverInf σ ⟨(x.comp f).toFun.preimage {b}, (x.comp f).preimage_mem (B.singleton_mem b)⟩
      ≤ ∑' n, μσ (D n) :=
        iInf_le_of_le D <| iInf_le_of_le hD_disj <| iInf_le_of_le hD_sub le_rfl
    _ = ∑' p : ι × ℕ, μσ (C p) := hD_sum
    _ = ∑' a : ι, ∑' m : ℕ, μσ (C (a, m)) := tsum_prod'
    _ ≤ ∑' a : ι, ∑' m : ℕ, μσ (B_ a m) :=
        tsum_le_tsum fun a ↦ tsum_le_tsum fun m ↦ mono_of_sigmaTrans σ Set.inter_subset_left
    _ ≤ ∑' a : ι, (sigmaCoverInf σ (Xa a) + (ε : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (e a + 1)) :=
        tsum_le_tsum hB_le
    _ = (∑' a : ι, sigmaCoverInf σ (Xa a)) +
          ∑' a : ι, (ε : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (e a + 1) := tsum_add
    _ ≤ (∑' a : ι, sigmaCoverInf σ (Xa a)) + ε := add_le_add le_rfl hε_sum

/-- Explicit cover-infimum formula for `rightAdjointLax` on `Σ`-transformations of
`(partF X, partG, Σ)`. -/
theorem part_rightAdjointLax_apply {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ}
    (σ : SigmaTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG injPartMorphism)
    (A : CountablePartPreMble.{u}) (x : (partF ⟨X, ℬ, hℬ⟩).obj A) (a : A.carrier) :
    ((rightAdjointLax partG_preservesSupOn_inj σ).app A).obj x a =
      ⨅ (B_ : ℕ → { s : Set X // s ∈ ℬ }) (_ : Pairwise (Disjoint on fun n ↦ (B_ n).1))
        (_ : x.toFun.preimage {a} ⊆ ⋃ n, (B_ n).1),
        ∑' n, ((σ.app onePartObj).obj (partResOne (X := ⟨X, ℬ, hℬ⟩) (B_ n).1 (B_ n).2))
          ⟨PUnit.unit⟩ := by
  let τ : LaxSigmaTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG injPartMorphism :=
    { app := fun D ↦
        { obj := fun y d ↦
            sigmaCoverInf σ ⟨y.toFun.preimage {d}, y.preimage_mem (D.singleton_mem d)⟩
          map := fun {y₁ y₂} h ↦
            @homOfLE (partG.obj D) _ _ _ fun d ↦ by
              let y₁' : (partF ⟨X, ℬ, hℬ⟩).obj D := y₁
              let y₂' : (partF ⟨X, ℬ, hℬ⟩).obj D := y₂
              have hle : y₁' ≤ y₂' := @leOfHom ((partF ⟨X, ℬ, hℬ⟩).obj D) _ y₁' y₂' h
              refine sigmaCoverInf_mono σ fun p hp ↦ ?_
              obtain ⟨d₁, hd₁, hp1⟩ := (PFun.mem_preimage _ _ _).mp hp
              rw [Set.mem_singleton_iff.mp hd₁] at hp1
              exact (PFun.mem_preimage _ _ _).mpr ⟨d, rfl, hle p d hp1⟩
          map_id := fun _ ↦ rfl
          map_comp := fun _ _ ↦ rfl }
      strict_mem := fun {D E f} hf y ↦ by
        have hf' := (injPartMorphism_iff f).mp hf
        let y' : (partF ⟨X, ℬ, hℬ⟩).obj D := y
        funext e
        change ∑' d : { d : D.carrier // e ∈ f.toFun d },
            sigmaCoverInf σ ⟨y'.toFun.preimage {d.1}, y'.preimage_mem (D.singleton_mem d.1)⟩ =
          sigmaCoverInf σ ⟨(y'.comp f).toFun.preimage {e},
            (y'.comp f).preimage_mem (E.singleton_mem e)⟩
        by_cases hex : ∃ d : D.carrier, e ∈ f.toFun d
        · obtain ⟨d₀, hd₀⟩ := hex
          rw [tsum_eq_single (⟨d₀, hd₀⟩ : { d : D.carrier // e ∈ f.toFun d })
            fun ⟨_, hd⟩ hne ↦ (hne (Subtype.ext (hf' hd hd₀))).elim]
          congr 1; apply Subtype.ext; ext p
          rw [PFun.mem_preimage, PFun.mem_preimage]
          refine ⟨fun ⟨d₁, hd₁, hpd⟩ ↦ ?_, fun ⟨e₁, he₁, hpe⟩ ↦ ?_⟩
          · rw [Set.mem_singleton_iff.mp hd₁] at hpd
            exact ⟨e, rfl, (PartPreMbleHom.mem_comp_iff y' f p e).mpr ⟨d₀, hpd, hd₀⟩⟩
          · rw [Set.mem_singleton_iff.mp he₁] at hpe
            obtain ⟨d, hpd, hde⟩ := (PartPreMbleHom.mem_comp_iff y' f p e).mp hpe
            exact ⟨d₀, rfl, hf' hde hd₀ ▸ hpd⟩
        · have : IsEmpty { d : D.carrier // e ∈ f.toFun d } := ⟨fun ⟨d, hd⟩ ↦ hex ⟨d, hd⟩⟩
          rw [tsum_empty]
          have hempty : (⟨(y'.comp f).toFun.preimage {e},
              (y'.comp f).preimage_mem (E.singleton_mem e)⟩ : { s : Set X // s ∈ ℬ }) =
              ⟨∅, hℬ.empty_mem⟩ := by
            apply Subtype.ext; ext p
            simp only [PFun.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
              iff_false, not_exists]
            rintro e₁ ⟨rfl, hpe⟩
            obtain ⟨d, _, hde⟩ := (PartPreMbleHom.mem_comp_iff y' f p e₁).mp hpe
            exact hex ⟨d, hde⟩
          rw [hempty, sigmaCoverInf_empty σ]
      lax := fun f y b ↦ sigmaCoverInf_lax σ f y b }
  have hτ : τ = rightAdjointLax partG_preservesSupOn_inj σ :=
    lax_eq_rightAdjointLax_of_comonadInfFormula partG_preservesSupOn_inj σ τ fun D y ↦
      funext fun d ↦ sigmaCoverInf_eq_comonadInfFormula σ D y d
  rw [← hτ]
  rfl

/-- The premeasure `μ̲` obtained by strictifying an inner premeasure `μ` via `strictifyColax`. -/
noncomputable def InnerPremeasure.underPremeasure {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ} (μ : InnerPremeasure X hℬ) : Premeasure X hℬ :=
  strictToPremeasurePart
    (strictifyColax partG_preservesNonemptyInfOn_inj (part_hasColaxTop ⟨X, ℬ, hℬ⟩)
      (part_satisfiesStrictness ⟨X, ℬ, hℬ⟩) partG_preservesSupOn_inj μ.toPartColaxTrans)

/-- Evaluation of `μ.underPremeasure` recovers `μ.under`. -/
@[simp]
lemma InnerPremeasure.underPremeasure_apply {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ} (μ : InnerPremeasure X hℬ)
    (B : { s : Set X // s ∈ ℬ }) : μ.underPremeasure B = μ.under B := by
  let τ := strictifyColax partG_preservesNonemptyInfOn_inj (part_hasColaxTop ⟨X, ℬ, hℬ⟩)
    (part_satisfiesStrictness ⟨X, ℬ, hℬ⟩) partG_preservesSupOn_inj μ.toPartColaxTrans
  let xB : PartPreMbleHom ⟨X, ℬ, hℬ⟩ onePartObj.{u}.toPremeasurableSpace :=
    partResOne (X := ⟨X, ℬ, hℬ⟩) B.1 B.2
  have h3 : (τ.app onePartObj).obj xB =
      ((rightAdjointLax partG_preservesSupOn_inj
        (ColaxSigmaTrans.forget μ.toPartColaxTrans)).app onePartObj).obj xB :=
    calc (τ.app onePartObj).obj xB
        = (((StrictPosetTrans.toLax injPartMorphism τ).app onePartObj).obj xB) :=
          (StrictPosetTrans.toLax_app_obj τ onePartObj xB).symm
      _ = _ := by
          rw [toLax_strictifyColax partG_preservesNonemptyInfOn_inj
            (part_hasColaxTop ⟨X, ℬ, hℬ⟩) (part_satisfiesStrictness ⟨X, ℬ, hℬ⟩)
            partG_preservesSupOn_inj μ.toPartColaxTrans, colaxUnder_apply]
  have h4 := part_rightAdjointLax_apply (ColaxSigmaTrans.forget μ.toPartColaxTrans)
    onePartObj xB ⟨PUnit.unit⟩
  change ((τ.app onePartObj).obj xB) ⟨PUnit.unit⟩ = μ.under B
  rw [h3, h4, InnerPremeasure.under_def]
  have hxB : xB.toFun.preimage {⟨PUnit.unit⟩} = B.1 :=
    partResOne_preimage (X := ⟨X, ℬ, hℬ⟩) B.1 B.2
  rw [hxB]
  refine iInf_congr fun B_ ↦ iInf_congr fun _ ↦ iInf_congr fun _ ↦ tsum_congr fun n ↦ ?_
  let xBn : PartPreMbleHom ⟨X, ℬ, hℬ⟩ onePartObj.{u}.toPremeasurableSpace :=
    partResOne (X := ⟨X, ℬ, hℬ⟩) (B_ n).1 (B_ n).2
  have hfg := congrFun (ColaxSigmaTrans.forget_app_obj μ.toPartColaxTrans onePartObj xBn)
    ⟨PUnit.unit⟩
  have hcol := InnerPremeasure.toPartColaxTrans_app_obj μ onePartObj xBn ⟨PUnit.unit⟩
  rw [hfg, hcol]
  congr 1; exact Subtype.ext (partResOne_preimage (X := ⟨X, ℬ, hℬ⟩) (B_ n).1 (B_ n).2)

/-- Under the correspondence between inner premeasures, premeasures, and `Σ`-transformations,
`strictifyColax` sends `μ.toPartColaxTrans` to `μ.underPremeasure.toPartStrictTrans`. -/
theorem strictifyColax_toPartColaxTrans {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ} (μ : InnerPremeasure X hℬ) :
    strictifyColax partG_preservesNonemptyInfOn_inj (part_hasColaxTop ⟨X, ℬ, hℬ⟩)
      (part_satisfiesStrictness ⟨X, ℬ, hℬ⟩) partG_preservesSupOn_inj μ.toPartColaxTrans =
      μ.underPremeasure.toPartStrictTrans :=
  (toPartStrictTrans_strictToPremeasurePart _).symm

/-- Universal property of `InnerPremeasure.underPremeasure`: right adjoint to the inclusion
`Premeasure X hℬ ↪ InnerPremeasure X hℬ`. -/
lemma InnerPremeasure.le_underPremeasure_iff {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ} (ν : Premeasure X hℬ) (μ : InnerPremeasure X hℬ) :
    ν ≤ μ.underPremeasure ↔ ν.toInnerPremeasure ≤ μ := by
  have hgc := gc_toColax_strictifyColax partG_preservesNonemptyInfOn_inj
    (part_hasColaxTop ⟨X, ℬ, hℬ⟩) (part_satisfiesStrictness ⟨X, ℬ, hℬ⟩)
    partG_preservesSupOn_inj ν.toPartStrictTrans μ.toPartColaxTrans
  have htocolax : StrictPosetTrans.toColax injPartMorphism ν.toPartStrictTrans =
      ν.toInnerPremeasure.toPartColaxTrans :=
    ColaxSigmaTrans.ext fun A x ↦ funext fun a ↦ by
      let x' : (partF ⟨X, ℬ, hℬ⟩).obj A := x
      exact (congrFun (StrictPosetTrans.toColax_app_obj (S := injPartMorphism)
          ν.toPartStrictTrans A x) a).trans
        ((Premeasure.toPartStrictTrans_app_obj ν A x' a).trans
          ((Premeasure.toInnerPremeasure_apply ν _).symm.trans
            (InnerPremeasure.toPartColaxTrans_app_obj ν.toInnerPremeasure A x' a).symm))
  rw [htocolax] at hgc
  exact (le_strictToPremeasurePart_iff ν _).trans <| hgc.symm.trans <|
    partTrans_le_iff_of_eval (InnerPremeasure.toPartColaxTrans_app_obj ν.toInnerPremeasure)
      (InnerPremeasure.toPartColaxTrans_app_obj μ)

end Papers.arxiv_2210_01720
