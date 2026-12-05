module
/-
Source paper attribution (adapted work):
Authors: Abha Tripathi and S. P. Tiwari.
Title: "On categories of spaces with L-fuzzy partitions, L-fuzzy closure system spaces and
coalgebras (dialgebras)", arXiv:2212.08520 (v1), https://arxiv.org/abs/2212.08520.
Copyright (c) 2022 Abha Tripathi and S. P. Tiwari. Licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties of any kind
(CC BY 4.0, Section 5 disclaimer of warranties).
Adaptation notice: This Lean 4 module is an AI-generated formalization adapted and modified
from the source preprint; nothing herein implies endorsement by the original authors or licensors.
-/

public import Papers.arxiv_2212_08520.PartitionCategories
public import Papers.arxiv_2212_08520.ClosureDualities

/-!
# Categorical Functors Between Partition, Approximation, and Closure System Spaces

Formalization of the partition, approximation, and closure-system functorial constructions
of Section 4 (`Propositions 4.5–4.7`, `Proposition 4.9(1)–(3)`, and the left square of
`Figure 3` `\label{fig,2}`) of Abha Tripathi and S. P. Tiwari, *On categories of spaces with
$L$-fuzzy partitions, $L$-fuzzy closure system spaces and coalgebras (dialgebras)*
(`arXiv:2212.08520v1`), under standard Lean axioms:

1. **Partition-induced closure systems and functor $F_3$** (`Proposition 4.5` `\label{3.3}`,
   `Propositions 4.6–4.7` `\label{2}`, `\label{F_3}`):
   - `approxToClosureSys` ($\Upsilon_R$) and `LFuzzyPartitionSpace.partitionClosureSys`
     ($\Upsilon_{\mathcal{P}}$), together with proofs that both are enriched, strong $L$-fuzzy
     closure systems.
   - `exists_fpMap_not_fcssHom_unitInterval`: counterexample on `unitInterval` showing that a
     non-index-compatible `FPMap` at scale $l = 1/2$ need not induce an $\mathbf{FCSS}$-morphism.
   - `fpsToFcssFunctor`, `fpsToEfcssFunctor` ($F_3$), `fpsToEfcssFunctor_comp_inclusion`,
     `strictFpsToFcssFunctor`, and `strictFpsToEfcssFunctor`.
2. **Functors $F_2, F_2^{-1}$ between $\mathbf{FAS}$ and $\mathbf{FCSS}$, and Figure 3 (left)**
   (`Proposition 4.9(1)–(3)` `\label{f}`):
   - `fasToFcssFunctor` ($F_2$), `fasToEfcssFunctor`, `fasToEfcssFunctor_comp_inclusion`, and
     strict commutativity of the left square of `Figure 3`:
     `fpsToFasFunctor_comp_fasToEfcssFunctor`, `fpsToFasFunctor_comp_fasToFcssFunctor`,
     `fpsToFasFunctor_comp_fasToFcssFunctor_eq_fpsToFcssFunctor`, and
     `strictFpsToFasFunctor_comp_fasToFcssFunctor`.
   - `closureSysToRel` ($R_\Upsilon$), `fcssToFasFunctor` ($F_2^{-1}$), `IsFuzzyPreorder`,
     `isFuzzyPreorder_closureSysToRel` under `[IsIdempotentMul L]`, and counterexamples on
     `unitInterval` (`exists_efcss_not_isFuzzyPreorder_closureSysToRel_unitInterval`,
     `not_fcssToFas_comp_fasToFcss_eq_id_unitInterval`,
     `not_fasToFcss_comp_fcssToFas_eq_id_unitInterval`).
   - Exact transpose recovery (`IsFuzzyPreorder.closureSysToRel_approxToClosureSys`) and
     argument-aligned recovery (`closureSysToRelRep`,
     `IsFuzzyPreorder.closureSysToRelRep_approxToClosureSys`, `fcssToFasRepFunctor`).
3. **Concrete parity-partition verification**:
   - Evaluation of both paths of the left square of `Figure 3` on `natParityPartition` over
     `unitInterval` at the non-constant fuzzy set `natParityZeroOneHalf`
     (`leftSquare_natParityPartition_apply`).
-/

namespace Papers.arxiv_2212_08520

public section

open CategoryTheory
open scoped Quantale unitInterval

/-! ### 1. Upper-Approximation and Partition Closure Systems, and Functor $F_3$ -/

section ApproxAndPartitionClosureSys

universe u v

/-- The $L$-fuzzy closure system $\Upsilon_R(f) = \bigwedge_{x \in X} (\overline{R}(f)(x) \to f(x))$
induced by an $L$-fuzzy binary relation `R : X → X → L`. -/
@[expose] def approxToClosureSys {L : Type*} [Semigroup L] [CompleteLattice L]
    {X : Type*} (R : X → X → L) (f : FuzzySet.LFuzzySet L X) : L :=
  ⨅ x : X, upperApprox R f x ⇨ᵣ f x

/-- Definitional unfolding of `approxToClosureSys`. -/
lemma approxToClosureSys_def {L : Type*} [Semigroup L] [CompleteLattice L]
    {X : Type*} (R : X → X → L) (f : FuzzySet.LFuzzySet L X) :
    approxToClosureSys R f = ⨅ x : X, upperApprox R f x ⇨ᵣ f x := rfl

@[simp, grind =] lemma approxToClosureSys_apply {L : Type*} [Semigroup L] [CompleteLattice L]
    {X : Type*} (R : X → X → L) (f : FuzzySet.LFuzzySet L X) :
    approxToClosureSys R f = ⨅ x : X, upperApprox R f x ⇨ᵣ f x := rfl

/-- The $L$-fuzzy closure system
$\Upsilon_{\mathcal{P}}(f) = \bigwedge_{x \in X} (F^\uparrow_{\xi(x)}[f] \to f(x))$ induced on
`P.carrier` by the direct $F^\uparrow$-transform of an $L$-fuzzy partition space `P`. -/
@[expose] noncomputable def LFuzzyPartitionSpace.partitionClosureSys {L : Type u}
  [CompleteLattice L]
    [Monoid L] (P : LFuzzyPartitionSpace.{u, v} L) (f : FuzzySet.LFuzzySet L P.carrier) : L :=
  ⨅ x : P.carrier, P.upperFTransform (P.indexMap x) f ⇨ᵣ f x

/-- Definitional unfolding of `LFuzzyPartitionSpace.partitionClosureSys`. -/
lemma LFuzzyPartitionSpace.partitionClosureSys_def {L : Type u} [CompleteLattice L] [Monoid L]
    (P : LFuzzyPartitionSpace.{u, v} L) (f : FuzzySet.LFuzzySet L P.carrier) :
    P.partitionClosureSys f = ⨅ x : P.carrier, P.upperFTransform (P.indexMap x) f ⇨ᵣ f x := rfl

@[simp, grind =] lemma LFuzzyPartitionSpace.partitionClosureSys_apply {L : Type u}
    [CompleteLattice L] [Monoid L] (P : LFuzzyPartitionSpace.{u, v} L)
    (f : FuzzySet.LFuzzySet L P.carrier) :
    P.partitionClosureSys f = ⨅ x : P.carrier, P.upperFTransform (P.indexMap x) f ⇨ᵣ f x := rfl

/-- `P.partitionClosureSys` coincides with `approxToClosureSys P.partitionRel`. -/
theorem LFuzzyPartitionSpace.partitionClosureSys_eq_approxToClosureSys {L : Type u}
    [CompleteLattice L] [Monoid L] (P : LFuzzyPartitionSpace.{u, v} L) :
    P.partitionClosureSys = approxToClosureSys P.partitionRel := by
  ext f
  rw [LFuzzyPartitionSpace.partitionClosureSys_def, approxToClosureSys_def]
  simp only [LFuzzyPartitionSpace.upperApprox_partitionRel]

section CommQuantale

variable {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]

/-- Shared continuity transfer from scaled upper-operator bounds to induced closure systems. -/
theorem sys_mul_le_of_op_zadehPull_mul_le {X Y : Type*}
    {opX : FuzzySet.LFuzzySet L X → FuzzySet.LFuzzySet L X}
    {opY : FuzzySet.LFuzzySet L Y → FuzzySet.LFuzzySet L Y} {φ : X → Y} {l : L}
    (hop : ∀ (x : X) (g : FuzzySet.LFuzzySet L Y),
      opX (zadehPull φ g) x * l ≤ zadehPull φ (opY g) x)
    (g : FuzzySet.LFuzzySet L Y) :
    (⨅ y : Y, opY g y ⇨ᵣ g y) * l ≤ ⨅ x : X, opX (zadehPull φ g) x ⇨ᵣ zadehPull φ g x := by
  refine le_iInf fun x ↦ ?_
  have hx : opX (zadehPull φ g) x ≤ l ⇨ᵣ opY g (φ x) :=
    le_rightMulResiduation_iff.mpr (hop x g)
  calc (⨅ y : Y, opY g y ⇨ᵣ g y) * l
      = l * ⨅ y : Y, opY g y ⇨ᵣ g y := mul_comm _ _
    _ ≤ l * (opY g (φ x) ⇨ᵣ g (φ x)) :=
        mul_le_mul_right (iInf_le (fun y ↦ opY g y ⇨ᵣ g y) (φ x)) l
    _ ≤ (l ⇨ᵣ opY g (φ x)) ⇨ᵣ g (φ x) :=
        mul_rightMulResiduation_le_rightMulResiduation l (opY g (φ x)) (g (φ x))
    _ ≤ opX (zadehPull φ g) x ⇨ᵣ zadehPull φ g x :=
        rightMulResiduation_anti_left (g (φ x)) hx

/-- In a commutative quantale, `approxToClosureSys R` is an enriched $L$-fuzzy closure system. -/
theorem isEnrichedClosureSystem_approxToClosureSys {X : Type*} (R : X → X → L) :
    IsEnrichedClosureSystem (approxToClosureSys R) :=
  isEnrichedClosureSystem_iff.mpr fun a f ↦ by
    simp only [approxToClosureSys_apply, fuzzyImp_apply, constFuzzy_apply]
    refine iInf_mono fun x ↦ ?_
    rw [← mul_rightMulResiduation, mul_comm _ a]
    have hmul : a * upperApprox R (fuzzyImp (constFuzzy X a) f) x =
        upperApprox R (constFuzzy X a * fuzzyImp (constFuzzy X a) f) x := by
      rw [upperApprox_constFuzzy_mul R a (fuzzyImp (constFuzzy X a) f), lFuzzySet_mul_apply,
        constFuzzy_apply]
    rw [hmul]
    exact rightMulResiduation_anti_left (f x)
      (upperApprox_mono R (fun y ↦ Quantale.rightMulResiduation_le_iff_mul_le.mp le_rfl) x)

/-- In a commutative quantale, `approxToClosureSys R` is a strong $L$-fuzzy closure system. -/
theorem isStrongClosureSystem_approxToClosureSys {X : Type*} (R : X → X → L) :
    IsStrongClosureSystem (approxToClosureSys R) :=
  isStrongClosureSystem_iff.mpr fun a f ↦ by
    simp only [approxToClosureSys_apply, lFuzzySet_mul_apply, constFuzzy_apply,
      upperApprox_constFuzzy_mul]
    exact iInf_mono fun x ↦
      rightMulResiduation_le_mul_rightMulResiduation_mul a (upperApprox R f x) (f x)

/-- In a commutative quantale, `P.partitionClosureSys` is an enriched $L$-fuzzy closure system. -/
theorem isEnrichedClosureSystem_partitionClosureSys (P : LFuzzyPartitionSpace.{u, v} L) :
    IsEnrichedClosureSystem P.partitionClosureSys :=
  P.partitionClosureSys_eq_approxToClosureSys ▸
    isEnrichedClosureSystem_approxToClosureSys P.partitionRel

/-- In a commutative quantale, `P.partitionClosureSys` is a strong $L$-fuzzy closure system. -/
theorem isStrongClosureSystem_partitionClosureSys (P : LFuzzyPartitionSpace.{u, v} L) :
    IsStrongClosureSystem P.partitionClosureSys :=
  P.partitionClosureSys_eq_approxToClosureSys ▸
    isStrongClosureSystem_approxToClosureSys P.partitionRel

end CommQuantale

section IntegralQuantale

variable {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
  [MultiplicativeLattice.IsIntegral L]

/-- Over an integral commutative quantale, `approxToClosureSys R` is an $L$-fuzzy closure system. -/
theorem isLFuzzyClosureSystem_approxToClosureSys {X : Type*} (R : X → X → L) :
    IsLFuzzyClosureSystem (approxToClosureSys R) := by
  refine isLFuzzyClosureSystem_iff.mpr ⟨le_antisymm (le_one _) (le_iInf fun x ↦
    (rightMulResiduation_one (upperApprox R 1 x)).symm.le), fun S ↦ le_iInf fun x ↦ ?_⟩
  rw [le_rightMulResiduation_iff, FuzzySet.LFuzzySet.sInf_apply]
  refine le_sInf fun y hy ↦ ?_
  rcases hy with ⟨g, hgS, rfl⟩
  have h1 : (⨅ f ∈ S, approxToClosureSys R f) ≤ upperApprox R g x ⇨ᵣ g x :=
    (iInf₂_le g hgS).trans (iInf_le (fun y ↦ upperApprox R g y ⇨ᵣ g y) x)
  have h2 : upperApprox R (sInf S) x ≤ upperApprox R g x :=
    upperApprox_mono R (sInf_le hgS) x
  exact ((mul_le_mul_left h1 _).trans (mul_le_mul_right h2 _)).trans
    (rightMulResiduation_mul_le (upperApprox R g x) (g x))

/-- Over an integral commutative quantale, `P.partitionClosureSys` is an $L$-fuzzy closure
system. -/
theorem isLFuzzyClosureSystem_partitionClosureSys (P : LFuzzyPartitionSpace.{u, v} L) :
    IsLFuzzyClosureSystem P.partitionClosureSys :=
  P.partitionClosureSys_eq_approxToClosureSys ▸
    isLFuzzyClosureSystem_approxToClosureSys P.partitionRel

/-- Bundled $L$-fuzzy closure system space `(P.carrier, P.partitionClosureSys)` induced by `P`. -/
@[expose] noncomputable def LFuzzyPartitionSpace.toLFuzzyClosureSystemSpace
    (P : LFuzzyPartitionSpace.{u, v} L) : LFuzzyClosureSystemSpace.{u, v} L :=
  ⟨P.carrier, P.partitionClosureSys, isLFuzzyClosureSystem_partitionClosureSys P⟩

@[simp] lemma LFuzzyPartitionSpace.toLFuzzyClosureSystemSpace_carrier
    (P : LFuzzyPartitionSpace.{u, v} L) : P.toLFuzzyClosureSystemSpace.carrier = P.carrier := rfl

@[simp] lemma LFuzzyPartitionSpace.toLFuzzyClosureSystemSpace_sys
    (P : LFuzzyPartitionSpace.{u, v} L) :
    P.toLFuzzyClosureSystemSpace.sys = P.partitionClosureSys := rfl

/-- Every index-compatible `FPMap` induces an `FCSS`-morphism between partition closure systems. -/
@[expose] noncomputable def FPMap.IsIndexCompatible.toFCSSHom
    {P Q : LFuzzyPartitionSpace.{u, v} L} {f : FPMap P Q} (hf : f.IsIndexCompatible) :
    LFuzzyClosureSystemSpace.Hom P.toLFuzzyClosureSystemSpace Q.toLFuzzyClosureSystemSpace where
  toFun := f.toFun
  exists_scale := by
    obtain ⟨l, hl, hpull⟩ := f.exists_upperFTransform_zadehPull_le
    refine ⟨l, hl, fun (g : FuzzySet.LFuzzySet L Q.carrier) ↦ ?_⟩
    change Q.partitionClosureSys g * l ≤ P.partitionClosureSys (zadehPull f.toFun g)
    rw [LFuzzyPartitionSpace.partitionClosureSys_apply,
      LFuzzyPartitionSpace.partitionClosureSys_apply]
    refine sys_mul_le_of_op_zadehPull_mul_le
      (opX := fun h ↦ ⟨fun x ↦ P.upperFTransform (P.indexMap x) h⟩)
      (opY := fun h ↦ ⟨fun y ↦ Q.upperFTransform (Q.indexMap y) h⟩) (fun x h ↦ ?_) g
    change P.upperFTransform (P.indexMap x) (zadehPull f.toFun h) * l ≤
      Q.upperFTransform (Q.indexMap (f.toFun x)) h
    rw [hf.indexMap_apply x]
    exact hpull (P.indexMap x) h

@[simp, grind =] lemma FPMap.IsIndexCompatible.toFCSSHom_toFun
    {P Q : LFuzzyPartitionSpace.{u, v} L} {f : FPMap P Q} (hf : f.IsIndexCompatible) :
    hf.toFCSSHom.toFun = f.toFun := rfl

end IntegralQuantale

section EnrichedPartitionSpace

variable {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
  [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L]

/-- Bundled enriched $L$-fuzzy closure system space `(P.carrier, P.partitionClosureSys)`. -/
@[expose] noncomputable def LFuzzyPartitionSpace.toEnrichedLFuzzyClosureSystemSpace
    (P : LFuzzyPartitionSpace.{u, v} L) : EnrichedLFuzzyClosureSystemSpace.{u, v} L :=
  ⟨P.toLFuzzyClosureSystemSpace, isEnrichedClosureSystem_partitionClosureSys P⟩

@[simp] lemma LFuzzyPartitionSpace.toEnrichedLFuzzyClosureSystemSpace_obj
    (P : LFuzzyPartitionSpace.{u, v} L) :
    P.toEnrichedLFuzzyClosureSystemSpace.obj = P.toLFuzzyClosureSystemSpace := rfl

end EnrichedPartitionSpace

end ApproxAndPartitionClosureSys

section FunctorF3

universe u v

private noncomputable def boolHalfPartition : LFuzzyPartitionSpace unitInterval where
  carrier := Bool; idx := Bool
  part
    | false => ⟨fun | false => 1 | true => ⟨1 / 2, by norm_num, by norm_num⟩⟩
    | true => ⟨fun | false => 0 | true => 1⟩
  normal j := isNormalFuzzySet_iff.mpr ⟨j, by cases j <;> rfl⟩
  unique_core
    | false => ⟨false, rfl, fun j hj ↦ by
        dsimp only at hj; rw [mem_fuzzyCore_iff] at hj
        cases j <;> [rfl; exact False.elim (zero_ne_one hj)]⟩
    | true => ⟨true, rfl, fun j hj ↦ by
        dsimp only at hj; rw [mem_fuzzyCore_iff] at hj
        cases j
        · exact False.elim (by have hv := congr_arg Subtype.val hj; norm_num at hv)
        · rfl⟩

private noncomputable def boolHalfSwapFPMap : boolHalfPartition ⟶ boolHalfPartition where
  toFun := Bool.not; idxMap := fun _ ↦ false; rel := Set.univ; graph_mem _ := Set.mem_univ _
  exists_scale := ⟨⟨1 / 2, by norm_num, by norm_num⟩, by rw [← Subtype.coe_lt_coe]; norm_num,
    fun (x : Bool) (j : Bool) ↦ by
      rw [← Subtype.coe_le_coe, Set.Icc.coe_mul]
      dsimp [boolHalfPartition]; cases j <;> cases x <;> norm_num⟩

/-- Counterexample on `unitInterval`: without index compatibility
(`Q.indexMap ∘ φ = ψ ∘ P.indexMap`), a valid `FPMap` need not induce an `FCSS`-morphism. -/
theorem exists_fpMap_not_fcssHom_unitInterval :
    ∃ (P Q : LFuzzyPartitionSpace.{0, 0} unitInterval) (f : P ⟶ Q),
      ¬ ∃ g : P.toLFuzzyClosureSystemSpace ⟶ Q.toLFuzzyClosureSystemSpace,
        g.toFun = f.toFun := by
  refine ⟨boolHalfPartition, boolHalfPartition, boolHalfSwapFPMap, fun ⟨g, hg⟩ ↦ ?_⟩
  obtain ⟨l, hl, hscale⟩ := g.exists_scale
  let x₀ : boolHalfPartition.carrier := false
  let z₀ : boolHalfPartition.carrier := true
  let j₀ : boolHalfPartition.idx := false
  let j₁ : boolHalfPartition.idx := true
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let ind₀ : FuzzySet.LFuzzySet unitInterval boolHalfPartition.carrier := crispIndicator {x₀}
  have hspec : boolHalfPartition.partitionClosureSys ind₀ * l ≤
      boolHalfPartition.partitionClosureSys (zadehPull g.toFun ind₀) := hscale ind₀
  have hg' : (g.toFun : boolHalfPartition.carrier → boolHalfPartition.carrier) =
      boolHalfSwapFPMap.toFun := hg
  rw [hg'] at hspec
  have hif : boolHalfPartition.indexMap x₀ = j₀ := boolHalfPartition.indexMap_eq_iff.mpr rfl
  have hit : boolHalfPartition.indexMap z₀ = j₁ := boolHalfPartition.indexMap_eq_iff.mpr rfl
  have hsys_one : boolHalfPartition.partitionClosureSys ind₀ = 1 := by
    rw [LFuzzyPartitionSpace.partitionClosureSys_apply]
    refine le_antisymm (le_one _) (le_iInf fun b ↦ ?_)
    cases b
    · change 1 ≤ boolHalfPartition.upperFTransform (boolHalfPartition.indexMap x₀) ind₀ ⇨ᵣ ind₀ x₀
      have hi0 : ind₀ x₀ = 1 := crispIndicator_singleton_self x₀
      rw [hi0, rightMulResiduation_one]
    · change 1 ≤ boolHalfPartition.upperFTransform (boolHalfPartition.indexMap z₀) ind₀ ⇨ᵣ ind₀ z₀
      have htr : boolHalfPartition.upperFTransform (boolHalfPartition.indexMap z₀) ind₀ = ⊥ := by
        rw [hit]; exact boolHalfPartition.upperFTransform_crispIndicator_singleton j₁ x₀
      rw [htr, bot_rightMulResiduation]
  have hpull_le : boolHalfPartition.partitionClosureSys
      (zadehPull boolHalfSwapFPMap.toFun ind₀) ≤ ⊥ := by
    rw [LFuzzyPartitionSpace.partitionClosureSys_apply]
    refine (iInf_le _ x₀).trans ?_
    have hswap : boolHalfSwapFPMap.toFun x₀ = z₀ := rfl
    have hzx : zadehPull boolHalfSwapFPMap.toFun ind₀ x₀ = ⊥ := by
      rw [zadehPull_apply, hswap]
      exact crispIndicator_singleton_of_ne (show z₀ ≠ x₀ from Bool.noConfusion)
    have hge : half ≤ boolHalfPartition.upperFTransform (boolHalfPartition.indexMap x₀)
        (zadehPull boolHalfSwapFPMap.toFun ind₀) := by
      rw [hif, LFuzzyPartitionSpace.upperFTransform_apply]
      refine le_iSup_of_le z₀ ?_
      have hzz : zadehPull boolHalfSwapFPMap.toFun ind₀ z₀ = 1 := crispIndicator_singleton_self x₀
      have hp : boolHalfPartition.part j₀ z₀ = half := rfl
      rw [hp, hzz, mul_one]
    rw [hzx]
    refine (rightMulResiduation_anti_left ⊥ hge).trans ?_
    by_contra! hpos
    have hhpos : (⊥ : unitInterval) < half := by rw [← Subtype.coe_lt_coe]; norm_num [half]
    have hmul_le : half * (half ⇨ᵣ ⊥) ≤ ⊥ :=
      Quantale.rightMulResiduation_le_iff_mul_le.mp le_rfl
    exact (bot_lt_mul' hhpos hpos).not_ge hmul_le
  rw [hsys_one, one_mul] at hspec
  exact hl.not_ge (hspec.trans hpull_le)

variable {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
  [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L]

/-- Every index-compatible `FPMap` induces an `EFCSS`-morphism between enriched partition closure
system spaces. -/
@[expose] noncomputable def FPMap.IsIndexCompatible.toEFCSSHom
    {P Q : LFuzzyPartitionSpace.{u, v} L} {f : FPMap P Q} (hf : f.IsIndexCompatible) :
    P.toEnrichedLFuzzyClosureSystemSpace ⟶ Q.toEnrichedLFuzzyClosureSystemSpace :=
  ObjectProperty.homMk hf.toFCSSHom

@[simp, grind =] lemma FPMap.IsIndexCompatible.toEFCSSHom_hom
    {P Q : LFuzzyPartitionSpace.{u, v} L} {f : FPMap P Q} (hf : f.IsIndexCompatible) :
    hf.toEFCSSHom.hom = hf.toFCSSHom := rfl

@[simp, grind =] lemma FPMap.IsIndexCompatible.toEFCSSHom_hom_toFun
    {P Q : LFuzzyPartitionSpace.{u, v} L} {f : FPMap P Q} (hf : f.IsIndexCompatible) :
    hf.toEFCSSHom.hom.toFun = f.toFun := rfl

/-- Functor from index-compatible $L$-fuzzy partition spaces to `FCSS`. -/
@[expose, simps] noncomputable def fpsToFcssFunctor :
    IdxLFuzzyPartitionSpace.{u, v} L ⥤ LFuzzyClosureSystemSpace.{u, v} L where
  obj P := P.space.toLFuzzyClosureSystemSpace
  map f := f.indexCompatible.toFCSSHom

/-- Functor $F_3$ from index-compatible $L$-fuzzy partition spaces to `EFCSS`. -/
@[expose, simps] noncomputable def fpsToEfcssFunctor :
    IdxLFuzzyPartitionSpace.{u, v} L ⥤ EnrichedLFuzzyClosureSystemSpace.{u, v} L where
  obj P := P.space.toEnrichedLFuzzyClosureSystemSpace
  map f := f.indexCompatible.toEFCSSHom

/-- Composing `fpsToEfcssFunctor` with `efcssInclusion` yields `fpsToFcssFunctor`. -/
theorem fpsToEfcssFunctor_comp_inclusion :
    fpsToEfcssFunctor.{u, v} (L := L) ⋙ efcssInclusion = fpsToFcssFunctor := rfl

/-- Composite functor from strict ($l = 1$) partition spaces to `FCSS`. -/
@[expose, simps!] noncomputable def strictFpsToFcssFunctor :
    StrictLFuzzyPartitionSpace.{u, v} L ⥤ LFuzzyClosureSystemSpace.{u, v} L :=
  strictToIdxFunctor ⋙ fpsToFcssFunctor

/-- Composite functor from strict ($l = 1$) partition spaces to `EFCSS`. -/
@[expose, simps!] noncomputable def strictFpsToEfcssFunctor :
    StrictLFuzzyPartitionSpace.{u, v} L ⥤ EnrichedLFuzzyClosureSystemSpace.{u, v} L :=
  strictToIdxFunctor ⋙ fpsToEfcssFunctor

end FunctorF3

/-! ### 2. Functors $F_2$ and $F_2^{-1}$ Between `FAS` and `FCSS`, and Left Square of Figure 3 -/

section FunctorsF2AndInv

universe u v

section IntegralQuantale

variable {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
  [MultiplicativeLattice.IsIntegral L]

/-- Bundled $L$-fuzzy closure system space `(X.carrier, approxToClosureSys X.rel)`. -/
@[expose] def LFuzzyApproxSpace.toLFuzzyClosureSystemSpace (X : LFuzzyApproxSpace.{u, v} L) :
    LFuzzyClosureSystemSpace.{u, v} L :=
  ⟨X.carrier, approxToClosureSys X.rel, isLFuzzyClosureSystem_approxToClosureSys X.rel⟩

@[simp] lemma LFuzzyApproxSpace.toLFuzzyClosureSystemSpace_carrier
    (X : LFuzzyApproxSpace.{u, v} L) : X.toLFuzzyClosureSystemSpace.carrier = X.carrier := rfl

@[simp] lemma LFuzzyApproxSpace.toLFuzzyClosureSystemSpace_sys (X : LFuzzyApproxSpace.{u, v} L) :
    X.toLFuzzyClosureSystemSpace.sys = approxToClosureSys X.rel := rfl

/-- Every `FAS`-morphism induces an `FCSS`-morphism between upper-approximation closure systems. -/
@[expose] def LFuzzyApproxSpace.Hom.toFCSSHom {X Y : LFuzzyApproxSpace.{u, v} L}
    (φ : LFuzzyApproxSpace.Hom X Y) :
    LFuzzyClosureSystemSpace.Hom X.toLFuzzyClosureSystemSpace Y.toLFuzzyClosureSystemSpace where
  toFun := φ.toFun
  exists_scale :=
    let ⟨l, hl, hup⟩ := φ.exists_upperApprox_zadehPull_le
    ⟨l, hl, fun g ↦ sys_mul_le_of_op_zadehPull_mul_le hup g⟩

@[simp, grind =] lemma LFuzzyApproxSpace.Hom.toFCSSHom_toFun {X Y : LFuzzyApproxSpace.{u, v} L}
    (φ : LFuzzyApproxSpace.Hom X Y) : φ.toFCSSHom.toFun = φ.toFun := rfl

end IntegralQuantale

section EnrichedApproxSpace

variable {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
  [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L]

/-- Bundled enriched $L$-fuzzy closure system space `(X.carrier, approxToClosureSys X.rel)`. -/
@[expose] def LFuzzyApproxSpace.toEnrichedLFuzzyClosureSystemSpace
    (X : LFuzzyApproxSpace.{u, v} L) : EnrichedLFuzzyClosureSystemSpace.{u, v} L :=
  ⟨X.toLFuzzyClosureSystemSpace, isEnrichedClosureSystem_approxToClosureSys X.rel⟩

@[simp] lemma LFuzzyApproxSpace.toEnrichedLFuzzyClosureSystemSpace_obj
    (X : LFuzzyApproxSpace.{u, v} L) :
    X.toEnrichedLFuzzyClosureSystemSpace.obj = X.toLFuzzyClosureSystemSpace := rfl

end EnrichedApproxSpace

/-- The binary $L$-fuzzy relation
$R_\Upsilon(x, z) = \bigwedge_{f \in L^X} (\Upsilon(f) \to (f(x) \to f(z)))$ associated to `Υ`. -/
@[expose] def closureSysToRel {L : Type*} [Semigroup L] [CompleteLattice L] {X : Type*}
    (Υ : FuzzySet.LFuzzySet L X → L) (x z : X) : L :=
  ⨅ f : FuzzySet.LFuzzySet L X, Υ f ⇨ᵣ (f x ⇨ᵣ f z)

/-- Definitional unfolding of `closureSysToRel`. -/
lemma closureSysToRel_def {L : Type*} [Semigroup L] [CompleteLattice L] {X : Type*}
    (Υ : FuzzySet.LFuzzySet L X → L) (x z : X) :
    closureSysToRel Υ x z = ⨅ f : FuzzySet.LFuzzySet L X, Υ f ⇨ᵣ (f x ⇨ᵣ f z) := rfl

@[simp, grind =] lemma closureSysToRel_apply {L : Type*} [Semigroup L] [CompleteLattice L]
    {X : Type*} (Υ : FuzzySet.LFuzzySet L X → L) (x z : X) :
    closureSysToRel Υ x z = ⨅ f : FuzzySet.LFuzzySet L X, Υ f ⇨ᵣ (f x ⇨ᵣ f z) := rfl

/-- Fixed-scale continuity transfer for `closureSysToRel`. -/
theorem closureSysToRel_mul_le_of_sys_mul_le {L : Type*} [CompleteLattice L] [CommMonoid L]
    [IsQuantale L] {X Y : Type*} {sysX : FuzzySet.LFuzzySet L X → L}
    {sysY : FuzzySet.LFuzzySet L Y → L} {φ : X → Y} {l : L}
    (hφ : ∀ g : FuzzySet.LFuzzySet L Y, sysY g * l ≤ sysX (zadehPull φ g)) (x z : X) :
    closureSysToRel sysX x z * l ≤ closureSysToRel sysY (φ x) (φ z) := by
  rw [← le_rightMulResiduation_iff]
  simp only [closureSysToRel_apply, rightMulResiduation_iInf]
  refine le_iInf fun g ↦ ?_
  rw [← mul_rightMulResiduation, mul_comm l (sysY g)]
  exact (iInf_le (fun f : FuzzySet.LFuzzySet L X ↦ sysX f ⇨ᵣ (f x ⇨ᵣ f z))
    (zadehPull φ g)).trans (rightMulResiduation_anti_left (g (φ x) ⇨ᵣ g (φ z)) (hφ g))

section CategoryFunctors

variable {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
  [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L]

/-- Functor $F_2$ from `FAS` to `FCSS`. -/
@[expose, simps] def fasToFcssFunctor :
    LFuzzyApproxSpace.{u, v} L ⥤ LFuzzyClosureSystemSpace.{u, v} L where
  obj X := X.toLFuzzyClosureSystemSpace
  map φ := φ.toFCSSHom

/-- Refined functor $F_2$ from `FAS` into `EFCSS`. -/
@[expose, simps] def fasToEfcssFunctor :
    LFuzzyApproxSpace.{u, v} L ⥤ EnrichedLFuzzyClosureSystemSpace.{u, v} L where
  obj X := X.toEnrichedLFuzzyClosureSystemSpace
  map φ := ObjectProperty.homMk φ.toFCSSHom

/-- `fasToEfcssFunctor` followed by `efcssInclusion` equals `fasToFcssFunctor`. -/
theorem fasToEfcssFunctor_comp_inclusion :
    fasToEfcssFunctor.{u, v} (L := L) ⋙ efcssInclusion = fasToFcssFunctor := rfl

private lemma eqToHom_toFun_efcss_apply {T : Type v} {s₁ s₂ : FuzzySet.LFuzzySet L T → L}
    {hs₁ : IsLFuzzyClosureSystem s₁} {hs₂ : IsLFuzzyClosureSystem s₂}
    {he₁ : IsEnrichedClosureSystem s₁} {he₂ : IsEnrichedClosureSystem s₂}
    (h : (⟨⟨T, s₁, hs₁⟩, he₁⟩ : EnrichedLFuzzyClosureSystemSpace.{u, v} L) =
      ⟨⟨T, s₂, hs₂⟩, he₂⟩) (x : T) :
    (eqToHom h).hom.toFun x = x := by
  have h1 : (⟨T, s₁, hs₁⟩ : LFuzzyClosureSystemSpace.{u, v} L) = ⟨T, s₂, hs₂⟩ :=
    congr_arg ObjectProperty.FullSubcategory.obj h
  injection h1 with _ hs
  subst hs
  have hh : h = rfl := Subsingleton.elim _ _
  subst hh
  rfl

/-- Strict functorial commutativity of the enriched left triangle:
`fpsToFasFunctor ⋙ fasToEfcssFunctor = fpsToEfcssFunctor`. -/
theorem fpsToFasFunctor_comp_fasToEfcssFunctor :
    fpsToFasFunctor.{u, v} (L := L) ⋙ fasToEfcssFunctor = fpsToEfcssFunctor := by
  have h_obj : ∀ P : IdxLFuzzyPartitionSpace.{u, v} L,
      (fpsToFasFunctor ⋙ fasToEfcssFunctor).obj P = fpsToEfcssFunctor.obj P := fun P ↦ by
    refine ObjectProperty.FullSubcategory.ext ?_
    change (⟨P.space.carrier, approxToClosureSys P.space.partitionRel, _⟩ :
      LFuzzyClosureSystemSpace.{u, v} L) = ⟨P.space.carrier, P.space.partitionClosureSys, _⟩
    have hsys : approxToClosureSys P.space.partitionRel = P.space.partitionClosureSys :=
      P.space.partitionClosureSys_eq_approxToClosureSys.symm
    congr 1
  refine CategoryTheory.Functor.ext h_obj fun P Q f ↦ ?_
  apply ObjectProperty.hom_ext
  apply LFuzzyClosureSystemSpace.hom_ext
  funext (x : P.space.carrier)
  have eP : ∀ y : P.space.carrier, (eqToHom (h_obj P)).hom.toFun y = y :=
    eqToHom_toFun_efcss_apply (h_obj P)
  have eQ : ∀ y : Q.space.carrier, (eqToHom (h_obj Q).symm).hom.toFun y = y :=
    eqToHom_toFun_efcss_apply (h_obj Q).symm
  change f.map.toFun x = (eqToHom (h_obj Q).symm).hom.toFun
    (f.map.toFun ((eqToHom (h_obj P)).hom.toFun x))
  rw [eP x, eQ (f.map.toFun x)]

/-- Strict functorial commutativity of the partition–approximation–closure-system square:
`fpsToFasFunctor ⋙ fasToFcssFunctor = fpsToEfcssFunctor ⋙ efcssInclusion`. -/
theorem fpsToFasFunctor_comp_fasToFcssFunctor :
    fpsToFasFunctor.{u, v} (L := L) ⋙ fasToFcssFunctor =
      fpsToEfcssFunctor ⋙ efcssInclusion := by
  rw [← fasToEfcssFunctor_comp_inclusion, ← Functor.assoc,
    fpsToFasFunctor_comp_fasToEfcssFunctor]

/-- Strict commutativity `fpsToFasFunctor ⋙ fasToFcssFunctor = fpsToFcssFunctor`. -/
theorem fpsToFasFunctor_comp_fasToFcssFunctor_eq_fpsToFcssFunctor :
    fpsToFasFunctor.{u, v} (L := L) ⋙ fasToFcssFunctor = fpsToFcssFunctor := by
  rw [fpsToFasFunctor_comp_fasToFcssFunctor, fpsToEfcssFunctor_comp_inclusion]

/-- Strict commutativity of the partition–approximation–closure-system square on
`StrictLFuzzyPartitionSpace L`. -/
theorem strictFpsToFasFunctor_comp_fasToFcssFunctor :
    strictFpsToFasFunctor.{u, v} (L := L) ⋙ fasToFcssFunctor =
      strictFpsToEfcssFunctor ⋙ efcssInclusion := by
  change (strictToIdxFunctor ⋙ fpsToFasFunctor) ⋙ fasToFcssFunctor =
    (strictToIdxFunctor ⋙ fpsToEfcssFunctor) ⋙ efcssInclusion
  rw [Functor.assoc, fpsToFasFunctor_comp_fasToFcssFunctor, Functor.assoc]

/-- Functor $F_2^{-1}$ from `FCSS` to `FAS` via `closureSysToRel`. -/
@[expose, simps] def fcssToFasFunctor :
    LFuzzyClosureSystemSpace.{u, v} L ⥤ LFuzzyApproxSpace.{u, v} L where
  obj X := ⟨X.carrier, closureSysToRel X.sys⟩
  map φ :=
    { toFun := φ.toFun
      exists_scale :=
        let ⟨l, hl, hscale⟩ := φ.exists_scale
        ⟨l, hl, fun x z ↦ closureSysToRel_mul_le_of_sys_mul_le hscale x z⟩ }

end CategoryFunctors

end FunctorsF2AndInv

section PreordersAndF2Analysis

universe u v

/-- A binary $L$-fuzzy relation `R : X → X → L` is an $L$-fuzzy preorder if it is reflexive
(`∀ x, R x x = 1`) and `*`-transitive (`∀ x y z, R x y * R y z ≤ R x z`). -/
@[expose] def IsFuzzyPreorder {L : Type*} [LE L] [Mul L] [One L] {X : Type*} (R : X → X → L) :
    Prop :=
  (∀ x : X, R x x = 1) ∧ ∀ x y z : X, R x y * R y z ≤ R x z

/-- Definitional unfolding of `IsFuzzyPreorder`. -/
lemma isFuzzyPreorder_def {L : Type*} [LE L] [Mul L] [One L] {X : Type*} (R : X → X → L) :
    IsFuzzyPreorder R = ((∀ x : X, R x x = 1) ∧ ∀ x y z : X, R x y * R y z ≤ R x z) := rfl

@[simp, grind =] lemma isFuzzyPreorder_iff {L : Type*} [LE L] [Mul L] [One L] {X : Type*}
    {R : X → X → L} :
    IsFuzzyPreorder R ↔ (∀ x : X, R x x = 1) ∧ ∀ x y z : X, R x y * R y z ≤ R x z := Iff.rfl

/-- Reflexivity (`R x x = 1`) of an $L$-fuzzy preorder. -/
lemma IsFuzzyPreorder.refl {L : Type*} [LE L] [Mul L] [One L] {X : Type*} {R : X → X → L}
    (hR : IsFuzzyPreorder R) (x : X) : R x x = 1 := hR.1 x

/-- Multiplicative transitivity (`R x y * R y z ≤ R x z`) of an $L$-fuzzy preorder. -/
lemma IsFuzzyPreorder.mul_le {L : Type*} [LE L] [Mul L] [One L] {X : Type*} {R : X → X → L}
    (hR : IsFuzzyPreorder R) (x y z : X) : R x y * R y z ≤ R x z := hR.2 x y z

/-- Over any integral commutative quantale, `closureSysToRel Υ` is unconditionally reflexive
(`closureSysToRel Υ x x = 1`) for every functional `Υ`. -/
theorem closureSysToRel_self {L : Type*} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
    [MultiplicativeLattice.IsIntegral L] {X : Type*} (Υ : FuzzySet.LFuzzySet L X → L)
    (x : X) :
    closureSysToRel Υ x x = 1 := by
  rw [closureSysToRel_apply]
  exact le_antisymm (le_one _)
    (le_iInf fun f ↦ (rightMulResiduation_self (f x)).symm ▸ (rightMulResiduation_one _).symm.le)

/-- Whenever every value `Υ f` satisfies `Υ f * Υ f = Υ f`, `closureSysToRel Υ` is an $L$-fuzzy
preorder. -/
theorem isFuzzyPreorder_closureSysToRel_of_mul_idem_apply {L : Type*} [CompleteLattice L]
    [CommMonoid L] [IsQuantale L] [MultiplicativeLattice.IsIntegral L] {X : Type*}
    {Υ : FuzzySet.LFuzzySet L X → L} (hΥ : ∀ f : FuzzySet.LFuzzySet L X, Υ f * Υ f = Υ f) :
    IsFuzzyPreorder (closureSysToRel Υ) := by
  refine ⟨closureSysToRel_self Υ, fun x y z ↦ ?_⟩
  rw [closureSysToRel_apply]
  refine le_iInf fun f ↦ ?_
  rw [le_rightMulResiduation_iff, le_rightMulResiduation_iff]
  have hxy : closureSysToRel Υ x y * Υ f * f x ≤ f y := by
    rw [← le_rightMulResiduation_iff, ← le_rightMulResiduation_iff, closureSysToRel_apply]
    exact iInf_le (fun g : FuzzySet.LFuzzySet L X ↦ Υ g ⇨ᵣ (g x ⇨ᵣ g y)) f
  have hyz : closureSysToRel Υ y z * Υ f * f y ≤ f z := by
    rw [← le_rightMulResiduation_iff, ← le_rightMulResiduation_iff, closureSysToRel_apply]
    exact iInf_le (fun g : FuzzySet.LFuzzySet L X ↦ Υ g ⇨ᵣ (g y ⇨ᵣ g z)) f
  calc closureSysToRel Υ x y * closureSysToRel Υ y z * Υ f * f x
      = closureSysToRel Υ x y * closureSysToRel Υ y z * (Υ f * Υ f) * f x := by nth_rw 1 [← hΥ f]
    _ = (closureSysToRel Υ y z * Υ f) * (closureSysToRel Υ x y * Υ f * f x) := by ac_rfl
    _ ≤ (closureSysToRel Υ y z * Υ f) * f y := mul_le_mul_right hxy _
    _ ≤ f z := hyz

/-- Over an idempotent integral commutative quantale (`[IsIdempotentMul L]`), `closureSysToRel Υ`
is an $L$-fuzzy preorder for every functional `Υ`. -/
theorem isFuzzyPreorder_closureSysToRel {L : Type*} [CompleteLattice L] [CommMonoid L]
    [IsQuantale L] [MultiplicativeLattice.IsIntegral L] [IsIdempotentMul L] {X : Type*}
    (Υ : FuzzySet.LFuzzySet L X → L) : IsFuzzyPreorder (closureSysToRel Υ) :=
  isFuzzyPreorder_closureSysToRel_of_mul_idem_apply fun f ↦ IsIdempotentMul.mul_idem (Υ f)

private lemma half_res_quarter_le_half :
    (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ⇨ᵣ
      ⟨1 / 4, by norm_num, by norm_num⟩ ≤ ⟨1 / 2, by norm_num, by norm_num⟩ := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let quarter : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  have hmul : half * (half ⇨ᵣ quarter) ≤ quarter :=
    Quantale.rightMulResiduation_le_iff_mul_le.mp le_rfl
  have hmp := Subtype.coe_le_coe.mpr hmul
  rw [Set.Icc.coe_mul] at hmp
  rw [← Subtype.coe_le_coe]
  dsimp [half, quarter] at hmp ⊢
  linarith

/-- Counterexample on `unitInterval` (with standard non-idempotent multiplication): there exists a
3-point enriched closure system space `X` whose induced relation `closureSysToRel X.obj.sys`
violates `*`-transitivity. -/
theorem exists_efcss_not_isFuzzyPreorder_closureSysToRel_unitInterval :
    ∃ X : EnrichedLFuzzyClosureSystemSpace.{0, 0} unitInterval,
      ¬ IsFuzzyPreorder (closureSysToRel X.obj.sys) := by
  classical
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let quarter : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let C : Set (FuzzySet.LFuzzySet unitInterval (Fin 3)) :=
    {g | half * g 0 ≤ g 1 ∧ half * g 1 ≤ g 2}
  let Υ : FuzzySet.LFuzzySet unitInterval (Fin 3) → unitInterval := fun g ↦
    if g = 1 then 1 else if g ∈ C then half else 0
  have hΥ1 : Υ 1 = 1 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hhalf_le : ∀ {g : FuzzySet.LFuzzySet unitInterval (Fin 3)}, g ∈ C → half ≤ Υ g :=
    fun {g} hgC ↦ by
      by_cases hg1 : g = 1
      · rw [show Υ g = 1 from ite_eq_left_iff.mpr fun h ↦ absurd hg1 h]
        exact unitInterval.le_one half
      · dsimp only [Υ]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hg1,
          ite_eq_left_iff.mpr fun h ↦ absurd hgC h]
  have hsys : IsLFuzzyClosureSystem Υ := isLFuzzyClosureSystem_iff.mpr ⟨hΥ1, fun S ↦ by
    by_cases hSC : S ⊆ C
    · have hsC : sInf S ∈ C :=
        ⟨by rw [FuzzySet.LFuzzySet.sInf_apply]
            refine le_sInf fun y hy ↦ ?_
            rcases hy with ⟨g, hgS, rfl⟩
            exact (mul_le_mul_right ((sInf_le hgS : sInf S ≤ g) 0) half).trans (hSC hgS).1,
         by rw [FuzzySet.LFuzzySet.sInf_apply]
            refine le_sInf fun y hy ↦ ?_
            rcases hy with ⟨g, hgS, rfl⟩
            exact (mul_le_mul_right ((sInf_le hgS : sInf S ≤ g) 1) half).trans (hSC hgS).2⟩
      by_cases hS1 : ∀ g ∈ S, g = 1
      · have hs1 : sInf S = 1 := FuzzySet.LFuzzySet.ext <| funext fun i ↦
          le_antisymm (le_one _) <| by
            rw [FuzzySet.LFuzzySet.sInf_apply]
            refine le_sInf fun y hy ↦ ?_
            rcases hy with ⟨g, hgS, rfl⟩
            exact (congr_arg (fun F : FuzzySet.LFuzzySet unitInterval (Fin 3) ↦ F i)
              (hS1 g hgS)).symm.le
        rw [hs1, hΥ1]
        exact le_one _
      · push Not at hS1
        obtain ⟨g₀, hg₀S, hg₀1⟩ := hS1
        have hval : Υ g₀ = half := by
          dsimp only [Υ]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hg₀1,
            ite_eq_left_iff.mpr fun h ↦ absurd (hSC hg₀S) h]
        exact (iInf₂_le g₀ hg₀S).trans (hval.le.trans (hhalf_le hsC))
    · obtain ⟨g₀, hg₀S, hg₀C⟩ := Set.not_subset.mp hSC
      have hg₀1 : g₀ ≠ 1 := fun h1 ↦ hg₀C (by subst h1; refine ⟨?_, ?_⟩ <;> simp [half])
      have hval : Υ g₀ = 0 := by
        dsimp only [Υ]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hg₀1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hg₀C]
      exact (iInf₂_le g₀ hg₀S).trans (hval.le.trans (unitInterval.nonneg _))⟩
  have henr : IsEnrichedClosureSystem Υ := isEnrichedClosureSystem_iff.mpr fun a g ↦ by
    by_cases hg1 : g = 1
    · subst hg1
      have himp : fuzzyImp (constFuzzy (Fin 3) a)
          (1 : FuzzySet.LFuzzySet unitInterval (Fin 3)) = 1 :=
        FuzzySet.LFuzzySet.ext (funext fun _ ↦ rightMulResiduation_one a)
      rw [himp]
    · by_cases hgC : g ∈ C
      · have step : ∀ {u v : unitInterval}, half * u ≤ v → half * (a ⇨ᵣ u) ≤ a ⇨ᵣ v :=
          fun huv ↦ le_rightMulResiduation_iff.mpr <| by
            rw [mul_assoc, mul_comm (_ ⇨ᵣ _) a]
            exact (mul_le_mul_right (Quantale.rightMulResiduation_le_iff_mul_le.mp le_rfl)
              half).trans huv
        have hval : Υ g = half := by
          dsimp only [Υ]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hg1,
            ite_eq_left_iff.mpr fun h ↦ absurd hgC h]
        exact hval.le.trans (hhalf_le ⟨step hgC.1, step hgC.2⟩)
      · have hval : Υ g = 0 := by
          dsimp only [Υ]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hg1,
            ite_eq_right_iff.mpr fun h ↦ absurd h hgC]
        rw [hval]
        exact unitInterval.nonneg _
  refine ⟨⟨⟨Fin 3, Υ, hsys⟩, henr⟩, fun hpre ↦ ?_⟩
  have hr_step : ∀ (i j : Fin 3), (∀ g ∈ C, half * g i ≤ g j) → closureSysToRel Υ i j = 1 :=
    fun i j hij ↦ le_antisymm (le_one _) <| le_iInf fun g ↦ by
      by_cases hg1 : g = 1
      · subst hg1
        rw [hΥ1, lFuzzySet_one_apply, lFuzzySet_one_apply, rightMulResiduation_one,
          rightMulResiduation_one]
      · by_cases hgC : g ∈ C
        · have hval : Υ g = half := by
            dsimp only [Υ]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hg1,
              ite_eq_left_iff.mpr fun h ↦ absurd hgC h]
          rw [hval, one_le_iff_eq_one, rightMulResiduation_eq_one_iff, le_rightMulResiduation_iff]
          exact hij g hgC
        · have hval : Υ g = 0 := by
            dsimp only [Υ]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hg1,
              ite_eq_right_iff.mpr fun h ↦ absurd h hgC]
          have hbot : (0 : unitInterval) = ⊥ := rfl
          rw [hval, hbot, bot_rightMulResiduation]
  let g₀ : FuzzySet.LFuzzySet unitInterval (Fin 3) :=
    ⟨fun i ↦ if i = 0 then 1 else if i = 1 then half else quarter⟩
  have hg₀1 : g₀ ≠ 1 := fun h ↦ by
    have hv := congr_arg (fun F : FuzzySet.LFuzzySet unitInterval (Fin 3) ↦ (F 1 : ℝ)) h
    dsimp [g₀, half] at hv
    norm_num at hv
  have hg₀C : g₀ ∈ C :=
    ⟨by rw [← Subtype.coe_le_coe, Set.Icc.coe_mul]; dsimp [g₀, half]; norm_num,
     by rw [← Subtype.coe_le_coe, Set.Icc.coe_mul]; dsimp [g₀, half, quarter]; norm_num⟩
  have hΥg₀ : Υ g₀ = half := by
    dsimp only [Υ]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hg₀1,
      ite_eq_left_iff.mpr fun h ↦ absurd hg₀C h]
  have hr02 : closureSysToRel Υ 0 2 ≤ half := (iInf_le _ g₀).trans <| by
    change Υ g₀ ⇨ᵣ ((1 : unitInterval) ⇨ᵣ quarter) ≤ half
    rw [hΥg₀, one_rightMulResiduation_eq]
    exact half_res_quarter_le_half
  have htr := hpre.mul_le 0 1 2
  rw [hr_step 0 1 (fun _ hg ↦ hg.1), hr_step 1 2 (fun _ hg ↦ hg.2), one_mul] at htr
  have h1le : (1 : ℝ) ≤ 1 / 2 := Subtype.coe_le_coe.mpr (htr.trans hr02)
  norm_num at h1le

/-- Counterexample on `unitInterval`: `fasToFcssFunctor ⋙ fcssToFasFunctor` ($F_2^{-1} \circ F_2$)
is not the identity functor on `LFuzzyApproxSpace unitInterval`, sending `(PUnit, 0)` to
`(PUnit, 1)`. -/
theorem not_fcssToFas_comp_fasToFcss_eq_id_unitInterval :
    fasToFcssFunctor.{0, 0} (L := unitInterval) ⋙ fcssToFasFunctor ≠ 𝟭 _ := by
  intro hEq
  let X : LFuzzyApproxSpace.{0, 0} unitInterval := ⟨PUnit, fun _ _ ↦ 0⟩
  have hX : (fasToFcssFunctor ⋙ fcssToFasFunctor).obj X = X := congr_arg (fun F ↦ F.obj X) hEq
  injection hX with _ hrel_eq
  let u : (fasToFcssFunctor.obj X).carrier := PUnit.unit
  have hpt : closureSysToRel (fasToFcssFunctor.obj X).sys u u = 0 :=
    congr_fun (congr_fun hrel_eq u) u
  rw [closureSysToRel_self] at hpt
  exact one_ne_zero hpt

/-- Counterexample on `unitInterval`: `fcssToFasFunctor ⋙ fasToFcssFunctor` ($F_2 \circ F_2^{-1}$)
is not the identity functor on `LFuzzyClosureSystemSpace unitInterval`. -/
theorem not_fasToFcss_comp_fcssToFas_eq_id_unitInterval :
    fcssToFasFunctor.{0, 0} (L := unitInterval) ⋙ fasToFcssFunctor ≠ 𝟭 _ := by
  intro hEq
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let U := minUnitFCSS.{0, 0} (L := unitInterval)
  let f : FuzzySet.LFuzzySet unitInterval PUnit.{1} := constFuzzy PUnit.{1} half
  have hU : (fcssToFasFunctor ⋙ fasToFcssFunctor).obj U = U := congr_arg (fun F ↦ F.obj U) hEq
  injection hU with _ hsys_eq
  have hpt := congr_fun hsys_eq f
  have hlhs : approxToClosureSys (fcssToFasFunctor.obj U).rel f = 1 :=
    (isStrongClosureSystem_approxToClosureSys (fcssToFasFunctor.obj U).rel).apply_constFuzzy
      (isLFuzzyClosureSystem_approxToClosureSys (fcssToFasFunctor.obj U).rel).map_one half
  have hf_ne : f ≠ 1 := fun h ↦ by
    have hv := congr_arg (fun F : FuzzySet.LFuzzySet unitInterval PUnit.{1} ↦ (F PUnit.unit : ℝ)) h
    dsimp [f, half] at hv
    norm_num at hv
  rw [hlhs, minClosureSystem_of_ne_one hf_ne] at hpt
  exact one_ne_zero hpt

/-- For every binary $L$-fuzzy relation `R` over a commutative quantale,
`R z x ≤ closureSysToRel (approxToClosureSys R) x z`. -/
theorem le_closureSysToRel_approxToClosureSys {L : Type*} [CompleteLattice L] [CommMonoid L]
    [IsQuantale L] {X : Type*} (R : X → X → L) (x z : X) :
    R z x ≤ closureSysToRel (approxToClosureSys R) x z := by
  rw [closureSysToRel_apply]
  refine le_iInf fun f ↦ ?_
  rw [le_rightMulResiduation_iff, le_rightMulResiduation_iff]
  have hup : R z x * f x ≤ upperApprox R f z := le_iSup_of_le x le_rfl
  have hap : approxToClosureSys R f * upperApprox R f z ≤ f z :=
    le_rightMulResiduation_iff.mp (iInf_le (fun u ↦ upperApprox R f u ⇨ᵣ f u) z)
  calc R z x * approxToClosureSys R f * f x
      = approxToClosureSys R f * (R z x * f x) := by ac_rfl
    _ ≤ approxToClosureSys R f * upperApprox R f z := mul_le_mul_right hup _
    _ ≤ f z := hap

/-- Transpose recovery: for every $L$-fuzzy preorder `R` over an integral commutative quantale,
`closureSysToRel (approxToClosureSys R) x z = R z x`. -/
theorem IsFuzzyPreorder.closureSysToRel_approxToClosureSys {L : Type*} [CompleteLattice L]
    [CommMonoid L] [IsQuantale L] [MultiplicativeLattice.IsIntegral L] {X : Type*}
    {R : X → X → L} (hR : IsFuzzyPreorder R) (x z : X) :
    closureSysToRel (approxToClosureSys R) x z = R z x := by
  refine le_antisymm ((iInf_le _ ⟨fun u ↦ R u x⟩).trans ?_)
    (le_closureSysToRel_approxToClosureSys R x z)
  dsimp only
  have hsys : approxToClosureSys R ⟨fun u ↦ R u x⟩ = 1 :=
    le_antisymm (le_one _) (le_iInf fun u ↦
      (rightMulResiduation_eq_one_iff.mpr (iSup_le fun v ↦ hR.mul_le u v x)).ge)
  rw [hsys, one_rightMulResiduation_eq, hR.refl x, one_rightMulResiduation_eq]

/-- For every $L$-fuzzy preorder `R`, `closureSysToRel (approxToClosureSys R)` is an $L$-fuzzy
preorder. -/
theorem IsFuzzyPreorder.isFuzzyPreorder_closureSysToRel_approxToClosureSys {L : Type*}
    [CompleteLattice L] [CommMonoid L] [IsQuantale L] [MultiplicativeLattice.IsIntegral L]
    {X : Type*} {R : X → X → L} (hR : IsFuzzyPreorder R) :
    IsFuzzyPreorder (closureSysToRel (approxToClosureSys R)) := by
  refine ⟨closureSysToRel_self _, fun x y z ↦ ?_⟩
  rw [hR.closureSysToRel_approxToClosureSys x y, hR.closureSysToRel_approxToClosureSys y z,
    hR.closureSysToRel_approxToClosureSys x z, mul_comm]
  exact hR.mul_le z y x

/-- For every symmetric $L$-fuzzy preorder (`R x z = R z x`),
`closureSysToRel (approxToClosureSys R) = R`. -/
theorem IsFuzzyPreorder.closureSysToRel_approxToClosureSys_of_symm {L : Type*} [CompleteLattice L]
    [CommMonoid L] [IsQuantale L] [MultiplicativeLattice.IsIntegral L] {X : Type*}
    {R : X → X → L} (hR : IsFuzzyPreorder R) (hsym : ∀ x z : X, R x z = R z x) :
    closureSysToRel (approxToClosureSys R) = R := by
  ext x z
  rw [hR.closureSysToRel_approxToClosureSys x z, hsym z x]

/-- Argument-aligned relation extraction functional
`closureSysToRelRep Υ x z = ⨅ f : FuzzySet.LFuzzySet L X, Υ f ⇨ᵣ (f z ⇨ᵣ f x)`. -/
@[expose] def closureSysToRelRep {L : Type*} [Semigroup L] [CompleteLattice L] {X : Type*}
    (Υ : FuzzySet.LFuzzySet L X → L) (x z : X) : L :=
  ⨅ f : FuzzySet.LFuzzySet L X, Υ f ⇨ᵣ (f z ⇨ᵣ f x)

/-- Definitional unfolding of `closureSysToRelRep`. -/
lemma closureSysToRelRep_def {L : Type*} [Semigroup L] [CompleteLattice L]
    {X : Type*} (Υ : FuzzySet.LFuzzySet L X → L) (x z : X) :
    closureSysToRelRep Υ x z = ⨅ f : FuzzySet.LFuzzySet L X, Υ f ⇨ᵣ (f z ⇨ᵣ f x) := rfl

@[simp, grind =] lemma closureSysToRelRep_apply {L : Type*} [Semigroup L] [CompleteLattice L]
    {X : Type*} (Υ : FuzzySet.LFuzzySet L X → L) (x z : X) :
    closureSysToRelRep Υ x z = ⨅ f : FuzzySet.LFuzzySet L X, Υ f ⇨ᵣ (f z ⇨ᵣ f x) := rfl

/-- `closureSysToRelRep Υ` is the argument swap of `closureSysToRel Υ`. -/
theorem closureSysToRelRep_eq_swap {L : Type*} [Semigroup L] [CompleteLattice L]
    {X : Type*} (Υ : FuzzySet.LFuzzySet L X → L) (x z : X) :
    closureSysToRelRep Υ x z = closureSysToRel Υ z x := rfl

/-- Exact preorder recovery: `closureSysToRelRep (approxToClosureSys R) = R` for every $L$-fuzzy
preorder `R` over an integral commutative quantale. -/
theorem IsFuzzyPreorder.closureSysToRelRep_approxToClosureSys {L : Type*} [CompleteLattice L]
    [CommMonoid L] [IsQuantale L] [MultiplicativeLattice.IsIntegral L] {X : Type*}
    {R : X → X → L} (hR : IsFuzzyPreorder R) : closureSysToRelRep (approxToClosureSys R) = R := by
  ext x z
  rw [closureSysToRelRep_eq_swap, hR.closureSysToRel_approxToClosureSys z x]

/-- Argument-aligned functor from `LFuzzyClosureSystemSpace L` to `LFuzzyApproxSpace L`. -/
@[expose, simps] def fcssToFasRepFunctor {L : Type u} [CompleteLattice L] [CommMonoid L]
    [IsQuantale L] [MultiplicativeLattice.IsIntegral L]
    [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L] :
    LFuzzyClosureSystemSpace.{u, v} L ⥤ LFuzzyApproxSpace.{u, v} L where
  obj X := ⟨X.carrier, closureSysToRelRep X.sys⟩
  map φ :=
    { toFun := φ.toFun
      exists_scale :=
        let ⟨l, hl, hscale⟩ := φ.exists_scale
        ⟨l, hl, fun x z ↦ closureSysToRel_mul_le_of_sys_mul_le hscale z x⟩ }

end PreordersAndF2Analysis

/-! ### 3. Concrete Parity-Partition Verification of Figure 3 on `ℕ` -/

section ParityPartitionNonVacuity

/-- Concrete non-constant `[0, 1]`-fuzzy set on `ℕ` taking value `1` at `0` and `1/2` at every
`n ≥ 1`. -/
@[expose] noncomputable def natParityZeroOneHalf : FuzzySet.LFuzzySet unitInterval ℕ :=
  crispIndicator {0} ⊔ constFuzzy ℕ ⟨1 / 2, by norm_num, by norm_num⟩

/-- Definitional unfolding of `natParityZeroOneHalf`. -/
lemma natParityZeroOneHalf_def :
    natParityZeroOneHalf =
      crispIndicator {0} ⊔ constFuzzy ℕ ⟨1 / 2, by norm_num, by norm_num⟩ := rfl

@[simp, grind =] lemma natParityZeroOneHalf_apply (n : ℕ) :
    natParityZeroOneHalf n =
      crispIndicator (L := unitInterval) {0} n ⊔ ⟨1 / 2, by norm_num, by norm_num⟩ := rfl

/-- `natParityZeroOneHalf` is non-constant on `ℕ` (`1` at `0` vs `1/2` at `1`). -/
theorem natParityZeroOneHalf_ne_const :
    natParityZeroOneHalf 0 ≠ natParityZeroOneHalf 1 := by
  intro h
  have h0 : natParityZeroOneHalf 0 = 1 := by
    rw [natParityZeroOneHalf_apply, crispIndicator_singleton_self]
    exact sup_eq_left.mpr (unitInterval.le_one _)
  have h1 : natParityZeroOneHalf 1 = ⟨1 / 2, by norm_num, by norm_num⟩ := by
    have hc0 : crispIndicator (L := unitInterval) ({0} : Set ℕ) 1 = ⊥ :=
      crispIndicator_singleton_of_ne (by decide)
    rw [natParityZeroOneHalf_apply, hc0, bot_sup_eq]
  rw [h0, h1] at h
  have hv := congr_arg Subtype.val h
  norm_num at hv

private lemma natParityPartition_indexMap_of_even {n : ℕ} (hn : Even n) :
    natParityPartition.indexMap n = (0 : Fin 2) := by
  let n' : natParityPartition.carrier := n
  let m₀ : intParityPartition.carrier := (0 : ℤ)
  have hmem : (n', m₀) ∈ fuzzyCore
      ((natParityPartition.prod intParityPartition).part ((0 : Fin 2), (0 : Fin 2))) := by
    rw [fuzzyCore_natIntParityPartition_zero_zero]
    exact ⟨hn, ⟨0, rfl⟩⟩
  have hmem' : (n', m₀) ∈ fuzzyCore (prodFuzzySet (natParityPartition.part (0 : Fin 2))
      (intParityPartition.part (0 : Fin 2))) := hmem
  rw [fuzzyCore_prodFuzzySet] at hmem'
  exact natParityPartition.mem_fuzzyCore_part_iff.mp hmem'.1

/-- Non-vacuous verification of the partition–approximation–closure-system square on
`natParityPartition`: both `((fpsToFasFunctor ⋙ fasToFcssFunctor).obj ⟨natParityPartition⟩).sys`
and `((fpsToEfcssFunctor ⋙ efcssInclusion).obj ⟨natParityPartition⟩).sys` evaluate on the
non-constant fuzzy set `natParityZeroOneHalf` to `1 / 2 ∈ (0, 1)`. -/
theorem leftSquare_natParityPartition_apply :
    ((fpsToFasFunctor ⋙ fasToFcssFunctor).obj ⟨natParityPartition⟩).sys natParityZeroOneHalf =
      (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ∧
    ((fpsToEfcssFunctor ⋙ efcssInclusion).obj ⟨natParityPartition⟩).sys natParityZeroOneHalf =
      (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let f : FuzzySet.LFuzzySet unitInterval natParityPartition.carrier := natParityZeroOneHalf
  have hobj := congr_arg (fun F ↦ F.obj ⟨natParityPartition⟩) fpsToFasFunctor_comp_fasToFcssFunctor
  injection hobj with _ hsys_eq
  suffices hval : natParityPartition.partitionClosureSys f = half by
    exact ⟨(congr_fun hsys_eq f).trans hval, hval⟩
  rw [LFuzzyPartitionSpace.partitionClosureSys_apply]
  refine le_antisymm ?_ (le_iInf fun (n : natParityPartition.carrier) ↦ ?_)
  · let n₂ : natParityPartition.carrier := (2 : ℕ)
    let n₀ : natParityPartition.carrier := (0 : ℕ)
    refine (iInf_le _ n₂).trans ?_
    have hidx2 : natParityPartition.indexMap n₂ = (0 : Fin 2) :=
      natParityPartition_indexMap_of_even (by decide)
    have hpart00 : natParityPartition.part (0 : Fin 2) n₀ = 1 :=
      natParityPartition.indexMap_eq_iff.mp (natParityPartition_indexMap_of_even (by decide))
    have htr0 : natParityPartition.upperFTransform (0 : Fin 2) f = 1 :=
      le_antisymm (unitInterval.le_one _) <|
        hpart00.symm.trans_le ((natParityPartition.upperFTransform_crispIndicator_singleton
          (0 : Fin 2) n₀).symm.trans_le
          (natParityPartition.upperFTransform_mono (0 : Fin 2) le_sup_left))
    have hf2 : f n₂ = half := by
      have hc0 : crispIndicator (L := unitInterval) ({0} : Set ℕ) 2 = ⊥ :=
        crispIndicator_singleton_of_ne (by decide)
      change natParityZeroOneHalf 2 = half
      rw [natParityZeroOneHalf_apply, hc0, bot_sup_eq]
    rw [hidx2, htr0, one_rightMulResiduation_eq, hf2]
  · rw [le_rightMulResiduation_iff]
    exact (mul_le_left half _).trans
      ((le_sup_right : constFuzzy ℕ half ≤ natParityZeroOneHalf) n)

end ParityPartitionNonVacuity

section FullDiagramCommutativity

universe u v

/-- Strict commutativity of the composite partition-to-Moore-closure two-square diagram
(`Figure 3`, `\label{fig,2}`):
`fpsToFasFunctor ⋙ fasToFcssFunctor ⋙ fcssToMooreFunctor =
fpsToEfcssFunctor ⋙ efcssToStrongMooreFunctor ⋙ sfcsMooreInclusion`. -/
theorem fpsToFasFunctor_comp_fasToFcssFunctor_comp_fcssToMooreFunctor
    {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
    [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)]
    [Nontrivial L] [IsIdempotentMul L] :
    fpsToFasFunctor.{u, v} (L := L) ⋙ fasToFcssFunctor ⋙ fcssToMooreFunctor =
      fpsToEfcssFunctor ⋙ efcssToStrongMooreFunctor ⋙ sfcsMooreInclusion := by
  rw [← Functor.assoc, fpsToFasFunctor_comp_fasToFcssFunctor, Functor.assoc,
    efcssInclusion_comp_fcssToMooreFunctor, ← Functor.assoc]

end FullDiagramCommutativity

end

end Papers.arxiv_2212_08520
