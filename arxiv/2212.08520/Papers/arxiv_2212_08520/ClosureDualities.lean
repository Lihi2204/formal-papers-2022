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

public import Papers.arxiv_2212_08520.ClosureCategories

/-!
# Dualities Between $L$-Fuzzy Closure System Spaces and $L$-Fuzzy Closure Spaces

Formalization of Proposition 4.9(4)–(5) (`\label{f}`) of Abha Tripathi and S. P. Tiwari,
*On categories of spaces with $L$-fuzzy partitions, $L$-fuzzy closure system spaces and coalgebras
(dialgebras)* (`arXiv:2212.08520v1`), under standard Lean axioms:

1. **Duality operators $c_\Upsilon$ and $\Upsilon_c$**: `closureSysToOp` and `closureOpToSys` on
   `FuzzySet.LFuzzySet L X`, monotonicity, strongness from enrichment, scaled continuity transfer,
   the unconditional closure-system property of `closureOpToSys`, and the unconditional round-trip
   identity `closureSysToOp (closureOpToSys c) = c` for strong `ClosureOperator`s and Kuratowski
   closure operators.
2. **Unconditional backward functors $F_4^{-1}$ and $F_5^{-1}$**: `mooreFcsToFcssFunctor`,
   `strongMooreFcsToEfcssFunctor`, `fcsToFcssFunctor`, `sfcsToEfcssFunctor`, and strict
   commutativity of the backward inclusion squares (`sfcsInclusion_comp_fcsToFcssFunctor`,
   `sfcsMooreInclusion_comp_mooreFcsToFcssFunctor`).
3. **Counterexamples on `unitInterval` and idempotent repair ($F_4$, $F_5$)**: `Fin 3` and `Bool`
   counterexamples showing that `closureSysToOp` need not preserve binary joins or be idempotent in
   general (`exists_fcss_not_kuratowski_closureSysToOp_unitInterval`,
   `exists_efcss_not_idempotent_closureSysToOp_unitInterval`), restoration of idempotence under
   `[IsIdempotentMul L]` (`closureOp_closureSysToOp`), forward functors `fcssToMooreFunctor` ($F_4$)
   and `efcssToStrongMooreFunctor` ($F_5$), strict square commutativity
   `efcssInclusion_comp_fcssToMooreFunctor`, strict round-trip
   `strongMooreFcsToEfcssFunctor_comp_efcssToStrongMooreFunctor`, and concrete instantiation on
   `MultiplicativeLattice.OfFrame unitInterval`.
-/

namespace Papers.arxiv_2212_08520

public section

open CategoryTheory
open scoped Quantale unitInterval

/-! ### 1. Operators `closureSysToOp` and `closureOpToSys` -/

section ClosureOpsAndSystems

universe u v

/-- The operator $c_\Upsilon : L^X \to L^X$ induced by a functional
`Υ : FuzzySet.LFuzzySet L X → L`. -/
@[expose] def closureSysToOp {L : Type*} [Semigroup L] [CompleteLattice L] {X : Type*}
    (Υ : FuzzySet.LFuzzySet L X → L) (f : FuzzySet.LFuzzySet L X) : FuzzySet.LFuzzySet L X :=
  ⟨fun x ↦ ⨅ g : FuzzySet.LFuzzySet L X, (Υ g * ⨅ z : X, (f z ⇨ᵣ g z)) ⇨ᵣ g x⟩

/-- Definitional unfolding of `closureSysToOp`. -/
lemma closureSysToOp_def {L : Type*} [Semigroup L] [CompleteLattice L] {X : Type*}
    (Υ : FuzzySet.LFuzzySet L X → L) (f : FuzzySet.LFuzzySet L X) :
    closureSysToOp Υ f =
      ⟨fun x ↦ ⨅ g : FuzzySet.LFuzzySet L X, (Υ g * ⨅ z : X, (f z ⇨ᵣ g z)) ⇨ᵣ g x⟩ :=
  rfl

@[simp, grind =] lemma closureSysToOp_apply {L : Type*} [Semigroup L] [CompleteLattice L]
    {X : Type*} (Υ : FuzzySet.LFuzzySet L X → L) (f : FuzzySet.LFuzzySet L X) (x : X) :
    closureSysToOp Υ f x =
      ⨅ g : FuzzySet.LFuzzySet L X, (Υ g * ⨅ z : X, (f z ⇨ᵣ g z)) ⇨ᵣ g x :=
  rfl

/-- The functional $\Upsilon_c : L^X \to L$ induced by an operator
`c : FuzzySet.LFuzzySet L X → FuzzySet.LFuzzySet L X`. -/
@[expose] def closureOpToSys {L : Type*} [Semigroup L] [CompleteLattice L] {X : Type*}
    (c : FuzzySet.LFuzzySet L X → FuzzySet.LFuzzySet L X) (f : FuzzySet.LFuzzySet L X) : L :=
  ⨅ x : X, c f x ⇨ᵣ f x

/-- Definitional unfolding of `closureOpToSys`. -/
lemma closureOpToSys_def {L : Type*} [Semigroup L] [CompleteLattice L] {X : Type*}
    (c : FuzzySet.LFuzzySet L X → FuzzySet.LFuzzySet L X) (f : FuzzySet.LFuzzySet L X) :
    closureOpToSys c f = ⨅ x : X, c f x ⇨ᵣ f x :=
  rfl

@[simp, grind =] lemma closureOpToSys_apply {L : Type*} [Semigroup L] [CompleteLattice L]
    {X : Type*} (c : FuzzySet.LFuzzySet L X → FuzzySet.LFuzzySet L X)
    (f : FuzzySet.LFuzzySet L X) :
    closureOpToSys c f = ⨅ x : X, c f x ⇨ᵣ f x :=
  rfl

section CommQuantale

variable {L : Type*} [CompleteLattice L] [CommMonoid L] [IsQuantale L]

private lemma sys_mul_le_of_op_zadehPull_mul_le {X Y : Type*}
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

/-- In a commutative quantale, `closureSysToOp Υ` is monotone for every functional `Υ`. -/
theorem closureSysToOp_mono {X : Type*} (Υ : FuzzySet.LFuzzySet L X → L) :
    Monotone (closureSysToOp Υ) :=
  fun _ _ hle x ↦ iInf_mono fun g ↦ rightMulResiduation_anti_left (g x) <|
    mul_le_mul_right (iInf_mono fun z ↦ rightMulResiduation_anti_left (g z) (hle z)) (Υ g)

/-- In a commutative quantale, if `IsEnrichedClosureSystem Υ`, then `closureSysToOp Υ` satisfies
`IsStrongClosureOp`. -/
theorem isStrongClosureOp_closureSysToOp_of_isEnriched {X : Type*}
    {Υ : FuzzySet.LFuzzySet L X → L} (hE : IsEnrichedClosureSystem Υ) :
    IsStrongClosureOp (closureSysToOp Υ) := isStrongClosureOp_iff.mpr fun a f x ↦ by
  rw [lFuzzySet_mul_apply, constFuzzy_apply, closureSysToOp_apply]
  refine le_iInf fun g ↦ ?_
  rw [mul_comm a _, le_rightMulResiduation_iff, mul_right_comm _ a _,
    ← le_rightMulResiduation_iff, ← le_rightMulResiduation_iff]
  let g' : FuzzySet.LFuzzySet L X := fuzzyImp (constFuzzy X a) g
  have hcur : (⨅ z : X, ((constFuzzy X a * f) z ⇨ᵣ g z)) = ⨅ z : X, (f z ⇨ᵣ g' z) :=
    iInf_congr fun z ↦ by
      rw [lFuzzySet_mul_apply, constFuzzy_apply, mul_comm a (f z), mul_rightMulResiduation]
      rfl
  rw [hcur]
  exact (iInf_le (fun h : FuzzySet.LFuzzySet L X ↦
      (Υ h * ⨅ z : X, (f z ⇨ᵣ h z)) ⇨ᵣ h x) g').trans
    (rightMulResiduation_anti_left (g' x)
      (mul_le_mul_left (isEnrichedClosureSystem_iff.mp hE a g) _))

/-- Fixed-scale continuity inequality for `closureSysToOp`. -/
theorem closureSysToOp_zadehPull_mul_le_of_sys_mul_le {X Y : Type*}
    {sysX : FuzzySet.LFuzzySet L X → L} {sysY : FuzzySet.LFuzzySet L Y → L} {φ : X → Y} {l : L}
    (hφ : ∀ k : FuzzySet.LFuzzySet L Y, sysY k * l ≤ sysX (zadehPull φ k))
    (x : X) (h : FuzzySet.LFuzzySet L Y) :
    closureSysToOp sysX (zadehPull φ h) x * l ≤ zadehPull φ (closureSysToOp sysY h) x := by
  rw [zadehPull_apply, closureSysToOp_apply sysY]
  refine le_iInf fun k ↦ ?_
  rw [le_rightMulResiduation_iff, mul_assoc, ← le_rightMulResiduation_iff, closureSysToOp_apply]
  refine (iInf_le (fun f : FuzzySet.LFuzzySet L X ↦
      (sysX f * ⨅ z : X, (zadehPull φ h z ⇨ᵣ f z)) ⇨ᵣ f x) (zadehPull φ k)).trans
    (rightMulResiduation_anti_left (k (φ x)) ?_)
  have hiInf : (⨅ y : Y, (h y ⇨ᵣ k y)) ≤ ⨅ z : X, (zadehPull φ h z ⇨ᵣ zadehPull φ k z) :=
    le_iInf fun z ↦ iInf_le (fun y : Y ↦ h y ⇨ᵣ k y) (φ z)
  calc l * (sysY k * ⨅ y : Y, (h y ⇨ᵣ k y))
      = (sysY k * l) * ⨅ y : Y, (h y ⇨ᵣ k y) := by ac_rfl
    _ ≤ sysX (zadehPull φ k) * ⨅ y : Y, (h y ⇨ᵣ k y) := mul_le_mul_left (hφ k) _
    _ ≤ sysX (zadehPull φ k) * ⨅ z : X, (zadehPull φ h z ⇨ᵣ zadehPull φ k z) :=
        mul_le_mul_right hiInf _

/-- In a commutative quantale, if `c` is monotone and strong, then `closureOpToSys c` is an
enriched $L$-fuzzy closure system. -/
theorem isEnrichedClosureSystem_closureOpToSys {X : Type*}
    {c : FuzzySet.LFuzzySet L X → FuzzySet.LFuzzySet L X}
    (hmono : Monotone c) (hstrong : IsStrongClosureOp c) :
    IsEnrichedClosureSystem (closureOpToSys c) :=
  isEnrichedClosureSystem_iff.mpr fun a f ↦ by
    simp only [closureOpToSys_apply, fuzzyImp_apply, constFuzzy_apply]
    refine iInf_mono fun x ↦ ?_
    rw [← mul_rightMulResiduation, mul_comm _ a]
    exact rightMulResiduation_anti_left (f x) <|
      (isStrongClosureOp_iff.mp hstrong a (fuzzyImp (constFuzzy X a) f) x).trans
        (hmono (fun y ↦ by
          rw [lFuzzySet_mul_apply, constFuzzy_apply, fuzzyImp_apply, mul_comm]
          exact rightMulResiduation_mul_le a (f y)) x)

end CommQuantale

/-- Along any `FCSS`-morphism `φ : X ⟶ Y`, `closureSysToOp` satisfies the scaled closure-continuity
inequality for some strictly positive scale `l > ⊥`. -/
theorem closureSysToOp_zadehPull_mul_le {L : Type u} [CompleteLattice L] [CommMonoid L]
    [IsQuantale L] {X Y : LFuzzyClosureSystemSpace.{u, v} L}
    (φ : LFuzzyClosureSystemSpace.Hom X Y) :
    ∃ l : L, ⊥ < l ∧ ∀ (x : X.carrier) (h : FuzzySet.LFuzzySet L Y.carrier),
      closureSysToOp X.sys (zadehPull φ.toFun h) x * l ≤
        zadehPull φ.toFun (closureSysToOp Y.sys h) x :=
  let ⟨l, hl, hscale⟩ := φ.exists_scale
  ⟨l, hl, fun x h ↦ closureSysToOp_zadehPull_mul_le_of_sys_mul_le hscale x h⟩

/-- Scaled continuity transfer from any operator `opX`/`opY` to `closureOpToSys`. -/
theorem closureOpToSys_zadehPull_mul_le {L : Type*} [CompleteLattice L] [CommMonoid L]
    [IsQuantale L] {X Y : Type*}
    {opX : FuzzySet.LFuzzySet L X → FuzzySet.LFuzzySet L X}
    {opY : FuzzySet.LFuzzySet L Y → FuzzySet.LFuzzySet L Y} {φ : X → Y}
    (hcl : ∃ l : L, ⊥ < l ∧ ∀ (x : X) (g : FuzzySet.LFuzzySet L Y),
      opX (zadehPull φ g) x * l ≤ zadehPull φ (opY g) x) :
    ∃ l : L, ⊥ < l ∧ ∀ g : FuzzySet.LFuzzySet L Y,
      closureOpToSys opY g * l ≤ closureOpToSys opX (zadehPull φ g) :=
  let ⟨l, hl, hop⟩ := hcl
  ⟨l, hl, fun g ↦ sys_mul_le_of_op_zadehPull_mul_le hop g⟩

section IntegralQuantale

variable {L : Type*} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
  [MultiplicativeLattice.IsIntegral L]

/-- Over an integral commutative quantale, `closureSysToOp Υ 1 = 1` for every functional `Υ`. -/
@[simp] theorem closureSysToOp_one {X : Type*} (Υ : FuzzySet.LFuzzySet L X → L) :
    closureSysToOp Υ 1 = 1 := by
  ext x
  rw [closureSysToOp_apply, lFuzzySet_one_apply]
  refine le_antisymm (le_one _) (le_iInf fun g ↦ ?_)
  rw [one_le_iff_eq_one, rightMulResiduation_eq_one_iff]
  calc Υ g * ⨅ z : X, ((1 : FuzzySet.LFuzzySet L X) z ⇨ᵣ g z)
      ≤ ⨅ z : X, ((1 : FuzzySet.LFuzzySet L X) z ⇨ᵣ g z) := mul_le_right (Υ g) _
    _ ≤ (1 : FuzzySet.LFuzzySet L X) x ⇨ᵣ g x := iInf_le _ x
    _ = g x := by rw [lFuzzySet_one_apply, one_rightMulResiduation_eq]

/-- Over an integral commutative quantale, `f ≤ closureSysToOp Υ f` for every functional `Υ`. -/
theorem le_closureSysToOp {X : Type*} (Υ : FuzzySet.LFuzzySet L X → L)
    (f : FuzzySet.LFuzzySet L X) :
    f ≤ closureSysToOp Υ f := fun x ↦ by
  rw [closureSysToOp_apply]
  refine le_iInf fun g ↦ le_rightMulResiduation_iff.mpr ?_
  have hle : Υ g * ⨅ z : X, (f z ⇨ᵣ g z) ≤ f x ⇨ᵣ g x :=
    (mul_le_right (Υ g) _).trans (iInf_le (fun z : X ↦ f z ⇨ᵣ g z) x)
  rw [mul_comm]
  exact (mul_le_mul_left hle (f x)).trans (rightMulResiduation_mul_le (f x) (g x))

/-- Over an integral commutative quantale, `closureOpToSys c` is an $L$-fuzzy closure system for
every `ClosureOperator` `c` on `FuzzySet.LFuzzySet L X`. -/
theorem isLFuzzyClosureSystem_closureOpToSys {X : Type*}
    (c : ClosureOperator (FuzzySet.LFuzzySet L X)) :
    IsLFuzzyClosureSystem (closureOpToSys c) := by
  refine isLFuzzyClosureSystem_iff.mpr ⟨le_antisymm (le_one _) (le_iInf fun x ↦
    (rightMulResiduation_one (c 1 x)).symm.le), fun S ↦ le_iInf fun x ↦ ?_⟩
  rw [FuzzySet.LFuzzySet.sInf_apply, sInf_image', rightMulResiduation_iInf]
  refine le_iInf fun (f : ↥S) ↦ (iInf₂_le f.1 f.2).trans ?_
  exact (iInf_le (fun y ↦ c f.1 y ⇨ᵣ f.1 y) x).trans
    (rightMulResiduation_anti_left (f.1 x) (c.monotone (sInf_le f.2) x))

/-- Over an integral commutative quantale, `closureOpToSys c` is an $L$-fuzzy closure system for
every Kuratowski $L$-fuzzy closure operator `c`. -/
theorem IsLFuzzyClosureOp.isLFuzzyClosureSystem_closureOpToSys {X : Type*}
    {c : FuzzySet.LFuzzySet L X → FuzzySet.LFuzzySet L X} (hc : IsLFuzzyClosureOp c) :
    IsLFuzzyClosureSystem (closureOpToSys c) :=
  Papers.arxiv_2212_08520.isLFuzzyClosureSystem_closureOpToSys
    (ClosureOperator.mk' c hc.monotone hc.le_apply fun f ↦ (hc.idem f).le)

/-- For every functional `Υ` over an integral commutative quantale,
`Υ f ≤ closureOpToSys (closureSysToOp Υ) f`. -/
theorem le_closureOpToSys_closureSysToOp {X : Type*} (Υ : FuzzySet.LFuzzySet L X → L)
    (f : FuzzySet.LFuzzySet L X) :
    Υ f ≤ closureOpToSys (closureSysToOp Υ) f := by
  rw [closureOpToSys_apply]
  refine le_iInf fun x ↦ le_rightMulResiduation_iff.mpr ?_
  have hcf : closureSysToOp Υ f x ≤ Υ f ⇨ᵣ f x := by
    rw [closureSysToOp_apply]
    refine (iInf_le _ f).trans ?_
    have hself : (⨅ z : X, (f z ⇨ᵣ f z)) = 1 :=
      le_antisymm (le_one _) (le_iInf fun _ ↦ by simp)
    rw [hself, mul_one]
  rw [mul_comm]
  exact (mul_le_mul_left hcf (Υ f)).trans (rightMulResiduation_mul_le (Υ f) (f x))

/-- Unconditional round-trip identity: for every strong `ClosureOperator` `c` over any integral
commutative quantale `L`, `closureSysToOp (closureOpToSys c) = c`. -/
theorem closureSysToOp_closureOpToSys_eq {X : Type*}
    (c : ClosureOperator (FuzzySet.LFuzzySet L X)) (hstrong : IsStrongClosureOp c) :
    closureSysToOp (closureOpToSys c) = c := by
  ext f x
  rw [closureSysToOp_apply]
  refine le_antisymm ?_ (le_iInf fun g ↦ le_rightMulResiduation_iff.mpr ?_)
  · refine (iInf_le _ (c f)).trans ?_
    have hsys : closureOpToSys c (c f) = 1 := by
      rw [closureOpToSys_apply, c.idempotent f]
      exact le_antisymm (le_one _) (le_iInf fun _ ↦ by simp)
    have himp : (⨅ z : X, (f z ⇨ᵣ c f z)) = 1 :=
      le_antisymm (le_one _) (le_iInf fun z ↦ by
        rw [one_le_iff_eq_one, rightMulResiduation_eq_one_iff]
        exact c.le_closure f z)
    rw [hsys, himp, mul_one, one_rightMulResiduation_eq]
  · let a : L := ⨅ z : X, (f z ⇨ᵣ g z)
    have haf_le : constFuzzy X a * f ≤ g := fun z ↦
      le_rightMulResiduation_iff.mp (iInf_le (fun w : X ↦ f w ⇨ᵣ g w) z)
    have hcg_le : a * c f x ≤ c g x :=
      (isStrongClosureOp_iff.mp hstrong a f x).trans (c.monotone haf_le x)
    have hsys_cg : closureOpToSys c g * c g x ≤ g x := by
      rw [← le_rightMulResiduation_iff, closureOpToSys_apply]
      exact iInf_le (fun y : X ↦ c g y ⇨ᵣ g y) x
    calc c f x * (closureOpToSys c g * a)
        = closureOpToSys c g * (a * c f x) := by ac_rfl
      _ ≤ closureOpToSys c g * c g x := mul_le_mul_right hcg_le _
      _ ≤ g x := hsys_cg

/-- Unconditional round-trip identity for strong Kuratowski $L$-fuzzy closure operators `c`. -/
theorem IsLFuzzyClosureOp.closureSysToOp_closureOpToSys_eq {X : Type*}
    {c : FuzzySet.LFuzzySet L X → FuzzySet.LFuzzySet L X}
    (hc : IsLFuzzyClosureOp c) (hstrong : IsStrongClosureOp c) :
    closureSysToOp (closureOpToSys c) = c :=
  Papers.arxiv_2212_08520.closureSysToOp_closureOpToSys_eq
    (ClosureOperator.mk' c hc.monotone hc.le_apply fun f ↦ (hc.idem f).le) hstrong

end IntegralQuantale

/-! ### 2. Unconditional Backward Functors $F_4^{-1}$ and $F_5^{-1}$ -/

section BackwardFunctors

variable {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
  [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L]

/-- Unconditional functor from $L$-fuzzy Moore closure spaces to `FCSS` via `closureOpToSys`. -/
@[expose, simps] def mooreFcsToFcssFunctor :
    LFuzzyMooreClosureSpace.{u, v} L ⥤ LFuzzyClosureSystemSpace.{u, v} L where
  obj X := ⟨X.carrier, closureOpToSys X.cl, isLFuzzyClosureSystem_closureOpToSys X.cl⟩
  map φ := ⟨φ.toFun, closureOpToSys_zadehPull_mul_le φ.exists_scale⟩

/-- Unconditional functor from strong $L$-fuzzy Moore closure spaces to `EFCSS`. -/
@[expose, simps] def strongMooreFcsToEfcssFunctor :
    StrongLFuzzyMooreClosureSpace.{u, v} L ⥤ EnrichedLFuzzyClosureSystemSpace.{u, v} L where
  obj X :=
    ⟨⟨X.obj.carrier, closureOpToSys X.obj.cl, isLFuzzyClosureSystem_closureOpToSys X.obj.cl⟩,
      isEnrichedClosureSystem_closureOpToSys X.obj.cl.monotone X.property⟩
  map φ := ObjectProperty.homMk (mooreFcsToFcssFunctor.map φ.hom)

/-- Unconditional functor $F_4^{-1}$ from $L$-fuzzy closure spaces (`FCS`) to `FCSS`. -/
@[expose, simps] def fcsToFcssFunctor :
    LFuzzyClosureSpace.{u, v} L ⥤ LFuzzyClosureSystemSpace.{u, v} L where
  obj X := ⟨X.carrier, closureOpToSys X.cl, isLFuzzyClosureSystem_closureOpToSys X.cl⟩
  map φ := ⟨φ.toFun, closureOpToSys_zadehPull_mul_le φ.exists_scale⟩

/-- Unconditional functor $F_5^{-1}$ from strong $L$-fuzzy closure spaces (`SFCS`) to `EFCSS`. -/
@[expose, simps] def sfcsToEfcssFunctor :
    StrongLFuzzyClosureSpace.{u, v} L ⥤ EnrichedLFuzzyClosureSystemSpace.{u, v} L where
  obj X :=
    ⟨⟨X.obj.carrier, closureOpToSys X.obj.cl, isLFuzzyClosureSystem_closureOpToSys X.obj.cl⟩,
      isEnrichedClosureSystem_closureOpToSys X.obj.cl.monotone X.property⟩
  map φ := ObjectProperty.homMk (fcsToFcssFunctor.map φ.hom)

/-- Strict square commutativity for $F_4^{-1}$ and $F_5^{-1}$. -/
theorem sfcsInclusion_comp_fcsToFcssFunctor :
    sfcsInclusion.{u, v} (L := L) ⋙ fcsToFcssFunctor =
      sfcsToEfcssFunctor ⋙ efcssInclusion :=
  rfl

/-- Strict square commutativity for the Moore closure backward functors. -/
theorem sfcsMooreInclusion_comp_mooreFcsToFcssFunctor :
    sfcsMooreInclusion.{u, v} (L := L) ⋙ mooreFcsToFcssFunctor =
      strongMooreFcsToEfcssFunctor ⋙ efcssInclusion :=
  rfl

end BackwardFunctors

end ClosureOpsAndSystems

/-! ### 3. Counterexamples on `unitInterval` and Idempotent Repair ($F_4$, $F_5$) -/

section ClosureSysToOpCounterexamplesAndIdempotentRepair

universe u v

private lemma half_res_quarter_le_half :
    (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ⇨ᵣ
      ⟨1 / 4, by norm_num, by norm_num⟩ ≤ ⟨1 / 2, by norm_num, by norm_num⟩ := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let quarter : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  have hmp := Subtype.coe_le_coe.mpr (rightMulResiduation_mul_le half quarter)
  rw [Set.Icc.coe_mul, mul_comm] at hmp
  rw [← Subtype.coe_le_coe]
  dsimp [half, quarter] at hmp ⊢
  linarith

/-- Counterexample on `unitInterval`: there exists a 3-point (`Fin 3`) enriched $L$-fuzzy closure
system space `X` whose induced operator `closureSysToOp X.obj.sys` fails Kuratowski binary join
preservation `c (f ⊔ g) = c f ⊔ c g`. -/
theorem exists_fcss_not_kuratowski_closureSysToOp_unitInterval :
    ∃ (X : EnrichedLFuzzyClosureSystemSpace.{0, 0} unitInterval)
      (f g : FuzzySet.LFuzzySet unitInterval X.obj.carrier),
      closureSysToOp X.obj.sys (f ⊔ g) ≠
          closureSysToOp X.obj.sys f ⊔ closureSysToOp X.obj.sys g ∧
        ¬ IsLFuzzyClosureOp (closureSysToOp X.obj.sys) := by
  let Υ : FuzzySet.LFuzzySet unitInterval (Fin 3) → unitInterval := fun h ↦ (h 0 ⊓ h 1) ⇨ᵣ h 2
  have hsys : IsLFuzzyClosureSystem Υ := isLFuzzyClosureSystem_iff.mpr
    ⟨by simp [Υ], fun S ↦ by
      dsimp only [Υ]
      rw [FuzzySet.LFuzzySet.sInf_apply, FuzzySet.LFuzzySet.sInf_apply,
        FuzzySet.LFuzzySet.sInf_apply]
      simp_rw [sInf_image']
      rw [rightMulResiduation_iInf]
      refine le_iInf fun (i : ↥S) ↦ ?_
      have hi : (⨅ f ∈ S, (f 0 ⊓ f 1) ⇨ᵣ f 2) ≤ (i.1 0 ⊓ i.1 1) ⇨ᵣ i.1 2 := iInf₂_le i.1 i.2
      refine hi.trans (rightMulResiduation_anti_left (i.1 2) (inf_le_inf ?_ ?_))
      · exact iInf_le (fun h : ↥S ↦ h.1 0) i
      · exact iInf_le (fun h : ↥S ↦ h.1 1) i⟩
  have henr : IsEnrichedClosureSystem Υ := isEnrichedClosureSystem_iff.mpr fun a h ↦ by
    simp only [Υ, fuzzyImp_apply, constFuzzy_apply]
    have hinf : (a ⇨ᵣ h 0) ⊓ (a ⇨ᵣ h 1) = a ⇨ᵣ (h 0 ⊓ h 1) :=
      le_antisymm (le_rightMulResiduation_iff.mpr (le_inf
          ((mul_le_mul_left inf_le_left a).trans (rightMulResiduation_mul_le a (h 0)))
          ((mul_le_mul_left inf_le_right a).trans (rightMulResiduation_mul_le a (h 1)))))
        (le_inf (rightMulResiduation_mono_right a inf_le_left)
          (rightMulResiduation_mono_right a inf_le_right))
    rw [hinf]
    exact rightMulResiduation_le_rightMulResiduation_right a (h 0 ⊓ h 1) (h 2)
  let X : EnrichedLFuzzyClosureSystemSpace.{0, 0} unitInterval := ⟨⟨Fin 3, Υ, hsys⟩, henr⟩
  let f : FuzzySet.LFuzzySet unitInterval (Fin 3) := crispIndicator {0}
  let g : FuzzySet.LFuzzySet unitInterval (Fin 3) := crispIndicator {1}
  have eval_zero : ∀ {k : FuzzySet.LFuzzySet unitInterval (Fin 3)},
      Υ k = 1 → k 2 = 0 → closureSysToOp Υ k 2 = 0 :=
    fun {k} hΥk hk2 ↦ le_antisymm (by
      rw [closureSysToOp_apply]
      refine (iInf_le _ k).trans ?_
      have hself : (⨅ z : Fin 3, (k z ⇨ᵣ k z)) = 1 :=
        le_antisymm (unitInterval.le_one _) (le_iInf fun _ ↦ by simp)
      rw [hΥk, hself, mul_one, one_rightMulResiduation_eq, hk2]) (unitInterval.nonneg _)
  have hcf : closureSysToOp Υ f 2 = 0 := eval_zero (by
      have hf1 : f 1 = ⊥ := crispIndicator_singleton_of_ne (by decide)
      change (f 0 ⊓ f 1) ⇨ᵣ f 2 = 1
      rw [hf1, inf_bot_eq, bot_rightMulResiduation])
    (crispIndicator_singleton_of_ne (by decide))
  have hcg : closureSysToOp Υ g 2 = 0 := eval_zero (by
      have hg0 : g 0 = ⊥ := crispIndicator_singleton_of_ne (by decide)
      change (g 0 ⊓ g 1) ⇨ᵣ g 2 = 1
      rw [hg0, bot_inf_eq, bot_rightMulResiduation])
    (crispIndicator_singleton_of_ne (by decide))
  have hsup : closureSysToOp Υ (f ⊔ g) 2 = 1 := le_antisymm (unitInterval.le_one _) <|
    le_iInf fun h ↦ by
      rw [one_le_iff_eq_one, rightMulResiduation_eq_one_iff]
      have hz0 : (⨅ z : Fin 3, ((f ⊔ g) z ⇨ᵣ h z)) ≤ h 0 := (iInf_le _ 0).trans <| by
        have hfg0 : (f ⊔ g) 0 = 1 := by
          rw [FuzzySet.LFuzzySet.sup_apply]
          dsimp only [f]
          rw [crispIndicator_singleton_self]
          exact sup_eq_left.mpr (le_one _)
        rw [hfg0, one_rightMulResiduation_eq]
      have hz1 : (⨅ z : Fin 3, ((f ⊔ g) z ⇨ᵣ h z)) ≤ h 1 := (iInf_le _ 1).trans <| by
        have hfg1 : (f ⊔ g) 1 = 1 := by
          rw [FuzzySet.LFuzzySet.sup_apply]
          dsimp only [g]
          rw [crispIndicator_singleton_self]
          exact sup_eq_right.mpr (le_one _)
        rw [hfg1, one_rightMulResiduation_eq]
      exact (mul_le_mul_right (le_inf hz0 hz1) (Υ h)).trans
        (rightMulResiduation_mul_le (h 0 ⊓ h 1) (h 2))
  have hne : closureSysToOp Υ (f ⊔ g) ≠ closureSysToOp Υ f ⊔ closureSysToOp Υ g := fun hEq ↦
    one_ne_zero (by
      have hv := congr_arg (fun F : FuzzySet.LFuzzySet unitInterval (Fin 3) ↦ F 2) hEq
      rwa [hsup, FuzzySet.LFuzzySet.sup_apply, hcf, hcg, max_self] at hv)
  exact ⟨X, f, g, hne, fun hc ↦ hne (hc.map_sup f g)⟩

/-- Counterexample on `unitInterval` (with standard product `*`): on `Bool` with
`Υ g = 1` if `g false = g true` and `1/2` otherwise, `X = (Bool, Υ)` is both enriched and strong,
yet at `f = (1, 1/4)` we have `closureSysToOp Υ f true = 1/2` while
`closureSysToOp Υ (closureSysToOp Υ f) true = 1 ≠ 1/2`. -/
theorem exists_efcss_not_idempotent_closureSysToOp_unitInterval :
    ∃ (X : EnrichedLFuzzyClosureSystemSpace.{0, 0} unitInterval)
      (f : FuzzySet.LFuzzySet unitInterval X.obj.carrier),
      IsStrongClosureSystem X.obj.sys ∧
        closureSysToOp X.obj.sys (closureSysToOp X.obj.sys f) ≠ closureSysToOp X.obj.sys f ∧
        ¬ ∃ c : ClosureOperator (FuzzySet.LFuzzySet unitInterval X.obj.carrier),
          ⇑c = closureSysToOp X.obj.sys := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let quarter : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let Υ : FuzzySet.LFuzzySet unitInterval Bool → unitInterval := fun g ↦
    @ite _ (g false = g true) (Classical.propDecidable _) 1 half
  have hhalf_le : ∀ g : FuzzySet.LFuzzySet unitInterval Bool, half ≤ Υ g := fun g ↦ by
    by_cases h : g false = g true
    · rw [show Υ g = 1 from ite_eq_left h]; exact unitInterval.le_one half
    · rw [show Υ g = half from ite_eq_right h]
  have hsys : IsLFuzzyClosureSystem Υ := isLFuzzyClosureSystem_iff.mpr
    ⟨ite_eq_left rfl, fun S ↦ by
      by_cases hS : ∀ g ∈ S, g false = g true
      · have hs : (sInf S) false = (sInf S) true := by
          rw [FuzzySet.LFuzzySet.sInf_apply, FuzzySet.LFuzzySet.sInf_apply, sInf_image',
            sInf_image']
          exact iInf_congr fun (i : ↥S) ↦ hS i.1 i.2
        rw [show Υ (sInf S) = 1 from ite_eq_left hs]; exact unitInterval.le_one _
      · push Not at hS
        obtain ⟨g₀, hg₀S, hg₀ne⟩ := hS
        exact (iInf₂_le g₀ hg₀S).trans ((ite_eq_right hg₀ne).le.trans (hhalf_le (sInf S)))⟩
  have hpres : ∀ (op : unitInterval → unitInterval) (g : FuzzySet.LFuzzySet unitInterval Bool),
      Υ g ≤ Υ ⟨fun b ↦ op (g b)⟩ := fun op g ↦ by
    by_cases h : g false = g true
    · rw [show Υ g = 1 from ite_eq_left h,
        show Υ ⟨fun b ↦ op (g b)⟩ = 1 from ite_eq_left (congr_arg op h)]
    · rw [show Υ g = half from ite_eq_right h]; exact hhalf_le ⟨fun b ↦ op (g b)⟩
  let X : EnrichedLFuzzyClosureSystemSpace.{0, 0} unitInterval :=
    ⟨⟨Bool, Υ, hsys⟩, isEnrichedClosureSystem_iff.mpr fun a g ↦ hpres (a ⇨ᵣ ·) g⟩
  let f : FuzzySet.LFuzzySet unitInterval Bool := ⟨fun b ↦ if b then quarter else 1⟩
  have hcf_false : closureSysToOp Υ f false = 1 :=
    le_antisymm (unitInterval.le_one _) (le_closureSysToOp Υ f false)
  have hcf_true : closureSysToOp Υ f true = half := le_antisymm
    (by
      rw [closureSysToOp_apply]
      refine (iInf_le _ f).trans ?_
      have hfne : f false ≠ f true := fun h ↦ by
        have hv := congr_arg Subtype.val h
        dsimp [f, quarter] at hv
        norm_num at hv
      have hself : (⨅ z : Bool, (f z ⇨ᵣ f z)) = 1 :=
        le_antisymm (unitInterval.le_one _) (le_iInf fun _ ↦ by simp)
      rw [show Υ f = half from ite_eq_right hfne, hself, mul_one]
      exact half_res_quarter_le_half)
    (le_iInf fun g ↦ le_rightMulResiduation_iff.mpr <| by
      by_cases hg : g false = g true
      · have hz : (⨅ z : Bool, (f z ⇨ᵣ g z)) ≤ g true :=
          (iInf_le _ false).trans (by
            change (1 : unitInterval) ⇨ᵣ g false ≤ g true
            rw [hg, one_rightMulResiduation_eq])
        exact (mul_assoc half (Υ g) _).symm.trans_le
          ((mul_le_right (half * Υ g) _).trans hz)
      · have hhh : half * half = quarter := by
          ext; rw [Set.Icc.coe_mul]; dsimp [half, quarter]; norm_num
        calc half * (Υ g * ⨅ z : Bool, (f z ⇨ᵣ g z))
            = quarter * ⨅ z : Bool, (f z ⇨ᵣ g z) := by
                rw [show Υ g = half from ite_eq_right hg, ← mul_assoc, hhh]
          _ ≤ quarter * (quarter ⇨ᵣ g true) := mul_le_mul_right (iInf_le _ true) quarter
          _ ≤ g true := by rw [mul_comm]; exact rightMulResiduation_mul_le quarter (g true))
  have hccf_true : closureSysToOp Υ (closureSysToOp Υ f) true = 1 :=
    le_antisymm (unitInterval.le_one _) <| le_iInf fun g ↦ by
      rw [one_le_iff_eq_one, rightMulResiduation_eq_one_iff]
      by_cases hg : g false = g true
      · exact (mul_le_right (Υ g) _).trans
          ((iInf_le _ false).trans (by rw [hcf_false, one_rightMulResiduation_eq, hg]))
      · rw [show Υ g = half from ite_eq_right hg, mul_comm half _]
        exact (mul_le_mul_left ((iInf_le _ true).trans (by rw [hcf_true])) half).trans
          (rightMulResiduation_mul_le half (g true))
  have hne : closureSysToOp Υ (closureSysToOp Υ f) ≠ closureSysToOp Υ f := fun hEq ↦ by
    have hv := congr_arg Subtype.val
      (congr_arg (fun F : FuzzySet.LFuzzySet unitInterval Bool ↦ F true) hEq)
    rw [hccf_true, hcf_true] at hv
    dsimp [half] at hv
    norm_num at hv
  refine ⟨X, f, isStrongClosureSystem_iff.mpr fun a g ↦ hpres (a * ·) g, hne, ?_⟩
  rintro ⟨c, hc⟩
  have hidem := c.idempotent f
  rw [hc] at hidem
  exact hne hidem

/-- Over an integral commutative quantale with idempotent multiplication (`∀ a : L, a * a = a`),
`closureSysToOp Υ` is idempotent for every functional `Υ : FuzzySet.LFuzzySet L X → L`. -/
theorem closureSysToOp_idem_of_mul_idem {L : Type*} [CompleteLattice L] [CommMonoid L]
    [IsQuantale L] [MultiplicativeLattice.IsIntegral L] (hmul_idem : ∀ a : L, a * a = a)
    {X : Type*} (Υ : FuzzySet.LFuzzySet L X → L) (f : FuzzySet.LFuzzySet L X) :
    closureSysToOp Υ (closureSysToOp Υ f) = closureSysToOp Υ f := by
  refine le_antisymm (fun x ↦ ?_) (le_closureSysToOp Υ (closureSysToOp Υ f))
  simp only [closureSysToOp_apply]
  refine le_iInf fun g ↦ (iInf_le (fun h : FuzzySet.LFuzzySet L X ↦
    (Υ h * ⨅ z : X, (closureSysToOp Υ f z ⇨ᵣ h z)) ⇨ᵣ h x) g).trans ?_
  let a : L := Υ g * ⨅ z : X, (f z ⇨ᵣ g z)
  have ha : a ≤ ⨅ z : X, (closureSysToOp Υ f z ⇨ᵣ g z) := le_iInf fun z ↦ by
    rw [le_rightMulResiduation_iff, mul_comm, ← le_rightMulResiduation_iff, closureSysToOp_apply]
    exact iInf_le (fun h : FuzzySet.LFuzzySet L X ↦ (Υ h * ⨅ w : X, (f w ⇨ᵣ h w)) ⇨ᵣ h z) g
  have hmul_a : a ≤ Υ g * ⨅ z : X, (closureSysToOp Υ f z ⇨ᵣ g z) := by
    calc a = Υ g * a := by dsimp only [a]; rw [← mul_assoc, hmul_idem (Υ g)]
      _ ≤ Υ g * ⨅ z : X, (closureSysToOp Υ f z ⇨ᵣ g z) := mul_le_mul_right ha (Υ g)
  exact rightMulResiduation_anti_left (g x) hmul_a

/-- Over an idempotent integral commutative quantale (`[IsIdempotentMul L]`), every functional `Υ`
induces a Mathlib `ClosureOperator` on `FuzzySet.LFuzzySet L X`. -/
@[expose] def closureOp_closureSysToOp {L : Type*} [CompleteLattice L] [CommMonoid L]
    [IsQuantale L] [MultiplicativeLattice.IsIntegral L] [IsIdempotentMul L] {X : Type*}
    (Υ : FuzzySet.LFuzzySet L X → L) : ClosureOperator (FuzzySet.LFuzzySet L X) :=
  ClosureOperator.mk' (closureSysToOp Υ) (closureSysToOp_mono Υ) (le_closureSysToOp Υ)
    fun f ↦ (closureSysToOp_idem_of_mul_idem IsIdempotentMul.mul_idem Υ f).le

@[simp, grind =] lemma closureOp_closureSysToOp_apply {L : Type*} [CompleteLattice L]
    [CommMonoid L] [IsQuantale L] [MultiplicativeLattice.IsIntegral L] [IsIdempotentMul L]
    {X : Type*} (Υ : FuzzySet.LFuzzySet L X → L) (f : FuzzySet.LFuzzySet L X) :
    closureOp_closureSysToOp Υ f = closureSysToOp Υ f :=
  rfl

section IdempotentFunctor

variable {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
  [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L]

private lemma eqToHom_toFun_strongMoore {T : Type v}
    {c₁ c₂ : ClosureOperator (FuzzySet.LFuzzySet L T)}
    {h1₁ : c₁ 1 = 1} {h1₂ : c₂ 1 = 1}
    {hs₁ : IsStrongClosureOp c₁} {hs₂ : IsStrongClosureOp c₂}
    (h : (⟨⟨T, c₁, h1₁⟩, hs₁⟩ : StrongLFuzzyMooreClosureSpace.{u, v} L) =
      ⟨⟨T, c₂, h1₂⟩, hs₂⟩) :
    ((eqToHom h).hom.toFun : T → T) = id := by
  have hobj : (⟨T, c₁, h1₁⟩ : LFuzzyMooreClosureSpace.{u, v} L) = ⟨T, c₂, h1₂⟩ :=
    congr_arg ObjectProperty.FullSubcategory.obj h
  injection hobj with _ hc
  subst hc
  have hh : h = rfl := Subsingleton.elim _ _
  subst hh
  rfl

variable [IsIdempotentMul L]

/-- Forward functor $F_4$ from `LFuzzyClosureSystemSpace L` (`FCSS`) to
`LFuzzyMooreClosureSpace L` over an idempotent integral commutative quantale without bottom
divisors. -/
@[expose, simps] def fcssToMooreFunctor :
    LFuzzyClosureSystemSpace.{u, v} L ⥤ LFuzzyMooreClosureSpace.{u, v} L where
  obj X := ⟨X.carrier, closureOp_closureSysToOp X.sys, closureSysToOp_one X.sys⟩
  map φ := ⟨φ.toFun, closureSysToOp_zadehPull_mul_le φ⟩

/-- Forward functor $F_5$ from `EnrichedLFuzzyClosureSystemSpace L` (`EFCSS`) to
`StrongLFuzzyMooreClosureSpace L` over an idempotent integral commutative quantale without bottom
divisors. -/
@[expose, simps] def efcssToStrongMooreFunctor :
    EnrichedLFuzzyClosureSystemSpace.{u, v} L ⥤ StrongLFuzzyMooreClosureSpace.{u, v} L where
  obj X :=
    ⟨⟨X.obj.carrier, closureOp_closureSysToOp X.obj.sys, closureSysToOp_one X.obj.sys⟩,
      isStrongClosureOp_closureSysToOp_of_isEnriched X.property⟩
  map φ := ObjectProperty.homMk ⟨φ.hom.toFun, closureSysToOp_zadehPull_mul_le φ.hom⟩

/-- Strict commutativity of the forward closure-system–to–Moore-closure square:
`efcssInclusion ⋙ fcssToMooreFunctor = efcssToStrongMooreFunctor ⋙ sfcsMooreInclusion`. -/
theorem efcssInclusion_comp_fcssToMooreFunctor :
    efcssInclusion.{u, v} (L := L) ⋙ fcssToMooreFunctor =
      efcssToStrongMooreFunctor ⋙ sfcsMooreInclusion :=
  rfl

/-- Over an idempotent integral commutative quantale without bottom divisors,
`strongMooreFcsToEfcssFunctor ⋙ efcssToStrongMooreFunctor = 𝟭 _`. -/
theorem strongMooreFcsToEfcssFunctor_comp_efcssToStrongMooreFunctor :
    strongMooreFcsToEfcssFunctor.{u, v} (L := L) ⋙ efcssToStrongMooreFunctor = 𝟭 _ := by
  have h_obj : ∀ X : StrongLFuzzyMooreClosureSpace.{u, v} L,
      (strongMooreFcsToEfcssFunctor ⋙ efcssToStrongMooreFunctor).obj X = (𝟭 _).obj X :=
    fun X ↦ by
      refine ObjectProperty.FullSubcategory.ext (LFuzzyMooreClosureSpace.ext rfl ?_)
      refine heq_of_eq (ClosureOperator.ext _ _ fun f ↦ ?_)
      change closureSysToOp (closureOpToSys X.obj.cl) f = X.obj.cl f
      rw [closureSysToOp_closureOpToSys_eq X.obj.cl X.property]
  refine CategoryTheory.Functor.ext h_obj fun X Y f ↦ ?_
  apply ObjectProperty.hom_ext
  apply LFuzzyMooreClosureSpace.hom_ext
  funext (x : X.obj.carrier)
  have eX : ((eqToHom (h_obj X)).hom.toFun : X.obj.carrier → X.obj.carrier) = id :=
    eqToHom_toFun_strongMoore (h_obj X)
  have eY : ((eqToHom (h_obj Y).symm).hom.toFun : Y.obj.carrier → Y.obj.carrier) = id :=
    eqToHom_toFun_strongMoore (h_obj Y).symm
  change f.hom.toFun x = ((eqToHom (h_obj Y).symm).hom.toFun : Y.obj.carrier → Y.obj.carrier)
    (f.hom.toFun (((eqToHom (h_obj X)).hom.toFun : X.obj.carrier → X.obj.carrier) x))
  rw [eX, eY]
  rfl

end IdempotentFunctor

/-- Scoped `Nontrivial` instance on `MultiplicativeLattice.OfFrame unitInterval`. -/
scoped instance instNontrivialOfFrameUnitInterval :
    Nontrivial (MultiplicativeLattice.OfFrame unitInterval) :=
  ⟨⟨MultiplicativeLattice.OfFrame.toOfFrame 0,
    MultiplicativeLattice.OfFrame.toOfFrame 1,
    fun h ↦ zero_ne_one (congr_arg MultiplicativeLattice.OfFrame.of h)⟩⟩

/-- Concrete non-vacuity check on `MultiplicativeLattice.OfFrame unitInterval`:
`efcssToStrongMooreFunctor` and `strongMooreFcsToEfcssFunctor` instantiate unconditionally on
`[0, 1]` with the Gödel minimum t-norm and recover any strong Moore closure space on the nose. -/
theorem strongMoore_roundTrip_ofFrame_unitInterval
    (X : StrongLFuzzyMooreClosureSpace.{0, 0} (MultiplicativeLattice.OfFrame unitInterval)) :
    (efcssToStrongMooreFunctor.obj (strongMooreFcsToEfcssFunctor.obj X)).obj.cl = X.obj.cl := by
  refine ClosureOperator.ext _ _ fun f ↦ ?_
  change closureSysToOp (closureOpToSys X.obj.cl) f = X.obj.cl f
  rw [closureSysToOp_closureOpToSys_eq X.obj.cl X.property]

end ClosureSysToOpCounterexamplesAndIdempotentRepair

end

end Papers.arxiv_2212_08520
