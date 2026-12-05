module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pasha Zusmanovich, "On the utility of
   Robinson-Amitsur ultrafilters. III", arXiv:2211.06633 (v1), https://arxiv.org/abs/2211.06633,
   DOI: https://doi.org/10.1007/s10998-021-00445-3. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.UniversalAlgebra.Subdirect
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Ring.MinimalAxioms
public import Papers.arxiv_2211_06633.UltraproductEmbedding

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Universal Algebraic Geometry Remark Witnesses on Commutative Rings

This module provides positive and negative commutative-ring witnesses for the Universal Algebraic
Geometry Remark (, `main.tex:402–412`) of Pasha Zusmanovich's
*On the utility of Robinson--Amitsur ultrafilters. III* (`arXiv:2211.06633v1`), formalized
strictly under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_06633.freeAlgebraCommRing`,
  `Papers.arxiv_2211_06633.mvPolynomial_mem_commRingClass`,
  `Papers.arxiv_2211_06633.freeAlgebraCommRingEquivMvPolynomial`: identification of the free
  commutative ring `FreeAlgebra commRingClass.{0} α` with `MvPolynomial α ℤ` over `Language.ring`.
- `Papers.arxiv_2211_06633.freeAlgebra_commRingClass_isFinitelySubdirectlyIrreducible`: finite
  subdirect irreducibility of every free commutative ring `FreeAlgebra commRingClass.{0} α`.
- `Papers.arxiv_2211_06633.uliftInt_finEquationalTheory_eq_commRingClass`,
  `Papers.arxiv_2211_06633.exists_ultrapower_embedding_freeAlgebra_commRingClass_uliftInt`:
  positive witness on `ULift ℤ`, showing every free commutative ring embeds into an ultrapower of
  `ULift ℤ`.
- `Papers.arxiv_2211_06633.zmod2Bundled`,
  `Papers.arxiv_2211_06633.not_exists_ultrapower_embedding_freeAlgebra_commRingClass_zmod2`:
  negative witness on `ZMod 2`, showing `FreeAlgebra commRingClass.{0} ℕ` does not embed into any
  ultrapower of `ZMod 2`.
-/

public section

namespace Papers.arxiv_2211_06633

open FirstOrder Filter Cardinal CategoryTheory
open FirstOrder.Language

private lemma ringHom_realize_term {R S : Type*} [Ring R] [Ring S]
    [Ring.CompatibleRing R] [Ring.CompatibleRing S] (f : R →+* S) {α : Type*}
    (t : Language.ring.Term α) (v : α → R) :
    f (t.realize v) = t.realize (f ∘ v) := by
  induction t with
  | var _ => rfl
  | func g ts ih =>
    rw [Term.realize_func, Term.realize_func]
    cases g with
    | add =>
      change f (Structure.funMap Ring.addFunc _) = Structure.funMap Ring.addFunc _
      rw [Ring.CompatibleRing.funMap_add, Ring.CompatibleRing.funMap_add, map_add, ih 0, ih 1]
    | mul =>
      change f (Structure.funMap Ring.mulFunc _) = Structure.funMap Ring.mulFunc _
      rw [Ring.CompatibleRing.funMap_mul, Ring.CompatibleRing.funMap_mul, map_mul, ih 0, ih 1]
    | neg =>
      change f (Structure.funMap Ring.negFunc _) = Structure.funMap Ring.negFunc _
      rw [Ring.CompatibleRing.funMap_neg, Ring.CompatibleRing.funMap_neg, map_neg, ih 0]
    | zero =>
      change f (Structure.funMap Ring.zeroFunc _) = Structure.funMap Ring.zeroFunc _
      rw [Ring.CompatibleRing.funMap_zero, Ring.CompatibleRing.funMap_zero, map_zero]
    | one =>
      change f (Structure.funMap Ring.oneFunc _) = Structure.funMap Ring.oneFunc _
      rw [Ring.CompatibleRing.funMap_one, Ring.CompatibleRing.funMap_one, map_one]

private lemma freeAlgebra_commRing_satisfiesEquation (γ : Type) {β : Type*}
    {t₁ t₂ : Language.ring.Term β}
    (h : ∀ (R : Type) [CommRing R] [Ring.CompatibleRing R], SatisfiesEquation R t₁ t₂) :
    SatisfiesEquation (FreeAlgebra commRingClass.{0} γ) t₁ t₂ := by
  apply FreeAlgebra.satisfiesEquation_of_equationalCongruence γ
  intro B hB
  obtain ⟨instB, hstr⟩ := mem_commRingClass_iff.mp hB
  let _ : CommRing B := instB
  let _ : Ring.CompatibleRing B := Ring.compatibleRingOfRing B
  exact @Eq.subst (Language.ring.Structure B)
    (fun s ↦ @SatisfiesEquation Language.ring B s _ t₁ t₂) _ B.str hstr (h B)

private lemma freeAlgebra_addAssoc (γ : Type) :
    SatisfiesEquation (FreeAlgebra commRingClass.{0} γ)
      (((Term.var 0 : Language.ring.Term (Fin 3)) + Term.var 1) + Term.var 2)
      ((Term.var 0 : Language.ring.Term (Fin 3)) + (Term.var 1 + Term.var 2)) :=
  freeAlgebra_commRing_satisfiesEquation γ fun _ _ _ v ↦ by simp [add_assoc]

private lemma freeAlgebra_zeroAdd (γ : Type) :
    SatisfiesEquation (FreeAlgebra commRingClass.{0} γ)
      ((0 : Language.ring.Term (Fin 1)) + Term.var 0) (Term.var 0) :=
  freeAlgebra_commRing_satisfiesEquation γ fun _ _ _ v ↦ by simp

private lemma freeAlgebra_negAddCancel (γ : Type) :
    SatisfiesEquation (FreeAlgebra commRingClass.{0} γ)
      (-(Term.var 0 : Language.ring.Term (Fin 1)) + Term.var 0) 0 :=
  freeAlgebra_commRing_satisfiesEquation γ fun _ _ _ v ↦ by simp

private lemma freeAlgebra_mulAssoc (γ : Type) :
    SatisfiesEquation (FreeAlgebra commRingClass.{0} γ)
      (((Term.var 0 : Language.ring.Term (Fin 3)) * Term.var 1) * Term.var 2)
      ((Term.var 0 : Language.ring.Term (Fin 3)) * (Term.var 1 * Term.var 2)) :=
  freeAlgebra_commRing_satisfiesEquation γ fun _ _ _ v ↦ by simp [mul_assoc]

private lemma freeAlgebra_mulComm (γ : Type) :
    SatisfiesEquation (FreeAlgebra commRingClass.{0} γ)
      ((Term.var 0 : Language.ring.Term (Fin 2)) * Term.var 1)
      ((Term.var 1 : Language.ring.Term (Fin 2)) * Term.var 0) :=
  freeAlgebra_commRing_satisfiesEquation γ fun _ _ _ v ↦ by simp [mul_comm]

private lemma freeAlgebra_oneMul (γ : Type) :
    SatisfiesEquation (FreeAlgebra commRingClass.{0} γ)
      ((1 : Language.ring.Term (Fin 1)) * Term.var 0) (Term.var 0) :=
  freeAlgebra_commRing_satisfiesEquation γ fun _ _ _ v ↦ by simp

private lemma freeAlgebra_leftDistrib (γ : Type) :
    SatisfiesEquation (FreeAlgebra commRingClass.{0} γ)
      ((Term.var 0 : Language.ring.Term (Fin 3)) * (Term.var 1 + Term.var 2))
      ((Term.var 0 : Language.ring.Term (Fin 3)) * Term.var 1 + Term.var 0 * Term.var 2) :=
  freeAlgebra_commRing_satisfiesEquation γ fun _ _ _ v ↦ by simp [left_distrib]

section FreeAlgebraRingOps

attribute [local instance] FirstOrder.Ring.addOfRingStructure FirstOrder.Ring.mulOfRingStructure
  FirstOrder.Ring.negOfRingStructure FirstOrder.Ring.zeroOfRingStructure
  FirstOrder.Ring.oneOfRingStructure FirstOrder.Ring.compatibleRingOfRingStructure

/-- Canonical `CommRing` structure on `FreeAlgebra commRingClass.{0} α` induced by its
`Language.ring` operations. -/
@[instance_reducible]
def freeAlgebraCommRing (α : Type) : CommRing (FreeAlgebra commRingClass.{0} α) :=
  CommRing.ofMinimalAxioms
    (fun a b c ↦ by simpa using freeAlgebra_addAssoc α ![a, b, c])
    (fun a ↦ by simpa using freeAlgebra_zeroAdd α ![a])
    (fun a ↦ by simpa using freeAlgebra_negAddCancel α ![a])
    (fun a b c ↦ by simpa using freeAlgebra_mulAssoc α ![a, b, c])
    (fun a b ↦ by simpa using freeAlgebra_mulComm α ![a, b])
    (fun a ↦ by simpa using freeAlgebra_oneMul α ![a])
    (fun a b c ↦ by simpa using freeAlgebra_leftDistrib α ![a, b, c])

end FreeAlgebraRingOps

/-- Local `CompatibleRing` instance equipping `MvPolynomial α ℤ` with its canonical
`Language.ring`-structure. -/
@[instance_reducible]
noncomputable local instance instCompatibleRingMvPolyWit (α : Type) :
    Ring.CompatibleRing (MvPolynomial α ℤ) :=
  Ring.compatibleRingOfRing (MvPolynomial α ℤ)

/-- Every integer multivariate polynomial ring `MvPolynomial α ℤ` belongs to `commRingClass.{0}`.
-/
theorem mvPolynomial_mem_commRingClass (α : Type) :
    Bundled.of (c := Language.ring.Structure) (MvPolynomial α ℤ) ∈ commRingClass.{0} :=
  mem_commRingClass_iff.mpr ⟨(inferInstance : CommRing (MvPolynomial α ℤ)), rfl⟩

/-- Canonical `Language.ring`-isomorphism identifying the free commutative ring
`FreeAlgebra commRingClass.{0} α` with the integer multivariate polynomial ring `MvPolynomial α ℤ`
for every variable type `α : Type`. -/
noncomputable def freeAlgebraCommRingEquivMvPolynomial (α : Type) :
    FreeAlgebra commRingClass.{0} α ≃[Language.ring] MvPolynomial α ℤ :=
  let _ : CommRing (FreeAlgebra commRingClass.{0} α) := freeAlgebraCommRing α
  let ψHom : MvPolynomial α ℤ →+* FreeAlgebra commRingClass.{0} α :=
    MvPolynomial.eval₂Hom (Int.castRingHom (FreeAlgebra commRingClass.{0} α))
      (FreeAlgebra.iot commRingClass.{0} α)
  let ψ : MvPolynomial α ℤ →[Language.ring] FreeAlgebra commRingClass.{0} α :=
    { toFun := ψHom
      map_fun' := fun {_} f x ↦ by
        cases f with
        | add =>
          rw [Ring.CompatibleRing.funMap_add, map_add]
          exact congrArg (Structure.funMap Ring.addFunc)
            (funext fun i ↦ by fin_cases i <;> rfl)
        | mul =>
          rw [Ring.CompatibleRing.funMap_mul, map_mul]
          exact congrArg (Structure.funMap Ring.mulFunc)
            (funext fun i ↦ by fin_cases i <;> rfl)
        | neg =>
          rw [Ring.CompatibleRing.funMap_neg, map_neg]
          exact congrArg (Structure.funMap Ring.negFunc)
            (funext fun i ↦ by fin_cases i; rfl)
        | zero =>
          rw [Ring.CompatibleRing.funMap_zero, map_zero]
          exact congrArg (Structure.funMap Ring.zeroFunc) (funext fun i ↦ Fin.elim0 i)
        | one =>
          rw [Ring.CompatibleRing.funMap_one, map_one]
          exact congrArg (Structure.funMap Ring.oneFunc) (funext fun i ↦ Fin.elim0 i)
      map_rel' := fun {_} r ↦ Empty.elim r }
  let φHom : FreeAlgebra commRingClass.{0} α →[Language.ring] MvPolynomial α ℤ :=
    FreeAlgebra.liftOfMem (mvPolynomial_mem_commRingClass α) MvPolynomial.X
  { toFun := φHom
    invFun := ψ
    left_inv := fun x ↦ by
      have hcomp : ψ.comp φHom = Hom.id Language.ring (FreeAlgebra commRingClass.{0} α) := by
        refine FreeAlgebra.hom_ext fun a ↦ ?_
        change ψHom (φHom (FreeAlgebra.iot commRingClass.{0} α a)) =
          FreeAlgebra.iot commRingClass.{0} α a
        rw [FreeAlgebra.liftOfMem_iot, MvPolynomial.eval₂Hom_X']
      exact DFunLike.congr_fun hcomp x
    right_inv := fun p ↦ by
      let φ : FreeAlgebra commRingClass.{0} α →+* MvPolynomial α ℤ :=
        { toFun := φHom
          map_one' := by
            have h := φHom.map_fun Ring.oneFunc ![]
            rwa [Ring.CompatibleRing.funMap_one] at h
          map_mul' := fun x y ↦ by
            have h := φHom.map_fun Ring.mulFunc ![x, y]
            rwa [Ring.CompatibleRing.funMap_mul] at h
          map_zero' := by
            have h := φHom.map_fun Ring.zeroFunc ![]
            rwa [Ring.CompatibleRing.funMap_zero] at h
          map_add' := fun x y ↦ by
            have h := φHom.map_fun Ring.addFunc ![x, y]
            rwa [Ring.CompatibleRing.funMap_add] at h }
      have hid : φ.comp ψHom = RingHom.id (MvPolynomial α ℤ) :=
        MvPolynomial.ringHom_ext
          (fun n ↦ by simp [φ, ψHom])
          (fun a ↦ by
            change φHom (ψHom (MvPolynomial.X a)) = MvPolynomial.X a
            simp [ψHom, φHom, FreeAlgebra.liftOfMem_iot])
      exact RingHom.congr_fun hid p
    map_fun' := fun {_} f x ↦ φHom.map_fun f x
    map_rel' := fun {_} r ↦ Empty.elim r }

/-- Definitional unfolding of the forward homomorphism of `freeAlgebraCommRingEquivMvPolynomial`.
-/
theorem freeAlgebraCommRingEquivMvPolynomial_toHom (α : Type) :
    (freeAlgebraCommRingEquivMvPolynomial α).toHom =
      FreeAlgebra.liftOfMem (mvPolynomial_mem_commRingClass α) MvPolynomial.X := by
  rfl

/-- Evaluation of `freeAlgebraCommRingEquivMvPolynomial α` on `FreeAlgebra.quotMk _ α t`. -/
@[simp] theorem freeAlgebraCommRingEquivMvPolynomial_quotMk (α : Type)
    (t : Language.ring.Term α) :
    freeAlgebraCommRingEquivMvPolynomial α (FreeAlgebra.quotMk commRingClass.{0} α t) =
      t.realize MvPolynomial.X := by
  rfl

/-- Evaluation of `freeAlgebraCommRingEquivMvPolynomial α` on generator `FreeAlgebra.iot _ α a`. -/
@[simp] theorem freeAlgebraCommRingEquivMvPolynomial_iot (α : Type) (a : α) :
    freeAlgebraCommRingEquivMvPolynomial α (FreeAlgebra.iot commRingClass.{0} α a) =
      MvPolynomial.X a := by
  rfl

/-- Inverse evaluation of `freeAlgebraCommRingEquivMvPolynomial α` on `MvPolynomial.X a`. -/
@[simp] theorem freeAlgebraCommRingEquivMvPolynomial_symm_X (α : Type) (a : α) :
    (freeAlgebraCommRingEquivMvPolynomial α).symm (MvPolynomial.X a) =
      FreeAlgebra.iot commRingClass.{0} α a := by
  let _ : CommRing (FreeAlgebra commRingClass.{0} α) := freeAlgebraCommRing α
  change MvPolynomial.eval₂Hom (Int.castRingHom (FreeAlgebra commRingClass.{0} α))
      (FreeAlgebra.iot commRingClass.{0} α) (MvPolynomial.X a) =
    FreeAlgebra.iot commRingClass.{0} α a
  exact MvPolynomial.eval₂Hom_X' _ _ _

/-- Every free commutative ring `FreeAlgebra commRingClass.{0} α` (`α : Type`, including `Empty`) is
finitely subdirectly irreducible over `Language.ring`. -/
theorem freeAlgebra_commRingClass_isFinitelySubdirectlyIrreducible (α : Type) :
    IsFinitelySubdirectlyIrreducible Language.ring (FreeAlgebra commRingClass.{0} α) :=
  (equiv_isFinitelySubdirectlyIrreducible_iff (freeAlgebraCommRingEquivMvPolynomial α)).mpr
    (isFinitelySubdirectlyIrreducible_iff_paperLib.mpr
      (PaperLib.FirstOrder.Language.isFinitelySubdirectlyIrreducible_of_isDomain
        (MvPolynomial α ℤ)))

/-- `ULift ℤ` satisfies no nontrivial finitary identity within `commRingClass.{0}`:
`finEquationalTheory {uliftIntBundled.{0}} = finEquationalTheory commRingClass.{0}`. -/
theorem uliftInt_finEquationalTheory_eq_commRingClass :
    finEquationalTheory ({uliftIntBundled.{0}} : Set (Bundled.{0} Language.ring.Structure)) =
      finEquationalTheory commRingClass.{0} := by
  refine Set.Subset.antisymm ?_
    (finEquationalTheory_anti (Set.singleton_subset_iff.mpr uliftIntBundled_mem_commRingClass))
  rintro ⟨n, t₁, t₂⟩ hZ B hB
  rw [mem_finEquationalTheory_iff] at hZ
  let _ : Ring.CompatibleRing ℤ := Ring.compatibleRingOfRing ℤ
  let _ : Ring.CompatibleRing (ULift.{0} ℤ) := Ring.compatibleRingOfRing (ULift.{0} ℤ)
  let iso : ULift.{0} ℤ ≃[Language.ring] ℤ :=
    FirstOrder.Ring.languageEquivEquivRingEquiv.symm ULift.ringEquiv
  have hZ₀ : SatisfiesEquation uliftIntBundled.{0} t₁ t₂ := hZ uliftIntBundled.{0} rfl
  rw [uliftIntBundled_def] at hZ₀
  have hZsat : SatisfiesEquation ℤ t₁ t₂ := iso.satisfiesEquation_iff.mp hZ₀
  let _ := instCompatibleRingMvPolyWit (Fin n)
  have hpoly : (t₁.realize (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℤ)) =
      t₂.realize MvPolynomial.X := by
    refine MvPolynomial.funext fun w ↦ ?_
    have h₁ : MvPolynomial.eval w (t₁.realize MvPolynomial.X) = t₁.realize w := by
      rw [ringHom_realize_term (MvPolynomial.eval w)]
      congr 1
      ext i
      simp
    have h₂ : MvPolynomial.eval w (t₂.realize MvPolynomial.X) = t₂.realize w := by
      rw [ringHom_realize_term (MvPolynomial.eval w)]
      congr 1
      ext i
      simp
    rw [h₁, h₂, satisfiesEquation_iff.mp hZsat w]
  obtain ⟨instB, hstr⟩ := mem_commRingClass_iff.mp hB
  let _ : CommRing B := instB
  let _ : Ring.CompatibleRing B := FirstOrder.Ring.compatibleRingOfRing B
  refine @Eq.subst (Language.ring.Structure B)
    (fun s ↦ @SatisfiesEquation Language.ring B s _ t₁ t₂) _ B.str hstr fun v ↦ ?_
  let ev : MvPolynomial (Fin n) ℤ →+* B := MvPolynomial.eval₂Hom (Int.castRingHom B) v
  have h₁ : ev (t₁.realize MvPolynomial.X) = t₁.realize v := by
    rw [ringHom_realize_term]
    congr 1
    ext i
    simp [ev]
  have h₂ : ev (t₂.realize MvPolynomial.X) = t₂.realize v := by
    rw [ringHom_realize_term]
    congr 1
    ext i
    simp [ev]
  rw [← h₁, ← h₂, hpoly]

/-- **Positive witness for equational completeness via ultrapowers**: since every free commutative
ring is finitely subdirectly irreducible and `ULift ℤ` satisfies no nontrivial identity in
`commRingClass.{0}`, every free commutative ring `FreeAlgebra commRingClass.{0} α` (`α : Type`)
embeds into an ultrapower of `ULift ℤ`. -/
theorem exists_ultrapower_embedding_freeAlgebra_commRingClass_uliftInt :
    ∀ α : Type, ∃ (ι : Type) (U : Ultrafilter ι),
      Nonempty (FreeAlgebra commRingClass.{0} α ↪[Language.ring]
        (U : Filter ι).Product (fun _ ↦ (uliftIntBundled.{0} : Type))) :=
  (finEquationalTheory_eq_iff_freeAlgebra_embed_ultrapower commRingClass.{0}
    uliftIntBundled.{0} uliftIntBundled_mem_commRingClass
    freeAlgebra_commRingClass_isFinitelySubdirectlyIrreducible).mp
    uliftInt_finEquationalTheory_eq_commRingClass

/-- Bundled `Language.ring`-structure on `ZMod 2`. -/
def zmod2Bundled : Bundled.{0} Language.ring.Structure :=
  ⟨ZMod 2, (Ring.compatibleRingOfRing (ZMod 2)).toStructure⟩

/-- Definitional unfolding of `zmod2Bundled`. -/
theorem zmod2Bundled_def :
    zmod2Bundled = ⟨ZMod 2, (Ring.compatibleRingOfRing (ZMod 2)).toStructure⟩ := by
  rfl

/-- **Negative witness for equational completeness via ultrapowers**: `ZMod 2 ∈ commRingClass.{0}`
satisfies the nontrivial identity `x * x ≈ x`, so `FreeAlgebra commRingClass.{0} ℕ` cannot embed
into any ultrapower of `ZMod 2`. -/
theorem not_exists_ultrapower_embedding_freeAlgebra_commRingClass_zmod2 :
    zmod2Bundled ∈ commRingClass.{0} ∧
      ¬ ∃ (ι : Type) (U : Ultrafilter ι),
        Nonempty (FreeAlgebra commRingClass.{0} ℕ ↪[Language.ring]
          (U : Filter ι).Product (fun _ ↦ (zmod2Bundled : Type))) := by
  have hzmem : zmod2Bundled ∈ commRingClass.{0} :=
    mem_commRingClass_iff.mpr ⟨(inferInstance : CommRing (ZMod 2)), rfl⟩
  refine ⟨hzmem, fun ⟨ι, U, ⟨e⟩⟩ ↦ ?_⟩
  have hId := finEquationalTheory_eq_of_freeAlgebra_embed_ultrapower commRingClass.{0} zmod2Bundled
    hzmem (Function.Embedding.refl ℕ) U e
  let idemp : Language.ring.FinEquation := ⟨1, Term.var 0 * Term.var 0, Term.var 0⟩
  have hidemp_z2 :
      idemp ∈ finEquationalTheory ({zmod2Bundled} : Set (Bundled.{0} Language.ring.Structure)) := by
    rw [mem_finEquationalTheory_iff]
    rintro _ rfl v
    let _ := Ring.compatibleRingOfRing (ZMod 2)
    have hdec : ∀ x : ZMod 2, x * x = x := by decide
    dsimp only [idemp]
    simp only [Term.realize_var]
    exact hdec (v 0)
  rw [hId, mem_finEquationalTheory_iff] at hidemp_z2
  have h2 : (ULift.up (2 : ℤ) * ULift.up (2 : ℤ)) = ULift.up (2 : ℤ) :=
    hidemp_z2 uliftIntBundled.{0} uliftIntBundled_mem_commRingClass (fun _ ↦ ULift.up 2)
  have hZ : (4 : ℤ) = 2 := congrArg ULift.down h2
  omega

end Papers.arxiv_2211_06633
