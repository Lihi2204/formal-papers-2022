module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vutha Vichhea Chea, Luc Vinet, Meri Zaimi,
   Alexei Zhedanov, "An algebraic treatment of the Pastro polynomials on the real line",
   arXiv:2210.15260v1, https://arxiv.org/abs/2210.15260, DOI: https://doi.org/10.1090/proc/16458.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2210_15260.OperatorCommutators

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Askey–Wilson, Pastro, and $q$-Hahn Algebras

Formalizes Section 6 of V. V. Chea, L. Vinet,
M. Zaimi, and A. Zhedanov, *An algebraic treatment of the Pastro polynomials on the real line*
(`main.tex`, `arXiv:2210.15260v1`) under standard Lean axioms.

## Main declarations

* **Askey–Wilson algebra**: `AskeyWilsonAlgebra`, `awGen`, `awX`, `awY`, `awZ`, `aw_rel_xy`,
  `aw_rel_yz`, `aw_rel_zx`, `liftAskeyWilson`, `askeyWilson_algHom_ext`, `askeyWilson_induction`,
  `mem_center_askeyWilson_iff`.
* **Pastro algebra & central Casimir**: `PastroAlgebra`, `pastroGen`, `pastroX`, `pastroY`,
  `pastroZ`, `pastro_rel_xy`, `pastro_rel_yz`, `pastro_rel_zx`, `liftPastro`, `pastro_algHom_ext`,
  `pastro_induction`, `mem_center_pastro_iff`, `pastroToAskeyWilson`, `askeyWilsonToPastro`,
  `pastroAskeyWilsonAlgEquiv`, `pastroAlpha₁`, `pastroAlpha₂`, `pastroAlpha₁_def`,
  `pastroAlpha₂_def`, `pastroCasimir`, `pastroCasimir_mem_center`.
* **$q$-Hahn algebra & pencil embedding**: `QHahnAlgebra`, `qHahnGen`, `qHahnA`, `qHahnB`, `qHahnC`,
  `qHahn_rel_ab`, `qHahn_rel_bc`, `qHahn_rel_ca`, `liftQHahn`, `qHahn_algHom_ext`, `qHahnPencilL`,
  `qHahnPencilM`, `qHahnPencil_rel_LZ`, `qHahnPencil_rel_ZM`, `qHahnPencil_rel_ML`,
  `qHahnToPastroAlgHom`.
* **Concrete $q$-difference operator realization on `LaurentPolynomial K`**:
  `pastroOperatorRealization`, `pastroOperatorCasimir`, `commute_pastroOperatorCasimir`.

## Source correspondence

* `main.tex` (`\label{sect Pastro alg}`,
  under standard Lean axioms):
  - `\label{rel Pastro 1}`–`\label{rel Pastro 3}`: `PastroAlgebra`, `pastro_rel_xy`,
    `pastro_rel_yz`, `pastro_rel_zx`, `pastroAlpha₁`, `pastroAlpha₂`, `pastroOperatorRealization`.
  - `\label{casimir}`: `pastroCasimir`, `commute_pastroCasimir_X`, `commute_pastroCasimir_Y`,
    `commute_pastroCasimir_Z`, `pastroCasimir_mem_center`, `pastroOperatorCasimir`.
  - `\label{rel AW 1}`–`\label{rel AW 3}`: `AskeyWilsonAlgebra`, `aw_rel_xy`, `aw_rel_yz`,
    `aw_rel_zx`, `pastroToAskeyWilson`, `askeyWilsonToPastro`, `pastroAskeyWilsonAlgEquiv`.
  - `\label{com rel AB}`–`\label{com rel CA}`, `\label{com rel LZ}`–`\label{com rel ML}`:
    `QHahnAlgebra`, `qHahnPencilL`, `qHahnPencilM`, `qHahnPencil_rel_LZ`, `qHahnPencil_rel_ZM`,
    `qHahnPencil_rel_ML`, `qHahnToPastroAlgHom`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_15260

open FreeAlgebra (ι)

private theorem ringQuot_fin3_induction {R : Type*} [CommRing R]
    {rel : FreeAlgebra R (Fin 3) → FreeAlgebra R (Fin 3) → Prop}
    {P : RingQuot rel → Prop} (h_scalar : ∀ r : R, P (algebraMap R _ r))
    (h_gen : ∀ i : Fin 3, P (RingQuot.mkAlgHom R rel (ι R i)))
    (h_add : ∀ a b, P a → P b → P (a + b)) (h_mul : ∀ a b, P a → P b → P (a * b))
    (y : RingQuot rel) : P y := by
  rcases RingQuot.mkAlgHom_surjective R rel y with ⟨w, rfl⟩
  induction w using FreeAlgebra.induction with
  | grade0 r => simpa only [AlgHom.commutes] using h_scalar r
  | grade1 i => exact h_gen i
  | mul a b ha hb => simpa only [map_mul] using h_mul _ _ ha hb
  | add a b ha hb => simpa only [map_add] using h_add _ _ ha hb

private theorem mem_center_ringQuot_fin3_iff {R : Type*} [CommRing R]
    {rel : FreeAlgebra R (Fin 3) → FreeAlgebra R (Fin 3) → Prop} (z : RingQuot rel) :
    z ∈ Subalgebra.center R (RingQuot rel) ↔
      ∀ i : Fin 3, Commute z (RingQuot.mkAlgHom R rel (ι R i)) := by
  rw [Subalgebra.mem_center_iff]
  refine ⟨fun h i ↦ (h _).symm, fun h y ↦ ?_⟩
  induction y using ringQuot_fin3_induction (rel := rel) with
  | h_scalar r => exact _root_.Algebra.commutes r z
  | h_gen i => exact (h i).symm.eq
  | h_add a b ha hb => rw [mul_add, add_mul, ha, hb]
  | h_mul a b ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

/-! ### 1. The $\mathbb{Z}_3$-symmetric Askey–Wilson algebra -/

section AskeyWilson
variable (R : Type*) [CommRing R] (q α₁ α₂ β₁ β₂ δ₁ δ₂ : R)

/-- Defining relations of the $\mathbb{Z}_3$-symmetric Askey–Wilson algebra on `Fin 3`. -/
inductive AskeyWilsonRel : FreeAlgebra R (Fin 3) → FreeAlgebra R (Fin 3) → Prop
  | rel_xy : AskeyWilsonRel (q • (ι R 0 * ι R 1) - ι R 1 * ι R 0) (β₁ • ι R 2 + algebraMap R _ β₂)
  | rel_yz : AskeyWilsonRel (q • (ι R 1 * ι R 2) - ι R 2 * ι R 1) (α₁ • ι R 0 + algebraMap R _ α₂)
  | rel_zx : AskeyWilsonRel (q • (ι R 2 * ι R 0) - ι R 0 * ι R 2) (δ₁ • ι R 1 + algebraMap R _ δ₂)

/-- The $\mathbb{Z}_3$-symmetric Askey–Wilson algebra over a commutative ring `R`. -/
def AskeyWilsonAlgebra : Type _ := RingQuot (AskeyWilsonRel R q α₁ α₂ β₁ β₂ δ₁ δ₂)
/-- Ring instance on `AskeyWilsonAlgebra`. -/
instance instRingAskeyWilson : Ring (AskeyWilsonAlgebra R q α₁ α₂ β₁ β₂ δ₁ δ₂) :=
  inferInstanceAs (Ring (RingQuot (AskeyWilsonRel R q α₁ α₂ β₁ β₂ δ₁ δ₂)))
/-- `R`-algebra instance on `AskeyWilsonAlgebra`. -/
instance instAlgebraAskeyWilson : _root_.Algebra R (AskeyWilsonAlgebra R q α₁ α₂ β₁ β₂ δ₁ δ₂) :=
  inferInstanceAs (_root_.Algebra R (RingQuot (AskeyWilsonRel R q α₁ α₂ β₁ β₂ δ₁ δ₂)))
/-- `Inhabited` instance on `AskeyWilsonAlgebra`. -/
instance instInhabitedAskeyWilson : Inhabited (AskeyWilsonAlgebra R q α₁ α₂ β₁ β₂ δ₁ δ₂) :=
  inferInstanceAs (Inhabited (RingQuot (AskeyWilsonRel R q α₁ α₂ β₁ β₂ δ₁ δ₂)))
/-- Canonical quotient homomorphism `FreeAlgebra R (Fin 3) →ₐ[R] AskeyWilsonAlgebra`. -/
def awMkAlgHom : FreeAlgebra R (Fin 3) →ₐ[R] AskeyWilsonAlgebra R q α₁ α₂ β₁ β₂ δ₁ δ₂ :=
  RingQuot.mkAlgHom R (AskeyWilsonRel R q α₁ α₂ β₁ β₂ δ₁ δ₂)

variable {R q α₁ α₂ β₁ β₂ δ₁ δ₂}

/-- Canonical generators `awGen 0`, `awGen 1`, `awGen 2` of `AskeyWilsonAlgebra`. -/
def awGen (i : Fin 3) : AskeyWilsonAlgebra R q α₁ α₂ β₁ β₂ δ₁ δ₂ :=
  awMkAlgHom R q α₁ α₂ β₁ β₂ δ₁ δ₂ (ι R i)
/-- First Askey–Wilson generator `X = awGen 0`. -/
def awX : AskeyWilsonAlgebra R q α₁ α₂ β₁ β₂ δ₁ δ₂ := awGen 0
/-- Second Askey–Wilson generator `Y = awGen 1`. -/
def awY : AskeyWilsonAlgebra R q α₁ α₂ β₁ β₂ δ₁ δ₂ := awGen 1
/-- Third Askey–Wilson generator `Z = awGen 2`. -/
def awZ : AskeyWilsonAlgebra R q α₁ α₂ β₁ β₂ δ₁ δ₂ := awGen 2
theorem awGen_def (i : Fin 3) : (awGen i : AskeyWilsonAlgebra R q α₁ α₂ β₁ β₂ δ₁ δ₂) =
    awMkAlgHom R q α₁ α₂ β₁ β₂ δ₁ δ₂ (ι R i) := rfl
theorem awX_def : (awX : AskeyWilsonAlgebra R q α₁ α₂ β₁ β₂ δ₁ δ₂) = awGen 0 := rfl
theorem awY_def : (awY : AskeyWilsonAlgebra R q α₁ α₂ β₁ β₂ δ₁ δ₂) = awGen 1 := rfl
theorem awZ_def : (awZ : AskeyWilsonAlgebra R q α₁ α₂ β₁ β₂ δ₁ δ₂) = awGen 2 := rfl

private theorem awMkAlgHom_rel {a b : FreeAlgebra R (Fin 3)}
    (h : AskeyWilsonRel R q α₁ α₂ β₁ β₂ δ₁ δ₂ a b) :
    awMkAlgHom R q α₁ α₂ β₁ β₂ δ₁ δ₂ a = awMkAlgHom R q α₁ α₂ β₁ β₂ δ₁ δ₂ b :=
  RingQuot.mkAlgHom_rel R h

/-- First Askey–Wilson relation: `q • (awX * awY) - awY * awX = β₁ • awZ + algebraMap R _ β₂`. -/
theorem aw_rel_xy : q • ((awX : AskeyWilsonAlgebra R q α₁ α₂ β₁ β₂ δ₁ δ₂) * awY) - awY * awX =
    β₁ • awZ + algebraMap R _ β₂ := by
  simpa only [awX_def, awY_def, awZ_def, awGen_def, map_sub, map_add, map_mul, map_smul,
    AlgHom.commutes] using awMkAlgHom_rel .rel_xy
/-- Second Askey–Wilson relation: `q • (awY * awZ) - awZ * awY = α₁ • awX + algebraMap R _ α₂`. -/
theorem aw_rel_yz : q • ((awY : AskeyWilsonAlgebra R q α₁ α₂ β₁ β₂ δ₁ δ₂) * awZ) - awZ * awY =
    α₁ • awX + algebraMap R _ α₂ := by
  simpa only [awX_def, awY_def, awZ_def, awGen_def, map_sub, map_add, map_mul, map_smul,
    AlgHom.commutes] using awMkAlgHom_rel .rel_yz
/-- Third Askey–Wilson relation: `q • (awZ * awX) - awX * awZ = δ₁ • awY + algebraMap R _ δ₂`. -/
theorem aw_rel_zx : q • ((awZ : AskeyWilsonAlgebra R q α₁ α₂ β₁ β₂ δ₁ δ₂) * awX) - awX * awZ =
    δ₁ • awY + algebraMap R _ δ₂ := by
  simpa only [awX_def, awY_def, awZ_def, awGen_def, map_sub, map_add, map_mul, map_smul,
    AlgHom.commutes] using awMkAlgHom_rel .rel_zx

variable {A : Type*} [Ring A] [_root_.Algebra R A]

/-- Universal property lifting a triple `(x, y, z)` satisfying the Askey–Wilson relations. -/
def liftAskeyWilson (x y z : A)
    (h₁ : q • (x * y) - y * x = β₁ • z + algebraMap R A β₂)
    (h₂ : q • (y * z) - z * y = α₁ • x + algebraMap R A α₂)
    (h₃ : q • (z * x) - x * z = δ₁ • y + algebraMap R A δ₂) :
    AskeyWilsonAlgebra R q α₁ α₂ β₁ β₂ δ₁ δ₂ →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R ![x, y, z], by
    rintro _ _ (_ | _ | _) <;>
      simp only [map_sub, map_add, map_mul, map_smul, AlgHom.commutes, FreeAlgebra.lift_ι_apply]
    exacts [h₁, h₂, h₃]⟩

section LiftSimp
variable {x y z : A} {h₁ : q • (x * y) - y * x = β₁ • z + algebraMap R A β₂}
  {h₂ : q • (y * z) - z * y = α₁ • x + algebraMap R A α₂}
  {h₃ : q • (z * x) - x * z = δ₁ • y + algebraMap R A δ₂}
@[simp] theorem liftAskeyWilson_awGen (i : Fin 3) :
    liftAskeyWilson x y z h₁ h₂ h₃ (awGen i) = ![x, y, z] i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
@[simp] theorem liftAskeyWilson_awX :
    liftAskeyWilson x y z h₁ h₂ h₃ awX = x := liftAskeyWilson_awGen 0
@[simp] theorem liftAskeyWilson_awY :
    liftAskeyWilson x y z h₁ h₂ h₃ awY = y := liftAskeyWilson_awGen 1
@[simp] theorem liftAskeyWilson_awZ :
    liftAskeyWilson x y z h₁ h₂ h₃ awZ = z := liftAskeyWilson_awGen 2
end LiftSimp

/-- Two `R`-algebra homomorphisms out of `AskeyWilsonAlgebra` agreeing on `awGen` are equal. -/
@[ext] theorem askeyWilson_algHom_ext
    {f g : AskeyWilsonAlgebra R q α₁ α₂ β₁ β₂ δ₁ δ₂ →ₐ[R] A}
    (h : ∀ i : Fin 3, f (awGen i) = g (awGen i)) : f = g :=
  RingQuot.ringQuot_ext' R f g (FreeAlgebra.hom_ext (funext h))
/-- Structural induction principle for `AskeyWilsonAlgebra`. -/
theorem askeyWilson_induction {P : AskeyWilsonAlgebra R q α₁ α₂ β₁ β₂ δ₁ δ₂ → Prop}
    (h_scalar : ∀ r : R, P (algebraMap R _ r)) (h_gen : ∀ i : Fin 3, P (awGen i))
    (h_add : ∀ a b, P a → P b → P (a + b)) (h_mul : ∀ a b, P a → P b → P (a * b))
    (y : AskeyWilsonAlgebra R q α₁ α₂ β₁ β₂ δ₁ δ₂) : P y :=
  ringQuot_fin3_induction h_scalar h_gen h_add h_mul y
/-- Element of `AskeyWilsonAlgebra` is central iff it commutes with every `awGen i`. -/
theorem mem_center_askeyWilson_iff (z : AskeyWilsonAlgebra R q α₁ α₂ β₁ β₂ δ₁ δ₂) :
    z ∈ Subalgebra.center R (AskeyWilsonAlgebra R q α₁ α₂ β₁ β₂ δ₁ δ₂) ↔
      ∀ i : Fin 3, Commute z (awGen i) :=
  mem_center_ringQuot_fin3_iff z
end AskeyWilson

/-! ### 2. The Pastro algebra and its specialization -/

section Pastro
variable (R : Type*) [CommRing R] (q α₁ α₂ : R)

/-- Defining relations of the Pastro algebra on `Fin 3`. -/
inductive PastroRel : FreeAlgebra R (Fin 3) → FreeAlgebra R (Fin 3) → Prop
  | rel_xy : PastroRel (q • (ι R 0 * ι R 1) - ι R 1 * ι R 0) 1
  | rel_yz : PastroRel (q • (ι R 1 * ι R 2) - ι R 2 * ι R 1) (α₁ • ι R 0 + algebraMap R _ α₂)
  | rel_zx : PastroRel (q • (ι R 2 * ι R 0) - ι R 0 * ι R 2) 1

/-- The Pastro algebra over a commutative ring `R`. -/
def PastroAlgebra : Type _ := RingQuot (PastroRel R q α₁ α₂)
/-- Ring instance on `PastroAlgebra`. -/
instance instRingPastro : Ring (PastroAlgebra R q α₁ α₂) := inferInstanceAs (Ring (RingQuot _))
/-- `R`-algebra instance on `PastroAlgebra`. -/
instance instAlgebraPastro : _root_.Algebra R (PastroAlgebra R q α₁ α₂) :=
  inferInstanceAs (_root_.Algebra R (RingQuot (PastroRel R q α₁ α₂)))
/-- `Inhabited` instance on `PastroAlgebra`. -/
instance instInhabitedPastro : Inhabited (PastroAlgebra R q α₁ α₂) :=
  inferInstanceAs (Inhabited (RingQuot (PastroRel R q α₁ α₂)))
/-- Canonical `Subalgebra.center R`-algebra structure on `PastroAlgebra R q α₁ α₂`. -/
instance instAlgebraCenterPastro :
    _root_.Algebra (Subalgebra.center R (PastroAlgebra R q α₁ α₂)) (PastroAlgebra R q α₁ α₂) where
  algebraMap := (Subalgebra.center R (PastroAlgebra R q α₁ α₂)).val.toRingHom
  commutes' c x := (Subalgebra.mem_center_iff.1 c.2 x).symm
  smul_def' _ _ := rfl
@[simp] theorem algebraMap_center_pastro_apply
    (c : Subalgebra.center R (PastroAlgebra R q α₁ α₂)) :
    algebraMap (Subalgebra.center R (PastroAlgebra R q α₁ α₂)) (PastroAlgebra R q α₁ α₂) c =
      (c : PastroAlgebra R q α₁ α₂) := rfl
/-- Canonical quotient homomorphism `FreeAlgebra R (Fin 3) →ₐ[R] PastroAlgebra`. -/
def pastroMkAlgHom : FreeAlgebra R (Fin 3) →ₐ[R] PastroAlgebra R q α₁ α₂ :=
  RingQuot.mkAlgHom R (PastroRel R q α₁ α₂)

variable {R q α₁ α₂}

/-- Canonical generators `pastroGen 0`, `pastroGen 1`, `pastroGen 2` of `PastroAlgebra`. -/
def pastroGen (i : Fin 3) : PastroAlgebra R q α₁ α₂ := pastroMkAlgHom R q α₁ α₂ (ι R i)
/-- First Pastro generator `X = pastroGen 0`. -/
def pastroX : PastroAlgebra R q α₁ α₂ := pastroGen 0
/-- Second Pastro generator `Y = pastroGen 1`. -/
def pastroY : PastroAlgebra R q α₁ α₂ := pastroGen 1
/-- Third Pastro generator `Z = pastroGen 2`. -/
def pastroZ : PastroAlgebra R q α₁ α₂ := pastroGen 2
theorem pastroGen_def (i : Fin 3) :
    (pastroGen i : PastroAlgebra R q α₁ α₂) = pastroMkAlgHom R q α₁ α₂ (ι R i) := rfl
theorem pastroX_def : (pastroX : PastroAlgebra R q α₁ α₂) = pastroGen 0 := rfl
theorem pastroY_def : (pastroY : PastroAlgebra R q α₁ α₂) = pastroGen 1 := rfl
theorem pastroZ_def : (pastroZ : PastroAlgebra R q α₁ α₂) = pastroGen 2 := rfl

private theorem pastroMkAlgHom_rel {a b : FreeAlgebra R (Fin 3)} (h : PastroRel R q α₁ α₂ a b) :
    pastroMkAlgHom R q α₁ α₂ a = pastroMkAlgHom R q α₁ α₂ b := RingQuot.mkAlgHom_rel R h

/-- First Pastro relation: `q • (pastroX * pastroY) - pastroY * pastroX = 1`. -/
theorem pastro_rel_xy :
    q • ((pastroX : PastroAlgebra R q α₁ α₂) * pastroY) - pastroY * pastroX = 1 := by
  simpa only [pastroX_def, pastroY_def, pastroGen_def, map_sub, map_mul, map_smul, map_one] using
    pastroMkAlgHom_rel .rel_xy
/-- Second Pastro relation for `pastroY` and `pastroZ`. -/
theorem pastro_rel_yz : q • ((pastroY : PastroAlgebra R q α₁ α₂) * pastroZ) - pastroZ * pastroY =
    α₁ • pastroX + algebraMap R _ α₂ := by
  simpa only [pastroX_def, pastroY_def, pastroZ_def, pastroGen_def, map_sub, map_add, map_mul,
    map_smul, AlgHom.commutes] using pastroMkAlgHom_rel .rel_yz
/-- Third Pastro relation: `q • (pastroZ * pastroX) - pastroX * pastroZ = 1`. -/
theorem pastro_rel_zx :
    q • ((pastroZ : PastroAlgebra R q α₁ α₂) * pastroX) - pastroX * pastroZ = 1 := by
  simpa only [pastroX_def, pastroZ_def, pastroGen_def, map_sub, map_mul, map_smul, map_one] using
    pastroMkAlgHom_rel .rel_zx

variable {A : Type*} [Ring A] [_root_.Algebra R A]

/-- Universal property lifting a triple `(x, y, z)` satisfying the Pastro relations. -/
def liftPastro (x y z : A) (h₁ : q • (x * y) - y * x = 1)
    (h₂ : q • (y * z) - z * y = α₁ • x + algebraMap R A α₂) (h₃ : q • (z * x) - x * z = 1) :
    PastroAlgebra R q α₁ α₂ →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R ![x, y, z], by
    rintro _ _ (_ | _ | _) <;> simp only [map_sub, map_add, map_mul, map_smul, AlgHom.commutes,
      map_one, FreeAlgebra.lift_ι_apply]
    exacts [h₁, h₂, h₃]⟩

section LiftSimp
variable {x y z : A} {h₁ : q • (x * y) - y * x = 1}
  {h₂ : q • (y * z) - z * y = α₁ • x + algebraMap R A α₂} {h₃ : q • (z * x) - x * z = 1}
@[simp] theorem liftPastro_pastroGen (i : Fin 3) :
    liftPastro x y z h₁ h₂ h₃ (pastroGen i) = ![x, y, z] i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
@[simp] theorem liftPastro_pastroX : liftPastro x y z h₁ h₂ h₃ pastroX = x := liftPastro_pastroGen 0
@[simp] theorem liftPastro_pastroY : liftPastro x y z h₁ h₂ h₃ pastroY = y := liftPastro_pastroGen 1
@[simp] theorem liftPastro_pastroZ : liftPastro x y z h₁ h₂ h₃ pastroZ = z := liftPastro_pastroGen 2
end LiftSimp

/-- Two `R`-algebra homomorphisms out of `PastroAlgebra` agreeing on `pastroGen` are equal. -/
@[ext] theorem pastro_algHom_ext {f g : PastroAlgebra R q α₁ α₂ →ₐ[R] A}
    (h : ∀ i : Fin 3, f (pastroGen i) = g (pastroGen i)) : f = g :=
  RingQuot.ringQuot_ext' R f g (FreeAlgebra.hom_ext (funext h))
/-- Structural induction principle for `PastroAlgebra`. -/
theorem pastro_induction {P : PastroAlgebra R q α₁ α₂ → Prop}
    (h_scalar : ∀ r : R, P (algebraMap R _ r)) (h_gen : ∀ i : Fin 3, P (pastroGen i))
    (h_add : ∀ a b, P a → P b → P (a + b)) (h_mul : ∀ a b, P a → P b → P (a * b))
    (y : PastroAlgebra R q α₁ α₂) : P y :=
  ringQuot_fin3_induction h_scalar h_gen h_add h_mul y
/-- Element of `PastroAlgebra` is central iff it commutes with every `pastroGen i`. -/
theorem mem_center_pastro_iff (z : PastroAlgebra R q α₁ α₂) :
    z ∈ Subalgebra.center R (PastroAlgebra R q α₁ α₂) ↔ ∀ i : Fin 3, Commute z (pastroGen i) :=
  mem_center_ringQuot_fin3_iff z

/-- Canonical specialization `PastroAlgebra →ₐ[R] AskeyWilsonAlgebra R q α₁ α₂ 0 1 0 1`. -/
def pastroToAskeyWilson : PastroAlgebra R q α₁ α₂ →ₐ[R] AskeyWilsonAlgebra R q α₁ α₂ 0 1 0 1 :=
  liftPastro awX awY awZ
    (by
      simpa only [zero_smul, zero_add, map_one] using
        (aw_rel_xy (R := R) (q := q) (α₁ := α₁) (α₂ := α₂) (β₁ := 0) (β₂ := 1)
          (δ₁ := 0) (δ₂ := 1)))
    (aw_rel_yz (R := R) (q := q) (α₁ := α₁) (α₂ := α₂) (β₁ := 0) (β₂ := 1)
      (δ₁ := 0) (δ₂ := 1))
    (by
      simpa only [zero_smul, zero_add, map_one] using
        (aw_rel_zx (R := R) (q := q) (α₁ := α₁) (α₂ := α₂) (β₁ := 0) (β₂ := 1)
          (δ₁ := 0) (δ₂ := 1)))
@[simp] theorem pastroToAskeyWilson_pastroX :
    pastroToAskeyWilson (R := R) (q := q) (α₁ := α₁) (α₂ := α₂) pastroX = awX :=
  liftPastro_pastroX
@[simp] theorem pastroToAskeyWilson_pastroY :
    pastroToAskeyWilson (R := R) (q := q) (α₁ := α₁) (α₂ := α₂) pastroY = awY :=
  liftPastro_pastroY
@[simp] theorem pastroToAskeyWilson_pastroZ :
    pastroToAskeyWilson (R := R) (q := q) (α₁ := α₁) (α₂ := α₂) pastroZ = awZ :=
  liftPastro_pastroZ

/-- Inverse specialization homomorphism
`AskeyWilsonAlgebra R q α₁ α₂ 0 1 0 1 →ₐ[R] PastroAlgebra R q α₁ α₂`. -/
def askeyWilsonToPastro : AskeyWilsonAlgebra R q α₁ α₂ 0 1 0 1 →ₐ[R] PastroAlgebra R q α₁ α₂ :=
  liftAskeyWilson pastroX pastroY pastroZ
    (by
      simpa only [zero_smul, zero_add, map_one] using
        (pastro_rel_xy (R := R) (q := q) (α₁ := α₁) (α₂ := α₂)))
    (pastro_rel_yz (R := R) (q := q) (α₁ := α₁) (α₂ := α₂))
    (by
      simpa only [zero_smul, zero_add, map_one] using
        (pastro_rel_zx (R := R) (q := q) (α₁ := α₁) (α₂ := α₂)))
@[simp] theorem askeyWilsonToPastro_awX :
    askeyWilsonToPastro (R := R) (q := q) (α₁ := α₁) (α₂ := α₂) awX = pastroX :=
  liftAskeyWilson_awX
@[simp] theorem askeyWilsonToPastro_awY :
    askeyWilsonToPastro (R := R) (q := q) (α₁ := α₁) (α₂ := α₂) awY = pastroY :=
  liftAskeyWilson_awY
@[simp] theorem askeyWilsonToPastro_awZ :
    askeyWilsonToPastro (R := R) (q := q) (α₁ := α₁) (α₂ := α₂) awZ = pastroZ :=
  liftAskeyWilson_awZ

/-- Canonical `R`-algebra isomorphism identifying `PastroAlgebra R q α₁ α₂` with the specialized
Askey–Wilson algebra `AskeyWilsonAlgebra R q α₁ α₂ 0 1 0 1`. -/
def pastroAskeyWilsonAlgEquiv :
    PastroAlgebra R q α₁ α₂ ≃ₐ[R] AskeyWilsonAlgebra R q α₁ α₂ 0 1 0 1 :=
  AlgEquiv.ofAlgHom pastroToAskeyWilson askeyWilsonToPastro
    (askeyWilson_algHom_ext fun i ↦ by
      fin_cases i
      · exact (congrArg pastroToAskeyWilson askeyWilsonToPastro_awX).trans
          pastroToAskeyWilson_pastroX
      · exact (congrArg pastroToAskeyWilson askeyWilsonToPastro_awY).trans
          pastroToAskeyWilson_pastroY
      · exact (congrArg pastroToAskeyWilson askeyWilsonToPastro_awZ).trans
          pastroToAskeyWilson_pastroZ)
    (pastro_algHom_ext fun i ↦ by
      fin_cases i
      · exact (congrArg askeyWilsonToPastro pastroToAskeyWilson_pastroX).trans
          askeyWilsonToPastro_awX
      · exact (congrArg askeyWilsonToPastro pastroToAskeyWilson_pastroY).trans
          askeyWilsonToPastro_awY
      · exact (congrArg askeyWilsonToPastro pastroToAskeyWilson_pastroZ).trans
          askeyWilsonToPastro_awZ)
@[simp] theorem pastroAskeyWilsonAlgEquiv_pastroX :
    pastroAskeyWilsonAlgEquiv (R := R) (q := q) (α₁ := α₁) (α₂ := α₂) pastroX = awX :=
  pastroToAskeyWilson_pastroX
@[simp] theorem pastroAskeyWilsonAlgEquiv_pastroY :
    pastroAskeyWilsonAlgEquiv (R := R) (q := q) (α₁ := α₁) (α₂ := α₂) pastroY = awY :=
  pastroToAskeyWilson_pastroY
@[simp] theorem pastroAskeyWilsonAlgEquiv_pastroZ :
    pastroAskeyWilsonAlgEquiv (R := R) (q := q) (α₁ := α₁) (α₂ := α₂) pastroZ = awZ :=
  pastroToAskeyWilson_pastroZ
@[simp] theorem pastroAskeyWilsonAlgEquiv_symm_awX :
    (pastroAskeyWilsonAlgEquiv (R := R) (q := q) (α₁ := α₁) (α₂ := α₂)).symm awX = pastroX :=
  askeyWilsonToPastro_awX
@[simp] theorem pastroAskeyWilsonAlgEquiv_symm_awY :
    (pastroAskeyWilsonAlgEquiv (R := R) (q := q) (α₁ := α₁) (α₂ := α₂)).symm awY = pastroY :=
  askeyWilsonToPastro_awY
@[simp] theorem pastroAskeyWilsonAlgEquiv_symm_awZ :
    (pastroAskeyWilsonAlgEquiv (R := R) (q := q) (α₁ := α₁) (α₂ := α₂)).symm awZ = pastroZ :=
  askeyWilsonToPastro_awZ

/-- First Pastro parameter `α₁ = a⁻¹ ^ 2 * b * q⁻¹ * (q - 1) ^ 2 * (q + 1)` over a field `K`. -/
def pastroAlpha₁ {K : Type*} [Field K] (a b q : K) : K :=
  a⁻¹ ^ 2 * b * q⁻¹ * (q - 1) ^ 2 * (q + 1)
/-- Second Pastro parameter `α₂ = a⁻¹ ^ 2 * q⁻¹ * (q - 1) * (a * b + a * q + b * q)` over `K`. -/
def pastroAlpha₂ {K : Type*} [Field K] (a b q : K) : K :=
  a⁻¹ ^ 2 * q⁻¹ * (q - 1) * (a * b + a * q + b * q)
theorem pastroAlpha₁_def {K : Type*} [Field K] (a b q : K) :
    pastroAlpha₁ a b q = a⁻¹ ^ 2 * b * q⁻¹ * (q - 1) ^ 2 * (q + 1) := rfl
theorem pastroAlpha₂_def {K : Type*} [Field K] (a b q : K) :
    pastroAlpha₂ a b q = a⁻¹ ^ 2 * q⁻¹ * (q - 1) * (a * b + a * q + b * q) := rfl
@[simp] theorem pastroAlpha₁_one {K : Type*} [Field K] (a b : K) :
    pastroAlpha₁ a b 1 = 0 := by simp [pastroAlpha₁_def]
@[simp] theorem pastroAlpha₂_one {K : Type*} [Field K] (a b : K) :
    pastroAlpha₂ a b 1 = 0 := by simp [pastroAlpha₂_def]
end Pastro

/-! ### 3. Central Casimir element of the Pastro algebra -/

section Casimir
variable {K : Type*} [Field K] {q α₁ α₂ : K}

/-- The Casimir element `Q` of `PastroAlgebra K q α₁ α₂`. -/
def pastroCasimir (q α₁ α₂ : K) : PastroAlgebra K q α₁ α₂ :=
  (q⁻¹ ^ 2 - 1) • (pastroX * pastroY * pastroZ) + (q⁻¹ * α₁) • (pastroX ^ 2) +
    (q⁻¹ * (q⁻¹ + 1)) • (α₂ • pastroX + q⁻¹ • pastroY + pastroZ)
theorem pastroCasimir_def (q α₁ α₂ : K) : pastroCasimir q α₁ α₂ =
    (q⁻¹ ^ 2 - 1) • (pastroX * pastroY * pastroZ) + (q⁻¹ * α₁) • (pastroX ^ 2) +
      (q⁻¹ * (q⁻¹ + 1)) • (α₂ • pastroX + q⁻¹ • pastroY + pastroZ) := rfl

private def pastroR₁ : PastroAlgebra K q α₁ α₂ := q • (pastroX * pastroY) - pastroY * pastroX - 1
private def pastroR₂ : PastroAlgebra K q α₁ α₂ :=
  q • (pastroY * pastroZ) - pastroZ * pastroY - (α₁ • pastroX + algebraMap K _ α₂)
private def pastroR₃ : PastroAlgebra K q α₁ α₂ := q • (pastroZ * pastroX) - pastroX * pastroZ - 1
private theorem pastroR₁_eq_zero : (pastroR₁ : PastroAlgebra K q α₁ α₂) = 0 :=
  sub_eq_zero.mpr pastro_rel_xy
private theorem pastroR₂_eq_zero : (pastroR₂ : PastroAlgebra K q α₁ α₂) = 0 :=
  sub_eq_zero.mpr pastro_rel_yz
private theorem pastroR₃_eq_zero : (pastroR₃ : PastroAlgebra K q α₁ α₂) = 0 :=
  sub_eq_zero.mpr pastro_rel_zx

private theorem pastroCasimir_mul_q_cube (hq : q ≠ 0) :
    (q ^ 3) • pastroCasimir q α₁ α₂ =
      (q - q ^ 3) • (pastroX * pastroY * pastroZ) + (q ^ 2 * α₁) • (pastroX ^ 2) +
        ((q ^ 2 + q) * α₂) • pastroX + (q + 1) • pastroY + (q ^ 2 + q) • pastroZ := by
  rw [pastroCasimir_def]
  simp only [smul_add, smul_smul, (by field_simp [hq] : q ^ 3 * (q⁻¹ ^ 2 - 1) = q - q ^ 3),
    (by field_simp [hq] : q ^ 3 * (q⁻¹ * α₁) = q ^ 2 * α₁),
    (by field_simp [hq]; ring : q ^ 3 * (q⁻¹ * (q⁻¹ + 1) * α₂) = (q ^ 2 + q) * α₂),
    (by field_simp [hq]; ring : q ^ 3 * (q⁻¹ * (q⁻¹ + 1) * q⁻¹) = q + 1),
    (by field_simp [hq]; ring : q ^ 3 * (q⁻¹ * (q⁻¹ + 1)) = q ^ 2 + q)]; module

private theorem eq_of_q_cube_smul {x y : PastroAlgebra K q α₁ α₂} (hq : q ≠ 0)
    (h : (q ^ 3) • (x - y) = 0) : x = y := by
  rw [← sub_eq_zero, ← inv_smul_smul₀ (pow_ne_zero 3 hq) (x - y), h, smul_zero]

/-- `pastroCasimir q α₁ α₂` commutes with `pastroX` whenever `q ≠ 0`. -/
theorem commute_pastroCasimir_X (hq : q ≠ 0) : Commute (pastroCasimir q α₁ α₂) pastroX := by
  apply eq_of_q_cube_smul hq
  have hz : (1 - q ^ 2) • (pastroX * pastroY * pastroR₃ - pastroX * pastroR₁ * pastroZ) +
      (1 + q) • (pastroR₃ - pastroR₁ : PastroAlgebra K q α₁ α₂) = 0 := by
    simp only [pastroR₁_eq_zero, pastroR₃_eq_zero, mul_zero, zero_mul, sub_self, smul_zero,
      add_zero]
  rw [smul_sub, ← smul_mul_assoc, ← mul_smul_comm, pastroCasimir_mul_q_cube hq, ← hz]
  dsimp only [pastroR₁, pastroR₃]
  simp only [sq, mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm,
    smul_mul_assoc, smul_sub, smul_smul, mul_assoc]; module

/-- `pastroCasimir q α₁ α₂` commutes with `pastroY` whenever `q ≠ 0`. -/
theorem commute_pastroCasimir_Y (hq : q ≠ 0) : Commute (pastroCasimir q α₁ α₂) pastroY := by
  apply eq_of_q_cube_smul hq
  have hz : (q - q ^ 3) • (pastroR₁ * pastroY * pastroZ - pastroX * pastroY * pastroR₂) +
      (q * α₁) • (pastroX * pastroR₁) + (q ^ 2 * α₁) • (pastroR₁ * pastroX) +
      (q ^ 2 + q) • (α₂ • pastroR₁ - pastroR₂ : PastroAlgebra K q α₁ α₂) = 0 := by
    simp only [pastroR₁_eq_zero, pastroR₂_eq_zero, mul_zero, zero_mul, smul_zero, sub_self,
      add_zero]
  rw [smul_sub, ← smul_mul_assoc, ← mul_smul_comm, pastroCasimir_mul_q_cube hq, ← hz]
  dsimp only [pastroR₁, pastroR₂]
  simp only [sq, mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm,
    smul_mul_assoc, smul_add, smul_sub, smul_smul, _root_.Algebra.algebraMap_eq_smul_one,
    mul_assoc]; module

/-- `pastroCasimir q α₁ α₂` commutes with `pastroZ` whenever `q ≠ 0`. -/
theorem commute_pastroCasimir_Z (hq : q ≠ 0) : Commute (pastroCasimir q α₁ α₂) pastroZ := by
  apply eq_of_q_cube_smul hq
  have hz : (1 - q ^ 2) • (pastroX * pastroR₂ * pastroZ - pastroR₃ * pastroY * pastroZ) -
      α₁ • (pastroX * pastroR₃ + q • (pastroR₃ * pastroX)) +
      (1 + q) • (pastroR₂ - α₂ • pastroR₃ : PastroAlgebra K q α₁ α₂) = 0 := by
    simp only [pastroR₂_eq_zero, pastroR₃_eq_zero, mul_zero, zero_mul, smul_zero, add_zero,
      sub_self]
  rw [smul_sub, ← smul_mul_assoc, ← mul_smul_comm, pastroCasimir_mul_q_cube hq, ← hz]
  dsimp only [pastroR₂, pastroR₃]
  simp only [sq, mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm,
    smul_mul_assoc, smul_add, smul_sub, smul_smul, _root_.Algebra.algebraMap_eq_smul_one,
    mul_assoc]; module

/-- The Casimir element `pastroCasimir q α₁ α₂` lies in `Subalgebra.center K` whenever `q ≠ 0`. -/
theorem pastroCasimir_mem_center (hq : q ≠ 0) :
    pastroCasimir q α₁ α₂ ∈ Subalgebra.center K (PastroAlgebra K q α₁ α₂) :=
  (mem_center_pastro_iff _).mpr fun i ↦ by
    fin_cases i
    exacts [commute_pastroCasimir_X hq, commute_pastroCasimir_Y hq, commute_pastroCasimir_Z hq]
end Casimir

/-! ### 4. The $q$-Hahn algebra -/

section QHahn
variable (R : Type*) [CommRing R] (q γ₁ γ₂ γ₃ γ₄ : R)

/-- Defining relations of the $q$-Hahn algebra on `Fin 3`. -/
inductive QHahnRel : FreeAlgebra R (Fin 3) → FreeAlgebra R (Fin 3) → Prop
  | rel_ab : QHahnRel (q • (ι R 0 * ι R 1) - ι R 1 * ι R 0) (ι R 2 + algebraMap R _ γ₁)
  | rel_bc : QHahnRel (q • (ι R 1 * ι R 2) - ι R 2 * ι R 1) (algebraMap R _ γ₂)
  | rel_ca : QHahnRel (q • (ι R 2 * ι R 0) - ι R 0 * ι R 2) (γ₃ • ι R 1 + algebraMap R _ γ₄)

/-- The $q$-Hahn algebra over a commutative ring `R`. -/
def QHahnAlgebra : Type _ := RingQuot (QHahnRel R q γ₁ γ₂ γ₃ γ₄)
/-- Ring instance on `QHahnAlgebra`. -/
instance instRingQHahn : Ring (QHahnAlgebra R q γ₁ γ₂ γ₃ γ₄) := inferInstanceAs (Ring (RingQuot _))
/-- `R`-algebra instance on `QHahnAlgebra`. -/
instance instAlgebraQHahn : _root_.Algebra R (QHahnAlgebra R q γ₁ γ₂ γ₃ γ₄) :=
  inferInstanceAs (_root_.Algebra R (RingQuot (QHahnRel R q γ₁ γ₂ γ₃ γ₄)))
/-- `Inhabited` instance on `QHahnAlgebra`. -/
instance instInhabitedQHahn : Inhabited (QHahnAlgebra R q γ₁ γ₂ γ₃ γ₄) :=
  inferInstanceAs (Inhabited (RingQuot (QHahnRel R q γ₁ γ₂ γ₃ γ₄)))
/-- Canonical quotient homomorphism `FreeAlgebra R (Fin 3) →ₐ[R] QHahnAlgebra`. -/
def qHahnMkAlgHom : FreeAlgebra R (Fin 3) →ₐ[R] QHahnAlgebra R q γ₁ γ₂ γ₃ γ₄ :=
  RingQuot.mkAlgHom R (QHahnRel R q γ₁ γ₂ γ₃ γ₄)

variable {R q γ₁ γ₂ γ₃ γ₄}

/-- Canonical generators `qHahnGen 0`, `qHahnGen 1`, `qHahnGen 2` of `QHahnAlgebra`. -/
def qHahnGen (i : Fin 3) : QHahnAlgebra R q γ₁ γ₂ γ₃ γ₄ := qHahnMkAlgHom R q γ₁ γ₂ γ₃ γ₄ (ι R i)
/-- First $q$-Hahn generator `A = qHahnGen 0`. -/
def qHahnA : QHahnAlgebra R q γ₁ γ₂ γ₃ γ₄ := qHahnGen 0
/-- Second $q$-Hahn generator `B = qHahnGen 1`. -/
def qHahnB : QHahnAlgebra R q γ₁ γ₂ γ₃ γ₄ := qHahnGen 1
/-- Third $q$-Hahn generator `C = qHahnGen 2`. -/
def qHahnC : QHahnAlgebra R q γ₁ γ₂ γ₃ γ₄ := qHahnGen 2
theorem qHahnGen_def (i : Fin 3) :
    (qHahnGen i : QHahnAlgebra R q γ₁ γ₂ γ₃ γ₄) = qHahnMkAlgHom R q γ₁ γ₂ γ₃ γ₄ (ι R i) := rfl
theorem qHahnA_def : (qHahnA : QHahnAlgebra R q γ₁ γ₂ γ₃ γ₄) = qHahnGen 0 := rfl
theorem qHahnB_def : (qHahnB : QHahnAlgebra R q γ₁ γ₂ γ₃ γ₄) = qHahnGen 1 := rfl
theorem qHahnC_def : (qHahnC : QHahnAlgebra R q γ₁ γ₂ γ₃ γ₄) = qHahnGen 2 := rfl

private theorem qHahnMkAlgHom_rel {a b : FreeAlgebra R (Fin 3)} (h : QHahnRel R q γ₁ γ₂ γ₃ γ₄ a b) :
    qHahnMkAlgHom R q γ₁ γ₂ γ₃ γ₄ a = qHahnMkAlgHom R q γ₁ γ₂ γ₃ γ₄ b := RingQuot.mkAlgHom_rel R h

/-- First $q$-Hahn relation for `qHahnA` and `qHahnB`. -/
theorem qHahn_rel_ab : q • ((qHahnA : QHahnAlgebra R q γ₁ γ₂ γ₃ γ₄) * qHahnB) - qHahnB * qHahnA =
    qHahnC + algebraMap R _ γ₁ := by
  simpa only [qHahnA_def, qHahnB_def, qHahnC_def, qHahnGen_def, map_sub, map_add, map_mul,
    map_smul, AlgHom.commutes] using qHahnMkAlgHom_rel .rel_ab
/-- Second $q$-Hahn relation for `qHahnB` and `qHahnC`. -/
theorem qHahn_rel_bc : q • ((qHahnB : QHahnAlgebra R q γ₁ γ₂ γ₃ γ₄) * qHahnC) - qHahnC * qHahnB =
    algebraMap R _ γ₂ := by
  simpa only [qHahnB_def, qHahnC_def, qHahnGen_def, map_sub, map_mul, map_smul,
    AlgHom.commutes] using qHahnMkAlgHom_rel .rel_bc
/-- Third $q$-Hahn relation for `qHahnC` and `qHahnA`. -/
theorem qHahn_rel_ca : q • ((qHahnC : QHahnAlgebra R q γ₁ γ₂ γ₃ γ₄) * qHahnA) - qHahnA * qHahnC =
    γ₃ • qHahnB + algebraMap R _ γ₄ := by
  simpa only [qHahnA_def, qHahnB_def, qHahnC_def, qHahnGen_def, map_sub, map_add, map_mul,
    map_smul, AlgHom.commutes] using qHahnMkAlgHom_rel .rel_ca

variable {A : Type*} [Ring A] [_root_.Algebra R A]

/-- Universal property lifting a triple `(a, b, c)` satisfying the $q$-Hahn relations. -/
def liftQHahn (a b c : A) (h₁ : q • (a * b) - b * a = c + algebraMap R A γ₁)
    (h₂ : q • (b * c) - c * b = algebraMap R A γ₂)
    (h₃ : q • (c * a) - a * c = γ₃ • b + algebraMap R A γ₄) :
    QHahnAlgebra R q γ₁ γ₂ γ₃ γ₄ →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R ![a, b, c], by
    rintro _ _ (_ | _ | _) <;> simp only [map_sub, map_add, map_mul, map_smul, AlgHom.commutes,
      FreeAlgebra.lift_ι_apply]
    exacts [h₁, h₂, h₃]⟩

section LiftSimp
variable {a b c : A} {h₁ : q • (a * b) - b * a = c + algebraMap R A γ₁}
  {h₂ : q • (b * c) - c * b = algebraMap R A γ₂}
  {h₃ : q • (c * a) - a * c = γ₃ • b + algebraMap R A γ₄}
@[simp] theorem liftQHahn_qHahnGen (i : Fin 3) :
    liftQHahn a b c h₁ h₂ h₃ (qHahnGen i) = ![a, b, c] i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
@[simp] theorem liftQHahn_qHahnA : liftQHahn a b c h₁ h₂ h₃ qHahnA = a := liftQHahn_qHahnGen 0
@[simp] theorem liftQHahn_qHahnB : liftQHahn a b c h₁ h₂ h₃ qHahnB = b := liftQHahn_qHahnGen 1
@[simp] theorem liftQHahn_qHahnC : liftQHahn a b c h₁ h₂ h₃ qHahnC = c := liftQHahn_qHahnGen 2
end LiftSimp

/-- Two `R`-algebra homomorphisms out of `QHahnAlgebra` agreeing on `qHahnGen` are equal. -/
@[ext] theorem qHahn_algHom_ext {f g : QHahnAlgebra R q γ₁ γ₂ γ₃ γ₄ →ₐ[R] A}
    (h : ∀ i : Fin 3, f (qHahnGen i) = g (qHahnGen i)) : f = g :=
  RingQuot.ringQuot_ext' R f g (FreeAlgebra.hom_ext (funext h))
end QHahn

/-! ### 5. Embedding of the $q$-Hahn algebra into the Pastro algebra -/

section QHahnEmbedding
variable {K : Type*} [Field K] {q α₁ α₂ μ : K}

/-- The linear pencil `L = X + μ • Y` in `PastroAlgebra`. -/
def qHahnPencilL (q α₁ α₂ μ : K) : PastroAlgebra K q α₁ α₂ := pastroX + μ • pastroY
/-- The third $q$-Hahn generator `M = q • (L * Z) - Z * L - algebraMap K _ (μ * α₂ + 1)`. -/
def qHahnPencilM (q α₁ α₂ μ : K) : PastroAlgebra K q α₁ α₂ :=
  q • (qHahnPencilL q α₁ α₂ μ * pastroZ) - pastroZ * qHahnPencilL q α₁ α₂ μ -
    algebraMap K _ (μ * α₂ + 1)
theorem qHahnPencilL_def (q α₁ α₂ μ : K) :
    qHahnPencilL q α₁ α₂ μ = pastroX + μ • pastroY := rfl
theorem qHahnPencilM_def (q α₁ α₂ μ : K) : qHahnPencilM q α₁ α₂ μ =
    q • (qHahnPencilL q α₁ α₂ μ * pastroZ) - pastroZ * qHahnPencilL q α₁ α₂ μ -
      algebraMap K _ (μ * α₂ + 1) := rfl
@[simp] theorem qHahnPencilL_zero (q α₁ α₂ : K) :
    qHahnPencilL q α₁ α₂ 0 = pastroX := by simp [qHahnPencilL_def]

/-- First $q$-Hahn pencil relation: `q • (L * Z) - Z * L = M + algebraMap K _ (μ * α₂ + 1)`. -/
theorem qHahnPencil_rel_LZ :
    q • (qHahnPencilL q α₁ α₂ μ * pastroZ) - pastroZ * qHahnPencilL q α₁ α₂ μ =
      qHahnPencilM q α₁ α₂ μ + algebraMap K _ (μ * α₂ + 1) := by
  rw [qHahnPencilM_def, sub_add_cancel]

/-- Second $q$-Hahn pencil relation: `q • (Z * M) - M * Z = algebraMap K _ (μ * α₁)`. -/
theorem qHahnPencil_rel_ZM :
    q • (pastroZ * qHahnPencilM q α₁ α₂ μ) - qHahnPencilM q α₁ α₂ μ * pastroZ =
      algebraMap K _ (μ * α₁) := by
  have hz : (q • (pastroR₃ : PastroAlgebra K q α₁ α₂) * pastroZ - pastroZ * pastroR₃) +
      (μ * α₁) • pastroR₃ + μ • (q • (pastroZ * pastroR₂) - pastroR₂ * pastroZ) = 0 := by
    simp only [pastroR₂_eq_zero, pastroR₃_eq_zero, mul_zero, zero_mul, smul_zero, sub_self,
      add_zero]
  apply sub_eq_zero.mp; rw [← hz, qHahnPencilM_def, qHahnPencilL_def]
  dsimp only [pastroR₂, pastroR₃]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
    smul_add, smul_sub, smul_smul, _root_.Algebra.algebraMap_eq_smul_one, mul_assoc]; module

private theorem qHahnPencilM_mul_q : q • qHahnPencilM q α₁ α₂ μ =
    (q ^ 2 - 1) • (pastroX * pastroZ) + (q * μ * α₁) • pastroX - algebraMap K _ (q + 1) := by
  have hz : -(pastroR₃ : PastroAlgebra K q α₁ α₂) + (q * μ) • pastroR₂ = 0 := by
    simp only [pastroR₂_eq_zero, pastroR₃_eq_zero, neg_zero, smul_zero, add_zero]
  apply sub_eq_zero.mp; rw [← hz, qHahnPencilM_def, qHahnPencilL_def]
  dsimp only [pastroR₂, pastroR₃]
  simp only [sq, mul_add, add_mul, mul_one, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub,
    smul_smul, _root_.Algebra.algebraMap_eq_smul_one, mul_assoc]; module

/-- Third $q$-Hahn pencil relation for `q • (M * L) - L * M` via `pastroZ` and `pastroCasimir`. -/
theorem qHahnPencil_rel_ML (hq : q ≠ 0) :
    q • (qHahnPencilM q α₁ α₂ μ * qHahnPencilL q α₁ α₂ μ) -
        qHahnPencilL q α₁ α₂ μ * qHahnPencilM q α₁ α₂ μ =
      (μ * q⁻¹ * (q + 1) ^ 2 * (q - 1)) • pastroZ -
        (μ * q ^ 2 * (q - 1)) • pastroCasimir q α₁ α₂ + algebraMap K _ (μ ^ 2 * α₁) := by
  apply eq_of_q_cube_smul hq
  have hL_q : q ^ 3 • (q • (qHahnPencilM q α₁ α₂ μ * qHahnPencilL q α₁ α₂ μ) -
      qHahnPencilL q α₁ α₂ μ * qHahnPencilM q α₁ α₂ μ) =
      q ^ 2 • (q • ((q • qHahnPencilM q α₁ α₂ μ) * qHahnPencilL q α₁ α₂ μ) -
        qHahnPencilL q α₁ α₂ μ * (q • qHahnPencilM q α₁ α₂ μ)) := by
    simp only [mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul]; ring_nf
  have hz : (q ^ 4 - q ^ 2) • ((pastroX : PastroAlgebra K q α₁ α₂) * pastroR₃) -
      (μ * (q ^ 5 - q ^ 3)) • (pastroX * pastroR₂) +
      (μ * (q ^ 4 - q ^ 2)) • (pastroR₁ * pastroZ) + (q ^ 3 * μ ^ 2 * α₁) • pastroR₁ = 0 := by
    simp only [pastroR₁_eq_zero, pastroR₂_eq_zero, pastroR₃_eq_zero, mul_zero, zero_mul, smul_zero,
      sub_zero, add_zero]
  rw [smul_sub (q ^ 3), hL_q, qHahnPencilM_mul_q, smul_add (q ^ 3), smul_sub (q ^ 3), smul_smul,
    (by field_simp [hq] : q ^ 3 * (μ * q⁻¹ * (q + 1) ^ 2 * (q - 1)) =
      q ^ 2 * μ * (q + 1) ^ 2 * (q - 1)),
    smul_comm (q ^ 3) (μ * q ^ 2 * (q - 1)), pastroCasimir_mul_q_cube hq, qHahnPencilL_def, ← hz]
  dsimp only [pastroR₁, pastroR₂, pastroR₃]
  simp only [sq, mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm,
    smul_mul_assoc, smul_add, smul_sub, smul_smul, _root_.Algebra.algebraMap_eq_smul_one,
    mul_assoc]; module

private lemma center_algebraMap_smul (r : K) (x : PastroAlgebra K q α₁ α₂) :
    (algebraMap K (Subalgebra.center K (PastroAlgebra K q α₁ α₂)) r) • x = r • x := by
  rw [_root_.Algebra.smul_def, algebraMap_center_pastro_apply, Subalgebra.coe_algebraMap,
    _root_.Algebra.smul_def]

/-- The central Casimir element bundled in `Subalgebra.center K (PastroAlgebra K q α₁ α₂)`. -/
def pastroCenterCasimir (q α₁ α₂ : K) (hq : q ≠ 0) :
    Subalgebra.center K (PastroAlgebra K q α₁ α₂) :=
  ⟨pastroCasimir q α₁ α₂, pastroCasimir_mem_center hq⟩

@[simp] theorem coe_pastroCenterCasimir (q α₁ α₂ : K) (hq : q ≠ 0) :
    (pastroCenterCasimir q α₁ α₂ hq : PastroAlgebra K q α₁ α₂) = pastroCasimir q α₁ α₂ := rfl

/-- Embedding of the $q$-Hahn algebra (over the center) into `PastroAlgebra` via
`(A, B, C) ↦ (L, Z, M)`. -/
def qHahnToPastroAlgHom (q α₁ α₂ μ : K) (hq : q ≠ 0) :
    QHahnAlgebra (Subalgebra.center K (PastroAlgebra K q α₁ α₂))
      (algebraMap K _ q) (algebraMap K _ (μ * α₂ + 1)) (algebraMap K _ (μ * α₁))
      (algebraMap K _ (μ * q⁻¹ * (q + 1) ^ 2 * (q - 1)))
      (-(μ * q ^ 2 * (q - 1)) • pastroCenterCasimir q α₁ α₂ hq +
        algebraMap K _ (μ ^ 2 * α₁)) →ₐ[Subalgebra.center K (PastroAlgebra K q α₁ α₂)]
      PastroAlgebra K q α₁ α₂ :=
  liftQHahn (qHahnPencilL q α₁ α₂ μ) pastroZ (qHahnPencilM q α₁ α₂ μ)
    (by rw [center_algebraMap_smul]; exact qHahnPencil_rel_LZ)
    (by rw [center_algebraMap_smul]; exact qHahnPencil_rel_ZM)
    (by
      rw [center_algebraMap_smul, center_algebraMap_smul, algebraMap_center_pastro_apply,
        Subalgebra.coe_add, Subalgebra.coe_smul, coe_pastroCenterCasimir,
        _root_.Algebra.smul_def, Subalgebra.coe_algebraMap, ← _root_.Algebra.smul_def, neg_smul]
      simpa only [sub_eq_add_neg, add_assoc] using qHahnPencil_rel_ML hq)

@[simp] theorem qHahnToPastroAlgHom_qHahnA (q α₁ α₂ μ : K) (hq : q ≠ 0) :
    qHahnToPastroAlgHom q α₁ α₂ μ hq qHahnA = qHahnPencilL q α₁ α₂ μ := liftQHahn_qHahnA
@[simp] theorem qHahnToPastroAlgHom_qHahnB (q α₁ α₂ μ : K) (hq : q ≠ 0) :
    qHahnToPastroAlgHom q α₁ α₂ μ hq qHahnB = pastroZ := liftQHahn_qHahnB
@[simp] theorem qHahnToPastroAlgHom_qHahnC (q α₁ α₂ μ : K) (hq : q ≠ 0) :
    qHahnToPastroAlgHom q α₁ α₂ μ hq qHahnC = qHahnPencilM q α₁ α₂ μ := liftQHahn_qHahnC
end QHahnEmbedding

/-! ### 6. Concrete $q$-difference operator realization on `LaurentPolynomial K` -/

section OperatorRealization
variable {K : Type*} [Field K]

/-- Canonical `K`-algebra homomorphism realizing `PastroAlgebra K q (pastroAlpha₁ a b q)
(pastroAlpha₂ a b q)` in `Module.End K (LaurentPolynomial K)` via the standardized $q$-difference
operators `(opXScaled a b q, opYScaled a b q, opZScaled a b q)` for `a ≠ 0`, `b ≠ 0`, `q ≠ 0`,
and `q ≠ 1`. -/
noncomputable def pastroOperatorRealization {a b q : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    PastroAlgebra K q (pastroAlpha₁ a b q) (pastroAlpha₂ a b q) →ₐ[K]
      Module.End K (LaurentPolynomial K) :=
  liftPastro (opXScaled a b q) (opYScaled a b q) (opZScaled a b q)
    (comm_opXScaled_opYScaled ha hb hq0 hq1)
    (by
      rw [pastroAlpha₁_def, pastroAlpha₂_def, _root_.Algebra.algebraMap_eq_smul_one]
      exact comm_opYScaled_opZScaled ha hb hq0 hq1)
    (comm_opZScaled_opXScaled ha hb hq0 hq1)

@[simp] theorem pastroOperatorRealization_pastroX {a b q : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    pastroOperatorRealization ha hb hq0 hq1 pastroX = opXScaled a b q :=
  liftPastro_pastroX

@[simp] theorem pastroOperatorRealization_pastroY {a b q : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    pastroOperatorRealization ha hb hq0 hq1 pastroY = opYScaled a b q :=
  liftPastro_pastroY

@[simp] theorem pastroOperatorRealization_pastroZ {a b q : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    pastroOperatorRealization ha hb hq0 hq1 pastroZ = opZScaled a b q :=
  liftPastro_pastroZ

/-- Concrete Casimir operator on `LaurentPolynomial K` obtained as the image of `pastroCasimir`
under `pastroOperatorRealization`, commuting with `opXScaled`, `opYScaled`, and `opZScaled`. -/
noncomputable def pastroOperatorCasimir {a b q : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) : Module.End K (LaurentPolynomial K) :=
  pastroOperatorRealization ha hb hq0 hq1
    (pastroCasimir q (pastroAlpha₁ a b q) (pastroAlpha₂ a b q))

/-- Unfolding identity for `pastroOperatorCasimir`. -/
theorem pastroOperatorCasimir_def {a b q : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    pastroOperatorCasimir ha hb hq0 hq1 =
      pastroOperatorRealization ha hb hq0 hq1
        (pastroCasimir q (pastroAlpha₁ a b q) (pastroAlpha₂ a b q)) := rfl

/-- `pastroOperatorCasimir` commutes with `opXScaled`, `opYScaled`, and `opZScaled`. -/
theorem commute_pastroOperatorCasimir {a b q : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    Commute (pastroOperatorCasimir ha hb hq0 hq1) (opXScaled a b q) ∧
      Commute (pastroOperatorCasimir ha hb hq0 hq1) (opYScaled a b q) ∧
      Commute (pastroOperatorCasimir ha hb hq0 hq1) (opZScaled a b q) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [pastroOperatorCasimir_def, ← pastroOperatorRealization_pastroX ha hb hq0 hq1] using
      (commute_pastroCasimir_X (α₁ := pastroAlpha₁ a b q) (α₂ := pastroAlpha₂ a b q) hq0).map
        (pastroOperatorRealization ha hb hq0 hq1)
  · simpa only [pastroOperatorCasimir_def, ← pastroOperatorRealization_pastroY ha hb hq0 hq1] using
      (commute_pastroCasimir_Y (α₁ := pastroAlpha₁ a b q) (α₂ := pastroAlpha₂ a b q) hq0).map
        (pastroOperatorRealization ha hb hq0 hq1)
  · simpa only [pastroOperatorCasimir_def, ← pastroOperatorRealization_pastroZ ha hb hq0 hq1] using
      (commute_pastroCasimir_Z (α₁ := pastroAlpha₁ a b q) (α₂ := pastroAlpha₂ a b q) hq0).map
        (pastroOperatorRealization ha hb hq0 hq1)

end OperatorRealization

end Papers.arxiv_2210_15260
