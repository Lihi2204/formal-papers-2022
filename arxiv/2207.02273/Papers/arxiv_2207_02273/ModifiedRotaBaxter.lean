module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apurba Das, "A cohomological study of
   modified Rota-Baxter algebras", arXiv:2207.02273, https://arxiv.org/abs/2207.02273. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.RotaBaxter.Basic
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Modified Rota–Baxter Algebras, Graphs, Lie Bridge, and Benchmarks

This module formalizes modified Rota–Baxter operators over (not necessarily unital) associative
algebras, their morphisms and isomorphisms, their correspondence over characteristic-zero fields
with Rota–Baxter operators via $R = \lambda\,\mathrm{id} + 2P$, the graph characterization of
weight-$-1$ modified Rota–Baxter operators in $A \times A$, the commutator bridge to modified
Rota–Baxter Lie algebras, and concrete realizations on $k \times k$ and $M_2(k)$.

## Main declarations

- `Papers.arxiv_2207_02273.IsModifiedRotaBaxterOp`, `ModifiedRotaBaxterOp`,
  `IsModifiedRotaBaxterHom`, `ModifiedRotaBaxterHom`, `ModifiedRotaBaxterEquiv`: modified
  Rota–Baxter operators of weight $\kappa$, morphisms, and isomorphisms.
- `Papers.arxiv_2207_02273.rbToModifiedOp`, `rbToModifiedOp_defect_eq_four_smul`,
  `isRotaBaxterOperator_iff_isModifiedRotaBaxterOp_rbToModifiedOp`, `rotaBaxterEquivModified`:
  correspondence $R = \lambda\,\mathrm{id} + 2P$ between Rota–Baxter operators of weight $\lambda$
  and modified Rota–Baxter operators of weight $-\lambda^2$.
- `Papers.arxiv_2207_02273.diagSubalgebra`, `antiDiagSubmodule`, `hatMap`, `graphHatSubmodule`,
  `isCompl_diagSubalgebra_graphHatSubmodule`,
  `mulClosed_graphHatSubmodule_iff_isModifiedRotaBaxterOp_neg_one`: graph characterization of
  weight-$-1$ modified Rota–Baxter operators.
- `Papers.arxiv_2207_02273.IsModifiedLieRotaBaxterOp`,
  `IsModifiedRotaBaxterOp.isModifiedLieRotaBaxterOp`, `prodSignModifiedOp`, `matTwoModifiedOp`:
  commutator Lie algebra bridge and concrete realizations on $k \times k$ and $M_2(k)$.

## Source correspondence

- `main.tex` (`arXiv:2207.02273v1`):
  - Definition 2.1 (lines 272–281): `IsModifiedRotaBaxterOp`, `ModifiedRotaBaxterOp`.
  - Definition 2.2 (lines 283–285): `IsModifiedRotaBaxterHom`, `ModifiedRotaBaxterHom`,
    `ModifiedRotaBaxterEquiv`.
  - Lemma 2.3 (lines 294–296): `rbToModifiedOp`, `rbToModifiedOp_defect_eq_four_smul`,
    `IsRotaBaxterOperator.isModifiedRotaBaxterOp_rbToModifiedOp`,
    `RotaBaxterOperator.toModifiedRotaBaxterOp`,
    `isRotaBaxterOperator_iff_isModifiedRotaBaxterOp_rbToModifiedOp`, `rotaBaxterEquivModified`.
  - Weight-$-1$ graph characterization (lines 298–317): `diagSubalgebra`, `antiDiagSubmodule`,
    `hatMap`, `graphHatSubmodule`, `coe_graphHatSubmodule`,
    `isCompl_diagSubalgebra_graphHatSubmodule`,
    `mulClosed_graphHatSubmodule_iff_isModifiedRotaBaxterOp_neg_one`,
    `IsModifiedRotaBaxterOp.graphHatSubalgebra`.
  - Concluding Lie bridge (lines 924–928): `IsModifiedLieRotaBaxterOp`,
    `IsModifiedRotaBaxterOp.commutator_eq`, `IsModifiedRotaBaxterOp.isModifiedLieRotaBaxterOp`.
-/

@[expose] public section

namespace Papers.arxiv_2207_02273

section ModifiedRotaBaxterOperators

variable {k A : Type*}

/-- A $k$-linear map $R : A \to_k A$ on a (not necessarily unital) associative $k$-algebra $A$ is a
modified Rota–Baxter operator of weight $\kappa \in k$ if
$R(a) R(b) = R(R(a) b + a R(b)) + \kappa \cdot (a b)$ for all $a, b \in A$. -/
def IsModifiedRotaBaxterOp [CommSemiring k] [NonUnitalSemiring A] [Module k A]
    (κ : k) (R : A →ₗ[k] A) : Prop :=
  ∀ a b : A, R a * R b = R (R a * b + a * R b) + κ • (a * b)

lemma isModifiedRotaBaxterOp_def [CommSemiring k] [NonUnitalSemiring A] [Module k A]
    (κ : k) (R : A →ₗ[k] A) :
    IsModifiedRotaBaxterOp κ R = ∀ a b : A, R a * R b = R (R a * b + a * R b) + κ • (a * b) := rfl

@[simp, grind =]
lemma isModifiedRotaBaxterOp_iff [CommSemiring k] [NonUnitalSemiring A] [Module k A]
    (κ : k) (R : A →ₗ[k] A) :
    IsModifiedRotaBaxterOp κ R ↔
      ∀ a b : A, R a * R b = R (R a * b + a * R b) + κ • (a * b) := Iff.rfl

namespace IsModifiedRotaBaxterOp

lemma map_mul_map [CommSemiring k] [NonUnitalSemiring A] [Module k A]
    {κ : k} {R : A →ₗ[k] A} (hR : IsModifiedRotaBaxterOp κ R) (a b : A) :
    R a * R b = R (R a * b + a * R b) + κ • (a * b) := hR a b

/-- Negating a modified Rota–Baxter operator $R$ of weight $\kappa$ gives $-R$ of weight
$\kappa$. -/
theorem neg [CommRing k] [NonUnitalRing A] [Module k A]
    {κ : k} {R : A →ₗ[k] A} (hR : IsModifiedRotaBaxterOp κ R) :
    IsModifiedRotaBaxterOp κ (-R) := fun a b ↦ by
  simp only [LinearMap.neg_apply, neg_mul, mul_neg, neg_neg, ← neg_add, map_neg, hR.map_mul_map]

/-- Scaling a modified Rota–Baxter operator $R$ of weight $\kappa$ by $c \in k$ gives $c \cdot R$
of weight $c^2 \kappa$. -/
theorem smul [CommSemiring k] [NonUnitalSemiring A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A]
    {κ : k} {R : A →ₗ[k] A} (hR : IsModifiedRotaBaxterOp κ R) (c : k) :
    IsModifiedRotaBaxterOp (c ^ 2 * κ) (c • R) := fun a b ↦ by
  simp only [LinearMap.smul_apply]
  calc (c • R a) * (c • R b)
      = (c * c) • (R a * R b) := by rw [smul_mul_assoc, mul_smul_comm, mul_smul]
    _ = (c * c) • (R (R a * b + a * R b) + κ • (a * b)) := by rw [hR.map_mul_map a b]
    _ = c • R (c • (R a * b + a * R b)) + (c ^ 2 * κ) • (a * b) := by
        rw [smul_add, mul_smul c c, ← map_smul, ← mul_smul (c * c) κ, ← sq]
    _ = c • R ((c • R a) * b + a * (c • R b)) + (c ^ 2 * κ) • (a * b) := by
        rw [smul_add, smul_mul_assoc, mul_smul_comm]

end IsModifiedRotaBaxterOp

/-- The zero linear map $0 : A \to_k A$ is a modified Rota–Baxter operator of weight $0$. -/
theorem isModifiedRotaBaxterOp_zero_weight_zero [CommSemiring k] [NonUnitalSemiring A]
    [Module k A] : IsModifiedRotaBaxterOp (0 : k) (0 : A →ₗ[k] A) := fun _ _ ↦ by
  simp only [LinearMap.zero_apply, zero_mul, zero_smul, add_zero]

/-- The identity map $\mathrm{id}_A : A \to_k A$ is a modified Rota–Baxter operator of weight
$-1$. -/
theorem isModifiedRotaBaxterOp_id_neg_one [CommRing k] [NonUnitalRing A] [Module k A] :
    IsModifiedRotaBaxterOp (-1 : k) (LinearMap.id : A →ₗ[k] A) := fun _ _ ↦ by
  simp only [LinearMap.id_apply, neg_one_smul]; abel

/-- The negated identity $-\mathrm{id}_A : A \to_k A$ is a modified Rota–Baxter operator of weight
$-1$. -/
theorem isModifiedRotaBaxterOp_neg_id_neg_one [CommRing k] [NonUnitalRing A] [Module k A] :
    IsModifiedRotaBaxterOp (-1 : k) (-LinearMap.id : A →ₗ[k] A) :=
  isModifiedRotaBaxterOp_id_neg_one.neg

/-- Bundled modified Rota–Baxter operator of weight $\kappa \in k$ on $A$. -/
structure ModifiedRotaBaxterOp {k : Type*} (κ : k) (A : Type*)
    [CommSemiring k] [NonUnitalSemiring A] [Module k A] extends A →ₗ[k] A where
  /-- The modified Rota–Baxter identity $R(a) R(b) = R(R(a) b + a R(b)) + \kappa \cdot (a b)$. -/
  map_mul_map' : ∀ a b : A, toFun a * toFun b = toFun (toFun a * b + a * toFun b) + κ • (a * b)

namespace ModifiedRotaBaxterOp

variable [CommSemiring k] [NonUnitalSemiring A] [Module k A] {κ : k}

lemma toLinearMap_injective :
    Function.Injective (toLinearMap : ModifiedRotaBaxterOp κ A → A →ₗ[k] A)
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

instance instFunLike : FunLike (ModifiedRotaBaxterOp κ A) A A where
  coe R := R.toFun
  coe_injective _ _ h := by exact toLinearMap_injective (LinearMap.ext (congr_fun h))

instance instLinearMapClass : LinearMapClass (ModifiedRotaBaxterOp κ A) k A A where
  map_add R := R.map_add'
  map_smulₛₗ R := R.map_smul'

instance instCoeOutLinearMap : CoeOut (ModifiedRotaBaxterOp κ A) (A →ₗ[k] A) where
  coe := toLinearMap

@[ext]
theorem ext {R₁ R₂ : ModifiedRotaBaxterOp κ A} (h : ∀ a : A, R₁ a = R₂ a) : R₁ = R₂ :=
  DFunLike.ext R₁ R₂ h

@[simp, grind =] lemma coe_toLinearMap (R : ModifiedRotaBaxterOp κ A) : ⇑R.toLinearMap = ⇑R := rfl
@[simp, grind =]
lemma toLinearMap_apply (R : ModifiedRotaBaxterOp κ A) (a : A) : R.toLinearMap a = R a := rfl
@[simp, grind =]
lemma mk_apply (f : A →ₗ[k] A) (hf : IsModifiedRotaBaxterOp κ f) (a : A) :
    (⟨f, hf⟩ : ModifiedRotaBaxterOp κ A) a = f a := rfl

lemma map_mul_map (R : ModifiedRotaBaxterOp κ A) (a b : A) :
    R a * R b = R (R a * b + a * R b) + κ • (a * b) := R.map_mul_map' a b

theorem isModifiedRotaBaxterOp (R : ModifiedRotaBaxterOp κ A) :
    IsModifiedRotaBaxterOp κ R.toLinearMap := R.map_mul_map'

/-- Construct a bundled `ModifiedRotaBaxterOp` from `IsModifiedRotaBaxterOp`. -/
def ofIsModifiedRotaBaxterOp (R : A →ₗ[k] A) (hR : IsModifiedRotaBaxterOp κ R) :
    ModifiedRotaBaxterOp κ A := ⟨R, hR⟩

lemma ofIsModifiedRotaBaxterOp_def (R : A →ₗ[k] A) (hR : IsModifiedRotaBaxterOp κ R) :
    ofIsModifiedRotaBaxterOp R hR = ⟨R, hR⟩ := rfl
@[simp, grind =]
lemma ofIsModifiedRotaBaxterOp_apply (R : A →ₗ[k] A) (hR : IsModifiedRotaBaxterOp κ R) (a : A) :
    ofIsModifiedRotaBaxterOp R hR a = R a := rfl
@[simp, grind =]
lemma toLinearMap_ofIsModifiedRotaBaxterOp (R : A →ₗ[k] A) (hR : IsModifiedRotaBaxterOp κ R) :
    (ofIsModifiedRotaBaxterOp R hR).toLinearMap = R := rfl

instance instZeroWeightZero : Zero (ModifiedRotaBaxterOp (0 : k) A) where
  zero := ofIsModifiedRotaBaxterOp 0 (by exact isModifiedRotaBaxterOp_zero_weight_zero)

@[simp, grind =] lemma zero_apply (a : A) : (0 : ModifiedRotaBaxterOp (0 : k) A) a = 0 := rfl

end ModifiedRotaBaxterOp

end ModifiedRotaBaxterOperators

section ModifiedRotaBaxterMorphisms

variable {k A A' A'' : Type*} [CommSemiring k]
  [NonUnitalSemiring A] [Module k A]
  [NonUnitalSemiring A'] [Module k A']
  [NonUnitalSemiring A''] [Module k A'']

/-- A $k$-linear map $\varphi : A \to_k A'$ is a morphism of modified Rota–Baxter algebras from
$(A, R_1)$ to $(A', R_2)$ if it preserves multiplication and $R_2 \circ \varphi =
\varphi \circ R_1$. -/
def IsModifiedRotaBaxterHom (R₁ : A →ₗ[k] A) (R₂ : A' →ₗ[k] A') (φ : A →ₗ[k] A') : Prop :=
  (∀ a b : A, φ (a * b) = φ a * φ b) ∧ ∀ a : A, R₂ (φ a) = φ (R₁ a)

lemma isModifiedRotaBaxterHom_def (R₁ : A →ₗ[k] A) (R₂ : A' →ₗ[k] A') (φ : A →ₗ[k] A') :
    IsModifiedRotaBaxterHom R₁ R₂ φ =
      ((∀ a b : A, φ (a * b) = φ a * φ b) ∧ ∀ a : A, R₂ (φ a) = φ (R₁ a)) := rfl

@[simp, grind =]
lemma isModifiedRotaBaxterHom_iff (R₁ : A →ₗ[k] A) (R₂ : A' →ₗ[k] A') (φ : A →ₗ[k] A') :
    IsModifiedRotaBaxterHom R₁ R₂ φ ↔
      (∀ a b : A, φ (a * b) = φ a * φ b) ∧ ∀ a : A, R₂ (φ a) = φ (R₁ a) := Iff.rfl

theorem isModifiedRotaBaxterHom_id (R : A →ₗ[k] A) :
    IsModifiedRotaBaxterHom R R LinearMap.id := ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩

theorem IsModifiedRotaBaxterHom.comp {R₁ : A →ₗ[k] A} {R₂ : A' →ₗ[k] A'} {R₃ : A'' →ₗ[k] A''}
    {φ : A →ₗ[k] A'} {ψ : A' →ₗ[k] A''}
    (hψ : IsModifiedRotaBaxterHom R₂ R₃ ψ) (hφ : IsModifiedRotaBaxterHom R₁ R₂ φ) :
    IsModifiedRotaBaxterHom R₁ R₃ (ψ.comp φ) :=
  ⟨fun a b ↦ by simp only [LinearMap.comp_apply, hφ.1, hψ.1],
   fun a ↦ by simp only [LinearMap.comp_apply, hψ.2, hφ.2]⟩

/-- Bundled morphism of modified Rota–Baxter algebras from $(A, R_1)$ to $(A', R_2)$. -/
structure ModifiedRotaBaxterHom (R₁ : A →ₗ[k] A) (R₂ : A' →ₗ[k] A') extends A →ₙₐ[k] A' where
  /-- Intertwining of the operators: $R_2(\varphi(a)) = \varphi(R_1(a))$. -/
  map_op' : ∀ a : A, R₂ (toFun a) = toFun (R₁ a)

namespace ModifiedRotaBaxterHom

variable {R₁ : A →ₗ[k] A} {R₂ : A' →ₗ[k] A'} {R₃ : A'' →ₗ[k] A''}

lemma toNonUnitalAlgHom_injective :
    Function.Injective (toNonUnitalAlgHom : ModifiedRotaBaxterHom R₁ R₂ → (A →ₙₐ[k] A'))
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

instance instFunLike : FunLike (ModifiedRotaBaxterHom R₁ R₂) A A' where
  coe φ := φ.toFun
  coe_injective _ _ h := by exact toNonUnitalAlgHom_injective (DFunLike.coe_injective h)

instance instLinearMapClass : LinearMapClass (ModifiedRotaBaxterHom R₁ R₂) k A A' where
  map_add φ := φ.map_add'
  map_smulₛₗ φ := φ.map_smul'

instance instMulHomClass : MulHomClass (ModifiedRotaBaxterHom R₁ R₂) A A' where
  map_mul φ := φ.map_mul'

/-- Underlying $k$-linear map of a bundled `ModifiedRotaBaxterHom`. -/
def toLinearMap (φ : ModifiedRotaBaxterHom R₁ R₂) : A →ₗ[k] A' where
  toFun := φ.toFun; map_add' := φ.map_add'; map_smul' := φ.map_smul'

@[ext]
theorem ext {φ ψ : ModifiedRotaBaxterHom R₁ R₂} (h : ∀ a : A, φ a = ψ a) : φ = ψ :=
  DFunLike.ext φ ψ h

@[simp, grind =] lemma toLinearMap_apply (φ : ModifiedRotaBaxterHom R₁ R₂) (a : A) :
    φ.toLinearMap a = φ a := rfl
@[simp, grind =] lemma coe_toNonUnitalAlgHom (φ : ModifiedRotaBaxterHom R₁ R₂) :
    ⇑φ.toNonUnitalAlgHom = ⇑φ := rfl
@[simp, grind =] lemma map_op (φ : ModifiedRotaBaxterHom R₁ R₂) (a : A) :
    R₂ (φ a) = φ (R₁ a) := φ.map_op' a

theorem isModifiedRotaBaxterHom (φ : ModifiedRotaBaxterHom R₁ R₂) :
    IsModifiedRotaBaxterHom R₁ R₂ φ.toLinearMap := ⟨φ.map_mul', φ.map_op'⟩

/-- Construct a bundled `ModifiedRotaBaxterHom` from `IsModifiedRotaBaxterHom`. -/
def ofIsModifiedRotaBaxterHom (φ : A →ₗ[k] A') (hφ : IsModifiedRotaBaxterHom R₁ R₂ φ) :
    ModifiedRotaBaxterHom R₁ R₂ where
  toFun := φ; map_smul' := φ.map_smul'; map_zero' := by exact φ.map_zero
  map_add' := φ.map_add'; map_mul' := hφ.1; map_op' := hφ.2

@[simp, grind =]
lemma ofIsModifiedRotaBaxterHom_apply (φ : A →ₗ[k] A') (hφ : IsModifiedRotaBaxterHom R₁ R₂ φ)
    (a : A) : ofIsModifiedRotaBaxterHom φ hφ a = φ a := rfl

/-- Identity morphism of $(A, R)$. -/
def id (R : A →ₗ[k] A) : ModifiedRotaBaxterHom R R := ⟨NonUnitalAlgHom.id k A, fun _ ↦ rfl⟩

@[simp, grind =] lemma id_apply (R : A →ₗ[k] A) (a : A) : id R a = a := rfl

/-- Composition of morphisms of modified Rota–Baxter algebras. -/
def comp (ψ : ModifiedRotaBaxterHom R₂ R₃) (φ : ModifiedRotaBaxterHom R₁ R₂) :
    ModifiedRotaBaxterHom R₁ R₃ :=
  ⟨ψ.toNonUnitalAlgHom.comp φ.toNonUnitalAlgHom, fun a ↦ by
    simp only [NonUnitalAlgHom.toFun_eq_coe, NonUnitalAlgHom.comp_apply, coe_toNonUnitalAlgHom,
      map_op]⟩

@[simp, grind =]
lemma comp_apply (ψ : ModifiedRotaBaxterHom R₂ R₃) (φ : ModifiedRotaBaxterHom R₁ R₂) (a : A) :
    (ψ.comp φ) a = ψ (φ a) := rfl
@[simp, grind =] lemma id_comp (φ : ModifiedRotaBaxterHom R₁ R₂) : (id R₂).comp φ = φ := by
  ext; rfl
@[simp, grind =] lemma comp_id (φ : ModifiedRotaBaxterHom R₁ R₂) : φ.comp (id R₁) = φ := by
  ext; rfl

end ModifiedRotaBaxterHom

/-- Bundled isomorphism of modified Rota–Baxter algebras between $(A, R_1)$ and $(A', R_2)$. -/
structure ModifiedRotaBaxterEquiv (R₁ : A →ₗ[k] A) (R₂ : A' →ₗ[k] A') extends A ≃ₗ[k] A' where
  /-- Compatibility with multiplication: $\varphi(a b) = \varphi(a)\varphi(b)$. -/
  map_mul' : ∀ a b : A, toFun (a * b) = toFun a * toFun b
  /-- Intertwining of the operators: $R_2(\varphi(a)) = \varphi(R_1(a))$. -/
  map_op' : ∀ a : A, R₂ (toFun a) = toFun (R₁ a)

namespace ModifiedRotaBaxterEquiv

variable {R₁ : A →ₗ[k] A} {R₂ : A' →ₗ[k] A'} {R₃ : A'' →ₗ[k] A''}

lemma toLinearEquiv_injective :
    Function.Injective (toLinearEquiv : ModifiedRotaBaxterEquiv R₁ R₂ → (A ≃ₗ[k] A'))
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

instance instEquivLike : EquivLike (ModifiedRotaBaxterEquiv R₁ R₂) A A' where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' _ _ h _ := by exact toLinearEquiv_injective (DFunLike.coe_injective h)

instance instLinearEquivClass : LinearEquivClass (ModifiedRotaBaxterEquiv R₁ R₂) k A A' where
  map_add e := e.map_add'; map_smulₛₗ e := e.map_smul'

instance instMulEquivClass : MulEquivClass (ModifiedRotaBaxterEquiv R₁ R₂) A A' where
  map_mul e := e.map_mul'

@[ext]
theorem ext {e₁ e₂ : ModifiedRotaBaxterEquiv R₁ R₂} (h : ∀ a : A, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] lemma coe_toLinearEquiv (e : ModifiedRotaBaxterEquiv R₁ R₂) :
    ⇑e.toLinearEquiv = ⇑e := rfl
@[simp, grind =] lemma toLinearEquiv_apply (e : ModifiedRotaBaxterEquiv R₁ R₂) (a : A) :
    e.toLinearEquiv a = e a := rfl
@[simp, grind =] lemma map_op (e : ModifiedRotaBaxterEquiv R₁ R₂) (a : A) :
    R₂ (e a) = e (R₁ a) := e.map_op' a

/-- Underlying morphism of modified Rota–Baxter algebras of an isomorphism. -/
def toHom (e : ModifiedRotaBaxterEquiv R₁ R₂) : ModifiedRotaBaxterHom R₁ R₂ where
  toFun := e; map_smul' := e.map_smul'; map_zero' := by exact map_zero e
  map_add' := e.map_add'; map_mul' := e.map_mul'; map_op' := e.map_op'

@[simp, grind =] lemma toHom_apply (e : ModifiedRotaBaxterEquiv R₁ R₂) (a : A) :
    e.toHom a = e a := rfl

/-- Reflexive isomorphism of $(A, R)$. -/
def refl (R : A →ₗ[k] A) : ModifiedRotaBaxterEquiv R R :=
  ⟨LinearEquiv.refl k A, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] lemma refl_apply (R : A →ₗ[k] A) (a : A) : refl R a = a := rfl

/-- Inverse of an isomorphism of modified Rota–Baxter algebras. -/
def symm (e : ModifiedRotaBaxterEquiv R₁ R₂) : ModifiedRotaBaxterEquiv R₂ R₁ where
  __ := e.toLinearEquiv.symm
  map_mul' x y := by
    apply e.toLinearEquiv.injective
    have hxy : e (e.toLinearEquiv.symm (x * y)) = x * y := e.toLinearEquiv.apply_symm_apply _
    have hx : e (e.toLinearEquiv.symm x) = x := e.toLinearEquiv.apply_symm_apply _
    have hy : e (e.toLinearEquiv.symm y) = y := e.toLinearEquiv.apply_symm_apply _
    change e (e.toLinearEquiv.symm (x * y)) = e (e.toLinearEquiv.symm x * e.toLinearEquiv.symm y)
    rw [hxy, map_mul, hx, hy]
  map_op' x := by
    apply e.toLinearEquiv.injective
    have hx : e (e.toLinearEquiv.symm x) = x := e.toLinearEquiv.apply_symm_apply _
    have hRx : e (e.toLinearEquiv.symm (R₂ x)) = R₂ x := e.toLinearEquiv.apply_symm_apply _
    change e (R₁ (e.toLinearEquiv.symm x)) = e (e.toLinearEquiv.symm (R₂ x))
    rw [← e.map_op, hx, hRx]

@[simp, grind =] lemma symm_apply_apply (e : ModifiedRotaBaxterEquiv R₁ R₂) (a : A) :
    e.symm (e a) = a := e.toLinearEquiv.symm_apply_apply a
@[simp, grind =] lemma apply_symm_apply (e : ModifiedRotaBaxterEquiv R₁ R₂) (x : A') :
    e (e.symm x) = x := e.toLinearEquiv.apply_symm_apply x
@[simp, grind =] theorem symm_symm (e : ModifiedRotaBaxterEquiv R₁ R₂) : e.symm.symm = e :=
  DFunLike.ext _ _ fun _ ↦ rfl

/-- Transitivity of bundled isomorphisms of modified Rota–Baxter algebras. -/
def trans (e₁ : ModifiedRotaBaxterEquiv R₁ R₂) (e₂ : ModifiedRotaBaxterEquiv R₂ R₃) :
    ModifiedRotaBaxterEquiv R₁ R₃ where
  __ := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_mul' a b := by change e₂ (e₁ (a * b)) = e₂ (e₁ a) * e₂ (e₁ b); rw [map_mul, map_mul]
  map_op' a := by change R₃ (e₂ (e₁ a)) = e₂ (e₁ (R₁ a)); rw [e₂.map_op, e₁.map_op]

@[simp, grind =]
lemma trans_apply (e₁ : ModifiedRotaBaxterEquiv R₁ R₂) (e₂ : ModifiedRotaBaxterEquiv R₂ R₃)
    (a : A) : (e₁.trans e₂) a = e₂ (e₁ a) := rfl

end ModifiedRotaBaxterEquiv

end ModifiedRotaBaxterMorphisms

section RelationWithRotaBaxter

/-- Affine transformation $P \mapsto \lambda\,\mathrm{id} + 2P$ on $A \to_k A$. -/
def rbToModifiedOp {k A : Type*} [CommSemiring k] [AddCommMonoid A] [Module k A]
    (lam : k) (P : A →ₗ[k] A) : A →ₗ[k] A := lam • LinearMap.id + (2 : k) • P

lemma rbToModifiedOp_def {k A : Type*} [CommSemiring k] [AddCommMonoid A] [Module k A]
    (lam : k) (P : A →ₗ[k] A) : rbToModifiedOp lam P = lam • LinearMap.id + (2 : k) • P := rfl

@[simp, grind =]
lemma rbToModifiedOp_apply {k A : Type*} [CommSemiring k] [AddCommMonoid A] [Module k A]
    (lam : k) (P : A →ₗ[k] A) (a : A) : rbToModifiedOp lam P a = lam • a + (2 : k) • P a := rfl

/-- Defect identity relating $R = \lambda\,\mathrm{id} + 2P$ at weight $-\lambda^2$ to four times
the Rota–Baxter defect of $P$ at weight $\lambda$. -/
theorem rbToModifiedOp_defect_eq_four_smul {k A : Type*} [CommRing k] [NonUnitalRing A]
    [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    (lam : k) (P : A →ₗ[k] A) (a b : A) :
    rbToModifiedOp lam P a * rbToModifiedOp lam P b -
        (rbToModifiedOp lam P (rbToModifiedOp lam P a * b + a * rbToModifiedOp lam P b) +
          (-(lam ^ 2)) • (a * b)) =
      (4 : k) • (P a * P b - P (P a * b + a * P b + lam • (a * b))) := by
  have h4 : (4 : k) = (2 : k) + (2 : k) := by norm_num
  simp only [rbToModifiedOp_apply, h4, add_smul, two_smul k, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, smul_add, smul_sub, map_add, map_smul, neg_smul, sq, mul_smul]
  abel

/-- If $P$ is a Rota–Baxter operator of weight $\lambda$, then $\lambda\,\mathrm{id}_A + 2P$ is a
modified Rota–Baxter operator of weight $-\lambda^2$. -/
theorem IsRotaBaxterOperator.isModifiedRotaBaxterOp_rbToModifiedOp {k A : Type*} [CommRing k]
    [NonUnitalRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    {lam : k} {P : A →ₗ[k] A} (hP : _root_.IsRotaBaxterOperator lam P) :
    IsModifiedRotaBaxterOp (-(lam ^ 2)) (rbToModifiedOp lam P) := fun a b ↦ by
  apply sub_eq_zero.mp
  rw [rbToModifiedOp_defect_eq_four_smul, hP.map_mul_map a b, sub_self, smul_zero]

/-- Bundled map sending a Rota–Baxter operator $P$ of weight $\lambda$ to
$\lambda\,\mathrm{id}_A + 2P$ of weight $-\lambda^2$. -/
def RotaBaxterOperator.toModifiedRotaBaxterOp {k A : Type*} [CommRing k] [NonUnitalRing A]
    [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    {lam : k} (P : _root_.RotaBaxterOperator lam A) :
    ModifiedRotaBaxterOp (-(lam ^ 2)) A :=
  ModifiedRotaBaxterOp.ofIsModifiedRotaBaxterOp (rbToModifiedOp lam P.toLinearMap)
    (by exact IsRotaBaxterOperator.isModifiedRotaBaxterOp_rbToModifiedOp P.isRotaBaxterOperator)

@[simp, grind =]
lemma RotaBaxterOperator.toModifiedRotaBaxterOp_apply {k A : Type*} [CommRing k] [NonUnitalRing A]
    [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    {lam : k} (P : _root_.RotaBaxterOperator lam A) (a : A) :
    RotaBaxterOperator.toModifiedRotaBaxterOp P a = lam • a + (2 : k) • P a := rfl

/-- Over a field of characteristic $0$, $P$ is a Rota–Baxter operator of weight $\lambda$ if and
only if $\lambda\,\mathrm{id}_A + 2P$ is a modified Rota–Baxter operator of weight $-\lambda^2$. -/
theorem isRotaBaxterOperator_iff_isModifiedRotaBaxterOp_rbToModifiedOp {k A : Type*}
    [Field k] [CharZero k] [NonUnitalRing A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A] (lam : k) (P : A →ₗ[k] A) :
    _root_.IsRotaBaxterOperator lam P ↔
      IsModifiedRotaBaxterOp (-(lam ^ 2)) (rbToModifiedOp lam P) := by
  refine ⟨IsRotaBaxterOperator.isModifiedRotaBaxterOp_rbToModifiedOp, fun hR a b ↦ ?_⟩
  have h4 : (4 : k) ≠ 0 := by norm_num
  have hdef := rbToModifiedOp_defect_eq_four_smul lam P a b
  rw [hR a b, sub_self] at hdef
  exact sub_eq_zero.mp ((smul_eq_zero.mp hdef.symm).resolve_left h4)

/-- Equivalence between Rota–Baxter operators of weight $\lambda$ and modified Rota–Baxter
operators of weight $-\lambda^2$ over a field of characteristic $0$. -/
def rotaBaxterEquivModified {k : Type*} [Field k] [CharZero k] (lam : k) (A : Type*)
    [NonUnitalRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A] :
    _root_.RotaBaxterOperator lam A ≃ ModifiedRotaBaxterOp (-(lam ^ 2)) A where
  toFun := RotaBaxterOperator.toModifiedRotaBaxterOp
  invFun R :=
    _root_.RotaBaxterOperator.ofIsRotaBaxterOperator
      ((2 : k)⁻¹ • (R.toLinearMap - lam • LinearMap.id)) (by
        have h2 : (2 : k) ≠ 0 := two_ne_zero
        have hlin : rbToModifiedOp lam ((2 : k)⁻¹ • (R.toLinearMap - lam • LinearMap.id)) =
            R.toLinearMap := by
          ext x
          simp only [rbToModifiedOp_apply, LinearMap.smul_apply, LinearMap.sub_apply,
            LinearMap.id_apply, ← mul_smul, mul_inv_cancel₀ h2, one_smul, add_sub_cancel]
        exact (isRotaBaxterOperator_iff_isModifiedRotaBaxterOp_rbToModifiedOp lam _).mpr
          (hlin.symm ▸ R.isModifiedRotaBaxterOp))
  left_inv P := by
    have h2 : (2 : k) ≠ 0 := two_ne_zero
    ext x
    simp only [_root_.RotaBaxterOperator.ofIsRotaBaxterOperator_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, ModifiedRotaBaxterOp.toLinearMap_apply,
      RotaBaxterOperator.toModifiedRotaBaxterOp_apply, LinearMap.id_apply, add_sub_cancel_left,
      ← mul_smul, inv_mul_cancel₀ h2, one_smul]
  right_inv R := by
    have h2 : (2 : k) ≠ 0 := two_ne_zero
    ext x
    simp only [RotaBaxterOperator.toModifiedRotaBaxterOp_apply,
      _root_.RotaBaxterOperator.ofIsRotaBaxterOperator_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, ModifiedRotaBaxterOp.toLinearMap_apply, LinearMap.id_apply, ← mul_smul,
      mul_inv_cancel₀ h2, one_smul, add_sub_cancel]

@[simp, grind =]
lemma rotaBaxterEquivModified_apply {k : Type*} [Field k] [CharZero k] (lam : k)
    {A : Type*} [NonUnitalRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    (P : _root_.RotaBaxterOperator lam A) (a : A) :
    rotaBaxterEquivModified lam A P a = lam • a + (2 : k) • P a := rfl

@[simp, grind =]
lemma rotaBaxterEquivModified_symm_apply {k : Type*} [Field k] [CharZero k] (lam : k)
    {A : Type*} [NonUnitalRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    (R : ModifiedRotaBaxterOp (-(lam ^ 2)) A) (a : A) :
    (rotaBaxterEquivModified lam A).symm R a = (2 : k)⁻¹ • (R a - lam • a) := rfl

end RelationWithRotaBaxter

section GraphCharacterization

/-- Diagonal non-unital subalgebra $A_\triangle = \{(a, a) \mid a \in A\} \subseteq A \times A$. -/
def diagSubalgebra (k A : Type*) [CommRing k] [NonUnitalRing A] [Module k A] :
    NonUnitalSubalgebra k (A × A) where
  carrier := {x : A × A | ∃ a : A, (a, a) = x}
  zero_mem' := by exact ⟨0, rfl⟩
  add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, rfl⟩
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, rfl⟩
  smul_mem' := by rintro c _ ⟨a, rfl⟩; exact ⟨c • a, rfl⟩

@[simp, grind =]
lemma mem_diagSubalgebra_iff {k A : Type*} [CommRing k] [NonUnitalRing A] [Module k A]
    (x : A × A) : x ∈ diagSubalgebra k A ↔ x.1 = x.2 :=
  ⟨fun ⟨_, ha⟩ ↦ by rw [← ha], fun h ↦ ⟨x.1, Prod.ext rfl h⟩⟩

/-- Anti-diagonal $k$-submodule $A_{-\triangle} = \{(a, -a) \mid a \in A\} \subseteq A \times A$. -/
def antiDiagSubmodule (k A : Type*) [CommRing k] [NonUnitalRing A] [Module k A] :
    Submodule k (A × A) :=
  LinearMap.range (LinearMap.prod LinearMap.id (-LinearMap.id))

@[simp, grind =]
lemma mem_antiDiagSubmodule_iff {k A : Type*} [CommRing k] [NonUnitalRing A] [Module k A]
    (x : A × A) : x ∈ antiDiagSubmodule k A ↔ x.2 = -x.1 := by
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun h ↦ ⟨x.1, Prod.ext rfl h.symm⟩⟩
  have h1 : (a, -a) = x := ha
  rw [← h1]

/-- Linear map $\widehat{R} : A_{-\triangle} \to_k A_\triangle$ sending $(a, -a)$ to
$(-R(a), -R(a))$. -/
def hatMap {k A : Type*} [CommRing k] [NonUnitalRing A] [Module k A] (R : A →ₗ[k] A) :
    antiDiagSubmodule k A →ₗ[k] (diagSubalgebra k A).toSubmodule :=
  ((LinearMap.prod (-R) (-R)).comp
    ((LinearMap.fst k A A).comp (antiDiagSubmodule k A).subtype)).codRestrict
    (diagSubalgebra k A).toSubmodule (fun x ↦ ⟨-R x.1.1, rfl⟩)

@[simp, grind =]
lemma coe_hatMap_apply {k A : Type*} [CommRing k] [NonUnitalRing A] [Module k A]
    (R : A →ₗ[k] A) (x : antiDiagSubmodule k A) :
    (hatMap R x : A × A) = (-R x.1.1, -R x.1.1) := rfl

@[simp, grind =]
lemma coe_hatMap_mk {k A : Type*} [CommRing k] [NonUnitalRing A] [Module k A]
    (R : A →ₗ[k] A) (a : A) : (hatMap R ⟨(a, -a), by simp⟩ : A × A) = (-R a, -R a) := rfl

/-- Graph submodule $\mathrm{Gr}(\widehat{R}) = \{(-R(a) + a, -R(a) - a) \mid a \in A\} \subseteq
A \times A$. -/
def graphHatSubmodule {k A : Type*} [CommRing k] [NonUnitalRing A] [Module k A]
    (R : A →ₗ[k] A) : Submodule k (A × A) :=
  LinearMap.range (LinearMap.prod (-R + LinearMap.id) (-R - LinearMap.id))

lemma mem_graphHatSubmodule_exists {k A : Type*} [CommRing k] [NonUnitalRing A] [Module k A]
    (R : A →ₗ[k] A) (u : A × A) : u ∈ graphHatSubmodule R ↔ ∃ a : A, (-R a + a, -R a - a) = u :=
  Iff.rfl

/-- Set-level identification $\mathrm{Gr}(\widehat{R}) = \{\widehat{R}(x) + x \mid x \in
A_{-\triangle}\}$. -/
theorem coe_graphHatSubmodule {k A : Type*} [CommRing k] [NonUnitalRing A] [Module k A]
    (R : A →ₗ[k] A) :
    (graphHatSubmodule R : Set (A × A)) =
      {(hatMap R x : A × A) + (x : A × A) | x ∈ (Set.univ : Set (antiDiagSubmodule k A))} := by
  ext u
  simp only [SetLike.mem_coe, mem_graphHatSubmodule_exists, Set.mem_univ, true_and,
    Set.mem_ofPred_eq, coe_hatMap_apply]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨⟨(a, -a), by simp⟩, by
      rw [← ha]
      exact Prod.ext rfl (by change -R a + -a = -R a - a; rw [sub_eq_add_neg])⟩,
    fun ⟨⟨⟨a, b⟩, hx⟩, h⟩ ↦ ?_⟩
  have hb : b = -a := (mem_antiDiagSubmodule_iff (a, b)).mp hx
  subst hb
  exact ⟨a, by rw [← h]; exact Prod.ext rfl (by change -R a - a = -R a + -a; rw [sub_eq_add_neg])⟩

/-- Over a field $k$ of characteristic $0$, $(x, y) \in \mathrm{Gr}(\widehat{R})$ if and only if
$x + y = -R(x - y)$. -/
theorem mem_graphHatSubmodule_iff {k A : Type*} [Field k] [CharZero k] [NonUnitalRing A]
    [Module k A] (R : A →ₗ[k] A) (x y : A) :
    (x, y) ∈ graphHatSubmodule R ↔ x + y = -R (x - y) := by
  rw [mem_graphHatSubmodule_exists]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha
    have hsub : (-R a + a) - (-R a - a) = a + a := by abel
    rw [hsub, map_add]; abel
  · intro hxy
    have h2 : (2 : k) ≠ 0 := two_ne_zero
    refine ⟨(2 : k)⁻¹ • (x - y), Prod.ext ?_ ?_⟩
    · change -R ((2 : k)⁻¹ • (x - y)) + (2 : k)⁻¹ • (x - y) = x
      rw [map_smul, ← smul_neg, ← hxy, ← smul_add]
      have h2x : x + y + (x - y) = (2 : k) • x := by rw [two_smul k]; abel
      rw [h2x, ← mul_smul, inv_mul_cancel₀ h2, one_smul]
    · change -R ((2 : k)⁻¹ • (x - y)) - (2 : k)⁻¹ • (x - y) = y
      rw [map_smul, ← smul_neg, ← hxy, ← smul_sub]
      have h2y : x + y - (x - y) = (2 : k) • y := by rw [two_smul k]; abel
      rw [h2y, ← mul_smul, inv_mul_cancel₀ h2, one_smul]

/-- Over a field $k$ of characteristic $0$, $\mathrm{Gr}(\widehat{R})$ is a linear complement of
$A_\triangle$ in $A \times A$. -/
theorem isCompl_diagSubalgebra_graphHatSubmodule {k A : Type*} [Field k] [CharZero k]
    [NonUnitalRing A] [Module k A] (R : A →ₗ[k] A) :
    IsCompl (diagSubalgebra k A).toSubmodule (graphHatSubmodule R) := by
  have h2 : (2 : k) ≠ 0 := two_ne_zero
  constructor
  · rw [Submodule.disjoint_def]
    rintro ⟨x, y⟩ hdiag hgr
    have hxy : x = y := (mem_diagSubalgebra_iff (k := k) (x, y)).mp hdiag
    subst hxy
    have hsum := (mem_graphHatSubmodule_iff R x x).mp hgr
    rw [sub_self, map_zero, neg_zero, ← two_smul k x] at hsum
    have hx : x = 0 := ((smul_eq_zero (M := A)).mp hsum).resolve_left h2
    subst hx; rfl
  · rw [codisjoint_iff_le_sup]
    rintro ⟨x, y⟩ _
    let a : A := (2 : k)⁻¹ • (x - y)
    let d : A := R a + (2 : k)⁻¹ • (x + y)
    have hd : (d, d) ∈ (diagSubalgebra k A).toSubmodule := ⟨d, rfl⟩
    have hg : (-R a + a, -R a - a) ∈ graphHatSubmodule R := ⟨a, rfl⟩
    have hsum : (d, d) + (-R a + a, -R a - a) = (x, y) := by
      ext
      · change R a + (2 : k)⁻¹ • (x + y) + (-R a + (2 : k)⁻¹ • (x - y)) = x
        have h1 : R a + (2 : k)⁻¹ • (x + y) + (-R a + (2 : k)⁻¹ • (x - y)) =
            (2 : k)⁻¹ • (x + y) + (2 : k)⁻¹ • (x - y) := by abel
        rw [h1, ← smul_add]
        have h2x : x + y + (x - y) = (2 : k) • x := by rw [two_smul k]; abel
        rw [h2x, ← mul_smul, inv_mul_cancel₀ h2, one_smul]
      · change R a + (2 : k)⁻¹ • (x + y) + (-R a - (2 : k)⁻¹ • (x - y)) = y
        have h1 : R a + (2 : k)⁻¹ • (x + y) + (-R a - (2 : k)⁻¹ • (x - y)) =
            (2 : k)⁻¹ • (x + y) - (2 : k)⁻¹ • (x - y) := by abel
        rw [h1, ← smul_sub]
        have h2y : x + y - (x - y) = (2 : k) • y := by rw [two_smul k]; abel
        rw [h2y, ← mul_smul, inv_mul_cancel₀ h2, one_smul]
    exact hsum ▸ Submodule.add_mem_sup hd hg

/-- If $R$ is a modified Rota–Baxter operator of weight $-1$, then $\mathrm{Gr}(\widehat{R})$ is
closed under multiplication in $A \times A$. -/
theorem IsModifiedRotaBaxterOp.mul_mem_graphHatSubmodule {k A : Type*} [CommRing k]
    [NonUnitalRing A] [Module k A] {R : A →ₗ[k] A}
    (hR : IsModifiedRotaBaxterOp (-1 : k) R) {u v : A × A}
    (hu : u ∈ graphHatSubmodule R) (hv : v ∈ graphHatSubmodule R) :
    u * v ∈ graphHatSubmodule R := by
  rcases hu with ⟨a, rfl⟩
  rcases hv with ⟨b, rfl⟩
  have hid := hR.map_mul_map a b
  rw [neg_one_smul] at hid
  have hRsum : R (R a * b + a * R b) = R a * R b + a * b := by
    calc R (R a * b + a * R b)
        = (R (R a * b + a * R b) + -(a * b)) + a * b := by abel
      _ = R a * R b + a * b := by rw [← hid]
  refine ⟨-(R a * b + a * R b), Prod.ext ?_ ?_⟩
  · change -R (-(R a * b + a * R b)) + -(R a * b + a * R b) = (-R a + a) * (-R b + b)
    rw [map_neg, neg_neg, hRsum]; simp only [add_mul, mul_add, neg_mul, mul_neg]; abel
  · change -R (-(R a * b + a * R b)) - -(R a * b + a * R b) = (-R a - a) * (-R b - b)
    rw [map_neg, neg_neg, hRsum]; simp only [sub_mul, mul_sub, neg_mul, mul_neg]; abel

/-- Bundled non-unital subalgebra $\mathrm{Gr}(\widehat{R}) \subseteq A \times A$ associated to a
modified Rota–Baxter operator $R$ of weight $-1$. -/
def IsModifiedRotaBaxterOp.graphHatSubalgebra {k A : Type*} [CommRing k] [NonUnitalRing A]
    [Module k A] {R : A →ₗ[k] A} (hR : IsModifiedRotaBaxterOp (-1 : k) R) :
    NonUnitalSubalgebra k (A × A) where
  __ := graphHatSubmodule R
  mul_mem' := by exact fun hu hv ↦ hR.mul_mem_graphHatSubmodule hu hv

@[simp, grind =]
lemma IsModifiedRotaBaxterOp.toSubmodule_graphHatSubalgebra {k A : Type*} [CommRing k]
    [NonUnitalRing A] [Module k A] {R : A →ₗ[k] A} (hR : IsModifiedRotaBaxterOp (-1 : k) R) :
    hR.graphHatSubalgebra.toSubmodule = graphHatSubmodule R := rfl

/-- Over a field $k$ of characteristic $0$, $\mathrm{Gr}(\widehat{R})$ is closed under
multiplication in $A \times A$ if and only if $R$ is a modified Rota–Baxter operator of weight
$-1$. -/
theorem mulClosed_graphHatSubmodule_iff_isModifiedRotaBaxterOp_neg_one {k A : Type*}
    [Field k] [CharZero k] [NonUnitalRing A] [Module k A] (R : A →ₗ[k] A) :
    (∀ u ∈ graphHatSubmodule R, ∀ v ∈ graphHatSubmodule R, u * v ∈ graphHatSubmodule R) ↔
      IsModifiedRotaBaxterOp (-1 : k) R := by
  refine ⟨fun hmul a b ↦ ?_, fun hR _ hu _ hv ↦ hR.mul_mem_graphHatSubmodule hu hv⟩
  have hmem := hmul (-R a + a, -R a - a) ⟨a, rfl⟩ (-R b + b, -R b - b) ⟨b, rfl⟩
  change ((-R a + a) * (-R b + b), (-R a - a) * (-R b - b)) ∈ graphHatSubmodule R at hmem
  rw [mem_graphHatSubmodule_iff] at hmem
  have hadd : (-R a + a) * (-R b + b) + (-R a - a) * (-R b - b) =
      (2 : k) • (R a * R b + a * b) := by
    rw [two_smul k]; simp only [add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg]; abel
  have hsub : (-R a + a) * (-R b + b) - (-R a - a) * (-R b - b) =
      -((2 : k) • (R a * b + a * R b)) := by
    rw [two_smul k]; simp only [add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg]; abel
  rw [hadd, hsub, map_neg, map_smul, neg_neg] at hmem
  have h2 : (2 : k) ≠ 0 := two_ne_zero
  have hzero : (2 : k) • (R a * R b + a * b - R (R a * b + a * R b)) = 0 := by
    rw [smul_sub, hmem, sub_self]
  have heq : R a * R b + a * b = R (R a * b + a * R b) :=
    sub_eq_zero.mp (((smul_eq_zero (M := A)).mp hzero).resolve_left h2)
  rw [neg_one_smul, ← heq]; abel

end GraphCharacterization


section ModifiedRotaBaxterLieBridge

/-- A $k$-linear map $R : \mathfrak{g} \to_k \mathfrak{g}$ on a Lie algebra $\mathfrak{g}$ over $k$
is a modified Rota–Baxter operator of weight $\kappa \in k$ if
$[R(x), R(y)] = R([R(x), y] + [x, R(y)]) + \kappa \cdot [x, y]$ for all $x, y \in \mathfrak{g}$. -/
def IsModifiedLieRotaBaxterOp {k L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
    (κ : k) (R : L →ₗ[k] L) : Prop :=
  ∀ x y : L, ⁅R x, R y⁆ = R (⁅R x, y⁆ + ⁅x, R y⁆) + κ • ⁅x, y⁆

lemma isModifiedLieRotaBaxterOp_def {k L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
    (κ : k) (R : L →ₗ[k] L) :
    IsModifiedLieRotaBaxterOp κ R =
      ∀ x y : L, ⁅R x, R y⁆ = R (⁅R x, y⁆ + ⁅x, R y⁆) + κ • ⁅x, y⁆ := rfl

@[simp, grind =]
lemma isModifiedLieRotaBaxterOp_iff {k L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
    (κ : k) (R : L →ₗ[k] L) :
    IsModifiedLieRotaBaxterOp κ R ↔
      ∀ x y : L, ⁅R x, R y⁆ = R (⁅R x, y⁆ + ⁅x, R y⁆) + κ • ⁅x, y⁆ := Iff.rfl

/-- Commutator modified Rota–Baxter identity in any (not necessarily unital) associative
$k$-algebra $A$. -/
theorem IsModifiedRotaBaxterOp.commutator_eq {k A : Type*} [CommRing k] [NonUnitalRing A]
    [Module k A] {κ : k} {R : A →ₗ[k] A} (hR : IsModifiedRotaBaxterOp κ R) (x y : A) :
    R x * R y - R y * R x =
      R ((R x * y - y * R x) + (x * R y - R y * x)) + κ • (x * y - y * x) := by
  rw [hR.map_mul_map x y, hR.map_mul_map y x]
  have harg : (R x * y - y * R x) + (x * R y - R y * x) =
      (R x * y + x * R y) - (R y * x + y * R x) := by abel
  rw [harg, map_sub, smul_sub]; abel

section CommutatorLieAlgebra

attribute [local instance] LieRing.ofAssociativeRing

/-- Every modified Rota–Baxter operator $R : A \to_k A$ of weight $\kappa$ on a unital associative
$k$-algebra $A$ is a modified Rota–Baxter operator of weight $\kappa$ on the commutator Lie algebra
$(A, [x, y] = x y - y x)$. -/
theorem IsModifiedRotaBaxterOp.isModifiedLieRotaBaxterOp {k A : Type*} [CommRing k] [Ring A]
    [Algebra k A] {κ : k} {R : A →ₗ[k] A} (hR : IsModifiedRotaBaxterOp κ R) :
    IsModifiedLieRotaBaxterOp κ R := fun x y ↦ by
  simp only [LieRing.of_associative_ring_bracket]
  exact hR.commutator_eq x y

end CommutatorLieAlgebra

end ModifiedRotaBaxterLieBridge

section ConcreteBenchmarks

/-- Canonical weight-$-1$ modified Rota–Baxter operator $(x, y) \mapsto (x, -y)$ on $k \times k$. -/
def prodSignModifiedOp (k : Type*) [CommRing k] : ModifiedRotaBaxterOp (-1 : k) (k × k) where
  toFun x := (x.1, -x.2)
  map_add' x y := Prod.ext rfl (neg_add x.2 y.2)
  map_smul' c x := Prod.ext rfl (smul_neg c x.2).symm
  map_mul_map' a b := by
    ext <;> simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] <;> ring

@[simp, grind =]
lemma prodSignModifiedOp_apply (k : Type*) [CommRing k] (x : k × k) :
    prodSignModifiedOp k x = (x.1, -x.2) := rfl

@[simp, grind =]
lemma prodSignModifiedOp_mk (k : Type*) [CommRing k] (a b : k) :
    prodSignModifiedOp k (a, b) = (a, -b) := rfl

/-- Weight-$-1$ modified Rota–Baxter operator on the non-commutative $2 \times 2$ matrix algebra
$M_2(k)$ negating the $(1, 0)$ entry ($-\mathrm{id} + 2 P_{\mathrm{upper}}$). -/
def matTwoModifiedOp (k : Type*) [CommRing k] :
    ModifiedRotaBaxterOp (-1 : k) (Matrix (Fin 2) (Fin 2) k) where
  toFun M := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then -M i j else M i j
  map_add' M N := by
    ext i j; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> ring
  map_smul' c M := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
  map_mul_map' M N := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

@[simp, grind =]
lemma matTwoModifiedOp_apply (k : Type*) [CommRing k] (M : Matrix (Fin 2) (Fin 2) k)
    (i j : Fin 2) :
    matTwoModifiedOp k M i j = if i = 1 ∧ j = 0 then -M i j else M i j := rfl

/-- The $2 \times 2$ matrix algebra $M_2(k)$ over any nontrivial commutative ring $k$ is
non-commutative. -/
theorem matTwo_mul_not_comm (k : Type*) [CommRing k] [Nontrivial k] :
    ∃ A B : Matrix (Fin 2) (Fin 2) k, A * B ≠ B * A := by
  classical
  refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, fun h ↦ ?_⟩
  have h00 := congrArg (fun M ↦ M 0 0) h
  simp [Matrix.mul_apply, Matrix.single] at h00

/-- Over $\mathbb{Q}$, the underlying linear map of `matTwoModifiedOp ℚ` is distinct from $0$,
$\mathrm{id}$, and $-\mathrm{id}$. -/
theorem matTwoModifiedOp_rat_nontrivial :
    (matTwoModifiedOp ℚ).toLinearMap ≠ 0 ∧
      (matTwoModifiedOp ℚ).toLinearMap ≠ LinearMap.id ∧
      (matTwoModifiedOp ℚ).toLinearMap ≠ -LinearMap.id := by
  refine ⟨fun h0 ↦ ?_, ⟨fun hid ↦ ?_, fun hnid ↦ ?_⟩⟩
  · have h := congrArg (fun f : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ ↦
      f (1 : Matrix (Fin 2) (Fin 2) ℚ) 0 0) h0
    simp [matTwoModifiedOp_apply] at h
  · have h := congrArg (fun f : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ ↦
      f (Matrix.of fun _ _ ↦ (1 : ℚ)) 1 0) hid
    simp only [LinearMap.id_apply, Matrix.of_apply] at h
    change -(1 : ℚ) = 1 at h
    norm_num at h
  · have h := congrArg (fun f : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ ↦
      f (1 : Matrix (Fin 2) (Fin 2) ℚ) 0 0) hnid
    simp only [LinearMap.neg_apply, LinearMap.id_apply, Matrix.neg_apply] at h
    change (1 : ℚ) = -(1 : ℚ) at h
    norm_num at h

end ConcreteBenchmarks

end Papers.arxiv_2207_02273
