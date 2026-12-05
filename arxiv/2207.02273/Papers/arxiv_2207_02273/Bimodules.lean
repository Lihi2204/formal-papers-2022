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

public import Papers.arxiv_2207_02273.ModifiedRotaBaxter
public import Mathlib.Algebra.DirectSum.Module

import Mathlib.Tactic.Abel

/-!
# Modified Rota–Baxter Bimodules, Semidirect Products, and Induced Structures

This module formalizes bimodules over Rota–Baxter and modified Rota–Baxter algebras, the
characteristic-zero equivalence $S = \lambda\,\mathrm{id}_M + 2Q$, direct sum and endomorphism
bimodules, the semidirect product modified Rota–Baxter algebra $A \ltimes M$, the induced
associative algebra $A_R$, and the two canonical induced $A_R$-bimodules $M_S$ and $\widetilde{M}$.

## Main declarations

- `Papers.arxiv_2207_02273.IsRotaBaxterBimodule`, `RotaBaxterBimodule`,
  `IsModifiedRotaBaxterBimodule`, `ModifiedRotaBaxterBimodule`: bimodule notions and adjoint
  bimodules over Rota–Baxter and modified Rota–Baxter algebras.
- `Papers.arxiv_2207_02273.isRotaBaxterBimodule_iff_isModifiedRotaBaxterBimodule_rbToModifiedOp`,
  `directSumBimodule`, `endBimodule`, `SemidirectProd`, `semidirectOp`, `InducedAlgebra`,
  `ModifiedRotaBaxterBimodule.inducedBimoduleMS`, `ModifiedRotaBaxterBimodule.inducedBimoduleTilde`:
  Rota–Baxter bimodule correspondence, direct sum and endomorphism bimodules, semidirect product,
  induced algebra $A_R$, and induced $A_R$-bimodules $M_S$ and $\widetilde{M}$.

## Source correspondence

- `main.tex` (`arXiv:2207.02273v1`):
  - Section 1, lines 222–227: `IsRotaBaxterBimodule`, `RotaBaxterBimodule`,
    `RotaBaxterOperator.adjointBimodule`.
  - Definition 2.4 & line 329: `IsModifiedRotaBaxterBimodule`, `ModifiedRotaBaxterBimodule`,
    `IsModifiedRotaBaxterOp.isModifiedRotaBaxterBimodule_adjoint`,
    `ModifiedRotaBaxterOp.adjointBimodule`.
  - Proposition 2.5 (lines 334–352):
    `IsRotaBaxterBimodule.isModifiedRotaBaxterBimodule_rbToModifiedOp`,
    `RotaBaxterBimodule.toModifiedRotaBaxterBimodule`,
    `isRotaBaxterBimodule_iff_isModifiedRotaBaxterBimodule_rbToModifiedOp`.
  - Proposition 2.6 (lines 355–368): `directSumBimodule`, `isModifiedRotaBaxterBimodule_directSum`,
    `ModifiedRotaBaxterBimodule.directSum`.
  - Proposition 2.7 (lines 370–399): `endBimodule`, `endTildeOp`,
    `IsModifiedRotaBaxterBimodule.endBimodule`, `ModifiedRotaBaxterBimodule.endBimodule`.
  - Proposition 2.8 (`\label{semi-mrba}`, lines 407–425): `SemidirectProd`, `ofProd`,
    `semidirectOp`, `IsModifiedRotaBaxterOp.semidirectProd`,
    `ModifiedRotaBaxterOp.semidirectProd`.
  - Proposition 2.9 (lines 429–460): `inducedMul`, `IsModifiedRotaBaxterOp.inducedMul_assoc`,
    `IsModifiedRotaBaxterOp.inducedMul_self`, `InducedAlgebra`, `toInduced`,
    `ModifiedRotaBaxterOp.induced`.
  - Proposition 2.10 (`\label{first-ar-bimod}`, lines 462–498) & Remark 2.11 (lines 500–502):
    `ModifiedRotaBaxterBimodule.inducedBimoduleMS`, `ModifiedRotaBaxterBimodule.toInducedMS`,
    `ModifiedRotaBaxterOp.adjointBimodule_inducedBimoduleMS_lsmul`,
    `ModifiedRotaBaxterOp.adjointBimodule_inducedBimoduleMS_rsmul`,
    `ModifiedRotaBaxterOp.adjointBimodule_toInducedMS_congr`.
  - Proposition 2.12 (lines 506–562): `ModifiedRotaBaxterBimodule.inducedBimoduleTilde`,
    `ModifiedRotaBaxterBimodule.toInducedTilde`.
-/

@[expose] public section

namespace Papers.arxiv_2207_02273

open scoped DirectSum

section BimodulesAndConstructions

/-- Predicate for a bimodule $(B, Q)$ over a Rota–Baxter algebra $(A, P)$ of weight $\lambda$. -/
def IsRotaBaxterBimodule {k A M : Type*} [CommSemiring k] [NonUnitalSemiring A] [Module k A]
    [AddCommMonoid M] [Module k M]
    (lam : k) (P : A →ₗ[k] A) (B : RotaBaxter.Bimodule k A M) (Q : M →ₗ[k] M) : Prop :=
  (∀ (a : A) (u : M),
    B.lsmul (P a) (Q u) = Q (B.lsmul (P a) u + B.lsmul a (Q u)) + lam • Q (B.lsmul a u)) ∧
  (∀ (u : M) (a : A),
    B.rsmul (Q u) (P a) = Q (B.rsmul (Q u) a + B.rsmul u (P a)) + lam • Q (B.rsmul u a))

lemma isRotaBaxterBimodule_def {k A M : Type*} [CommSemiring k] [NonUnitalSemiring A] [Module k A]
    [AddCommMonoid M] [Module k M]
    (lam : k) (P : A →ₗ[k] A) (B : RotaBaxter.Bimodule k A M) (Q : M →ₗ[k] M) :
    IsRotaBaxterBimodule lam P B Q =
      ((∀ (a : A) (u : M),
        B.lsmul (P a) (Q u) = Q (B.lsmul (P a) u + B.lsmul a (Q u)) + lam • Q (B.lsmul a u)) ∧
       (∀ (u : M) (a : A),
        B.rsmul (Q u) (P a) = Q (B.rsmul (Q u) a + B.rsmul u (P a)) + lam • Q (B.rsmul u a))) :=
  rfl

@[simp, grind =]
lemma isRotaBaxterBimodule_iff {k A M : Type*} [CommSemiring k] [NonUnitalSemiring A] [Module k A]
    [AddCommMonoid M] [Module k M]
    (lam : k) (P : A →ₗ[k] A) (B : RotaBaxter.Bimodule k A M) (Q : M →ₗ[k] M) :
    IsRotaBaxterBimodule lam P B Q ↔
      (∀ (a : A) (u : M),
        B.lsmul (P a) (Q u) = Q (B.lsmul (P a) u + B.lsmul a (Q u)) + lam • Q (B.lsmul a u)) ∧
      (∀ (u : M) (a : A),
        B.rsmul (Q u) (P a) = Q (B.rsmul (Q u) a + B.rsmul u (P a)) + lam • Q (B.rsmul u a)) :=
  Iff.rfl

lemma IsRotaBaxterBimodule.lsmul_op_eq {k A M : Type*} [CommSemiring k] [NonUnitalSemiring A]
    [Module k A] [AddCommMonoid M] [Module k M] {lam : k} {P : A →ₗ[k] A}
    {B : RotaBaxter.Bimodule k A M} {Q : M →ₗ[k] M}
    (hQ : IsRotaBaxterBimodule lam P B Q) (a : A) (u : M) :
    B.lsmul (P a) (Q u) = Q (B.lsmul (P a) u + B.lsmul a (Q u)) + lam • Q (B.lsmul a u) :=
  hQ.1 a u

lemma IsRotaBaxterBimodule.op_rsmul_eq {k A M : Type*} [CommSemiring k] [NonUnitalSemiring A]
    [Module k A] [AddCommMonoid M] [Module k M] {lam : k} {P : A →ₗ[k] A}
    {B : RotaBaxter.Bimodule k A M} {Q : M →ₗ[k] M}
    (hQ : IsRotaBaxterBimodule lam P B Q) (u : M) (a : A) :
    B.rsmul (Q u) (P a) = Q (B.rsmul (Q u) a + B.rsmul u (P a)) + lam • Q (B.rsmul u a) :=
  hQ.2 u a

/-- Bundled bimodule $(M, Q)$ over a Rota–Baxter algebra $(A, P)$ of weight $\lambda$. -/
@[ext]
structure RotaBaxterBimodule {k A : Type*} [CommSemiring k] [NonUnitalSemiring A] [Module k A]
    (lam : k) (P : A →ₗ[k] A) (M : Type*) [AddCommMonoid M] [Module k M]
    extends RotaBaxter.Bimodule k A M where
  /-- The $k$-linear operator $Q : M \to_k M$. -/
  op : M →ₗ[k] M
  /-- Left Rota–Baxter bimodule compatibility. -/
  lsmul_op_eq' : ∀ (a : A) (u : M),
    lsmul (P a) (op u) = op (lsmul (P a) u + lsmul a (op u)) + lam • op (lsmul a u)
  /-- Right Rota–Baxter bimodule compatibility. -/
  op_rsmul_eq' : ∀ (u : M) (a : A),
    rsmul (op u) (P a) = op (rsmul (op u) a + rsmul u (P a)) + lam • op (rsmul u a)

namespace RotaBaxterBimodule

variable {k A M : Type*} [CommSemiring k] [NonUnitalSemiring A] [Module k A]
  [AddCommMonoid M] [Module k M] {lam : k} {P : A →ₗ[k] A}

lemma lsmul_op_eq (Q : RotaBaxterBimodule lam P M) (a : A) (u : M) :
    Q.lsmul (P a) (Q.op u) =
      Q.op (Q.lsmul (P a) u + Q.lsmul a (Q.op u)) + lam • Q.op (Q.lsmul a u) := Q.lsmul_op_eq' a u

lemma op_rsmul_eq (Q : RotaBaxterBimodule lam P M) (u : M) (a : A) :
    Q.rsmul (Q.op u) (P a) =
      Q.op (Q.rsmul (Q.op u) a + Q.rsmul u (P a)) + lam • Q.op (Q.rsmul u a) := Q.op_rsmul_eq' u a

theorem isRotaBaxterBimodule (Q : RotaBaxterBimodule lam P M) :
    IsRotaBaxterBimodule lam P Q.toBimodule Q.op := ⟨Q.lsmul_op_eq', Q.op_rsmul_eq'⟩

/-- Construct a bundled `RotaBaxterBimodule` from `IsRotaBaxterBimodule`. -/
def ofIsRotaBaxterBimodule (B : RotaBaxter.Bimodule k A M) (Q : M →ₗ[k] M)
    (hQ : IsRotaBaxterBimodule lam P B Q) : RotaBaxterBimodule lam P M := ⟨B, Q, hQ.1, hQ.2⟩

@[simp, grind =]
lemma ofIsRotaBaxterBimodule_toBimodule (B : RotaBaxter.Bimodule k A M) (Q : M →ₗ[k] M)
    (hQ : IsRotaBaxterBimodule lam P B Q) : (ofIsRotaBaxterBimodule B Q hQ).toBimodule = B := rfl

@[simp, grind =]
lemma ofIsRotaBaxterBimodule_op (B : RotaBaxter.Bimodule k A M) (Q : M →ₗ[k] M)
    (hQ : IsRotaBaxterBimodule lam P B Q) : (ofIsRotaBaxterBimodule B Q hQ).op = Q := rfl

end RotaBaxterBimodule

/-- Adjoint Rota–Baxter bimodule $(A, P)$ over $(A, P)$. -/
def RotaBaxterOperator.adjointBimodule {k A : Type*} [CommSemiring k] [NonUnitalSemiring A]
    [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    {lam : k} (P : _root_.RotaBaxterOperator lam A) :
    RotaBaxterBimodule lam P.toLinearMap A :=
  RotaBaxterBimodule.ofIsRotaBaxterBimodule (RotaBaxter.Bimodule.adjoint k A) P.toLinearMap
    ⟨fun a b ↦ by
      simp only [RotaBaxter.Bimodule.adjoint_lsmul_apply,
        _root_.RotaBaxterOperator.toLinearMap_apply]
      rw [P.map_mul_map a b, map_add, map_smul],
     fun a b ↦ by
      simp only [RotaBaxter.Bimodule.adjoint_rsmul_apply,
        _root_.RotaBaxterOperator.toLinearMap_apply]
      rw [P.map_mul_map a b, map_add, map_smul]⟩

/-- Predicate for a bimodule $(B, S)$ over a modified Rota–Baxter algebra $(A, R)$ of weight
$\kappa$. -/
def IsModifiedRotaBaxterBimodule {k A M : Type*} [CommSemiring k] [NonUnitalSemiring A]
    [Module k A] [AddCommMonoid M] [Module k M]
    (κ : k) (R : A →ₗ[k] A) (B : RotaBaxter.Bimodule k A M) (S : M →ₗ[k] M) : Prop :=
  (∀ (a : A) (u : M),
    B.lsmul (R a) (S u) = S (B.lsmul (R a) u + B.lsmul a (S u)) + κ • B.lsmul a u) ∧
  (∀ (u : M) (a : A),
    B.rsmul (S u) (R a) = S (B.rsmul (S u) a + B.rsmul u (R a)) + κ • B.rsmul u a)

lemma isModifiedRotaBaxterBimodule_def {k A M : Type*} [CommSemiring k] [NonUnitalSemiring A]
    [Module k A] [AddCommMonoid M] [Module k M]
    (κ : k) (R : A →ₗ[k] A) (B : RotaBaxter.Bimodule k A M) (S : M →ₗ[k] M) :
    IsModifiedRotaBaxterBimodule κ R B S =
      ((∀ (a : A) (u : M),
        B.lsmul (R a) (S u) = S (B.lsmul (R a) u + B.lsmul a (S u)) + κ • B.lsmul a u) ∧
       (∀ (u : M) (a : A),
        B.rsmul (S u) (R a) = S (B.rsmul (S u) a + B.rsmul u (R a)) + κ • B.rsmul u a)) := rfl

@[simp, grind =]
lemma isModifiedRotaBaxterBimodule_iff {k A M : Type*} [CommSemiring k] [NonUnitalSemiring A]
    [Module k A] [AddCommMonoid M] [Module k M]
    (κ : k) (R : A →ₗ[k] A) (B : RotaBaxter.Bimodule k A M) (S : M →ₗ[k] M) :
    IsModifiedRotaBaxterBimodule κ R B S ↔
      (∀ (a : A) (u : M),
        B.lsmul (R a) (S u) = S (B.lsmul (R a) u + B.lsmul a (S u)) + κ • B.lsmul a u) ∧
      (∀ (u : M) (a : A),
        B.rsmul (S u) (R a) = S (B.rsmul (S u) a + B.rsmul u (R a)) + κ • B.rsmul u a) := Iff.rfl

lemma IsModifiedRotaBaxterBimodule.lsmul_op_eq {k A M : Type*} [CommSemiring k]
    [NonUnitalSemiring A] [Module k A] [AddCommMonoid M] [Module k M]
    {κ : k} {R : A →ₗ[k] A} {B : RotaBaxter.Bimodule k A M} {S : M →ₗ[k] M}
    (hS : IsModifiedRotaBaxterBimodule κ R B S) (a : A) (u : M) :
    B.lsmul (R a) (S u) = S (B.lsmul (R a) u + B.lsmul a (S u)) + κ • B.lsmul a u := hS.1 a u

lemma IsModifiedRotaBaxterBimodule.op_rsmul_eq {k A M : Type*} [CommSemiring k]
    [NonUnitalSemiring A] [Module k A] [AddCommMonoid M] [Module k M]
    {κ : k} {R : A →ₗ[k] A} {B : RotaBaxter.Bimodule k A M} {S : M →ₗ[k] M}
    (hS : IsModifiedRotaBaxterBimodule κ R B S) (u : M) (a : A) :
    B.rsmul (S u) (R a) = S (B.rsmul (S u) a + B.rsmul u (R a)) + κ • B.rsmul u a := hS.2 u a

/-- Bundled bimodule $(M, S)$ over a modified Rota–Baxter algebra $(A, R)$ of weight $\kappa$. -/
@[ext]
structure ModifiedRotaBaxterBimodule {k A : Type*} [CommSemiring k] [NonUnitalSemiring A]
    [Module k A] (κ : k) (R : A →ₗ[k] A) (M : Type*) [AddCommMonoid M] [Module k M]
    extends RotaBaxter.Bimodule k A M where
  /-- The $k$-linear operator $S : M \to_k M$. -/
  op : M →ₗ[k] M
  /-- Left modified Rota–Baxter bimodule identity. -/
  lsmul_op_eq' : ∀ (a : A) (u : M),
    lsmul (R a) (op u) = op (lsmul (R a) u + lsmul a (op u)) + κ • lsmul a u
  /-- Right modified Rota–Baxter bimodule identity. -/
  op_rsmul_eq' : ∀ (u : M) (a : A),
    rsmul (op u) (R a) = op (rsmul (op u) a + rsmul u (R a)) + κ • rsmul u a

namespace ModifiedRotaBaxterBimodule

variable {k A M : Type*} [CommSemiring k] [NonUnitalSemiring A] [Module k A]
  [AddCommMonoid M] [Module k M] {κ : k} {R : A →ₗ[k] A}

lemma lsmul_op_eq (S : ModifiedRotaBaxterBimodule κ R M) (a : A) (u : M) :
    S.lsmul (R a) (S.op u) = S.op (S.lsmul (R a) u + S.lsmul a (S.op u)) + κ • S.lsmul a u :=
  S.lsmul_op_eq' a u

lemma op_rsmul_eq (S : ModifiedRotaBaxterBimodule κ R M) (u : M) (a : A) :
    S.rsmul (S.op u) (R a) = S.op (S.rsmul (S.op u) a + S.rsmul u (R a)) + κ • S.rsmul u a :=
  S.op_rsmul_eq' u a

theorem isModifiedRotaBaxterBimodule (S : ModifiedRotaBaxterBimodule κ R M) :
    IsModifiedRotaBaxterBimodule κ R S.toBimodule S.op := ⟨S.lsmul_op_eq', S.op_rsmul_eq'⟩

/-- Construct a bundled `ModifiedRotaBaxterBimodule` from `IsModifiedRotaBaxterBimodule`. -/
def ofIsModifiedRotaBaxterBimodule (B : RotaBaxter.Bimodule k A M) (S : M →ₗ[k] M)
    (hS : IsModifiedRotaBaxterBimodule κ R B S) : ModifiedRotaBaxterBimodule κ R M :=
  ⟨B, S, hS.1, hS.2⟩

@[simp, grind =]
lemma ofIsModifiedRotaBaxterBimodule_toBimodule (B : RotaBaxter.Bimodule k A M) (S : M →ₗ[k] M)
    (hS : IsModifiedRotaBaxterBimodule κ R B S) :
    (ofIsModifiedRotaBaxterBimodule B S hS).toBimodule = B := rfl

@[simp, grind =]
lemma ofIsModifiedRotaBaxterBimodule_lsmul (B : RotaBaxter.Bimodule k A M) (S : M →ₗ[k] M)
    (hS : IsModifiedRotaBaxterBimodule κ R B S) :
    (ofIsModifiedRotaBaxterBimodule B S hS).lsmul = B.lsmul := rfl

@[simp, grind =]
lemma ofIsModifiedRotaBaxterBimodule_rsmul (B : RotaBaxter.Bimodule k A M) (S : M →ₗ[k] M)
    (hS : IsModifiedRotaBaxterBimodule κ R B S) :
    (ofIsModifiedRotaBaxterBimodule B S hS).rsmul = B.rsmul := rfl

@[simp, grind =]
lemma ofIsModifiedRotaBaxterBimodule_op (B : RotaBaxter.Bimodule k A M) (S : M →ₗ[k] M)
    (hS : IsModifiedRotaBaxterBimodule κ R B S) :
    (ofIsModifiedRotaBaxterBimodule B S hS).op = S := rfl

/-- Transport a `ModifiedRotaBaxterBimodule` across a $k$-linear equivalence $e : M \simeq_k M'$. -/
def congrLinearEquiv {M' : Type*} [AddCommMonoid M'] [Module k M']
    (S : ModifiedRotaBaxterBimodule κ R M) (e : M ≃ₗ[k] M') :
    ModifiedRotaBaxterBimodule κ R M' where
  lsmul := LinearMap.mk₂ k (fun a m' ↦ e (S.lsmul a (e.symm m')))
    (by intro a₁ a₂ m'; simp only [map_add, LinearMap.add_apply])
    (by intro c a m'; simp only [map_smul, LinearMap.smul_apply])
    (by intro a m₁ m₂; simp only [map_add])
    (by intro c a m'; simp only [map_smul])
  rsmul := LinearMap.mk₂ k (fun m' a ↦ e (S.rsmul (e.symm m') a))
    (by intro m₁ m₂ a; simp only [map_add, LinearMap.add_apply])
    (by intro c m' a; simp only [map_smul, LinearMap.smul_apply])
    (by intro m' a₁ a₂; simp only [map_add])
    (by intro c m' a; simp only [map_smul])
  lsmul_mul' a a' m' := by simp only [LinearMap.mk₂_apply, e.symm_apply_apply, S.lsmul_mul]
  rsmul_lsmul' a m' a' := by simp only [LinearMap.mk₂_apply, e.symm_apply_apply, S.rsmul_lsmul]
  rsmul_mul' m' a a' := by simp only [LinearMap.mk₂_apply, e.symm_apply_apply, S.rsmul_mul]
  op := e.toLinearMap.comp (S.op.comp e.symm.toLinearMap)
  lsmul_op_eq' a m' := by
    change e (S.lsmul (R a) (e.symm (e (S.op (e.symm m'))))) =
      e (S.op (e.symm (e (S.lsmul (R a) (e.symm m')) +
        e (S.lsmul a (e.symm (e (S.op (e.symm m')))))))) +
      κ • e (S.lsmul a (e.symm m'))
    simp only [e.symm_apply_apply, map_add, S.lsmul_op_eq, map_smul]
  op_rsmul_eq' m' a := by
    change e (S.rsmul (e.symm (e (S.op (e.symm m')))) (R a)) =
      e (S.op (e.symm (e (S.rsmul (e.symm (e (S.op (e.symm m')))) a) +
        e (S.rsmul (e.symm m') (R a))))) +
      κ • e (S.rsmul (e.symm m') a)
    simp only [e.symm_apply_apply, map_add, S.op_rsmul_eq, map_smul]

@[simp, grind =]
lemma congrLinearEquiv_lsmul_apply {M' : Type*} [AddCommMonoid M'] [Module k M']
    (S : ModifiedRotaBaxterBimodule κ R M) (e : M ≃ₗ[k] M') (a : A) (m' : M') :
    (S.congrLinearEquiv e).lsmul a m' = e (S.lsmul a (e.symm m')) := rfl

@[simp, grind =]
lemma congrLinearEquiv_rsmul_apply {M' : Type*} [AddCommMonoid M'] [Module k M']
    (S : ModifiedRotaBaxterBimodule κ R M) (e : M ≃ₗ[k] M') (m' : M') (a : A) :
    (S.congrLinearEquiv e).rsmul m' a = e (S.rsmul (e.symm m') a) := rfl

@[simp, grind =]
lemma congrLinearEquiv_op_apply {M' : Type*} [AddCommMonoid M'] [Module k M']
    (S : ModifiedRotaBaxterBimodule κ R M) (e : M ≃ₗ[k] M') (m' : M') :
    (S.congrLinearEquiv e).op m' = e (S.op (e.symm m')) := rfl

end ModifiedRotaBaxterBimodule

/-- Any modified Rota–Baxter operator $R : A \to_k A$ of weight $\kappa$ makes $(A, R)$ a modified
Rota–Baxter bimodule over itself (the adjoint bimodule). -/
theorem IsModifiedRotaBaxterOp.isModifiedRotaBaxterBimodule_adjoint {k A : Type*}
    [CommSemiring k] [NonUnitalSemiring A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A]
    {κ : k} {R : A →ₗ[k] A} (hR : IsModifiedRotaBaxterOp κ R) :
    IsModifiedRotaBaxterBimodule κ R (RotaBaxter.Bimodule.adjoint k A) R := ⟨hR, hR⟩

/-- Bundled adjoint modified Rota–Baxter bimodule $(A, R)$ over $(A, R)$. -/
def ModifiedRotaBaxterOp.adjointBimodule {k A : Type*} [CommSemiring k] [NonUnitalSemiring A]
    [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    {κ : k} (R : ModifiedRotaBaxterOp κ A) :
    ModifiedRotaBaxterBimodule κ R.toLinearMap A :=
  ModifiedRotaBaxterBimodule.ofIsModifiedRotaBaxterBimodule
    (RotaBaxter.Bimodule.adjoint k A) R.toLinearMap
    R.isModifiedRotaBaxterOp.isModifiedRotaBaxterBimodule_adjoint

/-- Left bimodule defect identity under $R = \lambda\,\mathrm{id}_A + 2P$ and
$S = \lambda\,\mathrm{id}_M + 2Q$. -/
theorem rbToModifiedOp_lsmul_defect_eq_four_smul {k A M : Type*} [CommRing k] [NonUnitalRing A]
    [Module k A] [AddCommGroup M] [Module k M]
    (lam : k) (P : A →ₗ[k] A) (B : RotaBaxter.Bimodule k A M) (Q : M →ₗ[k] M) (a : A) (u : M) :
    B.lsmul (rbToModifiedOp lam P a) (rbToModifiedOp lam Q u) -
        (rbToModifiedOp lam Q
          (B.lsmul (rbToModifiedOp lam P a) u + B.lsmul a (rbToModifiedOp lam Q u)) +
          (-(lam ^ 2)) • B.lsmul a u) =
      (4 : k) • (B.lsmul (P a) (Q u) -
        (Q (B.lsmul (P a) u + B.lsmul a (Q u)) + lam • Q (B.lsmul a u))) := by
  have h4 : (4 : k) = (2 : k) + (2 : k) := by norm_num
  simp only [rbToModifiedOp_apply, h4, add_smul, two_smul k, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_sub, neg_smul, sq, mul_smul]
  abel

/-- Right bimodule defect identity under $R = \lambda\,\mathrm{id}_A + 2P$ and
$S = \lambda\,\mathrm{id}_M + 2Q$. -/
theorem rbToModifiedOp_rsmul_defect_eq_four_smul {k A M : Type*} [CommRing k] [NonUnitalRing A]
    [Module k A] [AddCommGroup M] [Module k M]
    (lam : k) (P : A →ₗ[k] A) (B : RotaBaxter.Bimodule k A M) (Q : M →ₗ[k] M) (u : M) (a : A) :
    B.rsmul (rbToModifiedOp lam Q u) (rbToModifiedOp lam P a) -
        (rbToModifiedOp lam Q
          (B.rsmul (rbToModifiedOp lam Q u) a + B.rsmul u (rbToModifiedOp lam P a)) +
          (-(lam ^ 2)) • B.rsmul u a) =
      (4 : k) • (B.rsmul (Q u) (P a) -
        (Q (B.rsmul (Q u) a + B.rsmul u (P a)) + lam • Q (B.rsmul u a))) := by
  have h4 : (4 : k) = (2 : k) + (2 : k) := by norm_num
  simp only [rbToModifiedOp_apply, h4, add_smul, two_smul k, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_sub, neg_smul, sq, mul_smul]
  abel

/-- If $(M, Q)$ is a bimodule over $(A, P)$ of weight $\lambda$, then
$(M, \lambda\,\mathrm{id}_M + 2Q)$ is a bimodule over $(A, \lambda\,\mathrm{id}_A + 2P)$ of weight
$-\lambda^2$. -/
theorem IsRotaBaxterBimodule.isModifiedRotaBaxterBimodule_rbToModifiedOp {k A M : Type*}
    [CommRing k] [NonUnitalRing A] [Module k A] [AddCommGroup M] [Module k M]
    {lam : k} {P : A →ₗ[k] A} {B : RotaBaxter.Bimodule k A M} {Q : M →ₗ[k] M}
    (hQ : IsRotaBaxterBimodule lam P B Q) :
    IsModifiedRotaBaxterBimodule (-(lam ^ 2)) (rbToModifiedOp lam P) B (rbToModifiedOp lam Q) :=
  ⟨fun a u ↦ sub_eq_zero.mp <| by
    rw [rbToModifiedOp_lsmul_defect_eq_four_smul, hQ.lsmul_op_eq a u, sub_self, smul_zero],
   fun u a ↦ sub_eq_zero.mp <| by
    rw [rbToModifiedOp_rsmul_defect_eq_four_smul, hQ.op_rsmul_eq u a, sub_self, smul_zero]⟩

/-- Bundled conversion from a bimodule $(M, Q)$ over $(A, P)$ of weight $\lambda$ to
$(M, \lambda\,\mathrm{id}_M + 2Q)$ over $(A, \lambda\,\mathrm{id}_A + 2P)$ of weight
$-\lambda^2$. -/
def RotaBaxterBimodule.toModifiedRotaBaxterBimodule {k A M₀ : Type*} [CommRing k]
    [NonUnitalRing A] [Module k A] [AddCommGroup M₀] [Module k M₀]
    {lam : k} (P : _root_.RotaBaxterOperator lam A) (M : RotaBaxterBimodule lam P.toLinearMap M₀) :
    ModifiedRotaBaxterBimodule (-(lam ^ 2)) (rbToModifiedOp lam P.toLinearMap) M₀ :=
  ModifiedRotaBaxterBimodule.ofIsModifiedRotaBaxterBimodule
    M.toBimodule (rbToModifiedOp lam M.op)
    M.isRotaBaxterBimodule.isModifiedRotaBaxterBimodule_rbToModifiedOp

@[simp, grind =]
lemma RotaBaxterBimodule.toModifiedRotaBaxterBimodule_toBimodule {k A M₀ : Type*} [CommRing k]
    [NonUnitalRing A] [Module k A] [AddCommGroup M₀] [Module k M₀]
    {lam : k} (P : _root_.RotaBaxterOperator lam A) (M : RotaBaxterBimodule lam P.toLinearMap M₀) :
    (M.toModifiedRotaBaxterBimodule P).toBimodule = M.toBimodule := rfl

@[simp, grind =]
lemma RotaBaxterBimodule.toModifiedRotaBaxterBimodule_op {k A M₀ : Type*} [CommRing k]
    [NonUnitalRing A] [Module k A] [AddCommGroup M₀] [Module k M₀]
    {lam : k} (P : _root_.RotaBaxterOperator lam A) (M : RotaBaxterBimodule lam P.toLinearMap M₀) :
    (M.toModifiedRotaBaxterBimodule P).op = rbToModifiedOp lam M.op := rfl

/-- Over a field $k$ of characteristic $0$, $(B, Q)$ is a Rota–Baxter bimodule of weight $\lambda$
over $(A, P)$ if and only if $(B, \lambda\,\mathrm{id}_M + 2Q)$ is a modified Rota–Baxter bimodule
of weight $-\lambda^2$ over $(A, \lambda\,\mathrm{id}_A + 2P)$. -/
theorem isRotaBaxterBimodule_iff_isModifiedRotaBaxterBimodule_rbToModifiedOp {k A M : Type*}
    [Field k] [CharZero k] [NonUnitalRing A] [Module k A] [AddCommGroup M] [Module k M]
    (lam : k) (P : A →ₗ[k] A) (B : RotaBaxter.Bimodule k A M) (Q : M →ₗ[k] M) :
    IsRotaBaxterBimodule lam P B Q ↔
      IsModifiedRotaBaxterBimodule (-(lam ^ 2)) (rbToModifiedOp lam P) B
        (rbToModifiedOp lam Q) := by
  refine ⟨IsRotaBaxterBimodule.isModifiedRotaBaxterBimodule_rbToModifiedOp, fun hS ↦ ?_⟩
  have h4 : (4 : k) ≠ 0 := by norm_num
  refine ⟨fun a u ↦ ?_, fun u a ↦ ?_⟩
  · have hdef := rbToModifiedOp_lsmul_defect_eq_four_smul lam P B Q a u
    rw [hS.1 a u, sub_self] at hdef
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdef.symm).resolve_left h4)
  · have hdef := rbToModifiedOp_rsmul_defect_eq_four_smul lam P B Q u a
    rw [hS.2 u a, sub_self] at hdef
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdef.symm).resolve_left h4)

/-- Componentwise associative $A$-bimodule structure on $\bigoplus_{i \in \iota} M_i$. -/
def directSumBimodule {k A ι : Type*} [CommSemiring k] [NonUnitalSemiring A] [Module k A]
    {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module k (M i)]
    (B : ∀ i : ι, RotaBaxter.Bimodule k A (M i)) :
    RotaBaxter.Bimodule k A (⨁ i, M i) :=
  RotaBaxter.Bimodule.ofIsBimodulePair
    (LinearMap.mk₂ k (fun a x ↦ DirectSum.lmap (fun i ↦ (B i).lsmul a) x)
      (by intro a₁ a₂ x; apply DFinsupp.ext; intro i
          change (B i).lsmul (a₁ + a₂) (x i) = (B i).lsmul a₁ (x i) + (B i).lsmul a₂ (x i)
          rw [map_add, LinearMap.add_apply])
      (by intro c a x; apply DFinsupp.ext; intro i
          change (B i).lsmul (c • a) (x i) = c • (B i).lsmul a (x i)
          rw [map_smul, LinearMap.smul_apply])
      (by intro a x₁ x₂; exact map_add _ x₁ x₂)
      (by intro c a x; exact map_smul _ c x))
    (LinearMap.mk₂ k (fun x a ↦ DirectSum.lmap (fun i ↦ (B i).rsmul.flip a) x)
      (by intro x₁ x₂ a; exact map_add _ x₁ x₂)
      (by intro c x a; exact map_smul _ c x)
      (by intro x a₁ a₂; apply DFinsupp.ext; intro i
          change (B i).rsmul (x i) (a₁ + a₂) = (B i).rsmul (x i) a₁ + (B i).rsmul (x i) a₂
          rw [map_add])
      (by intro c x a; apply DFinsupp.ext; intro i
          change (B i).rsmul (x i) (c • a) = c • (B i).rsmul (x i) a
          rw [map_smul]))
    ⟨fun a a' x ↦ DFinsupp.ext fun i ↦ by
      simp only [LinearMap.mk₂_apply, DirectSum.lmap_apply, (B i).lsmul_mul],
     fun a x a' ↦ DFinsupp.ext fun i ↦ by
      simp only [LinearMap.mk₂_apply, DirectSum.lmap_apply, LinearMap.flip_apply,
        (B i).rsmul_lsmul],
     fun x a a' ↦ DFinsupp.ext fun i ↦ by
      simp only [LinearMap.mk₂_apply, DirectSum.lmap_apply, LinearMap.flip_apply, (B i).rsmul_mul]⟩

@[simp, grind =]
lemma directSumBimodule_lsmul_apply {k A ι : Type*} [CommSemiring k] [NonUnitalSemiring A]
    [Module k A] {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module k (M i)]
    (B : ∀ i : ι, RotaBaxter.Bimodule k A (M i)) (a : A) (x : ⨁ i, M i) (i : ι) :
    (directSumBimodule B).lsmul a x i = (B i).lsmul a (x i) := rfl

@[simp, grind =]
lemma directSumBimodule_rsmul_apply {k A ι : Type*} [CommSemiring k] [NonUnitalSemiring A]
    [Module k A] {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module k (M i)]
    (B : ∀ i : ι, RotaBaxter.Bimodule k A (M i)) (x : ⨁ i, M i) (a : A) (i : ι) :
    (directSumBimodule B).rsmul x a i = (B i).rsmul (x i) a := rfl

/-- Direct sum of a family of modified Rota–Baxter bimodules over $(A, R)$. -/
theorem isModifiedRotaBaxterBimodule_directSum {k A ι : Type*} [CommSemiring k]
    [NonUnitalSemiring A] [Module k A] {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module k (M i)] {κ : k} {R : A →ₗ[k] A}
    {B : ∀ i : ι, RotaBaxter.Bimodule k A (M i)} {S : ∀ i : ι, M i →ₗ[k] M i}
    (hS : ∀ i : ι, IsModifiedRotaBaxterBimodule κ R (B i) (S i)) :
    IsModifiedRotaBaxterBimodule κ R (directSumBimodule B) (DirectSum.lmap S) :=
  ⟨fun a x ↦ DFinsupp.ext fun i ↦ by
    change (B i).lsmul (R a) (S i (x i)) =
      S i ((B i).lsmul (R a) (x i) + (B i).lsmul a (S i (x i))) + κ • (B i).lsmul a (x i)
    exact (hS i).lsmul_op_eq a (x i),
   fun x a ↦ DFinsupp.ext fun i ↦ by
    change (B i).rsmul (S i (x i)) (R a) =
      S i ((B i).rsmul (S i (x i)) a + (B i).rsmul (x i) (R a)) + κ • (B i).rsmul (x i) a
    exact (hS i).op_rsmul_eq (x i) a⟩

/-- Bundled direct sum of a family of modified Rota–Baxter bimodules over $(A, R)$. -/
def ModifiedRotaBaxterBimodule.directSum {k A ι : Type*} [CommSemiring k] [NonUnitalSemiring A]
    [Module k A] {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module k (M i)]
    {κ : k} {R : A →ₗ[k] A} (S : ∀ i : ι, ModifiedRotaBaxterBimodule κ R (M i)) :
    ModifiedRotaBaxterBimodule κ R (⨁ i, M i) :=
  ModifiedRotaBaxterBimodule.ofIsModifiedRotaBaxterBimodule
    (directSumBimodule fun i ↦ (S i).toBimodule)
    (DirectSum.lmap fun i ↦ (S i).op)
    (isModifiedRotaBaxterBimodule_directSum fun i ↦ (S i).isModifiedRotaBaxterBimodule)

@[simp, grind =]
lemma ModifiedRotaBaxterBimodule.directSum_op_apply {k A ι : Type*} [CommSemiring k]
    [NonUnitalSemiring A] [Module k A] {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module k (M i)] {κ : k} {R : A →ₗ[k] A}
    (S : ∀ i : ι, ModifiedRotaBaxterBimodule κ R (M i)) (x : ⨁ i, M i) (i : ι) :
    (ModifiedRotaBaxterBimodule.directSum S).op x i = (S i).op (x i) := rfl

/-- Associative $A$-bimodule structure on $\mathrm{End}_k(M) = (M \to_k M)$ with
$(a \odot f)(u) = f(u \cdot a)$ and $(f \odot a)(u) = f(a \cdot u)$. -/
def endBimodule {k A M : Type*} [CommSemiring k] [NonUnitalSemiring A] [Module k A]
    [AddCommMonoid M] [Module k M] (B : RotaBaxter.Bimodule k A M) :
    RotaBaxter.Bimodule k A (M →ₗ[k] M) :=
  RotaBaxter.Bimodule.ofIsBimodulePair
    (LinearMap.mk₂ k (fun a f ↦ f.comp (B.rsmul.flip a))
      (by intro a₁ a₂ f; ext u; simp only [LinearMap.comp_apply, LinearMap.flip_apply, map_add,
        LinearMap.add_apply])
      (by intro c a f; ext u; simp only [LinearMap.comp_apply, LinearMap.flip_apply, map_smul,
        LinearMap.smul_apply])
      (by intro _ _ _; ext; rfl)
      (by intro _ _ _; ext; rfl))
    (LinearMap.mk₂ k (fun f a ↦ f.comp (B.lsmul a))
      (by intro _ _ _; ext; rfl)
      (by intro _ _ _; ext; rfl)
      (by intro f a₁ a₂; ext u; simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply])
      (by intro c f a; ext u; simp only [LinearMap.comp_apply, map_smul, LinearMap.smul_apply]))
    ⟨fun a a' f ↦ LinearMap.ext fun u ↦ by
      simp only [LinearMap.mk₂_apply, LinearMap.comp_apply, LinearMap.flip_apply, B.rsmul_mul],
     fun a f a' ↦ LinearMap.ext fun u ↦ by
      simp only [LinearMap.mk₂_apply, LinearMap.comp_apply, LinearMap.flip_apply, B.rsmul_lsmul],
     fun f a a' ↦ LinearMap.ext fun u ↦ by
      simp only [LinearMap.mk₂_apply, LinearMap.comp_apply, B.lsmul_mul]⟩

@[simp, grind =]
lemma endBimodule_lsmul_apply {k A M : Type*} [CommSemiring k] [NonUnitalSemiring A] [Module k A]
    [AddCommMonoid M] [Module k M] (B : RotaBaxter.Bimodule k A M) (a : A) (f : M →ₗ[k] M)
    (u : M) : (endBimodule B).lsmul a f u = f (B.rsmul u a) := rfl

@[simp, grind =]
lemma endBimodule_rsmul_apply {k A M : Type*} [CommSemiring k] [NonUnitalSemiring A] [Module k A]
    [AddCommMonoid M] [Module k M] (B : RotaBaxter.Bimodule k A M) (f : M →ₗ[k] M) (a : A)
    (u : M) : (endBimodule B).rsmul f a u = f (B.lsmul a u) := rfl

/-- Endomorphism operator $\widetilde{S} : \mathrm{End}_k(M) \to_k \mathrm{End}_k(M)$ given by
$\widetilde{S}(f) = - f \circ S$. -/
def endTildeOp {k M : Type*} [CommRing k] [AddCommGroup M] [Module k M] (S : M →ₗ[k] M) :
    (M →ₗ[k] M) →ₗ[k] (M →ₗ[k] M) :=
  -LinearMap.llcomp k M M M |>.flip S

@[simp, grind =]
lemma endTildeOp_apply {k M : Type*} [CommRing k] [AddCommGroup M] [Module k M]
    (S f : M →ₗ[k] M) (u : M) : endTildeOp S f u = -f (S u) := rfl

/-- If $(M, S)$ is a modified Rota–Baxter bimodule over $(A, R)$, then $(\mathrm{End}_k(M),
\widetilde{S})$ is a modified Rota–Baxter bimodule over $(A, R)$. -/
theorem IsModifiedRotaBaxterBimodule.endBimodule {k A M : Type*} [CommRing k] [NonUnitalRing A]
    [Module k A] [AddCommGroup M] [Module k M]
    {κ : k} {R : A →ₗ[k] A} {B : RotaBaxter.Bimodule k A M} {S : M →ₗ[k] M}
    (hS : IsModifiedRotaBaxterBimodule κ R B S) :
    IsModifiedRotaBaxterBimodule κ R (Papers.arxiv_2207_02273.endBimodule B) (endTildeOp S) := by
  refine ⟨fun a f ↦ LinearMap.ext fun u ↦ ?_, fun f a ↦ LinearMap.ext fun u ↦ ?_⟩
  · simp only [endBimodule_lsmul_apply, endTildeOp_apply, LinearMap.add_apply,
      LinearMap.smul_apply]
    have hf := congrArg f (hS.op_rsmul_eq u a)
    simp only [map_add, map_smul] at hf
    rw [neg_add]
    exact eq_add_of_sub_eq (by rw [hf]; abel)
  · simp only [endBimodule_rsmul_apply, endTildeOp_apply, LinearMap.add_apply,
      LinearMap.smul_apply]
    have hf := congrArg f (hS.lsmul_op_eq a u)
    simp only [map_add, map_smul] at hf
    rw [neg_add]
    exact eq_add_of_sub_eq (by rw [hf]; abel)

/-- Bundled endomorphism modified Rota–Baxter bimodule $(\mathrm{End}_k(M), \widetilde{S})$. -/
def ModifiedRotaBaxterBimodule.endBimodule {k A M₀ : Type*} [CommRing k] [NonUnitalRing A]
    [Module k A] [AddCommGroup M₀] [Module k M₀]
    {κ : k} {R : A →ₗ[k] A} (M : ModifiedRotaBaxterBimodule κ R M₀) :
    ModifiedRotaBaxterBimodule κ R (M₀ →ₗ[k] M₀) :=
  ModifiedRotaBaxterBimodule.ofIsModifiedRotaBaxterBimodule
    (Papers.arxiv_2207_02273.endBimodule M.toBimodule)
    (endTildeOp M.op) M.isModifiedRotaBaxterBimodule.endBimodule

end BimodulesAndConstructions

section SemidirectProduct

/-- Semidirect product algebra carrier $A \ltimes M$ associated to an $A$-bimodule $B$ on $M$. -/
def SemidirectProd {k A M : Type*} [CommRing k] [NonUnitalRing A] [Module k A]
    [AddCommGroup M] [Module k M] (_B : RotaBaxter.Bimodule k A M) : Type _ := A × M

/-- Canonical equivalence between $A \times M$ and `SemidirectProd B`. -/
def ofProd {k A M : Type*} [CommRing k] [NonUnitalRing A] [Module k A]
    [AddCommGroup M] [Module k M] (B : RotaBaxter.Bimodule k A M) :
    A × M ≃ SemidirectProd B := Equiv.refl (A × M)

namespace SemidirectProd

variable {k A M : Type*} [CommRing k] [NonUnitalRing A] [Module k A]
  [AddCommGroup M] [Module k M] (B : RotaBaxter.Bimodule k A M)

instance instAddCommGroup : AddCommGroup (SemidirectProd B) :=
  inferInstanceAs (AddCommGroup (A × M))

instance instModule : Module k (SemidirectProd B) :=
  inferInstanceAs (Module k (A × M))

@[simp, grind =] lemma ofProd_symm_ofProd (p : A × M) : (ofProd B).symm (ofProd B p) = p := rfl
@[simp, grind =] lemma ofProd_ofProd_symm (x : SemidirectProd B) :
    ofProd B ((ofProd B).symm x) = x := rfl
@[simp, grind =] lemma ofProd_zero : ofProd B (0, 0) = 0 := rfl
@[simp, grind =] lemma ofProd_symm_zero : (ofProd B).symm 0 = (0, 0) := rfl
@[simp, grind =] lemma ofProd_add (p q : A × M) :
    ofProd B (p + q) = ofProd B p + ofProd B q := rfl
@[simp, grind =] lemma ofProd_symm_add (x y : SemidirectProd B) :
    (ofProd B).symm (x + y) = (ofProd B).symm x + (ofProd B).symm y := rfl
@[simp, grind =] lemma ofProd_neg (p : A × M) : ofProd B (-p) = -ofProd B p := rfl
@[simp, grind =] lemma ofProd_symm_neg (x : SemidirectProd B) :
    (ofProd B).symm (-x) = -(ofProd B).symm x := rfl
@[simp, grind =] lemma ofProd_sub (p q : A × M) :
    ofProd B (p - q) = ofProd B p - ofProd B q := rfl
@[simp, grind =] lemma ofProd_symm_sub (x y : SemidirectProd B) :
    (ofProd B).symm (x - y) = (ofProd B).symm x - (ofProd B).symm y := rfl
@[simp, grind =] lemma ofProd_smul (c : k) (p : A × M) :
    ofProd B (c • p) = c • ofProd B p := rfl
@[simp, grind =] lemma ofProd_symm_smul (c : k) (x : SemidirectProd B) :
    (ofProd B).symm (c • x) = c • (ofProd B).symm x := rfl

instance instMul : Mul (SemidirectProd B) where
  mul x y :=
    ofProd B (((ofProd B).symm x).1 * ((ofProd B).symm y).1,
      B.lsmul ((ofProd B).symm x).1 ((ofProd B).symm y).2 +
        B.rsmul ((ofProd B).symm x).2 ((ofProd B).symm y).1)

@[simp, grind =]
lemma ofProd_mul (a b : A) (u v : M) :
    ofProd B (a, u) * ofProd B (b, v) = ofProd B (a * b, B.lsmul a v + B.rsmul u b) := rfl

@[simp, grind =]
lemma ofProd_symm_mul (x y : SemidirectProd B) :
    (ofProd B).symm (x * y) =
      (((ofProd B).symm x).1 * ((ofProd B).symm y).1,
       B.lsmul ((ofProd B).symm x).1 ((ofProd B).symm y).2 +
         B.rsmul ((ofProd B).symm x).2 ((ofProd B).symm y).1) := rfl

instance instNonUnitalRing : NonUnitalRing (SemidirectProd B) where
  __ := instAddCommGroup B
  __ := instMul B
  left_distrib x y z := by
    apply (ofProd B).symm.injective
    simp only [ofProd_symm_mul, ofProd_symm_add, Prod.fst_add, Prod.snd_add, mul_add, map_add,
      Prod.mk_add_mk]
    exact Prod.ext rfl (by abel_nf)
  right_distrib x y z := by
    apply (ofProd B).symm.injective
    simp only [ofProd_symm_mul, ofProd_symm_add, Prod.fst_add, Prod.snd_add, add_mul, map_add,
      LinearMap.add_apply, Prod.mk_add_mk]
    exact Prod.ext rfl (by abel_nf)
  zero_mul x := by
    apply (ofProd B).symm.injective
    simp only [ofProd_symm_mul, ofProd_symm_zero, zero_mul, map_zero, LinearMap.zero_apply,
      add_zero]
  mul_zero x := by
    apply (ofProd B).symm.injective
    simp only [ofProd_symm_mul, ofProd_symm_zero, mul_zero, map_zero, add_zero]
  mul_assoc x y z := by
    apply (ofProd B).symm.injective
    simp only [ofProd_symm_mul, mul_assoc, B.lsmul_mul, map_add, LinearMap.add_apply,
      B.rsmul_lsmul, B.rsmul_mul]
    exact Prod.ext rfl (by abel_nf)

instance instIsScalarTower [IsScalarTower k A A] :
    IsScalarTower k (SemidirectProd B) (SemidirectProd B) where
  smul_assoc c x y := by
    apply (ofProd B).symm.injective
    change (ofProd B).symm ((c • x) * y) = c • (ofProd B).symm (x * y)
    simp only [ofProd_symm_mul, ofProd_symm_smul, Prod.smul_fst, Prod.smul_snd, smul_mul_assoc,
      map_smul, LinearMap.smul_apply, Prod.smul_mk, smul_add]

instance instSMulCommClass [SMulCommClass k A A] :
    SMulCommClass k (SemidirectProd B) (SemidirectProd B) where
  smul_comm c x y := by
    apply (ofProd B).symm.injective
    change c • (ofProd B).symm (x * y) = (ofProd B).symm (x * (c • y))
    simp only [ofProd_symm_mul, ofProd_symm_smul, Prod.smul_fst, Prod.smul_snd, mul_smul_comm,
      map_smul, Prod.smul_mk, smul_add]

end SemidirectProd

/-- Direct sum operator $R \oplus S : A \ltimes M \to_k A \ltimes M$. -/
def semidirectOp {k A M : Type*} [CommRing k] [NonUnitalRing A] [Module k A]
    [AddCommGroup M] [Module k M]
    (B : RotaBaxter.Bimodule k A M) (R : A →ₗ[k] A) (S : M →ₗ[k] M) :
    SemidirectProd B →ₗ[k] SemidirectProd B where
  toFun x := ofProd B (R ((ofProd B).symm x).1, S ((ofProd B).symm x).2)
  map_add' x y := by
    apply (ofProd B).symm.injective
    simp only [SemidirectProd.ofProd_symm_add, SemidirectProd.ofProd_symm_ofProd, Prod.fst_add,
      Prod.snd_add, map_add, Prod.mk_add_mk]
  map_smul' c x := by
    apply (ofProd B).symm.injective
    simp only [SemidirectProd.ofProd_symm_smul, SemidirectProd.ofProd_symm_ofProd, Prod.smul_fst,
      Prod.smul_snd, map_smul, RingHom.id_apply, Prod.smul_mk]

@[simp, grind =]
lemma semidirectOp_ofProd {k A M : Type*} [CommRing k] [NonUnitalRing A] [Module k A]
    [AddCommGroup M] [Module k M]
    (B : RotaBaxter.Bimodule k A M) (R : A →ₗ[k] A) (S : M →ₗ[k] M) (a : A) (u : M) :
    semidirectOp B R S (ofProd B (a, u)) = ofProd B (R a, S u) := rfl

/-- If $(A, R)$ is a modified Rota–Baxter algebra of weight $\kappa$ and $(M, S)$ is a bimodule
over $(A, R)$, then $(A \ltimes M, R \oplus S)$ is a modified Rota–Baxter algebra of weight
$\kappa$. -/
theorem IsModifiedRotaBaxterOp.semidirectProd {k A M : Type*} [CommRing k] [NonUnitalRing A]
    [Module k A] [AddCommGroup M] [Module k M]
    {κ : k} {R : A →ₗ[k] A} {B : RotaBaxter.Bimodule k A M} {S : M →ₗ[k] M}
    (hR : IsModifiedRotaBaxterOp κ R) (hS : IsModifiedRotaBaxterBimodule κ R B S) :
    IsModifiedRotaBaxterOp κ (semidirectOp B R S) := by
  intro x y
  apply (ofProd B).symm.injective
  rcases x with ⟨a, u⟩
  rcases y with ⟨b, v⟩
  change (ofProd B).symm (semidirectOp B R S (ofProd B (a, u)) *
      semidirectOp B R S (ofProd B (b, v))) =
    (ofProd B).symm (semidirectOp B R S
        (semidirectOp B R S (ofProd B (a, u)) * ofProd B (b, v) +
          ofProd B (a, u) * semidirectOp B R S (ofProd B (b, v))) +
      κ • (ofProd B (a, u) * ofProd B (b, v)))
  simp only [semidirectOp_ofProd, SemidirectProd.ofProd_mul, ← SemidirectProd.ofProd_add,
    ← SemidirectProd.ofProd_smul, SemidirectProd.ofProd_symm_ofProd, Prod.mk_add_mk, Prod.smul_mk]
  ext
  · exact hR.map_mul_map a b
  · rw [hS.lsmul_op_eq a v, hS.op_rsmul_eq u b]
    simp only [map_add, smul_add]; abel

/-- Bundled semidirect product modified Rota–Baxter operator $R \oplus S$ on $A \ltimes M$. -/
def ModifiedRotaBaxterOp.semidirectProd {k A M₀ : Type*} [CommRing k] [NonUnitalRing A]
    [Module k A] [AddCommGroup M₀] [Module k M₀]
    {κ : k} (R : ModifiedRotaBaxterOp κ A) (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) :
    ModifiedRotaBaxterOp κ (SemidirectProd M.toBimodule) :=
  ModifiedRotaBaxterOp.ofIsModifiedRotaBaxterOp
    (semidirectOp M.toBimodule R.toLinearMap M.op)
    (R.isModifiedRotaBaxterOp.semidirectProd M.isModifiedRotaBaxterBimodule)

end SemidirectProduct

section InducedAlgebraAndBimodules

/-- Induced $k$-bilinear multiplication $a *_R b = R(a) b + a R(b)$. -/
def inducedMul {k A : Type*} [CommSemiring k] [NonUnitalSemiring A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A] (R : A →ₗ[k] A) :
    A →ₗ[k] A →ₗ[k] A :=
  LinearMap.mk₂ k (fun a b ↦ R a * b + a * R b)
    (by intro a₁ a₂ b; simp only [map_add, add_mul]; abel)
    (by intro c a b; simp only [map_smul, smul_mul_assoc, smul_add])
    (by intro a b₁ b₂; simp only [map_add, mul_add]; abel)
    (by intro c a b; simp only [map_smul, mul_smul_comm, smul_add])

lemma inducedMul_def {k A : Type*} [CommSemiring k] [NonUnitalSemiring A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A] (R : A →ₗ[k] A) (a b : A) :
    inducedMul R a b = R a * b + a * R b := rfl

@[simp, grind =]
lemma inducedMul_apply {k A : Type*} [CommSemiring k] [NonUnitalSemiring A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A] (R : A →ₗ[k] A) (a b : A) :
    inducedMul R a b = R a * b + a * R b := rfl

/-- If $R$ is a modified Rota–Baxter operator of weight $\kappa$, then
$R(a *_R b) = R(a) R(b) - \kappa \cdot (a b)$. -/
theorem IsModifiedRotaBaxterOp.map_inducedMul {k A : Type*} [CommRing k] [NonUnitalRing A]
    [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    {κ : k} {R : A →ₗ[k] A} (hR : IsModifiedRotaBaxterOp κ R) (a b : A) :
    R (inducedMul R a b) = R a * R b - κ • (a * b) := by
  rw [inducedMul_apply, eq_sub_iff_add_eq, ← hR.map_mul_map a b]

/-- Associativity of $a *_R b = R(a) b + a R(b)$ for a modified Rota–Baxter operator $R$. -/
theorem IsModifiedRotaBaxterOp.inducedMul_assoc {k A : Type*} [CommRing k] [NonUnitalRing A]
    [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    {κ : k} {R : A →ₗ[k] A} (hR : IsModifiedRotaBaxterOp κ R) (a b c : A) :
    inducedMul R (inducedMul R a b) c = inducedMul R a (inducedMul R b c) := by
  calc inducedMul R (inducedMul R a b) c
      = R (inducedMul R a b) * c + (R a * b + a * R b) * R c := rfl
    _ = (R a * R b - κ • (a * b)) * c + (R a * b + a * R b) * R c := by rw [hR.map_inducedMul]
    _ = R a * (R b * c + b * R c) + a * (R b * R c - κ • (b * c)) := by
        simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc]
        abel
    _ = R a * inducedMul R b c + a * R (inducedMul R b c) := by rw [← hR.map_inducedMul]; rfl
    _ = inducedMul R a (inducedMul R b c) := rfl

/-- Modified Rota–Baxter identity for $R$ with respect to its induced multiplication $*_R$. -/
theorem IsModifiedRotaBaxterOp.inducedMul_self {k A : Type*} [CommSemiring k]
    [NonUnitalSemiring A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    {κ : k} {R : A →ₗ[k] A} (hR : IsModifiedRotaBaxterOp κ R) (a b : A) :
    inducedMul R (R a) (R b) =
      R (inducedMul R (R a) b + inducedMul R a (R b)) + κ • inducedMul R a b := by
  calc inducedMul R (R a) (R b)
      = R (R a) * R b + R a * R (R b) := rfl
    _ = (R (R (R a) * b + R a * R b) + κ • (R a * b)) +
          (R (R a * R b + a * R (R b)) + κ • (a * R b)) := by
        rw [hR.map_mul_map (R a) b, hR.map_mul_map a (R b)]
    _ = R (inducedMul R (R a) b + inducedMul R a (R b)) + κ • inducedMul R a b := by
        simp only [inducedMul_apply, map_add, smul_add]; ac_rfl

/-- Carrier of the induced associative algebra $A_R$ equipped with $a *_R b = R(a) b + a R(b)$. -/
def InducedAlgebra {k A : Type*} [CommRing k] [NonUnitalRing A] [Module k A]
    {κ : k} (_R : ModifiedRotaBaxterOp κ A) : Type _ := A

instance instAddCommGroupInducedAlgebra {k A : Type*} [CommRing k] [NonUnitalRing A] [Module k A]
    {κ : k} (R : ModifiedRotaBaxterOp κ A) : AddCommGroup (InducedAlgebra R) :=
  inferInstanceAs (AddCommGroup A)

instance instModuleInducedAlgebra {k A : Type*} [CommRing k] [NonUnitalRing A] [Module k A]
    {κ : k} (R : ModifiedRotaBaxterOp κ A) : Module k (InducedAlgebra R) :=
  inferInstanceAs (Module k A)

/-- Canonical $k$-linear equivalence between $A$ and $A_R$. -/
def toInduced {k A : Type*} [CommRing k] [NonUnitalRing A] [Module k A]
    {κ : k} (R : ModifiedRotaBaxterOp κ A) : A ≃ₗ[k] InducedAlgebra R :=
  LinearEquiv.refl k A

@[simp, grind =]
lemma toInduced_symm_toInduced {k A : Type*} [CommRing k] [NonUnitalRing A] [Module k A]
    {κ : k} (R : ModifiedRotaBaxterOp κ A) (a : A) :
    (toInduced R).symm (toInduced R a) = a := rfl

@[simp, grind =]
lemma toInduced_toInduced_symm {k A : Type*} [CommRing k] [NonUnitalRing A] [Module k A]
    {κ : k} (R : ModifiedRotaBaxterOp κ A) (x : InducedAlgebra R) :
    toInduced R ((toInduced R).symm x) = x := rfl

instance instMulInducedAlgebra {k A : Type*} [CommRing k] [NonUnitalRing A] [Module k A]
    {κ : k} (R : ModifiedRotaBaxterOp κ A) : Mul (InducedAlgebra R) where
  mul x y :=
    toInduced R (R ((toInduced R).symm x) * (toInduced R).symm y +
      (toInduced R).symm x * R ((toInduced R).symm y))

@[simp, grind =]
lemma toInduced_mul {k A : Type*} [CommRing k] [NonUnitalRing A] [Module k A]
    {κ : k} (R : ModifiedRotaBaxterOp κ A) (a b : A) :
    toInduced R a * toInduced R b = toInduced R (R a * b + a * R b) := rfl

@[simp, grind =]
lemma toInduced_symm_mul {k A : Type*} [CommRing k] [NonUnitalRing A] [Module k A]
    {κ : k} (R : ModifiedRotaBaxterOp κ A) (x y : InducedAlgebra R) :
    (toInduced R).symm (x * y) =
      R ((toInduced R).symm x) * (toInduced R).symm y +
        (toInduced R).symm x * R ((toInduced R).symm y) := rfl

section InducedRingInstances

variable {k A : Type*} [CommRing k] [NonUnitalRing A] [Module k A]
  [IsScalarTower k A A] [SMulCommClass k A A] {κ : k} (R : ModifiedRotaBaxterOp κ A)

instance instNonUnitalRingInducedAlgebra : NonUnitalRing (InducedAlgebra R) where
  __ := instAddCommGroupInducedAlgebra R
  __ := instMulInducedAlgebra R
  left_distrib x y z := by
    apply (toInduced R).symm.injective
    simp only [map_add, toInduced_symm_mul, mul_add]; abel
  right_distrib x y z := by
    apply (toInduced R).symm.injective
    simp only [map_add, toInduced_symm_mul, add_mul]; abel
  zero_mul x := by
    apply (toInduced R).symm.injective
    simp only [map_zero, toInduced_symm_mul, zero_mul, add_zero]
  mul_zero x := by
    apply (toInduced R).symm.injective
    simp only [map_zero, toInduced_symm_mul, mul_zero, add_zero]
  mul_assoc x y z := by
    apply (toInduced R).symm.injective
    exact R.isModifiedRotaBaxterOp.inducedMul_assoc
      ((toInduced R).symm x) ((toInduced R).symm y) ((toInduced R).symm z)

instance instIsScalarTowerInducedAlgebra :
    IsScalarTower k (InducedAlgebra R) (InducedAlgebra R) where
  smul_assoc c x y := by
    apply (toInduced R).symm.injective
    change (toInduced R).symm ((c • x) * y) = c • (toInduced R).symm (x * y)
    simp only [toInduced_symm_mul, map_smul, smul_mul_assoc, smul_add]

instance instSMulCommClassInducedAlgebra :
    SMulCommClass k (InducedAlgebra R) (InducedAlgebra R) where
  smul_comm c x y := by
    apply (toInduced R).symm.injective
    change c • (toInduced R).symm (x * y) = (toInduced R).symm (x * (c • y))
    simp only [toInduced_symm_mul, map_smul, mul_smul_comm, smul_add]

/-- A modified Rota–Baxter operator $R$ of weight $\kappa$ on $A$ remains a modified Rota–Baxter
operator of weight $\kappa$ on the induced associative algebra $A_R$. -/
def ModifiedRotaBaxterOp.induced : ModifiedRotaBaxterOp κ (InducedAlgebra R) :=
  ModifiedRotaBaxterOp.ofIsModifiedRotaBaxterOp
    ((toInduced R).toLinearMap.comp (R.toLinearMap.comp (toInduced R).symm.toLinearMap))
    (fun x y ↦ by
      apply (toInduced R).symm.injective
      have hid := R.isModifiedRotaBaxterOp.inducedMul_self
        ((toInduced R).symm x) ((toInduced R).symm y)
      simp only [inducedMul_apply, ModifiedRotaBaxterOp.toLinearMap_apply] at hid
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, toInduced_symm_toInduced,
        toInduced_symm_mul, map_add, map_smul, ModifiedRotaBaxterOp.toLinearMap_apply] using hid)

@[simp, grind =]
lemma ModifiedRotaBaxterOp.induced_toInduced (a : A) :
    R.induced (toInduced R a) = toInduced R (R a) := rfl

@[simp, grind =]
lemma ModifiedRotaBaxterOp.toInduced_symm_induced (x : InducedAlgebra R) :
    (toInduced R).symm (R.induced x) = R ((toInduced R).symm x) := rfl

end InducedRingInstances

namespace ModifiedRotaBaxterBimodule

variable {k A M₀ : Type*} [CommRing k] [NonUnitalRing A] [Module k A]
  [IsScalarTower k A A] [SMulCommClass k A A] [AddCommGroup M₀] [Module k M₀] {κ : k}

/-- First induced $A_R$-bimodule structure $M_S$ on $M_0$ associated to $(M_0, S)$ over $(A, R)$,
with $a \cdot_S u = R(a) \cdot u + a \cdot S(u)$ and $u \cdot_S a = S(u) \cdot a + u \cdot R(a)$. -/
def inducedBimoduleMS (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) :
    RotaBaxter.Bimodule k (InducedAlgebra R) M₀ where
  lsmul := LinearMap.mk₂ k (fun (x : InducedAlgebra R) (u : M₀) ↦
      M.lsmul (R ((toInduced R).symm x)) u + M.lsmul ((toInduced R).symm x) (M.op u))
    (by intro x₁ x₂ u; simp only [map_add, LinearMap.add_apply]; abel)
    (by intro c x u; simp only [map_smul, LinearMap.smul_apply, smul_add])
    (by intro x u₁ u₂; simp only [map_add]; abel)
    (by intro c x u; simp only [map_smul, smul_add])
  rsmul := LinearMap.mk₂ k (fun (u : M₀) (x : InducedAlgebra R) ↦
      M.rsmul (M.op u) ((toInduced R).symm x) + M.rsmul u (R ((toInduced R).symm x)))
    (by intro u₁ u₂ x; simp only [map_add, LinearMap.add_apply]; abel)
    (by intro c u x; simp only [map_smul, LinearMap.smul_apply, smul_add])
    (by intro u x₁ x₂; simp only [map_add]; abel)
    (by intro c u x; simp only [map_smul, smul_add])
  lsmul_mul' x y u := by
    simp only [LinearMap.mk₂_apply, toInduced_symm_mul]
    have hR := R.isModifiedRotaBaxterOp.map_inducedMul ((toInduced R).symm x) ((toInduced R).symm y)
    simp only [inducedMul_apply, ModifiedRotaBaxterOp.toLinearMap_apply] at hR
    have hS : M.op (M.lsmul (R ((toInduced R).symm y)) u +
          M.lsmul ((toInduced R).symm y) (M.op u)) =
        M.lsmul (R ((toInduced R).symm y)) (M.op u) - κ • M.lsmul ((toInduced R).symm y) u :=
      eq_sub_iff_add_eq.mpr (M.lsmul_op_eq ((toInduced R).symm y) u).symm
    rw [hR, hS]
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, M.lsmul_mul]
    abel
  rsmul_lsmul' x u y := by
    simp only [LinearMap.mk₂_apply]
    have hL : M.op (M.lsmul (R ((toInduced R).symm x)) u +
          M.lsmul ((toInduced R).symm x) (M.op u)) =
        M.lsmul (R ((toInduced R).symm x)) (M.op u) - κ • M.lsmul ((toInduced R).symm x) u :=
      eq_sub_iff_add_eq.mpr (M.lsmul_op_eq ((toInduced R).symm x) u).symm
    have hR : M.op (M.rsmul (M.op u) ((toInduced R).symm y) +
          M.rsmul u (R ((toInduced R).symm y))) =
        M.rsmul (M.op u) (R ((toInduced R).symm y)) - κ • M.rsmul u ((toInduced R).symm y) :=
      eq_sub_iff_add_eq.mpr (M.op_rsmul_eq u ((toInduced R).symm y)).symm
    rw [hL, hR]
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, M.rsmul_lsmul]
    abel
  rsmul_mul' u x y := by
    simp only [LinearMap.mk₂_apply, toInduced_symm_mul]
    have hR := R.isModifiedRotaBaxterOp.map_inducedMul ((toInduced R).symm x) ((toInduced R).symm y)
    simp only [inducedMul_apply, ModifiedRotaBaxterOp.toLinearMap_apply] at hR
    have hS : M.op (M.rsmul (M.op u) ((toInduced R).symm x) +
          M.rsmul u (R ((toInduced R).symm x))) =
        M.rsmul (M.op u) (R ((toInduced R).symm x)) - κ • M.rsmul u ((toInduced R).symm x) :=
      eq_sub_iff_add_eq.mpr (M.op_rsmul_eq u ((toInduced R).symm x)).symm
    rw [hS, hR]
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, M.rsmul_mul]
    abel

@[simp, grind =]
lemma inducedBimoduleMS_lsmul_apply (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) (x : InducedAlgebra R) (u : M₀) :
    (M.inducedBimoduleMS R).lsmul x u =
      M.lsmul (R ((toInduced R).symm x)) u + M.lsmul ((toInduced R).symm x) (M.op u) := rfl

@[simp, grind =]
lemma inducedBimoduleMS_rsmul_apply (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) (u : M₀) (x : InducedAlgebra R) :
    (M.inducedBimoduleMS R).rsmul u x =
      M.rsmul (M.op u) ((toInduced R).symm x) + M.rsmul u (R ((toInduced R).symm x)) := rfl

/-- Bundled modified Rota–Baxter bimodule $(M_S, S)$ over $(A_R, R)$. -/
def toInducedMS (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) :
    ModifiedRotaBaxterBimodule κ R.induced.toLinearMap M₀ where
  __ := M.inducedBimoduleMS R
  op := M.op
  lsmul_op_eq' x u := by
    simp only [inducedBimoduleMS_lsmul_apply, ModifiedRotaBaxterOp.toLinearMap_apply,
      ModifiedRotaBaxterOp.toInduced_symm_induced]
    have h1 := M.lsmul_op_eq (R ((toInduced R).symm x)) u
    have h2 := M.lsmul_op_eq ((toInduced R).symm x) (M.op u)
    simp only [ModifiedRotaBaxterOp.toLinearMap_apply] at h1 h2
    rw [h1, h2]
    simp only [map_add, smul_add]; abel
  op_rsmul_eq' u x := by
    simp only [inducedBimoduleMS_rsmul_apply, ModifiedRotaBaxterOp.toLinearMap_apply,
      ModifiedRotaBaxterOp.toInduced_symm_induced]
    have h1 := M.op_rsmul_eq (M.op u) ((toInduced R).symm x)
    have h2 := M.op_rsmul_eq u (R ((toInduced R).symm x))
    simp only [ModifiedRotaBaxterOp.toLinearMap_apply] at h1 h2
    rw [h1, h2]
    simp only [map_add, smul_add]; abel

@[simp, grind =]
lemma toInducedMS_toBimodule (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) :
    (M.toInducedMS R).toBimodule = M.inducedBimoduleMS R := rfl

@[simp, grind =]
lemma toInducedMS_op (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) :
    (M.toInducedMS R).op = M.op := rfl

/-- Second induced $A_R$-bimodule structure $\widetilde{M}$ on $M_0$ associated to $(M_0, S)$ over
$(A, R)$, with $a \,\widetilde{\cdot}\, u = R(a) \cdot u - S(a \cdot u)$ and
$u \,\widetilde{\cdot}\, a = u \cdot R(a) - S(u \cdot a)$. -/
def inducedBimoduleTilde (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) :
    RotaBaxter.Bimodule k (InducedAlgebra R) M₀ where
  lsmul := LinearMap.mk₂ k (fun (x : InducedAlgebra R) (u : M₀) ↦
      M.lsmul (R ((toInduced R).symm x)) u - M.op (M.lsmul ((toInduced R).symm x) u))
    (by intro x₁ x₂ u; simp only [map_add, LinearMap.add_apply]; abel)
    (by intro c x u; simp only [map_smul, LinearMap.smul_apply, smul_sub])
    (by intro x u₁ u₂; simp only [map_add]; abel)
    (by intro c x u; simp only [map_smul, smul_sub])
  rsmul := LinearMap.mk₂ k (fun (u : M₀) (x : InducedAlgebra R) ↦
      M.rsmul u (R ((toInduced R).symm x)) - M.op (M.rsmul u ((toInduced R).symm x)))
    (by intro u₁ u₂ x; simp only [map_add, LinearMap.add_apply]; abel)
    (by intro c u x; simp only [map_smul, LinearMap.smul_apply, smul_sub])
    (by intro u x₁ x₂; simp only [map_add]; abel)
    (by intro c u x; simp only [map_smul, smul_sub])
  lsmul_mul' x y u := by
    simp only [LinearMap.mk₂_apply, toInduced_symm_mul]
    have hR := R.isModifiedRotaBaxterOp.map_inducedMul ((toInduced R).symm x) ((toInduced R).symm y)
    simp only [inducedMul_apply, ModifiedRotaBaxterOp.toLinearMap_apply] at hR
    rw [hR]
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, M.lsmul_mul]
    have hL := M.lsmul_op_eq ((toInduced R).symm x) (M.lsmul ((toInduced R).symm y) u)
    simp only [ModifiedRotaBaxterOp.toLinearMap_apply, map_add] at hL
    rw [hL]; abel
  rsmul_lsmul' x u y := by
    simp only [LinearMap.mk₂_apply, map_sub, LinearMap.sub_apply]
    have hR := M.op_rsmul_eq (M.lsmul ((toInduced R).symm x) u) ((toInduced R).symm y)
    have hL := M.lsmul_op_eq ((toInduced R).symm x) (M.rsmul u ((toInduced R).symm y))
    simp only [ModifiedRotaBaxterOp.toLinearMap_apply, map_add] at hR hL
    rw [hR, hL]
    simp only [M.rsmul_lsmul]; abel
  rsmul_mul' u x y := by
    simp only [LinearMap.mk₂_apply, toInduced_symm_mul]
    have hR := R.isModifiedRotaBaxterOp.map_inducedMul ((toInduced R).symm x) ((toInduced R).symm y)
    simp only [inducedMul_apply, ModifiedRotaBaxterOp.toLinearMap_apply] at hR
    rw [hR]
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, M.rsmul_mul]
    have hOp := M.op_rsmul_eq (M.rsmul u ((toInduced R).symm x)) ((toInduced R).symm y)
    simp only [ModifiedRotaBaxterOp.toLinearMap_apply, map_add, M.rsmul_mul] at hOp
    rw [hOp]; abel

@[simp, grind =]
lemma inducedBimoduleTilde_lsmul_apply (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) (x : InducedAlgebra R) (u : M₀) :
    (M.inducedBimoduleTilde R).lsmul x u =
      M.lsmul (R ((toInduced R).symm x)) u - M.op (M.lsmul ((toInduced R).symm x) u) := rfl

@[simp, grind =]
lemma inducedBimoduleTilde_rsmul_apply (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) (u : M₀) (x : InducedAlgebra R) :
    (M.inducedBimoduleTilde R).rsmul u x =
      M.rsmul u (R ((toInduced R).symm x)) - M.op (M.rsmul u ((toInduced R).symm x)) := rfl

/-- Bundled modified Rota–Baxter bimodule $(\widetilde{M}, S)$ over $(A_R, R)$. -/
def toInducedTilde (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) :
    ModifiedRotaBaxterBimodule κ R.induced.toLinearMap M₀ where
  __ := M.inducedBimoduleTilde R
  op := M.op
  lsmul_op_eq' x u := by
    simp only [inducedBimoduleTilde_lsmul_apply, ModifiedRotaBaxterOp.toLinearMap_apply,
      ModifiedRotaBaxterOp.toInduced_symm_induced]
    have h1 := M.lsmul_op_eq (R ((toInduced R).symm x)) u
    have h2 := M.lsmul_op_eq ((toInduced R).symm x) u
    simp only [ModifiedRotaBaxterOp.toLinearMap_apply] at h1 h2
    rw [h1, h2]
    simp only [map_add, map_sub, map_smul, smul_sub]; abel
  op_rsmul_eq' u x := by
    simp only [inducedBimoduleTilde_rsmul_apply, ModifiedRotaBaxterOp.toLinearMap_apply,
      ModifiedRotaBaxterOp.toInduced_symm_induced]
    have h1 := M.op_rsmul_eq u (R ((toInduced R).symm x))
    have h2 := M.op_rsmul_eq u ((toInduced R).symm x)
    simp only [ModifiedRotaBaxterOp.toLinearMap_apply] at h1 h2
    rw [h1, h2]
    simp only [map_add, map_sub, map_smul, smul_sub]; abel

@[simp, grind =]
lemma toInducedTilde_toBimodule (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) :
    (M.toInducedTilde R).toBimodule = M.inducedBimoduleTilde R := rfl

@[simp, grind =]
lemma toInducedTilde_op (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) :
    (M.toInducedTilde R).op = M.op := rfl

end ModifiedRotaBaxterBimodule

/-- For the adjoint bimodule $(A, R)$, the left action of $A_R$ on $A$ via $M_S$ coincides with
left multiplication in $A_R$. -/
theorem ModifiedRotaBaxterOp.adjointBimodule_inducedBimoduleMS_lsmul {k A : Type*} [CommRing k]
    [NonUnitalRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    {κ : k} (R : ModifiedRotaBaxterOp κ A) (x : InducedAlgebra R) (b : A) :
    (R.adjointBimodule.inducedBimoduleMS R).lsmul x b =
      (toInduced R).symm (x * toInduced R b) := rfl

/-- For the adjoint bimodule $(A, R)$, the right action of $A_R$ on $A$ via $M_S$ coincides with
right multiplication in $A_R$. -/
theorem ModifiedRotaBaxterOp.adjointBimodule_inducedBimoduleMS_rsmul {k A : Type*} [CommRing k]
    [NonUnitalRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    {κ : k} (R : ModifiedRotaBaxterOp κ A) (b : A) (x : InducedAlgebra R) :
    (R.adjointBimodule.inducedBimoduleMS R).rsmul b x =
      (toInduced R).symm (toInduced R b * x) := rfl

/-- Transported along `toInduced R`, $(M_S, S)$ for the adjoint bimodule $(A, R)$ equals the
adjoint bimodule $(A_R, R)$ of the induced modified Rota–Baxter algebra. -/
theorem ModifiedRotaBaxterOp.adjointBimodule_toInducedMS_congr {k A : Type*} [CommRing k]
    [NonUnitalRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    {κ : k} (R : ModifiedRotaBaxterOp κ A) :
    (R.adjointBimodule.toInducedMS R).congrLinearEquiv (toInduced R) =
      R.induced.adjointBimodule := by
  ext <;> rfl

end InducedAlgebraAndBimodules


end Papers.arxiv_2207_02273
