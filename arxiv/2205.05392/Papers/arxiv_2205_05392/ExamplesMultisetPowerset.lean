module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aloïs Rosset, Helle Hvid Hansen, and Jörg Endrullis, "Algebraic Presentation of Semifree
Monads", arXiv:2205.05392 (v1), https://arxiv.org/abs/2205.05392. Original paper copyright (c)
2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in Lean
4; no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Defs
public import Papers.arxiv_2205_05392.ExamplesAlgebraic

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finset.Fold

/-!
# Algebraic Examples: Multiset Monad and Finite Powerset Monad

Formalization under standard Lean axioms of the multiset monad and finite powerset monad examples
from Section 4 of Aloïs Rosset, Helle Hvid Hansen, and Jörg Endrullis, *Algebraic Presentation of
Semifree Monads* (`arXiv:2205.05392v1`), together with their simplified semifree presentations
and retract characterizations.

## Main declarations

- **Multiset monad**: `multisetMonad`, `commMonoidTheory`, `sigAlgebra_models_commMonoidTheory_iff`,
  `commMonoidTheory_isAlgebraicPresentation`, `MultisetSemifreeEq`, `multisetSemifreeTheory`,
  `sigAlgebra_models_multisetSemifreeTheory_iff`, `multisetSemifreeTheoryConcreteIso`,
  `multisetSemifreeTheory_isAlgebraicPresentation`, `multisetSemifreeRetract`,
  `multisetSemifreeRetraction`, `multisetSemifreeRetraction_idem`,
  `multisetSemifreeRetract_eq_range`, `multisetSemifreeRetraction_eq_self_of_mem`,
  `multisetSemifreeCommSemigroup`, `multisetSemifreeRetractCommMonoid`.
- **Finite powerset monad**: `finPowersetMonad`, `joinSemilatticeTheory`,
  `sigAlgebra_models_joinSemilatticeTheory_iff`, `joinSemilatticeTheory_isAlgebraicPresentation`,
  `powersetSemifreeTheory`, `sigAlgebra_models_powersetSemifreeTheory_iff`,
  `powersetSemifreeTheoryConcreteIso`, `powersetSemifreeTheory_isAlgebraicPresentation`.

## Source correspondence

- `main.tex` (`arXiv:2205.05392v1`):
  - Multiset monad example (`\label{ex:multiset}`, L1388–1417): `multisetMonad`,
    `commMonoidTheory`, `commMonoidTheory_isAlgebraicPresentation`, `multisetSemifreeTheory`,
    `multisetSemifreeTheoryConcreteIso`, `multisetSemifreeTheory_isAlgebraicPresentation`,
    `multisetSemifreeRetract`, `multisetSemifreeRetraction`, `multisetSemifreeRetractCommMonoid`.
  - Finite powerset monad example (`\label{ex:powerset}`, L1419–1430): `finPowersetMonad`,
    `joinSemilatticeTheory`, `joinSemilatticeTheory_isAlgebraicPresentation`,
    `powersetSemifreeTheory`, `powersetSemifreeTheoryConcreteIso`,
    `powersetSemifreeTheory_isAlgebraicPresentation`.

## Formalization Notes

- None.
-/

@[expose] public section

namespace Papers.arxiv_2205_05392

open CategoryTheory

universe u

/-! ### Example 3: The Multiset Monad -/

private theorem mapDomain_nsmul {X Y : Type u} (f : X → Y) (n : ℕ) (ψ : X →₀ ℕ) :
    Finsupp.mapDomain f (n • ψ) = n • Finsupp.mapDomain f ψ := by
  induction n with
  | zero => simp
  | succ k ih => rw [succ_nsmul, Finsupp.mapDomain_add, ih, succ_nsmul]

private theorem nsmul_single_one {X : Type u} (n : ℕ) (x : X) :
    n • Finsupp.single x (1 : ℕ) = Finsupp.single x n := by
  induction n with
  | zero => simp
  | succ k ih => rw [succ_nsmul, ih, ← Finsupp.single_add]

private theorem sum_nsmul_mul {X : Type u} (n : ℕ) (φ : (X →₀ ℕ) →₀ ℕ) :
    (n • φ).sum (fun ψ m ↦ m • ψ) = n • φ.sum (fun ψ m ↦ m • ψ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul,
      Finsupp.sum_add_index' (f := k • φ) (g := φ) (h := fun ψ m ↦ m • ψ)
        (fun _ ↦ zero_nsmul _) (fun _ _ _ ↦ add_nsmul _ _ _),
      ih, succ_nsmul]

private theorem multisetMonad_nat_aux {X Y : Type u} (f : X → Y) (φ : (X →₀ ℕ) →₀ ℕ) :
    (Finsupp.mapDomain (Finsupp.mapDomain f) φ).sum (fun ψ n ↦ n • ψ) =
      Finsupp.mapDomain f (φ.sum fun ψ n ↦ n • ψ) := by
  induction φ using Finsupp.induction with
  | zero => simp
  | single_add ψ n φ' _ _ ih =>
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single,
      Finsupp.sum_add_index' (h := fun ψ n ↦ n • ψ)
        (fun _ ↦ zero_nsmul _) (fun _ _ _ ↦ add_nsmul _ _ _),
      Finsupp.sum_single_index (h := fun ψ n ↦ n • ψ) (zero_nsmul _),
      Finsupp.sum_add_index' (h := fun ψ n ↦ n • ψ)
        (fun _ ↦ zero_nsmul _) (fun _ _ _ ↦ add_nsmul _ _ _),
      Finsupp.sum_single_index (h := fun ψ n ↦ n • ψ) (zero_nsmul _),
      Finsupp.mapDomain_add, ih, mapDomain_nsmul]

private theorem multisetMonad_right_unit_aux {X : Type u} (ψ : X →₀ ℕ) :
    (Finsupp.mapDomain (fun x : X ↦ Finsupp.single x 1) ψ).sum (fun ψ' n ↦ n • ψ') = ψ := by
  rw [Finsupp.sum_mapDomain_index (h := fun ψ' n ↦ n • ψ')
    (fun _ ↦ zero_nsmul _) (fun _ _ _ ↦ add_nsmul _ _ _)]
  exact (Finsupp.sum_congr fun x _ ↦ nsmul_single_one (ψ x) x).trans (Finsupp.sum_single ψ)

/-- The finite multiset monad `X ↦ (X →₀ ℕ)` on `Type u`, modeling functions `φ : X → ℕ` with
finite support. -/
noncomputable def multisetMonad : Monad (Type u) where
  toFunctor :=
    { obj X := X →₀ ℕ
      map f := TypeCat.ofHom (Finsupp.mapDomain f)
      map_id _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun φ ↦
        Finsupp.mapDomain_id (v := φ)
      map_comp f g := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun φ ↦
        Finsupp.mapDomain_comp (f := f) (g := g) (v := φ) }
  η :=
    { app _ := TypeCat.ofHom fun x ↦ Finsupp.single x 1
      naturality _ _ f := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦
        (Finsupp.mapDomain_single (f := f)).symm }
  μ :=
    { app _ := TypeCat.ofHom fun φ ↦ φ.sum fun ψ n ↦ n • ψ
      naturality _ _ f := by
        exact TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun φ ↦
          multisetMonad_nat_aux f φ }
  assoc _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun (Φ : ((_ →₀ ℕ) →₀ ℕ) →₀ ℕ) ↦ by
    change (Finsupp.mapDomain (fun φ ↦ φ.sum fun ψ m ↦ m • ψ) Φ).sum (fun ψ n ↦ n • ψ) =
      (Φ.sum fun φ n ↦ n • φ).sum (fun ψ m ↦ m • ψ)
    rw [Finsupp.sum_sum_index (h := fun ψ m ↦ m • ψ) (fun _ ↦ zero_nsmul _)
        (fun _ _ _ ↦ add_nsmul _ _ _),
      Finsupp.sum_mapDomain_index (h := fun ψ n ↦ n • ψ)
        (fun _ ↦ zero_nsmul _) (fun _ _ _ ↦ add_nsmul _ _ _)]
    exact Finsupp.sum_congr fun φ _ ↦ (sum_nsmul_mul (Φ φ) φ).symm
  left_unit _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun (ψ : _ →₀ ℕ) ↦ by
    change (Finsupp.single ψ 1).sum (fun ψ' n ↦ n • ψ') = ψ
    rw [Finsupp.sum_single_index (zero_nsmul ψ), one_nsmul]
  right_unit _ := by
    exact TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ψ ↦
      multisetMonad_right_unit_aux ψ

@[simp]
theorem multisetMonad_obj (X : Type u) : multisetMonad.obj X = (X →₀ ℕ) := rfl

@[simp]
theorem multisetMonad_map_apply {X Y : Type u} (f : X ⟶ Y) (φ : X →₀ ℕ) :
    (dsimp% multisetMonad.map f φ) = Finsupp.mapDomain f φ := rfl

@[simp]
theorem multisetMonad_η_app_apply (X : Type u) (x : X) :
    (dsimp% multisetMonad.η.app X x) = Finsupp.single x 1 := rfl

@[simp]
theorem multisetMonad_μ_app_apply (X : Type u) (Φ : (X →₀ ℕ) →₀ ℕ) :
    (dsimp% multisetMonad.μ.app X Φ) = Φ.sum (fun ψ n ↦ n • ψ) := rfl

/-- The algebraic theory of commutative monoids, extending `monoidTheory` with `u · v = v · u`. -/
@[reducible]
def commMonoidTheory : AlgTheory.{u} where
  sig := monoidSig
  eqs := monoidTheory.eqs ∪
    {(monoidMul (.var (varNat 0)) (.var (varNat 1)),
      monoidMul (.var (varNat 1)) (.var (varNat 0)))}

/-- Operation-level characterization of models of `commMonoidTheory`. -/
theorem sigAlgebra_models_commMonoidTheory_iff (A : SigAlgebra monoidSig.{u}) :
    A.Models commMonoidTheory.eqs ↔
      (∀ x y z : A.carrier,
        A.interp .mul (pairFin (A.interp .mul (pairFin x y)) z) =
          A.interp .mul (pairFin x (A.interp .mul (pairFin y z)))) ∧
      (∀ x : A.carrier, A.interp .mul (pairFin (A.interp .e Fin.elim0) x) = x) ∧
      (∀ x : A.carrier, A.interp .mul (pairFin x (A.interp .e Fin.elim0)) = x) ∧
      (∀ x y : A.carrier,
        A.interp .mul (pairFin x y) = A.interp .mul (pairFin y x)) := by
  constructor
  · intro hA
    obtain ⟨hassoc, hlid, hrid⟩ :=
      (sigAlgebra_models_monoidTheory_iff A).mp fun e he ↦ hA e (Or.inl he)
    exact ⟨hassoc, hlid, hrid, fun x y ↦ by simpa using hA _ (Or.inr rfl) (var2 x y)⟩
  · rintro ⟨hassoc, hlid, hrid, hcomm⟩ e (hM | hC) σ
    · exact (sigAlgebra_models_monoidTheory_iff A).mpr ⟨hassoc, hlid, hrid⟩ e hM σ
    · cases hC; simpa using hcomm (σ (varNat 0)) (σ (varNat 1))

@[instance_reducible]
private def commMonoidOfTheoryAlgebra (A : TheoryAlgebra commMonoidTheory.{u}) :
    CommMonoid A.toSigAlgebra.carrier :=
  have h := (sigAlgebra_models_commMonoidTheory_iff A.toSigAlgebra).mp A.models
  { one := A.toSigAlgebra.interp .e Fin.elim0
    mul x y := A.toSigAlgebra.interp .mul (pairFin x y)
    mul_assoc := h.1
    one_mul := h.2.1
    mul_one := h.2.2.1
    mul_comm := h.2.2.2 }

private noncomputable def evalFinsuppCommMonoid (A : TheoryAlgebra commMonoidTheory.{u})
    (φ : A.toSigAlgebra.carrier →₀ ℕ) : A.toSigAlgebra.carrier :=
  let _ : CommMonoid A.toSigAlgebra.carrier := commMonoidOfTheoryAlgebra A
  φ.prod fun x n ↦ x ^ n

private theorem evalFinsuppCommMonoid_zero (A : TheoryAlgebra commMonoidTheory.{u}) :
    evalFinsuppCommMonoid A 0 = A.toSigAlgebra.interp .e Fin.elim0 :=
  let _ : CommMonoid A.toSigAlgebra.carrier := commMonoidOfTheoryAlgebra A
  Finsupp.prod_zero_index

private theorem evalFinsuppCommMonoid_single_one (A : TheoryAlgebra commMonoidTheory.{u})
    (x : A.toSigAlgebra.carrier) :
    evalFinsuppCommMonoid A (Finsupp.single x 1) = x := by
  let _ : CommMonoid A.toSigAlgebra.carrier := commMonoidOfTheoryAlgebra A
  exact (Finsupp.prod_single_index (pow_zero x)).trans (pow_one x)

private theorem evalFinsuppCommMonoid_add (A : TheoryAlgebra commMonoidTheory.{u})
    (φ₁ φ₂ : A.toSigAlgebra.carrier →₀ ℕ) :
    evalFinsuppCommMonoid A (φ₁ + φ₂) =
      A.toSigAlgebra.interp .mul
        (pairFin (evalFinsuppCommMonoid A φ₁) (evalFinsuppCommMonoid A φ₂)) :=
  let _ : CommMonoid A.toSigAlgebra.carrier := commMonoidOfTheoryAlgebra A
  Finsupp.prod_add_index' (fun x ↦ pow_zero x) (fun x m n ↦ pow_add x m n)

private theorem evalFinsuppCommMonoid_nsmul (A : TheoryAlgebra commMonoidTheory.{u})
    (n : ℕ) (φ : A.toSigAlgebra.carrier →₀ ℕ) :
    evalFinsuppCommMonoid A (n • φ) =
      evalFinsuppCommMonoid A (Finsupp.single (evalFinsuppCommMonoid A φ) n) := by
  induction n with
  | zero => simp [evalFinsuppCommMonoid_zero]
  | succ k ih =>
    rw [succ_nsmul, Finsupp.single_add, evalFinsuppCommMonoid_add, evalFinsuppCommMonoid_add,
      ih, evalFinsuppCommMonoid_single_one]

private theorem multisetAlg_add (X : multisetMonad.Algebra) (ψ₁ ψ₂ : X.A →₀ ℕ) :
    X.a ((Finsupp.single (X.a ψ₁) 1 + Finsupp.single (X.a ψ₂) 1) : X.A →₀ ℕ) =
      X.a ((ψ₁ + ψ₂) : X.A →₀ ℕ) := by
  let aFun : (X.A →₀ ℕ) → X.A := X.a
  have h := CategoryTheory.types_congr_hom X.assoc
    ((Finsupp.single ψ₁ 1 + Finsupp.single ψ₂ 1) : (X.A →₀ ℕ) →₀ ℕ)
  have hL : ((Finsupp.single ψ₁ 1 + Finsupp.single ψ₂ 1) : (X.A →₀ ℕ) →₀ ℕ).sum
      (fun ψ n ↦ n • ψ) = ψ₁ + ψ₂ := by
    rw [Finsupp.sum_add_index' (f := Finsupp.single ψ₁ 1) (g := Finsupp.single ψ₂ 1)
        (h := fun ψ n ↦ n • ψ) (fun _ ↦ zero_nsmul _) (fun _ _ _ ↦ add_nsmul _ _ _),
      Finsupp.sum_single_index (h := fun ψ n ↦ n • ψ) (zero_nsmul _),
      Finsupp.sum_single_index (h := fun ψ n ↦ n • ψ) (zero_nsmul _),
      one_nsmul, one_nsmul]
  have hR : Finsupp.mapDomain aFun
      ((Finsupp.single ψ₁ 1 + Finsupp.single ψ₂ 1) : (X.A →₀ ℕ) →₀ ℕ) =
      Finsupp.single (aFun ψ₁) 1 + Finsupp.single (aFun ψ₂) 1 := by
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  change aFun (((Finsupp.single ψ₁ 1 + Finsupp.single ψ₂ 1) : (X.A →₀ ℕ) →₀ ℕ).sum
      fun ψ n ↦ n • ψ) =
    aFun (Finsupp.mapDomain aFun
      ((Finsupp.single ψ₁ 1 + Finsupp.single ψ₂ 1) : (X.A →₀ ℕ) →₀ ℕ)) at h
  rw [hL, hR] at h
  exact h.symm

/-- The theory of commutative monoids is an algebraic presentation of `multisetMonad`. -/
theorem commMonoidTheory_isAlgebraicPresentation :
    IsAlgebraicPresentation commMonoidTheory.{u} multisetMonad.{u} := by
  refine isAlgebraicPresentation_of_concreteBijection evalFinsuppCommMonoid
    (fun A x ↦ evalFinsuppCommMonoid_single_one A x)
    (fun A (Φ : (A.toSigAlgebra.carrier →₀ ℕ) →₀ ℕ) ↦ by
      change evalFinsuppCommMonoid A (Φ.sum fun ψ n ↦ n • ψ) =
        evalFinsuppCommMonoid A (Finsupp.mapDomain (evalFinsuppCommMonoid A) Φ)
      induction Φ using Finsupp.induction with
      | zero => simp only [Finsupp.sum_zero_index, Finsupp.mapDomain_zero]
      | single_add ψ n Φ' _ _ ih =>
        rw [Finsupp.sum_add_index' (f := Finsupp.single ψ n) (g := Φ')
            (h := fun ψ' m ↦ m • ψ') (fun _ ↦ zero_nsmul _) (fun _ _ _ ↦ add_nsmul _ _ _),
          Finsupp.sum_single_index (h := fun ψ' m ↦ m • ψ') (zero_nsmul _),
          Finsupp.mapDomain_add, Finsupp.mapDomain_single,
          evalFinsuppCommMonoid_add, evalFinsuppCommMonoid_add, evalFinsuppCommMonoid_nsmul, ih])
    (fun {A B} g (φ : A.toSigAlgebra.carrier →₀ ℕ) ↦ by
      have hg0 : g.toFun (A.toSigAlgebra.interp .e Fin.elim0) =
          B.toSigAlgebra.interp .e Fin.elim0 := by
        have hg := g.map_op' .e Fin.elim0
        rw [fin0_eq_elim0 (g.toFun ∘ Fin.elim0)] at hg
        exact hg
      have hgMul : ∀ x y, g.toFun (A.toSigAlgebra.interp .mul (pairFin x y)) =
          B.toSigAlgebra.interp .mul (pairFin (g.toFun x) (g.toFun y)) := fun x y ↦ by
        simpa [comp_pairFin] using g.map_op' .mul (pairFin x y)
      have hgSingle : ∀ (x : A.toSigAlgebra.carrier) (n : ℕ),
          evalFinsuppCommMonoid B (Finsupp.single (g.toFun x) n) =
            g.toFun (evalFinsuppCommMonoid A (Finsupp.single x n)) := by
        intro x n
        induction n with
        | zero =>
          simp only [Finsupp.single_zero, evalFinsuppCommMonoid_zero, hg0]
        | succ k ih =>
          rw [Finsupp.single_add, Finsupp.single_add, evalFinsuppCommMonoid_add,
            evalFinsuppCommMonoid_add, evalFinsuppCommMonoid_single_one,
            evalFinsuppCommMonoid_single_one, hgMul, ih]
      change evalFinsuppCommMonoid B (Finsupp.mapDomain g.toFun φ) =
        g.toFun (evalFinsuppCommMonoid A φ)
      induction φ using Finsupp.induction with
      | zero =>
        rw [Finsupp.mapDomain_zero, evalFinsuppCommMonoid_zero, evalFinsuppCommMonoid_zero, hg0]
      | single_add x n φ' _ _ ih =>
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, evalFinsuppCommMonoid_add,
          evalFinsuppCommMonoid_add, hgMul, hgSingle, ih])
    (fun X op xs ↦ match op with
      | .e => X.a (0 : X.A →₀ ℕ)
      | .mul => X.a ((Finsupp.single (xs 0) 1 + Finsupp.single (xs 1) 1) : X.A →₀ ℕ))
    (fun X ↦ by
      have hunit : ∀ x : X.A, X.a (Finsupp.single x 1 : X.A →₀ ℕ) = x := fun x ↦
        CategoryTheory.types_congr_hom X.unit x
      refine (sigAlgebra_models_commMonoidTheory_iff _).mpr ⟨?_, ?_, ?_, ?_⟩
      · intro x y z
        calc
          X.a (Finsupp.single (X.a (Finsupp.single x 1 + Finsupp.single y 1 : X.A →₀ ℕ)) 1 +
              Finsupp.single z 1 : X.A →₀ ℕ)
            = X.a (Finsupp.single (X.a (Finsupp.single x 1 + Finsupp.single y 1 : X.A →₀ ℕ)) 1 +
                Finsupp.single (X.a (Finsupp.single z 1 : X.A →₀ ℕ)) 1 : X.A →₀ ℕ) := by
              rw [hunit z]
          _ = X.a ((Finsupp.single x 1 + Finsupp.single y 1) + Finsupp.single z 1 : X.A →₀ ℕ) :=
              multisetAlg_add X _ _
          _ = X.a (Finsupp.single x 1 + (Finsupp.single y 1 + Finsupp.single z 1) : X.A →₀ ℕ) := by
              rw [add_assoc]
          _ = X.a (Finsupp.single (X.a (Finsupp.single x 1 : X.A →₀ ℕ)) 1 +
                Finsupp.single (X.a (Finsupp.single y 1 + Finsupp.single z 1 : X.A →₀ ℕ)) 1 :
                X.A →₀ ℕ) := (multisetAlg_add X _ _).symm
          _ = X.a (Finsupp.single x 1 +
                Finsupp.single (X.a (Finsupp.single y 1 + Finsupp.single z 1 : X.A →₀ ℕ)) 1 :
                X.A →₀ ℕ) := by rw [hunit x]
      · intro x
        calc
          X.a (Finsupp.single (X.a (0 : X.A →₀ ℕ)) 1 + Finsupp.single x 1 : X.A →₀ ℕ)
            = X.a (Finsupp.single (X.a (0 : X.A →₀ ℕ)) 1 +
                Finsupp.single (X.a (Finsupp.single x 1 : X.A →₀ ℕ)) 1 : X.A →₀ ℕ) := by
              rw [hunit x]
          _ = X.a ((0 + Finsupp.single x 1) : X.A →₀ ℕ) := multisetAlg_add X 0 (Finsupp.single x 1)
          _ = x := by rw [zero_add, hunit x]
      · intro x
        calc
          X.a (Finsupp.single x 1 + Finsupp.single (X.a (0 : X.A →₀ ℕ)) 1 : X.A →₀ ℕ)
            = X.a (Finsupp.single (X.a (Finsupp.single x 1 : X.A →₀ ℕ)) 1 +
                Finsupp.single (X.a (0 : X.A →₀ ℕ)) 1 : X.A →₀ ℕ) := by rw [hunit x]
          _ = X.a ((Finsupp.single x 1 + 0) : X.A →₀ ℕ) := multisetAlg_add X (Finsupp.single x 1) 0
          _ = x := by rw [add_zero, hunit x]
      · intro x y; exact congrArg X.a (add_comm (Finsupp.single x 1) (Finsupp.single y 1)))
    (fun {X Y} g op xs ↦ by
      cases op with
      | e =>
        have h := CategoryTheory.types_congr_hom g.h (0 : X.A →₀ ℕ)
        change Y.a (Finsupp.mapDomain g.f (0 : X.A →₀ ℕ)) = g.f (X.a (0 : X.A →₀ ℕ)) at h
        rw [Finsupp.mapDomain_zero] at h
        exact h.symm
      | mul =>
        have h := CategoryTheory.types_congr_hom g.h
          ((Finsupp.single (xs 0) 1 + Finsupp.single (xs 1) 1) : X.A →₀ ℕ)
        change Y.a (Finsupp.mapDomain g.f
            (Finsupp.single (xs 0) 1 + Finsupp.single (xs 1) 1 : X.A →₀ ℕ)) =
          g.f (X.a (Finsupp.single (xs 0) 1 + Finsupp.single (xs 1) 1 : X.A →₀ ℕ)) at h
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single] at h
        exact h.symm)
    (fun A op xs ↦ by
      cases op with
      | e => rw [fin0_eq_elim0 xs]; exact evalFinsuppCommMonoid_zero A
      | mul =>
        change evalFinsuppCommMonoid A (Finsupp.single (xs 0) 1 + Finsupp.single (xs 1) 1) = _
        rw [evalFinsuppCommMonoid_add, evalFinsuppCommMonoid_single_one,
          evalFinsuppCommMonoid_single_one, ← fin2_eq_pairFin xs])
    (fun X (φ : X.A →₀ ℕ) ↦ by
      have hunit : ∀ x : X.A, X.a (Finsupp.single x 1 : X.A →₀ ℕ) = x := fun x ↦
        CategoryTheory.types_congr_hom X.unit x
      induction φ using Finsupp.induction with
      | zero => exact evalFinsuppCommMonoid_zero _
      | single_add x n φ' _ hne ih =>
        rw [evalFinsuppCommMonoid_add, ih]
        refine (congrArg (fun u ↦ X.a (Finsupp.single u 1 + Finsupp.single (X.a φ') 1 : X.A →₀ ℕ))
          ?_).trans (multisetAlg_add X (Finsupp.single x n) φ')
        simp only [pairFin_zero]
        clear hne
        induction n with
        | zero => simp [evalFinsuppCommMonoid_zero]
        | succ k ihk =>
          rw [Finsupp.single_add, evalFinsuppCommMonoid_add, ihk,
            evalFinsuppCommMonoid_single_one]
          calc
            X.a (Finsupp.single (X.a (Finsupp.single x k : X.A →₀ ℕ)) 1 +
                Finsupp.single x 1 : X.A →₀ ℕ)
              = X.a (Finsupp.single (X.a (Finsupp.single x k : X.A →₀ ℕ)) 1 +
                  Finsupp.single (X.a (Finsupp.single x 1 : X.A →₀ ℕ)) 1 : X.A →₀ ℕ) := by
                rw [hunit x]
            _ = X.a (Finsupp.single x k + Finsupp.single x 1 : X.A →₀ ℕ) :=
                multisetAlg_add X (Finsupp.single x k) (Finsupp.single x 1))

/-- The four equations of the simplified semifree multiset presentation on `monoidSig`:
`u · v = v · u`, `e · e = e`, `e · (u · v) = u · v`, and `(u · v) · w = u · (v · w)`. -/
inductive MultisetSemifreeEq : Equation monoidSig.{u} → Prop
  /-- Commutativity `v₀ · v₁ = v₁ · v₀`. -/
  | comm : MultisetSemifreeEq
      (monoidMul (.var (varNat 0)) (.var (varNat 1)),
       monoidMul (.var (varNat 1)) (.var (varNat 0)))
  /-- Idempotence of `e`: `e · e = e`. -/
  | idemE : MultisetSemifreeEq (monoidMul monoidE monoidE, monoidE)
  /-- Left identity on products: `e · (v₀ · v₁) = v₀ · v₁`. -/
  | leftIdMul : MultisetSemifreeEq
      (monoidMul monoidE (monoidMul (.var (varNat 0)) (.var (varNat 1))),
       monoidMul (.var (varNat 0)) (.var (varNat 1)))
  /-- Associativity `(v₀ · v₁) · v₂ = v₀ · (v₁ · v₂)`. -/
  | assoc : MultisetSemifreeEq
      (monoidMul (monoidMul (.var (varNat 0)) (.var (varNat 1))) (.var (varNat 2)),
       monoidMul (.var (varNat 0)) (monoidMul (.var (varNat 1)) (.var (varNat 2))))

/-- The simplified algebraic theory presenting `semifreeMonad multisetMonad`, over `monoidSig`. -/
@[reducible]
def multisetSemifreeTheory : AlgTheory.{u} where
  sig := monoidSig
  eqs := {e | MultisetSemifreeEq e}

/-- Operation-level characterization of models of `multisetSemifreeTheory`. -/
theorem sigAlgebra_models_multisetSemifreeTheory_iff (A : SigAlgebra monoidSig.{u}) :
    A.Models multisetSemifreeTheory.eqs ↔
      (∀ x y : A.carrier,
        A.interp .mul (pairFin x y) = A.interp .mul (pairFin y x)) ∧
      (A.interp .mul (pairFin (A.interp .e Fin.elim0) (A.interp .e Fin.elim0)) =
        A.interp .e Fin.elim0) ∧
      (∀ x y : A.carrier,
        A.interp .mul (pairFin (A.interp .e Fin.elim0) (A.interp .mul (pairFin x y))) =
          A.interp .mul (pairFin x y)) ∧
      (∀ x y z : A.carrier,
        A.interp .mul (pairFin (A.interp .mul (pairFin x y)) z) =
          A.interp .mul (pairFin x (A.interp .mul (pairFin y z)))) := by
  constructor
  · intro hA
    exact ⟨fun x y ↦ by simpa using hA _ MultisetSemifreeEq.comm (var2 x y),
      by simpa using hA _ MultisetSemifreeEq.idemE (fun _ ↦ A.interp .e Fin.elim0),
      fun x y ↦ by simpa using hA _ MultisetSemifreeEq.leftIdMul (var2 x y),
      fun x y z ↦ by simpa using hA _ MultisetSemifreeEq.assoc (var3 x y z)⟩
  · rintro ⟨hcomm, hidemE, hleftIdMul, hassoc⟩ e he σ
    cases he with
    | comm => simpa using hcomm (σ (varNat 0)) (σ (varNat 1))
    | idemE => simpa using hidemE
    | leftIdMul => simpa using hleftIdMul (σ (varNat 0)) (σ (varNat 1))
    | assoc => simpa using hassoc (σ (varNat 0)) (σ (varNat 1)) (σ (varNat 2))

/-- Every model of `multisetSemifreeTheory` is also a model of `listSemifreeTheory`. -/
theorem models_listSemifree_of_multisetSemifree {A : SigAlgebra monoidSig.{u}}
    (hA : A.Models multisetSemifreeTheory.eqs) : A.Models listSemifreeTheory.eqs := by
  obtain ⟨hcomm, hidemE, hleftIdMul, hassoc⟩ :=
    (sigAlgebra_models_multisetSemifreeTheory_iff A).mp hA
  exact (sigAlgebra_models_listSemifreeTheory_iff A).mpr
    ⟨fun x ↦ hcomm _ x, hidemE, hleftIdMul, hassoc⟩

/-- Extending a `multisetSemifreeTheory`-model by `a(x) = e · x` yields a model of
`semifreeTheory commMonoidTheory`. -/
theorem addNewAFromE_models_semifreeCommMonoid {A : SigAlgebra monoidSig.{u}}
    (hA : A.Models multisetSemifreeTheory.eqs) :
    SigAlgebra.Models ⟨A.carrier, addNewAFromEInterp A⟩ (semifreeTheory commMonoidTheory).eqs := by
  obtain ⟨hcomm, _, _, _⟩ := (sigAlgebra_models_multisetSemifreeTheory_iff A).mp hA
  have hM := addNewAFromE_models_semifreeMonoid (models_listSemifree_of_multisetSemifree hA)
  obtain ⟨hidem, haFront, haInside, haSubst⟩ :=
    (sigAlgebra_models_semifreeTheory_iff monoidTheory ⟨A.carrier, addNewAFromEInterp A⟩).mp hM
  refine (sigAlgebra_models_semifreeTheory_iff commMonoidTheory
      ⟨A.carrier, addNewAFromEInterp A⟩).mpr ⟨hidem, haFront, haInside, fun s t hmem σ ↦ ?_⟩
  rcases hmem with hMon | hC
  · exact haSubst s t hMon σ
  · cases hC
    simp only [eval_liftTerm_monoidMul, liftTerm_var, SigAlgebra.eval_var]
    exact hcomm (addNewAFromEInterp A .newA fun _ ↦ σ (varNat 0))
      (addNewAFromEInterp A .newA fun _ ↦ σ (varNat 1))

/-- Restricting a model of `semifreeTheory commMonoidTheory` to `monoidSig` yields a model of
`multisetSemifreeTheory`. -/
theorem restrictOld_models_multisetSemifree
    (B : TheoryAlgebra (semifreeTheory commMonoidTheory.{u})) :
    B.toSigAlgebra.restrictOld.Models multisetSemifreeTheory.eqs := by
  obtain ⟨_, hidemE, hleftIdMul, hassoc⟩ :=
    (sigAlgebra_models_listSemifreeTheory_iff B.toSigAlgebra.restrictOld).mp
      (restrictOld_models_listSemifree (restrictSemifreeAlg (fun _ ↦ Or.inl) B))
  refine (sigAlgebra_models_multisetSemifreeTheory_iff B.toSigAlgebra.restrictOld).mpr
    ⟨fun x y ↦ ?_, hidemE, hleftIdMul, hassoc⟩
  have h := semifree_models_eq_of_depth_pos B (Or.inr rfl)
    (Term.depth_op_pos _ _) (Term.depth_op_pos _ _) (var2 x y)
  simp only [eval_liftTerm_monoidMul, liftTerm_var, SigAlgebra.eval_var] at h
  exact h

/-- Concrete isomorphism between `TheoryAlgebra multisetSemifreeTheory` and
`TheoryAlgebra (semifreeTheory commMonoidTheory)` via `a(x) := e · x`. -/
def multisetSemifreeTheoryConcreteIso :
    ConcreteCategoryIso (TheoryAlgebra.forget multisetSemifreeTheory.{u})
      (TheoryAlgebra.forget (semifreeTheory commMonoidTheory.{u})) :=
  concreteIsoOfSameCarrier
    (fun A ↦ addNewAFromEInterp A.toSigAlgebra)
    (fun A ↦ addNewAFromE_models_semifreeCommMonoid A.models)
    (fun B f xs ↦ B.toSigAlgebra.interp (.old f) xs)
    (fun B ↦ restrictOld_models_multisetSemifree B)
    (fun g op xs ↦ hom_map_addNewAFromEInterp g.toSigAlgebraHom op xs)
    (fun g f xs ↦ g.map_op' (.old f) xs)
    (fun _ _ _ ↦ rfl)
    (fun B op xs ↦ by
      cases op with
      | old _ => rfl
      | newA =>
        have h := semifree_models_eq_of_var_right B (Or.inl MonoidEq.leftId)
          (Term.depth_op_pos _ _) (fun _ ↦ xs 0)
        have hxs : (fun _ : Fin 1 ↦ xs 0) = xs := funext fun i ↦ by rw [Fin.eq_zero i]
        simpa only [addNewAFromEInterp_newA, eval_liftTerm_monoidMul, eval_liftTerm_monoidE,
          liftTerm_var, SigAlgebra.eval_var, hxs] using h)

/-- `multisetSemifreeTheory` is an algebraic presentation of `semifreeMonad multisetMonad`. -/
theorem multisetSemifreeTheory_isAlgebraicPresentation :
    IsAlgebraicPresentation multisetSemifreeTheory.{u} (semifreeMonad multisetMonad.{u}) :=
  isAlgebraicPresentation_of_concreteCategoryIso multisetSemifreeTheoryConcreteIso
    (semifreeTheory_isAlgebraicPresentation commMonoidTheory_isAlgebraicPresentation)

/-- The product subset `R = S · S` of a `multisetSemifreeTheory`-algebra. -/
def multisetSemifreeRetract (A : TheoryAlgebra multisetSemifreeTheory.{u}) :
    Set A.toSigAlgebra.carrier :=
  {x | ∃ u v : A.toSigAlgebra.carrier, A.toSigAlgebra.interp .mul (pairFin u v) = x}

/-- The retraction map `x ↦ e · x` on a `multisetSemifreeTheory`-algebra. -/
def multisetSemifreeRetraction (A : TheoryAlgebra multisetSemifreeTheory.{u}) :
    A.toSigAlgebra.carrier → A.toSigAlgebra.carrier :=
  fun x ↦ A.toSigAlgebra.interp .mul (pairFin (A.toSigAlgebra.interp .e Fin.elim0) x)

/-- The retraction map `e · (-)` of a `multisetSemifreeTheory`-algebra is idempotent. -/
theorem multisetSemifreeRetraction_idem (A : TheoryAlgebra multisetSemifreeTheory.{u}) :
    multisetSemifreeRetraction A ∘ multisetSemifreeRetraction A = multisetSemifreeRetraction A :=
  funext fun x ↦
    ((sigAlgebra_models_multisetSemifreeTheory_iff A.toSigAlgebra).mp A.models).2.2.1 _ x

/-- The product subset `R = S · S` of a `multisetSemifreeTheory`-algebra equals
`Set.range (e · (-))`. -/
theorem multisetSemifreeRetract_eq_range (A : TheoryAlgebra multisetSemifreeTheory.{u}) :
    multisetSemifreeRetract A = Set.range (multisetSemifreeRetraction A) :=
  listSemifreeRetract_eq_range ⟨A.toSigAlgebra, models_listSemifree_of_multisetSemifree A.models⟩

/-- The retraction `e · (-)` fixes every element of `multisetSemifreeRetract A`. -/
theorem multisetSemifreeRetraction_eq_self_of_mem (A : TheoryAlgebra multisetSemifreeTheory.{u})
    {x : A.toSigAlgebra.carrier} (hx : x ∈ multisetSemifreeRetract A) :
    multisetSemifreeRetraction A x = x := by
  obtain ⟨u, v, rfl⟩ := hx
  exact ((sigAlgebra_models_multisetSemifreeTheory_iff A.toSigAlgebra).mp A.models).2.2.1 u v

/-- The commutative semigroup structure on the carrier of a `multisetSemifreeTheory`-algebra. -/
@[instance_reducible]
def multisetSemifreeCommSemigroup (A : TheoryAlgebra multisetSemifreeTheory.{u}) :
    CommSemigroup A.toSigAlgebra.carrier where
  mul x y := A.toSigAlgebra.interp .mul (pairFin x y)
  mul_assoc := ((sigAlgebra_models_multisetSemifreeTheory_iff A.toSigAlgebra).mp A.models).2.2.2
  mul_comm := ((sigAlgebra_models_multisetSemifreeTheory_iff A.toSigAlgebra).mp A.models).1

/-- The commutative monoid structure on the retract `R = S · S` of a
`multisetSemifreeTheory`-algebra, with multiplication induced by `·` and identity `e`. -/
@[instance_reducible]
def multisetSemifreeRetractCommMonoid (A : TheoryAlgebra multisetSemifreeTheory.{u}) :
    CommMonoid (multisetSemifreeRetract A) :=
  { listSemifreeRetractMonoid
      ⟨A.toSigAlgebra, models_listSemifree_of_multisetSemifree A.models⟩ with
    mul_comm := fun x y ↦ Subtype.ext
      (((sigAlgebra_models_multisetSemifreeTheory_iff A.toSigAlgebra).mp A.models).1 x.1 y.1) }

/-! ### Example 4: The Finite Powerset Monad -/

/-- The finite powerset monad `X ↦ Finset X` on `Type u`, with image, singleton, and finite
union. -/
noncomputable def finPowersetMonad : Monad (Type u) where
  toFunctor :=
    { obj X := Finset X
      map {X Y} f := TypeCat.ofHom (@Finset.image _ _ (Classical.decEq Y) f)
      map_id X := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun s ↦ by
        ext x
        change x ∈ @Finset.image _ _ (Classical.decEq X) _root_.id s ↔ x ∈ s
        simp
      map_comp {X Y Z} f g := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun s ↦ by
        ext z
        change z ∈ @Finset.image _ _ (Classical.decEq Z) (g ∘ f) s ↔
          z ∈ @Finset.image _ _ (Classical.decEq Z) g (@Finset.image _ _ (Classical.decEq Y) f s)
        simp only [@Finset.mem_image _ _ (Classical.decEq Z),
          @Finset.mem_image _ _ (Classical.decEq Y), Function.comp_apply]
        exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨f x, ⟨x, hx, rfl⟩, h⟩,
          fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, h⟩⟩ }
  η :=
    { app X := TypeCat.ofHom fun x : X ↦ ({x} : Finset X)
      naturality {X Y} f := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x ↦ by
        ext y
        change y ∈ ({f x} : Finset Y) ↔ y ∈ @Finset.image _ _ (Classical.decEq Y) f {x}
        simp }
  μ :=
    { app X := TypeCat.ofHom fun S : Finset (Finset X) ↦
        @Finset.biUnion _ _ (Classical.decEq X) S _root_.id
      naturality {X Y} f := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun S ↦ by
        ext y
        change y ∈ @Finset.biUnion _ _ (Classical.decEq Y)
            (@Finset.image _ _ (Classical.decEq (Finset Y))
              (@Finset.image _ _ (Classical.decEq Y) f) S) _root_.id ↔
          y ∈ @Finset.image _ _ (Classical.decEq Y) f
            (@Finset.biUnion _ _ (Classical.decEq X) S _root_.id)
        simp only [@Finset.mem_image _ _ (Classical.decEq Y),
          @Finset.mem_biUnion _ _ _ _root_.id (Classical.decEq X),
          @Finset.mem_biUnion _ _ _ _root_.id (Classical.decEq Y),
          @Finset.mem_image _ _ (Classical.decEq (Finset Y)), id_eq]
        exact ⟨fun ⟨_, ⟨s, hs, rfl⟩, hy⟩ ↦ by
            obtain ⟨x, hxs, rfl⟩ := (@Finset.mem_image _ _ (Classical.decEq Y) f s y).mp hy
            exact ⟨x, ⟨s, hs, hxs⟩, rfl⟩,
          fun ⟨x, ⟨s, hs, hxs⟩, hfx⟩ ↦
            ⟨@Finset.image _ _ (Classical.decEq Y) f s, ⟨s, hs, rfl⟩,
              (@Finset.mem_image _ _ (Classical.decEq Y) f s y).mpr ⟨x, hxs, hfx⟩⟩⟩ }
  assoc X := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun 𝒮 ↦ by
    ext x
    change x ∈ @Finset.biUnion _ _ (Classical.decEq X)
        (@Finset.image _ _ (Classical.decEq (Finset X))
          (fun S ↦ @Finset.biUnion _ _ (Classical.decEq X) S _root_.id) 𝒮) _root_.id ↔
      x ∈ @Finset.biUnion _ _ (Classical.decEq X)
        (@Finset.biUnion _ _ (Classical.decEq (Finset X)) 𝒮 _root_.id) _root_.id
    simp only [@Finset.mem_biUnion _ _ _ _root_.id (Classical.decEq X),
      @Finset.mem_biUnion _ _ _ _root_.id (Classical.decEq (Finset X)),
      @Finset.mem_image _ _ (Classical.decEq (Finset X)), id_eq]
    exact ⟨fun ⟨_, ⟨S, hS, rfl⟩, hx⟩ ↦ by
        obtain ⟨s, hsS, hxs⟩ := (@Finset.mem_biUnion _ _ S _root_.id (Classical.decEq X) x).mp hx
        exact ⟨s, ⟨S, hS, hsS⟩, hxs⟩,
      fun ⟨s, ⟨S, hS, hsS⟩, hxs⟩ ↦
        ⟨@Finset.biUnion _ _ (Classical.decEq X) S _root_.id, ⟨S, hS, rfl⟩,
          (@Finset.mem_biUnion _ _ S _root_.id (Classical.decEq X) x).mpr ⟨s, hsS, hxs⟩⟩⟩
  left_unit X := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun s ↦ by
    ext x
    change x ∈ @Finset.biUnion _ _ (Classical.decEq X) ({s} : Finset (Finset X)) _root_.id ↔ x ∈ s
    simp
  right_unit X := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun s ↦ by
    ext x
    change x ∈ @Finset.biUnion _ _ (Classical.decEq X)
        (@Finset.image _ _ (Classical.decEq (Finset X)) (fun a ↦ ({a} : Finset X)) s) _root_.id ↔
      x ∈ s
    simp [@Finset.mem_biUnion _ _ _ _root_.id (Classical.decEq X),
      @Finset.mem_image _ _ (Classical.decEq (Finset X))]

@[simp]
theorem finPowersetMonad_obj (X : Type u) : finPowersetMonad.obj X = Finset X := rfl

@[simp]
theorem finPowersetMonad_η_app_apply (X : Type u) (x : X) :
    (dsimp% finPowersetMonad.η.app X x) = ({x} : Finset X) := rfl

/-- Membership characterization for `finPowersetMonad.map`. -/
theorem mem_finPowersetMonad_map {X Y : Type u} (f : X ⟶ Y) (s : Finset X) (y : Y) :
    y ∈ (dsimp% finPowersetMonad.map f s : Finset Y) ↔ ∃ x ∈ s, f x = y :=
  @Finset.mem_image _ _ (Classical.decEq Y) f s y

/-- Membership characterization for `finPowersetMonad.μ`. -/
theorem mem_finPowersetMonad_μ {X : Type u} (S : Finset (Finset X)) (x : X) :
    x ∈ (dsimp% finPowersetMonad.μ.app X S : Finset X) ↔ ∃ s ∈ S, x ∈ s := by
  change x ∈ @Finset.biUnion _ _ (Classical.decEq X) S _root_.id ↔ _
  simpa only [id_eq] using @Finset.mem_biUnion _ _ S _root_.id (Classical.decEq X) x

/-- The algebraic theory of join-semilattices with bottom, extending `commMonoidTheory` with
idempotence `v · v = v`. -/
@[reducible]
def joinSemilatticeTheory : AlgTheory.{u} where
  sig := monoidSig
  eqs := commMonoidTheory.eqs ∪
    {(monoidMul (.var (varNat 0)) (.var (varNat 0)), .var (varNat 0))}

/-- Operation-level characterization of models of `joinSemilatticeTheory`. -/
theorem sigAlgebra_models_joinSemilatticeTheory_iff (A : SigAlgebra monoidSig.{u}) :
    A.Models joinSemilatticeTheory.eqs ↔
      (∀ x y z : A.carrier,
        A.interp .mul (pairFin (A.interp .mul (pairFin x y)) z) =
          A.interp .mul (pairFin x (A.interp .mul (pairFin y z)))) ∧
      (∀ x : A.carrier, A.interp .mul (pairFin (A.interp .e Fin.elim0) x) = x) ∧
      (∀ x : A.carrier, A.interp .mul (pairFin x (A.interp .e Fin.elim0)) = x) ∧
      (∀ x y : A.carrier,
        A.interp .mul (pairFin x y) = A.interp .mul (pairFin y x)) ∧
      (∀ x : A.carrier, A.interp .mul (pairFin x x) = x) := by
  constructor
  · intro hA
    obtain ⟨hassoc, hlid, hrid, hcomm⟩ :=
      (sigAlgebra_models_commMonoidTheory_iff A).mp fun e he ↦ hA e (Or.inl he)
    exact ⟨hassoc, hlid, hrid, hcomm, fun x ↦ by simpa using hA _ (Or.inr rfl) (fun _ ↦ x)⟩
  · rintro ⟨hassoc, hlid, hrid, hcomm, hidem⟩ e (hCM | hI) σ
    · exact (sigAlgebra_models_commMonoidTheory_iff A).mpr ⟨hassoc, hlid, hrid, hcomm⟩ e hCM σ
    · cases hI; simpa using hidem (σ (varNat 0))

private def evalFinsetJoinSemilattice (A : TheoryAlgebra joinSemilatticeTheory.{u})
    (s : Finset A.toSigAlgebra.carrier) : A.toSigAlgebra.carrier :=
  have h := (sigAlgebra_models_joinSemilatticeTheory_iff A.toSigAlgebra).mp A.models
  @Finset.fold _ _ (fun x y ↦ A.toSigAlgebra.interp .mul (pairFin x y))
    ⟨h.2.2.2.1⟩ ⟨h.1⟩ (A.toSigAlgebra.interp .e Fin.elim0) _root_.id s

private theorem evalFinsetJoinSemilattice_empty (A : TheoryAlgebra joinSemilatticeTheory.{u}) :
    evalFinsetJoinSemilattice A ∅ = A.toSigAlgebra.interp .e Fin.elim0 := by
  have h := (sigAlgebra_models_joinSemilatticeTheory_iff A.toSigAlgebra).mp A.models
  let _ : Std.Commutative (fun x y ↦ A.toSigAlgebra.interp .mul (pairFin x y)) := ⟨h.2.2.2.1⟩
  let _ : Std.Associative (fun x y ↦ A.toSigAlgebra.interp .mul (pairFin x y)) := ⟨h.1⟩
  exact Finset.fold_empty

private theorem evalFinsetJoinSemilattice_singleton (A : TheoryAlgebra joinSemilatticeTheory.{u})
    (x : A.toSigAlgebra.carrier) :
    evalFinsetJoinSemilattice A {x} = x :=
  ((sigAlgebra_models_joinSemilatticeTheory_iff A.toSigAlgebra).mp A.models).2.2.1 x

private theorem evalFinsetJoinSemilattice_insert (A : TheoryAlgebra joinSemilatticeTheory.{u})
    [DecidableEq A.toSigAlgebra.carrier]
    (x : A.toSigAlgebra.carrier) (s : Finset A.toSigAlgebra.carrier) :
    evalFinsetJoinSemilattice A (insert x s) =
      A.toSigAlgebra.interp .mul (pairFin x (evalFinsetJoinSemilattice A s)) := by
  have h := (sigAlgebra_models_joinSemilatticeTheory_iff A.toSigAlgebra).mp A.models
  exact @Finset.fold_insert_idem _ _ (fun u v ↦ A.toSigAlgebra.interp .mul (pairFin u v))
    ⟨h.2.2.2.1⟩ ⟨h.1⟩ _ _ _ _ _ ⟨h.2.2.2.2⟩

private theorem evalFinsetJoinSemilattice_union (A : TheoryAlgebra joinSemilatticeTheory.{u})
    [DecidableEq A.toSigAlgebra.carrier] (s t : Finset A.toSigAlgebra.carrier) :
    evalFinsetJoinSemilattice A (s ∪ t) =
      A.toSigAlgebra.interp .mul
        (pairFin (evalFinsetJoinSemilattice A s) (evalFinsetJoinSemilattice A t)) := by
  have h := (sigAlgebra_models_joinSemilatticeTheory_iff A.toSigAlgebra).mp A.models
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.empty_union, evalFinsetJoinSemilattice_empty]
    exact (h.2.1 (evalFinsetJoinSemilattice A t)).symm
  | insert x s' _ ih =>
    rw [Finset.insert_union, evalFinsetJoinSemilattice_insert, evalFinsetJoinSemilattice_insert,
      ih, h.1]

private theorem powersetAlg_union (X : finPowersetMonad.Algebra)
    [DecidableEq X.A] (s t : Finset X.A) :
    X.a ({X.a s, X.a t} : Finset X.A) = X.a (s ∪ t : Finset X.A) := by
  let aFun : Finset X.A → X.A := X.a
  have h := CategoryTheory.types_congr_hom X.assoc ({s, t} : Finset (Finset X.A))
  have hL : (dsimp% finPowersetMonad.μ.app X.A ({s, t} : Finset (Finset X.A)) : Finset X.A) =
      s ∪ t := by
    apply Finset.ext; intro x; simp [mem_finPowersetMonad_μ]
  have hR : (dsimp% finPowersetMonad.map (TypeCat.ofHom aFun)
      ({s, t} : Finset (Finset X.A)) : Finset X.A) = ({aFun s, aFun t} : Finset X.A) := by
    apply Finset.ext; intro y
    refine (mem_finPowersetMonad_map (f := TypeCat.ofHom aFun)
      ({s, t} : Finset (Finset X.A)) y).trans ?_
    simp [eq_comm]
  change aFun (dsimp% finPowersetMonad.μ.app X.A ({s, t} : Finset (Finset X.A)) : Finset X.A) =
    aFun (dsimp% finPowersetMonad.map (TypeCat.ofHom aFun)
      ({s, t} : Finset (Finset X.A)) : Finset X.A) at h
  rw [hL, hR] at h
  exact h.symm

/-- The theory of join-semilattices with bottom is an algebraic presentation of
`finPowersetMonad`. -/
theorem joinSemilatticeTheory_isAlgebraicPresentation :
    IsAlgebraicPresentation joinSemilatticeTheory.{u} finPowersetMonad.{u} := by
  refine isAlgebraicPresentation_of_concreteBijection evalFinsetJoinSemilattice
    (fun A x ↦ evalFinsetJoinSemilattice_singleton A x)
    (fun A (S : Finset (Finset A.toSigAlgebra.carrier)) ↦ by
      classical
      have hμ : ∀ T : Finset (Finset A.toSigAlgebra.carrier),
          (dsimp% finPowersetMonad.μ.app A.toSigAlgebra.carrier T :
            Finset A.toSigAlgebra.carrier) = T.biUnion _root_.id := fun T ↦ by
        apply Finset.ext; intro x; simp [mem_finPowersetMonad_μ]
      have hMap : ∀ T : Finset (Finset A.toSigAlgebra.carrier),
          (dsimp% finPowersetMonad.map (TypeCat.ofHom (evalFinsetJoinSemilattice A)) T :
            Finset A.toSigAlgebra.carrier) = T.image (evalFinsetJoinSemilattice A) := fun T ↦ by
        apply Finset.ext; intro y; simp [mem_finPowersetMonad_map]
      change evalFinsetJoinSemilattice A
          (dsimp% finPowersetMonad.μ.app _ S : Finset _) =
        evalFinsetJoinSemilattice A
          (dsimp% finPowersetMonad.map (TypeCat.ofHom (evalFinsetJoinSemilattice A)) S : Finset _)
      rw [hμ S, hMap S]
      induction S using Finset.induction_on with
      | empty => simp
      | insert s S' _ ih =>
        rw [Finset.biUnion_insert, Finset.image_insert, evalFinsetJoinSemilattice_union,
          evalFinsetJoinSemilattice_insert, ih]; rfl)
    (fun {A B} g (s : Finset A.toSigAlgebra.carrier) ↦ by
      classical
      have hMap : ∀ t : Finset A.toSigAlgebra.carrier,
          (dsimp% finPowersetMonad.map (TypeCat.ofHom g.toFun) t :
            Finset B.toSigAlgebra.carrier) = t.image g.toFun := fun t ↦ by
        apply Finset.ext; intro y; simp [mem_finPowersetMonad_map]
      change evalFinsetJoinSemilattice B
          (dsimp% finPowersetMonad.map (TypeCat.ofHom g.toFun) s : Finset _) =
        g.toFun (evalFinsetJoinSemilattice A s)
      rw [hMap s]
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.image_empty, evalFinsetJoinSemilattice_empty, evalFinsetJoinSemilattice_empty]
        have hg := g.map_op' .e Fin.elim0
        rw [fin0_eq_elim0 (g.toFun ∘ Fin.elim0)] at hg
        exact hg.symm
      | insert x s' _ ih =>
        rw [Finset.image_insert, evalFinsetJoinSemilattice_insert,
          evalFinsetJoinSemilattice_insert, ih]
        have hm := g.map_op' .mul (pairFin x (evalFinsetJoinSemilattice A s'))
        rw [comp_pairFin] at hm
        exact hm.symm)
    (fun X op xs ↦ match op with
      | .e => X.a (∅ : Finset X.A)
      | .mul => X.a (@Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq X.A))
          (xs 0) {xs 1} : Finset X.A))
    (fun X ↦ by
      classical
      have hunit : ∀ x : X.A, X.a ({x} : Finset X.A) = x := fun x ↦
        CategoryTheory.types_congr_hom X.unit x
      have hpair : ∀ x y : X.A,
          (@Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq X.A)) x {y} : Finset X.A) =
            ({x, y} : Finset X.A) := fun x y ↦ by apply Finset.ext; intro z; simp
      refine (sigAlgebra_models_joinSemilatticeTheory_iff _).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro x y z
        simp only [pairFin_zero, pairFin_one]; rw [hpair, hpair, hpair, hpair]
        have hu : (({x, y} : Finset X.A) ∪ {z}) = ({x} ∪ {y, z}) := by
          apply Finset.ext; intro w; simp; tauto
        calc
          X.a ({X.a ({x, y} : Finset X.A), z} : Finset X.A)
            = X.a ({X.a ({x, y} : Finset X.A), X.a ({z} : Finset X.A)} : Finset X.A) := by
              rw [hunit z]
          _ = X.a (({x, y} ∪ {z}) : Finset X.A) := powersetAlg_union X {x, y} {z}
          _ = X.a (({x} ∪ {y, z}) : Finset X.A) := congrArg X.a hu
          _ = X.a ({X.a ({x} : Finset X.A), X.a ({y, z} : Finset X.A)} : Finset X.A) :=
              (powersetAlg_union X {x} {y, z}).symm
          _ = X.a ({x, X.a ({y, z} : Finset X.A)} : Finset X.A) := by rw [hunit x]
      · intro x
        simp only [pairFin_zero, pairFin_one]; rw [hpair]
        calc
          X.a ({X.a (∅ : Finset X.A), x} : Finset X.A)
            = X.a ({X.a (∅ : Finset X.A), X.a ({x} : Finset X.A)} : Finset X.A) := by rw [hunit x]
          _ = X.a ((∅ ∪ {x}) : Finset X.A) := powersetAlg_union X ∅ {x}
          _ = x := by rw [Finset.empty_union, hunit x]
      · intro x
        simp only [pairFin_zero, pairFin_one]; rw [hpair]
        calc
          X.a ({x, X.a (∅ : Finset X.A)} : Finset X.A)
            = X.a ({X.a ({x} : Finset X.A), X.a (∅ : Finset X.A)} : Finset X.A) := by rw [hunit x]
          _ = X.a (({x} ∪ ∅) : Finset X.A) := powersetAlg_union X {x} ∅
          _ = x := by rw [Finset.union_empty, hunit x]
      · intro x y
        simp only [pairFin_zero, pairFin_one]; rw [hpair, hpair]
        have hxy : ({x, y} : Finset X.A) = {y, x} := by apply Finset.ext; intro z; simp [or_comm]
        exact congrArg X.a hxy
      · intro x
        simp only [pairFin_zero, pairFin_one]; rw [hpair]
        have hxx : ({x, x} : Finset X.A) = {x} := by apply Finset.ext; intro z; simp
        rw [hxx, hunit x])
    (fun {X Y} g op xs ↦ by
      classical
      cases op with
      | e =>
        have h := CategoryTheory.types_congr_hom g.h (∅ : Finset X.A)
        have hEmpty : (dsimp% finPowersetMonad.map g.f (∅ : Finset X.A) : Finset Y.A) = ∅ := by
          apply Finset.ext; intro y; simp [mem_finPowersetMonad_map]
        change Y.a (dsimp% finPowersetMonad.map g.f (∅ : Finset X.A) : Finset Y.A) =
          g.f (X.a (∅ : Finset X.A)) at h
        rw [hEmpty] at h
        exact h.symm
      | mul =>
        have hPairX : (@Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq X.A))
            (xs 0) {xs 1} : Finset X.A) = ({xs 0, xs 1} : Finset X.A) := by
          apply Finset.ext; intro x; simp
        have hPairY : (@Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq Y.A))
            (g.f (xs 0)) {g.f (xs 1)} : Finset Y.A) = ({g.f (xs 0), g.f (xs 1)} : Finset Y.A) := by
          apply Finset.ext; intro y; simp
        have h := CategoryTheory.types_congr_hom g.h ({xs 0, xs 1} : Finset X.A)
        have hMap : (dsimp% finPowersetMonad.map g.f ({xs 0, xs 1} : Finset X.A) : Finset Y.A) =
            ({g.f (xs 0), g.f (xs 1)} : Finset Y.A) := by
          apply Finset.ext; intro y; simp [mem_finPowersetMonad_map, eq_comm]
        change Y.a (dsimp% finPowersetMonad.map g.f ({xs 0, xs 1} : Finset X.A) : Finset Y.A) =
          g.f (X.a ({xs 0, xs 1} : Finset X.A)) at h
        rw [hMap] at h
        change g.f (X.a (@Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq X.A))
            (xs 0) {xs 1} : Finset X.A)) =
          Y.a (@Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq Y.A))
            (g.f (xs 0)) {g.f (xs 1)} : Finset Y.A)
        rw [hPairX, hPairY]
        exact h.symm)
    (fun A op xs ↦ by
      classical
      cases op with
      | e => rw [fin0_eq_elim0 xs]; exact evalFinsetJoinSemilattice_empty A
      | mul =>
        have hPair : (@Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq _))
            (xs 0) {xs 1} : Finset A.toSigAlgebra.carrier) = ({xs 0, xs 1} : Finset _) := by
          apply Finset.ext; intro x; simp
        dsimp only []
        change evalFinsetJoinSemilattice A
            (@Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq _))
              (xs 0) {xs 1} : Finset A.toSigAlgebra.carrier) = _
        rw [hPair, evalFinsetJoinSemilattice_insert, evalFinsetJoinSemilattice_singleton,
          ← fin2_eq_pairFin xs])
    (fun X (s : Finset X.A) ↦ by
      classical
      have hunit : ∀ x : X.A, X.a ({x} : Finset X.A) = x := fun x ↦
        CategoryTheory.types_congr_hom X.unit x
      have hpair : ∀ x y : X.A,
          (@Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq X.A)) x {y} : Finset X.A) =
            ({x, y} : Finset X.A) := fun x y ↦ by apply Finset.ext; intro z; simp
      induction s using Finset.induction_on with
      | empty => exact evalFinsetJoinSemilattice_empty _
      | insert x s' _ ih =>
        rw [evalFinsetJoinSemilattice_insert, ih]
        change X.a (@Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq X.A)) x
            {X.a s'} : Finset X.A) = X.a (insert x s' : Finset X.A)
        rw [hpair]
        calc
          X.a ({x, X.a s'} : Finset X.A)
            = X.a ({X.a ({x} : Finset X.A), X.a s'} : Finset X.A) := by rw [hunit x]
          _ = X.a (({x} ∪ s') : Finset X.A) := powersetAlg_union X {x} s'
          _ = X.a (insert x s' : Finset X.A) := by rw [Finset.singleton_union])

/-- The simplified algebraic theory presenting `semifreeMonad finPowersetMonad`, extending
`multisetSemifreeTheory` with `v · v = e · v`. -/
@[reducible]
def powersetSemifreeTheory : AlgTheory.{u} where
  sig := monoidSig
  eqs := multisetSemifreeTheory.eqs ∪
    {(monoidMul (.var (varNat 0)) (.var (varNat 0)),
      monoidMul monoidE (.var (varNat 0)))}

/-- Operation-level characterization of models of `powersetSemifreeTheory`. -/
theorem sigAlgebra_models_powersetSemifreeTheory_iff (A : SigAlgebra monoidSig.{u}) :
    A.Models powersetSemifreeTheory.eqs ↔
      (∀ x y : A.carrier,
        A.interp .mul (pairFin x y) = A.interp .mul (pairFin y x)) ∧
      (A.interp .mul (pairFin (A.interp .e Fin.elim0) (A.interp .e Fin.elim0)) =
        A.interp .e Fin.elim0) ∧
      (∀ x y : A.carrier,
        A.interp .mul (pairFin (A.interp .e Fin.elim0) (A.interp .mul (pairFin x y))) =
          A.interp .mul (pairFin x y)) ∧
      (∀ x y z : A.carrier,
        A.interp .mul (pairFin (A.interp .mul (pairFin x y)) z) =
          A.interp .mul (pairFin x (A.interp .mul (pairFin y z)))) ∧
      (∀ x : A.carrier,
        A.interp .mul (pairFin x x) =
          A.interp .mul (pairFin (A.interp .e Fin.elim0) x)) := by
  constructor
  · intro hA
    obtain ⟨hcomm, hidemE, hleftIdMul, hassoc⟩ :=
      (sigAlgebra_models_multisetSemifreeTheory_iff A).mp fun e he ↦ hA e (Or.inl he)
    exact ⟨hcomm, hidemE, hleftIdMul, hassoc, fun x ↦ by simpa using hA _ (Or.inr rfl) (fun _ ↦ x)⟩
  · rintro ⟨hcomm, hidemE, hleftIdMul, hassoc, hidem⟩ e (hM | hI) σ
    · exact (sigAlgebra_models_multisetSemifreeTheory_iff A).mpr
        ⟨hcomm, hidemE, hleftIdMul, hassoc⟩ e hM σ
    · cases hI; simpa using hidem (σ (varNat 0))

/-- Extending a `powersetSemifreeTheory`-model by `a(x) = e · x` yields a model of
`semifreeTheory joinSemilatticeTheory`. -/
theorem addNewAFromE_models_semifreeJoinSemilattice {A : SigAlgebra monoidSig.{u}}
    (hA : A.Models powersetSemifreeTheory.eqs) :
    SigAlgebra.Models ⟨A.carrier, addNewAFromEInterp A⟩
      (semifreeTheory joinSemilatticeTheory).eqs := by
  obtain ⟨_, _, _, _, hidem⟩ := (sigAlgebra_models_powersetSemifreeTheory_iff A).mp hA
  have hCM := addNewAFromE_models_semifreeCommMonoid (fun e he ↦ hA e (Or.inl he))
  obtain ⟨hidemA, haFront, haInside, haSubst⟩ :=
    (sigAlgebra_models_semifreeTheory_iff commMonoidTheory ⟨A.carrier, addNewAFromEInterp A⟩).mp hCM
  refine (sigAlgebra_models_semifreeTheory_iff joinSemilatticeTheory
      ⟨A.carrier, addNewAFromEInterp A⟩).mpr ⟨hidemA, haFront, haInside, fun s t hmem σ ↦ ?_⟩
  rcases hmem with hC | hI
  · exact haSubst s t hC σ
  · cases hI
    have hIn := haInside .mul (pairFin (σ (varNat 0)) (σ (varNat 0)))
    have hPair : (fun i : Fin 2 ↦ addNewAFromEInterp A .newA fun _ ↦
        pairFin (σ (varNat 0)) (σ (varNat 0)) i) =
        pairFin (addNewAFromEInterp A .newA fun _ ↦ σ (varNat 0))
          (addNewAFromEInterp A .newA fun _ ↦ σ (varNat 0)) := by
      funext i; rcases i with ⟨_ | _ | _, h⟩ <;> [rfl; rfl; omega]
    rw [hPair] at hIn
    simp only [eval_liftTerm_monoidMul, liftTerm_var, SigAlgebra.eval_var]
    exact hIn.trans (hidem (σ (varNat 0)))

/-- Restricting a model of `semifreeTheory joinSemilatticeTheory` to `monoidSig` yields a model of
`powersetSemifreeTheory`. -/
theorem restrictOld_models_powersetSemifree
    (B : TheoryAlgebra (semifreeTheory joinSemilatticeTheory.{u})) :
    B.toSigAlgebra.restrictOld.Models powersetSemifreeTheory.eqs := by
  obtain ⟨hcomm, hidemE, hleftIdMul, hassoc⟩ :=
    (sigAlgebra_models_multisetSemifreeTheory_iff B.toSigAlgebra.restrictOld).mp
      (restrictOld_models_multisetSemifree (restrictSemifreeAlg (fun _ ↦ Or.inl) B))
  refine (sigAlgebra_models_powersetSemifreeTheory_iff B.toSigAlgebra.restrictOld).mpr
    ⟨hcomm, hidemE, hleftIdMul, hassoc, fun (x : B.toSigAlgebra.carrier) ↦ ?_⟩
  have hLeft : B.toSigAlgebra.interp (.old .mul)
      (pairFin (B.toSigAlgebra.interp (.old .e) Fin.elim0) x) =
      B.toSigAlgebra.interp .newA (fun _ ↦ x) := by
    have h := semifree_models_eq_of_var_right B (Or.inl (Or.inl MonoidEq.leftId))
      (Term.depth_op_pos _ _) (fun _ ↦ x)
    have hL := (eval_liftTerm_monoidMul B.toSigAlgebra (fun _ : Variables ↦ x) monoidE
      (.var (varNat 0))).symm.trans h
    have hE := eval_liftTerm_monoidE B.toSigAlgebra (fun _ : Variables ↦ x)
    rw [hE, liftTerm_var, SigAlgebra.eval_var] at hL
    exact hL
  have hIdem : B.toSigAlgebra.interp (.old .mul) (pairFin x x) =
      B.toSigAlgebra.interp .newA (fun _ ↦ x) := by
    have h := semifree_models_eq_of_var_right B (Or.inr rfl)
      (Term.depth_op_pos _ _) (fun _ ↦ x)
    have hI := (eval_liftTerm_monoidMul B.toSigAlgebra (fun _ : Variables ↦ x) (.var (varNat 0))
      (.var (varNat 0))).symm.trans h
    rw [liftTerm_var, SigAlgebra.eval_var] at hI
    exact hI
  exact hIdem.trans hLeft.symm

/-- Concrete isomorphism between `TheoryAlgebra powersetSemifreeTheory` and
`TheoryAlgebra (semifreeTheory joinSemilatticeTheory)` via `a(x) := e · x`. -/
def powersetSemifreeTheoryConcreteIso :
    ConcreteCategoryIso (TheoryAlgebra.forget powersetSemifreeTheory.{u})
      (TheoryAlgebra.forget (semifreeTheory joinSemilatticeTheory.{u})) :=
  concreteIsoOfSameCarrier
    (fun A ↦ addNewAFromEInterp A.toSigAlgebra)
    (fun A ↦ addNewAFromE_models_semifreeJoinSemilattice A.models)
    (fun B f xs ↦ B.toSigAlgebra.interp (.old f) xs)
    (fun B ↦ restrictOld_models_powersetSemifree B)
    (fun g op xs ↦ hom_map_addNewAFromEInterp g.toSigAlgebraHom op xs)
    (fun g f xs ↦ g.map_op' (.old f) xs)
    (fun _ _ _ ↦ rfl)
    (fun B op xs ↦ by
      cases op with
      | old _ => rfl
      | newA =>
        have h := semifree_models_eq_of_var_right B (Or.inl (Or.inl MonoidEq.leftId))
          (Term.depth_op_pos _ _) (fun _ ↦ xs 0)
        have hxs : (fun _ : Fin 1 ↦ xs 0) = xs := funext fun i ↦ by rw [Fin.eq_zero i]
        have hL := (eval_liftTerm_monoidMul B.toSigAlgebra (fun _ : Variables ↦ xs 0) monoidE
          (.var (varNat 0))).symm.trans h
        have hE := eval_liftTerm_monoidE B.toSigAlgebra (fun _ : Variables ↦ xs 0)
        rw [hE, liftTerm_var, SigAlgebra.eval_var, hxs] at hL
        exact hL)

/-- `powersetSemifreeTheory` is an algebraic presentation of `semifreeMonad finPowersetMonad`. -/
theorem powersetSemifreeTheory_isAlgebraicPresentation :
    IsAlgebraicPresentation powersetSemifreeTheory.{u} (semifreeMonad finPowersetMonad.{u}) :=
  isAlgebraicPresentation_of_concreteCategoryIso powersetSemifreeTheoryConcreteIso
    (semifreeTheory_isAlgebraicPresentation joinSemilatticeTheory_isAlgebraicPresentation)

end Papers.arxiv_2205_05392

end
