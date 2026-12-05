module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Militaru, "Crossed products of
   4-algebras. Applications", arXiv:2204.09474, https://arxiv.org/abs/2204.09474, DOI:
   https://doi.org/10.1016/j.jalgebra.2022.10.002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09474.Metabelian
public import Papers.arxiv_2204_09474.OppositeScalar
public import Papers.arxiv_2204_09474.ScalarCohomology

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Formalization Notes, Counterexamples, and Sharp Repairs for `arXiv:2204.09474`

Compiling Lean 4 counterexamples and sharp repaired theorems for all four mathematical and
typographical errata found in G. Militaru, *Crossed products of 4-algebras. Applications*
(`main.tex`). All results are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Erratum 1 (`\relabel{eileberg}` & `\selabel{prel}`, `a²(ab) = 0` & self-module over
  `ZMod 3`)**: `isFourAlgebra_char3GuzzoCounterexample_witness`,
  `char3GuzzoCounterexample_not_sq_mul_mul_eq_zero`, `char3GuzzoCounterexample_not_self_isModule`,
  `guzzo_benh_repaired_of_isUnit_cube_sub`, `self_isModule_repaired`
- **Erratum 2 (`\prlabel{cohocflagbb}`, failure of split `CT(V)` equations over `ZMod 3`)**:
  `f3Witness_isFourAlgebra_erratum`, `f3Witness_not_split`,
  `f3Witness_mul_theta_F_ne_zero_erratum`, `f3Witness_mul_sq_theta_ne_zero_erratum`,
  `cohocflagbbRepairedSharp`, `cohocflagbbRepairedSplit`
- **Erratum 3 (`\exlabel{dimmici}` (3), `n, m ≥ 1` edge case for `dim ≤ 1`)**:
  `abelianAlg_fin1_isFourAlgebra_isMetabelianAlg`,
  `abelianAlg_fin1_not_exists_pos_metabelianAlg`, `metabelian_classification_repaired_nonneg`,
  `metabelian_classification_repaired_pos`
- **Erratum 4 (`\exlabel{abelian}` (2), basis multiplication typo `e_j ·_V e_j`)**:
  `twisted_product_ei_ej_typo_false`, `twisted_product_ei_ej_repaired`

## Source correspondence

- `main.tex`:
  - `\selabel{prel}` (lines 183–188) and `\relabel{eileberg}` (lines 240–241): Erratum 1.
  - `\prlabel{cohocflagbb}` & `\eqlabel{trif}` (lines 853–869): Erratum 2.
  - `\exlabel{dimmici}` (3) (lines 205–215): Erratum 3.
  - `\exlabel{abelian}` (2) & `\eqlabel{twpr222}` (lines 360–366): Erratum 4 (note also the
    same `e_j ·_V e_j` typographical slip in `\exlabel{unumic}`, `\eqlabel{twpr222bb}`, line 479,
    where `codimOneDerived_decomposition` and `codimOneDerived_basis_mul` formalize
    `\exlabel{unumic}` directly with `e_i * e_j` and `(x * x) * F`).
-/

public section

namespace Papers.arxiv_2204_09474

open FourAlgebra
open NonAssocAlg (IsMetabelianAlg)

/-! ### 1. Characteristic-`3` sharpness of `a²(ab) = 0` and regular `A`-modules -/

section Erratum1GuzzoBenh

/-- The `5`-dimensional algebra `LinearMap.BilinAlg char3GuzzoCounterexampleMul` over `ZMod 3` is a
`4`-algebra (`char = 3 ≠ 2`). -/
theorem isFourAlgebra_char3GuzzoCounterexample_witness :
    IsFourAlgebra (LinearMap.BilinAlg char3GuzzoCounterexampleMul) :=
  isFourAlgebra_char3GuzzoCounterexample

/-- In `LinearMap.BilinAlg char3GuzzoCounterexampleMul` over `ZMod 3`, `(a * a) * (a * b) = 0`
fails, showing that `Invertible (2 : R)` alone is insufficient. -/
theorem char3GuzzoCounterexample_not_sq_mul_mul_eq_zero :
    ¬ ∀ a b : LinearMap.BilinAlg char3GuzzoCounterexampleMul, (a * a) * (a * b) = 0 := by
  intro hall
  obtain ⟨a, b, hab⟩ := char3GuzzoCounterexample_witness_ne_zero
  exact hab (hall a b)

/-- Over `ZMod 3` (`char = 3 ≠ 2`), `LinearMap.BilinAlg char3GuzzoCounterexampleMul` is not a
module over itself under `a ▷ b = a * b`, refuting the unguarded claim of Remark 1.3
(`\relabel{eileberg}`). -/
theorem char3GuzzoCounterexample_not_self_isModule :
    ¬ IsModule (mulBilin (ZMod 3) (LinearMap.BilinAlg char3GuzzoCounterexampleMul)) :=
  not_isModule_char3GuzzoCounterexample

/-- Sharp repair of the Guzzo–Benh identity `a² (a b) = 0`: it holds over any ring `R` in which
`2` is invertible and some `c : R` satisfies `IsUnit (c ^ 3 - c)`. -/
theorem guzzo_benh_repaired_of_isUnit_cube_sub {R A : Type*} [Ring R] [Invertible (2 : R)]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    [IsFourAlgebra A] {c : R} (hc : IsUnit (c ^ 3 - c)) (a b : A) :
    (a * a) * (a * b) = 0 :=
  sq_mul_mul_eq_zero_of_isUnit_cube_sub hc a b

/-- Sharp repair of Remark 1.3 (`\relabel{eileberg}`): `A` is a module over itself whenever
`2` is invertible in `R` and some `c : R` satisfies `IsUnit (c ^ 3 - c)`. -/
theorem self_isModule_repaired {R A : Type*} [Ring R] [Invertible (2 : R)]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R R A] [IsScalarTower R A A]
    [SMulCommClass R A A] [IsFourAlgebra A] (hc : ∃ c : R, IsUnit (c ^ 3 - c)) :
    IsModule (mulBilin R A) :=
  self_isModule_of_isUnit_cube_sub hc

end Erratum1GuzzoBenh

/-! ### 2. Failure of split `CT(V)` equations over `ZMod 3` (`\prlabel{cohocflagbb}`) -/

section Erratum2OppositeScalarF3

/-- The crossed product over `ZMod 3` built from `(f3OppositeScalarTheta, f3OppositeScalarF,
f3OppositeScalarMul)` is a `7`-dimensional `4`-algebra (`char = 3 ≠ 2`). -/
theorem f3Witness_isFourAlgebra_erratum :
    IsFourAlgebra (OppositeScalarExt f3OppositeScalarTheta f3OppositeScalarF
      f3OppositeScalarMul) :=
  isFourAlgebra_f3Witness

/-- The `ZMod 3` witness violates the split `CT(V)` equations (`\eqlabel{trif}`). -/
theorem f3Witness_not_split :
    ¬ IsOppositeScalarSplitTriple f3OppositeScalarTheta f3OppositeScalarF f3OppositeScalarMul :=
  not_isOppositeScalarSplitTriple_f3Witness

/-- In the `ZMod 3` witness, `f3OppositeScalarMul (θ e₀) F ≠ 0`. -/
theorem f3Witness_mul_theta_F_ne_zero_erratum :
    f3OppositeScalarMul (f3OppositeScalarTheta (Pi.single 0 1)) f3OppositeScalarF ≠ 0 :=
  f3Witness_mul_theta_F_ne_zero

/-- In the `ZMod 3` witness, `f3OppositeScalarMul (e₀²) (θ e₀) ≠ 0`. -/
theorem f3Witness_mul_sq_theta_ne_zero_erratum :
    f3OppositeScalarMul (f3OppositeScalarMul (Pi.single 0 1) (Pi.single 0 1))
      (f3OppositeScalarTheta (Pi.single 0 1)) ≠ 0 :=
  f3Witness_mul_sq_theta_ne_zero

/-- Sharp unconditional repair of `\prlabel{cohocflagbb}` over any commutative ring `R` with
`2` invertible (including `ZMod 3`): `crossedSystems R (AbelianAlg R) V` bijects with
`oppositeScalarTriples R V`. -/
def cohocflagbbRepairedSharp {R V : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup V] [Module R V] :
    crossedSystems R (AbelianAlg R) V ≃ oppositeScalarTriples R V :=
  crossedSystemsOppositeScalarEquiv

@[simp] theorem cohocflagbbRepairedSharp_apply {R V : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup V] [Module R V] (c : crossedSystems R (AbelianAlg R) V) :
    cohocflagbbRepairedSharp c = crossedSystemsOppositeScalarEquiv c := by rfl

@[simp] theorem cohocflagbbRepairedSharp_symm_apply {R V : Type*} [CommRing R]
    [Invertible (2 : R)] [AddCommGroup V] [Module R V] (t : oppositeScalarTriples R V) :
    (cohocflagbbRepairedSharp (R := R) (V := V)).symm t =
      crossedSystemsOppositeScalarEquiv.symm t := by rfl

/-- Sharp split repair of `\prlabel{cohocflagbb}`: under `Invertible (2 : R)` and
`IsUnit (c ^ 3 - c)`, `crossedSystems R (AbelianAlg R) V` bijects with split triples satisfying
`IsOppositeScalarSplitTriple`. -/
def cohocflagbbRepairedSplit {R V : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup V] [Module R V] {c : R} (hc : IsUnit (c ^ 3 - c)) :
    crossedSystems R (AbelianAlg R) V ≃
      {t : (V →ₗ[R] V) × V × (V →ₗ[R] V →ₗ[R] V) //
        IsOppositeScalarSplitTriple t.1 t.2.1 t.2.2} :=
  crossedSystemsOppositeScalarEquiv.trans
    (Equiv.subtypeEquivRight fun t ↦
      (mem_oppositeScalarTriples_iff R V t).trans
        (isOppositeScalarTriple_iff_split_of_isUnit_cube_sub hc t.1 t.2.1 t.2.2))

@[simp] theorem cohocflagbbRepairedSplit_apply_val {R V : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup V] [Module R V] {c : R} (hc : IsUnit (c ^ 3 - c))
    (x : crossedSystems R (AbelianAlg R) V) :
    (cohocflagbbRepairedSplit hc x).1 = (crossedSystemsOppositeScalarEquiv x).1 := by rfl

end Erratum2OppositeScalarF3

/-! ### 3. Positive-integer `n, m ≥ 1` restriction in `Met_n^m(▷, f)` (`\exlabel{dimmici}` (3)) -/

section Erratum3MetabelianDim

/-- The `1`-dimensional abelian algebra `AbelianAlg (Fin 1 → R)` is a metabelian `4`-algebra. -/
theorem abelianAlg_fin1_isFourAlgebra_isMetabelianAlg (R : Type*) [AddCommMonoid R] :
    IsFourAlgebra (AbelianAlg (Fin 1 → R)) ∧ IsMetabelianAlg (AbelianAlg (Fin 1 → R)) :=
  ⟨inferInstance, isMetabelianAlg_abelianAlg (Fin 1 → R)⟩

/-- Over any field `k`, the `1`-dimensional metabelian `4`-algebra `AbelianAlg (Fin 1 → k)` is not
isomorphic to `metabelianAlg act f` for any positive integers `0 < n` and `0 < m`. -/
theorem abelianAlg_fin1_not_exists_pos_metabelianAlg (k : Type*) [Field k] :
    ¬ ∃ n m, 0 < n ∧ 0 < m ∧
        ∃ (act : (Fin m → k) →ₗ[k] (Fin n → k) →ₗ[k] (Fin n → k))
          (f : (Fin m → k) →ₗ[k] (Fin m → k) →ₗ[k] (Fin n → k)),
          Nonempty (AbelianAlg (Fin 1 → k) ≃ₙₐ[k] metabelianAlg act f) := by
  have hdim : Module.finrank k (AbelianAlg (Fin 1 → k)) ≤ 1 := by
    rw [← (toAbelianAlg k (Fin 1 → k)).finrank_eq, Module.finrank_fin_fun]
  exact not_exists_pos_algEquiv_metabelianAlg_of_finrank_le_one hdim

/-- Repaired finite-dimensional metabelian classification allowing nonnegative dimensions
`n = dim E' ≥ 0` and `m = dim(E / E') ≥ 0` (covering `dim E ≤ 1` and abelian algebras). -/
theorem metabelian_classification_repaired_nonneg {k E : Type*} [Field k]
    [NonUnitalNonAssocRing E] [Module k E] [IsScalarTower k E E] [SMulCommClass k E E]
    [IsFourAlgebra E] [Module.Finite k E] (hmet : IsMetabelianAlg E) :
    let n := Module.finrank k (NonAssocAlgebra.squareSubmodule k E)
    let m := Module.finrank k (E ⧸ squareIdeal k E)
    ∃ (act : (Fin m → k) →ₗ[k] (Fin n → k) →ₗ[k] (Fin n → k))
      (f : (Fin m → k) →ₗ[k] (Fin m → k) →ₗ[k] (Fin n → k)),
      (∀ a b, f a b = f b a) ∧ Nonempty (E ≃ₙₐ[k] metabelianAlg act f) :=
  exists_algEquiv_metabelianAlg hmet

/-- Repaired finite-dimensional metabelian classification with strictly positive integers `n, m > 0`
under the sharp hypothesis `2 ≤ Module.finrank k E`. -/
theorem metabelian_classification_repaired_pos {k E : Type*} [Field k]
    [NonUnitalNonAssocRing E] [Module k E] [IsScalarTower k E E] [SMulCommClass k E E]
    [IsFourAlgebra E] [Module.Finite k E] (hmet : IsMetabelianAlg E)
    (hdim : 2 ≤ Module.finrank k E) :
    ∃ n m, 0 < n ∧ 0 < m ∧
      ∃ (act : (Fin m → k) →ₗ[k] (Fin n → k) →ₗ[k] (Fin n → k))
        (f : (Fin m → k) →ₗ[k] (Fin m → k) →ₗ[k] (Fin n → k)),
        (∀ a b, f a b = f b a) ∧ Nonempty (E ≃ₙₐ[k] metabelianAlg act f) :=
  exists_pos_algEquiv_metabelianAlg hmet hdim

end Erratum3MetabelianDim

/-! ### 4. Basis multiplication typo `e_j ·_V e_j` in twisted products (`\exlabel{abelian}` (2)) -/

section Erratum4TwistedProductBasis

/-- The printed twisted-product basis rule `e_i ∘ e_j := e_j ·_V e_j` fails for the twisted
product `CrossedProduct (A := AbelianAlg ℚ) 0 0 (singleProdMul ℚ 2)` at `(i, j) = (0, 1)` (where
`e₀ ∘ e₁ = e₂ ≠ 0 = e₁ ·_V e₁`). -/
theorem twisted_product_ei_ej_typo_false :
    ¬ ∀ i j : Fin 3,
      (⟨Pi.single (M := fun _ ↦ ℚ) i 1, 0⟩ :
          CrossedProduct (A := AbelianAlg ℚ)
            (0 : AbelianAlg ℚ →ₗ[ℚ] (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ))
            (0 : AbelianAlg ℚ →ₗ[ℚ] AbelianAlg ℚ →ₗ[ℚ] (Fin 3 → ℚ))
            (singleProdMul ℚ 2)) *
        ⟨Pi.single (M := fun _ ↦ ℚ) j 1, 0⟩ =
      ⟨singleProdMul ℚ 2 (Pi.single (M := fun _ ↦ ℚ) j 1) (Pi.single (M := fun _ ↦ ℚ) j 1),
        0⟩ := by
  intro hall
  have h01 := hall 0 1
  have h2 := congrFun (congrArg CrossedProduct.fst h01) 2
  simp [singleProdMul_apply] at h2

/-- Repaired twisted-product fiber multiplication rule: `(x, 0) * (y, 0) = (mulV x y, 0)`. -/
theorem twisted_product_ei_ej_repaired {R A V : Type*} [Semiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] [AddCommMonoid V] [Module R V] [SMulCommClass R R V]
    (act : A →ₗ[R] V →ₗ[R] V) (f : A →ₗ[R] A →ₗ[R] V) (mulV : V →ₗ[R] V →ₗ[R] V) (x y : V) :
    (⟨x, 0⟩ : CrossedProduct act f mulV) * ⟨y, 0⟩ = ⟨mulV x y, 0⟩ := by
  ext <;> simp

end Erratum4TwistedProductBasis

end Papers.arxiv_2204_09474
