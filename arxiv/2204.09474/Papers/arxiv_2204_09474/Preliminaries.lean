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

public import PaperLib.Algebra.NonAssociative.FourAlgebra.Basic
public import PaperLib.Algebra.NonAssociative.FourAlgebra.IdealQuotient
public import PaperLib.Algebra.NonAssociative.FourAlgebra.LowDim
public import PaperLib.Algebra.NonAssociative.FourAlgebra.Module

import Mathlib.Tactic.FinCases

/-!
# Preliminaries on $4$-Algebras, Linearizations, Low-Dimensional Models, and Modules

Section 1 of G. Militaru, *Crossed products of $4$-algebras. Applications*
(`main.tex`, `\selabel{prel}`, lines 172–243): the linear
semidirect product group $\mathrm{Hom}_k(A, V) \ltimes \mathrm{GL}_k(A)$, $4$-algebras and
abelian $4$-algebras, Guzzo–Benh linearization identities, the derived ideal and metabelianity,
low-dimensional and canonical examples ($1$- and $2$-dimensional classifications, commutative
Heisenberg $4$-algebras $\mathfrak{h}(2n + 1)$, and metabelian models
$\mathrm{Met}_n^m(\triangleright, f)$), and $4$-algebra modules, representations, and Eilenberg
trivial extensions. All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Linear semidirect product group**: `semidirectGroup_mul_eq`, `semidirectGroup_inv_eq`
- **$4$-algebras and abelian $4$-algebras**: `fourAlgebra_iff`, `abelianAlg_isFourAlgebra`
- **Guzzo–Benh linearizations**: `guzzoBenh_sq_mul_sq_add_two_mul_sq`,
  `guzzoBenh_sq_mul_mul_add_two_mul`, `guzzoBenh_four_mul_cyclic`,
  `guzzoBenh_sq_mul_mul_eq_zero_of_isUnit_cube_sub`, `guzzoBenh_sq_mul_mul_eq_zero`
- **Derived algebra and metabelianity**: `derivedSubalgebra_isTwoSidedIdeal`,
  `quotient_derivedSubalgebra_abelian`, `isMetabelianAlg_iff_derived_abelian`,
  `isMetabelianAlg_iff_derivedSeries_two`
- **Low-dimensional and Heisenberg models**: `oneDim_fourAlgebra_abelian`,
  `twoDim_fourAlgebra_classification`, `twoDim_fourAlgebra_pairwise_nonIso`,
  `heisenberg_isFourAlgebra`, `heisenberg_isMetabelianAlg`, `heisenberg_finrank`,
  `heisenberg_basis_mul`
- **Metabelian models**: `metabelianMul`, `metabelianMul_def`, `metabelianMul_apply`,
  `metabelianAlg`, `metabelianBasisE`, `metabelianBasisE_def`, `metabelianBasisE_val`,
  `metabelianBasisF`, `metabelianBasisF_def`, `metabelianBasisF_val`,
  `metabelianModel_isFourAlgebra`, `metabelianModel_isMetabelianAlg`, `metabelianModel_finrank`,
  `metabelianModel_basis_mul`, `exists_nontrivial_metabelianModel_rat`
- **Modules, representations, and trivial extensions**: `fourAlgModule_iff`,
  `fourAlgRepresentation_iff`, `fourAlgModule_iff_representation`, `trivialExt_isFourAlgebra_iff`,
  `self_isModule_of_isUnit_cube_sub`, `self_isModule`

## Source correspondence

- `\eqlabel{semidirect0}` (lines 173–176): `semidirectGroup_mul_eq`, `semidirectGroup_inv_eq`.
- `\eqlabel{4algb}` & $V_0$ (lines 178–184): `fourAlgebra_iff`, `abelianAlg_isFourAlgebra`.
- Guzzo–Benh linearizations (lines 184–189): `guzzoBenh_sq_mul_sq_add_two_mul_sq`,
  `guzzoBenh_sq_mul_mul_add_two_mul`, `guzzoBenh_four_mul_cyclic`,
  `guzzoBenh_sq_mul_mul_eq_zero_of_isUnit_cube_sub`, `guzzoBenh_sq_mul_mul_eq_zero`.
- Derived algebra $A' = A \cdot A$ & metabelianity (lines 189–191):
  `derivedSubalgebra_isTwoSidedIdeal`, `quotient_derivedSubalgebra_abelian`,
  `isMetabelianAlg_iff_derived_abelian`, `isMetabelianAlg_iff_derivedSeries_two`.
- `\exlabel{dimmici}` (1)–(2) (lines 193–204): `oneDim_fourAlgebra_abelian`,
  `twoDim_fourAlgebra_classification`, `twoDim_fourAlgebra_pairwise_nonIso`,
  `heisenberg_isFourAlgebra`, `heisenberg_isMetabelianAlg`, `heisenberg_finrank`,
  `heisenberg_basis_mul`.
- `\exlabel{dimmici}` (3) (lines 205–215): `metabelianMul`, `metabelianAlg`,
  `metabelianBasisE`, `metabelianBasisF`, `metabelianModel_isFourAlgebra`,
  `metabelianModel_isMetabelianAlg`, `metabelianModel_finrank`, `metabelianModel_basis_mul`,
  `exists_nontrivial_metabelianModel_rat`.
- `\delabel{module}`, `\eqlabel{actiunest}`, & `\relabel{eileberg}` (lines 219–242):
  `fourAlgModule_iff`, `fourAlgRepresentation_iff`, `fourAlgModule_iff_representation`,
  `trivialExt_isFourAlgebra_iff`, `self_isModule_of_isUnit_cube_sub`, `self_isModule`.

## Formalization Notes

- In Section 1 (lines 184–188) and `\relabel{eileberg}` (lines 240–241), the identity
  $a^2 \cdot (a \cdot b) = 0$ and the regular $A$-module property $a \triangleright b = a \cdot b$
  require characteristic $\neq 2, 3$ (sharply `Invertible (2 : R)` and
  `∃ c : R, IsUnit (c ^ 3 - c)`), and fail over $\mathbb{F}_3$ (see
  `FourAlgebra.char3GuzzoCounterexample_witness_ne_zero`).
- In `\exlabel{dimmici}` (3) (lines 205–215), requiring positive integers $n, m \ge 1$ forces
  $\dim_k \mathrm{Met}_n^m(\triangleright, f) = n + m \ge 2$, excluding $0$- and $1$-dimensional
  metabelian $4$-algebras (and nonzero abelian algebras, where $n = \dim_k E' = 0$), whereas
  nonnegative $n, m \ge 0$ covers all finite-dimensional metabelian $4$-algebras.
-/

public section

namespace Papers.arxiv_2204_09474

open FourAlgebra
open NonAssocAlg (IsMetabelianAlg isMetabelianAlg_iff)

/-! ### 1. Linear semidirect product group -/

section SemidirectGroup
variable {R A V : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- Group multiplication law `(r, α) * (r', α') = (r' + r ∘ α', α * α')` in
`LinearSemidirectGroup R A V = Hom_R(A, V) ⋉ GL_R(A)`. -/
theorem semidirectGroup_mul_eq (p q : LinearSemidirectGroup R A V) :
    p * q = ⟨q.lin + p.lin.comp (q.aut : A →ₗ[R] A), p.aut * q.aut⟩ :=
  LinearSemidirectGroup.ext
    (LinearSemidirectGroup.mul_lin p q) (LinearSemidirectGroup.mul_aut p q)

/-- Group inversion law `(r, α)⁻¹ = (-(r ∘ α⁻¹), α⁻¹)` in
`LinearSemidirectGroup R A V = Hom_R(A, V) ⋉ GL_R(A)`. -/
theorem semidirectGroup_inv_eq (p : LinearSemidirectGroup R A V) :
    p⁻¹ = ⟨-(p.lin.comp (↑p.aut⁻¹ : A →ₗ[R] A)), p.aut⁻¹⟩ :=
  LinearSemidirectGroup.ext
    (LinearSemidirectGroup.inv_lin p) (LinearSemidirectGroup.inv_aut p)

end SemidirectGroup

/-! ### 2. $4$-algebras and abelian $4$-algebras -/

section BasicFourAlgebra

/-- A non-unital non-associative semiring `A` is a `4`-algebra if and only if multiplication is
commutative and `(a * a) * (a * a) = 0` for all `a : A`. -/
theorem fourAlgebra_iff (A : Type*) [NonUnitalNonAssocSemiring A] :
    IsFourAlgebra A ↔ (∀ a b : A, a * b = b * a) ∧ (∀ a : A, (a * a) * (a * a) = 0) :=
  isFourAlgebra_iff A

/-- Every additive commutative monoid `V` equipped with zero multiplication (`AbelianAlg V`) is an
abelian `4`-algebra. -/
theorem abelianAlg_isFourAlgebra (V : Type*) [AddCommMonoid V] :
    IsFourAlgebra (AbelianAlg V) ∧ ∀ x y : AbelianAlg V, x * y = 0 :=
  ⟨inferInstance, AbelianAlg.mul_eq_zero⟩

end BasicFourAlgebra

/-! ### 3. Guzzo–Benh linearization identities -/

section GuzzoBenh

/-- Guzzo–Benh degree-`(2, 2)` linearization: in any `4`-algebra `A` over a semiring `R` with `2`
invertible, `(a * a) * (b * b) + (2 : R) • ((a * b) * (a * b)) = 0` for all `a, b : A`. -/
theorem guzzoBenh_sq_mul_sq_add_two_mul_sq {R A : Type*} [Semiring R] [Invertible (2 : R)]
    [NonUnitalNonAssocRing A] [Module R A] [IsFourAlgebra A] (a b : A) :
    (a * a) * (b * b) + (2 : R) • ((a * b) * (a * b)) = 0 :=
  sq_mul_sq_add_two_mul_sq a b

/-- Guzzo–Benh degree-`(2, 1, 1)` linearization: in any `4`-algebra `A` over a semiring `R` with
`2` invertible, `(a * a) * (b * c) + (2 : R) • ((a * b) * (a * c)) = 0` for all `a, b, c : A`. -/
theorem guzzoBenh_sq_mul_mul_add_two_mul {R A : Type*} [Semiring R] [Invertible (2 : R)]
    [NonUnitalNonAssocRing A] [Module R A] [IsFourAlgebra A] (a b c : A) :
    (a * a) * (b * c) + (2 : R) • ((a * b) * (a * c)) = 0 :=
  sq_mul_mul_add_two_mul_eq_zero a b c

/-- Guzzo–Benh four-variable cyclic linearization: in any `4`-algebra `A` over a semiring `R` with
`2` invertible, `(a * b) * (c * d) + (a * c) * (b * d) + (a * d) * (b * c) = 0`. -/
theorem guzzoBenh_four_mul_cyclic (R : Type*) {A : Type*} [Semiring R] [Invertible (2 : R)]
    [NonUnitalNonAssocRing A] [Module R A] [IsFourAlgebra A] (a b c d : A) :
    (a * b) * (c * d) + (a * c) * (b * d) + (a * d) * (b * c) = 0 :=
  four_mul_cyclic_eq_zero R a b c d

/-- Sharp Guzzo–Benh degree-`(3, 1)` identity: in any `4`-algebra `A` over a ring `R` with `2`
invertible and `∃ c : R, IsUnit (c ^ 3 - c)`, `(a * a) * (a * b) = 0` for all `a, b : A`. -/
theorem guzzoBenh_sq_mul_mul_eq_zero_of_isUnit_cube_sub {R A : Type*} [Ring R]
    [Invertible (2 : R)] [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A]
    [SMulCommClass R A A] [IsFourAlgebra A] (hc : ∃ c : R, IsUnit (c ^ 3 - c)) (a b : A) :
    (a * a) * (a * b) = 0 := by
  obtain ⟨c, hc⟩ := hc
  exact sq_mul_mul_eq_zero_of_isUnit_cube_sub hc a b

/-- Guzzo–Benh degree-`(3, 1)` identity over a field `k` in which `2` and `3` are invertible:
`(a * a) * (a * b) = 0` for all `a, b : A`. -/
theorem guzzoBenh_sq_mul_mul_eq_zero {k A : Type*} [Field k] [Invertible (2 : k)]
    [Invertible (3 : k)] [NonUnitalNonAssocRing A] [Module k A] [IsScalarTower k A A]
    [SMulCommClass k A A] [IsFourAlgebra A] (a b : A) :
    (a * a) * (a * b) = 0 :=
  sq_mul_mul_eq_zero (R := k) a b

end GuzzoBenh

/-! ### 4. Derived algebra and metabelian $4$-algebras -/

section DerivedAndMetabelian

/-- The derived submodule `NonAssocAlgebra.squareSubmodule R A = A²` is a two-sided ideal
submodule of any non-unital non-associative `R`-algebra `A`. -/
theorem derivedSubalgebra_isTwoSidedIdeal (R A : Type*) [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule R (NonAssocAlgebra.squareSubmodule R A) :=
  isTwoSidedIdealSubmodule_squareSubmodule R A

/-- The quotient `A ⧸ squareIdeal R A` by the derived ideal has identically zero
multiplication. -/
theorem quotient_derivedSubalgebra_abelian {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] :
    ∀ x y : A ⧸ squareIdeal R A, x * y = 0 :=
  quotient_squareIdeal_mul_eq_zero

/-- A non-unital non-associative `R`-algebra `A` is metabelian if and only if its derived
subalgebra `NonAssocAlgebra.squareSubmodule R A` has identically zero multiplication. -/
theorem isMetabelianAlg_iff_derived_abelian {R A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    IsMetabelianAlg A ↔
      ∀ x ∈ NonAssocAlgebra.squareSubmodule R A,
        ∀ y ∈ NonAssocAlgebra.squareSubmodule R A, x * y = 0 :=
  isMetabelianAlg_iff_squareSubmodule_abelian R A

/-- A non-unital non-associative `R`-algebra `A` is metabelian if and only if the second term of
its derived series vanishes: `NonAssocAlgebra.derivedSeries R A 2 = ⊥`. -/
theorem isMetabelianAlg_iff_derivedSeries_two {R A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    IsMetabelianAlg A ↔ NonAssocAlgebra.derivedSeries R A 2 = ⊥ :=
  isMetabelianAlg_iff_derivedSeries_two_eq_bot R A

end DerivedAndMetabelian

/-! ### 5. Low-dimensional and Heisenberg $4$-algebra models -/

section LowDimAndHeisenberg

/-- Every `1`-dimensional `4`-algebra `A` over a field `k` has identically zero multiplication and
is isomorphic to the abelian `4`-algebra `AbelianAlg k`. -/
theorem oneDim_fourAlgebra_abelian {k A : Type*} [Field k] [NonUnitalNonAssocRing A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A] [IsFourAlgebra A]
    (h1 : Module.finrank k A = 1) :
    (∀ x y : A, x * y = 0) ∧ Nonempty (A ≃ₙₐ[k] AbelianAlg k) :=
  ⟨eq_zero_of_finrank_eq_one h1, nonempty_algEquiv_abelianAlg_of_finrank_eq_one h1⟩

/-- Up to isomorphism, every `2`-dimensional `4`-algebra `E` over a field `k` with `2` invertible
is isomorphic to `AbelianAlg (Fin 2 → k)`, `(twoDimA1StructMatrix k).Alg` (`e₁² = e₂`), or
`(twoDimA2StructMatrix k).Alg` (`e₁ e₂ = e₂ e₁ = e₂`). -/
theorem twoDim_fourAlgebra_classification {k E : Type*} [Field k] [Invertible (2 : k)]
    [NonUnitalNonAssocRing E] [Module k E] [IsScalarTower k E E] [SMulCommClass k E E]
    [IsFourAlgebra E] (hdim : Module.finrank k E = 2) :
    Nonempty (E ≃ₙₐ[k] AbelianAlg (Fin 2 → k)) ∨
      Nonempty (E ≃ₙₐ[k] (twoDimA1StructMatrix k).Alg) ∨
      Nonempty (E ≃ₙₐ[k] (twoDimA2StructMatrix k).Alg) :=
  nonempty_algEquiv_twoDim_classification hdim

/-- Over any nontrivial commutative ring `R`, the three `2`-dimensional `4`-algebras
`AbelianAlg (Fin 2 → R)`, `(twoDimA1StructMatrix R).Alg`, and `(twoDimA2StructMatrix R).Alg` are
pairwise non-isomorphic. -/
theorem twoDim_fourAlgebra_pairwise_nonIso (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ Nonempty (AbelianAlg (Fin 2 → R) ≃ₙₐ[R] (twoDimA1StructMatrix R).Alg) ∧
      ¬ Nonempty (AbelianAlg (Fin 2 → R) ≃ₙₐ[R] (twoDimA2StructMatrix R).Alg) ∧
      ¬ Nonempty ((twoDimA1StructMatrix R).Alg ≃ₙₐ[R] (twoDimA2StructMatrix R).Alg) :=
  pairwise_not_algEquiv_twoDim R

/-- The commutative Heisenberg algebra `heisenbergAlg R n` is a `4`-algebra for every commutative
ring `R` and `n : ℕ`. -/
theorem heisenberg_isFourAlgebra (R : Type*) [CommRing R] (n : ℕ) :
    IsFourAlgebra (heisenbergAlg R n) :=
  isFourAlgebra_heisenbergAlg R n

/-- The commutative Heisenberg algebra `heisenbergAlg R n` is metabelian for every
commutative ring `R` and `n : ℕ`. -/
theorem heisenberg_isMetabelianAlg (R : Type*) [CommRing R] (n : ℕ) :
    IsMetabelianAlg (heisenbergAlg R n) :=
  isMetabelianAlg_heisenbergAlg R n

/-- Over any field `k`, the commutative Heisenberg `4`-algebra `heisenbergAlg k n` has dimension
`2 * n + 1`. -/
theorem heisenberg_finrank (k : Type*) [Field k] (n : ℕ) :
    Module.finrank k (heisenbergAlg k n) = 2 * n + 1 :=
  finrank_heisenbergAlg k n

/-- Basis multiplication table of `heisenbergAlg R n` (`eᵢ * fᵢ = fᵢ * eᵢ = z` and all other
basis products zero), delegated directly to `FourAlgebra.heisenbergBasis_mul`. -/
theorem heisenberg_basis_mul (R : Type*) [CommRing R] (n : ℕ) :
    (∀ i j : Fin n, heisenbergBasisE R i * heisenbergBasisE R j = 0) ∧
    (∀ i j : Fin n, heisenbergBasisF R i * heisenbergBasisF R j = 0) ∧
    (∀ i j : Fin n,
      heisenbergBasisE R i * heisenbergBasisF R j = if i = j then heisenbergBasisZ R n else 0) ∧
    (∀ i j : Fin n,
      heisenbergBasisF R i * heisenbergBasisE R j = if i = j then heisenbergBasisZ R n else 0) ∧
    (∀ i : Fin n, heisenbergBasisE R i * heisenbergBasisZ R n = 0 ∧
      heisenbergBasisZ R n * heisenbergBasisE R i = 0) ∧
    (∀ i : Fin n, heisenbergBasisF R i * heisenbergBasisZ R n = 0 ∧
      heisenbergBasisZ R n * heisenbergBasisF R i = 0) ∧
    heisenbergBasisZ R n * heisenbergBasisZ R n = 0 :=
  heisenbergBasis_mul R n

end LowDimAndHeisenberg

/-! ### 6. Finite-dimensional metabelian models `Met_n^m(act, f)` -/

section MetabelianModel

section CoreModel
variable {R : Type*} [CommRing R] {n m : ℕ}
  (act : (Fin m → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R))
  (f : (Fin m → R) →ₗ[R] (Fin m → R) →ₗ[R] (Fin n → R))

/-- `R`-bilinear multiplication for the finite-dimensional metabelian model
`Met_n^m(act, f)` on `(Fin n → R) × (Fin m → R)`, defined by
`(x₁, y₁) * (x₂, y₂) = (act y₁ x₂ + act y₂ x₁ + f y₁ y₂, 0)`. -/
def metabelianMul :
    ((Fin n → R) × (Fin m → R)) →ₗ[R] ((Fin n → R) × (Fin m → R)) →ₗ[R]
      ((Fin n → R) × (Fin m → R)) :=
  LinearMap.mk₂ R (fun u v ↦ (act u.2 v.1 + act v.2 u.1 + f u.2 v.2, 0))
    (fun u₁ _ v ↦ Prod.ext (by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
      rw [add_add_add_comm (act u₁.2 v.1), add_add_add_comm (act u₁.2 v.1 + act v.2 u₁.1)])
      (by simp))
    (fun _ _ _ ↦ Prod.ext (by simp [smul_add]) (by simp))
    (fun u v₁ _ ↦ Prod.ext (by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
      rw [add_add_add_comm (act u.2 v₁.1), add_add_add_comm (act u.2 v₁.1 + act v₁.2 u.1)])
      (by simp))
    (fun _ _ _ ↦ Prod.ext (by simp [smul_add]) (by simp))

/-- Definitional unfolding of `metabelianMul`. -/
theorem metabelianMul_def :
    metabelianMul act f =
      LinearMap.mk₂ R (fun u v ↦ (act u.2 v.1 + act v.2 u.1 + f u.2 v.2, 0))
        (fun u₁ _ v ↦ Prod.ext (by
          simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
          rw [add_add_add_comm (act u₁.2 v.1), add_add_add_comm (act u₁.2 v.1 + act v.2 u₁.1)])
          (by simp))
        (fun _ _ _ ↦ Prod.ext (by simp [smul_add]) (by simp))
        (fun u v₁ _ ↦ Prod.ext (by
          simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
          rw [add_add_add_comm (act u.2 v₁.1), add_add_add_comm (act u.2 v₁.1 + act v₁.2 u.1)])
          (by simp))
        (fun _ _ _ ↦ Prod.ext (by simp [smul_add]) (by simp)) := by rfl

/-- Evaluation formula for `metabelianMul`. -/
@[simp, grind =] theorem metabelianMul_apply (u v : (Fin n → R) × (Fin m → R)) :
    metabelianMul act f u v = (act u.2 v.1 + act v.2 u.1 + f u.2 v.2, 0) := by rfl

/-- The `(n + m)`-dimensional metabelian model
`Met_n^m(act, f) = LinearMap.BilinAlg (metabelianMul act f)`. -/
abbrev metabelianAlg : Type _ :=
  LinearMap.BilinAlg (metabelianMul act f)

end CoreModel

section BasisElements
variable (R : Type*) [CommRing R] {n m : ℕ}
  (act : (Fin m → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R))
  (f : (Fin m → R) →ₗ[R] (Fin m → R) →ₗ[R] (Fin n → R))

/-- First-block basis element `eᵢ = (δᵢ, 0)` of `metabelianAlg act f`. -/
def metabelianBasisE (i : Fin n) : metabelianAlg act f := ⟨(Pi.single i 1, 0)⟩

/-- Second-block basis element `fⱼ = (0, δⱼ)` of `metabelianAlg act f`. -/
def metabelianBasisF (j : Fin m) : metabelianAlg act f := ⟨(0, Pi.single j 1)⟩

end BasisElements

section BasisAPI
variable {R : Type*} [CommRing R] {n m : ℕ}
  (act : (Fin m → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R))
  (f : (Fin m → R) →ₗ[R] (Fin m → R) →ₗ[R] (Fin n → R))

/-- Definitional unfolding of `metabelianBasisE`. -/
theorem metabelianBasisE_def (i : Fin n) :
    metabelianBasisE R act f i = ⟨(Pi.single i 1, 0)⟩ := by rfl

@[simp, grind =] theorem metabelianBasisE_val (i : Fin n) :
    (metabelianBasisE R act f i).val = (Pi.single i 1, 0) := by rfl

/-- Definitional unfolding of `metabelianBasisF`. -/
theorem metabelianBasisF_def (j : Fin m) :
    metabelianBasisF R act f j = ⟨(0, Pi.single j 1)⟩ := by rfl

@[simp, grind =] theorem metabelianBasisF_val (j : Fin m) :
    (metabelianBasisF R act f j).val = (0, Pi.single j 1) := by rfl

/-- For any bilinear maps `act` and `f`, `metabelianAlg act f` is metabelian. -/
theorem metabelianModel_isMetabelianAlg : IsMetabelianAlg (metabelianAlg act f) := by
  rw [isMetabelianAlg_iff]; intro _ _ _ _; ext <;> simp

/-- When `f` is symmetric (`∀ a b, f a b = f b a`), `metabelianAlg act f` is a `4`-algebra. -/
theorem metabelianModel_isFourAlgebra (hf : ∀ a b : Fin m → R, f a b = f b a) :
    IsFourAlgebra (metabelianAlg act f) :=
  isFourAlgebra_of_comm_of_isMetabelianAlg
    (fun u v ↦ by ext <;> simp [hf u.val.2 v.val.2, add_comm])
    (metabelianModel_isMetabelianAlg act f)

@[simp] theorem metabelianBasisE_mul_metabelianBasisE (i r : Fin n) :
    metabelianBasisE R act f i * metabelianBasisE R act f r = 0 := by ext <;> simp

@[simp] theorem metabelianBasisE_mul_metabelianBasisF (i : Fin n) (j : Fin m) :
    metabelianBasisE R act f i * metabelianBasisF R act f j =
      ⟨(act (Pi.single j 1) (Pi.single i 1), 0)⟩ := by ext <;> simp

@[simp] theorem metabelianBasisF_mul_metabelianBasisE (j : Fin m) (i : Fin n) :
    metabelianBasisF R act f j * metabelianBasisE R act f i =
      ⟨(act (Pi.single j 1) (Pi.single i 1), 0)⟩ := by ext <;> simp

@[simp] theorem metabelianBasisF_mul_metabelianBasisF (j l : Fin m) :
    metabelianBasisF R act f j * metabelianBasisF R act f l =
      ⟨(f (Pi.single j 1) (Pi.single l 1), 0)⟩ := by ext <;> simp

/-- Basis multiplication formulas in `metabelianAlg act f`: `eᵢ * eᵣ = 0`,
`eᵢ * fⱼ = fⱼ * eᵢ = ⟨(act fⱼ eᵢ, 0)⟩`, and `fⱼ * fₗ = ⟨(f fⱼ fₗ, 0)⟩`. -/
theorem metabelianModel_basis_mul :
    (∀ i r : Fin n, metabelianBasisE R act f i * metabelianBasisE R act f r = 0) ∧
    (∀ (i : Fin n) (j : Fin m),
      metabelianBasisE R act f i * metabelianBasisF R act f j =
        ⟨(act (Pi.single j 1) (Pi.single i 1), 0)⟩) ∧
    (∀ (j : Fin m) (i : Fin n),
      metabelianBasisF R act f j * metabelianBasisE R act f i =
        ⟨(act (Pi.single j 1) (Pi.single i 1), 0)⟩) ∧
    (∀ j l : Fin m,
      metabelianBasisF R act f j * metabelianBasisF R act f l =
        ⟨(f (Pi.single j 1) (Pi.single l 1), 0)⟩) :=
  ⟨metabelianBasisE_mul_metabelianBasisE act f,
   metabelianBasisE_mul_metabelianBasisF act f,
   metabelianBasisF_mul_metabelianBasisE act f,
   metabelianBasisF_mul_metabelianBasisF act f⟩

end BasisAPI

/-- Over any field `k`, `metabelianAlg act f` has dimension `n + m`. -/
theorem metabelianModel_finrank {k : Type*} [Field k] {n m : ℕ}
    (act : (Fin m → k) →ₗ[k] (Fin n → k) →ₗ[k] (Fin n → k))
    (f : (Fin m → k) →ₗ[k] (Fin m → k) →ₗ[k] (Fin n → k)) :
    Module.finrank k (metabelianAlg act f) = n + m := by
  rw [← (LinearMap.toBilinAlg (metabelianMul act f)).finrank_eq, Module.finrank_prod,
    Module.finrank_fin_fun, Module.finrank_fin_fun]

/-- Nontrivial rational witness for `metabelianAlg`: a `2`-dimensional metabelian `4`-algebra
`Met_1^1(act, f)` over `ℚ` with both `act ≠ 0` and `f ≠ 0` (and `(f₀ * f₀) * f₀ ≠ 0`). -/
theorem exists_nontrivial_metabelianModel_rat :
    ∃ (act : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ))
      (f : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ)),
      act ≠ 0 ∧ f ≠ 0 ∧ (∀ a b, f a b = f b a) ∧
        IsFourAlgebra (metabelianAlg act f) ∧ IsMetabelianAlg (metabelianAlg act f) ∧
        Module.finrank ℚ (metabelianAlg act f) = 2 ∧
        ¬ IsNilpThree (metabelianAlg act f) := by
  let mul1 : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ) :=
    { toFun := fun y ↦
        { toFun := fun x _ ↦ y 0 * x 0
          map_add' := fun _ _ ↦ funext fun _ ↦ mul_add _ _ _
          map_smul' := fun _ _ ↦ funext fun _ ↦ mul_left_comm _ _ _ }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ add_mul _ _ _
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ mul_assoc _ _ _ }
  have hmul1_ne : mul1 ≠ 0 := fun h ↦ by
    have h0 := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h (Pi.single 0 1))
      (Pi.single 0 1)) 0
    simp [mul1] at h0
  have hsymm : ∀ a b : Fin 1 → ℚ, mul1 a b = mul1 b a := fun _ _ ↦ funext fun _ ↦ mul_comm _ _
  have hnotnilp : ¬ IsNilpThree (metabelianAlg mul1 mul1) := fun h ↦ by
    rw [isNilpThree_iff] at h
    have hf0 : metabelianBasisF ℚ mul1 mul1 0 * metabelianBasisF ℚ mul1 mul1 0 =
        metabelianBasisE ℚ mul1 mul1 0 :=
      LinearMap.BilinAlg.ext (Prod.ext (funext fun i ↦ by fin_cases i; simp [mul1]) (by simp))
    have h0 := congrArg (fun u : metabelianAlg mul1 mul1 ↦ u.val.1 0)
      (h (metabelianBasisF ℚ mul1 mul1 0) (metabelianBasisF ℚ mul1 mul1 0)
        (metabelianBasisF ℚ mul1 mul1 0))
    rw [hf0] at h0
    simp [mul1] at h0
  exact ⟨mul1, mul1, hmul1_ne, hmul1_ne, hsymm, metabelianModel_isFourAlgebra mul1 mul1 hsymm,
    metabelianModel_isMetabelianAlg mul1 mul1, metabelianModel_finrank mul1 mul1, hnotnilp⟩

end MetabelianModel

/-! ### 7. Modules, representations, and Eilenberg trivial extensions -/

section ModulesAndRepresentations

section GeneralSemiring
variable {R A V : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [AddCommMonoid V] [Module R V] [SMulCommClass R R V]

/-- An `R`-bilinear action `act : A →ₗ[R] V →ₗ[R] V` makes `V` a module over `A` if and only if
`act (a * a) (act a x) = 0` for all `a : A` and `x : V`. -/
theorem fourAlgModule_iff (act : A →ₗ[R] V →ₗ[R] V) :
    IsModule act ↔ ∀ (a : A) (x : V), act (a * a) (act a x) = 0 :=
  isModule_iff act

/-- An `R`-linear map `φ : A →ₗ[R] Module.End R V` is a representation of `A` on `V` if and only
if `φ (a * a) ∘ₗ φ a = 0` for all `a : A`. -/
theorem fourAlgRepresentation_iff (φ : A →ₗ[R] Module.End R V) :
    IsRepresentation φ ↔ ∀ a : A, φ (a * a) ∘ₗ φ a = 0 :=
  isRepresentation_iff φ

/-- Modules and representations over `A` coincide under currying `A →ₗ[R] V →ₗ[R] V` as
`A →ₗ[R] Module.End R V`. -/
theorem fourAlgModule_iff_representation (act : A →ₗ[R] V →ₗ[R] V) :
    IsModule act ↔ IsRepresentation (act : A →ₗ[R] Module.End R V) :=
  isModule_iff_isRepresentation act

/-- Eilenberg trivial extension criterion: over a `4`-algebra `A` with `2` invertible in `R`, the
trivial extension `TrivialExt act` is a `4`-algebra if and only if `IsModule act` holds. -/
theorem trivialExt_isFourAlgebra_iff [Invertible (2 : R)] [IsFourAlgebra A]
    (act : A →ₗ[R] V →ₗ[R] V) :
    IsFourAlgebra (TrivialExt act) ↔ IsModule act :=
  isFourAlgebra_trivialExt_iff act

end GeneralSemiring

/-- Every `4`-algebra `A` over a ring `R` with `2` invertible and `∃ c : R, IsUnit (c ^ 3 - c)` is
a module over itself via left multiplication `mulBilin R A`. -/
theorem self_isModule_of_isUnit_cube_sub {R A : Type*} [Ring R] [Invertible (2 : R)]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R R A] [IsScalarTower R A A]
    [SMulCommClass R A A] [IsFourAlgebra A] (hc : ∃ c : R, IsUnit (c ^ 3 - c)) :
    IsModule (mulBilin R A) := by
  obtain ⟨c, hc⟩ := hc
  exact IsModule.regular_of_isUnit_cube_sub hc

/-- Every `4`-algebra `A` over a field `k` in which `2` and `3` are invertible is a module over
itself via left multiplication `mulBilin k A`. -/
theorem self_isModule {k A : Type*} [Field k] [Invertible (2 : k)] [Invertible (3 : k)]
    [NonUnitalNonAssocRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    [IsFourAlgebra A] :
    IsModule (mulBilin k A) :=
  IsModule.regular

end ModulesAndRepresentations

end Papers.arxiv_2204_09474
