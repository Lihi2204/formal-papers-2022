module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fattoum Harrathi, Sami Mabrouk, Othmen Ncib, Sergei Silvestrov, "Kupershmidt operators on
Hom-Malcev algebras and their deformation", arXiv:2205.03762 (v1),
https://arxiv.org/abs/2205.03762 (DOI: 10.1142/S0219887823500469). Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Algebra.HomAlgebra.Malcev
public import PaperLib.Algebra.NonAssociative.Alternative

/-!
# Algebraic Definitions for Hom-Malcev, Hom-Pre-Malcev, and Hom-Alternative Algebras

Core structures, morphisms, representations, bimodules, Kupershmidt and Rota–Baxter operators,
Nijenhuis operators and elements, symplectic forms, and one-parameter infinitesimal deformations
for Fattoum Harrathi, Sami Mabrouk, Othmen Ncib, and Sergei Silvestrov, *Kupershmidt operators on
Hom-Malcev algebras and their deformation* (`arXiv:2205.03762v1`).

Canonical Hom-module and unbundled Hom-bracket/Hom-Malcev carriers (`_root_.HomModule`,
`_root_.HomModuleHom`, `_root_.HomAlgebra`, `_root_.HomBracketAlgebra`, `IsHomMalcev`,
`IsMultiplicative`, `_root_.HomBracketHom`, `HomBracketAlgebra.restrict`) come from
`PaperLib.Algebra.HomAlgebra.Basic` and `PaperLib.Algebra.HomAlgebra.Malcev`.

## Main declarations

* **`HomAlgebra`**: `HomAlgebra` (extending `_root_.HomModule`), `HomAlgebra.homAssociator`,
  `HomAlgebra.commutator`, `HomAlgebra.commutatorHomAlgebra`, `HomAlgebra.commutatorHomBracket`,
  `HomAlgebra.toBundled`, `HomAlgebra.ofBundled`, `HomAlgebra.leftMul`, `HomAlgebra.rightMul`,
  `HomAlgebra.IsMultiplicative`, `HomAlgebra.IsRegular`, `HomAlgebra.IsInvolutive`,
  `HomAlgebra.homJacobian`, `HomAlgebra.isHomMalcev_iff_homJacobian`,
  `HomAlgebra.IsHomMalcevAdmissible`, `HomAlgebra.SatisfiesSagleHom`.
* **`HomAlternative`**: `HomAlternative.HomAlternativeAlgebra`,
  `HomAlternative.HomAlternativeAlgebra.ofAlternative`,
  `HomAlternative.HomAlternativeAlgebra.toBundled`,
  `HomAlternative.HomAlternativeAlgebra.isHomAlternative_toBundled`,
  `HomAlternative.HomAlternativeAlgebra.ofBundled`, `HomAlternative.IsBimodule`,
  `HomAlternative.IsMultiplicativeBimodule`, `HomAlternative.IsKupershmidt`,
  `HomAlternative.IsRotaBaxter`.
* **`HomMalcev`**: `_root_.HomBracketAlgebra` adapters (`HomMalcev.toHomAlgebra`,
  `HomMalcev.IsRegular`, `HomMalcev.IsInvolutive`, `HomMalcev.SatisfiesSagleHom`,
  `HomMalcev.toMalcevRingOfTwistEqId`, `HomMalcev.toMalcevAlgebraOfTwistEqId`,
  `HomMalcev.ofMalcevHom`, `HomMalcev.toMalcevHomOfTwistEqId`), `HomMalcev.IsRepresentation`,
  `HomMalcev.adjoint`, `HomMalcev.semidirectBracket`, `HomMalcev.semidirectHom`,
  `HomMalcev.dualAction`, `HomMalcev.dualInvEnd`, `HomMalcev.dualRep`, `HomMalcev.IsKupershmidt`,
  `HomMalcev.IsRotaBaxter`, `HomMalcev.IsNijenhuis`, `HomMalcev.kupershmidtGraph`,
  `HomMalcev.kupershmidtNijenhuisMatrix`, `HomMalcev.IsSymplecticForm`,
  `HomMalcev.IsKupershmidtMorphism`, `HomMalcev.IsKupershmidtIsomorphism`,
  `HomMalcev.IsKupershmidtInfDeformation`, `HomMalcev.IsHomMalcevInfDeformation`,
  `HomMalcev.AreEquivalentDeformations`, `HomMalcev.IsTrivialDeformation`,
  `HomMalcev.IsNijenhuisElement`, `HomMalcev.nijenhuisSet`, `HomMalcev.IsStrongNijenhuisElement`.
* **`HomPreMalcev`**: `HomPreMalcev.hpmDefect`, `HomPreMalcev.hpmExpanded`,
  `HomPreMalcev.HomPreMalcevAlgebra`, `HomPreMalcev.PreMalcevAlgebra`, `HomPreMalcev.hplDefect`,
  `HomPreMalcev.HomPreLieAlgebra`, `HomPreMalcev.IsWeakHom`, `HomPreMalcev.HomPreMalcevHom`,
  `HomPreMalcev.HomPreMalcevSubalgebra`, `HomPreMalcev.kupershmidtMul`,
  `HomPreMalcev.IsPrintedBimodule`, `HomPreMalcev.IsBimodule`, `HomPreMalcev.semidirectMul`,
  `HomPreMalcev.semidirectHom`, `HomPreMalcev.IsKupershmidt`, `HomPreMalcev.IsHPMInfDeformation`,
  `HomPreMalcev.IsNijenhuis`.
* **`HomPreAlternative`**: `HomPreAlternative.HomPreAlternativeAlgebra`,
  `HomPreAlternative.HomPreAlternativeAlgebra.totalMul`,
  `HomPreAlternative.HomPreAlternativeAlgebra.IsMultiplicative`,
  `HomPreAlternative.HomPreAlternativeAlgebra.subAdjacentPreMalcevMul`.

## Source correspondence

* `main.tex` (`arXiv:2205.03762v1`): `\label{PM}`,
  `\label{rephomalt1}`–`\label{rephomalt4}`, `\label{rep1}`–`\label{rep5}`,
  `\label{defi:isocon1}`–`\label{defi:isocon3}`, `\label{eq:Nij1}`–`\label{eq:Nij3}`,
  `\label{df:nijenhuisoponhpm}`.

## Formalization Notes

* `\label{HPMexpanded}` writes `\alpha(y \cdot z) - \alpha(z \cdot y)` in place of
  `[\alpha(y), \alpha(z)]`, coinciding with `\label{HPM}` under `HomAlgebra.IsMultiplicative`
  (`HomPreMalcev.hpmDefect_eq_hpmExpanded`).
* `\label{semidirectprduct HomMalcev}` prints `\varrho(x)a - \varrho(y)b` whereas all subsequent
  semidirect-product computations use `\varrho(x)b - \varrho(y)a` (`HomMalcev.semidirectBracket`).
* `\label{representation HPM}` prints `\ell(\alpha([y, z])) r(\alpha(x)) \beta`
  instead of `\ell(\alpha([z, y])) r(\alpha(x)) \beta`; both `HomPreMalcev.IsPrintedBimodule` and
  `HomPreMalcev.IsBimodule` are provided.
* `HomAlternative.IsMultiplicativeBimodule` and `HomMalcev.IsStrongNijenhuisElement` record explicit
  twisting/derivation compatibilities alongside the verbatim predicates.
-/

@[expose] public section

namespace Papers.arxiv_2205_03762

/-! ### 1. General Hom-algebras (`HomAlgebra`, extending `_root_.HomModule`) -/

/-- A *Hom-algebra* over `R` extends `_root_.HomModule R A` with an `R`-bilinear product `mul`
(leaving multiplicativity unbundled so non-multiplicative Hom-algebras remain representable). -/
@[ext] structure HomAlgebra (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A]
    extends _root_.HomModule R A where
  /-- The `R`-bilinear multiplication `A × A → A`. -/
  mul : A →ₗ[R] A →ₗ[R] A

namespace HomAlgebra
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- The Hom-associator `as_α(x, y, z) = (x * y) * α(z) - α(x) * (y * z)` of a Hom-algebra `H`. -/
def homAssociator (H : HomAlgebra R A) (x y z : A) : A :=
  H.mul (H.mul x y) (H.twist z) - H.mul (H.twist x) (H.mul y z)
/-- Definitional unfolding of `HomAlgebra.homAssociator`. -/
theorem homAssociator_def (H : HomAlgebra R A) :
    H.homAssociator = fun x y z ↦ H.mul (H.mul x y) (H.twist z) - H.mul (H.twist x) (H.mul y z) :=
  rfl
/-- Evaluation formula for `HomAlgebra.homAssociator`. -/
@[grind =] theorem homAssociator_apply (H : HomAlgebra R A) (x y z : A) :
    H.homAssociator x y z = H.mul (H.mul x y) (H.twist z) - H.mul (H.twist x) (H.mul y z) := rfl
/-- Additive linearity of `homAssociator` in its first argument. -/
theorem homAssociator_add_left (H : HomAlgebra R A) (x₁ x₂ y z : A) :
    H.homAssociator (x₁ + x₂) y z = H.homAssociator x₁ y z + H.homAssociator x₂ y z := by
  simp only [homAssociator_apply, map_add, LinearMap.add_apply]; abel
/-- Additive linearity of `homAssociator` in its second argument. -/
theorem homAssociator_add_middle (H : HomAlgebra R A) (x y₁ y₂ z : A) :
    H.homAssociator x (y₁ + y₂) z = H.homAssociator x y₁ z + H.homAssociator x y₂ z := by
  simp only [homAssociator_apply, map_add, LinearMap.add_apply]; abel
/-- Additive linearity of `homAssociator` in its third argument. -/
theorem homAssociator_add_right (H : HomAlgebra R A) (x y z₁ z₂ : A) :
    H.homAssociator x y (z₁ + z₂) = H.homAssociator x y z₁ + H.homAssociator x y z₂ := by
  simp only [homAssociator_apply, map_add]; abel

/-- The commutator bilinear map `[x, y] = x * y - y * x` of a Hom-algebra `H`. -/
def commutator (H : HomAlgebra R A) : A →ₗ[R] A →ₗ[R] A := H.mul - H.mul.flip
/-- Definitional unfolding of `HomAlgebra.commutator`. -/
theorem commutator_def (H : HomAlgebra R A) : H.commutator = H.mul - H.mul.flip := rfl
@[simp, grind =] theorem commutator_apply (H : HomAlgebra R A) (x y : A) :
    H.commutator x y = H.mul x y - H.mul y x := rfl
/-- Diagonal vanishing `[x, x] = 0` of the commutator in a Hom-algebra. -/
@[grind =] theorem commutator_self (H : HomAlgebra R A) (x : A) : H.commutator x x = 0 :=
  sub_self (H.mul x x)
/-- Skew-symmetry `[x, y] = -[y, x]` of the commutator in a Hom-algebra. -/
theorem commutator_skew (H : HomAlgebra R A) (x y : A) :
    H.commutator x y = -H.commutator y x := by simp only [commutator_apply, neg_sub]

/-- The commutator Hom-algebra `(A, [-, -], α)` associated to `H = (A, *, α)`. -/
def commutatorHomAlgebra (H : HomAlgebra R A) : HomAlgebra R A :=
  { toHomModule := H.toHomModule, mul := H.commutator }
@[simp, grind =] theorem commutatorHomAlgebra_toHomModule (H : HomAlgebra R A) :
    H.commutatorHomAlgebra.toHomModule = H.toHomModule := rfl
@[simp, grind =] theorem commutatorHomAlgebra_mul (H : HomAlgebra R A) :
    H.commutatorHomAlgebra.mul = H.commutator := rfl
@[simp, grind =] theorem commutatorHomAlgebra_twist (H : HomAlgebra R A) :
    H.commutatorHomAlgebra.twist = H.twist := rfl

/-- Left multiplication operator `L(x)(y) = x * y` of a Hom-algebra `H`. -/
def leftMul (H : HomAlgebra R A) : A →ₗ[R] Module.End R A := H.mul
@[simp, grind =] theorem leftMul_apply (H : HomAlgebra R A) (x y : A) :
    H.leftMul x y = H.mul x y := rfl
/-- Right multiplication operator `R(x)(y) = y * x` of a Hom-algebra `H`. -/
def rightMul (H : HomAlgebra R A) : A →ₗ[R] Module.End R A := H.mul.flip
@[simp, grind =] theorem rightMul_apply (H : HomAlgebra R A) (x y : A) :
    H.rightMul x y = H.mul y x := rfl

/-- A Hom-algebra `H` is *multiplicative* if `α(x * y) = α(x) * α(y)` for all `x, y`. -/
def IsMultiplicative (H : HomAlgebra R A) : Prop :=
  ∀ x y : A, H.twist (H.mul x y) = H.mul (H.twist x) (H.twist y)
@[simp, grind =] theorem isMultiplicative_iff {H : HomAlgebra R A} :
    H.IsMultiplicative ↔ ∀ x y : A, H.twist (H.mul x y) = H.mul (H.twist x) (H.twist y) := Iff.rfl
/-- In a multiplicative Hom-algebra, `α` preserves the commutator bracket. -/
theorem IsMultiplicative.twist_commutator {H : HomAlgebra R A} (h : H.IsMultiplicative) (x y : A) :
    H.twist (H.commutator x y) = H.commutator (H.twist x) (H.twist y) := by
  simp only [commutator_apply, map_sub, h x y, h y x]
/-- The commutator Hom-algebra of a multiplicative Hom-algebra is multiplicative. -/
theorem IsMultiplicative.commutator {H : HomAlgebra R A} (h : H.IsMultiplicative) :
    H.commutatorHomAlgebra.IsMultiplicative := fun x y ↦ h.twist_commutator x y

/-- Bridges a multiplicative `HomAlgebra` to `PaperLib.Algebra.HomAlgebra.Basic.HomAlgebra`. -/
def toBundled (H : HomAlgebra R A) (h : H.IsMultiplicative) : _root_.HomAlgebra R A where
  toHomModule := H.toHomModule
  mul := H.mul
  map_mul' := h
@[simp, grind =] theorem toBundled_toHomModule (H : HomAlgebra R A) (h : H.IsMultiplicative) :
    (H.toBundled h).toHomModule = H.toHomModule := rfl
@[simp, grind =] theorem toBundled_twist (H : HomAlgebra R A) (h : H.IsMultiplicative) :
    (H.toBundled h).twist = H.twist := rfl
@[simp, grind =] theorem toBundled_mul (H : HomAlgebra R A) (h : H.IsMultiplicative) :
    (H.toBundled h).mul = H.mul := rfl
/-- The Hom-associator of `H.toBundled h` agrees with `H.homAssociator`. -/
theorem toBundled_homAssociator (H : HomAlgebra R A) (h : H.IsMultiplicative) (x y z : A) :
    (H.toBundled h).homAssociator x y z = H.homAssociator x y z := rfl

/-- Views a bundled `_root_.HomAlgebra R A` as an unbundled `HomAlgebra R A`. -/
def ofBundled (H : _root_.HomAlgebra R A) : HomAlgebra R A where
  toHomModule := H.toHomModule
  mul := H.mul
@[simp, grind =] theorem ofBundled_toHomModule (H : _root_.HomAlgebra R A) :
    (ofBundled H).toHomModule = H.toHomModule := rfl
@[simp, grind =] theorem ofBundled_twist (H : _root_.HomAlgebra R A) :
    (ofBundled H).twist = H.twist := rfl
@[simp, grind =] theorem ofBundled_mul (H : _root_.HomAlgebra R A) :
    (ofBundled H).mul = H.mul := rfl
/-- `ofBundled H` is automatically multiplicative. -/
theorem ofBundled_isMultiplicative (H : _root_.HomAlgebra R A) :
    (ofBundled H).IsMultiplicative := H.map_mul
/-- The Hom-associator of `ofBundled H` agrees with `H.homAssociator`. -/
theorem ofBundled_homAssociator (H : _root_.HomAlgebra R A) (x y z : A) :
    (ofBundled H).homAssociator x y z = H.homAssociator x y z := rfl
@[simp] theorem ofBundled_toBundled (H : HomAlgebra R A) (h : H.IsMultiplicative) :
    ofBundled (H.toBundled h) = H := rfl
@[simp] theorem toBundled_ofBundled (H : _root_.HomAlgebra R A) :
    (ofBundled H).toBundled (ofBundled_isMultiplicative H) = H := rfl

/-- The canonical `_root_.HomBracketAlgebra R A` formed by the commutator of `H`. -/
def commutatorHomBracket (H : HomAlgebra R A) : _root_.HomBracketAlgebra R A where
  toHomModule := H.toHomModule
  bracket := H.commutator
  bracket_self := H.commutator_self
@[simp, grind =] theorem commutatorHomBracket_toHomModule (H : HomAlgebra R A) :
    H.commutatorHomBracket.toHomModule = H.toHomModule := rfl
@[simp, grind =] theorem commutatorHomBracket_twist (H : HomAlgebra R A) :
    H.commutatorHomBracket.twist = H.twist := rfl
@[simp, grind =] theorem commutatorHomBracket_bracket (H : HomAlgebra R A) :
    H.commutatorHomBracket.bracket = H.commutator := rfl
/-- The commutator Hom-bracket algebra of a multiplicative `HomAlgebra` is multiplicative. -/
theorem IsMultiplicative.commutatorHomBracket {H : HomAlgebra R A} (h : H.IsMultiplicative) :
    H.commutatorHomBracket.IsMultiplicative := ⟨h.twist_commutator⟩

/-- A Hom-algebra `H` is *regular* if its twisting endomorphism `α` is bijective. -/
def IsRegular (H : HomAlgebra R A) : Prop := Function.Bijective H.twist
@[simp, grind =] theorem isRegular_iff {H : HomAlgebra R A} :
    H.IsRegular ↔ Function.Bijective H.twist := Iff.rfl
/-- A Hom-algebra `H` is *involutive* if `α(α(x)) = x` for all `x`. -/
def IsInvolutive (H : HomAlgebra R A) : Prop := ∀ x : A, H.twist (H.twist x) = x
@[simp, grind =] theorem isInvolutive_iff {H : HomAlgebra R A} :
    H.IsInvolutive ↔ ∀ x : A, H.twist (H.twist x) = x := Iff.rfl
/-- Every involutive Hom-algebra is regular. -/
theorem IsInvolutive.isRegular {H : HomAlgebra R A} (h : H.IsInvolutive) : H.IsRegular :=
  Function.Involutive.bijective h

/-- The Hom-Jacobian `J_α(x, y, z) = μ(μ x y, α z) + μ(μ y z, α x) + μ(μ z x, α y)`. -/
def homJacobian (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) (x y z : A) : A :=
  μ (μ x y) (α z) + μ (μ y z) (α x) + μ (μ z x) (α y)
/-- Definitional unfolding of `HomAlgebra.homJacobian`. -/
theorem homJacobian_def (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    homJacobian μ α = fun x y z ↦ μ (μ x y) (α z) + μ (μ y z) (α x) + μ (μ z x) (α y) := rfl
@[simp, grind =] theorem homJacobian_apply (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (x y z : A) : homJacobian μ α x y z = μ (μ x y) (α z) + μ (μ y z) (α x) + μ (μ z x) (α y) := rfl
/-- Cyclic invariance `J_α(y, z, x) = J_α(x, y, z)` of the Hom-Jacobian. -/
theorem homJacobian_cycle (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) (x y z : A) :
    homJacobian μ α y z x = homJacobian μ α x y z := by simp only [homJacobian_apply]; abel
/-- Two-step cyclic invariance `J_α(z, x, y) = J_α(x, y, z)` of the Hom-Jacobian. -/
theorem homJacobian_cycle_right (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) (x y z : A) :
    homJacobian μ α z x y = homJacobian μ α x y z := (homJacobian_cycle μ α z x y).symm

/-- `H.homJacobiator` equals `-homJacobian H.bracket H.twist` on any `_root_.HomBracketAlgebra`. -/
theorem homJacobiator_eq_neg_homJacobian (H : _root_.HomBracketAlgebra R A) (x y z : A) :
    H.homJacobiator x y z = -homJacobian H.bracket H.twist x y z := by
  simp only [_root_.HomBracketAlgebra.homJacobiator_def, homJacobian_apply]
  rw [H.bracket_skew (H.twist x) (H.bracket y z), H.bracket_skew (H.twist y) (H.bracket z x),
    H.bracket_skew (H.twist z) (H.bracket x y)]
  abel

/-- `homJacobian H.bracket H.twist` equals `-H.homJacobiator` on any `_root_.HomBracketAlgebra`. -/
theorem homJacobian_eq_neg_homJacobiator (H : _root_.HomBracketAlgebra R A) (x y z : A) :
    homJacobian H.bracket H.twist x y z = -H.homJacobiator x y z := by
  rw [homJacobiator_eq_neg_homJacobian, neg_neg]

/-- Equivalence between `_root_.HomBracketAlgebra.IsHomMalcev` and the `homJacobian` form. -/
theorem isHomMalcev_iff_homJacobian (H : _root_.HomBracketAlgebra R A) :
    H.IsHomMalcev ↔
      ∀ x y z : A,
        homJacobian H.bracket H.twist (H.twist x) (H.twist y) (H.bracket x z) =
          H.bracket (homJacobian H.bracket H.twist x y z) (H.twist (H.twist x)) := by
  rw [_root_.HomBracketAlgebra.isHomMalcev_iff]
  refine forall₃_congr fun x y z ↦ ?_
  simp only [homJacobiator_eq_neg_homJacobian, map_neg, LinearMap.neg_apply, neg_inj]

/-- A Hom-algebra `H` is *Hom-Malcev admissible* if its commutator satisfies Hom-Malcev. -/
def IsHomMalcevAdmissible (H : HomAlgebra R A) : Prop :=
  ∀ x y z : A, homJacobian H.commutator H.twist (H.twist x) (H.twist y) (H.commutator x z) =
    H.commutator (homJacobian H.commutator H.twist x y z) (H.twist (H.twist x))
@[simp, grind =] theorem isHomMalcevAdmissible_iff {H : HomAlgebra R A} :
    H.IsHomMalcevAdmissible ↔ ∀ x y z : A,
      homJacobian H.commutator H.twist (H.twist x) (H.twist y) (H.commutator x z) =
        H.commutator (homJacobian H.commutator H.twist x y z) (H.twist (H.twist x)) := Iff.rfl

/-- Hom-Malcev admissibility of `H` gives `H.commutatorHomBracket.IsHomMalcev`. -/
theorem commutatorHomBracket_isHomMalcev_of_admissible {H : HomAlgebra R A}
    (h : H.IsHomMalcevAdmissible) : H.commutatorHomBracket.IsHomMalcev :=
  (isHomMalcev_iff_homJacobian H.commutatorHomBracket).mpr h

/-- Sagle-type four-variable Hom-Malcev identity on a Hom-algebra `(A, μ, α)`. -/
def SatisfiesSagleHom (H : HomAlgebra R A) : Prop :=
  ∀ x y z t : A, H.mul (H.twist (H.mul x z)) (H.twist (H.mul y t)) =
    H.mul (H.mul (H.mul x y) (H.twist z)) (H.twist (H.twist t)) +
      H.mul (H.mul (H.mul y z) (H.twist t)) (H.twist (H.twist x)) +
      H.mul (H.mul (H.mul z t) (H.twist x)) (H.twist (H.twist y)) +
      H.mul (H.mul (H.mul t x) (H.twist y)) (H.twist (H.twist z))
@[simp, grind =] theorem satisfiesSagleHom_iff {H : HomAlgebra R A} :
    H.SatisfiesSagleHom ↔ ∀ x y z t : A, H.mul (H.twist (H.mul x z)) (H.twist (H.mul y t)) =
      H.mul (H.mul (H.mul x y) (H.twist z)) (H.twist (H.twist t)) +
        H.mul (H.mul (H.mul y z) (H.twist t)) (H.twist (H.twist x)) +
        H.mul (H.mul (H.mul z t) (H.twist x)) (H.twist (H.twist y)) +
        H.mul (H.mul (H.mul t x) (H.twist y)) (H.twist (H.twist z)) := Iff.rfl

end HomAlgebra

/-! ### 2. Hom-alternative algebras, bimodules, and operators (`HomAlternative`) -/

namespace HomAlternative

/-- A *Hom-alternative algebra* over `R` satisfies `as_α(x, x, y) = 0` and `as_α(y, x, x) = 0`. -/
@[ext] structure HomAlternativeAlgebra (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A]
    extends HomAlgebra R A where
  /-- Left Hom-alternative identity `as_α(x, x, y) = 0`. -/
  left_hom_alt : ∀ x y : A, toHomAlgebra.homAssociator x x y = 0
  /-- Right Hom-alternative identity `as_α(y, x, x) = 0`. -/
  right_hom_alt : ∀ x y : A, toHomAlgebra.homAssociator y x x = 0

namespace HomAlternativeAlgebra
/-- Classical non-unital alternative `R`-algebra as a `HomAlternativeAlgebra` (`twist = id`). -/
def ofAlternative (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [IsAlternative A] : HomAlternativeAlgebra R A where
  mul := LinearMap.mul R A
  twist := LinearMap.id
  left_hom_alt x y := sub_eq_zero.mpr (IsLeftAlternative.left_alt x y)
  right_hom_alt x y := sub_eq_zero.mpr (IsRightAlternative.right_alt y x)
@[simp, grind =] theorem ofAlternative_mul_apply {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    [IsAlternative A] (x y : A) : (ofAlternative R A).mul x y = x * y := rfl
@[simp, grind =] theorem ofAlternative_twist {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [IsAlternative A] :
    (ofAlternative R A).twist = LinearMap.id := rfl
/-- `ofAlternative R A` is multiplicative. -/
theorem ofAlternative_isMultiplicative (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [IsAlternative A] :
    (ofAlternative R A).toHomAlgebra.IsMultiplicative := fun _ _ ↦ rfl
end HomAlternativeAlgebra

section HomAltCarrier
variable {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]

namespace HomAlternativeAlgebra
@[simp, grind =] theorem homAssociator_self_left (A : HomAlternativeAlgebra R M) (x y : M) :
    A.homAssociator x x y = 0 := A.left_hom_alt x y
@[simp, grind =] theorem homAssociator_self_right (A : HomAlternativeAlgebra R M) (y x : M) :
    A.homAssociator y x x = 0 := A.right_hom_alt x y
/-- Polarized left Hom-alternative law `as_α(x, y, z) + as_α(y, x, z) = 0` (characteristic-free). -/
theorem homAssociator_add_swap_left (A : HomAlternativeAlgebra R M) (x y z : M) :
    A.homAssociator x y z + A.homAssociator y x z = 0 := by
  have h := A.left_hom_alt (x + y) z
  rw [HomAlgebra.homAssociator_add_left, HomAlgebra.homAssociator_add_middle,
    HomAlgebra.homAssociator_add_middle, A.left_hom_alt, A.left_hom_alt, zero_add, add_zero] at h
  exact h
/-- Swapping the first two arguments of `homAssociator` negates it. -/
theorem homAssociator_swap_left (A : HomAlternativeAlgebra R M) (x y z : M) :
    A.homAssociator y x z = -A.homAssociator x y z :=
  eq_neg_of_add_eq_zero_left (A.homAssociator_add_swap_left y x z)
/-- Polarized right Hom-alternative law `as_α(x, y, z) + as_α(x, z, y) = 0`. -/
theorem homAssociator_add_swap_right (A : HomAlternativeAlgebra R M) (x y z : M) :
    A.homAssociator x y z + A.homAssociator x z y = 0 := by
  have h := A.right_hom_alt (y + z) x
  rw [HomAlgebra.homAssociator_add_middle, HomAlgebra.homAssociator_add_right,
    HomAlgebra.homAssociator_add_right, A.right_hom_alt, A.right_hom_alt, zero_add, add_zero] at h
  exact h
/-- Swapping the last two arguments of `homAssociator` negates it. -/
theorem homAssociator_swap_right (A : HomAlternativeAlgebra R M) (x y z : M) :
    A.homAssociator x z y = -A.homAssociator x y z :=
  eq_neg_of_add_eq_zero_left (A.homAssociator_add_swap_right x z y)
/-- Cyclic invariance `as_α(y, z, x) = as_α(x, y, z)` of `homAssociator`. -/
theorem homAssociator_cycle_left (A : HomAlternativeAlgebra R M) (x y z : M) :
    A.homAssociator y z x = A.homAssociator x y z := by
  rw [A.homAssociator_swap_right y x z, A.homAssociator_swap_left x y z, neg_neg]
/-- Swapping the outer arguments of `homAssociator` negates it. -/
theorem homAssociator_swap_outer (A : HomAlternativeAlgebra R M) (x y z : M) :
    A.homAssociator z y x = -A.homAssociator x y z := by
  rw [A.homAssociator_cycle_left x z y, A.homAssociator_swap_right x y z]
/-- Polarized Hom-flexible law `as_α(x, y, z) + as_α(z, y, x) = 0`. -/
theorem homAssociator_add_swap_outer (A : HomAlternativeAlgebra R M) (x y z : M) :
    A.homAssociator x y z + A.homAssociator z y x = 0 := by
  rw [A.homAssociator_swap_outer x y z, add_neg_cancel]
@[simp, grind =] theorem homAssociator_self_outer (A : HomAlternativeAlgebra R M) (x y : M) :
    A.homAssociator x y x = 0 := by
  rw [A.homAssociator_swap_right x x y, A.homAssociator_self_left, neg_zero]

/-- Multiplicativity of a Hom-alternative algebra (`α(x * y) = α(x) * α(y)`). -/
def IsMultiplicative (A : HomAlternativeAlgebra R M) : Prop := A.toHomAlgebra.IsMultiplicative
@[simp, grind =] theorem isMultiplicative_iff {A : HomAlternativeAlgebra R M} :
    A.IsMultiplicative ↔ ∀ x y : M, A.twist (A.mul x y) = A.mul (A.twist x) (A.twist y) := Iff.rfl
/-- Regularity (`Function.Bijective A.twist`) of a Hom-alternative algebra. -/
def IsRegular (A : HomAlternativeAlgebra R M) : Prop := A.toHomAlgebra.IsRegular
@[simp, grind =] theorem isRegular_iff {A : HomAlternativeAlgebra R M} :
    A.IsRegular ↔ Function.Bijective A.twist := Iff.rfl
/-- Involutivity (`∀ x, A.twist (A.twist x) = x`) of a Hom-alternative algebra. -/
def IsInvolutive (A : HomAlternativeAlgebra R M) : Prop := A.toHomAlgebra.IsInvolutive
@[simp, grind =] theorem isInvolutive_iff {A : HomAlternativeAlgebra R M} :
    A.IsInvolutive ↔ ∀ x : M, A.twist (A.twist x) = x := Iff.rfl

/-- Bridges a multiplicative `HomAlternativeAlgebra` to `_root_.HomAlgebra R M`. -/
def toBundled (A : HomAlternativeAlgebra R M) (hmul : A.IsMultiplicative) :
    _root_.HomAlgebra R M := A.toHomAlgebra.toBundled hmul
@[simp, grind =] theorem toBundled_toHomModule (A : HomAlternativeAlgebra R M)
    (hmul : A.IsMultiplicative) : (A.toBundled hmul).toHomModule = A.toHomModule := rfl
@[simp, grind =] theorem toBundled_mul (A : HomAlternativeAlgebra R M) (hmul : A.IsMultiplicative) :
    (A.toBundled hmul).mul = A.mul := rfl
@[simp, grind =] theorem toBundled_twist (A : HomAlternativeAlgebra R M)
    (hmul : A.IsMultiplicative) : (A.toBundled hmul).twist = A.twist := rfl
/-- A multiplicative `HomAlternativeAlgebra` satisfies `_root_.HomAlgebra.IsHomAlternative`. -/
theorem isHomAlternative_toBundled (A : HomAlternativeAlgebra R M) (hmul : A.IsMultiplicative) :
    (A.toBundled hmul).IsHomAlternative where
  left_hom_alt x y := by
    change A.homAssociator x x y = 0; exact A.left_hom_alt x y
  right_hom_alt x y := by
    change A.homAssociator x y y = 0; exact A.right_hom_alt y x
end HomAlternativeAlgebra
end HomAltCarrier

namespace HomAlternativeAlgebra
/-- For classical non-unital alternative algebras, `toBundled` coincides with
`_root_.HomAlgebra.ofNonUnitalAlg`. -/
theorem ofAlternative_toBundled_eq_ofNonUnitalAlg (R A : Type*) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    [IsAlternative A] :
    (ofAlternative R A).toBundled (ofAlternative_isMultiplicative R A) =
      _root_.HomAlgebra.ofNonUnitalAlg R A := rfl
end HomAlternativeAlgebra

section HomAltOps
variable {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]

namespace HomAlternativeAlgebra

/-- Views a bundled Hom-alternative `_root_.HomAlgebra` as an unbundled `HomAlternativeAlgebra`. -/
def ofBundled (H : _root_.HomAlgebra R M) [H.IsHomAlternative] : HomAlternativeAlgebra R M where
  toHomAlgebra := HomAlgebra.ofBundled H
  left_hom_alt x y := by
    change H.homAssociator x x y = 0
    exact _root_.HomAlgebra.IsLeftHomAlternative.left_hom_alt x y
  right_hom_alt x y := by
    change H.homAssociator y x x = 0
    exact _root_.HomAlgebra.IsRightHomAlternative.right_hom_alt y x
@[simp, grind =] theorem ofBundled_mul (H : _root_.HomAlgebra R M) [H.IsHomAlternative] :
    (ofBundled H).mul = H.mul := rfl
@[simp, grind =] theorem ofBundled_twist (H : _root_.HomAlgebra R M) [H.IsHomAlternative] :
    (ofBundled H).twist = H.twist := rfl
/-- `ofBundled H` is automatically multiplicative. -/
theorem ofBundled_isMultiplicative (H : _root_.HomAlgebra R M) [H.IsHomAlternative] :
    (ofBundled H).IsMultiplicative := H.map_mul
@[simp] theorem ofBundled_toBundled (A : HomAlternativeAlgebra R M) (hmul : A.IsMultiplicative) :
    @ofBundled R M _ _ _ (A.toBundled hmul) (A.isHomAlternative_toBundled hmul) = A := rfl
@[simp] theorem toBundled_ofBundled (H : _root_.HomAlgebra R M) [H.IsHomAlternative] :
    (ofBundled H).toBundled (ofBundled_isMultiplicative H) = H := rfl
end HomAlternativeAlgebra

/-- `(V, l, r, β)` is a *bimodule* of a Hom-alternative algebra `A = (M, *, α)`. -/
def IsBimodule (A : HomAlternativeAlgebra R M)
    (l r : M →ₗ[R] Module.End R V) (β : Module.End R V) : Prop :=
  (∀ x : M, l (A.mul x x) ∘ₗ β = l (A.twist x) ∘ₗ l x) ∧
    (∀ x : M, r (A.mul x x) ∘ₗ β = r (A.twist x) ∘ₗ r x) ∧
    (∀ x y : M, r (A.twist y) ∘ₗ l x - l (A.twist x) ∘ₗ r y =
      r (A.mul x y) ∘ₗ β - r (A.twist y) ∘ₗ r x) ∧
    ∀ x y : M, l (A.mul y x) ∘ₗ β - l (A.twist y) ∘ₗ l x =
      l (A.twist y) ∘ₗ r x - r (A.twist x) ∘ₗ l y
@[simp, grind =] theorem isBimodule_iff {A : HomAlternativeAlgebra R M}
    {l r : M →ₗ[R] Module.End R V} {β : Module.End R V} :
    IsBimodule A l r β ↔ (∀ x : M, l (A.mul x x) ∘ₗ β = l (A.twist x) ∘ₗ l x) ∧
      (∀ x : M, r (A.mul x x) ∘ₗ β = r (A.twist x) ∘ₗ r x) ∧
      (∀ x y : M, r (A.twist y) ∘ₗ l x - l (A.twist x) ∘ₗ r y =
        r (A.mul x y) ∘ₗ β - r (A.twist y) ∘ₗ r x) ∧
      ∀ x y : M, l (A.mul y x) ∘ₗ β - l (A.twist y) ∘ₗ l x =
        l (A.twist y) ∘ₗ r x - r (A.twist x) ∘ₗ l y := Iff.rfl

/-- `(V, l, r, β)` is a *multiplicative bimodule* of `A` if `β` intertwines `l` and `r` via `α`. -/
def IsMultiplicativeBimodule (A : HomAlternativeAlgebra R M)
    (l r : M →ₗ[R] Module.End R V) (β : Module.End R V) : Prop :=
  IsBimodule A l r β ∧
    (∀ x : M, β ∘ₗ l x = l (A.twist x) ∘ₗ β) ∧ (∀ x : M, β ∘ₗ r x = r (A.twist x) ∘ₗ β)
@[simp, grind =] theorem isMultiplicativeBimodule_iff {A : HomAlternativeAlgebra R M}
    {l r : M →ₗ[R] Module.End R V} {β : Module.End R V} :
    IsMultiplicativeBimodule A l r β ↔ IsBimodule A l r β ∧
      (∀ x : M, β ∘ₗ l x = l (A.twist x) ∘ₗ β) ∧ (∀ x : M, β ∘ₗ r x = r (A.twist x) ∘ₗ β) :=
  Iff.rfl

/-- `T : V →ₗ[R] M` is a *Kupershmidt operator* on `A` with respect to `(V, l, r, β)`. -/
def IsKupershmidt (A : HomAlternativeAlgebra R M)
    (l r : M →ₗ[R] Module.End R V) (β : Module.End R V) (T : V →ₗ[R] M) : Prop :=
  A.twist ∘ₗ T = T ∘ₗ β ∧ ∀ a b : V, A.mul (T a) (T b) = T (l (T a) b + r (T b) a)
@[simp, grind =] theorem isKupershmidt_iff {A : HomAlternativeAlgebra R M}
    {l r : M →ₗ[R] Module.End R V} {β : Module.End R V} {T : V →ₗ[R] M} :
    IsKupershmidt A l r β T ↔
      A.twist ∘ₗ T = T ∘ₗ β ∧ ∀ a b : V, A.mul (T a) (T b) = T (l (T a) b + r (T b) a) := Iff.rfl

/-- `R_op : M →ₗ[R] M` is a *Rota–Baxter operator of weight `0`* on `A`. -/
def IsRotaBaxter (A : HomAlternativeAlgebra R M) (R_op : Module.End R M) : Prop :=
  R_op ∘ₗ A.twist = A.twist ∘ₗ R_op ∧
    ∀ x y : M, A.mul (R_op x) (R_op y) = R_op (A.mul (R_op x) y + A.mul x (R_op y))
@[simp, grind =] theorem isRotaBaxter_iff {A : HomAlternativeAlgebra R M} {R_op : Module.End R M} :
    IsRotaBaxter A R_op ↔ R_op ∘ₗ A.twist = A.twist ∘ₗ R_op ∧
      ∀ x y : M, A.mul (R_op x) (R_op y) = R_op (A.mul (R_op x) y + A.mul x (R_op y)) := Iff.rfl

/-- Rota–Baxter operators on `A` coincide with Kupershmidt operators for `(leftMul, rightMul)`. -/
theorem isKupershmidt_leftRightMul_iff_isRotaBaxter
    (A : HomAlternativeAlgebra R M) (R_op : Module.End R M) :
    IsKupershmidt A A.leftMul A.rightMul A.twist R_op ↔ IsRotaBaxter A R_op := by
  simp only [isKupershmidt_iff, isRotaBaxter_iff, HomAlgebra.leftMul_apply,
    HomAlgebra.rightMul_apply]
  exact and_congr eq_comm Iff.rfl

end HomAltOps

end HomAlternative

/-! ### 3. Hom-Malcev representations, operators, and deformations (`HomMalcev`) -/

namespace HomMalcev

variable {R M N P V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] [AddCommGroup V] [Module R V]

/-- Underlying `HomAlgebra` `(M, bracket, twist)` of a `_root_.HomBracketAlgebra`. -/
def toHomAlgebra (A : _root_.HomBracketAlgebra R M) : HomAlgebra R M :=
  { toHomModule := A.toHomModule, mul := A.bracket }
@[simp, grind =] theorem toHomAlgebra_toHomModule (A : _root_.HomBracketAlgebra R M) :
    (toHomAlgebra A).toHomModule = A.toHomModule := rfl
@[simp, grind =] theorem toHomAlgebra_mul (A : _root_.HomBracketAlgebra R M) :
    (toHomAlgebra A).mul = A.bracket := rfl
@[simp, grind =] theorem toHomAlgebra_twist (A : _root_.HomBracketAlgebra R M) :
    (toHomAlgebra A).twist = A.twist := rfl

/-- Regularity (`Function.Bijective A.twist`) of a Hom-bracket algebra. -/
def IsRegular (A : _root_.HomBracketAlgebra R M) : Prop := (toHomAlgebra A).IsRegular
@[simp, grind =] theorem isRegular_iff {A : _root_.HomBracketAlgebra R M} :
    IsRegular A ↔ Function.Bijective A.twist := Iff.rfl

/-- Involutivity (`∀ x, A.twist (A.twist x) = x`) of a Hom-bracket algebra. -/
def IsInvolutive (A : _root_.HomBracketAlgebra R M) : Prop := (toHomAlgebra A).IsInvolutive
@[simp, grind =] theorem isInvolutive_iff {A : _root_.HomBracketAlgebra R M} :
    IsInvolutive A ↔ ∀ x : M, A.twist (A.twist x) = x := Iff.rfl

/-- Four-variable Sagle-type Hom-Malcev identity on a Hom-bracket algebra. -/
def SatisfiesSagleHom (A : _root_.HomBracketAlgebra R M) : Prop :=
  (toHomAlgebra A).SatisfiesSagleHom
@[simp, grind =] theorem satisfiesSagleHom_iff {A : _root_.HomBracketAlgebra R M} :
    SatisfiesSagleHom A ↔ ∀ x y z t : M,
      A.bracket (A.twist (A.bracket x z)) (A.twist (A.bracket y t)) =
        A.bracket (A.bracket (A.bracket x y) (A.twist z)) (A.twist (A.twist t)) +
          A.bracket (A.bracket (A.bracket y z) (A.twist t)) (A.twist (A.twist x)) +
          A.bracket (A.bracket (A.bracket z t) (A.twist x)) (A.twist (A.twist y)) +
          A.bracket (A.bracket (A.bracket t x) (A.twist y)) (A.twist (A.twist z)) := Iff.rfl

/-- When `A.twist = LinearMap.id`, a Hom-Malcev `_root_.HomBracketAlgebra` recovers a classical
`MalcevRing`. -/
@[instance_reducible] def toMalcevRingOfTwistEqId (A : _root_.HomBracketAlgebra R M)
    [A.IsHomMalcev] (h : A.twist = LinearMap.id) : MalcevRing M where
  toAddCommGroup := inferInstance
  bracket x y := A.bracket x y
  add_lie x y z := by simp only [map_add, LinearMap.add_apply]
  lie_add x y z := map_add (A.bracket x) y z
  lie_self := A.bracket_self
  malcev_jacobi x y z := by
    have hm := (HomAlgebra.isHomMalcev_iff_homJacobian A).mp inferInstance x y z
    rw [h] at hm
    simp only [HomAlgebra.homJacobian_apply, LinearMap.id_coe, id_eq] at hm
    exact hm

/-- When `A.twist = LinearMap.id`, a Hom-Malcev `_root_.HomBracketAlgebra` recovers a classical
`MalcevAlgebra R M`. -/
@[instance_reducible] def toMalcevAlgebraOfTwistEqId (A : _root_.HomBracketAlgebra R M)
    [A.IsHomMalcev] (h : A.twist = LinearMap.id) :
    @MalcevAlgebra R M _ (toMalcevRingOfTwistEqId A h) :=
  let _ : MalcevRing M := toMalcevRingOfTwistEqId A h
  { toModule := inferInstance
    smul_lie := fun r x y ↦ by change A.bracket (r • x) y = r • A.bracket x y; simp
    lie_smul := fun r x y ↦ map_smul (A.bracket x) r y }

/-- Classical `MalcevHom` viewed as a `_root_.HomBracketHom` between `ofMalcevAlgebra`s. -/
def ofMalcevHom {M' N' : Type*} [MalcevRing M'] [MalcevAlgebra R M']
    [MalcevRing N'] [MalcevAlgebra R N'] (f : MalcevHom R M' N') :
    _root_.HomBracketHom (_root_.HomBracketAlgebra.ofMalcevAlgebra R M')
      (_root_.HomBracketAlgebra.ofMalcevAlgebra R N') where
  toLinearMap := f.toLinearMap
  map_twist' _ := rfl
  map_bracket' x y := f.map_lie x y
@[simp, grind =] theorem ofMalcevHom_apply {M' N' : Type*} [MalcevRing M'] [MalcevAlgebra R M']
    [MalcevRing N'] [MalcevAlgebra R N'] (f : MalcevHom R M' N') (x : M') :
    ofMalcevHom f x = f x := rfl

/-- Recovers a `MalcevHom` from a `_root_.HomBracketHom` when both twists are `LinearMap.id`. -/
def toMalcevHomOfTwistEqId {A : _root_.HomBracketAlgebra R M} {B : _root_.HomBracketAlgebra R N}
    [A.IsHomMalcev] [B.IsHomMalcev] (f : _root_.HomBracketHom A B)
    (hA : A.twist = LinearMap.id) (hB : B.twist = LinearMap.id) :
    @MalcevHom R M N _ (toMalcevRingOfTwistEqId A hA) (toMalcevAlgebraOfTwistEqId A hA)
      (toMalcevRingOfTwistEqId B hB) (toMalcevAlgebraOfTwistEqId B hB) :=
  let _ : MalcevRing M := toMalcevRingOfTwistEqId A hA
  let _ : MalcevAlgebra R M := toMalcevAlgebraOfTwistEqId A hA
  let _ : MalcevRing N := toMalcevRingOfTwistEqId B hB
  let _ : MalcevAlgebra R N := toMalcevAlgebraOfTwistEqId B hB
  { toLinearMap := f.toLinearMap, map_lie' := fun x y ↦ f.map_bracket x y }

/-- `(V, ϱ, β)` is a *representation* of a Hom-bracket algebra `A = (M, [-, -], α)`. -/
def IsRepresentation (A : _root_.HomBracketAlgebra R M)
    (ϱ : M →ₗ[R] Module.End R V) (β : Module.End R V) : Prop :=
  (∀ x : M, ϱ (A.twist x) ∘ₗ β = β ∘ₗ ϱ x) ∧ ∀ x y z : M,
    ϱ (A.bracket (A.bracket x y) (A.twist z)) ∘ₗ (β ∘ₗ β) =
      ϱ (A.twist (A.twist x)) ∘ₗ ϱ (A.twist y) ∘ₗ ϱ z -
        ϱ (A.twist (A.twist z)) ∘ₗ ϱ (A.twist x) ∘ₗ ϱ y +
        ϱ (A.twist (A.twist y)) ∘ₗ ϱ (A.bracket z x) ∘ₗ β -
        ϱ (A.twist (A.bracket y z)) ∘ₗ ϱ (A.twist x) ∘ₗ β
@[simp, grind =] theorem isRepresentation_iff {A : _root_.HomBracketAlgebra R M}
    {ϱ : M →ₗ[R] Module.End R V} {β : Module.End R V} :
    IsRepresentation A ϱ β ↔ (∀ x : M, ϱ (A.twist x) ∘ₗ β = β ∘ₗ ϱ x) ∧ ∀ x y z : M,
      ϱ (A.bracket (A.bracket x y) (A.twist z)) ∘ₗ (β ∘ₗ β) =
        ϱ (A.twist (A.twist x)) ∘ₗ ϱ (A.twist y) ∘ₗ ϱ z -
          ϱ (A.twist (A.twist z)) ∘ₗ ϱ (A.twist x) ∘ₗ ϱ y +
          ϱ (A.twist (A.twist y)) ∘ₗ ϱ (A.bracket z x) ∘ₗ β -
          ϱ (A.twist (A.bracket y z)) ∘ₗ ϱ (A.twist x) ∘ₗ β := Iff.rfl
/-- Pointwise intertwining equation `ϱ (A.twist x) (β a) = β (ϱ x a)` of a representation. -/
theorem IsRepresentation.twist_apply {A : _root_.HomBracketAlgebra R M} {ϱ : M →ₗ[R] Module.End R V}
    {β : Module.End R V} (h : IsRepresentation A ϱ β) (x : M) (a : V) :
    ϱ (A.twist x) (β a) = β (ϱ x a) := LinearMap.congr_fun (h.1 x) a
/-- Pointwise operator equation of a Hom-Malcev representation. -/
theorem IsRepresentation.bracket_apply {A : _root_.HomBracketAlgebra R M}
    {ϱ : M →ₗ[R] Module.End R V} {β : Module.End R V} (h : IsRepresentation A ϱ β)
    (x y z : M) (a : V) :
    ϱ (A.bracket (A.bracket x y) (A.twist z)) (β (β a)) =
      ϱ (A.twist (A.twist x)) (ϱ (A.twist y) (ϱ z a)) -
        ϱ (A.twist (A.twist z)) (ϱ (A.twist x) (ϱ y a)) +
        ϱ (A.twist (A.twist y)) (ϱ (A.bracket z x) (β a)) -
        ϱ (A.twist (A.bracket y z)) (ϱ (A.twist x) (β a)) := by
  simpa only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply] using
    LinearMap.congr_fun (h.2 x y z) a

/-- The adjoint map `ad_x(y) = [x, y]` of a Hom-bracket algebra `A`. -/
def adjoint (A : _root_.HomBracketAlgebra R M) : M →ₗ[R] Module.End R M := A.bracket
/-- Definitional unfolding of `HomMalcev.adjoint`. -/
theorem adjoint_def (A : _root_.HomBracketAlgebra R M) : adjoint A = A.bracket := rfl
@[simp, grind =] theorem adjoint_apply (A : _root_.HomBracketAlgebra R M) (x y : M) :
    adjoint A x y = A.bracket x y := rfl

/-- Semidirect-product bracket `[(x, a), (y, b)]_ϱ = ([x, y], ϱ(x) b - ϱ(y) a)` on `M × V`. -/
def semidirectBracket (A : _root_.HomBracketAlgebra R M) (ϱ : M →ₗ[R] Module.End R V) :
    (M × V) →ₗ[R] (M × V) →ₗ[R] (M × V) where
  toFun p := { toFun q := (A.bracket p.1 q.1, ϱ p.1 q.2 - ϱ q.1 p.2),
               map_add' q₁ q₂ := Prod.ext (map_add (A.bracket p.1) q₁.1 q₂.1) (by simp; abel),
               map_smul' r q := Prod.ext (map_smul (A.bracket p.1) r q.1) (by simp [smul_sub]) }
  map_add' p₁ p₂ := LinearMap.ext fun q ↦ Prod.ext (by simp) (by simp; abel)
  map_smul' r p := LinearMap.ext fun q ↦ Prod.ext (by simp) (by simp [smul_sub])
@[simp, grind =] theorem semidirectBracket_apply (A : _root_.HomBracketAlgebra R M)
    (ϱ : M →ₗ[R] Module.End R V) (p q : M × V) :
    semidirectBracket A ϱ p q = (A.bracket p.1 q.1, ϱ p.1 q.2 - ϱ q.1 p.2) := rfl
@[simp, grind =] theorem semidirectBracket_fst (A : _root_.HomBracketAlgebra R M)
    (ϱ : M →ₗ[R] Module.End R V) (p q : M × V) :
    (semidirectBracket A ϱ p q).1 = A.bracket p.1 q.1 := rfl
@[simp, grind =] theorem semidirectBracket_snd (A : _root_.HomBracketAlgebra R M)
    (ϱ : M →ₗ[R] Module.End R V) (p q : M × V) :
    (semidirectBracket A ϱ p q).2 = ϱ p.1 q.2 - ϱ q.1 p.2 := rfl

/-- Semidirect-product twisting map `(x, a) ↦ (α x, β a)` on `M × V`. -/
def semidirectHom (A : _root_.HomBracketAlgebra R M) (β : Module.End R V) : Module.End R (M × V) :=
  A.twist.prodMap β
@[simp, grind =] theorem semidirectHom_apply (A : _root_.HomBracketAlgebra R M)
    (β : Module.End R V) (p : M × V) : semidirectHom A β p = (A.twist p.1, β p.2) := rfl
@[simp, grind =] theorem semidirectHom_fst (A : _root_.HomBracketAlgebra R M) (β : Module.End R V)
    (p : M × V) : (semidirectHom A β p).1 = A.twist p.1 := rfl
@[simp, grind =] theorem semidirectHom_snd (A : _root_.HomBracketAlgebra R M) (β : Module.End R V)
    (p : M × V) : (semidirectHom A β p).2 = β p.2 := rfl

/-- Contragredient action `ϱ*(x)(ξ)(a) = -ξ(ϱ(x) a)` on `Module.Dual R V`. -/
def dualAction (ϱ : M →ₗ[R] Module.End R V) : M →ₗ[R] Module.End R (Module.Dual R V) where
  toFun x := { toFun ξ := -ξ.comp (ϱ x),
               map_add' ξ₁ ξ₂ := LinearMap.ext fun a ↦ neg_add (ξ₁ (ϱ x a)) (ξ₂ (ϱ x a)),
               map_smul' r ξ := LinearMap.ext fun a ↦ (smul_neg r (ξ (ϱ x a))).symm }
  map_add' x y := LinearMap.ext fun ξ ↦ LinearMap.ext fun a ↦ by
    change -ξ ((ϱ (x + y)) a) = -ξ ((ϱ x) a) + -ξ ((ϱ y) a)
    rw [map_add, LinearMap.add_apply, map_add, neg_add]
  map_smul' r x := LinearMap.ext fun ξ ↦ LinearMap.ext fun a ↦ by
    change -ξ ((ϱ (r • x)) a) = r • -ξ ((ϱ x) a)
    rw [map_smul, LinearMap.smul_apply, map_smul, smul_neg]
@[simp, grind =] theorem dualAction_apply (ϱ : M →ₗ[R] Module.End R V)
    (x : M) (ξ : Module.Dual R V) (a : V) : dualAction ϱ x ξ a = -ξ (ϱ x a) := rfl

/-- Dual inverse twisting equivalence `(β⁻¹)* : ξ ↦ ξ ∘ β⁻¹` on `Module.Dual R V`. -/
def dualInvEnd (β : V ≃ₗ[R] V) : Module.Dual R V ≃ₗ[R] Module.Dual R V where
  toFun ξ := ξ ∘ₗ β.symm.toLinearMap
  invFun ξ := ξ ∘ₗ β.toLinearMap
  left_inv ξ := LinearMap.ext fun a ↦ by simp
  right_inv ξ := LinearMap.ext fun a ↦ by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp, grind =] theorem dualInvEnd_apply (β : V ≃ₗ[R] V) (ξ : Module.Dual R V) (a : V) :
    dualInvEnd β ξ a = ξ (β.symm a) := rfl
@[simp, grind =] theorem dualInvEnd_symm_apply (β : V ≃ₗ[R] V) (ξ : Module.Dual R V) (a : V) :
    (dualInvEnd β).symm ξ a = ξ (β a) := rfl

/-- Twisted dual representation `ϱ^⋆(x)(ξ) = ϱ*(α x)((β⁻²)* ξ)` on `Module.Dual R V`. -/
def dualRep (A : _root_.HomBracketAlgebra R M) (ϱ : M →ₗ[R] Module.End R V) (β : V ≃ₗ[R] V) :
    M →ₗ[R] Module.End R (Module.Dual R V) where
  toFun x := (dualAction ϱ (A.twist x)).comp
    ((dualInvEnd β).toLinearMap.comp (dualInvEnd β).toLinearMap)
  map_add' x y := LinearMap.ext fun ξ ↦ by
    change dualAction ϱ (A.twist (x + y)) _ = _; rw [map_add, map_add]; rfl
  map_smul' r x := LinearMap.ext fun ξ ↦ by
    change dualAction ϱ (A.twist (r • x)) _ = _; rw [map_smul, map_smul]; rfl
@[simp, grind =] theorem dualRep_apply (A : _root_.HomBracketAlgebra R M)
    (ϱ : M →ₗ[R] Module.End R V) (β : V ≃ₗ[R] V) (x : M) (ξ : Module.Dual R V) :
    dualRep A ϱ β x ξ = dualAction ϱ (A.twist x) (dualInvEnd β (dualInvEnd β ξ)) := rfl
@[simp, grind =] theorem dualRep_eval (A : _root_.HomBracketAlgebra R M)
    (ϱ : M →ₗ[R] Module.End R V) (β : V ≃ₗ[R] V) (x : M) (ξ : Module.Dual R V) (a : V) :
    dualRep A ϱ β x ξ a = -ξ (β.symm (β.symm (ϱ (A.twist x) a))) := rfl

/-- `T : V →ₗ[R] M` is a *Kupershmidt operator* on `(A, ϱ, β)`. -/
def IsKupershmidt (A : _root_.HomBracketAlgebra R M) (ϱ : M →ₗ[R] Module.End R V)
    (β : Module.End R V) (T : V →ₗ[R] M) : Prop :=
  A.twist ∘ₗ T = T ∘ₗ β ∧ ∀ a b : V, A.bracket (T a) (T b) = T (ϱ (T a) b - ϱ (T b) a)
@[simp, grind =] theorem isKupershmidt_iff {A : _root_.HomBracketAlgebra R M}
    {ϱ : M →ₗ[R] Module.End R V} {β : Module.End R V} {T : V →ₗ[R] M} :
    IsKupershmidt A ϱ β T ↔
      A.twist ∘ₗ T = T ∘ₗ β ∧ ∀ a b : V, A.bracket (T a) (T b) = T (ϱ (T a) b - ϱ (T b) a) :=
  Iff.rfl

/-- `R_op : M →ₗ[R] M` is a *Rota–Baxter operator of weight `0`* on `A`. -/
def IsRotaBaxter (A : _root_.HomBracketAlgebra R M) (R_op : Module.End R M) : Prop :=
  R_op ∘ₗ A.twist = A.twist ∘ₗ R_op ∧
    ∀ x y : M, A.bracket (R_op x) (R_op y) = R_op (A.bracket (R_op x) y + A.bracket x (R_op y))
@[simp, grind =] theorem isRotaBaxter_iff {A : _root_.HomBracketAlgebra R M}
    {R_op : Module.End R M} :
    IsRotaBaxter A R_op ↔ R_op ∘ₗ A.twist = A.twist ∘ₗ R_op ∧ ∀ x y : M,
      A.bracket (R_op x) (R_op y) = R_op (A.bracket (R_op x) y + A.bracket x (R_op y)) := Iff.rfl

/-- `N_op : M →ₗ[R] M` is a *Nijenhuis operator* on a Hom-bracket algebra `A`. -/
def IsNijenhuis (A : _root_.HomBracketAlgebra R M) (N_op : Module.End R M) : Prop :=
  A.twist ∘ₗ N_op = N_op ∘ₗ A.twist ∧ ∀ x y : M,
    A.bracket (N_op x) (N_op y) =
      N_op (A.bracket (N_op x) y - A.bracket (N_op y) x - N_op (A.bracket x y))
@[simp, grind =] theorem isNijenhuis_iff {A : _root_.HomBracketAlgebra R M}
    {N_op : Module.End R M} :
    IsNijenhuis A N_op ↔ A.twist ∘ₗ N_op = N_op ∘ₗ A.twist ∧ ∀ x y : M,
      A.bracket (N_op x) (N_op y) =
        N_op (A.bracket (N_op x) y - A.bracket (N_op y) x - N_op (A.bracket x y)) := Iff.rfl

/-- Graph submodule `Gr(T) = {(T a, a) | a ∈ V} ≤ M × V` of `T : V →ₗ[R] M`. -/
def kupershmidtGraph (T : V →ₗ[R] M) : Submodule R (M × V) where
  carrier := {p : M × V | p.1 = T p.2}
  add_mem' {p q} hp hq := by
    change (p + q).1 = T (p + q).2; rw [Prod.fst_add, Prod.snd_add, map_add, hp, hq]
  zero_mem' := by change (0 : M) = T 0; rw [map_zero]
  smul_mem' r {p} hp := by
    change (r • p).1 = T (r • p).2; rw [Prod.smul_fst, Prod.smul_snd, map_smul, hp]
@[simp, grind =] theorem mem_kupershmidtGraph_iff {T : V →ₗ[R] M} {p : M × V} :
    p ∈ kupershmidtGraph T ↔ p.1 = T p.2 := Iff.rfl
/-- Existential graph-pair characterization `(x, a) ∈ Gr(T) ↔ ∃ b, (T b, b) = (x, a)`. -/
theorem mem_kupershmidtGraph_iff_exists {T : V →ₗ[R] M} {p : M × V} :
    p ∈ kupershmidtGraph T ↔ ∃ a : V, (T a, a) = p :=
  ⟨fun h ↦ ⟨p.2, Prod.ext h.symm rfl⟩, fun ⟨_, ha⟩ ↦ ha ▸ rfl⟩

/-- Upper-triangular operator `N_T(x, a) = (T a, 0)` on `M × V`. -/
def kupershmidtNijenhuisMatrix (T : V →ₗ[R] M) : Module.End R (M × V) :=
  (LinearMap.inl R M V).comp (T.comp (LinearMap.snd R M V))
@[simp, grind =] theorem kupershmidtNijenhuisMatrix_apply (T : V →ₗ[R] M) (p : M × V) :
    kupershmidtNijenhuisMatrix T p = (T p.2, 0) := rfl

/-- `ω : M →ₗ[R] M →ₗ[R] R` is a *symplectic structure* on `A`. -/
def IsSymplecticForm (A : _root_.HomBracketAlgebra R M) (ω : M →ₗ[R] M →ₗ[R] R) : Prop :=
  (∀ x : M, ω x x = 0) ∧ Function.Bijective ω ∧ (∀ x y : M, ω (A.twist x) (A.twist y) = ω x y) ∧
    ∀ x y z : M,
      ω (A.bracket x y) (A.twist z) + ω (A.bracket y z) (A.twist x) +
        ω (A.bracket z x) (A.twist y) = 0
@[simp, grind =] theorem isSymplecticForm_iff {A : _root_.HomBracketAlgebra R M}
    {ω : M →ₗ[R] M →ₗ[R] R} :
    IsSymplecticForm A ω ↔ (∀ x : M, ω x x = 0) ∧ Function.Bijective ω ∧
      (∀ x y : M, ω (A.twist x) (A.twist y) = ω x y) ∧ ∀ x y z : M,
        ω (A.bracket x y) (A.twist z) + ω (A.bracket y z) (A.twist x) +
          ω (A.bracket z x) (A.twist y) = 0 := Iff.rfl

/-- `(φA, φV)` is a *morphism of Kupershmidt operators* from `T'` to `T` on `(A, ϱ, β)`. -/
def IsKupershmidtMorphism (A : _root_.HomBracketAlgebra R M) (ϱ : M →ₗ[R] Module.End R V)
    (β : Module.End R V) (T' T : V →ₗ[R] M) (φA : _root_.HomBracketHom A A)
    (φV : Module.End R V) : Prop :=
  T ∘ₗ φV = φA.toLinearMap ∘ₗ T' ∧ φV ∘ₗ β = β ∘ₗ φV ∧
    ∀ (x : M) (a : V), φV (ϱ x a) = ϱ (φA x) (φV a)
@[simp, grind =] theorem isKupershmidtMorphism_iff {A : _root_.HomBracketAlgebra R M}
    {ϱ : M →ₗ[R] Module.End R V} {β : Module.End R V} {T' T : V →ₗ[R] M}
    {φA : _root_.HomBracketHom A A} {φV : Module.End R V} :
    IsKupershmidtMorphism A ϱ β T' T φA φV ↔ T ∘ₗ φV = φA.toLinearMap ∘ₗ T' ∧ φV ∘ₗ β = β ∘ₗ φV ∧
      ∀ (x : M) (a : V), φV (ϱ x a) = ϱ (φA x) (φV a) := Iff.rfl

/-- `(φA, φV)` is an *isomorphism of Kupershmidt operators* from `T'` to `T`. -/
def IsKupershmidtIsomorphism (A : _root_.HomBracketAlgebra R M) (ϱ : M →ₗ[R] Module.End R V)
    (β : Module.End R V) (T' T : V →ₗ[R] M) (φA : _root_.HomBracketHom A A)
    (φV : Module.End R V) : Prop :=
  IsKupershmidtMorphism A ϱ β T' T φA φV ∧ Function.Bijective φA ∧ Function.Bijective φV
@[simp, grind =] theorem isKupershmidtIsomorphism_iff {A : _root_.HomBracketAlgebra R M}
    {ϱ : M →ₗ[R] Module.End R V} {β : Module.End R V} {T' T : V →ₗ[R] M}
    {φA : _root_.HomBracketHom A A} {φV : Module.End R V} :
    IsKupershmidtIsomorphism A ϱ β T' T φA φV ↔ IsKupershmidtMorphism A ϱ β T' T φA φV ∧
      Function.Bijective φA ∧ Function.Bijective φV := Iff.rfl

/-- `𝓣` generates a *one-parameter infinitesimal deformation* of a Kupershmidt operator `T`. -/
def IsKupershmidtInfDeformation (A : _root_.HomBracketAlgebra R M) (ϱ : M →ₗ[R] Module.End R V)
    (β : Module.End R V) (T 𝓣 : V →ₗ[R] M) : Prop := ∀ t : R, IsKupershmidt A ϱ β (T + t • 𝓣)
@[simp, grind =] theorem isKupershmidtInfDeformation_iff {A : _root_.HomBracketAlgebra R M}
    {ϱ : M →ₗ[R] Module.End R V} {β : Module.End R V} {T 𝓣 : V →ₗ[R] M} :
    IsKupershmidtInfDeformation A ϱ β T 𝓣 ↔ ∀ t : R, IsKupershmidt A ϱ β (T + t • 𝓣) := Iff.rfl

/-- `ω` generates a *one-parameter infinitesimal deformation* of a Hom-Malcev algebra `A`. -/
def IsHomMalcevInfDeformation (A : _root_.HomBracketAlgebra R M) (ω : M →ₗ[R] M →ₗ[R] M) :
    Prop :=
  ∀ t : R, (∀ x : M, (A.bracket + t • ω) x x = 0) ∧ ∀ x y z : M,
    HomAlgebra.homJacobian (A.bracket + t • ω) A.twist (A.twist x) (A.twist y)
        ((A.bracket + t • ω) x z) =
      (A.bracket + t • ω) (HomAlgebra.homJacobian (A.bracket + t • ω) A.twist x y z)
        (A.twist (A.twist x))
@[simp, grind =] theorem isHomMalcevInfDeformation_iff {A : _root_.HomBracketAlgebra R M}
    {ω : M →ₗ[R] M →ₗ[R] M} : IsHomMalcevInfDeformation A ω ↔
      ∀ t : R, (∀ x : M, (A.bracket + t • ω) x x = 0) ∧ ∀ x y z : M,
        HomAlgebra.homJacobian (A.bracket + t • ω) A.twist (A.twist x) (A.twist y)
            ((A.bracket + t • ω) x z) =
          (A.bracket + t • ω) (HomAlgebra.homJacobian (A.bracket + t • ω) A.twist x y z)
            (A.twist (A.twist x)) := Iff.rfl

/-- Two one-parameter deformations `T + t • 𝓣₁` and `T + t • 𝓣₂` are *equivalent*. -/
def AreEquivalentDeformations (A : _root_.HomBracketAlgebra R M) (ϱ : M →ₗ[R] Module.End R V)
    (β : Module.End R V) (T 𝓣₁ 𝓣₂ : V →ₗ[R] M) : Prop :=
  ∃ x : M, A.twist x = x ∧ ∀ t : R,
    ∃ hEnd : ∀ u v : M,
        ((LinearMap.id : Module.End R M) + t • adjoint A x) (A.bracket u v) =
          A.bracket (((LinearMap.id : Module.End R M) + t • adjoint A x) u)
            (((LinearMap.id : Module.End R M) + t • adjoint A x) v),
      ∃ hHom : ∀ u : M, ((LinearMap.id : Module.End R M) + t • adjoint A x) (A.twist u) =
          A.twist (((LinearMap.id : Module.End R M) + t • adjoint A x) u),
        IsKupershmidtMorphism A ϱ β (T + t • 𝓣₂) (T + t • 𝓣₁)
          ⟨⟨(LinearMap.id : Module.End R M) + t • adjoint A x, hHom⟩, hEnd⟩
          ((LinearMap.id : Module.End R V) + t • ϱ x)
@[simp, grind =] theorem areEquivalentDeformations_iff {A : _root_.HomBracketAlgebra R M}
    {ϱ : M →ₗ[R] Module.End R V} {β : Module.End R V} {T 𝓣₁ 𝓣₂ : V →ₗ[R] M} :
    AreEquivalentDeformations A ϱ β T 𝓣₁ 𝓣₂ ↔ ∃ x : M, A.twist x = x ∧ ∀ t : R,
      ∃ hEnd : ∀ u v : M,
          ((LinearMap.id : Module.End R M) + t • adjoint A x) (A.bracket u v) =
            A.bracket (((LinearMap.id : Module.End R M) + t • adjoint A x) u)
              (((LinearMap.id : Module.End R M) + t • adjoint A x) v),
        ∃ hHom : ∀ u : M, ((LinearMap.id : Module.End R M) + t • adjoint A x) (A.twist u) =
            A.twist (((LinearMap.id : Module.End R M) + t • adjoint A x) u),
          IsKupershmidtMorphism A ϱ β (T + t • 𝓣₂) (T + t • 𝓣₁)
            ⟨⟨(LinearMap.id : Module.End R M) + t • adjoint A x, hHom⟩, hEnd⟩
            ((LinearMap.id : Module.End R V) + t • ϱ x) := Iff.rfl

/-- A one-parameter deformation `T + t • 𝓣` is *trivial* if `T_0 = T` and `T + t • 𝓣` are
equivalent via a morphism from `T + t • 𝓣` to `T`. -/
def IsTrivialDeformation (A : _root_.HomBracketAlgebra R M) (ϱ : M →ₗ[R] Module.End R V)
    (β : Module.End R V) (T 𝓣 : V →ₗ[R] M) : Prop := AreEquivalentDeformations A ϱ β T 0 𝓣
@[simp, grind =] theorem isTrivialDeformation_iff {A : _root_.HomBracketAlgebra R M}
    {ϱ : M →ₗ[R] Module.End R V} {β : Module.End R V} {T 𝓣 : V →ₗ[R] M} :
    IsTrivialDeformation A ϱ β T 𝓣 ↔ AreEquivalentDeformations A ϱ β T 0 𝓣 := Iff.rfl

/-- Verbatim *Nijenhuis element* `x : M` associated to `T` on `(A, ϱ)`. -/
def IsNijenhuisElement (A : _root_.HomBracketAlgebra R M) (ϱ : M →ₗ[R] Module.End R V)
    (T : V →ₗ[R] M) (x : M) : Prop :=
  A.twist x = x ∧ (∀ y z : M, A.bracket (A.bracket x y) (A.bracket x z) = 0) ∧
    (∀ y : M, ϱ (A.bracket x y) ∘ₗ ϱ x = 0) ∧
    ∀ a : V, A.bracket x (A.bracket (T a) x + T (ϱ x a)) = 0
@[simp, grind =] theorem isNijenhuisElement_iff {A : _root_.HomBracketAlgebra R M}
    {ϱ : M →ₗ[R] Module.End R V} {T : V →ₗ[R] M} {x : M} :
    IsNijenhuisElement A ϱ T x ↔ A.twist x = x ∧
      (∀ y z : M, A.bracket (A.bracket x y) (A.bracket x z) = 0) ∧
      (∀ y : M, ϱ (A.bracket x y) ∘ₗ ϱ x = 0) ∧
      ∀ a : V, A.bracket x (A.bracket (T a) x + T (ϱ x a)) = 0 := Iff.rfl

/-- The set `Nij(T)` of Nijenhuis elements associated to `T`. -/
def nijenhuisSet (A : _root_.HomBracketAlgebra R M) (ϱ : M →ₗ[R] Module.End R V)
    (T : V →ₗ[R] M) : Set M := {x : M | IsNijenhuisElement A ϱ T x}
@[simp, grind =] theorem mem_nijenhuisSet_iff {A : _root_.HomBracketAlgebra R M}
    {ϱ : M →ₗ[R] Module.End R V} {T : V →ₗ[R] M} {x : M} :
    x ∈ nijenhuisSet A ϱ T ↔ IsNijenhuisElement A ϱ T x := Iff.rfl

/-- *Strong Nijenhuis element* `x : M` combining `IsNijenhuisElement` with `α`-intertwining and
derivation compatibility of `ad_x` and `ϱ(x)`. -/
def IsStrongNijenhuisElement (A : _root_.HomBracketAlgebra R M) (ϱ : M →ₗ[R] Module.End R V)
    (T : V →ₗ[R] M) (x : M) : Prop :=
  IsNijenhuisElement A ϱ T x ∧ (∀ y : M, A.twist (A.bracket x y) = A.bracket x (A.twist y)) ∧
    (∀ y z : M, A.bracket x (A.bracket y z) =
      A.bracket (A.bracket x y) z + A.bracket y (A.bracket x z)) ∧
    ∀ (y : M) (a : V), ϱ (A.bracket x y) a = ϱ x (ϱ y a) - ϱ y (ϱ x a)
@[simp, grind =] theorem isStrongNijenhuisElement_iff {A : _root_.HomBracketAlgebra R M}
    {ϱ : M →ₗ[R] Module.End R V} {T : V →ₗ[R] M} {x : M} :
    IsStrongNijenhuisElement A ϱ T x ↔ IsNijenhuisElement A ϱ T x ∧
      (∀ y : M, A.twist (A.bracket x y) = A.bracket x (A.twist y)) ∧
      (∀ y z : M, A.bracket x (A.bracket y z) =
        A.bracket (A.bracket x y) z + A.bracket y (A.bracket x z)) ∧
      ∀ (y : M) (a : V), ϱ (A.bracket x y) a = ϱ x (ϱ y a) - ϱ y (ϱ x a) := Iff.rfl

end HomMalcev

/-! ### 4. Hom-pre-Malcev algebras, bimodules, and operators (`HomPreMalcev`) -/

namespace HomPreMalcev

section Defects
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Four-variable Hom-pre-Malcev defect `[α y, α z] · α(x · t) + [[x, y], α z] · α² t +
α² y · ([x, z] · α t) - α² x · (α y · (z · t)) + α² z · (α x · (y · t))`. -/
def hpmDefect (H : HomAlgebra R A) (x y z t : A) : A :=
  H.mul (H.commutator (H.twist y) (H.twist z)) (H.twist (H.mul x t)) +
    H.mul (H.commutator (H.commutator x y) (H.twist z)) (H.twist (H.twist t)) +
    H.mul (H.twist (H.twist y)) (H.mul (H.commutator x z) (H.twist t)) -
    H.mul (H.twist (H.twist x)) (H.mul (H.twist y) (H.mul z t)) +
    H.mul (H.twist (H.twist z)) (H.mul (H.twist x) (H.mul y t))
/-- Definitional unfolding of `HomPreMalcev.hpmDefect`. -/
theorem hpmDefect_def (H : HomAlgebra R A) :
    hpmDefect H = fun x y z t ↦ H.mul (H.commutator (H.twist y) (H.twist z)) (H.twist (H.mul x t)) +
      H.mul (H.commutator (H.commutator x y) (H.twist z)) (H.twist (H.twist t)) +
      H.mul (H.twist (H.twist y)) (H.mul (H.commutator x z) (H.twist t)) -
      H.mul (H.twist (H.twist x)) (H.mul (H.twist y) (H.mul z t)) +
      H.mul (H.twist (H.twist z)) (H.mul (H.twist x) (H.mul y t)) := rfl
/-- Evaluation formula for `HomPreMalcev.hpmDefect`. -/
@[grind =] theorem hpmDefect_apply (H : HomAlgebra R A) (x y z t : A) :
    hpmDefect H x y z t = H.mul (H.commutator (H.twist y) (H.twist z)) (H.twist (H.mul x t)) +
      H.mul (H.commutator (H.commutator x y) (H.twist z)) (H.twist (H.twist t)) +
      H.mul (H.twist (H.twist y)) (H.mul (H.commutator x z) (H.twist t)) -
      H.mul (H.twist (H.twist x)) (H.mul (H.twist y) (H.mul z t)) +
      H.mul (H.twist (H.twist z)) (H.mul (H.twist x) (H.mul y t)) := rfl

/-- Ten-term expanded Hom-pre-Malcev polynomial `HPM(x, y, z, t)`. -/
def hpmExpanded (H : HomAlgebra R A) (x y z t : A) : A :=
  H.mul (H.twist (H.mul y z)) (H.twist (H.mul x t)) -
    H.mul (H.twist (H.mul z y)) (H.twist (H.mul x t)) +
    H.mul (H.mul (H.mul x y) (H.twist z)) (H.twist (H.twist t)) -
    H.mul (H.mul (H.mul y x) (H.twist z)) (H.twist (H.twist t)) -
    H.mul (H.mul (H.twist z) (H.mul x y)) (H.twist (H.twist t)) +
    H.mul (H.mul (H.twist z) (H.mul y x)) (H.twist (H.twist t)) +
    H.mul (H.twist (H.twist y)) (H.mul (H.mul x z) (H.twist t)) -
    H.mul (H.twist (H.twist y)) (H.mul (H.mul z x) (H.twist t)) -
    H.mul (H.twist (H.twist x)) (H.mul (H.twist y) (H.mul z t)) +
    H.mul (H.twist (H.twist z)) (H.mul (H.twist x) (H.mul y t))
/-- Definitional unfolding of `HomPreMalcev.hpmExpanded`. -/
theorem hpmExpanded_def (H : HomAlgebra R A) :
    hpmExpanded H = fun x y z t ↦
      H.mul (H.twist (H.mul y z)) (H.twist (H.mul x t)) -
        H.mul (H.twist (H.mul z y)) (H.twist (H.mul x t)) +
        H.mul (H.mul (H.mul x y) (H.twist z)) (H.twist (H.twist t)) -
        H.mul (H.mul (H.mul y x) (H.twist z)) (H.twist (H.twist t)) -
        H.mul (H.mul (H.twist z) (H.mul x y)) (H.twist (H.twist t)) +
        H.mul (H.mul (H.twist z) (H.mul y x)) (H.twist (H.twist t)) +
        H.mul (H.twist (H.twist y)) (H.mul (H.mul x z) (H.twist t)) -
        H.mul (H.twist (H.twist y)) (H.mul (H.mul z x) (H.twist t)) -
        H.mul (H.twist (H.twist x)) (H.mul (H.twist y) (H.mul z t)) +
        H.mul (H.twist (H.twist z)) (H.mul (H.twist x) (H.mul y t)) := rfl
@[simp, grind =] theorem hpmExpanded_apply (H : HomAlgebra R A) (x y z t : A) :
    hpmExpanded H x y z t =
      H.mul (H.twist (H.mul y z)) (H.twist (H.mul x t)) -
        H.mul (H.twist (H.mul z y)) (H.twist (H.mul x t)) +
        H.mul (H.mul (H.mul x y) (H.twist z)) (H.twist (H.twist t)) -
        H.mul (H.mul (H.mul y x) (H.twist z)) (H.twist (H.twist t)) -
        H.mul (H.mul (H.twist z) (H.mul x y)) (H.twist (H.twist t)) +
        H.mul (H.mul (H.twist z) (H.mul y x)) (H.twist (H.twist t)) +
        H.mul (H.twist (H.twist y)) (H.mul (H.mul x z) (H.twist t)) -
        H.mul (H.twist (H.twist y)) (H.mul (H.mul z x) (H.twist t)) -
        H.mul (H.twist (H.twist x)) (H.mul (H.twist y) (H.mul z t)) +
        H.mul (H.twist (H.twist z)) (H.mul (H.twist x) (H.mul y t)) := rfl
/-- For a multiplicative Hom-algebra, `hpmDefect` coincides with `hpmExpanded`. -/
theorem hpmDefect_eq_hpmExpanded {H : HomAlgebra R A} (h : H.IsMultiplicative) (x y z t : A) :
    hpmDefect H x y z t = hpmExpanded H x y z t := by
  simp only [hpmDefect_apply, hpmExpanded_apply, HomAlgebra.commutator_apply, map_sub,
    LinearMap.sub_apply, h y z, h z y]; abel

/-- Three-variable Hom-pre-Lie defect `HPL(x, y, z) = as_α(x, y, z) - as_α(y, x, z)`. -/
def hplDefect (H : HomAlgebra R A) (x y z : A) : A :=
  H.homAssociator x y z - H.homAssociator y x z
/-- Definitional unfolding of `HomPreMalcev.hplDefect`. -/
theorem hplDefect_def (H : HomAlgebra R A) :
    hplDefect H = fun x y z ↦ H.homAssociator x y z - H.homAssociator y x z := rfl
/-- Evaluation formula for `HomPreMalcev.hplDefect`. -/
@[grind =] theorem hplDefect_apply (H : HomAlgebra R A) (x y z : A) :
    hplDefect H x y z = H.homAssociator x y z - H.homAssociator y x z := rfl
end Defects

/-- A *Hom-pre-Malcev algebra* over `R` is a Hom-algebra `(A, ·, α)` with `hpmDefect = 0`. -/
@[ext] structure HomPreMalcevAlgebra (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A]
    extends HomAlgebra R A where
  /-- Defining Hom-pre-Malcev identity `hpmDefect = 0`. -/
  hom_pre_malcev : ∀ x y z t : A, hpmDefect toHomAlgebra x y z t = 0

/-- Classical *pre-Malcev algebra* over `R` satisfying Madariaga's four-variable identity. -/
@[ext] structure PreMalcevAlgebra (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] where
  /-- The `R`-bilinear pre-Malcev multiplication. -/
  mul : A →ₗ[R] A →ₗ[R] A
  /-- Defining pre-Malcev identity. -/
  pre_malcev : ∀ x y z t : A, mul (mul y z - mul z y) (mul x t) +
    mul (mul (mul x y - mul y x) z - mul z (mul x y - mul y x)) t +
    mul y (mul (mul x z - mul z x) t) - mul x (mul y (mul z t)) + mul z (mul x (mul y t)) = 0

/-- A *Hom-pre-Lie algebra* over `R` is a Hom-algebra with `hplDefect = 0`. -/
@[ext] structure HomPreLieAlgebra (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A]
    extends HomAlgebra R A where
  /-- Defining Hom-pre-Lie identity `hplDefect = 0`. -/
  hom_pre_lie : ∀ x y z : A, hplDefect toHomAlgebra x y z = 0

variable {R M N P V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] [AddCommGroup V] [Module R V]

namespace HomPreMalcevAlgebra
@[simp, grind =] theorem hpmDefect_eq_zero (A : HomPreMalcevAlgebra R M) (x y z t : M) :
    hpmDefect A.toHomAlgebra x y z t = 0 := A.hom_pre_malcev x y z t
/-- Multiplicativity (`α(x · y) = α(x) · α(y)`) of a Hom-pre-Malcev algebra. -/
def IsMultiplicative (A : HomPreMalcevAlgebra R M) : Prop := A.toHomAlgebra.IsMultiplicative
@[simp, grind =] theorem isMultiplicative_iff {A : HomPreMalcevAlgebra R M} :
    A.IsMultiplicative ↔ ∀ x y : M, A.twist (A.mul x y) = A.mul (A.twist x) (A.twist y) := Iff.rfl
/-- Regularity (`Function.Bijective A.twist`) of a Hom-pre-Malcev algebra. -/
def IsRegular (A : HomPreMalcevAlgebra R M) : Prop := A.toHomAlgebra.IsRegular
@[simp, grind =] theorem isRegular_iff {A : HomPreMalcevAlgebra R M} :
    A.IsRegular ↔ Function.Bijective A.twist := Iff.rfl
/-- Involutivity (`∀ x, A.twist (A.twist x) = x`) of a Hom-pre-Malcev algebra. -/
def IsInvolutive (A : HomPreMalcevAlgebra R M) : Prop := A.toHomAlgebra.IsInvolutive
@[simp, grind =] theorem isInvolutive_iff {A : HomPreMalcevAlgebra R M} :
    A.IsInvolutive ↔ ∀ x : M, A.twist (A.twist x) = x := Iff.rfl
/-- When `A.twist = LinearMap.id`, a `HomPreMalcevAlgebra` reduces to a `PreMalcevAlgebra`. -/
def toPreMalcevAlgebraOfTwistEqId (A : HomPreMalcevAlgebra R M) (h : A.twist = LinearMap.id) :
    PreMalcevAlgebra R M where
  mul := A.mul
  pre_malcev x y z t := by
    have hm := A.hom_pre_malcev x y z t; rw [hpmDefect_apply, h] at hm
    simpa only [HomAlgebra.commutator_apply, LinearMap.id_coe, id_eq] using hm
@[simp, grind =] theorem toPreMalcevAlgebraOfTwistEqId_mul (A : HomPreMalcevAlgebra R M)
    (h : A.twist = LinearMap.id) : (A.toPreMalcevAlgebraOfTwistEqId h).mul = A.mul := rfl
end HomPreMalcevAlgebra

namespace PreMalcevAlgebra
/-- Every `PreMalcevAlgebra` embeds as a `HomPreMalcevAlgebra` with `twist = LinearMap.id`. -/
def toHomPreMalcevAlgebra (A : PreMalcevAlgebra R M) : HomPreMalcevAlgebra R M :=
  { mul := A.mul, twist := LinearMap.id, hom_pre_malcev := A.pre_malcev }
@[simp, grind =] theorem toHomPreMalcevAlgebra_mul (A : PreMalcevAlgebra R M) :
    A.toHomPreMalcevAlgebra.mul = A.mul := rfl
@[simp, grind =] theorem toHomPreMalcevAlgebra_twist (A : PreMalcevAlgebra R M) :
    A.toHomPreMalcevAlgebra.twist = LinearMap.id := rfl
end PreMalcevAlgebra

namespace HomPreLieAlgebra
@[simp, grind =] theorem hplDefect_eq_zero (A : HomPreLieAlgebra R M) (x y z : M) :
    hplDefect A.toHomAlgebra x y z = 0 := A.hom_pre_lie x y z
/-- Multiplicativity (`α(x • y) = α(x) • α(y)`) of a Hom-pre-Lie algebra. -/
def IsMultiplicative (A : HomPreLieAlgebra R M) : Prop := A.toHomAlgebra.IsMultiplicative
@[simp, grind =] theorem isMultiplicative_iff {A : HomPreLieAlgebra R M} :
    A.IsMultiplicative ↔ ∀ x y : M, A.twist (A.mul x y) = A.mul (A.twist x) (A.twist y) := Iff.rfl
end HomPreLieAlgebra

/-- Weak morphism predicate `B.mul (f x) (f y) = f (A.mul x y)` for Hom-pre-Malcev algebras. -/
def IsWeakHom (A : HomPreMalcevAlgebra R M) (B : HomPreMalcevAlgebra R N) (f : M →ₗ[R] N) : Prop :=
  ∀ x y : M, B.mul (f x) (f y) = f (A.mul x y)
@[simp, grind =] theorem isWeakHom_iff {A : HomPreMalcevAlgebra R M} {B : HomPreMalcevAlgebra R N}
    {f : M →ₗ[R] N} : IsWeakHom A B f ↔ ∀ x y : M, B.mul (f x) (f y) = f (A.mul x y) := Iff.rfl

/-- An `R`-linear morphism of Hom-pre-Malcev algebras extending `_root_.HomModuleHom` and
preserving products. -/
@[ext] structure HomPreMalcevHom (A : HomPreMalcevAlgebra R M) (B : HomPreMalcevAlgebra R N)
    extends _root_.HomModuleHom A.toHomModule B.toHomModule where
  /-- Product preservation `B.mul (f x) (f y) = f (A.mul x y)`. -/
  map_mul' : ∀ x y : M, B.mul (toLinearMap x) (toLinearMap y) = toLinearMap (A.mul x y)

namespace HomPreMalcevHom
variable {A : HomPreMalcevAlgebra R M} {B : HomPreMalcevAlgebra R N} {C : HomPreMalcevAlgebra R P}
/-- `FunLike` instance on `HomPreMalcevHom`. -/
instance instFunLike : FunLike (HomPreMalcevHom A B) M N where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g; congr
    exact _root_.HomModuleHom.ext (LinearMap.ext fun x ↦ congrFun h x)
/-- `LinearMapClass` instance on `HomPreMalcevHom`. -/
instance instLinearMapClass : LinearMapClass (HomPreMalcevHom A B) R M N where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul
@[simp, grind =] theorem coe_toHomModuleHom (f : HomPreMalcevHom A B) (x : M) :
    f.toHomModuleHom x = f x := rfl
@[simp] theorem toLinearMap_apply (f : HomPreMalcevHom A B) (x : M) : f.toLinearMap x = f x := rfl
@[simp, grind =] theorem map_mul (f : HomPreMalcevHom A B) (x y : M) :
    f (A.mul x y) = B.mul (f x) (f y) := (f.map_mul' x y).symm
@[simp, grind =] theorem map_twist (f : HomPreMalcevHom A B) (x : M) :
    f (A.twist x) = B.twist (f x) := f.map_twist' x
@[simp] protected theorem map_add (f : HomPreMalcevHom A B) (x y : M) : f (x + y) = f x + f y :=
  map_add f.toLinearMap x y
@[simp] protected theorem map_zero (f : HomPreMalcevHom A B) : f 0 = 0 := map_zero f.toLinearMap
@[simp] protected theorem map_neg (f : HomPreMalcevHom A B) (x : M) : f (-x) = -f x :=
  map_neg f.toLinearMap x
@[simp] protected theorem map_sub (f : HomPreMalcevHom A B) (x y : M) : f (x - y) = f x - f y :=
  map_sub f.toLinearMap x y
/-- Scalar-multiplication compatibility of a `HomPreMalcevHom`. -/
@[grind =] protected theorem map_smul (f : HomPreMalcevHom A B) (r : R) (x : M) :
    f (r • x) = r • f x := map_smul f.toLinearMap r x
/-- Every `HomPreMalcevHom` is a weak morphism. -/
theorem isWeakHom (f : HomPreMalcevHom A B) : IsWeakHom A B f.toLinearMap := f.map_mul'
/-- Identity morphism of a Hom-pre-Malcev algebra. -/
def id (A : HomPreMalcevAlgebra R M) : HomPreMalcevHom A A where
  toHomModuleHom := _root_.HomModuleHom.id A.toHomModule
  map_mul' _ _ := rfl
@[simp, grind =] theorem id_apply (A : HomPreMalcevAlgebra R M) (x : M) :
    HomPreMalcevHom.id A x = x := rfl
@[simp] theorem toLinearMap_id (A : HomPreMalcevAlgebra R M) :
    (HomPreMalcevHom.id A).toLinearMap = LinearMap.id := rfl
/-- Composition of Hom-pre-Malcev algebra morphisms. -/
def comp (g : HomPreMalcevHom B C) (f : HomPreMalcevHom A B) : HomPreMalcevHom A C where
  toHomModuleHom := g.toHomModuleHom.comp f.toHomModuleHom
  map_mul' x y := by
    change C.mul (g (f x)) (g (f y)) = g (f (A.mul x y))
    rw [f.map_mul, g.map_mul]
@[simp, grind =] theorem comp_apply (g : HomPreMalcevHom B C) (f : HomPreMalcevHom A B) (x : M) :
    g.comp f x = g (f x) := rfl
@[simp] theorem toLinearMap_comp (g : HomPreMalcevHom B C) (f : HomPreMalcevHom A B) :
    (g.comp f).toLinearMap = g.toLinearMap ∘ₗ f.toLinearMap := rfl
end HomPreMalcevHom

/-- An `R`-submodule of `M` closed under `A.mul` and `A.twist`. -/
structure HomPreMalcevSubalgebra (A : HomPreMalcevAlgebra R M) extends Submodule R M where
  /-- Closure under `A.mul`. -/
  mul_mem' : ∀ {x y : M}, x ∈ carrier → y ∈ carrier → A.mul x y ∈ carrier
  /-- Closure under `A.twist`. -/
  twist_mem' : ∀ {x : M}, x ∈ carrier → A.twist x ∈ carrier

namespace HomPreMalcevSubalgebra
variable {A : HomPreMalcevAlgebra R M}
/-- `SetLike` instance on `HomPreMalcevSubalgebra`. -/
instance instSetLike : SetLike (HomPreMalcevSubalgebra A) M where
  coe S := S.carrier
  coe_injective S₁ S₂ h := by cases S₁; cases S₂; congr; exact SetLike.coe_injective h
@[ext] theorem ext {S₁ S₂ : HomPreMalcevSubalgebra A} (h : ∀ x, x ∈ S₁ ↔ x ∈ S₂) : S₁ = S₂ :=
  SetLike.ext h
/-- Closure of a Hom-pre-Malcev subalgebra under `A.mul`. -/
theorem mul_mem (S : HomPreMalcevSubalgebra A) {x y : M} (hx : x ∈ S) (hy : y ∈ S) :
    A.mul x y ∈ S := S.mul_mem' hx hy
/-- Closure of a Hom-pre-Malcev subalgebra under `A.twist`. -/
theorem twist_mem (S : HomPreMalcevSubalgebra A) {x : M} (hx : x ∈ S) :
    A.twist x ∈ S := S.twist_mem' hx
/-- Restricted `HomPreMalcevAlgebra` structure on a `HomPreMalcevSubalgebra`. -/
def toHomPreMalcevAlgebra (S : HomPreMalcevSubalgebra A) : HomPreMalcevAlgebra R S.toSubmodule where
  mul := { toFun x := { toFun y := ⟨A.mul x.1 y.1, S.mul_mem x.2 y.2⟩,
                        map_add' y z := Subtype.ext (map_add (A.mul x.1) y.1 z.1),
                        map_smul' r y := Subtype.ext (map_smul (A.mul x.1) r y.1) },
           map_add' x y := LinearMap.ext fun z ↦ Subtype.ext (by simp),
           map_smul' r x := LinearMap.ext fun z ↦ Subtype.ext (by simp) }
  twist := { toFun x := ⟨A.twist x.1, S.twist_mem x.2⟩,
             map_add' x y := Subtype.ext (map_add A.twist x.1 y.1),
             map_smul' r x := Subtype.ext (map_smul A.twist r x.1) }
  hom_pre_malcev x y z t := Subtype.ext (A.hom_pre_malcev x.1 y.1 z.1 t.1)
@[simp, grind =] theorem toHomPreMalcevAlgebra_mul_coe (S : HomPreMalcevSubalgebra A)
    (x y : S.toSubmodule) : ((S.toHomPreMalcevAlgebra.mul x y : S.toSubmodule) : M) =
      A.mul x.1 y.1 := rfl
@[simp, grind =] theorem toHomPreMalcevAlgebra_twist_coe (S : HomPreMalcevSubalgebra A)
    (x : S.toSubmodule) : ((S.toHomPreMalcevAlgebra.twist x : S.toSubmodule) : M) = A.twist x.1 :=
  rfl
end HomPreMalcevSubalgebra

/-- Kupershmidt-induced bilinear product `a · b = ϱ(T a) b` on `V`. -/
def kupershmidtMul (ϱ : M →ₗ[R] Module.End R V) (T : V →ₗ[R] M) : V →ₗ[R] V →ₗ[R] V := ϱ.comp T
/-- Definitional unfolding of `HomPreMalcev.kupershmidtMul`. -/
theorem kupershmidtMul_def (ϱ : M →ₗ[R] Module.End R V) (T : V →ₗ[R] M) :
    kupershmidtMul ϱ T = ϱ.comp T := rfl
@[simp, grind =] theorem kupershmidtMul_apply (ϱ : M →ₗ[R] Module.End R V) (T : V →ₗ[R] M)
    (a b : V) : kupershmidtMul ϱ T a b = ϱ (T a) b := rfl

/-- Verbatim printed bimodule predicate of `A` (with printed `l (A.twist (A.commutator y z))`). -/
def IsPrintedBimodule (A : HomPreMalcevAlgebra R M)
    (l r : M →ₗ[R] Module.End R V) (β : Module.End R V) : Prop :=
  (∀ x : M, β ∘ₗ l x = l (A.twist x) ∘ₗ β) ∧ (∀ x : M, β ∘ₗ r x = r (A.twist x) ∘ₗ β) ∧
    (∀ x y z : M, r (A.twist (A.twist x)) ∘ₗ (l - r) (A.twist y) ∘ₗ (l - r) z -
      r (A.mul (A.twist z) (A.mul y x)) ∘ₗ (β ∘ₗ β) +
      l (A.twist (A.twist y)) ∘ₗ r (A.mul z x) ∘ₗ β +
      l (A.twist (A.commutator y z)) ∘ₗ r (A.twist x) ∘ₗ β -
      l (A.twist (A.twist z)) ∘ₗ r (A.twist x) ∘ₗ (l - r) y = 0) ∧
    (∀ x y z : M, l (A.twist (A.twist y)) ∘ₗ l (A.twist z) ∘ₗ r x -
      r (A.twist (A.twist x)) ∘ₗ (l - r) (A.twist y) ∘ₗ (l - r) z -
      l (A.twist (A.twist z)) ∘ₗ r (A.mul y x) ∘ₗ β -
      r (A.twist (A.mul z x)) ∘ₗ (l - r) (A.twist y) ∘ₗ β +
      r (A.mul (A.commutator z y) (A.twist x)) ∘ₗ (β ∘ₗ β) = 0) ∧
    (∀ x y z : M, r (A.mul (A.twist y) (A.mul z x)) ∘ₗ (β ∘ₗ β) +
      r (A.twist (A.twist x)) ∘ₗ (l - r) (A.commutator y z) ∘ₗ β -
      l (A.twist (A.twist y)) ∘ₗ l (A.twist z) ∘ₗ r x +
      r (A.twist (A.mul y x)) ∘ₗ (l - r) (A.twist z) ∘ₗ β +
      l (A.twist (A.twist z)) ∘ₗ r (A.twist x) ∘ₗ (l - r) y = 0) ∧
    ∀ x y z : M, l (A.commutator (A.commutator x y) (A.twist z)) ∘ₗ (β ∘ₗ β) -
      l (A.twist (A.twist x)) ∘ₗ l (A.twist y) ∘ₗ l z +
      l (A.twist (A.twist z)) ∘ₗ l (A.twist x) ∘ₗ l y +
      l (A.twist (A.commutator y z)) ∘ₗ l (A.twist x) ∘ₗ β +
      l (A.twist (A.twist y)) ∘ₗ l (A.commutator x z) ∘ₗ β = 0
@[simp, grind =] theorem isPrintedBimodule_iff {A : HomPreMalcevAlgebra R M}
    {l r : M →ₗ[R] Module.End R V} {β : Module.End R V} :
    IsPrintedBimodule A l r β ↔
      (∀ x : M, β ∘ₗ l x = l (A.twist x) ∘ₗ β) ∧ (∀ x : M, β ∘ₗ r x = r (A.twist x) ∘ₗ β) ∧
        (∀ x y z : M, r (A.twist (A.twist x)) ∘ₗ (l - r) (A.twist y) ∘ₗ (l - r) z -
          r (A.mul (A.twist z) (A.mul y x)) ∘ₗ (β ∘ₗ β) +
          l (A.twist (A.twist y)) ∘ₗ r (A.mul z x) ∘ₗ β +
          l (A.twist (A.commutator y z)) ∘ₗ r (A.twist x) ∘ₗ β -
          l (A.twist (A.twist z)) ∘ₗ r (A.twist x) ∘ₗ (l - r) y = 0) ∧
        (∀ x y z : M, l (A.twist (A.twist y)) ∘ₗ l (A.twist z) ∘ₗ r x -
          r (A.twist (A.twist x)) ∘ₗ (l - r) (A.twist y) ∘ₗ (l - r) z -
          l (A.twist (A.twist z)) ∘ₗ r (A.mul y x) ∘ₗ β -
          r (A.twist (A.mul z x)) ∘ₗ (l - r) (A.twist y) ∘ₗ β +
          r (A.mul (A.commutator z y) (A.twist x)) ∘ₗ (β ∘ₗ β) = 0) ∧
        (∀ x y z : M, r (A.mul (A.twist y) (A.mul z x)) ∘ₗ (β ∘ₗ β) +
          r (A.twist (A.twist x)) ∘ₗ (l - r) (A.commutator y z) ∘ₗ β -
          l (A.twist (A.twist y)) ∘ₗ l (A.twist z) ∘ₗ r x +
          r (A.twist (A.mul y x)) ∘ₗ (l - r) (A.twist z) ∘ₗ β +
          l (A.twist (A.twist z)) ∘ₗ r (A.twist x) ∘ₗ (l - r) y = 0) ∧
        ∀ x y z : M, l (A.commutator (A.commutator x y) (A.twist z)) ∘ₗ (β ∘ₗ β) -
          l (A.twist (A.twist x)) ∘ₗ l (A.twist y) ∘ₗ l z +
          l (A.twist (A.twist z)) ∘ₗ l (A.twist x) ∘ₗ l y +
          l (A.twist (A.commutator y z)) ∘ₗ l (A.twist x) ∘ₗ β +
          l (A.twist (A.twist y)) ∘ₗ l (A.commutator x z) ∘ₗ β = 0 := Iff.rfl

/-- Semidirect-compatible *bimodule* predicate of `A` (with `l (A.twist (A.commutator z y))`). -/
def IsBimodule (A : HomPreMalcevAlgebra R M)
    (l r : M →ₗ[R] Module.End R V) (β : Module.End R V) : Prop :=
  (∀ x : M, β ∘ₗ l x = l (A.twist x) ∘ₗ β) ∧ (∀ x : M, β ∘ₗ r x = r (A.twist x) ∘ₗ β) ∧
    (∀ x y z : M, r (A.twist (A.twist x)) ∘ₗ (l - r) (A.twist y) ∘ₗ (l - r) z -
      r (A.mul (A.twist z) (A.mul y x)) ∘ₗ (β ∘ₗ β) +
      l (A.twist (A.twist y)) ∘ₗ r (A.mul z x) ∘ₗ β +
      l (A.twist (A.commutator z y)) ∘ₗ r (A.twist x) ∘ₗ β -
      l (A.twist (A.twist z)) ∘ₗ r (A.twist x) ∘ₗ (l - r) y = 0) ∧
    (∀ x y z : M, l (A.twist (A.twist y)) ∘ₗ l (A.twist z) ∘ₗ r x -
      r (A.twist (A.twist x)) ∘ₗ (l - r) (A.twist y) ∘ₗ (l - r) z -
      l (A.twist (A.twist z)) ∘ₗ r (A.mul y x) ∘ₗ β -
      r (A.twist (A.mul z x)) ∘ₗ (l - r) (A.twist y) ∘ₗ β +
      r (A.mul (A.commutator z y) (A.twist x)) ∘ₗ (β ∘ₗ β) = 0) ∧
    (∀ x y z : M, r (A.mul (A.twist y) (A.mul z x)) ∘ₗ (β ∘ₗ β) +
      r (A.twist (A.twist x)) ∘ₗ (l - r) (A.commutator y z) ∘ₗ β -
      l (A.twist (A.twist y)) ∘ₗ l (A.twist z) ∘ₗ r x +
      r (A.twist (A.mul y x)) ∘ₗ (l - r) (A.twist z) ∘ₗ β +
      l (A.twist (A.twist z)) ∘ₗ r (A.twist x) ∘ₗ (l - r) y = 0) ∧
    ∀ x y z : M, l (A.commutator (A.commutator x y) (A.twist z)) ∘ₗ (β ∘ₗ β) -
      l (A.twist (A.twist x)) ∘ₗ l (A.twist y) ∘ₗ l z +
      l (A.twist (A.twist z)) ∘ₗ l (A.twist x) ∘ₗ l y +
      l (A.twist (A.commutator y z)) ∘ₗ l (A.twist x) ∘ₗ β +
      l (A.twist (A.twist y)) ∘ₗ l (A.commutator x z) ∘ₗ β = 0
@[simp, grind =] theorem isBimodule_iff {A : HomPreMalcevAlgebra R M}
    {l r : M →ₗ[R] Module.End R V} {β : Module.End R V} :
    IsBimodule A l r β ↔
      (∀ x : M, β ∘ₗ l x = l (A.twist x) ∘ₗ β) ∧ (∀ x : M, β ∘ₗ r x = r (A.twist x) ∘ₗ β) ∧
        (∀ x y z : M, r (A.twist (A.twist x)) ∘ₗ (l - r) (A.twist y) ∘ₗ (l - r) z -
          r (A.mul (A.twist z) (A.mul y x)) ∘ₗ (β ∘ₗ β) +
          l (A.twist (A.twist y)) ∘ₗ r (A.mul z x) ∘ₗ β +
          l (A.twist (A.commutator z y)) ∘ₗ r (A.twist x) ∘ₗ β -
          l (A.twist (A.twist z)) ∘ₗ r (A.twist x) ∘ₗ (l - r) y = 0) ∧
        (∀ x y z : M, l (A.twist (A.twist y)) ∘ₗ l (A.twist z) ∘ₗ r x -
          r (A.twist (A.twist x)) ∘ₗ (l - r) (A.twist y) ∘ₗ (l - r) z -
          l (A.twist (A.twist z)) ∘ₗ r (A.mul y x) ∘ₗ β -
          r (A.twist (A.mul z x)) ∘ₗ (l - r) (A.twist y) ∘ₗ β +
          r (A.mul (A.commutator z y) (A.twist x)) ∘ₗ (β ∘ₗ β) = 0) ∧
        (∀ x y z : M, r (A.mul (A.twist y) (A.mul z x)) ∘ₗ (β ∘ₗ β) +
          r (A.twist (A.twist x)) ∘ₗ (l - r) (A.commutator y z) ∘ₗ β -
          l (A.twist (A.twist y)) ∘ₗ l (A.twist z) ∘ₗ r x +
          r (A.twist (A.mul y x)) ∘ₗ (l - r) (A.twist z) ∘ₗ β +
          l (A.twist (A.twist z)) ∘ₗ r (A.twist x) ∘ₗ (l - r) y = 0) ∧
        ∀ x y z : M, l (A.commutator (A.commutator x y) (A.twist z)) ∘ₗ (β ∘ₗ β) -
          l (A.twist (A.twist x)) ∘ₗ l (A.twist y) ∘ₗ l z +
          l (A.twist (A.twist z)) ∘ₗ l (A.twist x) ∘ₗ l y +
          l (A.twist (A.commutator y z)) ∘ₗ l (A.twist x) ∘ₗ β +
          l (A.twist (A.twist y)) ∘ₗ l (A.commutator x z) ∘ₗ β = 0 := Iff.rfl

/-- Semidirect-product multiplication `(x, a) ·_⋉ (y, b) = (x · y, l(x) b + r(y) a)` on `M × V`. -/
def semidirectMul (A : HomPreMalcevAlgebra R M) (l r : M →ₗ[R] Module.End R V) :
    (M × V) →ₗ[R] (M × V) →ₗ[R] (M × V) where
  toFun p := { toFun q := (A.mul p.1 q.1, l p.1 q.2 + r q.1 p.2),
               map_add' q₁ q₂ := Prod.ext (map_add (A.mul p.1) q₁.1 q₂.1) (by simp; abel),
               map_smul' s q := Prod.ext (map_smul (A.mul p.1) s q.1) (by simp [smul_add]) }
  map_add' p₁ p₂ := LinearMap.ext fun q ↦ Prod.ext (by simp) (by simp; abel)
  map_smul' s p := LinearMap.ext fun q ↦ Prod.ext (by simp) (by simp [smul_add])
@[simp, grind =] theorem semidirectMul_apply (A : HomPreMalcevAlgebra R M)
    (l r : M →ₗ[R] Module.End R V) (p q : M × V) :
    semidirectMul A l r p q = (A.mul p.1 q.1, l p.1 q.2 + r q.1 p.2) := rfl
@[simp, grind =] theorem semidirectMul_fst (A : HomPreMalcevAlgebra R M)
    (l r : M →ₗ[R] Module.End R V) (p q : M × V) :
    (semidirectMul A l r p q).1 = A.mul p.1 q.1 := rfl
@[simp, grind =] theorem semidirectMul_snd (A : HomPreMalcevAlgebra R M)
    (l r : M →ₗ[R] Module.End R V) (p q : M × V) :
    (semidirectMul A l r p q).2 = l p.1 q.2 + r q.1 p.2 := rfl

/-- Semidirect-product twisting map `(x, a) ↦ (α x, β a)` on `M × V`. -/
def semidirectHom (A : HomPreMalcevAlgebra R M) (β : Module.End R V) : Module.End R (M × V) :=
  A.twist.prodMap β
@[simp, grind =] theorem semidirectHom_apply (A : HomPreMalcevAlgebra R M) (β : Module.End R V)
    (p : M × V) : semidirectHom A β p = (A.twist p.1, β p.2) := rfl

/-- `T : V →ₗ[R] M` is a *Kupershmidt operator* on `A` associated to `(V, l, r, β)`. -/
def IsKupershmidt (A : HomPreMalcevAlgebra R M)
    (l r : M →ₗ[R] Module.End R V) (β : Module.End R V) (T : V →ₗ[R] M) : Prop :=
  T ∘ₗ β = A.twist ∘ₗ T ∧ ∀ a b : V, A.mul (T a) (T b) = T (l (T a) b + r (T b) a)
@[simp, grind =] theorem isKupershmidt_iff {A : HomPreMalcevAlgebra R M}
    {l r : M →ₗ[R] Module.End R V} {β : Module.End R V} {T : V →ₗ[R] M} :
    IsKupershmidt A l r β T ↔
      T ∘ₗ β = A.twist ∘ₗ T ∧ ∀ a b : V, A.mul (T a) (T b) = T (l (T a) b + r (T b) a) := Iff.rfl

/-- `ψ` generates a *one-parameter infinitesimal deformation* of a Hom-pre-Malcev algebra `A`. -/
def IsHPMInfDeformation (A : HomPreMalcevAlgebra R V) (ψ : V →ₗ[R] V →ₗ[R] V) : Prop :=
  ∀ t : R, ∀ a b c d : V, hpmDefect ⟨A.toHomModule, A.mul + t • ψ⟩ a b c d = 0
@[simp, grind =] theorem isHPMInfDeformation_iff {A : HomPreMalcevAlgebra R V}
    {ψ : V →ₗ[R] V →ₗ[R] V} : IsHPMInfDeformation A ψ ↔
      ∀ t : R, ∀ a b c d : V, hpmDefect ⟨A.toHomModule, A.mul + t • ψ⟩ a b c d = 0 := Iff.rfl

/-- `N_op : M →ₗ[R] M` is a *Nijenhuis operator* on a Hom-pre-Malcev algebra `A`. -/
def IsNijenhuis (A : HomPreMalcevAlgebra R M) (N_op : Module.End R M) : Prop :=
  N_op ∘ₗ A.twist = A.twist ∘ₗ N_op ∧ ∀ x y : M,
    A.mul (N_op x) (N_op y) = N_op (A.mul (N_op x) y + A.mul x (N_op y) - N_op (A.mul x y))
@[simp, grind =] theorem isNijenhuis_iff {A : HomPreMalcevAlgebra R M} {N_op : Module.End R M} :
    IsNijenhuis A N_op ↔ N_op ∘ₗ A.twist = A.twist ∘ₗ N_op ∧ ∀ x y : M,
      A.mul (N_op x) (N_op y) =
        N_op (A.mul (N_op x) y + A.mul x (N_op y) - N_op (A.mul x y)) := Iff.rfl

end HomPreMalcev

/-! ### 5. Hom-pre-alternative algebras (`HomPreAlternative`) -/

namespace HomPreAlternative

/-- A *Hom-pre-alternative algebra* over `R` extends `_root_.HomModule R A` with operations
`(≺, ≻)` satisfying the four Hom-pre-alternative identities with respect to
`x * y = x ≺ y + x ≻ y`. -/
@[ext] structure HomPreAlternativeAlgebra (R A : Type*) [CommRing R] [AddCommGroup A]
    [Module R A] extends _root_.HomModule R A where
  /-- Left operation `≺`. -/
  prec : A →ₗ[R] A →ₗ[R] A
  /-- Right operation `≻`. -/
  succ : A →ₗ[R] A →ₗ[R] A
  /-- First Hom-pre-alternative identity. -/
  hom_pre_alt₁ : ∀ x y z : A, prec (succ x y) (twist z) - succ (twist x) (prec y z) +
    prec (prec y x) (twist z) - prec (twist y) ((prec + succ) x z) = 0
  /-- Second Hom-pre-alternative identity. -/
  hom_pre_alt₂ : ∀ x y z : A, prec (succ x y) (twist z) - succ (twist x) (prec y z) +
    succ ((prec + succ) x z) (twist y) - succ (twist x) (succ z y) = 0
  /-- Third Hom-pre-alternative identity. -/
  hom_pre_alt₃ : ∀ x y z : A, succ ((prec + succ) x y) (twist z) - succ (twist x) (succ y z) +
    succ ((prec + succ) y x) (twist z) - succ (twist y) (succ x z) = 0
  /-- Fourth Hom-pre-alternative identity. -/
  hom_pre_alt₄ : ∀ x y z : A, prec (prec x y) (twist z) - prec (twist x) ((prec + succ) y z) +
    prec (prec x z) (twist y) - prec (twist x) ((prec + succ) z y) = 0

namespace HomPreAlternativeAlgebra
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Total multiplication `x * y = x ≺ y + x ≻ y` of a Hom-pre-alternative algebra. -/
def totalMul (A : HomPreAlternativeAlgebra R M) : M →ₗ[R] M →ₗ[R] M := A.prec + A.succ
/-- Definitional unfolding of `HomPreAlternativeAlgebra.totalMul`. -/
theorem totalMul_def (A : HomPreAlternativeAlgebra R M) : A.totalMul = A.prec + A.succ := rfl
@[simp, grind =] theorem totalMul_apply (A : HomPreAlternativeAlgebra R M) (x y : M) :
    A.totalMul x y = A.prec x y + A.succ x y := rfl

/-- Underlying `HomAlgebra` `(M, totalMul, twist)` of a Hom-pre-alternative algebra. -/
def toHomAlgebra (A : HomPreAlternativeAlgebra R M) : HomAlgebra R M :=
  { toHomModule := A.toHomModule, mul := A.totalMul }
@[simp, grind =] theorem toHomAlgebra_toHomModule (A : HomPreAlternativeAlgebra R M) :
    A.toHomAlgebra.toHomModule = A.toHomModule := rfl
@[simp, grind =] theorem toHomAlgebra_mul (A : HomPreAlternativeAlgebra R M) :
    A.toHomAlgebra.mul = A.totalMul := rfl
@[simp, grind =] theorem toHomAlgebra_twist (A : HomPreAlternativeAlgebra R M) :
    A.toHomAlgebra.twist = A.twist := rfl

/-- Multiplicativity of a Hom-pre-alternative algebra (`α` preserves both `≺` and `≻`). -/
def IsMultiplicative (A : HomPreAlternativeAlgebra R M) : Prop :=
  (∀ x y : M, A.twist (A.prec x y) = A.prec (A.twist x) (A.twist y)) ∧
    ∀ x y : M, A.twist (A.succ x y) = A.succ (A.twist x) (A.twist y)
@[simp, grind =] theorem isMultiplicative_iff {A : HomPreAlternativeAlgebra R M} :
    A.IsMultiplicative ↔ (∀ x y : M, A.twist (A.prec x y) = A.prec (A.twist x) (A.twist y)) ∧
      ∀ x y : M, A.twist (A.succ x y) = A.succ (A.twist x) (A.twist y) := Iff.rfl

/-- Sub-adjacent Hom-pre-Malcev multiplication `x · y = x ≻ y - y ≺ x`. -/
def subAdjacentPreMalcevMul (A : HomPreAlternativeAlgebra R M) : M →ₗ[R] M →ₗ[R] M :=
  A.succ - A.prec.flip
/-- Definitional unfolding of `HomPreAlternativeAlgebra.subAdjacentPreMalcevMul`. -/
theorem subAdjacentPreMalcevMul_def (A : HomPreAlternativeAlgebra R M) :
    A.subAdjacentPreMalcevMul = A.succ - A.prec.flip := rfl
@[simp, grind =] theorem subAdjacentPreMalcevMul_apply (A : HomPreAlternativeAlgebra R M)
    (x y : M) : A.subAdjacentPreMalcevMul x y = A.succ x y - A.prec y x := rfl
end HomPreAlternativeAlgebra

end HomPreAlternative

end Papers.arxiv_2205_03762

end
