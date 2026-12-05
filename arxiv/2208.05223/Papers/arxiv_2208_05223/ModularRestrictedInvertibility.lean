module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna,
   "Modular Bourgain-Tzafriri Restricted Invertibility Conjectures and Johnson-Lindenstrauss
   Flattening Conjecture", arXiv:2208.05223 (v1), https://arxiv.org/abs/2208.05223. Original
   paper copyright (c) 2022 K. Mahesh Krishna, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Manin
public import Mathlib.Algebra.Order.Star.Prod
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import Papers.arxiv_2208_05223.MatrixOperators

import PaperLib.LinearAlgebra.Matrix.RestrictedInvertibility

/-!
# Modular Bourgain–Tzafriri Restricted Invertibility Conjectures

This module formalizes the classical Bourgain–Tzafriri restricted invertibility theorem over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ and the commutative, noncommutative, unrestricted,
$W^*$-algebraic, and invariant-basis-number (IBN) modular Bourgain–Tzafriri restricted
invertibility conjectures from Section 1 of K. Mahesh Krishna, *Modular Bourgain-Tzafriri
Restricted Invertibility Conjectures and Johnson-Lindenstrauss Flattening Conjecture*
(`arXiv:2208.05223v1`), together with their structural equivalences and implications.

## Main declarations

- **Classical Bourgain–Tzafriri restricted invertibility**:
  `Papers.«arxiv-2208.05223».bourgain_tzafriri_restricted_invertibility`,
  `Papers.«arxiv-2208.05223».bourgain_tzafriri_restricted_invertibility_linearMap`,
  `Papers.«arxiv-2208.05223».bourgain_tzafriri_restricted_invertibility_universal`.
- **Commutative modular Bourgain–Tzafriri conjecture**:
  `Papers.«arxiv-2208.05223».CommModularBourgainTzafririConjectureFor`,
  `Papers.«arxiv-2208.05223».commModularBourgainTzafririConjectureFor_def`,
  `Papers.«arxiv-2208.05223».commModularBourgainTzafririConjectureFor_iff`,
  `Papers.«arxiv-2208.05223».commModularBourgainTzafririConjectureFor_iff_double_sum`,
  `Papers.«arxiv-2208.05223».commModularBourgainTzafririConjectureFor_iff_matrixMulVecCLM`,
  `Papers.«arxiv-2208.05223».CommModularBourgainTzafririConjecture`,
  `Papers.«arxiv-2208.05223».commModularBourgainTzafririConjecture_def`,
  `Papers.«arxiv-2208.05223».commModularBourgainTzafririConjecture_iff`.
- **Noncommutative modular Bourgain–Tzafriri conjecture**:
  `Papers.«arxiv-2208.05223».NoncommModularBourgainTzafririConjectureFor`,
  `Papers.«arxiv-2208.05223».noncommModularBourgainTzafririConjectureFor_def`,
  `Papers.«arxiv-2208.05223».noncommModularBourgainTzafririConjectureFor_iff`,
  `Papers.«arxiv-2208.05223».noncommModularBourgainTzafririConjectureFor_iff_double_sum`,
  `Papers.«arxiv-2208.05223».NoncommModularBourgainTzafririMulVecConjectureFor`,
  `Papers.«arxiv-2208.05223».noncommModularBourgainTzafririMulVecConjectureFor_def`,
  `Papers.«arxiv-2208.05223».noncommModularBourgainTzafririMulVecConjectureFor_iff`,
  `Papers.«arxiv-2208.05223».NoncommModularBourgainTzafririConjecture`,
  `Papers.«arxiv-2208.05223».noncommModularBourgainTzafririConjecture_def`,
  `Papers.«arxiv-2208.05223».noncommModularBourgainTzafririConjecture_iff`.
- **Structural implications, unrestricted variants, $W^*$-algebras, and IBN restriction**:
  `Papers.«arxiv-2208.05223».noncommModularBourgainTzafririConjectureFor_iff_comm`,
  `Papers.«arxiv-2208.05223».noncommModularBourgainTzafririMulVecConjectureFor_iff_comm`,
  `Papers.«arxiv-2208.05223».NoncommModularBourgainTzafririConjecture.comm`,
  `Papers.«arxiv-2208.05223».UnrestrictedCommModularBTConjectureFor`,
  `Papers.«arxiv-2208.05223».UnrestrictedNoncommModularBTConjectureFor`,
  `Papers.«arxiv-2208.05223».commModularBourgainTzafririConjectureFor_of_unrestricted`,
  `Papers.«arxiv-2208.05223».noncommModularBourgainTzafririConjectureFor_of_unrestricted`,
  `Papers.«arxiv-2208.05223».unrestrictedNoncommModularBTConjectureFor_iff_comm`,
  `Papers.«arxiv-2208.05223».unrestrictedCommModularBTConjectureFor_complex_iff`,
  `Papers.«arxiv-2208.05223».exists_unit_col_det_not_isUnit_and_ne_zero`,
  `Papers.«arxiv-2208.05223».WStarModularBourgainTzafririConjecture`,
  `Papers.«arxiv-2208.05223».wstarModularBourgainTzafririConjecture_def`,
  `Papers.«arxiv-2208.05223».wstarModularBourgainTzafririConjecture_iff`,
  `Papers.«arxiv-2208.05223».NoncommModularBourgainTzafririConjecture.wstar`,
  `Papers.«arxiv-2208.05223».IBNModularBourgainTzafririConjecture`,
  `Papers.«arxiv-2208.05223».NoncommModularBourgainTzafririConjecture.ibn`,
  `Papers.«arxiv-2208.05223».unrestrictedNoncommModularBTConjectureFor_of_subsingleton`,
  `Papers.«arxiv-2208.05223».IBNModularBourgainTzafririConjecture.comm`.

## Source correspondence

`RESTRICTED.tex` (`arXiv:2208.05223v1`), Section 1:
- Theorem 1.1 (`\label{BOURGAINTZARIRITHEOREM}`, lines 95–104):
  `bourgain_tzafriri_restricted_invertibility`,
  `bourgain_tzafriri_restricted_invertibility_linearMap`,
  `bourgain_tzafriri_restricted_invertibility_universal`.
- Conjecture 1.2 (`\label{RC}`, lines 117–128):
  `CommModularBourgainTzafririConjectureFor`, `CommModularBourgainTzafririConjecture`,
  `commModularBourgainTzafririConjectureFor_iff_double_sum`,
  `commModularBourgainTzafririConjectureFor_iff_matrixMulVecCLM`.
- Conjecture 1.3 (`\label{NRC}`, lines 130–141):
  `NoncommModularBourgainTzafririConjectureFor`,
  `NoncommModularBourgainTzafririMulVecConjectureFor`, `NoncommModularBourgainTzafririConjecture`.
- Remark 1.4(i)–(ii) (lines 142–147):
  `UnrestrictedCommModularBTConjectureFor`, `UnrestrictedNoncommModularBTConjectureFor`,
  `exists_unit_col_det_not_isUnit_and_ne_zero`,
  `WStarModularBourgainTzafririConjecture`, `NoncommModularBourgainTzafririConjecture.wstar`,
  `IBNModularBourgainTzafririConjecture`, `NoncommModularBourgainTzafririConjecture.ibn`,
  `IBNModularBourgainTzafririConjecture.comm`.

## Formalization notes

See `Papers/arxiv-2208.05223/README.md` (`## Formalization Notes`) for left $\mathcal{A}$-linearity
of the Hilbert $C^*$-module homomorphism on the left module $\mathcal{A}^d$ versus left
matrix-vector multiplication $x \mapsto M x$ over noncommutative $C^*$-algebras in Conjecture 1.3
(line 140).
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder Matrix WithCStarModule

namespace Papers.arxiv_2208_05223

universe u

/-! ### 1. Classical Bourgain–Tzafriri Restricted Invertibility -/

section ClassicalBourgainTzafriri

/-- **Bourgain–Tzafriri restricted invertibility theorem** for continuous linear endomorphisms on
`EuclideanSpace 𝕜 (Fin d)` over `𝕜 = ℝ` or `ℂ` (`[RCLike 𝕜]`): there exist universal constants
`A > 0` and `c > 0` such that every operator `T` mapping each canonical basis vector to a unit
vector admits a coordinate subset `σ` of size at least `c * d / ‖T‖ ^ 2` satisfying the Riesz
lower bound `A * ∑ j ∈ σ, ‖a j‖ ^ 2 ≤ ‖∑ j ∈ σ, a j • T e_j‖ ^ 2`. -/
theorem bourgain_tzafriri_restricted_invertibility {𝕜 : Type*} [RCLike 𝕜] :
    ∃ A > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ (d : ℕ) (T : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)),
        (∀ j : Fin d, ‖T (EuclideanSpace.single j 1)‖ = 1) →
        ∃ σ : Finset (Fin d), c * (d : ℝ) / ‖T‖ ^ 2 ≤ (σ.card : ℝ) ∧
          ∀ a : Fin d → 𝕜, A * ∑ j ∈ σ, ‖a j‖ ^ 2 ≤
            ‖∑ j ∈ σ, a j • T (EuclideanSpace.single j 1)‖ ^ 2 :=
  EuclideanSpace.exists_bourgain_tzafriri_restricted_invertibility 𝕜

/-- **Bourgain–Tzafriri restricted invertibility theorem** stated directly for arbitrary `𝕜`-linear
operators `T : EuclideanSpace 𝕜 (Fin d) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin d)` over `[RCLike 𝕜]`. -/
theorem bourgain_tzafriri_restricted_invertibility_linearMap {𝕜 : Type*} [RCLike 𝕜] :
    ∃ A > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ (d : ℕ) (T : EuclideanSpace 𝕜 (Fin d) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin d)),
        (∀ j : Fin d, ‖T (EuclideanSpace.single j 1)‖ = 1) →
        ∃ σ : Finset (Fin d), c * (d : ℝ) / ‖T.toContinuousLinearMap‖ ^ 2 ≤ (σ.card : ℝ) ∧
          ∀ a : Fin d → 𝕜, A * ∑ j ∈ σ, ‖a j‖ ^ 2 ≤
            ‖∑ j ∈ σ, a j • T (EuclideanSpace.single j 1)‖ ^ 2 :=
  EuclideanSpace.exists_bourgain_tzafriri_restricted_invertibility_linearMap 𝕜

/-- **Universal Bourgain–Tzafriri restricted invertibility theorem** with explicit
Spielman–Srivastava constants `A = 1 / 4` and `c = 1 / 32` across all `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`)
and all dimensions `d`. -/
theorem bourgain_tzafriri_restricted_invertibility_universal :
    ∃ A > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ {𝕜 : Type u} [RCLike 𝕜] (d : ℕ)
        (T : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)),
        (∀ j : Fin d, ‖T (EuclideanSpace.single j 1)‖ = 1) →
        ∃ σ : Finset (Fin d), c * (d : ℝ) / ‖T‖ ^ 2 ≤ (σ.card : ℝ) ∧
          ∀ a : Fin d → 𝕜, A * ∑ j ∈ σ, ‖a j‖ ^ 2 ≤
            ‖∑ j ∈ σ, a j • T (EuclideanSpace.single j 1)‖ ^ 2 :=
  ⟨1 / 4, by norm_num, 1 / 32, by norm_num, fun d T hunit ↦
    T.exists_finset_restricted_invertibility hunit⟩

end ClassicalBourgainTzafriri

/-! ### 2. Commutative Modular Bourgain–Tzafriri Conjecture -/

section CommutativeConjecture

/-- **Commutative modular Bourgain–Tzafriri restricted invertibility conjecture** for a fixed
unital commutative $C^*$-algebra `A` (K. Mahesh Krishna, `arXiv:2208.05223v1`): there exist
constants `A₀ > 0` and `c > 0` (which may depend on `A`) such that for every `d : ℕ` and every
`M : Matrix (Fin d) (Fin d) A` whose columns have unit modular self-inner product and whose
determinant is invertible or zero in `A`, there exists `σ : Finset (Fin d)` with
`c * d / ‖matrixModHom M‖ ^ 2 ≤ σ.card` satisfying the modular Riesz lower bound
`A₀ • ∑ j ∈ σ, a j * star (a j) ≤ ⟨∑ j ∈ σ, a j • M e_j, ∑ k ∈ σ, a k • M e_k⟩` in `A`. -/
def CommModularBourgainTzafririConjectureFor (A : Type*) [CommCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] : Prop :=
  ∃ A₀ > (0 : ℝ), ∃ c > (0 : ℝ),
    ∀ (d : ℕ) (M : Matrix (Fin d) (Fin d) A),
      (∀ j : Fin d,
        modularInner (matrixModHom M (stdBasis A j)) (matrixModHom M (stdBasis A j)) = 1) →
      (IsUnit M.det ∨ M.det = 0) →
      ∃ σ : Finset (Fin d),
        c * (d : ℝ) / ‖matrixModHom M‖ ^ 2 ≤ (σ.card : ℝ) ∧
        ∀ a : Fin d → A,
          A₀ • ∑ j ∈ σ, a j * star (a j) ≤
            modularInner (∑ j ∈ σ, a j • matrixModHom M (stdBasis A j))
              (∑ k ∈ σ, a k • matrixModHom M (stdBasis A k))

/-- Definitional expansion of `CommModularBourgainTzafririConjectureFor`. -/
theorem commModularBourgainTzafririConjectureFor_def (A : Type*) [CommCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] :
    CommModularBourgainTzafririConjectureFor A ↔
      ∃ A₀ > (0 : ℝ), ∃ c > (0 : ℝ),
        ∀ (d : ℕ) (M : Matrix (Fin d) (Fin d) A),
          (∀ j : Fin d,
            modularInner (matrixModHom M (stdBasis A j)) (matrixModHom M (stdBasis A j)) = 1) →
          (IsUnit M.det ∨ M.det = 0) →
          ∃ σ : Finset (Fin d),
            c * (d : ℝ) / ‖matrixModHom M‖ ^ 2 ≤ (σ.card : ℝ) ∧
            ∀ a : Fin d → A,
              A₀ • ∑ j ∈ σ, a j * star (a j) ≤
                modularInner (∑ j ∈ σ, a j • matrixModHom M (stdBasis A j))
                  (∑ k ∈ σ, a k • matrixModHom M (stdBasis A k)) :=
  Iff.rfl

/-- Logical characterization of `CommModularBourgainTzafririConjectureFor`. -/
theorem commModularBourgainTzafririConjectureFor_iff {A : Type*} [CommCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] :
    CommModularBourgainTzafririConjectureFor A ↔
      ∃ A₀ > (0 : ℝ), ∃ c > (0 : ℝ),
        ∀ (d : ℕ) (M : Matrix (Fin d) (Fin d) A),
          (∀ j : Fin d,
            modularInner (matrixModHom M (stdBasis A j)) (matrixModHom M (stdBasis A j)) = 1) →
          (IsUnit M.det ∨ M.det = 0) →
          ∃ σ : Finset (Fin d),
            c * (d : ℝ) / ‖matrixModHom M‖ ^ 2 ≤ (σ.card : ℝ) ∧
            ∀ a : Fin d → A,
              A₀ • ∑ j ∈ σ, a j * star (a j) ≤
                modularInner (∑ j ∈ σ, a j • matrixModHom M (stdBasis A j))
                  (∑ k ∈ σ, a k • matrixModHom M (stdBasis A k)) :=
  Iff.rfl

/-- Equivalence of `CommModularBourgainTzafririConjectureFor A` with the expanded double-sum
modular Gram-form inequality
`A₀ • ∑ j ∈ σ, a j * star (a j) ≤ ∑ j ∈ σ, ∑ k ∈ σ, a j * ⟨M e_j, M e_k⟩ * star (a k)`. -/
theorem commModularBourgainTzafririConjectureFor_iff_double_sum {A : Type*} [CommCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] :
    CommModularBourgainTzafririConjectureFor A ↔
      ∃ A₀ > (0 : ℝ), ∃ c > (0 : ℝ),
        ∀ (d : ℕ) (M : Matrix (Fin d) (Fin d) A),
          (∀ j : Fin d,
            modularInner (matrixModHom M (stdBasis A j)) (matrixModHom M (stdBasis A j)) = 1) →
          (IsUnit M.det ∨ M.det = 0) →
          ∃ σ : Finset (Fin d),
            c * (d : ℝ) / ‖matrixModHom M‖ ^ 2 ≤ (σ.card : ℝ) ∧
            ∀ a : Fin d → A,
              A₀ • ∑ j ∈ σ, a j * star (a j) ≤
                ∑ j ∈ σ, ∑ k ∈ σ,
                  a j * modularInner (matrixModHom M (stdBasis A j))
                    (matrixModHom M (stdBasis A k)) * star (a k) := by
  rw [commModularBourgainTzafririConjectureFor_iff]
  simp_rw [modularInner_sum_smul_matrixModHom]

/-- Over a commutative unital $C^*$-algebra `A`, formulating restricted invertibility with
`matrixMulVecCLM M` ($x \mapsto M x$) is equivalent to formulating it with `matrixModHom M`. -/
theorem commModularBourgainTzafririConjectureFor_iff_matrixMulVecCLM {A : Type*}
    [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    CommModularBourgainTzafririConjectureFor A ↔
      ∃ A₀ > (0 : ℝ), ∃ c > (0 : ℝ),
        ∀ (d : ℕ) (M : Matrix (Fin d) (Fin d) A),
          (∀ j : Fin d,
            modularInner (matrixMulVecCLM M (stdBasis A j))
              (matrixMulVecCLM M (stdBasis A j)) = 1) →
          (IsUnit M.det ∨ M.det = 0) →
          ∃ σ : Finset (Fin d),
            c * (d : ℝ) / ‖matrixMulVecCLM M‖ ^ 2 ≤ (σ.card : ℝ) ∧
            ∀ a : Fin d → A,
              A₀ • ∑ j ∈ σ, a j * star (a j) ≤
                modularInner (∑ j ∈ σ, a j • matrixMulVecCLM M (stdBasis A j))
                  (∑ k ∈ σ, a k • matrixMulVecCLM M (stdBasis A k)) := by
  rw [commModularBourgainTzafririConjectureFor_iff]
  simp_rw [matrixMulVecCLM_eq_matrixModHom]

/-- Global universe-polymorphic **commutative modular Bourgain–Tzafriri restricted invertibility
conjecture** across all unital commutative $C^*$-algebras in `Type u` (K. Mahesh Krishna,
`arXiv:2208.05223v1`). -/
def CommModularBourgainTzafririConjecture : Prop :=
  ∀ (A : Type u) [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A],
    CommModularBourgainTzafririConjectureFor A

/-- Definitional expansion of `CommModularBourgainTzafririConjecture`. -/
theorem commModularBourgainTzafririConjecture_def :
    CommModularBourgainTzafririConjecture.{u} ↔
      ∀ (A : Type u) [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A],
        CommModularBourgainTzafririConjectureFor A :=
  Iff.rfl

/-- Logical characterization of `CommModularBourgainTzafririConjecture`. -/
theorem commModularBourgainTzafririConjecture_iff :
    CommModularBourgainTzafririConjecture.{u} ↔
      ∀ (A : Type u) [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A],
        CommModularBourgainTzafririConjectureFor A :=
  Iff.rfl

end CommutativeConjecture

/-! ### 3. Noncommutative Modular Bourgain–Tzafriri Conjectures -/

section NoncommutativeConjecture

/-- **Noncommutative modular Bourgain–Tzafriri restricted invertibility conjecture** for a fixed
unital $C^*$-algebra `A` (K. Mahesh Krishna, `arXiv:2208.05223v1`), formulated using the genuine
left Hilbert `A`-module homomorphism `matrixModHom M`: there exist constants `A₀ > 0` and `c > 0`
(which may depend on `A`) such that for every `d : ℕ` and every `d × d` Manin matrix `M` over `A`
with unit modular columns and `IsUnit M.colDet ∨ M.colDet = 0`, there exists `σ : Finset (Fin d)`
with `c * d / ‖matrixModHom M‖ ^ 2 ≤ σ.card` satisfying the modular Riesz lower bound on `σ`. -/
def NoncommModularBourgainTzafririConjectureFor (A : Type*) [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] : Prop :=
  ∃ A₀ > (0 : ℝ), ∃ c > (0 : ℝ),
    ∀ (d : ℕ) (M : Matrix (Fin d) (Fin d) A),
      M.IsManin →
      (∀ j : Fin d,
        modularInner (matrixModHom M (stdBasis A j)) (matrixModHom M (stdBasis A j)) = 1) →
      (IsUnit M.colDet ∨ M.colDet = 0) →
      ∃ σ : Finset (Fin d),
        c * (d : ℝ) / ‖matrixModHom M‖ ^ 2 ≤ (σ.card : ℝ) ∧
        ∀ a : Fin d → A,
          A₀ • ∑ j ∈ σ, a j * star (a j) ≤
            modularInner (∑ j ∈ σ, a j • matrixModHom M (stdBasis A j))
              (∑ k ∈ σ, a k • matrixModHom M (stdBasis A k))

/-- Definitional expansion of `NoncommModularBourgainTzafririConjectureFor`. -/
theorem noncommModularBourgainTzafririConjectureFor_def (A : Type*) [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] :
    NoncommModularBourgainTzafririConjectureFor A ↔
      ∃ A₀ > (0 : ℝ), ∃ c > (0 : ℝ),
        ∀ (d : ℕ) (M : Matrix (Fin d) (Fin d) A),
          M.IsManin →
          (∀ j : Fin d,
            modularInner (matrixModHom M (stdBasis A j)) (matrixModHom M (stdBasis A j)) = 1) →
          (IsUnit M.colDet ∨ M.colDet = 0) →
          ∃ σ : Finset (Fin d),
            c * (d : ℝ) / ‖matrixModHom M‖ ^ 2 ≤ (σ.card : ℝ) ∧
            ∀ a : Fin d → A,
              A₀ • ∑ j ∈ σ, a j * star (a j) ≤
                modularInner (∑ j ∈ σ, a j • matrixModHom M (stdBasis A j))
                  (∑ k ∈ σ, a k • matrixModHom M (stdBasis A k)) :=
  Iff.rfl

/-- Logical characterization of `NoncommModularBourgainTzafririConjectureFor`. -/
theorem noncommModularBourgainTzafririConjectureFor_iff {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] :
    NoncommModularBourgainTzafririConjectureFor A ↔
      ∃ A₀ > (0 : ℝ), ∃ c > (0 : ℝ),
        ∀ (d : ℕ) (M : Matrix (Fin d) (Fin d) A),
          M.IsManin →
          (∀ j : Fin d,
            modularInner (matrixModHom M (stdBasis A j)) (matrixModHom M (stdBasis A j)) = 1) →
          (IsUnit M.colDet ∨ M.colDet = 0) →
          ∃ σ : Finset (Fin d),
            c * (d : ℝ) / ‖matrixModHom M‖ ^ 2 ≤ (σ.card : ℝ) ∧
            ∀ a : Fin d → A,
              A₀ • ∑ j ∈ σ, a j * star (a j) ≤
                modularInner (∑ j ∈ σ, a j • matrixModHom M (stdBasis A j))
                  (∑ k ∈ σ, a k • matrixModHom M (stdBasis A k)) :=
  Iff.rfl

/-- Equivalence of `NoncommModularBourgainTzafririConjectureFor A` with the expanded double-sum
modular Gram-form inequality
`A₀ • ∑ j ∈ σ, a j * star (a j) ≤ ∑ j ∈ σ, ∑ k ∈ σ, a j * ⟨M e_j, M e_k⟩ * star (a k)`. -/
theorem noncommModularBourgainTzafririConjectureFor_iff_double_sum {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] :
    NoncommModularBourgainTzafririConjectureFor A ↔
      ∃ A₀ > (0 : ℝ), ∃ c > (0 : ℝ),
        ∀ (d : ℕ) (M : Matrix (Fin d) (Fin d) A),
          M.IsManin →
          (∀ j : Fin d,
            modularInner (matrixModHom M (stdBasis A j)) (matrixModHom M (stdBasis A j)) = 1) →
          (IsUnit M.colDet ∨ M.colDet = 0) →
          ∃ σ : Finset (Fin d),
            c * (d : ℝ) / ‖matrixModHom M‖ ^ 2 ≤ (σ.card : ℝ) ∧
            ∀ a : Fin d → A,
              A₀ • ∑ j ∈ σ, a j * star (a j) ≤
                ∑ j ∈ σ, ∑ k ∈ σ,
                  a j * modularInner (matrixModHom M (stdBasis A j))
                    (matrixModHom M (stdBasis A k)) * star (a k) := by
  rw [noncommModularBourgainTzafririConjectureFor_iff]
  simp_rw [modularInner_sum_smul_matrixModHom]

/-- Matrix-vector operator-norm variant of the noncommutative modular Bourgain–Tzafriri conjecture
for a unital $C^*$-algebra `A`, measuring the operator norm via the continuous `ℂ`-linear map
`matrixMulVecCLM M` ($x \mapsto M x$). -/
def NoncommModularBourgainTzafririMulVecConjectureFor (A : Type*) [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] : Prop :=
  ∃ A₀ > (0 : ℝ), ∃ c > (0 : ℝ),
    ∀ (d : ℕ) (M : Matrix (Fin d) (Fin d) A),
      M.IsManin →
      (∀ j : Fin d,
        modularInner (matrixMulVecCLM M (stdBasis A j))
          (matrixMulVecCLM M (stdBasis A j)) = 1) →
      (IsUnit M.colDet ∨ M.colDet = 0) →
      ∃ σ : Finset (Fin d),
        c * (d : ℝ) / ‖matrixMulVecCLM M‖ ^ 2 ≤ (σ.card : ℝ) ∧
        ∀ a : Fin d → A,
          A₀ • ∑ j ∈ σ, a j * star (a j) ≤
            modularInner (∑ j ∈ σ, a j • matrixMulVecCLM M (stdBasis A j))
              (∑ k ∈ σ, a k • matrixMulVecCLM M (stdBasis A k))

/-- Definitional expansion of `NoncommModularBourgainTzafririMulVecConjectureFor`. -/
theorem noncommModularBourgainTzafririMulVecConjectureFor_def (A : Type*) [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] :
    NoncommModularBourgainTzafririMulVecConjectureFor A ↔
      ∃ A₀ > (0 : ℝ), ∃ c > (0 : ℝ),
        ∀ (d : ℕ) (M : Matrix (Fin d) (Fin d) A),
          M.IsManin →
          (∀ j : Fin d,
            modularInner (matrixMulVecCLM M (stdBasis A j))
              (matrixMulVecCLM M (stdBasis A j)) = 1) →
          (IsUnit M.colDet ∨ M.colDet = 0) →
          ∃ σ : Finset (Fin d),
            c * (d : ℝ) / ‖matrixMulVecCLM M‖ ^ 2 ≤ (σ.card : ℝ) ∧
            ∀ a : Fin d → A,
              A₀ • ∑ j ∈ σ, a j * star (a j) ≤
                modularInner (∑ j ∈ σ, a j • matrixMulVecCLM M (stdBasis A j))
                  (∑ k ∈ σ, a k • matrixMulVecCLM M (stdBasis A k)) :=
  Iff.rfl

/-- Logical characterization of `NoncommModularBourgainTzafririMulVecConjectureFor`. -/
theorem noncommModularBourgainTzafririMulVecConjectureFor_iff {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] :
    NoncommModularBourgainTzafririMulVecConjectureFor A ↔
      ∃ A₀ > (0 : ℝ), ∃ c > (0 : ℝ),
        ∀ (d : ℕ) (M : Matrix (Fin d) (Fin d) A),
          M.IsManin →
          (∀ j : Fin d,
            modularInner (matrixMulVecCLM M (stdBasis A j))
              (matrixMulVecCLM M (stdBasis A j)) = 1) →
          (IsUnit M.colDet ∨ M.colDet = 0) →
          ∃ σ : Finset (Fin d),
            c * (d : ℝ) / ‖matrixMulVecCLM M‖ ^ 2 ≤ (σ.card : ℝ) ∧
            ∀ a : Fin d → A,
              A₀ • ∑ j ∈ σ, a j * star (a j) ≤
                modularInner (∑ j ∈ σ, a j • matrixMulVecCLM M (stdBasis A j))
                  (∑ k ∈ σ, a k • matrixMulVecCLM M (stdBasis A k)) :=
  Iff.rfl

/-- Global universe-polymorphic **noncommutative modular Bourgain–Tzafriri restricted
invertibility conjecture** across all unital $C^*$-algebras in `Type u` (K. Mahesh Krishna,
`arXiv:2208.05223v1`). -/
def NoncommModularBourgainTzafririConjecture : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A],
    NoncommModularBourgainTzafririConjectureFor A

/-- Definitional expansion of `NoncommModularBourgainTzafririConjecture`. -/
theorem noncommModularBourgainTzafririConjecture_def :
    NoncommModularBourgainTzafririConjecture.{u} ↔
      ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A],
        NoncommModularBourgainTzafririConjectureFor A :=
  Iff.rfl

/-- Logical characterization of `NoncommModularBourgainTzafririConjecture`. -/
theorem noncommModularBourgainTzafririConjecture_iff :
    NoncommModularBourgainTzafririConjecture.{u} ↔
      ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A],
        NoncommModularBourgainTzafririConjectureFor A :=
  Iff.rfl

end NoncommutativeConjecture

/-! ### 4. Structural Implications, Unrestricted Variants, and IBN Restriction -/

section StructuralImplications

/-- Over any commutative unital $C^*$-algebra `A`, every matrix is a Manin matrix and
`Matrix.colDet` coincides with `Matrix.det`, so `NoncommModularBourgainTzafririConjectureFor A` is
equivalent to `CommModularBourgainTzafririConjectureFor A`. -/
theorem noncommModularBourgainTzafririConjectureFor_iff_comm {A : Type*} [CommCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] :
    NoncommModularBourgainTzafririConjectureFor A ↔ CommModularBourgainTzafririConjectureFor A := by
  rw [noncommModularBourgainTzafririConjectureFor_iff, commModularBourgainTzafririConjectureFor_iff]
  refine ⟨fun ⟨A₀, hA₀, c, hc, h⟩ ↦ ⟨A₀, hA₀, c, hc, fun d M hunit hdet ↦
      h d M (Matrix.isManin_of_commRing M) hunit (by rwa [Matrix.colDet_eq_det])⟩,
    fun ⟨A₀, hA₀, c, hc, h⟩ ↦ ⟨A₀, hA₀, c, hc, fun d M _ hunit hdet ↦
      h d M hunit (by rwa [← Matrix.colDet_eq_det])⟩⟩

/-- Over any commutative unital $C^*$-algebra `A`, the matrix-vector norm variant
`NoncommModularBourgainTzafririMulVecConjectureFor A` is also equivalent to
`CommModularBourgainTzafririConjectureFor A`. -/
theorem noncommModularBourgainTzafririMulVecConjectureFor_iff_comm {A : Type*} [CommCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] :
    NoncommModularBourgainTzafririMulVecConjectureFor A ↔
      CommModularBourgainTzafririConjectureFor A := by
  rw [noncommModularBourgainTzafririMulVecConjectureFor_iff,
    commModularBourgainTzafririConjectureFor_iff_matrixMulVecCLM]
  refine ⟨fun ⟨A₀, hA₀, c, hc, h⟩ ↦ ⟨A₀, hA₀, c, hc, fun d M hunit hdet ↦
      h d M (Matrix.isManin_of_commRing M) hunit (by rwa [Matrix.colDet_eq_det])⟩,
    fun ⟨A₀, hA₀, c, hc, h⟩ ↦ ⟨A₀, hA₀, c, hc, fun d M _ hunit hdet ↦
      h d M hunit (by rwa [← Matrix.colDet_eq_det])⟩⟩

/-- The global noncommutative modular Bourgain–Tzafriri conjecture implies the global commutative
modular Bourgain–Tzafriri conjecture in the same universe `u`. -/
theorem NoncommModularBourgainTzafririConjecture.comm
    (h : NoncommModularBourgainTzafririConjecture.{u}) :
    CommModularBourgainTzafririConjecture.{u} := fun A _ _ _ ↦
  (noncommModularBourgainTzafririConjectureFor_iff_comm (A := A)).mp (h A)

/-- Unrestricted commutative modular Bourgain–Tzafriri property for a unital commutative
$C^*$-algebra `A`, obtained by omitting the determinant dichotomy `IsUnit M.det ∨ M.det = 0`. -/
def UnrestrictedCommModularBTConjectureFor (A : Type*) [CommCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] : Prop :=
  ∃ A₀ > (0 : ℝ), ∃ c > (0 : ℝ),
    ∀ (d : ℕ) (M : Matrix (Fin d) (Fin d) A),
      (∀ j : Fin d,
        modularInner (matrixModHom M (stdBasis A j)) (matrixModHom M (stdBasis A j)) = 1) →
      ∃ σ : Finset (Fin d),
        c * (d : ℝ) / ‖matrixModHom M‖ ^ 2 ≤ (σ.card : ℝ) ∧
        ∀ a : Fin d → A,
          A₀ • ∑ j ∈ σ, a j * star (a j) ≤
            modularInner (∑ j ∈ σ, a j • matrixModHom M (stdBasis A j))
              (∑ k ∈ σ, a k • matrixModHom M (stdBasis A k))

/-- Definitional expansion of `UnrestrictedCommModularBTConjectureFor`. -/
theorem unrestrictedCommModularBTConjectureFor_def (A : Type*) [CommCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] :
    UnrestrictedCommModularBTConjectureFor A ↔
      ∃ A₀ > (0 : ℝ), ∃ c > (0 : ℝ),
        ∀ (d : ℕ) (M : Matrix (Fin d) (Fin d) A),
          (∀ j : Fin d,
            modularInner (matrixModHom M (stdBasis A j)) (matrixModHom M (stdBasis A j)) = 1) →
          ∃ σ : Finset (Fin d),
            c * (d : ℝ) / ‖matrixModHom M‖ ^ 2 ≤ (σ.card : ℝ) ∧
            ∀ a : Fin d → A,
              A₀ • ∑ j ∈ σ, a j * star (a j) ≤
                modularInner (∑ j ∈ σ, a j • matrixModHom M (stdBasis A j))
                  (∑ k ∈ σ, a k • matrixModHom M (stdBasis A k)) :=
  Iff.rfl

/-- Logical characterization of `UnrestrictedCommModularBTConjectureFor`. -/
theorem unrestrictedCommModularBTConjectureFor_iff {A : Type*} [CommCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] :
    UnrestrictedCommModularBTConjectureFor A ↔
      ∃ A₀ > (0 : ℝ), ∃ c > (0 : ℝ),
        ∀ (d : ℕ) (M : Matrix (Fin d) (Fin d) A),
          (∀ j : Fin d,
            modularInner (matrixModHom M (stdBasis A j)) (matrixModHom M (stdBasis A j)) = 1) →
          ∃ σ : Finset (Fin d),
            c * (d : ℝ) / ‖matrixModHom M‖ ^ 2 ≤ (σ.card : ℝ) ∧
            ∀ a : Fin d → A,
              A₀ • ∑ j ∈ σ, a j * star (a j) ≤
                modularInner (∑ j ∈ σ, a j • matrixModHom M (stdBasis A j))
                  (∑ k ∈ σ, a k • matrixModHom M (stdBasis A k)) :=
  Iff.rfl

/-- Unrestricted noncommutative modular Bourgain–Tzafriri property for a unital $C^*$-algebra `A`,
obtained by omitting both `M.IsManin` and `IsUnit M.colDet ∨ M.colDet = 0`. -/
def UnrestrictedNoncommModularBTConjectureFor (A : Type*) [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] : Prop :=
  ∃ A₀ > (0 : ℝ), ∃ c > (0 : ℝ),
    ∀ (d : ℕ) (M : Matrix (Fin d) (Fin d) A),
      (∀ j : Fin d,
        modularInner (matrixModHom M (stdBasis A j)) (matrixModHom M (stdBasis A j)) = 1) →
      ∃ σ : Finset (Fin d),
        c * (d : ℝ) / ‖matrixModHom M‖ ^ 2 ≤ (σ.card : ℝ) ∧
        ∀ a : Fin d → A,
          A₀ • ∑ j ∈ σ, a j * star (a j) ≤
            modularInner (∑ j ∈ σ, a j • matrixModHom M (stdBasis A j))
              (∑ k ∈ σ, a k • matrixModHom M (stdBasis A k))

/-- Definitional expansion of `UnrestrictedNoncommModularBTConjectureFor`. -/
theorem unrestrictedNoncommModularBTConjectureFor_def (A : Type*) [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] :
    UnrestrictedNoncommModularBTConjectureFor A ↔
      ∃ A₀ > (0 : ℝ), ∃ c > (0 : ℝ),
        ∀ (d : ℕ) (M : Matrix (Fin d) (Fin d) A),
          (∀ j : Fin d,
            modularInner (matrixModHom M (stdBasis A j)) (matrixModHom M (stdBasis A j)) = 1) →
          ∃ σ : Finset (Fin d),
            c * (d : ℝ) / ‖matrixModHom M‖ ^ 2 ≤ (σ.card : ℝ) ∧
            ∀ a : Fin d → A,
              A₀ • ∑ j ∈ σ, a j * star (a j) ≤
                modularInner (∑ j ∈ σ, a j • matrixModHom M (stdBasis A j))
                  (∑ k ∈ σ, a k • matrixModHom M (stdBasis A k)) :=
  Iff.rfl

/-- Logical characterization of `UnrestrictedNoncommModularBTConjectureFor`. -/
theorem unrestrictedNoncommModularBTConjectureFor_iff {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] :
    UnrestrictedNoncommModularBTConjectureFor A ↔
      ∃ A₀ > (0 : ℝ), ∃ c > (0 : ℝ),
        ∀ (d : ℕ) (M : Matrix (Fin d) (Fin d) A),
          (∀ j : Fin d,
            modularInner (matrixModHom M (stdBasis A j)) (matrixModHom M (stdBasis A j)) = 1) →
          ∃ σ : Finset (Fin d),
            c * (d : ℝ) / ‖matrixModHom M‖ ^ 2 ≤ (σ.card : ℝ) ∧
            ∀ a : Fin d → A,
              A₀ • ∑ j ∈ σ, a j * star (a j) ≤
                modularInner (∑ j ∈ σ, a j • matrixModHom M (stdBasis A j))
                  (∑ k ∈ σ, a k • matrixModHom M (stdBasis A k)) :=
  Iff.rfl

/-- The unrestricted commutative property implies `CommModularBourgainTzafririConjectureFor A`. -/
theorem commModularBourgainTzafririConjectureFor_of_unrestricted
    {A : Type*} [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (h : UnrestrictedCommModularBTConjectureFor A) :
    CommModularBourgainTzafririConjectureFor A := by
  obtain ⟨A₀, hA₀, c, hc, hM⟩ := h
  exact ⟨A₀, hA₀, c, hc, fun d M hunit _ ↦ hM d M hunit⟩

/-- The unrestricted noncommutative property implies
`NoncommModularBourgainTzafririConjectureFor A`. -/
theorem noncommModularBourgainTzafririConjectureFor_of_unrestricted
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (h : UnrestrictedNoncommModularBTConjectureFor A) :
    NoncommModularBourgainTzafririConjectureFor A := by
  obtain ⟨A₀, hA₀, c, hc, hM⟩ := h
  exact ⟨A₀, hA₀, c, hc, fun d M _ hunit _ ↦ hM d M hunit⟩

/-- Over a commutative unital $C^*$-algebra `A`, `UnrestrictedNoncommModularBTConjectureFor A` and
`UnrestrictedCommModularBTConjectureFor A` coincide. -/
theorem unrestrictedNoncommModularBTConjectureFor_iff_comm {A : Type*} [CommCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] :
    UnrestrictedNoncommModularBTConjectureFor A ↔ UnrestrictedCommModularBTConjectureFor A :=
  Iff.rfl

/-- At `A = ℂ`, the determinant dichotomy `IsUnit M.det ∨ M.det = 0` holds for every square matrix
`M`, so `UnrestrictedCommModularBTConjectureFor ℂ` is equivalent to
`CommModularBourgainTzafririConjectureFor ℂ`. -/
theorem unrestrictedCommModularBTConjectureFor_complex_iff :
    UnrestrictedCommModularBTConjectureFor ℂ ↔ CommModularBourgainTzafririConjectureFor ℂ := by
  refine ⟨commModularBourgainTzafririConjectureFor_of_unrestricted,
    fun ⟨A₀, hA₀, c, hc, h⟩ ↦ ⟨A₀, hA₀, c, hc, fun d M hunit ↦ h d M hunit ?_⟩⟩
  by_cases hdet : M.det = 0
  · exact Or.inr hdet
  · exact Or.inl (IsUnit.mk0 M.det hdet)

/-- Over the commutative unital $C^*$-algebra `ℂ × ℂ`, there exists a `2 × 2` matrix `M` with unit
modular columns whose determinant is neither invertible nor zero (`M.det = (0, 1)`), confirming
that the determinant dichotomy in `CommModularBourgainTzafririConjectureFor` is non-redundant once
`A` contains nontrivial projections. -/
theorem exists_unit_col_det_not_isUnit_and_ne_zero :
    ∃ M : Matrix (Fin 2) (Fin 2) (ℂ × ℂ),
      (∀ j : Fin 2,
        modularInner (matrixModHom M (stdBasis (ℂ × ℂ) j))
          (matrixModHom M (stdBasis (ℂ × ℂ) j)) = 1) ∧
      ¬ IsUnit M.det ∧ M.det ≠ 0 := by
  let M : Matrix (Fin 2) (Fin 2) (ℂ × ℂ) :=
    Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => (1, 1)
      | 0, 1 => (1, 0)
      | 1, 0 => (0, 0)
      | 1, 1 => (0, 1)
  have hdet : M.det = ((0 : ℂ), (1 : ℂ)) := by
    rw [Matrix.det_fin_two]
    ext <;> simp [M]
  refine ⟨M, fun j ↦ ?_, ?_, ?_⟩
  · rw [matrixModHom_stdBasis, modularInner_matrixCol, Fin.sum_univ_two]
    fin_cases j <;> ext <;> simp [M]
  · rw [hdet]
    rintro ⟨⟨u, v, huv, _⟩, hu⟩
    have hfst : u.1 * v.1 = 1 := congrArg Prod.fst huv
    have hu0 : u.1 = 0 := congrArg Prod.fst hu
    rw [hu0, zero_mul] at hfst
    exact zero_ne_one hfst
  · rw [hdet]
    intro h0
    exact one_ne_zero (congrArg Prod.snd h0)

/-- **$W^*$-algebraic modular Bourgain–Tzafriri restricted invertibility conjecture** across all
unital $W^*$-algebras in `Type u` (Remark 1.4(ii), K. Mahesh Krishna, `arXiv:2208.05223v1`). -/
def WStarModularBourgainTzafririConjecture : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [WStarAlgebra A],
    NoncommModularBourgainTzafririConjectureFor A

/-- Definitional expansion of `WStarModularBourgainTzafririConjecture`. -/
theorem wstarModularBourgainTzafririConjecture_def :
    WStarModularBourgainTzafririConjecture.{u} ↔
      ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [WStarAlgebra A],
        NoncommModularBourgainTzafririConjectureFor A :=
  Iff.rfl

/-- Logical characterization of `WStarModularBourgainTzafririConjecture`. -/
theorem wstarModularBourgainTzafririConjecture_iff :
    WStarModularBourgainTzafririConjecture.{u} ↔
      ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [WStarAlgebra A],
        NoncommModularBourgainTzafririConjectureFor A :=
  Iff.rfl

/-- `NoncommModularBourgainTzafririConjecture` implies
`WStarModularBourgainTzafririConjecture`. -/
theorem NoncommModularBourgainTzafririConjecture.wstar
    (h : NoncommModularBourgainTzafririConjecture.{u}) :
    WStarModularBourgainTzafririConjecture.{u} := fun A _ _ _ _ ↦ h A

/-- **Invariant-basis-number (IBN) modular Bourgain–Tzafriri restricted invertibility conjecture**
across all unital $C^*$-algebras in `Type u` satisfying `InvariantBasisNumber A` (K. Mahesh
Krishna, `arXiv:2208.05223v1`). -/
def IBNModularBourgainTzafririConjecture : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [InvariantBasisNumber A],
    NoncommModularBourgainTzafririConjectureFor A

/-- Definitional expansion of `IBNModularBourgainTzafririConjecture`. -/
theorem ibnModularBourgainTzafririConjecture_def :
    IBNModularBourgainTzafririConjecture.{u} ↔
      ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
        [InvariantBasisNumber A],
        NoncommModularBourgainTzafririConjectureFor A :=
  Iff.rfl

/-- Logical characterization of `IBNModularBourgainTzafririConjecture`. -/
theorem ibnModularBourgainTzafririConjecture_iff :
    IBNModularBourgainTzafririConjecture.{u} ↔
      ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
        [InvariantBasisNumber A],
        NoncommModularBourgainTzafririConjectureFor A :=
  Iff.rfl

/-- `NoncommModularBourgainTzafririConjecture` implies
`IBNModularBourgainTzafririConjecture`. -/
theorem NoncommModularBourgainTzafririConjecture.ibn
    (h : NoncommModularBourgainTzafririConjecture.{u}) :
    IBNModularBourgainTzafririConjecture.{u} := fun A _ _ _ _ ↦ h A

/-- Over any subsingleton unital $C^*$-algebra `A`, `UnrestrictedNoncommModularBTConjectureFor A`
holds trivially with `A₀ = 1` and `c = 1`. -/
theorem unrestrictedNoncommModularBTConjectureFor_of_subsingleton (A : Type*) [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [Subsingleton A] :
    UnrestrictedNoncommModularBTConjectureFor A := by
  refine ⟨1, zero_lt_one, 1, zero_lt_one, fun d M _ ↦ ⟨Finset.univ, ?_, fun a ↦ ?_⟩⟩
  · have hsub : Subsingleton C⋆ᵐᵒᵈ(A, Fin d → A) :=
      (WithCStarModule.equiv A (Fin d → A)).injective.subsingleton
    have hzero : matrixModHom M = 0 := Subsingleton.elim _ _
    simp [hzero]
  · exact le_of_eq (Subsingleton.elim _ _)

/-- `IBNModularBourgainTzafririConjecture` implies `CommModularBourgainTzafririConjecture`, because
every nontrivial commutative ring satisfies `InvariantBasisNumber` and the subsingleton case holds
unconditionally. -/
theorem IBNModularBourgainTzafririConjecture.comm
    (h : IBNModularBourgainTzafririConjecture.{u}) :
    CommModularBourgainTzafririConjecture.{u} := by
  intro A _ _ _
  rcases subsingleton_or_nontrivial A with hsub | hnontriv
  · exact noncommModularBourgainTzafririConjectureFor_of_unrestricted
      (unrestrictedNoncommModularBTConjectureFor_of_subsingleton A)
      |> (noncommModularBourgainTzafririConjectureFor_iff_comm (A := A)).mp
  · exact (noncommModularBourgainTzafririConjectureFor_iff_comm (A := A)).mp (h A)

end StructuralImplications

end Papers.arxiv_2208_05223
