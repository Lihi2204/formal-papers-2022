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

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Papers.arxiv_2208_05223.ModularRestrictedInvertibility

import PaperLib.LinearAlgebra.Matrix.RestrictedInvertibility
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Base Cases and Noncommutative Witnesses for Modular Restricted Invertibility

This module establishes unconditional base cases and concrete commutative and noncommutative
$C^*$-algebraic witnesses for Section 1 of K. Mahesh Krishna, *Modular Bourgain-Tzafriri
Restricted Invertibility Conjectures and Johnson-Lindenstrauss Flattening Conjecture*
(`arXiv:2208.05223v1`):

1. **Left-linearity separation on $M_2(\mathbb{C})$**: exhibits a $1 \times 1$ unitary Manin
   matrix over `CStarMatrix (Fin 2) (Fin 2) ℂ` for which left matrix-vector multiplication
   `matrixMulVecCLM M` fails left $M_2(\mathbb{C})$-linearity while `matrixModHom M` is left
   $M_2(\mathbb{C})$-linear.
2. **Unconditional base cases**: proves Conjectures 1.2 and 1.3 (including the matrix-vector norm
   variant and the $W^*$-algebra specialization at $\mathcal{A} = \mathbb{C}$) unconditionally at
   $\mathcal{A} = \mathbb{C}$ (with Spielman–Srivastava constants $A_0 = 1/4$, $c = 1/32$) and for
   all dimensions $d \le 1$ over arbitrary unital $C^*$-algebras.
3. **Non-degenerate $2 \times 2$ noncommutative and commutative witnesses**: constructs a
   $2 \times 2$ Manin matrix over `CStarMatrix (Fin 2) (Fin 2) ℂ` with non-commuting entries, unit
   modular non-orthogonal columns, invertible column-ordered Manin determinant, exact squared
   operator norm $8 / 5$, and modular Riesz lower bound on `Finset.univ`, together with a
   non-orthogonal $2 \times 2$ witness over $\mathbb{C}$.

## Main declarations

- `Papers.«arxiv-2208.05223».pauliSwapCStar`, `Papers.«arxiv-2208.05223».pauliPhaseCStar`,
  `Papers.«arxiv-2208.05223».exists_manin_unit_col_matrixMulVecCLM_not_left_linear`: Pauli unitary
  building blocks in `CStarMatrix (Fin 2) (Fin 2) ℂ` and left-linearity separation witness.
- `Papers.«arxiv-2208.05223».unrestrictedNoncommModularBTConjectureFor_complex`,
  `Papers.«arxiv-2208.05223».noncommModularBourgainTzafririConjectureFor_complex`,
  `Papers.«arxiv-2208.05223».commModularBourgainTzafririConjectureFor_complex`,
  `Papers.«arxiv-2208.05223».noncommModularBourgainTzafririMulVecConjectureFor_complex`,
  `Papers.«arxiv-2208.05223».wstarAlgebra_complex`,
  `Papers.«arxiv-2208.05223».wstarAlgebra_and_noncommModularBT_complex`,
  `Papers.«arxiv-2208.05223».exists_finset_modular_restricted_invertibility_of_le_one`:
  unconditional proofs at $\mathcal{A} = \mathbb{C}$ and $d \le 1$.
- `Papers.«arxiv-2208.05223».noncommManinWitness`,
  `Papers.«arxiv-2208.05223».isManin_noncommManinWitness`,
  `Papers.«arxiv-2208.05223».noncommManinWitness_entries_not_comm`,
  `Papers.«arxiv-2208.05223».modularInner_noncommManinWitness_self`,
  `Papers.«arxiv-2208.05223».modularInner_noncommManinWitness_offDiag_ne_zero`,
  `Papers.«arxiv-2208.05223».isUnit_colDet_noncommManinWitness`,
  `Papers.«arxiv-2208.05223».sq_norm_matrixModHom_noncommManinWitness`,
  `Papers.«arxiv-2208.05223».riesz_lower_bound_noncommManinWitness`,
  `Papers.«arxiv-2208.05223».exists_noncomm_manin_fin_two_witness`,
  `Papers.«arxiv-2208.05223».exists_comm_unit_col_fin_two_witness`: non-degenerate $2 \times 2$
  noncommutative Manin witness over `CStarMatrix (Fin 2) (Fin 2) ℂ` and commutative witness over
  $\mathbb{C}$.

## Source correspondence

`RESTRICTED.tex` (`arXiv:2208.05223v1`), Section 1:
- Conjecture 1.2 (`\label{RC}`, lines 117–128):
  `commModularBourgainTzafririConjectureFor_complex`, `exists_comm_unit_col_fin_two_witness`.
- Conjecture 1.3 (`\label{NRC}`, lines 130–141):
  `exists_manin_unit_col_matrixMulVecCLM_not_left_linear`,
  `noncommModularBourgainTzafririConjectureFor_complex`,
  `noncommModularBourgainTzafririMulVecConjectureFor_complex`,
  `exists_finset_modular_restricted_invertibility_of_le_one`,
  `exists_noncomm_manin_fin_two_witness`.
- Remark 1.4(ii) (lines 142–147):
  `wstarAlgebra_complex`, `wstarAlgebra_and_noncommModularBT_complex`.

## Formalization notes

- **Left $\mathcal{A}$-linearity in Conjecture 1.3 (`\label{NRC}`, line 140)**:
  `exists_manin_unit_col_matrixMulVecCLM_not_left_linear` exhibits an explicit $1 \times 1$
  unitary Manin matrix over `CStarMatrix (Fin 2) (Fin 2) ℂ` for which left matrix-vector
  multiplication $x \mapsto M x$ fails left $\mathcal{A}$-linearity whereas `matrixModHom M` is
  left $\mathcal{A}$-linear. See `Papers/arxiv-2208.05223/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder Matrix WithCStarModule

namespace Papers.arxiv_2208_05223

/-! ### 1. Pauli Matrix Building Blocks and Left-Linearity Analysis on `M₂(ℂ)` -/

section PauliAndLeftLinearity

/-- Self-adjoint Pauli swap unitary `[[0, 1], [1, 0]]` in the noncommutative unital $C^*$-algebra
`CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
def pauliSwapCStar : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1)

/-- Definitional formula for `pauliSwapCStar`. -/
theorem pauliSwapCStar_def :
    pauliSwapCStar =
      CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1) :=
  rfl

/-- Entrywise evaluation of `pauliSwapCStar`. -/
@[simp, grind =]
theorem pauliSwapCStar_apply (i j : Fin 2) :
    pauliSwapCStar i j = if i = j then (0 : ℂ) else 1 :=
  rfl

/-- `pauliSwapCStar` is self-adjoint in `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
@[simp]
theorem star_pauliSwapCStar : star pauliSwapCStar = pauliSwapCStar := by
  ext i j
  rw [CStarMatrix.star_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- `pauliSwapCStar` is involutive: `pauliSwapCStar * pauliSwapCStar = 1`. -/
@[simp]
theorem pauliSwapCStar_mul_self : pauliSwapCStar * pauliSwapCStar = 1 := by
  ext i k
  rw [CStarMatrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases k <;> simp

/-- `pauliSwapCStar` is a unit in `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
theorem isUnit_pauliSwapCStar : IsUnit pauliSwapCStar :=
  ⟨⟨pauliSwapCStar, pauliSwapCStar, pauliSwapCStar_mul_self, pauliSwapCStar_mul_self⟩, rfl⟩

/-- Self-adjoint Pauli phase unitary `[[1, 0], [0, -1]]` in `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
def pauliPhaseCStar : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix
    (Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then 1 else -1) else 0)

/-- Definitional formula for `pauliPhaseCStar`. -/
theorem pauliPhaseCStar_def :
    pauliPhaseCStar =
      CStarMatrix.ofMatrix
        (Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then 1 else -1) else 0) :=
  rfl

/-- Entrywise evaluation of `pauliPhaseCStar`. -/
@[simp, grind =]
theorem pauliPhaseCStar_apply (i j : Fin 2) :
    pauliPhaseCStar i j = if i = j then (if i = 0 then (1 : ℂ) else -1) else 0 :=
  rfl

/-- `pauliPhaseCStar` is self-adjoint in `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
@[simp]
theorem star_pauliPhaseCStar : star pauliPhaseCStar = pauliPhaseCStar := by
  ext i j
  rw [CStarMatrix.star_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- `pauliPhaseCStar` is involutive: `pauliPhaseCStar * pauliPhaseCStar = 1`. -/
@[simp]
theorem pauliPhaseCStar_mul_self : pauliPhaseCStar * pauliPhaseCStar = 1 := by
  ext i k
  rw [CStarMatrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases k <;> simp

/-- `pauliPhaseCStar` is a unit in `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
theorem isUnit_pauliPhaseCStar : IsUnit pauliPhaseCStar :=
  ⟨⟨pauliPhaseCStar, pauliPhaseCStar, pauliPhaseCStar_mul_self, pauliPhaseCStar_mul_self⟩, rfl⟩

/-- `pauliPhaseCStar` and `pauliSwapCStar` do not commute in `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
theorem pauliPhaseCStar_mul_pauliSwapCStar_ne :
    pauliPhaseCStar * pauliSwapCStar ≠ pauliSwapCStar * pauliPhaseCStar := by
  intro h
  have hentry : (pauliPhaseCStar * pauliSwapCStar) 0 1 =
      (pauliSwapCStar * pauliPhaseCStar) 0 1 := by rw [h]
  rw [CStarMatrix.mul_apply, CStarMatrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at hentry
  simp at hentry
  norm_num at hentry

/-- Over the noncommutative unital $C^*$-algebra `A = CStarMatrix (Fin 2) (Fin 2) ℂ` (`d = 1`),
there exists a `1 × 1` Manin matrix `M` with unit modular column self-inner product and invertible
column-ordered Manin determinant such that `matrixMulVecCLM M` and `matrixModHom M` agree on the
canonical basis `stdBasis A`, `matrixModHom M` commutes with left `A`-scalar multiplication, and
`matrixMulVecCLM M (a • x) ≠ a • matrixMulVecCLM M x` for explicit `a : A` and
`x : C⋆ᵐᵒᵈ(A, Fin 1 → A)`. -/
theorem exists_manin_unit_col_matrixMulVecCLM_not_left_linear :
    ∃ (M : Matrix (Fin 1) (Fin 1) (CStarMatrix (Fin 2) (Fin 2) ℂ))
      (a : CStarMatrix (Fin 2) (Fin 2) ℂ)
      (x : C⋆ᵐᵒᵈ(CStarMatrix (Fin 2) (Fin 2) ℂ, Fin 1 → CStarMatrix (Fin 2) (Fin 2) ℂ)),
      M.IsManin ∧
      (∀ j : Fin 1,
        modularInner (matrixMulVecCLM M (stdBasis _ j))
          (matrixMulVecCLM M (stdBasis _ j)) = 1) ∧
      (∀ j : Fin 1,
        matrixMulVecCLM M (stdBasis _ j) = matrixModHom M (stdBasis _ j)) ∧
      IsUnit M.colDet ∧
      matrixMulVecCLM M (a • x) ≠ a • matrixMulVecCLM M x ∧
      matrixModHom M (a • x) = a • matrixModHom M x := by
  let A := CStarMatrix (Fin 2) (Fin 2) ℂ
  let M : Matrix (Fin 1) (Fin 1) A := Matrix.of fun _ _ ↦ pauliSwapCStar
  let a : A := CStarMatrix.ofMatrix (Matrix.single 0 0 1)
  let x : C⋆ᵐᵒᵈ(A, Fin 1 → A) := stdBasis A 0
  refine ⟨M, a, x, Matrix.isManin_of_subsingleton_rows M, fun j ↦ ?_, fun j ↦ ?_, ?_, ?_,
    matrixModHom_smul_left M a x⟩
  · fin_cases j
    rw [matrixMulVecCLM_stdBasis, modularInner_matrixCol, Fin.sum_univ_one]
    simp [M]
  · rw [matrixMulVecCLM_stdBasis, matrixModHom_stdBasis]
  · rw [Matrix.colDet_fin_one]
    exact isUnit_pauliSwapCStar
  · intro heq
    have h0 : matrixMulVecCLM M (a • x) 0 = (a • matrixMulVecCLM M x) 0 :=
      congrFun (congrArg (WithCStarModule.equiv A (Fin 1 → A)) heq) 0
    rw [matrixMulVecCLM_apply, stdMod_smul_apply, matrixMulVecCLM_apply, Fin.sum_univ_one,
      Fin.sum_univ_one, stdMod_smul_apply] at h0
    have hx0 : x 0 = 1 := by simp [x, stdBasis_apply]
    rw [hx0, mul_one, mul_one] at h0
    have h10 : (M 0 0 * a) 1 0 = (a * M 0 0) 1 0 := by rw [h0]
    rw [CStarMatrix.mul_apply, CStarMatrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h10
    simp [M, a, Matrix.single] at h10

end PauliAndLeftLinearity

/-! ### 2. Unconditional Base Cases (`A = ℂ` and `d ≤ 1`) -/

section UnconditionalBaseCases

/-- At `A = ℂ`, `UnrestrictedNoncommModularBTConjectureFor ℂ` holds unconditionally in Lean with
standard axioms (with explicit Spielman–Srivastava constants `A₀ = 1 / 4` and `c = 1 / 32`). -/
theorem unrestrictedNoncommModularBTConjectureFor_complex :
    UnrestrictedNoncommModularBTConjectureFor ℂ := by
  refine ⟨1 / 4, by norm_num, 1 / 32, by norm_num, fun d M hunit ↦ ?_⟩
  let T : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d) :=
    stdModComplexCLMEquiv d d (matrixModHom M)
  have hT_col (j : Fin d) :
      T (EuclideanSpace.single j 1) = stdModComplexEquiv d (matrixModHom M (stdBasis ℂ j)) := by
    simp [T]
  have hT_unit (j : Fin d) : ‖T (EuclideanSpace.single j 1)‖ = 1 := by
    have hsq_c : ((‖T (EuclideanSpace.single j 1)‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      rw [hT_col, ← modularInner_self_eq_norm_sq_complex, hunit j, Complex.ofReal_one]
    have hsq : ‖T (EuclideanSpace.single j 1)‖ ^ 2 = 1 := Complex.ofReal_injective hsq_c
    nlinarith [norm_nonneg (T (EuclideanSpace.single j 1))]
  obtain ⟨σ, hcard, hriesz⟩ := T.exists_finset_restricted_invertibility hT_unit
  have hT_norm : ‖T‖ = ‖matrixModHom M‖ := norm_stdModComplexCLMEquiv (matrixModHom M)
  refine ⟨σ, by rwa [← hT_norm], fun a ↦ ?_⟩
  have hlhs :
      (1 / 4 : ℝ) • ∑ j ∈ σ, a j * star (a j) =
        (((1 / 4 : ℝ) * ∑ j ∈ σ, ‖a j‖ ^ 2 : ℝ) : ℂ) := by
    have hsum : (∑ j ∈ σ, a j * star (a j)) = ((∑ j ∈ σ, ‖a j‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simpa [Complex.star_def] using RCLike.mul_conj (a j)
    rw [hsum, Complex.real_smul, Complex.ofReal_mul]
  have hvec :
      stdModComplexEquiv d (∑ j ∈ σ, a j • matrixModHom M (stdBasis ℂ j)) =
        ∑ j ∈ σ, a j • T (EuclideanSpace.single j 1) := by
    ext k
    simp [hT_col]
  have hrhs :
      modularInner (∑ j ∈ σ, a j • matrixModHom M (stdBasis ℂ j))
          (∑ k ∈ σ, a k • matrixModHom M (stdBasis ℂ k)) =
        ((‖∑ j ∈ σ, a j • T (EuclideanSpace.single j 1)‖ ^ 2 : ℝ) : ℂ) := by
    rw [modularInner_self_eq_norm_sq_complex, hvec]
  rw [hlhs, hrhs]
  exact Complex.real_le_real.mpr (hriesz a)

/-- Unconditional proof of `NoncommModularBourgainTzafririConjectureFor ℂ` in Lean with standard
axioms. -/
theorem noncommModularBourgainTzafririConjectureFor_complex :
    NoncommModularBourgainTzafririConjectureFor ℂ :=
  noncommModularBourgainTzafririConjectureFor_of_unrestricted
    unrestrictedNoncommModularBTConjectureFor_complex

/-- Unconditional proof of `CommModularBourgainTzafririConjectureFor ℂ` in Lean with standard
axioms. -/
theorem commModularBourgainTzafririConjectureFor_complex :
    CommModularBourgainTzafririConjectureFor ℂ :=
  (noncommModularBourgainTzafririConjectureFor_iff_comm (A := ℂ)).mp
    noncommModularBourgainTzafririConjectureFor_complex

/-- Unconditional proof of `NoncommModularBourgainTzafririMulVecConjectureFor ℂ` in Lean with
standard axioms. -/
theorem noncommModularBourgainTzafririMulVecConjectureFor_complex :
    NoncommModularBourgainTzafririMulVecConjectureFor ℂ :=
  (noncommModularBourgainTzafririMulVecConjectureFor_iff_comm (A := ℂ)).mpr
    commModularBourgainTzafririConjectureFor_complex

/-- `ℂ` is a unital $W^*$-algebra (`WStarAlgebra ℂ`) with predual `ℂ` witnessed by the Riesz
representation conjugate-linear isometric isomorphism `(InnerProductSpace.toDual ℂ ℂ).symm`. -/
theorem wstarAlgebra_complex : WStarAlgebra ℂ where
  exists_predual :=
    ⟨ℂ, inferInstance, inferInstance, inferInstance, ⟨(InnerProductSpace.toDual ℂ ℂ).symm⟩⟩

/-- Joint non-vacuity witness for `WStarModularBourgainTzafririConjecture` at `A = ℂ`: `ℂ` is a
$W^*$-algebra satisfying `NoncommModularBourgainTzafririConjectureFor ℂ`. -/
theorem wstarAlgebra_and_noncommModularBT_complex :
    WStarAlgebra ℂ ∧ NoncommModularBourgainTzafririConjectureFor ℂ :=
  ⟨wstarAlgebra_complex, noncommModularBourgainTzafririConjectureFor_complex⟩

/-- Over any unital $C^*$-algebra `A` and any dimension `d ≤ 1`, every `d × d` matrix `M` with unit
modular columns is automatically a Manin matrix and satisfies modular restricted invertibility on
`σ = Finset.univ` with optimal constants `A₀ = 1` and `c = 1`. -/
theorem exists_finset_modular_restricted_invertibility_of_le_one {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {d : ℕ} (hd : d ≤ 1) (M : Matrix (Fin d) (Fin d) A)
    (hunit : ∀ j : Fin d,
      modularInner (matrixModHom M (stdBasis A j)) (matrixModHom M (stdBasis A j)) = 1) :
    M.IsManin ∧
      ∃ σ : Finset (Fin d),
        (1 : ℝ) * (d : ℝ) / ‖matrixModHom M‖ ^ 2 ≤ (σ.card : ℝ) ∧
        ∀ a : Fin d → A,
          (1 : ℝ) • ∑ j ∈ σ, a j * star (a j) ≤
            modularInner (∑ j ∈ σ, a j • matrixModHom M (stdBasis A j))
              (∑ k ∈ σ, a k • matrixModHom M (stdBasis A k)) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
  · refine ⟨Matrix.isManin_of_subsingleton_rows M, ∅, by simp, fun a ↦ ?_⟩
    simp
  · refine ⟨Matrix.isManin_of_subsingleton_rows M, Finset.univ, ?_, fun a ↦ ?_⟩
    · simp only [Nat.cast_one, one_mul, Finset.card_univ, Fintype.card_fin]
      rcases subsingleton_or_nontrivial A with hsub | hnontriv
      · have hsubM : Subsingleton C⋆ᵐᵒᵈ(A, Fin 1 → A) :=
          (WithCStarModule.equiv A (Fin 1 → A)).injective.subsingleton
        have hzero : matrixModHom M = 0 := Subsingleton.elim _ _
        simp [hzero]
      · have h1 : 1 ≤ ‖matrixModHom M‖ := one_le_norm_matrixModHom_of_unit_col M (hunit 0)
        have hsq : 1 ≤ ‖matrixModHom M‖ ^ 2 := by nlinarith
        exact div_le_one_of_le₀ hsq (sq_nonneg _)
    · rw [one_smul, Fin.sum_univ_one, Fin.sum_univ_one, modularInner_smul_left,
        modularInner_smul_right, hunit 0, one_mul]

end UnconditionalBaseCases

/-! ### 3. Non-Degenerate `2 × 2` Noncommutative Manin Witness over `M₂(ℂ)` -/

section NoncommManinWitness

/-- Concrete `2 × 2` upper-triangular Manin matrix
`[[pauliPhaseCStar, (3 / 5 : ℝ) • pauliSwapCStar], [0, (4 / 5 : ℝ) • 1]]` over the noncommutative
unital $C^*$-algebra `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
noncomputable def noncommManinWitness :
    Matrix (Fin 2) (Fin 2) (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => pauliPhaseCStar
    | 0, 1 => (3 / 5 : ℝ) • pauliSwapCStar
    | 1, 0 => 0
    | 1, 1 => (4 / 5 : ℝ) • 1

/-- Definitional formula for `noncommManinWitness`. -/
theorem noncommManinWitness_def :
    noncommManinWitness =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => pauliPhaseCStar
        | 0, 1 => (3 / 5 : ℝ) • pauliSwapCStar
        | 1, 0 => 0
        | 1, 1 => (4 / 5 : ℝ) • 1 :=
  rfl

/-- Entrywise evaluation of `noncommManinWitness`. -/
@[simp, grind =]
theorem noncommManinWitness_apply (i j : Fin 2) :
    noncommManinWitness i j =
      match i, j with
      | 0, 0 => pauliPhaseCStar
      | 0, 1 => (3 / 5 : ℝ) • pauliSwapCStar
      | 1, 0 => 0
      | 1, 1 => (4 / 5 : ℝ) • 1 :=
  rfl

/-- `noncommManinWitness` is a Manin matrix over `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
theorem isManin_noncommManinWitness : noncommManinWitness.IsManin := by
  rw [Matrix.isManin_iff]
  refine ⟨fun i k j ↦ ?_, fun i k j l ↦ ?_⟩
  · fin_cases i <;> fin_cases k <;> fin_cases j <;> simp [smul_smul, mul_comm]
  · fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;> simp [smul_smul, mul_comm]

/-- The top-row entries of `noncommManinWitness` do not commute in
`CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
theorem noncommManinWitness_entries_not_comm :
    noncommManinWitness 0 0 * noncommManinWitness 0 1 ≠
      noncommManinWitness 0 1 * noncommManinWitness 0 0 := by
  simp only [noncommManinWitness_apply, CStarMatrix.mul_smul, CStarMatrix.smul_mul]
  intro h
  have hcancel : pauliPhaseCStar * pauliSwapCStar = pauliSwapCStar * pauliPhaseCStar := by
    calc pauliPhaseCStar * pauliSwapCStar
        = (1 : ℝ) • (pauliPhaseCStar * pauliSwapCStar) := (one_smul _ _).symm
      _ = (5 / 3 : ℝ) • ((3 / 5 : ℝ) • (pauliPhaseCStar * pauliSwapCStar)) := by
          rw [smul_smul]; norm_num
      _ = (5 / 3 : ℝ) • ((3 / 5 : ℝ) • (pauliSwapCStar * pauliPhaseCStar)) := by rw [h]
      _ = pauliSwapCStar * pauliPhaseCStar := by rw [smul_smul]; norm_num
  exact pauliPhaseCStar_mul_pauliSwapCStar_ne hcancel

/-- Both columns of `noncommManinWitness` have unit modular self-inner product `1` in
`CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
theorem modularInner_noncommManinWitness_self (j : Fin 2) :
    modularInner
        (matrixModHom noncommManinWitness (stdBasis (CStarMatrix (Fin 2) (Fin 2) ℂ) j))
        (matrixModHom noncommManinWitness (stdBasis (CStarMatrix (Fin 2) (Fin 2) ℂ) j)) = 1 := by
  rw [matrixModHom_stdBasis, modularInner_matrixCol, Fin.sum_univ_two]
  fin_cases j
  · simp
  · simp only [Fin.isValue, noncommManinWitness_apply, star_smul, star_trivial,
      star_pauliSwapCStar, star_one, CStarMatrix.mul_smul, CStarMatrix.smul_mul, smul_smul,
      pauliSwapCStar_mul_self, mul_one, ← add_smul]
    norm_num

/-- The columns of `noncommManinWitness` are not modularly orthogonal:
`modularInner (matrixModHom noncommManinWitness e₀) (matrixModHom noncommManinWitness e₁) ≠ 0`. -/
theorem modularInner_noncommManinWitness_offDiag_ne_zero :
    modularInner
        (matrixModHom noncommManinWitness (stdBasis (CStarMatrix (Fin 2) (Fin 2) ℂ) 0))
        (matrixModHom noncommManinWitness (stdBasis (CStarMatrix (Fin 2) (Fin 2) ℂ) 1)) ≠ 0 := by
  rw [matrixModHom_stdBasis, matrixModHom_stdBasis, modularInner_matrixCol, Fin.sum_univ_two]
  simp only [Fin.isValue, noncommManinWitness_apply, star_smul, star_trivial, star_pauliSwapCStar,
    star_one, CStarMatrix.mul_smul, zero_mul, add_zero]
  intro h
  have h01 : ((3 / 5 : ℝ) • (pauliPhaseCStar * pauliSwapCStar)) 0 1 = 0 := by rw [h]; rfl
  rw [CStarMatrix.smul_apply, CStarMatrix.mul_apply, Fin.sum_univ_two] at h01
  simp [Complex.real_smul] at h01

/-- The column-ordered Manin determinant of `noncommManinWitness` equals
`(4 / 5 : ℝ) • pauliPhaseCStar` and is invertible in `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
theorem isUnit_colDet_noncommManinWitness : IsUnit noncommManinWitness.colDet := by
  have hdet : noncommManinWitness.colDet = (4 / 5 : ℝ) • pauliPhaseCStar := by
    rw [Matrix.colDet_fin_two]
    simp
  rw [hdet]
  have hmul1 : ((4 / 5 : ℝ) • pauliPhaseCStar) * ((5 / 4 : ℝ) • pauliPhaseCStar) = 1 := by
    rw [CStarMatrix.mul_smul, CStarMatrix.smul_mul, smul_smul, pauliPhaseCStar_mul_self]
    norm_num
  have hmul2 : ((5 / 4 : ℝ) • pauliPhaseCStar) * ((4 / 5 : ℝ) • pauliPhaseCStar) = 1 := by
    rw [CStarMatrix.mul_smul, CStarMatrix.smul_mul, smul_smul, pauliPhaseCStar_mul_self]
    norm_num
  exact ⟨⟨(4 / 5 : ℝ) • pauliPhaseCStar, (5 / 4 : ℝ) • pauliPhaseCStar, hmul1, hmul2⟩, rfl⟩

private lemma norm_real_smul_cstarMatrix {r : ℝ} (hr : 0 ≤ r)
    (x : CStarMatrix (Fin 2) (Fin 2) ℂ) : ‖r • x‖ = r * ‖x‖ := by
  have heq : r • x = (r : ℂ) • x := by
    ext i j
    simp [Complex.real_smul]
  rw [heq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr]

private lemma mul_pauliPhaseCStar_star_self (y : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    (y * pauliPhaseCStar) * star (y * pauliPhaseCStar) = y * star y := by
  calc (y * pauliPhaseCStar) * star (y * pauliPhaseCStar)
      = y * (pauliPhaseCStar * pauliPhaseCStar) * star y := by
          rw [star_mul, star_pauliPhaseCStar]
          simp only [mul_assoc]
    _ = y * star y := by rw [pauliPhaseCStar_mul_self, mul_one]

private lemma mul_pauliSwapCStar_star_self (y : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    (y * pauliSwapCStar) * star (y * pauliSwapCStar) = y * star y := by
  calc (y * pauliSwapCStar) * star (y * pauliSwapCStar)
      = y * (pauliSwapCStar * pauliSwapCStar) * star y := by
          rw [star_mul, star_pauliSwapCStar]
          simp only [mul_assoc]
    _ = y * star y := by rw [pauliSwapCStar_mul_self, mul_one]

private lemma noncomm_star_quad_identities (p q : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    ((p + (3 / 5 : ℝ) • q) * star (p + (3 / 5 : ℝ) • q) + (16 / 25 : ℝ) • (q * star q) =
      (2 / 5 : ℝ) • (p * star p + q * star q) +
        (3 / 5 : ℝ) • ((p + q) * star (p + q))) ∧
    ((p + (3 / 5 : ℝ) • q) * star (p + (3 / 5 : ℝ) • q) + (16 / 25 : ℝ) • (q * star q) +
        (3 / 5 : ℝ) • ((p - q) * star (p - q)) =
      (8 / 5 : ℝ) • (p * star p + q * star q)) := by
  have h1 :
      (p + (3 / 5 : ℝ) • q) * star (p + (3 / 5 : ℝ) • q) + (16 / 25 : ℝ) • (q * star q) =
        (2 / 5 : ℝ) • (p * star p + q * star q) +
          (3 / 5 : ℝ) • ((p + q) * star (p + q)) := by
    have hp_split :
        p * star p = (2 / 5 : ℝ) • (p * star p) + (3 / 5 : ℝ) • (p * star p) := by
      rw [← add_smul]
      norm_num
    have hq_split :
        (3 / 5 * (3 / 5) : ℝ) • (q * star q) + (16 / 25 : ℝ) • (q * star q) =
          (2 / 5 : ℝ) • (q * star q) + (3 / 5 : ℝ) • (q * star q) := by
      rw [← add_smul, ← add_smul]
      norm_num
    simp only [star_add, star_smul, star_trivial, add_mul, mul_add, CStarMatrix.smul_mul,
      CStarMatrix.mul_smul, smul_add, smul_smul]
    calc p * star p + (3 / 5 : ℝ) • (q * star p) +
          ((3 / 5 : ℝ) • (p * star q) + (3 / 5 * (3 / 5) : ℝ) • (q * star q)) +
          (16 / 25 : ℝ) • (q * star q)
        = p * star p + ((3 / 5 : ℝ) • (q * star p) + (3 / 5 : ℝ) • (p * star q)) +
            ((3 / 5 * (3 / 5) : ℝ) • (q * star q) + (16 / 25 : ℝ) • (q * star q)) := by abel
      _ = ((2 / 5 : ℝ) • (p * star p) + (3 / 5 : ℝ) • (p * star p)) +
            ((3 / 5 : ℝ) • (q * star p) + (3 / 5 : ℝ) • (p * star q)) +
            ((2 / 5 : ℝ) • (q * star q) + (3 / 5 : ℝ) • (q * star q)) := by
            nth_rw 1 [hp_split]
            rw [hq_split]
      _ = (2 / 5 : ℝ) • (p * star p) + (2 / 5 : ℝ) • (q * star q) +
            ((3 / 5 : ℝ) • (p * star p) + (3 / 5 : ℝ) • (q * star p) +
              ((3 / 5 : ℝ) • (p * star q) + (3 / 5 : ℝ) • (q * star q))) := by abel
  refine ⟨h1, ?_⟩
  have hpar :
      (p + q) * star (p + q) + (p - q) * star (p - q) =
        (2 : ℝ) • (p * star p + q * star q) := by
    simp only [star_add, star_sub, add_mul, sub_mul, mul_add, mul_sub, two_smul]
    abel
  calc (p + (3 / 5 : ℝ) • q) * star (p + (3 / 5 : ℝ) • q) + (16 / 25 : ℝ) • (q * star q) +
        (3 / 5 : ℝ) • ((p - q) * star (p - q))
      = (2 / 5 : ℝ) • (p * star p + q * star q) +
          (3 / 5 : ℝ) • ((p + q) * star (p + q) + (p - q) * star (p - q)) := by
          rw [h1, add_assoc, ← smul_add]
    _ = (8 / 5 : ℝ) • (p * star p + q * star q) := by
          rw [hpar, smul_smul, ← add_smul]
          norm_num

/-- Exact squared operator norm `‖matrixModHom noncommManinWitness‖ ^ 2 = 8 / 5` on the standard
left Hilbert `M₂(ℂ)`-module `C⋆ᵐᵒᵈ(CStarMatrix (Fin 2) (Fin 2) ℂ, Fin 2 → _)`. -/
theorem sq_norm_matrixModHom_noncommManinWitness :
    ‖matrixModHom noncommManinWitness‖ ^ 2 = (8 / 5 : ℝ) := by
  have hquad (x : C⋆ᵐᵒᵈ(CStarMatrix (Fin 2) (Fin 2) ℂ, Fin 2 → CStarMatrix (Fin 2) (Fin 2) ℂ)) :
      modularInner (matrixModHom noncommManinWitness x) (matrixModHom noncommManinWitness x) +
        (3 / 5 : ℝ) •
          ((x 0 * pauliPhaseCStar - x 1 * pauliSwapCStar) *
            star (x 0 * pauliPhaseCStar - x 1 * pauliSwapCStar)) =
        (8 / 5 : ℝ) • modularInner x x := by
    set p : CStarMatrix (Fin 2) (Fin 2) ℂ := x 0 * pauliPhaseCStar
    set q : CStarMatrix (Fin 2) (Fin 2) ℂ := x 1 * pauliSwapCStar
    have hp : p * star p = x 0 * star (x 0) := mul_pauliPhaseCStar_star_self (x 0)
    have hq : q * star q = x 1 * star (x 1) := mul_pauliSwapCStar_star_self (x 1)
    have hy0 : matrixModHom noncommManinWitness x 0 = p + (3 / 5 : ℝ) • q := by
      rw [matrixModHom_apply, Fin.sum_univ_two]
      simp [p, q]
    have hy1 : matrixModHom noncommManinWitness x 1 = (4 / 5 : ℝ) • x 1 := by
      rw [matrixModHom_apply, Fin.sum_univ_two]
      simp
    have hy1_sq : matrixModHom noncommManinWitness x 1 *
        star (matrixModHom noncommManinWitness x 1) = (16 / 25 : ℝ) • (q * star q) := by
      rw [hy1, hq, star_smul, star_trivial, CStarMatrix.mul_smul, CStarMatrix.smul_mul, smul_smul]
      norm_num
    rw [modularInner_eq_sum, Fin.sum_univ_two, hy0, hy1_sq,
      (noncomm_star_quad_identities p q).2, hp, hq, modularInner_eq_sum, Fin.sum_univ_two]
  have hupper : ‖matrixModHom noncommManinWitness‖ ≤ √(8 / 5 : ℝ) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    have hrem_nn : 0 ≤ (3 / 5 : ℝ) •
        ((x 0 * pauliPhaseCStar - x 1 * pauliSwapCStar) *
          star (x 0 * pauliPhaseCStar - x 1 * pauliSwapCStar)) := by
      have hself : 0 ≤ (x 0 * pauliPhaseCStar - x 1 * pauliSwapCStar) *
          star (x 0 * pauliPhaseCStar - x 1 * pauliSwapCStar) := by
        simpa using star_mul_self_nonneg (star (x 0 * pauliPhaseCStar - x 1 * pauliSwapCStar))
      exact smul_nonneg (by norm_num) hself
    have hle_A : modularInner (matrixModHom noncommManinWitness x)
        (matrixModHom noncommManinWitness x) ≤ (8 / 5 : ℝ) • modularInner x x := by
      rw [← hquad x]
      exact le_add_of_nonneg_right hrem_nn
    have hnorm_le := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle_A (modularInner_self_nonneg _)
    rw [← norm_sq_eq_norm_modularInner_self, norm_real_smul_cstarMatrix (by norm_num),
      ← norm_sq_eq_norm_modularInner_self] at hnorm_le
    have hsqrt := Real.sqrt_le_sqrt hnorm_le
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hlower : √(8 / 5 : ℝ) ≤ ‖matrixModHom noncommManinWitness‖ := by
    let u : C⋆ᵐᵒᵈ(CStarMatrix (Fin 2) (Fin 2) ℂ, Fin 2 → CStarMatrix (Fin 2) (Fin 2) ℂ) :=
      (WithCStarModule.equiv (CStarMatrix (Fin 2) (Fin 2) ℂ)
        (Fin 2 → CStarMatrix (Fin 2) (Fin 2) ℂ)).symm ![pauliPhaseCStar, pauliSwapCStar]
    have hu0 : u 0 = pauliPhaseCStar := rfl
    have hu1 : u 1 = pauliSwapCStar := rfl
    have hnorm_one_A : ‖(1 : CStarMatrix (Fin 2) (Fin 2) ℂ)‖ = 1 := norm_one
    have hu_inner : modularInner u u = (2 : ℝ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) := by
      rw [modularInner_eq_sum, Fin.sum_univ_two, hu0, hu1, star_pauliPhaseCStar,
        star_pauliSwapCStar, pauliPhaseCStar_mul_self, pauliSwapCStar_mul_self, ← two_smul ℝ]
    have hu_sq : ‖u‖ ^ 2 = 2 := by
      rw [norm_sq_eq_norm_modularInner_self, hu_inner, norm_real_smul_cstarMatrix (by norm_num),
        hnorm_one_A, mul_one]
    have hu_norm : ‖u‖ = √2 := by rw [← hu_sq, Real.sqrt_sq (norm_nonneg _)]
    have hMu_inner : modularInner (matrixModHom noncommManinWitness u)
        (matrixModHom noncommManinWitness u) =
          (16 / 5 : ℝ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) := by
      have hq_u := hquad u
      rw [hu0, hu1, pauliPhaseCStar_mul_self, pauliSwapCStar_mul_self, sub_self, star_zero,
        mul_zero, smul_zero, add_zero, hu_inner, smul_smul] at hq_u
      simpa [show (8 / 5 : ℝ) * 2 = 16 / 5 by norm_num] using hq_u
    have hMu_sq : ‖matrixModHom noncommManinWitness u‖ ^ 2 = 16 / 5 := by
      rw [norm_sq_eq_norm_modularInner_self, hMu_inner, norm_real_smul_cstarMatrix (by norm_num),
        hnorm_one_A, mul_one]
    have hMu_norm : ‖matrixModHom noncommManinWitness u‖ = √(8 / 5 : ℝ) * √2 := by
      rw [← Real.sqrt_mul (by norm_num), show (8 / 5 : ℝ) * 2 = 16 / 5 by norm_num, ← hMu_sq,
        Real.sqrt_sq (norm_nonneg _)]
    have hle_op := (matrixModHom noncommManinWitness).le_opNorm u
    rw [hMu_norm, hu_norm] at hle_op
    exact le_of_mul_le_mul_right hle_op (Real.sqrt_pos.mpr zero_lt_two)
  rw [le_antisymm hupper hlower, Real.sq_sqrt (by norm_num)]

/-- Modular Riesz lower bound for `noncommManinWitness` on the full coordinate set
`Finset.univ : Finset (Fin 2)` with constant `2 / 5` in `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
theorem riesz_lower_bound_noncommManinWitness
    (a : Fin 2 → CStarMatrix (Fin 2) (Fin 2) ℂ) :
    (2 / 5 : ℝ) • ∑ j : Fin 2, a j * star (a j) ≤
      modularInner
        (∑ j : Fin 2,
          a j • matrixModHom noncommManinWitness
            (stdBasis (CStarMatrix (Fin 2) (Fin 2) ℂ) j))
        (∑ k : Fin 2,
          a k • matrixModHom noncommManinWitness
            (stdBasis (CStarMatrix (Fin 2) (Fin 2) ℂ) k)) := by
  let w : C⋆ᵐᵒᵈ(CStarMatrix (Fin 2) (Fin 2) ℂ, Fin 2 → CStarMatrix (Fin 2) (Fin 2) ℂ) :=
    ∑ j : Fin 2, a j • matrixModHom noncommManinWitness
      (stdBasis (CStarMatrix (Fin 2) (Fin 2) ℂ) j)
  let p : CStarMatrix (Fin 2) (Fin 2) ℂ := a 0 * pauliPhaseCStar
  let q : CStarMatrix (Fin 2) (Fin 2) ℂ := a 1 * pauliSwapCStar
  have hp : p * star p = a 0 * star (a 0) := mul_pauliPhaseCStar_star_self (a 0)
  have hq : q * star q = a 1 * star (a 1) := mul_pauliSwapCStar_star_self (a 1)
  have hw0 : w 0 = p + (3 / 5 : ℝ) • q := by
    simp [w, Fin.sum_univ_two, p, q]
  have hw1 : w 1 = (4 / 5 : ℝ) • a 1 := by
    simp [w, Fin.sum_univ_two]
  have hw1_sq : w 1 * star (w 1) = (16 / 25 : ℝ) • (q * star q) := by
    rw [hw1, hq, star_smul, star_trivial, CStarMatrix.mul_smul, CStarMatrix.smul_mul, smul_smul]
    norm_num
  change (2 / 5 : ℝ) • ∑ j : Fin 2, a j * star (a j) ≤ modularInner w w
  rw [modularInner_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two, hw0, hw1_sq,
    (noncomm_star_quad_identities p q).1, hp, hq]
  have hrem_nn : 0 ≤ (3 / 5 : ℝ) • ((p + q) * star (p + q)) := by
    have hself : 0 ≤ (p + q) * star (p + q) := by
      simpa using star_mul_self_nonneg (star (p + q))
    exact smul_nonneg (by norm_num) hself
  exact le_add_of_nonneg_right hrem_nn

/-- Joint non-vacuity witness for the noncommutative modular Bourgain–Tzafriri restricted
invertibility conjecture on `CStarMatrix (Fin 2) (Fin 2) ℂ` at `d = 2`: there exists a `2 × 2`
Manin matrix `M` with non-commuting entries, unit modular non-orthogonal columns, invertible
column-ordered Manin determinant, exact squared operator norm `‖matrixModHom M‖ ^ 2 = 8 / 5`, and
modular Riesz lower bound on `σ = Finset.univ` (`σ.card = 2`). -/
theorem exists_noncomm_manin_fin_two_witness :
    ∃ M : Matrix (Fin 2) (Fin 2) (CStarMatrix (Fin 2) (Fin 2) ℂ),
      M.IsManin ∧
      M 0 0 * M 0 1 ≠ M 0 1 * M 0 0 ∧
      (∀ j : Fin 2,
        modularInner (matrixModHom M (stdBasis _ j)) (matrixModHom M (stdBasis _ j)) = 1) ∧
      modularInner (matrixModHom M (stdBasis _ 0)) (matrixModHom M (stdBasis _ 1)) ≠ 0 ∧
      IsUnit M.colDet ∧
      ‖matrixModHom M‖ ^ 2 = (8 / 5 : ℝ) ∧
      ∃ σ : Finset (Fin 2),
        (1 / 32 : ℝ) * (2 : ℝ) / ‖matrixModHom M‖ ^ 2 ≤ (σ.card : ℝ) ∧
        (∀ a : Fin 2 → CStarMatrix (Fin 2) (Fin 2) ℂ,
          (2 / 5 : ℝ) • ∑ j ∈ σ, a j * star (a j) ≤
            modularInner (∑ j ∈ σ, a j • matrixModHom M (stdBasis _ j))
              (∑ k ∈ σ, a k • matrixModHom M (stdBasis _ k))) ∧
        σ.card = 2 := by
  refine ⟨noncommManinWitness, isManin_noncommManinWitness, noncommManinWitness_entries_not_comm,
    modularInner_noncommManinWitness_self, modularInner_noncommManinWitness_offDiag_ne_zero,
    isUnit_colDet_noncommManinWitness, sq_norm_matrixModHom_noncommManinWitness, Finset.univ, ?_,
    riesz_lower_bound_noncommManinWitness, by simp⟩
  rw [sq_norm_matrixModHom_noncommManinWitness]
  simp
  norm_num

/-- Joint non-vacuity witness for the commutative modular Bourgain–Tzafriri restricted
invertibility conjecture on `ℂ` at `d = 2`: the upper-triangular matrix
`!![(1 : ℂ), (3 / 5 : ℂ); 0, (4 / 5 : ℂ)]` has unit modular non-orthogonal columns, invertible
determinant, and modular Riesz lower bound on `σ = Finset.univ` (`σ.card = 2`) with constant
`A₀ = 2 / 5`. -/
theorem exists_comm_unit_col_fin_two_witness :
    ∃ M : Matrix (Fin 2) (Fin 2) ℂ,
      (∀ j : Fin 2,
        modularInner (matrixModHom M (stdBasis ℂ j)) (matrixModHom M (stdBasis ℂ j)) = 1) ∧
      modularInner (matrixModHom M (stdBasis ℂ 0)) (matrixModHom M (stdBasis ℂ 1)) ≠ 0 ∧
      IsUnit M.det ∧
      ∃ σ : Finset (Fin 2),
        (1 / 32 : ℝ) * (2 : ℝ) / ‖matrixModHom M‖ ^ 2 ≤ (σ.card : ℝ) ∧
        (∀ a : Fin 2 → ℂ,
          (2 / 5 : ℝ) • ∑ j ∈ σ, a j * star (a j) ≤
            modularInner (∑ j ∈ σ, a j • matrixModHom M (stdBasis ℂ j))
              (∑ k ∈ σ, a k • matrixModHom M (stdBasis ℂ k))) ∧
        σ.card = 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), (3 / 5 : ℂ); 0, (4 / 5 : ℂ)]
  have hunit : ∀ j : Fin 2,
      modularInner (matrixModHom M (stdBasis ℂ j)) (matrixModHom M (stdBasis ℂ j)) = 1 := by
    intro j
    rw [matrixModHom_stdBasis, modularInner_matrixCol, Fin.sum_univ_two]
    fin_cases j <;> simp [M]
    norm_num
  have hoff :
      modularInner (matrixModHom M (stdBasis ℂ 0)) (matrixModHom M (stdBasis ℂ 1)) ≠ 0 := by
    rw [matrixModHom_stdBasis, matrixModHom_stdBasis, modularInner_matrixCol, Fin.sum_univ_two]
    simp [M]
  have hdet : IsUnit M.det := by
    refine IsUnit.mk0 M.det ?_
    rw [Matrix.det_fin_two]
    simp [M]
  refine ⟨M, hunit, hoff, hdet, Finset.univ, ?_, fun a ↦ ?_, by simp⟩
  · have h1 : 1 ≤ ‖matrixModHom M‖ := one_le_norm_matrixModHom_of_unit_col M (hunit 0)
    have hsq : 1 ≤ ‖matrixModHom M‖ ^ 2 := by nlinarith
    have hdiv : (1 / 32 : ℝ) * (2 : ℝ) / ‖matrixModHom M‖ ^ 2 ≤ (1 / 32 : ℝ) * 2 / 1 :=
      div_le_div_of_nonneg_left (by norm_num) zero_lt_one hsq
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
    linarith
  · set p : ℂ := a 0
    set q : ℂ := a 1
    let w : C⋆ᵐᵒᵈ(ℂ, Fin 2 → ℂ) :=
      ∑ j : Fin 2, a j • matrixModHom M (stdBasis ℂ j)
    have hw0 : w 0 = p + (3 / 5 : ℂ) * q := by
      simp [w, Fin.sum_univ_two, M, p, q, mul_comm]
    have hw1 : w 1 = (4 / 5 : ℂ) * q := by
      simp [w, Fin.sum_univ_two, M, q, mul_comm]
    have hlhs :
        (2 / 5 : ℝ) • ∑ j : Fin 2, a j * star (a j) =
          (((2 / 5 : ℝ) * (‖p‖ ^ 2 + ‖q‖ ^ 2) : ℝ) : ℂ) := by
      rw [Fin.sum_univ_two]
      have hp : p * star p = ((‖p‖ ^ 2 : ℝ) : ℂ) := by
        simpa [Complex.star_def] using RCLike.mul_conj p
      have hq : q * star q = ((‖q‖ ^ 2 : ℝ) : ℂ) := by
        simpa [Complex.star_def] using RCLike.mul_conj q
      change (2 / 5 : ℝ) • (p * star p + q * star q) = _
      rw [hp, hq, ← Complex.ofReal_add, Complex.real_smul, Complex.ofReal_mul]
    have hrhs :
        modularInner w w =
          (((‖p + (3 / 5 : ℂ) * q‖ ^ 2 + (16 / 25 : ℝ) * ‖q‖ ^ 2 : ℝ)) : ℂ) := by
      rw [modularInner_eq_sum, Fin.sum_univ_two, hw0, hw1]
      have h0 : (p + (3 / 5 : ℂ) * q) * star (p + (3 / 5 : ℂ) * q) =
          ((‖p + (3 / 5 : ℂ) * q‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, RCLike.mul_conj]
        norm_cast
      have h1 : ((4 / 5 : ℂ) * q) * star ((4 / 5 : ℂ) * q) =
          (((16 / 25 : ℝ) * ‖q‖ ^ 2 : ℝ) : ℂ) := by
        have hq : q * star q = ((‖q‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, RCLike.mul_conj]
          norm_cast
        calc ((4 / 5 : ℂ) * q) * star ((4 / 5 : ℂ) * q)
            = ((4 / 5 : ℂ) * star (4 / 5 : ℂ)) * (q * star q) := by
                rw [star_mul]; ring
          _ = ((16 / 25 : ℝ) : ℂ) * ((‖q‖ ^ 2 : ℝ) : ℂ) := by
                rw [hq]; norm_num
          _ = (((16 / 25 : ℝ) * ‖q‖ ^ 2 : ℝ) : ℂ) := by
                rw [Complex.ofReal_mul]
      rw [h0, h1, ← Complex.ofReal_add]
    change (2 / 5 : ℝ) • ∑ j : Fin 2, a j * star (a j) ≤ modularInner w w
    rw [hlhs, hrhs]
    refine Complex.real_le_real.mpr ?_
    have hdiff :
        ‖p + (3 / 5 : ℂ) * q‖ ^ 2 + (16 / 25 : ℝ) * ‖q‖ ^ 2 -
          (2 / 5 : ℝ) * (‖p‖ ^ 2 + ‖q‖ ^ 2) =
          (3 / 5 : ℝ) * ((p.re + q.re) ^ 2 + (p.im + q.im) ^ 2) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im]
      norm_num
      ring
    have hnn : 0 ≤ (3 / 5 : ℝ) * ((p.re + q.re) ^ 2 + (p.im + q.im) ^ 2) := by
      positivity
    linarith

end NoncommManinWitness

end Papers.arxiv_2208_05223
