module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad A. Khasawneh, Mohammed F. Daqaq,
   "Response Behavior of Bi-stable Point Wave Energy Absorbers under Harmonic Wave Excitations",
   arXiv:2202.00351, https://arxiv.org/abs/2202.00351. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Eigensystem Realization Algorithm (ERA): Hankel Factorization and Balanced SVD Realization

Formalization of Appendix A (`\label{apndx: ERA}`) of Khasawneh and Daqaq (`arXiv:2202.00351v1`),
developing the discrete-time single-input single-output (SISO) linear time-invariant (LTI) impulse
response rollout, generalized block Hankel matrices and observability/controllability
factorizations, truncated singular value decomposition (SVD) balanced state-space realization,
exact similarity and Gramian balancing theorems, and concrete `Fin 2` non-diagonal realization
witnesses under standard Lean axioms.

## Main declarations

* Discrete-time SISO LTI rollout and unit-pulse response (`Papers.«arxiv-2202.00351»`):
  `discreteLtiTrajectory`, `discreteLtiOutput`, `unitPulse`, `ltiImpulse`,
  `discreteLtiTrajectory_unitPulse`, `dotProduct_discreteLtiTrajectory_unitPulse`,
  `discreteLtiOutput_unitPulse`.
* Generalized Hankel, observability, and controllability matrices (`Papers.«arxiv-2202.00351»`):
  `hankelMatrix`, `eraObservability`, `eraControllability`, `transpose_hankelMatrix`,
  `transpose_eraObservability`, `transpose_eraControllability`, `hankelMatrix_ltiImpulse_eq`.
* Truncated-SVD balanced ERA realization (`Papers.«arxiv-2202.00351»`):
  `eraDiagSqrt`, `eraDiagInvSqrt`, `eraRealizedA`, `eraRealizedB`, `eraRealizedC`,
  `eraDiagSqrt_mul_eraDiagSqrt`, `eraDiagInvSqrt_mul_eraDiagSqrt`,
  `eraDiagSqrt_mul_eraDiagInvSqrt`, `eraDiagSqrt_mul_eraRealizedA_mul_eraDiagSqrt`,
  `truncateCompactSVD`, `sum_sq_sub_truncateCompactSVD_eval`,
  `isCompactSVD_truncateCompactSVD_of_tail_zero`.
* State-space similarity, Gramian balance, and impulse-response reproduction
  (`Papers.«arxiv-2202.00351»`): `eraLeftTransform`, `eraRightTransform`,
  `eraLeftTransform_mul_eraRightTransform`, `eraRealizedA_eq_transform`,
  `eraRealizedB_eq_transform`, `eraRealizedC_eq_transform`,
  `eraRightTransform_mul_eraLeftTransform`, `eraRealizedA_pow_eq_transform`,
  `ltiImpulse_eraRealized_eq`, `ltiImpulse_eraRealized_eq_of_eq`,
  `eraObservability_eraRealized_eq`, `eraControllability_eraRealized_eq`,
  `eraObservability_eraRealized_gram`, `eraControllability_eraRealized_gram`,
  `ltiImpulse_eraRealized_zero`, `ltiImpulse_eraRealized_one_eq_proj`,
  `ltiImpulse_eraRealized_one_of_proj_eq`, `ltiImpulse_eraRealized_one_of_square`.
* Concrete `Fin 2` non-diagonal realization and sharpness witnesses (`Papers.«arxiv-2202.00351»`):
  `eraWitnessA`, `eraWitnessB`, `eraWitnessC`, `eraWitnessA_offDiag_ne_zero`,
  `ltiImpulse_eraWitness_apply`, `exists_eraRealized_witness_fin_two`,
  `exists_not_eraLeftTransform_mul_eraRightTransform_fin_two`.

## Source correspondence

Corresponds to `main.tex`, Appendix A (`\label{apndx: ERA}`):
* Discrete-time state-space model and unit pulse input: `discreteLtiTrajectory`,
  `discreteLtiOutput`, `unitPulse`.
* Equation `\label{impusledata2}` ($h_k^\delta = \mathbf{C}\mathbf{A}^k\mathbf{B}$): `ltiImpulse`,
  `discreteLtiTrajectory_unitPulse`, `dotProduct_discreteLtiTrajectory_unitPulse`,
  `discreteLtiOutput_unitPulse`.
* Equations `\label{Hankel1}`, `\label{Hankel2}`, and `\label{ReducedHankel}`
  ($\mathbf{H}_{r \times s}(g) = \mathcal{O}\mathbf{A}_r^g\mathcal{C}$): `hankelMatrix`,
  `eraObservability`, `eraControllability`, `hankelMatrix_ltiImpulse_eq`.
* Truncated SVD of $\mathbf{H}_{r \times s}(0)$ and balanced observability/controllability split
  ($\mathcal{O} = \tilde{\mathbf{U}}\tilde{\Sigma}^{1/2}$,
  $\mathcal{C} = \tilde{\Sigma}^{1/2}\tilde{\mathbf{V}}^T$): `truncateCompactSVD`,
  `sum_sq_sub_truncateCompactSVD_eval`, `isCompactSVD_truncateCompactSVD_of_tail_zero`,
  `eraDiagSqrt`, `eraDiagInvSqrt`, `eraObservability_eraRealized_eq`,
  `eraControllability_eraRealized_eq`, `eraObservability_eraRealized_gram`,
  `eraControllability_eraRealized_gram`.
* Balanced state-space realization formulas for $\mathbf{A}_r$, $\mathbf{B}_r$, and $\mathbf{C}_r$
  and impulse-response reproduction $h_k^\delta = \mathbf{C}_r \mathbf{A}_r^k \mathbf{B}_r$:
  `eraRealizedA`, `eraRealizedB`, `eraRealizedC`,
  `eraDiagSqrt_mul_eraRealizedA_mul_eraDiagSqrt`, `eraLeftTransform`, `eraRightTransform`,
  `eraLeftTransform_mul_eraRightTransform`, `eraRightTransform_mul_eraLeftTransform`,
  `eraRealizedA_eq_transform`, `eraRealizedB_eq_transform`, `eraRealizedC_eq_transform`,
  `ltiImpulse_eraRealized_eq`, `ltiImpulse_eraRealized_eq_of_eq`,
  `ltiImpulse_eraRealized_zero`, `ltiImpulse_eraRealized_one_eq_proj`,
  `ltiImpulse_eraRealized_one_of_proj_eq`, `ltiImpulse_eraRealized_one_of_square`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2202_00351

/-! ### 1. Discrete-Time SISO LTI System and Unit-Pulse Response -/

section DiscreteLti

/-- State trajectory `x : ℕ → (Fin n → R)` of a discrete-time single-input linear time-invariant
system `x_{k+1} = A *ᵥ x_k + u_k • B` starting from initial state `x₀` under scalar input `u`. -/
def discreteLtiTrajectory {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (B x₀ : Fin n → R) (u : ℕ → R) : ℕ → (Fin n → R)
  | 0 => x₀
  | k + 1 => A *ᵥ discreteLtiTrajectory A B x₀ u k + u k • B

/-- Definitional recursion characterization of `discreteLtiTrajectory`. -/
theorem discreteLtiTrajectory_def {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (B x₀ : Fin n → R) (u : ℕ → R) :
    discreteLtiTrajectory A B x₀ u 0 = x₀ ∧
      ∀ k : ℕ, discreteLtiTrajectory A B x₀ u (k + 1) =
        A *ᵥ discreteLtiTrajectory A B x₀ u k + u k • B :=
  ⟨rfl, fun _ ↦ rfl⟩

/-- Initial state `k = 0` of `discreteLtiTrajectory`. -/
@[simp, grind =]
theorem discreteLtiTrajectory_zero {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (B x₀ : Fin n → R) (u : ℕ → R) :
    discreteLtiTrajectory A B x₀ u 0 = x₀ := rfl

/-- One-step state update of `discreteLtiTrajectory`. -/
@[simp, grind =]
theorem discreteLtiTrajectory_succ {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (B x₀ : Fin n → R) (u : ℕ → R) (k : ℕ) :
    discreteLtiTrajectory A B x₀ u (k + 1) =
      A *ᵥ discreteLtiTrajectory A B x₀ u k + u k • B := rfl

/-- Scalar output sequence `y_k = C ⬝ᵥ x_k + D * u_k` of a discrete-time SISO LTI system. -/
def discreteLtiOutput {n : ℕ} {R : Type*} [Semiring R]
    (C : Fin n → R) (D : R) (x : ℕ → (Fin n → R)) (u : ℕ → R) (k : ℕ) : R :=
  C ⬝ᵥ x k + D * u k

/-- Definitional expansion of `discreteLtiOutput`. -/
theorem discreteLtiOutput_def {n : ℕ} {R : Type*} [Semiring R]
    (C : Fin n → R) (D : R) (x : ℕ → (Fin n → R)) (u : ℕ → R) (k : ℕ) :
    discreteLtiOutput C D x u k = C ⬝ᵥ x k + D * u k := rfl

/-- Evaluation of `discreteLtiOutput` at step `k`. -/
@[simp, grind =]
theorem discreteLtiOutput_apply {n : ℕ} {R : Type*} [Semiring R]
    (C : Fin n → R) (D : R) (x : ℕ → (Fin n → R)) (u : ℕ → R) (k : ℕ) :
    discreteLtiOutput C D x u k = C ⬝ᵥ x k + D * u k := rfl

/-- Discrete-time unit pulse input `u_k^δ` equal to `1` at `k = 0` and `0` for `k ≥ 1`. -/
def unitPulse {R : Type*} [Zero R] [One R] (k : ℕ) : R :=
  if k = 0 then 1 else 0

/-- Definitional expansion of `unitPulse`. -/
theorem unitPulse_def {R : Type*} [Zero R] [One R] (k : ℕ) :
    unitPulse k = if k = 0 then (1 : R) else 0 := rfl

/-- At `k = 0`, `unitPulse` takes the value `1`. -/
@[simp, grind =]
theorem unitPulse_zero {R : Type*} [Zero R] [One R] :
    (unitPulse 0 : R) = 1 := rfl

/-- For every `k + 1 ≥ 1`, `unitPulse (k + 1)` vanishes. -/
@[simp, grind =]
theorem unitPulse_succ {R : Type*} [Zero R] [One R] (k : ℕ) :
    (unitPulse (k + 1) : R) = 0 := rfl

/-- Discrete-time SISO LTI impulse response (Markov parameter) `h_k^δ = C ⬝ᵥ (A ^ k *ᵥ B)`. -/
def ltiImpulse {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (B C : Fin n → R) (k : ℕ) : R :=
  C ⬝ᵥ (A ^ k *ᵥ B)

/-- Definitional expansion of `ltiImpulse`. -/
theorem ltiImpulse_def {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (B C : Fin n → R) (k : ℕ) :
    ltiImpulse A B C k = C ⬝ᵥ (A ^ k *ᵥ B) := rfl

/-- At `k = 0`, the impulse response reduces to `C ⬝ᵥ B`. -/
@[simp, grind =]
theorem ltiImpulse_zero {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (B C : Fin n → R) :
    ltiImpulse A B C 0 = C ⬝ᵥ B := by
  simp [ltiImpulse]

/-- One-step shift identity `ltiImpulse A B C (k + 1) = ltiImpulse A (A *ᵥ B) C k`. -/
theorem ltiImpulse_succ {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (B C : Fin n → R) (k : ℕ) :
    ltiImpulse A B C (k + 1) = ltiImpulse A (A *ᵥ B) C k := by
  simp [ltiImpulse, pow_succ, Matrix.mulVec_mulVec]

/-- Starting from `x₀ = 0`, the unit-pulse state trajectory satisfies `x (k + 1) = A ^ k *ᵥ B`
for every `k : ℕ`. -/
theorem discreteLtiTrajectory_unitPulse {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (B : Fin n → R) (k : ℕ) :
    discreteLtiTrajectory A B 0 unitPulse (k + 1) = A ^ k *ᵥ B := by
  induction k with
  | zero =>
    simp [discreteLtiTrajectory, unitPulse]
  | succ k ih =>
    rw [discreteLtiTrajectory_succ, ih, unitPulse_succ, zero_smul, add_zero,
      Matrix.mulVec_mulVec, ← pow_succ']

/-- Under unit-pulse excitation starting from `x₀ = 0`, the state readout `C ⬝ᵥ x (k + 1)`
equals `ltiImpulse A B C k = C ⬝ᵥ (A ^ k *ᵥ B)`. -/
theorem dotProduct_discreteLtiTrajectory_unitPulse {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (B C : Fin n → R) (k : ℕ) :
    C ⬝ᵥ discreteLtiTrajectory A B 0 unitPulse (k + 1) = ltiImpulse A B C k := by
  rw [discreteLtiTrajectory_unitPulse, ltiImpulse_def]

/-- Under unit-pulse excitation from `x₀ = 0`, the output `y_{k+1}` at step `k + 1` equals
`ltiImpulse A B C k` for any feedthrough scalar `D`. -/
theorem discreteLtiOutput_unitPulse {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (B C : Fin n → R) (D : R) (k : ℕ) :
    discreteLtiOutput C D (discreteLtiTrajectory A B 0 unitPulse) unitPulse (k + 1) =
      ltiImpulse A B C k := by
  rw [discreteLtiOutput_apply, dotProduct_discreteLtiTrajectory_unitPulse, unitPulse_succ,
    mul_zero, add_zero]

end DiscreteLti

/-! ### 2. Generalized Hankel, Observability, and Controllability Matrices -/

section HankelFactorization

/-- Generalized `r × s` Hankel matrix `H_{r × s}(g)` with `(i, j)` entry `h (g + i + j)`
generated by stacking time-shifted impulse response samples. -/
def hankelMatrix {R : Type*} (h : ℕ → R) (r s g : ℕ) : Matrix (Fin r) (Fin s) R :=
  Matrix.of fun i j ↦ h (g + i.1 + j.1)

/-- Definitional expansion of `hankelMatrix`. -/
theorem hankelMatrix_def {R : Type*} (h : ℕ → R) (r s g : ℕ) :
    hankelMatrix h r s g = Matrix.of fun i j ↦ h (g + i.1 + j.1) := rfl

/-- Entrywise evaluation of `hankelMatrix`. -/
@[simp, grind =]
theorem hankelMatrix_apply {R : Type*} (h : ℕ → R) (r s g : ℕ) (i : Fin r) (j : Fin s) :
    hankelMatrix h r s g i j = h (g + i.1 + j.1) := rfl

/-- Transposing `hankelMatrix h r s g` exchanges row and column dimensions `r` and `s`. -/
@[simp, grind =]
theorem transpose_hankelMatrix {R : Type*} (h : ℕ → R) (r s g : ℕ) :
    (hankelMatrix h r s g)ᵀ = hankelMatrix h s r g := by
  ext j i
  simp [Nat.add_right_comm]

/-- Generalized `r × n` observability matrix `𝒪` with observability index `r`, whose `i`-th row
is the row vector `C * A^i`, represented columnwise as `(Aᵀ ^ i.1) *ᵥ C`. -/
def eraObservability {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (C : Fin n → R) (r : ℕ) : Matrix (Fin r) (Fin n) R :=
  Matrix.of fun i ↦ Aᵀ ^ i.1 *ᵥ C

/-- Definitional expansion of `eraObservability`. -/
theorem eraObservability_def {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (C : Fin n → R) (r : ℕ) :
    eraObservability A C r = Matrix.of fun i ↦ Aᵀ ^ i.1 *ᵥ C := rfl

/-- Entrywise evaluation of `eraObservability`. -/
@[simp, grind =]
theorem eraObservability_apply {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (C : Fin n → R) (r : ℕ) (i : Fin r) (j : Fin n) :
    eraObservability A C r i j = (Aᵀ ^ i.1 *ᵥ C) j := rfl

/-- Generalized `n × s` controllability matrix `𝒞` with controllability index `s`, whose `j`-th
column is `A^j *ᵥ B`. -/
def eraControllability {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (B : Fin n → R) (s : ℕ) : Matrix (Fin n) (Fin s) R :=
  Matrix.of fun i j ↦ (A ^ j.1 *ᵥ B) i

/-- Definitional expansion of `eraControllability`. -/
theorem eraControllability_def {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (B : Fin n → R) (s : ℕ) :
    eraControllability A B s = Matrix.of fun i j ↦ (A ^ j.1 *ᵥ B) i := rfl

/-- Entrywise evaluation of `eraControllability`. -/
@[simp, grind =]
theorem eraControllability_apply {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (B : Fin n → R) (s : ℕ) (i : Fin n) (j : Fin s) :
    eraControllability A B s i j = (A ^ j.1 *ᵥ B) i := rfl

/-- Transposing `eraObservability A C r` yields `eraControllability Aᵀ C r`. -/
@[simp, grind =]
theorem transpose_eraObservability {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (C : Fin n → R) (r : ℕ) :
    (eraObservability A C r)ᵀ = eraControllability Aᵀ C r := by
  ext j i
  rfl

/-- Transposing `eraControllability A B s` yields `eraObservability Aᵀ B s`. -/
@[simp, grind =]
theorem transpose_eraControllability {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (B : Fin n → R) (s : ℕ) :
    (eraControllability A B s)ᵀ = eraObservability Aᵀ B s := by
  ext j i
  simp [eraObservability_apply, eraControllability_apply]

/-- Generalized Hankel matrix factorization `H_{r × s}(g) = 𝒪 * A^g * 𝒞` for any discrete-time
SISO LTI system over a commutative semiring. -/
theorem hankelMatrix_ltiImpulse_eq {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (B C : Fin n → R) (r s g : ℕ) :
    hankelMatrix (ltiImpulse A B C) r s g =
      eraObservability A C r * A ^ g * eraControllability A B s := by
  ext i j
  rw [hankelMatrix_apply, ltiImpulse_def, Matrix.mul_assoc, Matrix.mul_apply]
  have hcol : ∀ l : Fin n,
      (A ^ g * eraControllability A B s) l j = (A ^ (g + j.1) *ᵥ B) l := by
    intro l
    rw [Matrix.mul_apply, pow_add, ← Matrix.mulVec_mulVec]
    rfl
  have hsum :
      (∑ l : Fin n, eraObservability A C r i l * (A ^ g * eraControllability A B s) l j) =
        ((A ^ i.1)ᵀ *ᵥ C) ⬝ᵥ (A ^ (g + j.1) *ᵥ B) := by
    simp only [dotProduct, eraObservability_apply, Matrix.transpose_pow, hcol]
  rw [hsum, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    ← pow_add, show i.1 + (g + j.1) = g + i.1 + j.1 by omega]

end HankelFactorization

/-! ### 3. Truncated-SVD Balanced ERA Realization -/

section BalancedRealization

/-- Principal square-root singular value diagonal matrix `Σ̃^{1/2}` of order `N`. -/
noncomputable def eraDiagSqrt {r s N : ℕ} (D : Matrix.CompactSVD r s N) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun k ↦ Real.sqrt (D.s k))

/-- Definitional expansion of `eraDiagSqrt`. -/
theorem eraDiagSqrt_def {r s N : ℕ} (D : Matrix.CompactSVD r s N) :
    eraDiagSqrt D = Matrix.diagonal (fun k ↦ Real.sqrt (D.s k)) := rfl

/-- Entrywise evaluation of `eraDiagSqrt`. -/
@[simp, grind =]
theorem eraDiagSqrt_apply {r s N : ℕ} (D : Matrix.CompactSVD r s N) (i j : Fin N) :
    eraDiagSqrt D i j = if i = j then Real.sqrt (D.s i) else 0 := rfl

/-- Symmetry of the diagonal matrix `eraDiagSqrt D`. -/
@[simp, grind =]
theorem transpose_eraDiagSqrt {r s N : ℕ} (D : Matrix.CompactSVD r s N) :
    (eraDiagSqrt D)ᵀ = eraDiagSqrt D :=
  Matrix.diagonal_transpose _

/-- Inverse square-root singular value diagonal matrix `Σ̃^{-1/2}` of order `N`. -/
noncomputable def eraDiagInvSqrt {r s N : ℕ} (D : Matrix.CompactSVD r s N) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun k ↦ (Real.sqrt (D.s k))⁻¹)

/-- Definitional expansion of `eraDiagInvSqrt`. -/
theorem eraDiagInvSqrt_def {r s N : ℕ} (D : Matrix.CompactSVD r s N) :
    eraDiagInvSqrt D = Matrix.diagonal (fun k ↦ (Real.sqrt (D.s k))⁻¹) := rfl

/-- Entrywise evaluation of `eraDiagInvSqrt`. -/
@[simp, grind =]
theorem eraDiagInvSqrt_apply {r s N : ℕ} (D : Matrix.CompactSVD r s N) (i j : Fin N) :
    eraDiagInvSqrt D i j = if i = j then (Real.sqrt (D.s i))⁻¹ else 0 := rfl

/-- Symmetry of the diagonal matrix `eraDiagInvSqrt D`. -/
@[simp, grind =]
theorem transpose_eraDiagInvSqrt {r s N : ℕ} (D : Matrix.CompactSVD r s N) :
    (eraDiagInvSqrt D)ᵀ = eraDiagInvSqrt D :=
  Matrix.diagonal_transpose _

/-- Squaring `eraDiagSqrt D` recovers `Matrix.diagonal D.s` when all singular values are
nonnegative. -/
theorem eraDiagSqrt_mul_eraDiagSqrt {r s N : ℕ} {D : Matrix.CompactSVD r s N}
    (hnn : ∀ k : Fin N, 0 ≤ D.s k) :
    eraDiagSqrt D * eraDiagSqrt D = Matrix.diagonal D.s := by
  rw [eraDiagSqrt_def, Matrix.diagonal_mul_diagonal]
  congr 1
  funext k
  exact Real.mul_self_sqrt (hnn k)

/-- Left cancellation `Σ̃^{-1/2} * Σ̃^{1/2} = 1` when all retained singular values are positive. -/
theorem eraDiagInvSqrt_mul_eraDiagSqrt {r s N : ℕ} {D : Matrix.CompactSVD r s N}
    (hpos : ∀ k : Fin N, 0 < D.s k) :
    eraDiagInvSqrt D * eraDiagSqrt D = 1 := by
  rw [eraDiagInvSqrt_def, eraDiagSqrt_def, Matrix.diagonal_mul_diagonal]
  have h1 : (fun k : Fin N ↦ (Real.sqrt (D.s k))⁻¹ * Real.sqrt (D.s k)) = fun _ ↦ (1 : ℝ) := by
    funext k
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hpos k)).ne'
  rw [h1, Matrix.diagonal_one]

/-- Right cancellation `Σ̃^{1/2} * Σ̃^{-1/2} = 1` when all retained singular values are positive. -/
theorem eraDiagSqrt_mul_eraDiagInvSqrt {r s N : ℕ} {D : Matrix.CompactSVD r s N}
    (hpos : ∀ k : Fin N, 0 < D.s k) :
    eraDiagSqrt D * eraDiagInvSqrt D = 1 := by
  rw [eraDiagSqrt_def, eraDiagInvSqrt_def, Matrix.diagonal_mul_diagonal]
  have h1 : (fun k : Fin N ↦ Real.sqrt (D.s k) * (Real.sqrt (D.s k))⁻¹) = fun _ ↦ (1 : ℝ) := by
    funext k
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hpos k)).ne'
  rw [h1, Matrix.diagonal_one]

/-- Balanced realized state-transition matrix `A_r = Σ̃^{-1/2} Uᵀ H₁ V Σ̃^{-1/2}` of order `N`. -/
noncomputable def eraRealizedA {r s N : ℕ} (D : Matrix.CompactSVD r s N)
    (H₁ : Matrix (Fin r) (Fin s) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  eraDiagInvSqrt D * D.Uᵀ * H₁ * D.V * eraDiagInvSqrt D

/-- Definitional expansion of `eraRealizedA`. -/
theorem eraRealizedA_def {r s N : ℕ} (D : Matrix.CompactSVD r s N)
    (H₁ : Matrix (Fin r) (Fin s) ℝ) :
    eraRealizedA D H₁ = eraDiagInvSqrt D * D.Uᵀ * H₁ * D.V * eraDiagInvSqrt D := rfl

/-- Symmetric scaling identity `Σ̃^{1/2} A_r Σ̃^{1/2} = Uᵀ H₁ V` under positive singular values. -/
theorem eraDiagSqrt_mul_eraRealizedA_mul_eraDiagSqrt {r s N : ℕ} {D : Matrix.CompactSVD r s N}
    (hpos : ∀ k : Fin N, 0 < D.s k) (H₁ : Matrix (Fin r) (Fin s) ℝ) :
    eraDiagSqrt D * eraRealizedA D H₁ * eraDiagSqrt D = D.Uᵀ * H₁ * D.V := by
  rw [eraRealizedA_def]
  calc
    eraDiagSqrt D * (eraDiagInvSqrt D * D.Uᵀ * H₁ * D.V * eraDiagInvSqrt D) * eraDiagSqrt D
        = (eraDiagSqrt D * eraDiagInvSqrt D) * D.Uᵀ * H₁ * D.V *
            (eraDiagInvSqrt D * eraDiagSqrt D) := by
          simp only [Matrix.mul_assoc]
    _ = (1 : Matrix (Fin N) (Fin N) ℝ) * D.Uᵀ * H₁ * D.V *
            (1 : Matrix (Fin N) (Fin N) ℝ) := by
          rw [eraDiagSqrt_mul_eraDiagInvSqrt hpos, eraDiagInvSqrt_mul_eraDiagSqrt hpos]
    _ = D.Uᵀ * H₁ * D.V := by
          rw [Matrix.one_mul, Matrix.mul_one]

/-- Balanced realized input vector `B_r = Σ̃^{1/2} Vᵀ e₁` of length `N`. -/
noncomputable def eraRealizedB {r s N : ℕ} (D : Matrix.CompactSVD r s N) (hs : 0 < s) :
    Fin N → ℝ :=
  eraDiagSqrt D *ᵥ (D.Vᵀ *ᵥ Pi.single ⟨0, hs⟩ (1 : ℝ))

/-- Definitional expansion of `eraRealizedB`. -/
theorem eraRealizedB_def {r s N : ℕ} (D : Matrix.CompactSVD r s N) (hs : 0 < s) :
    eraRealizedB D hs = eraDiagSqrt D *ᵥ (D.Vᵀ *ᵥ Pi.single ⟨0, hs⟩ (1 : ℝ)) := rfl

/-- Entrywise evaluation of `eraRealizedB`. -/
@[simp, grind =]
theorem eraRealizedB_apply {r s N : ℕ} (D : Matrix.CompactSVD r s N) (hs : 0 < s) (k : Fin N) :
    eraRealizedB D hs k = Real.sqrt (D.s k) * D.V ⟨0, hs⟩ k := by
  rw [eraRealizedB_def, eraDiagSqrt_def, Matrix.mulVec_diagonal, Matrix.mulVec_single]
  simp

/-- Balanced realized output vector `C_r = Σ̃^{1/2} Uᵀ e₁` (dual to the row vector
`e₁ᵀ U Σ̃^{1/2}`) of length `N`. -/
noncomputable def eraRealizedC {r s N : ℕ} (D : Matrix.CompactSVD r s N) (hr : 0 < r) :
    Fin N → ℝ :=
  eraDiagSqrt D *ᵥ (D.Uᵀ *ᵥ Pi.single ⟨0, hr⟩ (1 : ℝ))

/-- Definitional expansion of `eraRealizedC`. -/
theorem eraRealizedC_def {r s N : ℕ} (D : Matrix.CompactSVD r s N) (hr : 0 < r) :
    eraRealizedC D hr = eraDiagSqrt D *ᵥ (D.Uᵀ *ᵥ Pi.single ⟨0, hr⟩ (1 : ℝ)) := rfl

/-- Entrywise evaluation of `eraRealizedC`. -/
@[simp, grind =]
theorem eraRealizedC_apply {r s N : ℕ} (D : Matrix.CompactSVD r s N) (hr : 0 < r) (k : Fin N) :
    eraRealizedC D hr k = Real.sqrt (D.s k) * D.U ⟨0, hr⟩ k := by
  rw [eraRealizedC_def, eraDiagSqrt_def, Matrix.mulVec_diagonal, Matrix.mulVec_single]
  simp

/-- Truncate a compact SVD of inner dimension `M` to its leading `N ≤ M` singular modes. -/
def truncateCompactSVD {r s M N : ℕ} (hN : N ≤ M) (D : Matrix.CompactSVD r s M) :
    Matrix.CompactSVD r s N :=
  ⟨D.U.submatrix id (Fin.castLE hN), D.s ∘ Fin.castLE hN, D.V.submatrix id (Fin.castLE hN)⟩

/-- Definitional expansion of `truncateCompactSVD`. -/
theorem truncateCompactSVD_def {r s M N : ℕ} (hN : N ≤ M) (D : Matrix.CompactSVD r s M) :
    truncateCompactSVD hN D =
      ⟨D.U.submatrix id (Fin.castLE hN), D.s ∘ Fin.castLE hN,
        D.V.submatrix id (Fin.castLE hN)⟩ := rfl

/-- Left singular matrix of `truncateCompactSVD`. -/
@[simp, grind =]
theorem truncateCompactSVD_U {r s M N : ℕ} (hN : N ≤ M) (D : Matrix.CompactSVD r s M) :
    (truncateCompactSVD hN D).U = D.U.submatrix id (Fin.castLE hN) := rfl

/-- Singular values of `truncateCompactSVD`. -/
@[simp, grind =]
theorem truncateCompactSVD_s {r s M N : ℕ} (hN : N ≤ M) (D : Matrix.CompactSVD r s M) :
    (truncateCompactSVD hN D).s = D.s ∘ Fin.castLE hN := rfl

/-- Right singular matrix of `truncateCompactSVD`. -/
@[simp, grind =]
theorem truncateCompactSVD_V {r s M N : ℕ} (hN : N ≤ M) (D : Matrix.CompactSVD r s M) :
    (truncateCompactSVD hN D).V = D.V.submatrix id (Fin.castLE hN) := rfl

private lemma isOrthonormalCols_submatrix_castLE {m M N : ℕ} (hN : N ≤ M)
    {Q : Matrix (Fin m) (Fin M) ℝ} (hQ : Q.IsOrthonormalCols) :
    (Q.submatrix id (Fin.castLE hN)).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff] at hQ ⊢
  ext a b
  have hab := congrFun (congrFun hQ (Fin.castLE hN a)) (Fin.castLE hN b)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply] at hab ⊢
  simpa only [(Fin.castLE_injective hN).eq_iff] using hab

/-- Left singular vectors of `truncateCompactSVD` retain column orthonormality. -/
theorem truncateCompactSVD_isOrthonormalCols_U {r s M N : ℕ} (hN : N ≤ M)
    {D : Matrix.CompactSVD r s M} {H₀ : Matrix (Fin r) (Fin s) ℝ}
    (hD : D.IsCompactSVD H₀) :
    (truncateCompactSVD hN D).U.IsOrthonormalCols :=
  isOrthonormalCols_submatrix_castLE hN ((Matrix.CompactSVD.isCompactSVD_def D H₀).mp hD).1

/-- Right singular vectors of `truncateCompactSVD` retain column orthonormality. -/
theorem truncateCompactSVD_isOrthonormalCols_V {r s M N : ℕ} (hN : N ≤ M)
    {D : Matrix.CompactSVD r s M} {H₀ : Matrix (Fin r) (Fin s) ℝ}
    (hD : D.IsCompactSVD H₀) :
    (truncateCompactSVD hN D).V.IsOrthonormalCols :=
  isOrthonormalCols_submatrix_castLE hN ((Matrix.CompactSVD.isCompactSVD_def D H₀).mp hD).2.1

/-- Squared Frobenius truncation error `‖H₀ - Ũ Σ̃ Ṽᵀ‖_F² = ∑_{k ≥ N} σ_k²` of keeping the
leading `N ≤ M` singular modes of a compact SVD of `H₀`. -/
theorem sum_sq_sub_truncateCompactSVD_eval {r s M N : ℕ} (hN : N ≤ M)
    {D : Matrix.CompactSVD r s M} {H₀ : Matrix (Fin r) (Fin s) ℝ}
    (hD : D.IsCompactSVD H₀) :
    ∑ i : Fin r, ∑ j : Fin s, (H₀ i j - (truncateCompactSVD hN D).eval i j) ^ 2 =
      ∑ k : Fin M, if N ≤ k.1 then D.s k ^ 2 else 0 := by
  rcases (Matrix.CompactSVD.isCompactSVD_iff D H₀).mp hD with ⟨hU, hV, hs, hEval⟩
  let Dtail : Matrix.CompactSVD r s M := ⟨D.U, fun k ↦ if N ≤ k.1 then D.s k else 0, D.V⟩
  have hTail : Dtail.IsCompactSVD (H₀ - (truncateCompactSVD hN D).eval) := by
    rw [Matrix.CompactSVD.isCompactSVD_iff]
    refine ⟨hU, hV, fun k ↦ by dsimp [Dtail]; split_ifs <;> [exact hs k; exact le_rfl], ?_⟩
    ext i j
    rw [Matrix.sub_apply, hEval, Matrix.CompactSVD.eval_apply, Matrix.CompactSVD.eval_apply,
      Matrix.CompactSVD.eval_apply]
    have hsplit :
        (∑ k : Fin M, D.U i k * D.s k * D.V j k) -
          (∑ k : Fin N, D.U i (Fin.castLE hN k) * D.s (Fin.castLE hN k) *
            D.V j (Fin.castLE hN k)) =
          ∑ k : Fin M, Dtail.U i k * Dtail.s k * Dtail.V j k := by
      have hprefix :
          (∑ k : Fin N, D.U i (Fin.castLE hN k) * D.s (Fin.castLE hN k) *
            D.V j (Fin.castLE hN k)) =
            ∑ k : Fin M, if k.1 < N then D.U i k * D.s k * D.V j k else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun k _ ↦ Fin.castLE hN k)
          (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
          (fun _ _ _ _ h ↦ Fin.castLE_injective hN h)
          (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hprefix, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [Dtail]
      split_ifs with hlt hle hle2
      · omega
      · ring
      · ring
      · omega
    exact hsplit
  have hfrob := hTail.sum_sq_eq_sum_sq_entries
  simp only [Matrix.sub_apply] at hfrob
  rw [← hfrob]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp [Dtail]
  split_ifs <;> simp

/-- When the discarded singular-value block `Σ_t` vanishes (`D.s k = 0` for `N ≤ k`),
`truncateCompactSVD hN D` is an exact compact SVD of `H₀`. -/
theorem isCompactSVD_truncateCompactSVD_of_tail_zero {r s M N : ℕ} (hN : N ≤ M)
    {D : Matrix.CompactSVD r s M} {H₀ : Matrix (Fin r) (Fin s) ℝ}
    (hD : D.IsCompactSVD H₀) (htail : ∀ k : Fin M, N ≤ k.1 → D.s k = 0) :
    (truncateCompactSVD hN D).IsCompactSVD H₀ := by
  have hsum := sum_sq_sub_truncateCompactSVD_eval hN hD
  have hzero : ∑ k : Fin M, (if N ≤ k.1 then D.s k ^ 2 else 0) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with hk
    · simp [htail k hk]
    · rfl
  rw [hzero] at hsum
  have hsq0 : ∀ i : Fin r, ∑ j : Fin s, (H₀ i j - (truncateCompactSVD hN D).eval i j) ^ 2 = 0 :=
    fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _)).mp hsum i (Finset.mem_univ i)
  have hentry : H₀ = (truncateCompactSVD hN D).eval := by
    ext i j
    have hij :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp (hsq0 i) j (Finset.mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hij)
  rw [Matrix.CompactSVD.isCompactSVD_def]
  have hD' := (Matrix.CompactSVD.isCompactSVD_def D H₀).mp hD
  exact ⟨truncateCompactSVD_isOrthonormalCols_U hN hD,
    truncateCompactSVD_isOrthonormalCols_V hN hD,
    fun k ↦ hD'.2.2.1 (Fin.castLE hN k), hentry⟩

end BalancedRealization

/-! ### 4. State-Space Similarity, Gramian Balance, and Impulse-Response Reproduction -/

section RealizationTheorems

/-- Left state-space transformation matrix `T = Σ̃^{-1/2} Uᵀ 𝒪` of size `N × n`. -/
noncomputable def eraLeftTransform {r s n N : ℕ} (D : Matrix.CompactSVD r s N)
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Fin n → ℝ) : Matrix (Fin N) (Fin n) ℝ :=
  eraDiagInvSqrt D * D.Uᵀ * eraObservability A C r

/-- Definitional expansion of `eraLeftTransform`. -/
theorem eraLeftTransform_def {r s n N : ℕ} (D : Matrix.CompactSVD r s N)
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Fin n → ℝ) :
    eraLeftTransform D A C = eraDiagInvSqrt D * D.Uᵀ * eraObservability A C r := rfl

/-- Right state-space transformation matrix `S = 𝒞 V Σ̃^{-1/2}` of size `n × N`. -/
noncomputable def eraRightTransform {r s n N : ℕ} (D : Matrix.CompactSVD r s N)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Fin n → ℝ) : Matrix (Fin n) (Fin N) ℝ :=
  eraControllability A B s * D.V * eraDiagInvSqrt D

/-- Definitional expansion of `eraRightTransform`. -/
theorem eraRightTransform_def {r s n N : ℕ} (D : Matrix.CompactSVD r s N)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Fin n → ℝ) :
    eraRightTransform D A B = eraControllability A B s * D.V * eraDiagInvSqrt D := rfl

/-- Left inverse identity `T * S = 1` for the ERA state-space transformation matrices under
exact rank-`N` Hankel factorization `H₀ = 𝒪 * 𝒞` with positive singular values. -/
theorem eraLeftTransform_mul_eraRightTransform {r s n N : ℕ}
    {D : Matrix.CompactSVD r s N} {H₀ : Matrix (Fin r) (Fin s) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B C : Fin n → ℝ}
    (hD : D.IsCompactSVD H₀) (hpos : ∀ k : Fin N, 0 < D.s k)
    (hH₀ : H₀ = eraObservability A C r * eraControllability A B s) :
    eraLeftTransform D A C * eraRightTransform D A B = 1 := by
  rcases (Matrix.CompactSVD.isCompactSVD_iff D H₀).mp hD with ⟨hU, hV, hs, hEval⟩
  rw [eraLeftTransform_def, eraRightTransform_def]
  calc
    eraDiagInvSqrt D * D.Uᵀ * eraObservability A C r *
        (eraControllability A B s * D.V * eraDiagInvSqrt D)
        = eraDiagInvSqrt D * D.Uᵀ *
            (eraObservability A C r * eraControllability A B s) * D.V * eraDiagInvSqrt D := by
          simp only [Matrix.mul_assoc]
    _ = eraDiagInvSqrt D * D.Uᵀ * H₀ * D.V * eraDiagInvSqrt D := by
          rw [← hH₀]
    _ = eraDiagInvSqrt D * (D.Uᵀ * D.U) * Matrix.diagonal D.s *
          (D.Vᵀ * D.V) * eraDiagInvSqrt D := by
          rw [hEval, Matrix.CompactSVD.eval_def]
          simp only [Matrix.mul_assoc]
    _ = eraDiagInvSqrt D * (eraDiagSqrt D * eraDiagSqrt D) * eraDiagInvSqrt D := by
          rw [hU, hV, Matrix.mul_one, Matrix.mul_one, ← eraDiagSqrt_mul_eraDiagSqrt hs]
    _ = (eraDiagInvSqrt D * eraDiagSqrt D) * (eraDiagSqrt D * eraDiagInvSqrt D) := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [eraDiagInvSqrt_mul_eraDiagSqrt hpos, eraDiagSqrt_mul_eraDiagInvSqrt hpos,
            Matrix.one_mul]

/-- Similarity relation `A_r = T * A * S` expressing the realized state-transition matrix in
terms of the underlying state-transition matrix `A`. -/
theorem eraRealizedA_eq_transform {r s n N : ℕ}
    (D : Matrix.CompactSVD r s N) {H₁ : Matrix (Fin r) (Fin s) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B C : Fin n → ℝ}
    (hH₁ : H₁ = eraObservability A C r * A * eraControllability A B s) :
    eraRealizedA D H₁ = eraLeftTransform D A C * A * eraRightTransform D A B := by
  rw [eraRealizedA_def, eraLeftTransform_def, eraRightTransform_def, hH₁]
  simp only [Matrix.mul_assoc]

private lemma eraControllability_mulVec_single_zero {n s : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Fin n → ℝ) (hs : 0 < s) :
    eraControllability A B s *ᵥ Pi.single ⟨0, hs⟩ (1 : ℝ) = B := by
  ext i
  rw [Matrix.mulVec_single]
  simp

private lemma transpose_eraObservability_mulVec_single_zero {n r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Fin n → ℝ) (hr : 0 < r) :
    (eraObservability A C r)ᵀ *ᵥ Pi.single ⟨0, hr⟩ (1 : ℝ) = C := by
  ext j
  rw [Matrix.mulVec_single]
  simp

/-- Input-vector similarity relation `B_r = T *ᵥ B` under exact rank-`N` Hankel factorization
with positive singular values. -/
theorem eraRealizedB_eq_transform {r s n N : ℕ}
    {D : Matrix.CompactSVD r s N} {H₀ : Matrix (Fin r) (Fin s) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B C : Fin n → ℝ} (hs : 0 < s)
    (hD : D.IsCompactSVD H₀) (hpos : ∀ k : Fin N, 0 < D.s k)
    (hH₀ : H₀ = eraObservability A C r * eraControllability A B s) :
    eraRealizedB D hs = eraLeftTransform D A C *ᵥ B := by
  rcases (Matrix.CompactSVD.isCompactSVD_iff D H₀).mp hD with ⟨hU, _, hnn, hEval⟩
  have hTC : eraLeftTransform D A C * eraControllability A B s = eraDiagSqrt D * D.Vᵀ := by
    calc
      eraLeftTransform D A C * eraControllability A B s
          = eraDiagInvSqrt D * D.Uᵀ * (eraObservability A C r * eraControllability A B s) := by
            rw [eraLeftTransform_def]
            simp only [Matrix.mul_assoc]
      _ = eraDiagInvSqrt D * D.Uᵀ * H₀ := by
            rw [← hH₀]
      _ = eraDiagInvSqrt D * (D.Uᵀ * D.U) * Matrix.diagonal D.s * D.Vᵀ := by
            rw [hEval, Matrix.CompactSVD.eval_def]
            simp only [Matrix.mul_assoc]
      _ = (eraDiagInvSqrt D * eraDiagSqrt D) * eraDiagSqrt D * D.Vᵀ := by
            rw [hU, Matrix.mul_one, ← eraDiagSqrt_mul_eraDiagSqrt hnn]
            simp only [Matrix.mul_assoc]
      _ = eraDiagSqrt D * D.Vᵀ := by
            rw [eraDiagInvSqrt_mul_eraDiagSqrt hpos, Matrix.one_mul]
  calc
    eraRealizedB D hs
        = (eraDiagSqrt D * D.Vᵀ) *ᵥ Pi.single ⟨0, hs⟩ (1 : ℝ) := by
          rw [eraRealizedB_def, Matrix.mulVec_mulVec]
    _ = (eraLeftTransform D A C * eraControllability A B s) *ᵥ Pi.single ⟨0, hs⟩ (1 : ℝ) := by
          rw [hTC]
    _ = eraLeftTransform D A C *ᵥ (eraControllability A B s *ᵥ Pi.single ⟨0, hs⟩ (1 : ℝ)) := by
          rw [Matrix.mulVec_mulVec]
    _ = eraLeftTransform D A C *ᵥ B := by
          rw [eraControllability_mulVec_single_zero A B hs]

/-- Output-vector similarity relation `C_r = Sᵀ *ᵥ C` under exact rank-`N` Hankel factorization
with positive singular values. -/
theorem eraRealizedC_eq_transform {r s n N : ℕ}
    {D : Matrix.CompactSVD r s N} {H₀ : Matrix (Fin r) (Fin s) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B C : Fin n → ℝ} (hr : 0 < r)
    (hD : D.IsCompactSVD H₀) (hpos : ∀ k : Fin N, 0 < D.s k)
    (hH₀ : H₀ = eraObservability A C r * eraControllability A B s) :
    eraRealizedC D hr = (eraRightTransform D A B)ᵀ *ᵥ C := by
  rcases (Matrix.CompactSVD.isCompactSVD_iff D H₀).mp hD with ⟨_, hV, hnn, hEval⟩
  have hOS : eraObservability A C r * eraRightTransform D A B = D.U * eraDiagSqrt D := by
    calc
      eraObservability A C r * eraRightTransform D A B
          = (eraObservability A C r * eraControllability A B s) * D.V * eraDiagInvSqrt D := by
            rw [eraRightTransform_def]
            simp only [Matrix.mul_assoc]
      _ = H₀ * D.V * eraDiagInvSqrt D := by
            rw [← hH₀]
      _ = D.U * Matrix.diagonal D.s * (D.Vᵀ * D.V) * eraDiagInvSqrt D := by
            rw [hEval, Matrix.CompactSVD.eval_def]
            simp only [Matrix.mul_assoc]
      _ = D.U * eraDiagSqrt D * (eraDiagSqrt D * eraDiagInvSqrt D) := by
            rw [hV, Matrix.mul_one, ← eraDiagSqrt_mul_eraDiagSqrt hnn]
            simp only [Matrix.mul_assoc]
      _ = D.U * eraDiagSqrt D := by
            rw [eraDiagSqrt_mul_eraDiagInvSqrt hpos, Matrix.mul_one]
  calc
    eraRealizedC D hr
        = (eraDiagSqrt D * D.Uᵀ) *ᵥ Pi.single ⟨0, hr⟩ (1 : ℝ) := by
          rw [eraRealizedC_def, Matrix.mulVec_mulVec]
    _ = (eraObservability A C r * eraRightTransform D A B)ᵀ *ᵥ Pi.single ⟨0, hr⟩ (1 : ℝ) := by
          rw [hOS, Matrix.transpose_mul, transpose_eraDiagSqrt]
    _ = (eraRightTransform D A B)ᵀ *ᵥ
          ((eraObservability A C r)ᵀ *ᵥ Pi.single ⟨0, hr⟩ (1 : ℝ)) := by
          rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]
    _ = (eraRightTransform D A B)ᵀ *ᵥ C := by
          rw [transpose_eraObservability_mulVec_single_zero A C hr]

private lemma matrix_mul_eq_one_comm {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : A * B = 1) : B * A = 1 := by
  have hdet : A.det * B.det = 1 := by
    rw [← Matrix.det_mul, h, Matrix.det_one]
  have hu : IsUnit A.det := (left_ne_zero_of_mul_eq_one hdet).isUnit
  have hB : B = A⁻¹ := by
    calc
      B = 1 * B := (Matrix.one_mul B).symm
      _ = (A⁻¹ * A) * B := by rw [Matrix.nonsing_inv_mul A hu]
      _ = A⁻¹ * (A * B) := Matrix.mul_assoc A⁻¹ A B
      _ = A⁻¹ := by rw [h, Matrix.mul_one]
  rw [hB, Matrix.nonsing_inv_mul A hu]

/-- When the realized order `N` matches the state dimension (`n = N`), `T` and `S` are
two-sided inverses: `S * T = 1`. -/
theorem eraRightTransform_mul_eraLeftTransform {r s N : ℕ}
    {D : Matrix.CompactSVD r s N} {H₀ : Matrix (Fin r) (Fin s) ℝ}
    {A : Matrix (Fin N) (Fin N) ℝ} {B C : Fin N → ℝ}
    (hD : D.IsCompactSVD H₀) (hpos : ∀ k : Fin N, 0 < D.s k)
    (hH₀ : H₀ = eraObservability A C r * eraControllability A B s) :
    eraRightTransform D A B * eraLeftTransform D A C = 1 :=
  matrix_mul_eq_one_comm (eraLeftTransform_mul_eraRightTransform hD hpos hH₀)

/-- Power-similarity identity `A_r ^ k = T * A ^ k * S` for all `k : ℕ` when `n = N`. -/
theorem eraRealizedA_pow_eq_transform {r s N : ℕ}
    {D : Matrix.CompactSVD r s N} {H₀ H₁ : Matrix (Fin r) (Fin s) ℝ}
    {A : Matrix (Fin N) (Fin N) ℝ} {B C : Fin N → ℝ}
    (hD : D.IsCompactSVD H₀) (hpos : ∀ k : Fin N, 0 < D.s k)
    (hH₀ : H₀ = eraObservability A C r * eraControllability A B s)
    (hH₁ : H₁ = eraObservability A C r * A * eraControllability A B s) (k : ℕ) :
    eraRealizedA D H₁ ^ k = eraLeftTransform D A C * A ^ k * eraRightTransform D A B := by
  have hTS := eraLeftTransform_mul_eraRightTransform hD hpos hH₀
  have hST := eraRightTransform_mul_eraLeftTransform hD hpos hH₀
  have hA := eraRealizedA_eq_transform D hH₁
  induction k with
  | zero =>
    simpa only [pow_zero, Matrix.mul_one] using hTS.symm
  | succ k ih =>
    rw [pow_succ, ih, hA]
    calc
      eraLeftTransform D A C * A ^ k * eraRightTransform D A B *
          (eraLeftTransform D A C * A * eraRightTransform D A B)
          = eraLeftTransform D A C * A ^ k *
              (eraRightTransform D A B * eraLeftTransform D A C) * A *
              eraRightTransform D A B := by
            simp only [Matrix.mul_assoc]
      _ = eraLeftTransform D A C * (A ^ k * A) * eraRightTransform D A B := by
            rw [hST, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = eraLeftTransform D A C * A ^ (k + 1) * eraRightTransform D A B := by
            rw [← pow_succ]

/-- **Main ERA Impulse-Response Reproduction Theorem** (for state dimension `N`): under exact
rank-`N` Hankel factorization `H₀ = 𝒪 * 𝒞` and `H₁ = 𝒪 * A * 𝒞` with positive singular values,
the realized state-space system `(A_r, B_r, C_r)` reproduces every Markov parameter
`C_r ⬝ᵥ (A_r ^ k *ᵥ B_r) = C ⬝ᵥ (A ^ k *ᵥ B)` for all `k : ℕ`. -/
theorem ltiImpulse_eraRealized_eq {r s N : ℕ}
    {D : Matrix.CompactSVD r s N} {H₀ H₁ : Matrix (Fin r) (Fin s) ℝ}
    {A : Matrix (Fin N) (Fin N) ℝ} {B C : Fin N → ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (hD : D.IsCompactSVD H₀) (hpos : ∀ k : Fin N, 0 < D.s k)
    (hH₀ : H₀ = eraObservability A C r * eraControllability A B s)
    (hH₁ : H₁ = eraObservability A C r * A * eraControllability A B s) (k : ℕ) :
    ltiImpulse (eraRealizedA D H₁) (eraRealizedB D hs) (eraRealizedC D hr) k =
      ltiImpulse A B C k := by
  have hST := eraRightTransform_mul_eraLeftTransform hD hpos hH₀
  rw [ltiImpulse_def, ltiImpulse_def, eraRealizedC_eq_transform hr hD hpos hH₀,
    eraRealizedA_pow_eq_transform hD hpos hH₀ hH₁ k, eraRealizedB_eq_transform hs hD hpos hH₀,
    Matrix.mulVec_mulVec, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec]
  have hmat :
      eraRightTransform D A B *
          (eraLeftTransform D A C * A ^ k * eraRightTransform D A B * eraLeftTransform D A C) =
        A ^ k := by
    calc
      eraRightTransform D A B *
          (eraLeftTransform D A C * A ^ k * eraRightTransform D A B * eraLeftTransform D A C)
          = (eraRightTransform D A B * eraLeftTransform D A C) * A ^ k *
              (eraRightTransform D A B * eraLeftTransform D A C) := by
            simp only [Matrix.mul_assoc]
      _ = A ^ k := by
            rw [hST, Matrix.one_mul, Matrix.mul_one]
  rw [hmat]

/-- **Main ERA Impulse-Response Reproduction Theorem** (indexed by `n` and `N` with `n = N`). -/
theorem ltiImpulse_eraRealized_eq_of_eq {r s n N : ℕ} (hn : n = N)
    {D : Matrix.CompactSVD r s N} {H₀ H₁ : Matrix (Fin r) (Fin s) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B C : Fin n → ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (hD : D.IsCompactSVD H₀) (hpos : ∀ k : Fin N, 0 < D.s k)
    (hH₀ : H₀ = eraObservability A C r * eraControllability A B s)
    (hH₁ : H₁ = eraObservability A C r * A * eraControllability A B s) (k : ℕ) :
    ltiImpulse (eraRealizedA D H₁) (eraRealizedB D hs) (eraRealizedC D hr) k =
      ltiImpulse A B C k := by
  subst hn
  exact ltiImpulse_eraRealized_eq hr hs hD hpos hH₀ hH₁ k

/-- The generalized observability matrix of the realized system equals `Ũ * Σ̃^{1/2}` when
`n = N`. -/
theorem eraObservability_eraRealized_eq {r s N : ℕ}
    {D : Matrix.CompactSVD r s N} {H₀ H₁ : Matrix (Fin r) (Fin s) ℝ}
    {A : Matrix (Fin N) (Fin N) ℝ} {B C : Fin N → ℝ}
    (hr : 0 < r)
    (hD : D.IsCompactSVD H₀) (hpos : ∀ k : Fin N, 0 < D.s k)
    (hH₀ : H₀ = eraObservability A C r * eraControllability A B s)
    (hH₁ : H₁ = eraObservability A C r * A * eraControllability A B s) :
    eraObservability (eraRealizedA D H₁) (eraRealizedC D hr) r = D.U * eraDiagSqrt D := by
  rcases (Matrix.CompactSVD.isCompactSVD_iff D H₀).mp hD with ⟨_, hV, hnn, hEval⟩
  have hST := eraRightTransform_mul_eraLeftTransform hD hpos hH₀
  ext i j
  rw [eraObservability_apply, eraRealizedC_eq_transform hr hD hpos hH₀,
    ← Matrix.transpose_pow, eraRealizedA_pow_eq_transform hD hpos hH₀ hH₁ i.1,
    Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
  have hmul :
      eraRightTransform D A B *
          (eraLeftTransform D A C * A ^ i.1 * eraRightTransform D A B) =
        A ^ i.1 * eraRightTransform D A B := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hST, Matrix.one_mul]
  rw [hmul, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
  have hrow : (A ^ i.1)ᵀ *ᵥ C = fun l ↦ eraObservability A C r i l := by
    ext l
    rw [eraObservability_apply, Matrix.transpose_pow]
  rw [hrow]
  have hOS : eraObservability A C r * eraRightTransform D A B = D.U * eraDiagSqrt D := by
    calc
      eraObservability A C r * eraRightTransform D A B
          = (eraObservability A C r * eraControllability A B s) * D.V * eraDiagInvSqrt D := by
            rw [eraRightTransform_def]
            simp only [Matrix.mul_assoc]
      _ = H₀ * D.V * eraDiagInvSqrt D := by rw [← hH₀]
      _ = D.U * Matrix.diagonal D.s * (D.Vᵀ * D.V) * eraDiagInvSqrt D := by
            rw [hEval, Matrix.CompactSVD.eval_def]
            simp only [Matrix.mul_assoc]
      _ = D.U * eraDiagSqrt D * (eraDiagSqrt D * eraDiagInvSqrt D) := by
            rw [hV, Matrix.mul_one, ← eraDiagSqrt_mul_eraDiagSqrt hnn]
            simp only [Matrix.mul_assoc]
      _ = D.U * eraDiagSqrt D := by
            rw [eraDiagSqrt_mul_eraDiagInvSqrt hpos, Matrix.mul_one]
  have hentry := congrFun (congrFun hOS i) j
  simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply,
    mul_comm] using hentry

/-- The generalized controllability matrix of the realized system equals `Σ̃^{1/2} * Ṽᵀ` when
`n = N`. -/
theorem eraControllability_eraRealized_eq {r s N : ℕ}
    {D : Matrix.CompactSVD r s N} {H₀ H₁ : Matrix (Fin r) (Fin s) ℝ}
    {A : Matrix (Fin N) (Fin N) ℝ} {B C : Fin N → ℝ}
    (hs : 0 < s)
    (hD : D.IsCompactSVD H₀) (hpos : ∀ k : Fin N, 0 < D.s k)
    (hH₀ : H₀ = eraObservability A C r * eraControllability A B s)
    (hH₁ : H₁ = eraObservability A C r * A * eraControllability A B s) :
    eraControllability (eraRealizedA D H₁) (eraRealizedB D hs) s = eraDiagSqrt D * D.Vᵀ := by
  rcases (Matrix.CompactSVD.isCompactSVD_iff D H₀).mp hD with ⟨hU, _, hnn, hEval⟩
  have hST := eraRightTransform_mul_eraLeftTransform hD hpos hH₀
  ext i j
  rw [eraControllability_apply, eraRealizedA_pow_eq_transform hD hpos hH₀ hH₁ j.1,
    eraRealizedB_eq_transform hs hD hpos hH₀, Matrix.mulVec_mulVec]
  have hmul :
      eraLeftTransform D A C * A ^ j.1 * eraRightTransform D A B * eraLeftTransform D A C =
        eraLeftTransform D A C * A ^ j.1 := by
    rw [Matrix.mul_assoc, hST, Matrix.mul_one]
  rw [hmul, ← Matrix.mulVec_mulVec]
  have hTC : eraLeftTransform D A C * eraControllability A B s = eraDiagSqrt D * D.Vᵀ := by
    calc
      eraLeftTransform D A C * eraControllability A B s
          = eraDiagInvSqrt D * D.Uᵀ * (eraObservability A C r * eraControllability A B s) := by
            rw [eraLeftTransform_def]
            simp only [Matrix.mul_assoc]
      _ = eraDiagInvSqrt D * D.Uᵀ * H₀ := by rw [← hH₀]
      _ = eraDiagInvSqrt D * (D.Uᵀ * D.U) * Matrix.diagonal D.s * D.Vᵀ := by
            rw [hEval, Matrix.CompactSVD.eval_def]
            simp only [Matrix.mul_assoc]
      _ = (eraDiagInvSqrt D * eraDiagSqrt D) * eraDiagSqrt D * D.Vᵀ := by
            rw [hU, Matrix.mul_one, ← eraDiagSqrt_mul_eraDiagSqrt hnn]
            simp only [Matrix.mul_assoc]
      _ = eraDiagSqrt D * D.Vᵀ := by
            rw [eraDiagInvSqrt_mul_eraDiagSqrt hpos, Matrix.one_mul]
  have hentry := congrFun (congrFun hTC i) j
  simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, eraControllability_apply] using hentry

/-- Balanced observability Gramian identity `𝒪_rᵀ * 𝒪_r = Matrix.diagonal D.s` for the realized
system when `n = N`. -/
theorem eraObservability_eraRealized_gram {r s N : ℕ}
    {D : Matrix.CompactSVD r s N} {H₀ H₁ : Matrix (Fin r) (Fin s) ℝ}
    {A : Matrix (Fin N) (Fin N) ℝ} {B C : Fin N → ℝ}
    (hr : 0 < r)
    (hD : D.IsCompactSVD H₀) (hpos : ∀ k : Fin N, 0 < D.s k)
    (hH₀ : H₀ = eraObservability A C r * eraControllability A B s)
    (hH₁ : H₁ = eraObservability A C r * A * eraControllability A B s) :
    (eraObservability (eraRealizedA D H₁) (eraRealizedC D hr) r)ᵀ *
      eraObservability (eraRealizedA D H₁) (eraRealizedC D hr) r =
      Matrix.diagonal D.s := by
  rcases (Matrix.CompactSVD.isCompactSVD_iff D H₀).mp hD with ⟨hU, _, hnn, _⟩
  rw [eraObservability_eraRealized_eq hr hD hpos hH₀ hH₁, Matrix.transpose_mul,
    transpose_eraDiagSqrt]
  calc
    eraDiagSqrt D * D.Uᵀ * (D.U * eraDiagSqrt D)
        = eraDiagSqrt D * (D.Uᵀ * D.U) * eraDiagSqrt D := by simp only [Matrix.mul_assoc]
    _ = eraDiagSqrt D * eraDiagSqrt D := by rw [hU, Matrix.mul_one]
    _ = Matrix.diagonal D.s := eraDiagSqrt_mul_eraDiagSqrt hnn

/-- Balanced controllability Gramian identity `𝒞_r * 𝒞_rᵀ = Matrix.diagonal D.s` for the realized
system when `n = N`. -/
theorem eraControllability_eraRealized_gram {r s N : ℕ}
    {D : Matrix.CompactSVD r s N} {H₀ H₁ : Matrix (Fin r) (Fin s) ℝ}
    {A : Matrix (Fin N) (Fin N) ℝ} {B C : Fin N → ℝ}
    (hs : 0 < s)
    (hD : D.IsCompactSVD H₀) (hpos : ∀ k : Fin N, 0 < D.s k)
    (hH₀ : H₀ = eraObservability A C r * eraControllability A B s)
    (hH₁ : H₁ = eraObservability A C r * A * eraControllability A B s) :
    eraControllability (eraRealizedA D H₁) (eraRealizedB D hs) s *
      (eraControllability (eraRealizedA D H₁) (eraRealizedB D hs) s)ᵀ =
      Matrix.diagonal D.s := by
  rcases (Matrix.CompactSVD.isCompactSVD_iff D H₀).mp hD with ⟨_, hV, hnn, _⟩
  rw [eraControllability_eraRealized_eq hs hD hpos hH₀ hH₁, Matrix.transpose_mul,
    Matrix.transpose_transpose, transpose_eraDiagSqrt]
  calc
    eraDiagSqrt D * D.Vᵀ * (D.V * eraDiagSqrt D)
        = eraDiagSqrt D * (D.Vᵀ * D.V) * eraDiagSqrt D := by simp only [Matrix.mul_assoc]
    _ = eraDiagSqrt D * eraDiagSqrt D := by rw [hV, Matrix.mul_one]
    _ = Matrix.diagonal D.s := eraDiagSqrt_mul_eraDiagSqrt hnn

/-- Direct `k = 0` Markov-parameter identity for general `(r, s, N)`: the realized system always
reproduces `H₀ 0 0` from `D.IsCompactSVD H₀` alone. -/
theorem ltiImpulse_eraRealized_zero {r s N : ℕ}
    {D : Matrix.CompactSVD r s N} {H₀ H₁ : Matrix (Fin r) (Fin s) ℝ}
    (hr : 0 < r) (hs : 0 < s) (hD : D.IsCompactSVD H₀) :
    ltiImpulse (eraRealizedA D H₁) (eraRealizedB D hs) (eraRealizedC D hr) 0 =
      H₀ ⟨0, hr⟩ ⟨0, hs⟩ := by
  rcases (Matrix.CompactSVD.isCompactSVD_iff D H₀).mp hD with ⟨_, _, hnn, hEval⟩
  rw [ltiImpulse_zero, dotProduct, hEval, Matrix.CompactSVD.eval_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eraRealizedC_apply, eraRealizedB_apply]
  calc
    Real.sqrt (D.s k) * D.U ⟨0, hr⟩ k * (Real.sqrt (D.s k) * D.V ⟨0, hs⟩ k)
        = D.U ⟨0, hr⟩ k * (Real.sqrt (D.s k) * Real.sqrt (D.s k)) * D.V ⟨0, hs⟩ k := by ring
    _ = D.U ⟨0, hr⟩ k * D.s k * D.V ⟨0, hs⟩ k := by rw [Real.mul_self_sqrt (hnn k)]

/-- General `k = 1` Markov-parameter projection identity: for any `(r, s, N)` with positive
singular values, `ltiImpulse (eraRealizedA D H₁) (eraRealizedB D hs) (eraRealizedC D hr) 1`
equals the `(0, 0)` entry of the projected shifted Hankel matrix `D.U * D.Uᵀ * H₁ * D.V * D.Vᵀ`. -/
theorem ltiImpulse_eraRealized_one_eq_proj {r s N : ℕ}
    {D : Matrix.CompactSVD r s N} (H₁ : Matrix (Fin r) (Fin s) ℝ)
    (hr : 0 < r) (hs : 0 < s) (hpos : ∀ k : Fin N, 0 < D.s k) :
    ltiImpulse (eraRealizedA D H₁) (eraRealizedB D hs) (eraRealizedC D hr) 1 =
      (D.U * D.Uᵀ * H₁ * D.V * D.Vᵀ) ⟨0, hr⟩ ⟨0, hs⟩ := by
  have hmid := eraDiagSqrt_mul_eraRealizedA_mul_eraDiagSqrt hpos H₁
  rw [ltiImpulse_def, pow_one, eraRealizedC_def, eraRealizedB_def, Matrix.mulVec_mulVec]
  have hC : eraDiagSqrt D * D.Uᵀ = (D.U * eraDiagSqrt D)ᵀ := by
    rw [Matrix.transpose_mul, transpose_eraDiagSqrt]
  rw [hC, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  have hmul :
      (D.U * eraDiagSqrt D) *ᵥ
          (eraRealizedA D H₁ *ᵥ (eraDiagSqrt D *ᵥ (D.Vᵀ *ᵥ Pi.single ⟨0, hs⟩ (1 : ℝ)))) =
        (D.U * D.Uᵀ * H₁ * D.V * D.Vᵀ) *ᵥ Pi.single ⟨0, hs⟩ (1 : ℝ) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hmat :
        D.U * eraDiagSqrt D * eraRealizedA D H₁ * eraDiagSqrt D * D.Vᵀ =
          D.U * D.Uᵀ * H₁ * D.V * D.Vᵀ := by
      calc
        D.U * eraDiagSqrt D * eraRealizedA D H₁ * eraDiagSqrt D * D.Vᵀ
            = D.U * (eraDiagSqrt D * eraRealizedA D H₁ * eraDiagSqrt D) * D.Vᵀ := by
              simp only [Matrix.mul_assoc]
        _ = D.U * (D.Uᵀ * H₁ * D.V) * D.Vᵀ := by rw [hmid]
        _ = D.U * D.Uᵀ * H₁ * D.V * D.Vᵀ := by simp only [Matrix.mul_assoc]
    rw [hmat]
  rw [hmul, Matrix.mulVec_single, dotProduct]
  rw [Finset.sum_eq_single ⟨0, hr⟩]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Direct `k = 1` Markov-parameter reproduction for general `(r, s, N)` whenever `H₁` lies in
the left/right singular subspaces (`D.U * D.Uᵀ * H₁ * D.V * D.Vᵀ = H₁`). -/
theorem ltiImpulse_eraRealized_one_of_proj_eq {r s N : ℕ}
    {D : Matrix.CompactSVD r s N} {H₁ : Matrix (Fin r) (Fin s) ℝ}
    (hr : 0 < r) (hs : 0 < s) (hpos : ∀ k : Fin N, 0 < D.s k)
    (hproj : D.U * D.Uᵀ * H₁ * D.V * D.Vᵀ = H₁) :
    ltiImpulse (eraRealizedA D H₁) (eraRealizedB D hs) (eraRealizedC D hr) 1 =
      H₁ ⟨0, hr⟩ ⟨0, hs⟩ := by
  rw [ltiImpulse_eraRealized_one_eq_proj H₁ hr hs hpos, hproj]

/-- Direct `k = 1` Markov-parameter reproduction when `D : Matrix.CompactSVD N N N` is a square
compact SVD with positive singular values (without assuming an underlying LTI state space). -/
theorem ltiImpulse_eraRealized_one_of_square {N : ℕ}
    {D : Matrix.CompactSVD N N N} {H₀ H₁ : Matrix (Fin N) (Fin N) ℝ}
    (hN : 0 < N) (hD : D.IsCompactSVD H₀) (hpos : ∀ k : Fin N, 0 < D.s k) :
    ltiImpulse (eraRealizedA D H₁) (eraRealizedB D hN) (eraRealizedC D hN) 1 =
      H₁ ⟨0, hN⟩ ⟨0, hN⟩ := by
  rcases (Matrix.CompactSVD.isCompactSVD_iff D H₀).mp hD with ⟨hU, hV, _, _⟩
  have hUU : D.U * D.Uᵀ = 1 := matrix_mul_eq_one_comm hU
  have hVV : D.V * D.Vᵀ = 1 := matrix_mul_eq_one_comm hV
  refine ltiImpulse_eraRealized_one_of_proj_eq hN hN hpos ?_
  calc
    D.U * D.Uᵀ * H₁ * D.V * D.Vᵀ
        = (D.U * D.Uᵀ) * H₁ * (D.V * D.Vᵀ) := by simp only [Matrix.mul_assoc]
    _ = H₁ := by rw [hUU, hVV, Matrix.one_mul, Matrix.mul_one]

end RealizationTheorems

/-! ### 5. Non-Vacuity and Sharpness Witnesses (`Fin 2`) -/

section Witnesses

/-- Non-diagonal `2 × 2` state-transition matrix `[[1, 1], [0, 2]]` for the benchmark witness. -/
def eraWitnessA : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 1; 0, 2]

/-- Input vector `![0, 1]` for the `Fin 2` ERA benchmark witness. -/
def eraWitnessB : Fin 2 → ℝ :=
  ![0, 1]

/-- Output vector `![1, 0]` for the `Fin 2` ERA benchmark witness. -/
def eraWitnessC : Fin 2 → ℝ :=
  ![1, 0]

/-- `eraWitnessA` has nonzero upper-right off-diagonal entry `1`. -/
theorem eraWitnessA_offDiag_ne_zero : eraWitnessA 0 1 ≠ 0 := by
  simp [eraWitnessA]

private lemma eraWitnessA_pow_mulVec (k : ℕ) :
    eraWitnessA ^ k *ᵥ eraWitnessB = ![(2 : ℝ) ^ k - 1, (2 : ℝ) ^ k] := by
  induction k with
  | zero =>
    ext i
    fin_cases i <;> simp [eraWitnessB]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    ext i
    fin_cases i <;> simp [eraWitnessA, Matrix.mulVec, dotProduct, Fin.sum_univ_two, pow_succ] <;>
      ring

/-- Exact closed-form impulse response `h_k^δ = 2^k - 1` of the `Fin 2` benchmark system. -/
theorem ltiImpulse_eraWitness_apply (k : ℕ) :
    ltiImpulse eraWitnessA eraWitnessB eraWitnessC k = (2 : ℝ) ^ k - 1 := by
  rw [ltiImpulse_def, eraWitnessA_pow_mulVec]
  simp [eraWitnessC, dotProduct, Fin.sum_univ_two]

private lemma hankelMatrix_eraWitness_zero_det :
    (hankelMatrix (ltiImpulse eraWitnessA eraWitnessB eraWitnessC) 2 2 0).det = -1 := by
  rw [Matrix.det_fin_two]
  simp only [hankelMatrix_apply, Fin.val_zero, Fin.val_one, Nat.reduceAdd,
    ltiImpulse_eraWitness_apply]
  norm_num

/-- **Positive Non-Vacuity Witness (`Fin 2`)**: the non-diagonal `2 × 2` LTI system
`(eraWitnessA, eraWitnessB, eraWitnessC)` admits an ordered thin SVD `D` of its `2 × 2` Hankel
matrix via `Matrix.exists_orderedThinSVD` with strictly positive singular values `0 < D.s k`,
and its balanced ERA realization `(eraRealizedA D H₁, eraRealizedB D _, eraRealizedC D _)`
reproduces `ltiImpulse eraWitnessA eraWitnessB eraWitnessC k = 2^k - 1` for every `k : ℕ`. -/
theorem exists_eraRealized_witness_fin_two :
    let H₀ := hankelMatrix (ltiImpulse eraWitnessA eraWitnessB eraWitnessC) 2 2 0
    let H₁ := hankelMatrix (ltiImpulse eraWitnessA eraWitnessB eraWitnessC) 2 2 1
    ∃ D : Matrix.CompactSVD 2 2 2,
      D.IsOrderedThinSVD H₀ ∧
      (∀ k : Fin 2, 0 < D.s k) ∧
      ∀ k : ℕ,
        ltiImpulse (eraRealizedA D H₁) (eraRealizedB D (by decide))
          (eraRealizedC D (by decide)) k =
          ltiImpulse eraWitnessA eraWitnessB eraWitnessC k := by
  intro H₀ H₁
  obtain ⟨D0, hD0⟩ := Matrix.exists_orderedThinSVD H₀
  let D : Matrix.CompactSVD 2 2 2 := D0.castRank (by decide)
  have hD : D.IsOrderedThinSVD H₀ := by
    refine ⟨hD0.1.castRank (by decide), fun i j hij ↦ hD0.2 ?_⟩
    exact hij
  have hDcomp : D.IsCompactSVD H₀ := (Matrix.CompactSVD.isOrderedThinSVD_iff D H₀).mp hD |>.1
  have hDet : H₀.det ≠ 0 := by
    rw [hankelMatrix_eraWitness_zero_det]
    norm_num
  have hpos : ∀ k : Fin 2, 0 < D.s k := by
    have hEval : H₀ = D.U * Matrix.diagonal D.s * D.Vᵀ := by
      rw [← Matrix.CompactSVD.eval_def]
      exact (Matrix.CompactSVD.isCompactSVD_iff D H₀).mp hDcomp |>.2.2.2
    have hdetEq : H₀.det = D.U.det * (D.s 0 * D.s 1) * D.Vᵀ.det := by
      have hcongr := congrArg Matrix.det hEval
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two] at hcongr
      exact hcongr
    have hprod : D.s 0 * D.s 1 ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_mul] at hdetEq
      exact hDet hdetEq
    have hnn := (Matrix.CompactSVD.isCompactSVD_iff D H₀).mp hDcomp |>.2.2.1
    intro k
    fin_cases k
    · exact lt_of_le_of_ne (hnn 0) (Ne.symm (left_ne_zero_of_mul hprod))
    · exact lt_of_le_of_ne (hnn 1) (Ne.symm (right_ne_zero_of_mul hprod))
  have hH₀ : H₀ = eraObservability eraWitnessA eraWitnessC 2 *
      eraControllability eraWitnessA eraWitnessB 2 := by
    simpa only [H₀, pow_zero, Matrix.mul_one] using
      hankelMatrix_ltiImpulse_eq eraWitnessA eraWitnessB eraWitnessC 2 2 0
  have hH₁ : H₁ = eraObservability eraWitnessA eraWitnessC 2 * eraWitnessA *
      eraControllability eraWitnessA eraWitnessB 2 := by
    simpa only [H₁, pow_one] using
      hankelMatrix_ltiImpulse_eq eraWitnessA eraWitnessB eraWitnessC 2 2 1
  exact ⟨D, hD, hpos, ltiImpulse_eraRealized_eq (by decide) (by decide) hDcomp hpos hH₀ hH₁⟩

/-- **Sharpness Witness (`Fin 2`)**: the singular-value positivity hypothesis `∀ k, 0 < D.s k`
cannot be dropped from the ERA similarity and reproduction theorems; when a singular value
vanishes (`D.s 0 = 0`), `D.IsCompactSVD H₀` and `H₀ = 𝒪 * 𝒞` can hold while `T * S ≠ 1`. -/
theorem exists_not_eraLeftTransform_mul_eraRightTransform_fin_two :
    ∃ (D : Matrix.CompactSVD 2 2 2) (H₀ : Matrix (Fin 2) (Fin 2) ℝ)
      (A : Matrix (Fin 2) (Fin 2) ℝ) (B C : Fin 2 → ℝ),
      D.IsCompactSVD H₀ ∧
      H₀ = eraObservability A C 2 * eraControllability A B 2 ∧
      eraLeftTransform D A C * eraRightTransform D A B ≠ 1 := by
  let D : Matrix.CompactSVD 2 2 2 := ⟨1, fun _ ↦ 0, 1⟩
  refine ⟨D, 0, 0, 0, 0, ?_, ?_, ?_⟩
  · rw [Matrix.CompactSVD.isCompactSVD_def]
    exact ⟨Matrix.isOrthonormalCols_one, Matrix.isOrthonormalCols_one,
      fun _ ↦ le_rfl, by simp [D, Matrix.CompactSVD.eval_def]⟩
  · ext i j
    simp [eraObservability_apply, eraControllability_apply, Matrix.mul_apply]
  · intro h1
    have h00 := congrFun (congrFun h1 0) 0
    simp [eraLeftTransform_def, eraRightTransform_def, eraDiagInvSqrt_def, D,
      Matrix.mul_apply] at h00

end Witnesses

end Papers.arxiv_2202_00351
