module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yashuai Cao, Tiejun Lv, Wei Ni,
   "Two-Timescale Optimization for Intelligent Reflecting Surface-Assisted MIMO Transmission in
   Fast-Changing Channels", arXiv:2206.07276 (v1), https://arxiv.org/abs/2206.07276. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.RadonTransform.BesselZero
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# IRS-Assisted MIMO Channel Model, SVD-ZF Detection, and SINR

System model, array steering vectors, Kronecker factorization, Rician and autoregressive channel
evolution, zero-forcing (ZF) detection, and per-stream signal-to-interference-plus-noise ratio
(SINR) for two-timescale intelligent reflecting surface (IRS)-assisted MIMO transmission in
fast-changing channels.

## Main declarations

- `bsSteeringVec`, `irsRowSteeringVec`, `irsColSteeringVec`, `irsUspaSteeringVec`: uniform
  linear and uniform square planar array (USPA) steering vectors (`TWC_final.tex` Eqs. 2–3).
- `irsUspaSteeringVec_eq_kronecker`: Kronecker product factorization
  `b(φ_e, φ_a) = b_{N_y}(φ_e, φ_a) ⊗ b_{N_x}(φ_e)` (`TWC_final.tex` Eq. 3).
- `bsIrsLoSChannel`, `bsIrsLoSChannel_mul_conjTranspose_self`: rank-one line-of-sight BS-IRS
  channel `G = √L_br · a(φ) · b(φ_e, φ_a)ᴴ` and its Gram matrix (`TWC_final.tex` Eq. 1).
- `jakesCorrelation`, `jakesCorrelation_zero`, `ricianChannel`, `arChannelStep`,
  `aggregatedErrorVariance_eq`: Rician decomposition, first-order autoregressive temporal
  evolution with Jakes' correlation `ρ = J₀(2π f̄_d)`, and variance conservation under combined
  channel aging and estimation error (`TWC_final.tex` Eqs. 4–6).
- `irsReflectionMatrix`, `irsReflectionMatrix_mul_conjTranspose_self`, `effectiveChannel`,
  `equivalentChannel`, `zfDetectorMatrix`, `zfDetectorMatrix_mul_conjTranspose_eq_one`,
  `zfEqualizedSignal_eq`, `zfNoiseCovariance_eq`, `streamSinr`, `invCovDiag`,
  `invCovDiag_pos_of_posDef`: unit-modulus IRS reflection matrix, effective and equivalent
  channels, ZF detector inter-stream interference cancellation, post-combining noise covariance
  `σ_n² Φ⁻¹`, and per-stream SINR (`TWC_final.tex` Eqs. 7–10, 12).

## Source correspondence

Anchored to `TWC_final.tex` (`arXiv:2206.07276v1`, Section II):
- Section II-A: `bsSteeringVec`, `irsRowSteeringVec`, `irsColSteeringVec`,
  `irsUspaSteeringVec`, `irsUspaSteeringVec_eq_kronecker`, `bsIrsLoSChannel`,
  `jakesCorrelation`, `ricianChannel`, `arChannelStep`, `aggregatedErrorVariance_eq`.
- Section II-B: `irsReflectionMatrix`, `effectiveChannel`,
  `equivalentChannel`, `zfDetectorMatrix`, `zfDetectorMatrix_mul_conjTranspose_eq_one`,
  `zfEqualizedSignal_eq`, `zfNoiseCovariance_eq`, `streamSinr`, `invCovDiag_pos_of_posDef`.
-/

public section

noncomputable section

open Complex Matrix
open scoped BigOperators ComplexOrder Kronecker Matrix

namespace Papers.arxiv_2206_07276

/-! ### Section 1: Array Steering Vectors and Kronecker Factorization -/

section SteeringVectors

/-- BS uniform linear array steering vector `a(φ) ∈ ℂ^{N_t × 1}` with entry
`exp(-j · 2π · k · (d / λ) · sin φ)` (`TWC_final.tex` Eq. 2). -/
@[nolint defsWithUnderscore]
def bsSteeringVec (N_t : ℕ) (d lam phi : ℝ) : Matrix (Fin N_t) (Fin 1) ℂ :=
  Matrix.of fun k _ ↦
    Complex.exp (-Complex.I * (2 * Real.pi * (k.1 : ℂ) * (d / lam) * Real.sin phi))

lemma bsSteeringVec_def (N_t : ℕ) (d lam phi : ℝ) :
    bsSteeringVec N_t d lam phi = Matrix.of fun k _ ↦
      Complex.exp (-Complex.I * (2 * Real.pi * (k.1 : ℂ) * (d / lam) * Real.sin phi)) := by
  rfl

@[simp, grind =]
lemma bsSteeringVec_apply (N_t : ℕ) (d lam phi : ℝ) (k : Fin N_t) (j : Fin 1) :
    bsSteeringVec N_t d lam phi k j =
      Complex.exp (-Complex.I * (2 * Real.pi * (k.1 : ℂ) * (d / lam) * Real.sin phi)) := by
  rfl

/-- IRS column-direction steering vector `b_{N_y}(φ_e, φ_a) ∈ ℂ^{N_y × 1}` with entry
`exp(-j · 2π · n_y · (d / λ) · sin φ_e · sin φ_a)` (`TWC_final.tex` Eq. 3). -/
@[nolint defsWithUnderscore]
def irsColSteeringVec (N_y : ℕ) (d lam phi_e phi_a : ℝ) : Matrix (Fin N_y) (Fin 1) ℂ :=
  Matrix.of fun n_y _ ↦
    Complex.exp (-Complex.I *
      (2 * Real.pi * (n_y.1 : ℂ) * (d / lam) * Real.sin phi_e * Real.sin phi_a))

lemma irsColSteeringVec_def (N_y : ℕ) (d lam phi_e phi_a : ℝ) :
    irsColSteeringVec N_y d lam phi_e phi_a = Matrix.of fun n_y _ ↦
      Complex.exp (-Complex.I *
        (2 * Real.pi * (n_y.1 : ℂ) * (d / lam) * Real.sin phi_e * Real.sin phi_a)) := by
  rfl

@[simp, grind =]
lemma irsColSteeringVec_apply (N_y : ℕ) (d lam phi_e phi_a : ℝ) (n_y : Fin N_y) (j : Fin 1) :
    irsColSteeringVec N_y d lam phi_e phi_a n_y j =
      Complex.exp (-Complex.I *
        (2 * Real.pi * (n_y.1 : ℂ) * (d / lam) * Real.sin phi_e * Real.sin phi_a)) := by
  rfl

/-- IRS row-direction steering vector `b_{N_x}(φ_e) ∈ ℂ^{N_x × 1}` with entry
`exp(-j · 2π · n_x · (d / λ) · cos φ_e)` (`TWC_final.tex` Eq. 3). -/
@[nolint defsWithUnderscore]
def irsRowSteeringVec (N_x : ℕ) (d lam phi_e : ℝ) : Matrix (Fin N_x) (Fin 1) ℂ :=
  Matrix.of fun n_x _ ↦
    Complex.exp (-Complex.I * (2 * Real.pi * (n_x.1 : ℂ) * (d / lam) * Real.cos phi_e))

lemma irsRowSteeringVec_def (N_x : ℕ) (d lam phi_e : ℝ) :
    irsRowSteeringVec N_x d lam phi_e = Matrix.of fun n_x _ ↦
      Complex.exp (-Complex.I * (2 * Real.pi * (n_x.1 : ℂ) * (d / lam) * Real.cos phi_e)) := by
  rfl

@[simp, grind =]
lemma irsRowSteeringVec_apply (N_x : ℕ) (d lam phi_e : ℝ) (n_x : Fin N_x) (j : Fin 1) :
    irsRowSteeringVec N_x d lam phi_e n_x j =
      Complex.exp (-Complex.I * (2 * Real.pi * (n_x.1 : ℂ) * (d / lam) * Real.cos phi_e)) := by
  rfl

/-- IRS uniform square planar array (USPA) steering vector `b(φ_e, φ_a) ∈ ℂ^{(N_y × N_x) × 1}`
(`TWC_final.tex` Eq. 3). -/
@[nolint defsWithUnderscore]
def irsUspaSteeringVec (N_y N_x : ℕ) (d lam phi_e phi_a : ℝ) :
    Matrix (Fin N_y × Fin N_x) (Fin 1) ℂ :=
  Matrix.of fun p _ ↦
    Complex.exp (-Complex.I * (2 * Real.pi * (d / lam) *
      ((p.1.1 : ℂ) * Real.sin phi_e * Real.sin phi_a +
        (p.2.1 : ℂ) * Real.cos phi_e)))

lemma irsUspaSteeringVec_def (N_y N_x : ℕ) (d lam phi_e phi_a : ℝ) :
    irsUspaSteeringVec N_y N_x d lam phi_e phi_a = Matrix.of fun p _ ↦
      Complex.exp (-Complex.I * (2 * Real.pi * (d / lam) *
        ((p.1.1 : ℂ) * Real.sin phi_e * Real.sin phi_a +
          (p.2.1 : ℂ) * Real.cos phi_e))) := by
  rfl

@[simp, grind =]
lemma irsUspaSteeringVec_apply (N_y N_x : ℕ) (d lam phi_e phi_a : ℝ)
    (p : Fin N_y × Fin N_x) (j : Fin 1) :
    irsUspaSteeringVec N_y N_x d lam phi_e phi_a p j =
      Complex.exp (-Complex.I * (2 * Real.pi * (d / lam) *
        ((p.1.1 : ℂ) * Real.sin phi_e * Real.sin phi_a +
          (p.2.1 : ℂ) * Real.cos phi_e))) := by
  rfl

/-- Kronecker product factorization `b(φ_e, φ_a) = b_{N_y}(φ_e, φ_a) ⊗ b_{N_x}(φ_e)` of the
USPA steering vector (`TWC_final.tex` Eq. 3). -/
theorem irsUspaSteeringVec_eq_kronecker (N_y N_x : ℕ) (d lam phi_e phi_a : ℝ) :
    irsUspaSteeringVec N_y N_x d lam phi_e phi_a =
      (irsColSteeringVec N_y d lam phi_e phi_a ⊗ₖ irsRowSteeringVec N_x d lam phi_e).submatrix
        id (fun j : Fin 1 ↦ (j, j)) := by
  ext ⟨n_y, n_x⟩ j
  simp only [irsUspaSteeringVec_apply, Matrix.submatrix_apply, id_eq, Matrix.kronecker_apply,
    irsColSteeringVec_apply, irsRowSteeringVec_apply, ← Complex.exp_add]
  congr 1
  ring

private lemma star_exp_neg_I_mul_real (r : ℝ) :
    star (Complex.exp (-Complex.I * (r : ℂ))) * Complex.exp (-Complex.I * (r : ℂ)) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp [Complex.conj_ofReal]

/-- Every entry of `bsSteeringVec` has unit modulus, so `a(φ)ᴴ * a(φ) = N_t · I_1`. -/
theorem bsSteeringVec_conjTranspose_mul_self (N_t : ℕ) (d lam phi : ℝ) :
    (bsSteeringVec N_t d lam phi)ᴴ * bsSteeringVec N_t d lam phi =
      (N_t : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j
  fin_cases i; fin_cases j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bsSteeringVec_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have hterm (k : Fin N_t) :
      star (Complex.exp
        (-Complex.I * (2 * Real.pi * (k.1 : ℂ) * (d / lam) * Real.sin phi))) *
      Complex.exp
        (-Complex.I * (2 * Real.pi * (k.1 : ℂ) * (d / lam) * Real.sin phi)) = 1 := by
    exact_mod_cast star_exp_neg_I_mul_real (2 * Real.pi * (k.1 : ℝ) * (d / lam) * Real.sin phi)
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Every entry of `irsUspaSteeringVec` has unit modulus, so `b(φ_e, φ_a)ᴴ * b(φ_e, φ_a) = N · I_1`
where `N = N_y * N_x`. -/
theorem irsUspaSteeringVec_conjTranspose_mul_self (N_y N_x : ℕ) (d lam phi_e phi_a : ℝ) :
    (irsUspaSteeringVec N_y N_x d lam phi_e phi_a)ᴴ * irsUspaSteeringVec N_y N_x d lam phi_e phi_a =
      ((N_y * N_x : ℕ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j
  fin_cases i; fin_cases j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, irsUspaSteeringVec_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have hterm (p : Fin N_y × Fin N_x) :
      star (Complex.exp (-Complex.I * (2 * Real.pi * (d / lam) *
        ((p.1.1 : ℂ) * Real.sin phi_e * Real.sin phi_a +
          (p.2.1 : ℂ) * Real.cos phi_e)))) *
      Complex.exp (-Complex.I * (2 * Real.pi * (d / lam) *
        ((p.1.1 : ℂ) * Real.sin phi_e * Real.sin phi_a +
          (p.2.1 : ℂ) * Real.cos phi_e))) = 1 := by
    exact_mod_cast star_exp_neg_I_mul_real
      (2 * Real.pi * (d / lam) *
        ((p.1.1 : ℝ) * Real.sin phi_e * Real.sin phi_a + (p.2.1 : ℝ) * Real.cos phi_e))
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- Rank-one line-of-sight BS-IRS channel `G = √L_br · a(φ) · b(φ_e, φ_a)ᴴ`
(`TWC_final.tex` Eq. 1). -/
@[nolint defsWithUnderscore]
def bsIrsLoSChannel (N_t N_y N_x : ℕ) (L_br d lam phi phi_e phi_a : ℝ) :
    Matrix (Fin N_t) (Fin N_y × Fin N_x) ℂ :=
  (Real.sqrt L_br : ℂ) •
    (bsSteeringVec N_t d lam phi * (irsUspaSteeringVec N_y N_x d lam phi_e phi_a)ᴴ)

lemma bsIrsLoSChannel_def (N_t N_y N_x : ℕ) (L_br d lam phi phi_e phi_a : ℝ) :
    bsIrsLoSChannel N_t N_y N_x L_br d lam phi phi_e phi_a =
      (Real.sqrt L_br : ℂ) •
        (bsSteeringVec N_t d lam phi * (irsUspaSteeringVec N_y N_x d lam phi_e phi_a)ᴴ) := by
  rfl

/-- Gram matrix of the rank-one BS-IRS channel `G * Gᴴ = L_br · (N_y * N_x) · a(φ) a(φ)ᴴ`
for `L_br ≥ 0`. -/
theorem bsIrsLoSChannel_mul_conjTranspose_self (N_t N_y N_x : ℕ) {L_br : ℝ} (hL : 0 ≤ L_br)
    (d lam phi phi_e phi_a : ℝ) :
    bsIrsLoSChannel N_t N_y N_x L_br d lam phi phi_e phi_a *
        (bsIrsLoSChannel N_t N_y N_x L_br d lam phi phi_e phi_a)ᴴ =
      ((L_br * ((N_y * N_x : ℕ) : ℝ)) : ℂ) •
        (bsSteeringVec N_t d lam phi * (bsSteeringVec N_t d lam phi)ᴴ) := by
  rw [bsIrsLoSChannel_def, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul]
  have hsq : ((Real.sqrt L_br : ℂ) * (Real.sqrt L_br : ℂ)) = (L_br : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hL
  rw [hsq]
  calc
    (L_br : ℂ) •
        (bsSteeringVec N_t d lam phi * (irsUspaSteeringVec N_y N_x d lam phi_e phi_a)ᴴ *
          (irsUspaSteeringVec N_y N_x d lam phi_e phi_a * (bsSteeringVec N_t d lam phi)ᴴ))
      = (L_br : ℂ) •
          (bsSteeringVec N_t d lam phi *
            ((irsUspaSteeringVec N_y N_x d lam phi_e phi_a)ᴴ *
              irsUspaSteeringVec N_y N_x d lam phi_e phi_a) *
            (bsSteeringVec N_t d lam phi)ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = (L_br : ℂ) •
          (bsSteeringVec N_t d lam phi *
            (((N_y * N_x : ℕ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
            (bsSteeringVec N_t d lam phi)ᴴ) := by
        rw [irsUspaSteeringVec_conjTranspose_mul_self]
    _ = ((L_br * ((N_y * N_x : ℕ) : ℝ)) : ℂ) •
          (bsSteeringVec N_t d lam phi * (bsSteeringVec N_t d lam phi)ᴴ) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul,
          Complex.ofReal_natCast]

end SteeringVectors

/-! ### Section 2: Rician Fading, AR(1) Temporal Evolution, and Error Aggregation -/

section TemporalChannelModel

/-- Jakes' temporal correlation coefficient `ρ = J₀(2π f̄_d)` (`TWC_final.tex` Eq. 6). -/
@[nolint defsWithUnderscore]
def jakesCorrelation (f_d_norm : ℝ) : ℝ :=
  Real.besselJ 0 (2 * Real.pi * f_d_norm)

lemma jakesCorrelation_def (f_d_norm : ℝ) :
    jakesCorrelation f_d_norm = Real.besselJ 0 (2 * Real.pi * f_d_norm) := by
  rfl

/-- At zero normalized Doppler frequency `f̄_d = 0`, Jakes' correlation equals `1`
(`TWC_final.tex` Section IV-C). -/
@[simp]
theorem jakesCorrelation_zero : jakesCorrelation 0 = 1 := by
  simp [jakesCorrelation_def, Real.besselJ_zero]

/-- Rician fading channel `H = √L · (κ · H̄ + √(1 - κ²) · H̃)` (`TWC_final.tex` Eqs. 4–5). -/
@[nolint defsWithUnderscore]
def ricianChannel {ι₁ ι₂ : Type*} (L kappa : ℝ) (H_los H_nlos : Matrix ι₁ ι₂ ℂ) :
    Matrix ι₁ ι₂ ℂ :=
  (Real.sqrt L : ℂ) •
    ((kappa : ℂ) • H_los + (Real.sqrt (1 - kappa ^ 2) : ℂ) • H_nlos)

lemma ricianChannel_def {ι₁ ι₂ : Type*} (L kappa : ℝ) (H_los H_nlos : Matrix ι₁ ι₂ ℂ) :
    ricianChannel L kappa H_los H_nlos =
      (Real.sqrt L : ℂ) •
        ((kappa : ℂ) • H_los + (Real.sqrt (1 - kappa ^ 2) : ℂ) • H_nlos) := by
  rfl

/-- First-order autoregressive temporal update `H̃[t] = ρ · H̃[t-1] + E[t]`
(`TWC_final.tex` Eq. 6). -/
@[nolint defsWithUnderscore]
def arChannelStep {ι₁ ι₂ : Type*} (rho : ℝ) (H_prev E : Matrix ι₁ ι₂ ℂ) : Matrix ι₁ ι₂ ℂ :=
  (rho : ℂ) • H_prev + E

lemma arChannelStep_def {ι₁ ι₂ : Type*} (rho : ℝ) (H_prev E : Matrix ι₁ ι₂ ℂ) :
    arChannelStep rho H_prev E = (rho : ℂ) • H_prev + E := by
  rfl

/-- Variance conservation under combined channel aging and estimation error:
`(1 - ρ'²)(1 - σ_e²) + (1 - ρ'²) σ_e² = 1 - ρ'²` (`TWC_final.tex` Section II-A). -/
theorem aggregatedErrorVariance_eq (rho' sigma_e : ℝ) :
    (1 - rho' ^ 2) * (1 - sigma_e ^ 2) + (1 - rho' ^ 2) * sigma_e ^ 2 = 1 - rho' ^ 2 := by
  ring

end TemporalChannelModel

/-! ### Section 3: IRS Reflection Matrix, Effective Channel, ZF Detection, and SINR -/

section ZfDetectionAndSinr

/-- Diagonal unit-modulus IRS reflection matrix `Θ = diag(exp(j θ))` (`TWC_final.tex` Eq. 7). -/
@[nolint defsWithUnderscore]
def irsReflectionMatrix {N : Type*} [DecidableEq N] (theta : N → ℝ) : Matrix N N ℂ :=
  Matrix.diagonal fun n ↦ Complex.exp (Complex.I * (theta n : ℂ))

lemma irsReflectionMatrix_def {N : Type*} [DecidableEq N] (theta : N → ℝ) :
    irsReflectionMatrix theta =
      Matrix.diagonal fun n ↦ Complex.exp (Complex.I * (theta n : ℂ)) := by
  rfl

@[simp, grind =]
lemma irsReflectionMatrix_apply_diag {N : Type*} [DecidableEq N] (theta : N → ℝ) (n : N) :
    irsReflectionMatrix theta n n = Complex.exp (Complex.I * (theta n : ℂ)) := by
  simp [irsReflectionMatrix_def]

/-- Conjugate transpose of `irsReflectionMatrix theta` is `diag(exp(-j θ))`. -/
theorem irsReflectionMatrix_conjTranspose {N : Type*} [DecidableEq N] (theta : N → ℝ) :
    (irsReflectionMatrix theta)ᴴ =
      Matrix.diagonal fun n ↦ Complex.exp (-Complex.I * (theta n : ℂ)) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [irsReflectionMatrix_def, ← Complex.exp_conj]
  · simp [irsReflectionMatrix_def, hij, Ne.symm hij]

/-- Every IRS reflection matrix `Θ = diag(exp(j θ))` is unitary: `Θ * Θᴴ = I_N`
(`TWC_final.tex` Eq. 11b). -/
theorem irsReflectionMatrix_mul_conjTranspose_self {N : Type*} [Fintype N] [DecidableEq N]
    (theta : N → ℝ) :
    irsReflectionMatrix theta * (irsReflectionMatrix theta)ᴴ = 1 := by
  rw [irsReflectionMatrix_conjTranspose, irsReflectionMatrix_def, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  funext n
  rw [← Complex.exp_add]
  simp

/-- Every IRS reflection matrix `Θ = diag(exp(j θ))` satisfies `Θᴴ * Θ = I_N`. -/
theorem irsReflectionMatrix_conjTranspose_mul_self {N : Type*} [Fintype N] [DecidableEq N]
    (theta : N → ℝ) :
    (irsReflectionMatrix theta)ᴴ * irsReflectionMatrix theta = 1 := by
  rw [irsReflectionMatrix_conjTranspose, irsReflectionMatrix_def, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  funext n
  rw [← Complex.exp_add]
  simp

/-- Effective BS-to-UE channel `Ȟ = H_d + G * Θ * H_r ∈ ℂ^{N_t × N_r}` (`TWC_final.tex` Eq. 7). -/
@[nolint defsWithUnderscore]
def effectiveChannel {N_t N N_r : Type*} [Fintype N]
    (H_d : Matrix N_t N_r ℂ) (G : Matrix N_t N ℂ) (Theta : Matrix N N ℂ)
    (H_r : Matrix N N_r ℂ) : Matrix N_t N_r ℂ :=
  H_d + G * Theta * H_r

lemma effectiveChannel_def {N_t N N_r : Type*} [Fintype N]
    (H_d : Matrix N_t N_r ℂ) (G : Matrix N_t N ℂ) (Theta : Matrix N N ℂ)
    (H_r : Matrix N N_r ℂ) :
    effectiveChannel H_d G Theta H_r = H_d + G * Theta * H_r := by
  rfl

/-- Equivalent end-to-end channel `H̲[t] = V[t-1]ᴴ * Ȟ[t] ∈ ℂ^{M × N_r}`
(`TWC_final.tex` Eq. 8). -/
@[nolint defsWithUnderscore]
def equivalentChannel {N_t M N_r : Type*} [Fintype N_t]
    (V : Matrix N_t M ℂ) (H_eff : Matrix N_t N_r ℂ) : Matrix M N_r ℂ :=
  Vᴴ * H_eff

lemma equivalentChannel_def {N_t M N_r : Type*} [Fintype N_t]
    (V : Matrix N_t M ℂ) (H_eff : Matrix N_t N_r ℂ) :
    equivalentChannel V H_eff = Vᴴ * H_eff := by
  rfl

/-- Equivalent channel Gram matrix `Φ[t] = H̲[t] * H̲[t]ᴴ ∈ ℂ^{M × M}` (`TWC_final.tex` Eq. 12). -/
@[nolint defsWithUnderscore]
def equivalentCovMatrix {M N_r : Type*} [Fintype N_r] (H_eq : Matrix M N_r ℂ) : Matrix M M ℂ :=
  H_eq * H_eqᴴ

lemma equivalentCovMatrix_def {M N_r : Type*} [Fintype N_r] (H_eq : Matrix M N_r ℂ) :
    equivalentCovMatrix H_eq = H_eq * H_eqᴴ := by
  rfl

theorem equivalentCovMatrix_isHermitian {M N_r : Type*} [Fintype N_r] (H_eq : Matrix M N_r ℂ) :
    (equivalentCovMatrix H_eq).IsHermitian := by
  rw [equivalentCovMatrix_def]
  exact Matrix.isHermitian_mul_conjTranspose_self H_eq

theorem equivalentCovMatrix_posSemidef {M N_r : Type*} [Fintype N_r]
    (H_eq : Matrix M N_r ℂ) :
    (equivalentCovMatrix H_eq).PosSemidef := by
  rw [equivalentCovMatrix_def]
  exact Matrix.posSemidef_self_mul_conjTranspose H_eq

/-- Zero-forcing (ZF) detection matrix `W_r[t] = (H̲[t] * H̲[t]ᴴ)⁻¹ * H̲[t] ∈ ℂ^{M × N_r}`
(`TWC_final.tex` Eq. 8). -/
@[nolint defsWithUnderscore]
def zfDetectorMatrix {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    (H_eq : Matrix M N_r ℂ) : Matrix M N_r ℂ :=
  (equivalentCovMatrix H_eq)⁻¹ * H_eq

lemma zfDetectorMatrix_def {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    (H_eq : Matrix M N_r ℂ) :
    zfDetectorMatrix H_eq = (equivalentCovMatrix H_eq)⁻¹ * H_eq := by
  rfl

/-- Inter-stream interference cancellation: when `Φ = H̲ H̲ᴴ` is invertible, `W_r * H̲ᴴ = I_M`
(`TWC_final.tex` Eq. 9). -/
theorem zfDetectorMatrix_mul_conjTranspose_eq_one {M N_r : Type*} [Fintype M] [Fintype N_r]
    [DecidableEq M] {H_eq : Matrix M N_r ℂ} (hPhi : IsUnit (equivalentCovMatrix H_eq).det) :
    zfDetectorMatrix H_eq * H_eqᴴ = 1 := by
  rw [zfDetectorMatrix_def, Matrix.mul_assoc]
  exact Matrix.nonsing_inv_mul _ hPhi

/-- Received equalized signal identity `W_r * (Ȟᴴ V Λ^{1/2} x + n) = Λ^{1/2} x + W_r n`
(`TWC_final.tex` Eq. 9). -/
theorem zfEqualizedSignal_eq {N_t M N_r K : Type*} [Fintype N_t] [Fintype M] [Fintype N_r]
    [DecidableEq M] (V : Matrix N_t M ℂ) (H_eff : Matrix N_t N_r ℂ)
    (LambdaSqrt : Matrix M M ℂ) (X : Matrix M K ℂ) (Noise : Matrix N_r K ℂ)
    (hPhi : IsUnit (equivalentCovMatrix (equivalentChannel V H_eff)).det) :
    zfDetectorMatrix (equivalentChannel V H_eff) *
        (H_effᴴ * V * LambdaSqrt * X + Noise) =
      LambdaSqrt * X + zfDetectorMatrix (equivalentChannel V H_eff) * Noise := by
  have hHconj : H_effᴴ * V = (equivalentChannel V H_eff)ᴴ := by
    rw [equivalentChannel_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [Matrix.mul_add, hHconj, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    zfDetectorMatrix_mul_conjTranspose_eq_one hPhi, Matrix.one_mul]

/-- Post-combining noise covariance identity: for isotropic noise covariance `σ_n² I_{N_r}` and
Hermitian invertible `Φ = H̲ H̲ᴴ`, `W_r * (σ_n² I_{N_r}) * W_rᴴ = σ_n² Φ⁻¹` (`TWC_final.tex`
Eq. 10). -/
theorem zfNoiseCovariance_eq {M N_r : Type*} [Fintype M] [Fintype N_r]
    [DecidableEq M] [DecidableEq N_r]
    (H_eq : Matrix M N_r ℂ) (sigmaSq : ℝ) (hPhi : IsUnit (equivalentCovMatrix H_eq).det) :
    zfDetectorMatrix H_eq * ((sigmaSq : ℂ) • (1 : Matrix N_r N_r ℂ)) *
        (zfDetectorMatrix H_eq)ᴴ =
      (sigmaSq : ℂ) • (equivalentCovMatrix H_eq)⁻¹ := by
  have hInvHerm : ((equivalentCovMatrix H_eq)⁻¹)ᴴ = (equivalentCovMatrix H_eq)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, (equivalentCovMatrix_isHermitian H_eq).eq]
  rw [zfDetectorMatrix_def, Matrix.conjTranspose_mul, hInvHerm, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul]
  congr 1
  calc
    (equivalentCovMatrix H_eq)⁻¹ * H_eq * (H_eqᴴ * (equivalentCovMatrix H_eq)⁻¹)
      = (equivalentCovMatrix H_eq)⁻¹ * (H_eq * H_eqᴴ) * (equivalentCovMatrix H_eq)⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = ((equivalentCovMatrix H_eq)⁻¹ * equivalentCovMatrix H_eq) *
          (equivalentCovMatrix H_eq)⁻¹ := by
        rw [← equivalentCovMatrix_def]
    _ = (equivalentCovMatrix H_eq)⁻¹ := by
        rw [Matrix.nonsing_inv_mul _ hPhi, Matrix.one_mul]

/-- Inverse covariance diagonal factor `f_m(θ)[t] = [(H̲ H̲ᴴ)⁻¹]_{(m,m)}.re`
(`TWC_final.tex` Eq. 12). -/
@[nolint defsWithUnderscore]
def invCovDiag {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    (H_eq : Matrix M N_r ℂ) (m : M) : ℝ :=
  ((equivalentCovMatrix H_eq)⁻¹ m m).re

lemma invCovDiag_def {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    (H_eq : Matrix M N_r ℂ) (m : M) :
    invCovDiag H_eq m = ((equivalentCovMatrix H_eq)⁻¹ m m).re := by
  rfl

/-- Signal-to-interference-plus-noise ratio (SINR) of the `m`-th data stream
`γ_m = P_m / (σ_n² · [(H̲ H̲ᴴ)⁻¹]_{(m,m)}.re)` (`TWC_final.tex` Eqs. 10, 12). -/
@[nolint defsWithUnderscore]
def streamSinr {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    (P : M → ℝ) (sigmaSq : ℝ) (H_eq : Matrix M N_r ℂ) (m : M) : ℝ :=
  P m / (sigmaSq * invCovDiag H_eq m)

lemma streamSinr_def {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    (P : M → ℝ) (sigmaSq : ℝ) (H_eq : Matrix M N_r ℂ) (m : M) :
    streamSinr P sigmaSq H_eq m = P m / (sigmaSq * invCovDiag H_eq m) := by
  rfl

/-- When `H̲ H̲ᴴ` is positive definite, `invCovDiag H_eq m` is strictly positive for every stream
`m`. -/
theorem invCovDiag_pos_of_posDef {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    {H_eq : Matrix M N_r ℂ} (hPos : (equivalentCovMatrix H_eq).PosDef) (m : M) :
    0 < invCovDiag H_eq m := by
  have hInvPos : (equivalentCovMatrix H_eq)⁻¹.PosDef := hPos.inv
  have hdiag := hInvPos.diag_pos (i := m)
  rw [Complex.pos_iff] at hdiag
  exact hdiag.1

/-- Counterexample showing why `TWC_final.tex` Eqs. (7) and (9) apply `W_r` rather than `W_rᴴ`
on the left: even in the square case `M = N_r = 2` (where `W_rᴴ * H̲ᴴ` is well-typed), for
`H̲ = !![1, 1; 0, 1]`, `Φ = H̲ * H̲ᴴ` is invertible and `W_r * H̲ᴴ = 1`, whereas
`W_rᴴ * H̲ᴴ ≠ 1`. -/
theorem zfCombiner_conjTranspose_counterexample :
    let H_eq : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 1; 0, 1]
    IsUnit (equivalentCovMatrix H_eq).det ∧
      zfDetectorMatrix H_eq * H_eqᴴ = 1 ∧
      (zfDetectorMatrix H_eq)ᴴ * H_eqᴴ ≠ 1 := by
  intro H_eq
  have hPhi_eq : equivalentCovMatrix H_eq = !![(2 : ℂ), 1; 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H_eq, equivalentCovMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hdet : (equivalentCovMatrix H_eq).det = 1 := by
    rw [hPhi_eq, Matrix.det_fin_two]
    norm_num
  have hunit : IsUnit (equivalentCovMatrix H_eq).det := by
    rw [hdet]
    exact isUnit_one
  have hcancel : zfDetectorMatrix H_eq * H_eqᴴ = 1 :=
    zfDetectorMatrix_mul_conjTranspose_eq_one hunit
  have hinv_eq : (equivalentCovMatrix H_eq)⁻¹ = !![(1 : ℂ), -1; -1, 2] := by
    rw [Matrix.inv_def, hdet, Ring.inverse_one, one_smul, hPhi_eq, Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hWr : zfDetectorMatrix H_eq = !![(1 : ℂ), 0; -1, 1] := by
    rw [zfDetectorMatrix_def, hinv_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H_eq, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hne : (zfDetectorMatrix H_eq)ᴴ * H_eqᴴ ≠ 1 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
    rw [hWr] at h00
    simp [H_eq, Matrix.mul_apply, Fin.sum_univ_two] at h00
  exact ⟨hunit, hcancel, hne⟩

end ZfDetectionAndSinr

end Papers.arxiv_2206_07276
