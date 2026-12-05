module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilong Chen, Haocheng Hua, Jie Xu,
   "Transmit Optimization for Multi-functional MIMO Systems Integrating Sensing, Communication,
   and Powering", arXiv:2210.16716, https://arxiv.org/abs/2210.16716. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.Realify


/-!
# Multi-Functional MIMO ISAC-SWIPT System Model and Performance Metrics

Formalizes Section II of Yilong Chen, Haocheng Hua, and Jie Xu, *"Transmit Optimization for
Multi-functional MIMO Systems Integrating Sensing, Communication, and Powering"*
(`arXiv:2210.16716v1`):

1. **ULA Steering Vectors and Target Response Matrix**:
   - Half-wavelength uniform linear array (ULA) transmit and receive steering vectors
     `transmitSteering` ($\boldsymbol{a}_t(\theta) \in \mathbb{C}^M$) and `receiveSteering`
     ($\boldsymbol{a}_r(\theta) \in \mathbb{C}^{N_{\text{S}}}$) centered at the array midpoint
     \eqref{atar}.
   - Target response matrix `targetResponse` ($\boldsymbol{A}(\theta) = \boldsymbol{a}_r(\theta)
     \boldsymbol{a}_t(\theta)^T$) and its exact analytic angle derivative `targetResponseDeriv`
     ($\boldsymbol{\dot{A}}(\theta) = \partial \boldsymbol{A}(\theta) / \partial \theta$),
     verified via `HasDerivAt` (`hasDerivAt_steeringVec`, `hasDerivAt_targetResponse`).
   - Exact ULA norm, derivative-orthogonality, and Gram-matrix identities
     (`star_dotProduct_steeringVec`, `star_dotProduct_steeringVecDeriv`,
     `star_steeringVecDeriv_dotProduct_self`, `conjTranspose_targetResponse_mul_self`,
     `conjTranspose_targetResponseDeriv_mul_targetResponse`,
     `conjTranspose_targetResponseDeriv_mul_self`).

2. **Sensing CRB, Achievable Communication Rate, Harvested Energy, and C-R-E Region**:
   - Angle estimation Cramér–Rao bound `crb` \eqref{CRB1} and Fisher-information determinant
     denominator `crbDenom`, together with nonnegativity and nonsingularity characterizations
     (`crbDenom_nonneg`, `crbDenom_pos_iff`, `crb_nonneg`).
   - Point-to-point MIMO Gaussian achievable rate `achievableRate` \eqref{Rate} in bps/Hz,
     together with concavity (`concaveOn_achievableRate`) and first-order tangent inequality
     (`achievableRate_le_add_trace_sub`) proved via `Matrix.realify` and
     `PaperLib.Analysis.Matrix.LogDet`.
   - Harvested RF power `harvestedEnergy` \eqref{E} and its linearity and nonnegativity properties.
   - Achievable CRB-rate-energy (C-R-E) region `creRegion` \eqref{CRE} and its convexity.

## Main declarations

- `Papers.arxiv_2210_16716.steeringPhaseCoeff`, `Papers.arxiv_2210_16716.steeringVec`,
  `Papers.arxiv_2210_16716.transmitSteering`, `Papers.arxiv_2210_16716.receiveSteering`,
  `Papers.arxiv_2210_16716.steeringVecDeriv`, `Papers.arxiv_2210_16716.targetResponse`,
  `Papers.arxiv_2210_16716.targetResponseDeriv`.
- `Papers.arxiv_2210_16716.hasDerivAt_steeringVec`,
  `Papers.arxiv_2210_16716.hasDerivAt_targetResponse`,
  `Papers.arxiv_2210_16716.star_dotProduct_steeringVec`,
  `Papers.arxiv_2210_16716.star_dotProduct_steeringVecDeriv`,
  `Papers.arxiv_2210_16716.star_steeringVecDeriv_dotProduct_self`,
  `Papers.arxiv_2210_16716.conjTranspose_targetResponse_mul_self`,
  `Papers.arxiv_2210_16716.conjTranspose_targetResponseDeriv_mul_targetResponse`,
  `Papers.arxiv_2210_16716.conjTranspose_targetResponseDeriv_mul_self`.
- `Papers.arxiv_2210_16716.crbDenom`, `Papers.arxiv_2210_16716.crb`,
  `Papers.arxiv_2210_16716.crbDenom_nonneg`, `Papers.arxiv_2210_16716.crbDenom_pos_iff`,
  `Papers.arxiv_2210_16716.crb_nonneg`.
- `Papers.arxiv_2210_16716.idNoisePlusSignal`, `Papers.arxiv_2210_16716.achievableRate`,
  `Papers.arxiv_2210_16716.posDef_idNoisePlusSignal`,
  `Papers.arxiv_2210_16716.achievableRate_nonneg`,
  `Papers.arxiv_2210_16716.concaveOn_achievableRate`,
  `Papers.arxiv_2210_16716.achievableRate_le_add_trace_sub`.
- `Papers.arxiv_2210_16716.harvestedEnergy`, `Papers.arxiv_2210_16716.creRegion`,
  `Papers.arxiv_2210_16716.creRegion_convex`.

## Source correspondence

Anchored to `ISACSWIPT.tex` (`arXiv:2210.16716v1`, Section II):
- `\label{Y}`: `targetResponse`.
- `\label{atar}`: `steeringVec`, `transmitSteering`, `receiveSteering`.
- `\label{CRB1}`: `targetResponseDeriv`, `crbDenom`, `crb`.
- `\label{Rate}`: `idNoisePlusSignal`, `achievableRate`.
- `\label{E}`: `harvestedEnergy`.
- `\label{CRE}`: `creRegion`.

## Formalization Notes

None in Section II (all equations \eqref{Y}–\eqref{CRE} are reproduced faithfully; to avoid
totalized `0 / 0 = 0` division artifacts when target illumination power vanishes, `creRegion`
requires positive target illumination `0 < ((Aᴴ * A * S).trace).re`).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2210_16716

/-! ### ULA Steering Vectors and Target Response Matrix -/

section SteeringVectors

/-- Centered ULA element phase offset `(2 * k - (N - 1)) / 2` for element `k : Fin N`. -/
noncomputable def steeringPhaseCoeff (N : ℕ) (k : Fin N) : ℝ :=
  (2 * (k : ℝ) - ((N : ℝ) - 1)) / 2

lemma steeringPhaseCoeff_def (N : ℕ) (k : Fin N) :
    steeringPhaseCoeff N k = (2 * (k : ℝ) - ((N : ℝ) - 1)) / 2 := rfl

/-- Centered half-wavelength ULA array steering vector `a(θ) ∈ ℂ^N` with entries
`exp(j * ((2k - (N - 1)) / 2) * π * sin θ)`. -/
noncomputable def steeringVec (N : ℕ) (theta : ℝ) : Fin N → ℂ :=
  fun k ↦ Complex.exp
    (Complex.I * ((steeringPhaseCoeff N k * Real.pi * Real.sin theta : ℝ) : ℂ))

lemma steeringVec_def (N : ℕ) (theta : ℝ) :
    steeringVec N theta = fun k ↦
      Complex.exp (Complex.I * ((steeringPhaseCoeff N k * Real.pi * Real.sin theta : ℝ) : ℂ)) :=
  rfl

@[simp, grind =]
lemma steeringVec_apply (N : ℕ) (theta : ℝ) (k : Fin N) :
    steeringVec N theta k =
      Complex.exp (Complex.I * ((steeringPhaseCoeff N k * Real.pi * Real.sin theta : ℝ) : ℂ)) :=
  rfl

/-- H-AP transmit ULA steering vector `a_t(θ) ∈ ℂ^M`. -/
noncomputable def transmitSteering (M : ℕ) (theta : ℝ) : Fin M → ℂ :=
  steeringVec M theta

lemma transmitSteering_def (M : ℕ) (theta : ℝ) :
    transmitSteering M theta = steeringVec M theta := rfl

@[simp, grind =]
lemma transmitSteering_apply (M : ℕ) (theta : ℝ) (k : Fin M) :
    transmitSteering M theta k = steeringVec M theta k := rfl

/-- H-AP sensing receive ULA steering vector `a_r(θ) ∈ ℂ^{N_S}`. -/
noncomputable def receiveSteering (NS : ℕ) (theta : ℝ) : Fin NS → ℂ :=
  steeringVec NS theta

lemma receiveSteering_def (NS : ℕ) (theta : ℝ) :
    receiveSteering NS theta = steeringVec NS theta := rfl

@[simp, grind =]
lemma receiveSteering_apply (NS : ℕ) (theta : ℝ) (k : Fin NS) :
    receiveSteering NS theta k = steeringVec NS theta k := rfl

/-- Analytic angle derivative `∂a(θ)/∂θ` of the centered ULA steering vector. -/
noncomputable def steeringVecDeriv (N : ℕ) (theta : ℝ) : Fin N → ℂ :=
  fun k ↦ Complex.I * ((Real.pi * Real.cos theta : ℝ) : ℂ) *
    ((steeringPhaseCoeff N k : ℝ) : ℂ) * steeringVec N theta k

lemma steeringVecDeriv_def (N : ℕ) (theta : ℝ) :
    steeringVecDeriv N theta = fun k ↦ Complex.I * ((Real.pi * Real.cos theta : ℝ) : ℂ) *
      ((steeringPhaseCoeff N k : ℝ) : ℂ) * steeringVec N theta k := rfl

@[simp, grind =]
lemma steeringVecDeriv_apply (N : ℕ) (theta : ℝ) (k : Fin N) :
    steeringVecDeriv N theta k = Complex.I * ((Real.pi * Real.cos theta : ℝ) : ℂ) *
      ((steeringPhaseCoeff N k : ℝ) : ℂ) * steeringVec N theta k := rfl

/-- Point-target radar response matrix `A(θ) = a_r(θ) a_t(θ)^T ∈ ℂ^{N_S × M}`. -/
noncomputable def targetResponse (NS M : ℕ) (theta : ℝ) : Matrix (Fin NS) (Fin M) ℂ :=
  Matrix.vecMulVec (receiveSteering NS theta) (transmitSteering M theta)

lemma targetResponse_def (NS M : ℕ) (theta : ℝ) :
    targetResponse NS M theta =
      Matrix.vecMulVec (receiveSteering NS theta) (transmitSteering M theta) := rfl

@[simp, grind =]
lemma targetResponse_apply (NS M : ℕ) (theta : ℝ) (i : Fin NS) (j : Fin M) :
    targetResponse NS M theta i j = receiveSteering NS theta i * transmitSteering M theta j := rfl

/-- Analytic angle derivative `Ȧ(θ) = ∂A(θ)/∂θ` of the target response matrix. -/
noncomputable def targetResponseDeriv (NS M : ℕ) (theta : ℝ) : Matrix (Fin NS) (Fin M) ℂ :=
  Matrix.vecMulVec (steeringVecDeriv NS theta) (transmitSteering M theta) +
    Matrix.vecMulVec (receiveSteering NS theta) (steeringVecDeriv M theta)

lemma targetResponseDeriv_def (NS M : ℕ) (theta : ℝ) :
    targetResponseDeriv NS M theta =
      Matrix.vecMulVec (steeringVecDeriv NS theta) (transmitSteering M theta) +
        Matrix.vecMulVec (receiveSteering NS theta) (steeringVecDeriv M theta) := rfl

@[simp, grind =]
lemma targetResponseDeriv_apply (NS M : ℕ) (theta : ℝ) (i : Fin NS) (j : Fin M) :
    targetResponseDeriv NS M theta i j =
      steeringVecDeriv NS theta i * transmitSteering M theta j +
        receiveSteering NS theta i * steeringVecDeriv M theta j := rfl

/-- Entrywise angle derivative of `steeringVec N` equals `steeringVecDeriv N`. -/
theorem hasDerivAt_steeringVec (N : ℕ) (theta : ℝ) (k : Fin N) :
    HasDerivAt (fun t : ℝ ↦ steeringVec N t k) (steeringVecDeriv N theta k) theta := by
  have hsin : HasDerivAt (fun t : ℝ ↦ steeringPhaseCoeff N k * Real.pi * Real.sin t)
      (steeringPhaseCoeff N k * Real.pi * Real.cos theta) theta := by
    simpa [mul_assoc] using (Real.hasDerivAt_sin theta).const_mul (steeringPhaseCoeff N k * Real.pi)
  have hof : HasDerivAt (fun t : ℝ ↦ ((steeringPhaseCoeff N k * Real.pi * Real.sin t : ℝ) : ℂ))
      ((steeringPhaseCoeff N k * Real.pi * Real.cos theta : ℝ) : ℂ) theta :=
    hsin.ofReal_comp
  have hmul : HasDerivAt
      (fun t : ℝ ↦ Complex.I * ((steeringPhaseCoeff N k * Real.pi * Real.sin t : ℝ) : ℂ))
      (Complex.I * ((steeringPhaseCoeff N k * Real.pi * Real.cos theta : ℝ) : ℂ)) theta :=
    hof.const_mul Complex.I
  have hexp : HasDerivAt
      (fun t : ℝ ↦ Complex.exp
        (Complex.I * ((steeringPhaseCoeff N k * Real.pi * Real.sin t : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((steeringPhaseCoeff N k * Real.pi * Real.sin theta : ℝ) : ℂ)) *
        (Complex.I * ((steeringPhaseCoeff N k * Real.pi * Real.cos theta : ℝ) : ℂ))) theta :=
    (Complex.hasDerivAt_exp
      (Complex.I * ((steeringPhaseCoeff N k * Real.pi * Real.sin theta : ℝ) : ℂ))).comp theta hmul
  refine hexp.congr_deriv ?_
  simp only [steeringVecDeriv_apply, steeringVec_apply, Complex.ofReal_mul]
  ring

/-- Entrywise angle derivative of `targetResponse NS M` equals `targetResponseDeriv NS M`. -/
theorem hasDerivAt_targetResponse (NS M : ℕ) (theta : ℝ) (i : Fin NS) (j : Fin M) :
    HasDerivAt (fun t : ℝ ↦ targetResponse NS M t i j)
      (targetResponseDeriv NS M theta i j) theta :=
  (hasDerivAt_steeringVec NS theta i).mul (hasDerivAt_steeringVec M theta j)

private lemma steeringPhaseCoeff_rev (N : ℕ) (k : Fin N) :
    steeringPhaseCoeff N (Fin.rev k) = -steeringPhaseCoeff N k := by
  simp only [steeringPhaseCoeff_def, Fin.val_rev]
  have hk : (k : ℕ) + 1 ≤ N := k.isLt
  have hsub : ((N - ((k : ℕ) + 1) : ℕ) : ℝ) = (N : ℝ) - ((k : ℝ) + 1) := by
    rw [Nat.cast_sub hk, Nat.cast_add, Nat.cast_one]
  rw [hsub]
  ring

/-- The centered ULA phase offsets sum to zero: `∑ k, (2k - (N - 1)) / 2 = 0`. -/
theorem sum_steeringPhaseCoeff_eq_zero (N : ℕ) :
    ∑ k : Fin N, steeringPhaseCoeff N k = 0 := by
  have hrev : ∑ k : Fin N, steeringPhaseCoeff N (Fin.rev k) = ∑ k : Fin N, steeringPhaseCoeff N k :=
    Equiv.sum_comp Fin.revPerm (steeringPhaseCoeff N)
  simp_rw [steeringPhaseCoeff_rev, Finset.sum_neg_distrib] at hrev
  linarith

/-- Sum of squared centered ULA phase offsets: `∑ k : Fin N, c_k^2 = N (N^2 - 1) / 12`. -/
theorem sum_steeringPhaseCoeff_sq (N : ℕ) :
    ∑ k : Fin N, steeringPhaseCoeff N k ^ 2 = (N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ k : Fin n,
        steeringPhaseCoeff (n + 1) k.castSucc = steeringPhaseCoeff n k - 1 / 2 := by
      intro k
      simp only [steeringPhaseCoeff_def, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    have hlast : steeringPhaseCoeff (n + 1) (Fin.last n) = (n : ℝ) / 2 := by
      simp only [steeringPhaseCoeff_def, Fin.val_last, Nat.cast_add, Nat.cast_one]
      ring
    have hsum_cast : ∑ k : Fin n, steeringPhaseCoeff (n + 1) k.castSucc ^ 2 =
        (∑ k : Fin n, steeringPhaseCoeff n k ^ 2) -
          (∑ k : Fin n, steeringPhaseCoeff n k) + (n : ℝ) / 4 := by
      have hexp : ∀ k : Fin n, steeringPhaseCoeff (n + 1) k.castSucc ^ 2 =
          steeringPhaseCoeff n k ^ 2 - steeringPhaseCoeff n k + 1 / 4 := by
        intro k
        rw [hcast k]
        ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hsum_cast, hlast, ih, sum_steeringPhaseCoeff_eq_zero]
    push_cast
    ring

private lemma star_steeringVec_mul_self (N : ℕ) (theta : ℝ) (k : Fin N) :
    star (steeringVec N theta k) * steeringVec N theta k = 1 := by
  rw [steeringVec_apply, Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
  have hzero : -Complex.I * ((steeringPhaseCoeff N k * Real.pi * Real.sin theta : ℝ) : ℂ) +
      Complex.I * ((steeringPhaseCoeff N k * Real.pi * Real.sin theta : ℝ) : ℂ) = 0 := by ring
  rw [hzero, Complex.exp_zero]

/-- Squared Euclidean norm of the ULA steering vector: `a(θ)^H a(θ) = N`. -/
@[simp]
theorem star_dotProduct_steeringVec (N : ℕ) (theta : ℝ) :
    star (steeringVec N theta) ⬝ᵥ steeringVec N theta = (N : ℂ) := by
  simp only [dotProduct, Pi.star_apply, star_steeringVec_mul_self, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Orthogonality of the centered ULA steering vector and its angle derivative:
`a(θ)^H ȧ(θ) = 0`. -/
@[simp]
theorem star_dotProduct_steeringVecDeriv (N : ℕ) (theta : ℝ) :
    star (steeringVec N theta) ⬝ᵥ steeringVecDeriv N theta = 0 := by
  simp only [dotProduct, Pi.star_apply, steeringVecDeriv_apply]
  have hterm : ∀ k : Fin N,
      star (steeringVec N theta k) * (Complex.I * ((Real.pi * Real.cos theta : ℝ) : ℂ) *
        ((steeringPhaseCoeff N k : ℝ) : ℂ) * steeringVec N theta k) =
      Complex.I * ((Real.pi * Real.cos theta : ℝ) : ℂ) *
        ((steeringPhaseCoeff N k : ℝ) : ℂ) := by
    intro k
    calc star (steeringVec N theta k) * (Complex.I * ((Real.pi * Real.cos theta : ℝ) : ℂ) *
          ((steeringPhaseCoeff N k : ℝ) : ℂ) * steeringVec N theta k)
        = Complex.I * ((Real.pi * Real.cos theta : ℝ) : ℂ) *
            ((steeringPhaseCoeff N k : ℝ) : ℂ) *
            (star (steeringVec N theta k) * steeringVec N theta k) := by ring
      _ = Complex.I * ((Real.pi * Real.cos theta : ℝ) : ℂ) *
            ((steeringPhaseCoeff N k : ℝ) : ℂ) := by
          rw [star_steeringVec_mul_self, mul_one]
  simp_rw [hterm, ← Finset.mul_sum, ← Complex.ofReal_sum, sum_steeringPhaseCoeff_eq_zero,
    Complex.ofReal_zero, mul_zero]

/-- Squared Euclidean norm of the ULA steering vector derivative:
`ȧ(θ)^H ȧ(θ) = (N (N^2 - 1) / 12) (π cos θ)^2`. -/
@[simp]
theorem star_steeringVecDeriv_dotProduct_self (N : ℕ) (theta : ℝ) :
    star (steeringVecDeriv N theta) ⬝ᵥ steeringVecDeriv N theta =
      (((N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12 * (Real.pi * Real.cos theta) ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, steeringVecDeriv_apply]
  have hterm : ∀ k : Fin N,
      star (Complex.I * ((Real.pi * Real.cos theta : ℝ) : ℂ) *
        ((steeringPhaseCoeff N k : ℝ) : ℂ) * steeringVec N theta k) *
      (Complex.I * ((Real.pi * Real.cos theta : ℝ) : ℂ) *
        ((steeringPhaseCoeff N k : ℝ) : ℂ) * steeringVec N theta k) =
      (((Real.pi * Real.cos theta) ^ 2 * steeringPhaseCoeff N k ^ 2 : ℝ) : ℂ) := by
    intro k
    simp only [star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    calc star (steeringVec N theta k) * (((steeringPhaseCoeff N k : ℝ) : ℂ) *
            (((Real.pi * Real.cos theta : ℝ) : ℂ) * -Complex.I)) *
          (Complex.I * ((Real.pi * Real.cos theta : ℝ) : ℂ) *
            ((steeringPhaseCoeff N k : ℝ) : ℂ) * steeringVec N theta k)
        = (-Complex.I * Complex.I) *
            (((Real.pi * Real.cos theta : ℝ) : ℂ) ^ 2 * ((steeringPhaseCoeff N k : ℝ) : ℂ) ^ 2) *
            (star (steeringVec N theta k) * steeringVec N theta k) := by
          rw [Complex.star_def]
          ring
      _ = (((Real.pi * Real.cos theta) ^ 2 * steeringPhaseCoeff N k ^ 2 : ℝ) : ℂ) := by
          rw [neg_mul, Complex.I_mul_I, neg_neg, one_mul, star_steeringVec_mul_self, mul_one]
          push_cast
          ring
  simp_rw [hterm, ← Complex.ofReal_sum, ← Finset.mul_sum, sum_steeringPhaseCoeff_sq]
  congr 1
  ring

private lemma conjTranspose_vecMulVec_mul_vecMulVec {m n p : Type*} [Fintype n]
    (u₁ : n → ℂ) (v₁ : m → ℂ) (u₂ : n → ℂ) (v₂ : p → ℂ) :
    (Matrix.vecMulVec u₁ v₁)ᴴ * Matrix.vecMulVec u₂ v₂ =
      (star u₁ ⬝ᵥ u₂) • Matrix.vecMulVec (star v₁) v₂ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
    Matrix.smul_apply, smul_eq_mul, dotProduct, Pi.star_apply, star_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Exact Gram identity `A(θ)^H A(θ) = N_S · a_t(θ)† a_t(θ)^T`. -/
theorem conjTranspose_targetResponse_mul_self (NS M : ℕ) (theta : ℝ) :
    (targetResponse NS M theta)ᴴ * targetResponse NS M theta =
      (NS : ℂ) • Matrix.vecMulVec (star (transmitSteering M theta)) (transmitSteering M theta) := by
  rw [targetResponse_def, conjTranspose_vecMulVec_mul_vecMulVec, receiveSteering_def,
    star_dotProduct_steeringVec]

/-- Exact cross-Gram identity `Ȧ(θ)^H A(θ) = N_S · ȧ_t(θ)† a_t(θ)^T`. -/
theorem conjTranspose_targetResponseDeriv_mul_targetResponse (NS M : ℕ) (theta : ℝ) :
    (targetResponseDeriv NS M theta)ᴴ * targetResponse NS M theta =
      (NS : ℂ) • Matrix.vecMulVec (star (steeringVecDeriv M theta)) (transmitSteering M theta) := by
  have horth : star (steeringVecDeriv NS theta) ⬝ᵥ steeringVec NS theta = 0 := by
    have h := congrArg star (star_dotProduct_steeringVecDeriv NS theta)
    simpa [dotProduct, mul_comm] using h
  rw [targetResponseDeriv_def, targetResponse_def, Matrix.conjTranspose_add, Matrix.add_mul,
    conjTranspose_vecMulVec_mul_vecMulVec, conjTranspose_vecMulVec_mul_vecMulVec,
    receiveSteering_def, horth, zero_smul, zero_add, star_dotProduct_steeringVec]

/-- Exact derivative-Gram identity
`Ȧ(θ)^H Ȧ(θ) = (N_S (N_S^2 - 1) / 12)(π cos θ)^2 a_t(θ)† a_t(θ)^T + N_S ȧ_t(θ)† ȧ_t(θ)^T`. -/
theorem conjTranspose_targetResponseDeriv_mul_self (NS M : ℕ) (theta : ℝ) :
    (targetResponseDeriv NS M theta)ᴴ * targetResponseDeriv NS M theta =
      (((NS : ℝ) * ((NS : ℝ) ^ 2 - 1) / 12 * (Real.pi * Real.cos theta) ^ 2 : ℝ) : ℂ) •
        Matrix.vecMulVec (star (transmitSteering M theta)) (transmitSteering M theta) +
      (NS : ℂ) • Matrix.vecMulVec (star (steeringVecDeriv M theta)) (steeringVecDeriv M theta) := by
  have horth1 : star (steeringVecDeriv NS theta) ⬝ᵥ steeringVec NS theta = 0 := by
    have h := congrArg star (star_dotProduct_steeringVecDeriv NS theta)
    simpa [dotProduct, mul_comm] using h
  rw [targetResponseDeriv_def, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_add, conjTranspose_vecMulVec_mul_vecMulVec, conjTranspose_vecMulVec_mul_vecMulVec,
    conjTranspose_vecMulVec_mul_vecMulVec, conjTranspose_vecMulVec_mul_vecMulVec,
    receiveSteering_def, star_steeringVecDeriv_dotProduct_self, horth1, zero_smul, add_zero,
    star_dotProduct_steeringVecDeriv, zero_smul, zero_add, star_dotProduct_steeringVec]

end SteeringVectors

/-! ### Sensing CRB, Achievable Rate, Harvested Energy, and C-R-E Region -/

section PerformanceMetrics

/-- Trace identity `tr(vecMulVec u v * S) = v ⬝ᵥ (S *ᵥ u)`. -/
lemma trace_vecMulVec_mul {n : Type*} [Fintype n] (u v : n → ℂ) (S : Matrix n n ℂ) :
    (Matrix.vecMulVec u v * S).trace = v ⬝ᵥ (S *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Fisher information matrix determinant denominator
`tr(Ȧ^H Ȧ S) tr(A^H A S) - |tr(Ȧ^H A S)|^2`. -/
noncomputable def crbDenom (NS M : ℕ) (theta : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  let A := targetResponse NS M theta
  let Adot := targetResponseDeriv NS M theta
  ((Adotᴴ * Adot * S).trace).re * ((Aᴴ * A * S).trace).re -
    Complex.normSq ((Adotᴴ * A * S).trace)

lemma crbDenom_def (NS M : ℕ) (theta : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    crbDenom NS M theta S =
      (((targetResponseDeriv NS M theta)ᴴ * targetResponseDeriv NS M theta * S).trace).re *
        (((targetResponse NS M theta)ᴴ * targetResponse NS M theta * S).trace).re -
        Complex.normSq
          (((targetResponseDeriv NS M theta)ᴴ * targetResponse NS M theta * S).trace) :=
  rfl

/-- Cramér–Rao bound `CRB(S)` for estimating target angle `θ`. -/
noncomputable def crb (NS M : ℕ) (theta : ℝ) (alpha : ℂ) (L : ℕ) (sigmaSSq : ℝ)
    (S : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  let A := targetResponse NS M theta
  (sigmaSSq / (2 * Complex.normSq alpha * (L : ℝ))) *
    (((Aᴴ * A * S).trace).re / crbDenom NS M theta S)

lemma crb_def (NS M : ℕ) (theta : ℝ) (alpha : ℂ) (L : ℕ) (sigmaSSq : ℝ)
    (S : Matrix (Fin M) (Fin M) ℂ) :
    crb NS M theta alpha L sigmaSSq S =
      (sigmaSSq / (2 * Complex.normSq alpha * (L : ℝ))) *
        ((((targetResponse NS M theta)ᴴ * targetResponse NS M theta * S).trace).re /
          crbDenom NS M theta S) :=
  rfl

/-- Expansion of `tr(A^H A S)` in terms of the ULA transmit steering vector. -/
lemma re_trace_targetResponse_gram_mul (NS M : ℕ) (theta : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    (((targetResponse NS M theta)ᴴ * targetResponse NS M theta * S).trace).re =
      (NS : ℝ) * (star (star (transmitSteering M theta)) ⬝ᵥ
        (S *ᵥ star (transmitSteering M theta))).re := by
  rw [conjTranspose_targetResponse_mul_self, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, trace_vecMulVec_mul, star_star]

/-- Expansion of `tr(Ȧ^H A S)` in terms of the ULA transmit steering vector and its derivative. -/
lemma trace_targetResponseDeriv_mul_targetResponse_mul (NS M : ℕ) (theta : ℝ)
    (S : Matrix (Fin M) (Fin M) ℂ) :
    ((targetResponseDeriv NS M theta)ᴴ * targetResponse NS M theta * S).trace =
      (NS : ℂ) * (star (star (transmitSteering M theta)) ⬝ᵥ
        (S *ᵥ star (steeringVecDeriv M theta))) := by
  rw [conjTranspose_targetResponseDeriv_mul_targetResponse, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, trace_vecMulVec_mul, star_star]

/-- Expansion of `tr(Ȧ^H Ȧ S)` in terms of the ULA transmit steering vector and its derivative. -/
lemma re_trace_targetResponseDeriv_gram_mul (NS M : ℕ) (theta : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    (((targetResponseDeriv NS M theta)ᴴ * targetResponseDeriv NS M theta * S).trace).re =
      ((NS : ℝ) * ((NS : ℝ) ^ 2 - 1) / 12 * (Real.pi * Real.cos theta) ^ 2) *
        (star (star (transmitSteering M theta)) ⬝ᵥ
          (S *ᵥ star (transmitSteering M theta))).re +
      (NS : ℝ) * (star (star (steeringVecDeriv M theta)) ⬝ᵥ
        (S *ᵥ star (steeringVecDeriv M theta))).re := by
  rw [conjTranspose_targetResponseDeriv_mul_self, Matrix.add_mul, Matrix.trace_add,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, ← Complex.ofReal_natCast,
    Complex.re_ofReal_mul, trace_vecMulVec_mul, trace_vecMulVec_mul, star_star, star_star]

/-- Exact ULA decomposition of `crbDenom` into the receive-array curvature term and the
`2 × 2` transmit-array Cauchy–Schwarz determinant. -/
theorem crbDenom_eq_ula_decomp (NS M : ℕ) (theta : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    let w := star (transmitSteering M theta)
    let wDot := star (steeringVecDeriv M theta)
    let q11 := (star w ⬝ᵥ (S *ᵥ w)).re
    let q22 := (star wDot ⬝ᵥ (S *ᵥ wDot)).re
    let q12 := star w ⬝ᵥ (S *ᵥ wDot)
    crbDenom NS M theta S =
      ((NS : ℝ) ^ 2 * ((NS : ℝ) ^ 2 - 1) / 12 * (Real.pi * Real.cos theta) ^ 2) * q11 ^ 2 +
        (NS : ℝ) ^ 2 * (q11 * q22 - Complex.normSq q12) := by
  intro w wDot q11 q22 q12
  rw [crbDenom_def, re_trace_targetResponseDeriv_gram_mul, re_trace_targetResponse_gram_mul,
    trace_targetResponseDeriv_mul_targetResponse_mul]
  have hnorm : Complex.normSq ((NS : ℂ) * q12) = (NS : ℝ) ^ 2 * Complex.normSq q12 := by
    rw [map_mul, Complex.normSq_natCast, sq]
  change (((NS : ℝ) * ((NS : ℝ) ^ 2 - 1) / 12 * (Real.pi * Real.cos theta) ^ 2) * q11 +
    (NS : ℝ) * q22) * ((NS : ℝ) * q11) - Complex.normSq ((NS : ℂ) * q12) = _
  rw [hnorm]
  ring

private lemma quadForm_cauchy_schwarz {M : ℕ} {S : Matrix (Fin M) (Fin M) ℂ}
    (hS : S.PosSemidef) (u v : Fin M → ℂ) :
    0 ≤ (star u ⬝ᵥ (S *ᵥ u)).re * (star v ⬝ᵥ (S *ᵥ v)).re -
      Complex.normSq (star u ⬝ᵥ (S *ᵥ v)) := by
  let B : Matrix (Fin 2) (Fin M) ℂ :=
    Matrix.of fun i j ↦ if i = 0 then star (u j) else star (v j)
  let G : Matrix (Fin 2) (Fin 2) ℂ := B * S * Bᴴ
  have hG : G.PosSemidef := by
    simpa [G, Matrix.mul_assoc] using hS.mul_mul_conjTranspose_same B
  have hG00 : G 0 0 = star u ⬝ᵥ (S *ᵥ u) := by
    simp only [G, B, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      ↓reduceIte, star_star, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hG11 : G 1 1 = star v ⬝ᵥ (S *ᵥ v) := by
    simp only [G, B, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      one_ne_zero, ↓reduceIte, star_star, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hG01 : G 0 1 = star u ⬝ᵥ (S *ᵥ v) := by
    simp only [G, B, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      ↓reduceIte, one_ne_zero, star_star, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hG10 : G 1 0 = star (G 0 1) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hG.isHermitian.eq 1) 0).symm
  have h00_re : ((star u ⬝ᵥ (S *ᵥ u)).re : ℂ) = star u ⬝ᵥ (S *ᵥ u) :=
    Complex.conj_eq_iff_re.mp (hS.isHermitian.star_dotProduct_mulVec_comm u u)
  have h11_re : ((star v ⬝ᵥ (S *ᵥ v)).re : ℂ) = star v ⬝ᵥ (S *ᵥ v) :=
    Complex.conj_eq_iff_re.mp (hS.isHermitian.star_dotProduct_mulVec_comm v v)
  have hmul_conj : (star u ⬝ᵥ (S *ᵥ v)) * star (star u ⬝ᵥ (S *ᵥ v)) =
      ((Complex.normSq (star u ⬝ᵥ (S *ᵥ v)) : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]
  have hdet_eq : G.det =
      (((star u ⬝ᵥ (S *ᵥ u)).re * (star v ⬝ᵥ (S *ᵥ v)).re -
        Complex.normSq (star u ⬝ᵥ (S *ᵥ v)) : ℝ) : ℂ) := by
    rw [Matrix.det_fin_two, hG00, hG11, hG10, hG01, hmul_conj]
    conv_lhs => rw [← h00_re, ← h11_re]
    push_cast
    ring
  have hdet_nn : 0 ≤ G.det := hG.det_nonneg
  rw [hdet_eq] at hdet_nn
  exact_mod_cast hdet_nn

/-- For every positive-semidefinite transmit covariance matrix `S`, `crbDenom` is nonnegative. -/
theorem crbDenom_nonneg (NS M : ℕ) (theta : ℝ) {S : Matrix (Fin M) (Fin M) ℂ}
    (hS : S.PosSemidef) : 0 ≤ crbDenom NS M theta S := by
  rw [crbDenom_eq_ula_decomp NS M theta S]
  have hns : (0 : ℝ) ≤ (NS : ℝ) ^ 2 * ((NS : ℝ) ^ 2 - 1) := by
    rcases Nat.eq_zero_or_pos NS with rfl | hpos
    · norm_num
    · have h1 : (1 : ℝ) ≤ (NS : ℝ) := by exact_mod_cast hpos
      have h2 : (1 : ℝ) ≤ (NS : ℝ) ^ 2 := by nlinarith
      nlinarith
  have hterm1 : 0 ≤ ((NS : ℝ) ^ 2 * ((NS : ℝ) ^ 2 - 1) / 12 *
      (Real.pi * Real.cos theta) ^ 2) *
      (star (star (transmitSteering M theta)) ⬝ᵥ
        (S *ᵥ star (transmitSteering M theta))).re ^ 2 := by
    positivity
  have hcs := quadForm_cauchy_schwarz hS (star (transmitSteering M theta))
    (star (steeringVecDeriv M theta))
  exact add_nonneg hterm1 (mul_nonneg (sq_nonneg _) hcs)

/-- When `1 < N_S` and `cos θ ≠ 0`, `crbDenom S > 0` iff target illumination power
`tr(A^H A S) > 0`. -/
theorem crbDenom_pos_iff {NS : ℕ} (hNS : 1 < NS) (M : ℕ) {theta : ℝ}
    (hcos : Real.cos theta ≠ 0) {S : Matrix (Fin M) (Fin M) ℂ} (hS : S.PosSemidef) :
    0 < crbDenom NS M theta S ↔
      0 < (((targetResponse NS M theta)ᴴ * targetResponse NS M theta * S).trace).re := by
  rw [crbDenom_eq_ula_decomp NS M theta S, re_trace_targetResponse_gram_mul]
  set w := star (transmitSteering M theta)
  set wDot := star (steeringVecDeriv M theta)
  set q11 := (star w ⬝ᵥ (S *ᵥ w)).re
  set q22 := (star wDot ⬝ᵥ (S *ᵥ wDot)).re
  set q12 := star w ⬝ᵥ (S *ᵥ wDot)
  have hNS_pos : (0 : ℝ) < (NS : ℝ) := by exact_mod_cast (zero_lt_one.trans hNS)
  have hNS_gt1 : (1 : ℝ) < (NS : ℝ) := by exact_mod_cast hNS
  have hpi_ne : Real.pi * Real.cos theta ≠ 0 := mul_ne_zero Real.pi_pos.ne' hcos
  have hcoeff : 0 < (NS : ℝ) ^ 2 * ((NS : ℝ) ^ 2 - 1) / 12 * (Real.pi * Real.cos theta) ^ 2 := by
    have hsq : 0 < (Real.pi * Real.cos theta) ^ 2 := sq_pos_of_ne_zero hpi_ne
    have hsub : 0 < (NS : ℝ) ^ 2 - 1 := by nlinarith
    positivity
  have hq11_nn : 0 ≤ q11 := hS.re_dotProduct_nonneg w
  have hcs : 0 ≤ q11 * q22 - Complex.normSq q12 := quadForm_cauchy_schwarz hS w wDot
  constructor
  · intro hpos
    have hq11_pos : 0 < q11 := by
      rcases eq_or_lt_of_le hq11_nn with h0 | hgt
      · have hnorm_le : Complex.normSq q12 ≤ 0 := by
          have hcs' := hcs
          rw [← h0, zero_mul, zero_sub] at hcs'
          linarith
        have hnorm_zero : Complex.normSq q12 = 0 :=
          le_antisymm hnorm_le (Complex.normSq_nonneg q12)
        rw [← h0, hnorm_zero] at hpos
        simp at hpos
      · exact hgt
    exact mul_pos hNS_pos hq11_pos
  · intro htr
    have hq11_pos : 0 < q11 := pos_of_mul_pos_right htr hNS_pos.le
    exact add_pos_of_pos_of_nonneg (mul_pos hcoeff (sq_pos_of_pos hq11_pos))
      (mul_nonneg (sq_nonneg _) hcs)

/-- Nonnegativity of `crb S` for any positive-semidefinite covariance matrix `S`. -/
theorem crb_nonneg (NS M : ℕ) (theta : ℝ) (alpha : ℂ) (L : ℕ) {sigmaSSq : ℝ}
    (hsigma : 0 ≤ sigmaSSq) {S : Matrix (Fin M) (Fin M) ℂ} (hS : S.PosSemidef) :
    0 ≤ crb NS M theta alpha L sigmaSSq S := by
  rw [crb_def]
  have hden0 : 0 ≤ 2 * Complex.normSq alpha * (L : ℝ) :=
    mul_nonneg (mul_nonneg two_pos.le (Complex.normSq_nonneg alpha)) (Nat.cast_nonneg L)
  refine mul_nonneg (div_nonneg hsigma hden0) ?_
  refine div_nonneg ?_ (crbDenom_nonneg NS M theta hS)
  rw [re_trace_targetResponse_gram_mul]
  exact mul_nonneg (Nat.cast_nonneg NS) (hS.re_dotProduct_nonneg _)

/-- ID receiver signal-plus-noise matrix `I_{N_ID} + (1 / σ_ID^2) H_ID S H_ID^H`. -/
noncomputable def idNoisePlusSignal {NID M : ℕ} (H_ID : Matrix (Fin NID) (Fin M) ℂ)
    (sigmaIDSq : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin NID) (Fin NID) ℂ :=
  1 + ((1 / sigmaIDSq : ℝ) : ℂ) • (H_ID * S * H_IDᴴ)

lemma idNoisePlusSignal_def {NID M : ℕ} (H_ID : Matrix (Fin NID) (Fin M) ℂ)
    (sigmaIDSq : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    idNoisePlusSignal H_ID sigmaIDSq S = 1 + ((1 / sigmaIDSq : ℝ) : ℂ) • (H_ID * S * H_IDᴴ) := rfl

/-- `idNoisePlusSignal` is strictly positive definite whenever `S.PosSemidef` and `0 < σ_ID^2`. -/
theorem posDef_idNoisePlusSignal {NID M : ℕ} (H_ID : Matrix (Fin NID) (Fin M) ℂ)
    {sigmaIDSq : ℝ} (hsigma : 0 < sigmaIDSq) {S : Matrix (Fin M) (Fin M) ℂ}
    (hS : S.PosSemidef) : (idNoisePlusSignal H_ID sigmaIDSq S).PosDef := by
  rw [idNoisePlusSignal_def]
  have hgram : (H_ID * S * H_IDᴴ).PosSemidef := by
    simpa [Matrix.mul_assoc] using hS.mul_mul_conjTranspose_same H_ID
  exact Matrix.PosDef.one.add_posSemidef
    (hgram.smul (RCLike.ofReal_nonneg.mpr (one_div_nonneg.mpr hsigma.le)))

/-- Point-to-point MIMO Gaussian achievable data rate `R(S)` in bps/Hz. -/
noncomputable def achievableRate {NID M : ℕ} (H_ID : Matrix (Fin NID) (Fin M) ℂ)
    (sigmaIDSq : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  Real.logb 2 ((idNoisePlusSignal H_ID sigmaIDSq S).det.re)

lemma achievableRate_def {NID M : ℕ} (H_ID : Matrix (Fin NID) (Fin M) ℂ)
    (sigmaIDSq : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    achievableRate H_ID sigmaIDSq S =
      Real.logb 2 ((idNoisePlusSignal H_ID sigmaIDSq S).det.re) := rfl

@[simp]
lemma achievableRate_zero {NID M : ℕ} (H_ID : Matrix (Fin NID) (Fin M) ℂ) (sigmaIDSq : ℝ) :
    achievableRate H_ID sigmaIDSq 0 = 0 := by
  simp [achievableRate_def, idNoisePlusSignal_def]

private lemma re_det_ge_one_of_one_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : (A - 1).PosSemidef) : 1 ≤ A.det.re := by
  have hA_pd : A.PosDef := by
    have h1 : A = 1 + (A - 1) := by abel
    rw [h1]
    exact Matrix.PosDef.one.add_posSemidef hA
  have hdet_eq : ((A.det.re : ℝ) : ℂ) = A.det :=
    Complex.conj_eq_iff_re.mp
      (by rw [← Complex.star_def, ← Matrix.det_conjTranspose, hA_pd.isHermitian.eq])
  have hdet_pos : 0 < A.det.re := by
    have h := hA_pd.det_pos
    rw [← hdet_eq] at h
    exact_mod_cast h
  have htan := Matrix.log_det_le_add_trace_mul_sub (Matrix.posDef_realify_iff.mpr hA_pd)
    (Matrix.posDef_realify_iff.mpr (Matrix.PosDef.one : (1 : Matrix n n ℂ).PosDef))
  have hdet_realify : A.realify.det = A.det.re ^ 2 := by
    rw [Matrix.det_realify, ← hdet_eq, RCLike.normSq_apply (K := ℂ)]
    simp [sq]
  have hone_realify : (1 : Matrix n n ℂ).realify.det = 1 := by simp
  rw [hdet_realify, hone_realify, Real.log_one, Real.log_pow] at htan
  have htr : ((A.realify)⁻¹ * ((1 : Matrix n n ℂ).realify - A.realify)).trace ≤ 0 := by
    have hinv : (A.realify)⁻¹ = (A⁻¹).realify := by
      refine Matrix.inv_eq_right_inv ?_
      rw [← Matrix.realify_mul,
        Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA_pd.isUnit),
        Matrix.realify_one]
    have hsub : (1 : Matrix n n ℂ).realify - A.realify = (1 - A).realify := by
      rw [sub_eq_add_neg, ← Matrix.realify_neg, ← Matrix.realify_add, ← sub_eq_add_neg]
    rw [hinv, hsub, ← Matrix.realify_mul]
    have htr_eq : (A⁻¹ * (1 - A)).realify.trace = 2 * (A⁻¹ * (1 - A)).trace.re := by
      simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
        Matrix.realify_apply_inl_inl, Matrix.realify_apply_inr_inr, RCLike.re_eq_complex_re,
        Complex.re_sum, two_mul]
    rw [htr_eq]
    have hneg : 0 ≤ (A⁻¹ * (A - 1)).trace.re := by
      classical
      open scoped MatrixOrder in
      let R := CFC.sqrt (A - 1)
      have hR : R.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (A - 1))).isHermitian
      have hRR : R * R = A - 1 := CFC.sqrt_mul_sqrt_self (A - 1) hA.nonneg
      have hcyc : (A⁻¹ * (A - 1)).trace = (R * A⁻¹ * R).trace := by
        rw [← hRR, ← Matrix.mul_assoc, Matrix.trace_mul_cycle A⁻¹ R R, Matrix.mul_assoc]
      have hpsd : (R * A⁻¹ * R).PosSemidef := by
        have hinv_pd : A⁻¹.PosDef := hA_pd.inv
        simpa [Matrix.mul_assoc, hR.eq] using hinv_pd.posSemidef.conjTranspose_mul_mul_same R
      rw [hcyc]
      exact (RCLike.nonneg_iff.mp hpsd.trace_nonneg).1
    have hsub_neg : A⁻¹ * (1 - A) = -(A⁻¹ * (A - 1)) := by
      rw [← Matrix.mul_neg, neg_sub]
    rw [hsub_neg, Matrix.trace_neg, Complex.neg_re]
    linarith
  have hlog_nn : 0 ≤ Real.log A.det.re := by linarith
  by_contra hlt
  push Not at hlt
  have hlog_neg := Real.log_neg hdet_pos hlt
  linarith

/-- Nonnegativity of `achievableRate` for any `S.PosSemidef` and `0 < σ_ID^2`. -/
theorem achievableRate_nonneg {NID M : ℕ} (H_ID : Matrix (Fin NID) (Fin M) ℂ)
    {sigmaIDSq : ℝ} (hsigma : 0 < sigmaIDSq) {S : Matrix (Fin M) (Fin M) ℂ}
    (hS : S.PosSemidef) : 0 ≤ achievableRate H_ID sigmaIDSq S := by
  rw [achievableRate_def]
  refine Real.logb_nonneg one_lt_two ?_
  refine re_det_ge_one_of_one_le ?_
  rw [idNoisePlusSignal_def, add_sub_cancel_left]
  have hgram : (H_ID * S * H_IDᴴ).PosSemidef := by
    simpa [Matrix.mul_assoc] using hS.mul_mul_conjTranspose_same H_ID
  exact hgram.smul (RCLike.ofReal_nonneg.mpr (one_div_nonneg.mpr hsigma.le))

private lemma achievableRate_eq_log_realify {NID M : ℕ} (H_ID : Matrix (Fin NID) (Fin M) ℂ)
    {sigmaIDSq : ℝ} (hsigma : 0 < sigmaIDSq) {S : Matrix (Fin M) (Fin M) ℂ}
    (hS : S.PosSemidef) :
    achievableRate H_ID sigmaIDSq S =
      Real.log (idNoisePlusSignal H_ID sigmaIDSq S).realify.det / (2 * Real.log 2) := by
  have hpd := posDef_idNoisePlusSignal H_ID hsigma hS
  have hdet_eq : (((idNoisePlusSignal H_ID sigmaIDSq S).det.re : ℝ) : ℂ) =
      (idNoisePlusSignal H_ID sigmaIDSq S).det :=
    Complex.conj_eq_iff_re.mp
      (by rw [← Complex.star_def, ← Matrix.det_conjTranspose, hpd.isHermitian.eq])
  have hdet_pos : 0 < (idNoisePlusSignal H_ID sigmaIDSq S).det.re := by
    have h := hpd.det_pos
    rw [← hdet_eq] at h
    exact_mod_cast h
  have hrealify : (idNoisePlusSignal H_ID sigmaIDSq S).realify.det =
      (idNoisePlusSignal H_ID sigmaIDSq S).det.re ^ 2 := by
    rw [Matrix.det_realify, ← hdet_eq, RCLike.normSq_apply (K := ℂ)]
    simp [sq]
  rw [achievableRate_def, Real.logb, hrealify, Real.log_pow]
  push_cast
  ring

private lemma idNoisePlusSignal_combo {NID M : ℕ} (H_ID : Matrix (Fin NID) (Fin M) ℂ)
    (sigmaIDSq : ℝ) (S₁ S₂ : Matrix (Fin M) (Fin M) ℂ) {a b : ℝ} (hab : a + b = 1) :
    idNoisePlusSignal H_ID sigmaIDSq (a • S₁ + b • S₂) =
      a • idNoisePlusSignal H_ID sigmaIDSq S₁ + b • idNoisePlusSignal H_ID sigmaIDSq S₂ := by
  have h1 : (1 : Matrix (Fin NID) (Fin NID) ℂ) = a • 1 + b • 1 := by
    rw [← add_smul, hab, one_smul]
  have hlin : H_ID * (a • S₁ + b • S₂) * H_IDᴴ =
      a • (H_ID * S₁ * H_IDᴴ) + b • (H_ID * S₂ * H_IDᴴ) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  rw [idNoisePlusSignal_def, idNoisePlusSignal_def, idNoisePlusSignal_def, hlin, smul_add,
    smul_add, smul_add, smul_comm ((1 / sigmaIDSq : ℝ) : ℂ) a,
    smul_comm ((1 / sigmaIDSq : ℝ) : ℂ) b]
  conv_lhs => rw [h1]
  abel

/-- Concavity of the achievable communication rate `S ↦ R(S)` on the Hermitian PSD cone. -/
theorem concaveOn_achievableRate {NID M : ℕ} (H_ID : Matrix (Fin NID) (Fin M) ℂ)
    {sigmaIDSq : ℝ} (hsigma : 0 < sigmaIDSq) :
    ConcaveOn ℝ {S : Matrix (Fin M) (Fin M) ℂ | S.PosSemidef}
      (achievableRate H_ID sigmaIDSq) := by
  refine ⟨fun S₁ hS₁ S₂ hS₂ a b ha hb _ ↦ (hS₁.smul ha).add (hS₂.smul hb), ?_⟩
  intro S₁ hS₁ S₂ hS₂ a b ha hb hab
  have hS : (a • S₁ + b • S₂).PosSemidef := (hS₁.smul ha).add (hS₂.smul hb)
  rw [achievableRate_eq_log_realify H_ID hsigma hS₁,
    achievableRate_eq_log_realify H_ID hsigma hS₂,
    achievableRate_eq_log_realify H_ID hsigma hS]
  have hpd₁ := Matrix.posDef_realify_iff.mpr (posDef_idNoisePlusSignal H_ID hsigma hS₁)
  have hpd₂ := Matrix.posDef_realify_iff.mpr (posDef_idNoisePlusSignal H_ID hsigma hS₂)
  have hconc := Matrix.log_det_convex_combination_ge hpd₁ hpd₂ ha hb hab
  have hlin : (idNoisePlusSignal H_ID sigmaIDSq (a • S₁ + b • S₂)).realify =
      a • (idNoisePlusSignal H_ID sigmaIDSq S₁).realify +
        b • (idNoisePlusSignal H_ID sigmaIDSq S₂).realify := by
    rw [idNoisePlusSignal_combo H_ID sigmaIDSq S₁ S₂ hab, Matrix.realify_add,
      Matrix.realify_smul, Matrix.realify_smul]
  rw [hlin]
  have hlog2 : 0 < 2 * Real.log 2 := mul_pos two_pos (Real.log_pos one_lt_two)
  simp only [smul_eq_mul, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right hconc hlog2.le

/-- First-order tangent upper bound for `achievableRate` on the Hermitian PSD cone:
`R(S₂) ≤ R(S₁) + (1 / ln 2) Re tr((1 / σ_ID^2) H_ID^H (I + (1 / σ_ID^2) H_ID S₁ H_ID^H)^{-1} H_ID
(S₂ - S₁))`. -/
theorem achievableRate_le_add_trace_sub {NID M : ℕ} (H_ID : Matrix (Fin NID) (Fin M) ℂ)
    {sigmaIDSq : ℝ} (hsigma : 0 < sigmaIDSq) {S₁ S₂ : Matrix (Fin M) (Fin M) ℂ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    let Y₁ := idNoisePlusSignal H_ID sigmaIDSq S₁
    achievableRate H_ID sigmaIDSq S₂ ≤ achievableRate H_ID sigmaIDSq S₁ +
      (((1 / sigmaIDSq : ℝ) : ℂ) • (H_IDᴴ * Y₁⁻¹ * H_ID * (S₂ - S₁))).trace.re / Real.log 2 := by
  intro Y₁
  have hpd₁ := posDef_idNoisePlusSignal H_ID hsigma hS₁
  have hpd₂ := posDef_idNoisePlusSignal H_ID hsigma hS₂
  have htan := Matrix.log_det_le_add_trace_mul_sub
    (Matrix.posDef_realify_iff.mpr hpd₁) (Matrix.posDef_realify_iff.mpr hpd₂)
  have hinv : (Y₁.realify)⁻¹ = (Y₁⁻¹).realify := by
    refine Matrix.inv_eq_right_inv ?_
    rw [← Matrix.realify_mul,
      Matrix.mul_nonsing_inv Y₁ ((Matrix.isUnit_iff_isUnit_det Y₁).mp hpd₁.isUnit),
      Matrix.realify_one]
  have hdiff : (idNoisePlusSignal H_ID sigmaIDSq S₂).realify - Y₁.realify =
      (((1 / sigmaIDSq : ℝ) : ℂ) • (H_ID * (S₂ - S₁) * H_IDᴴ)).realify := by
    rw [sub_eq_add_neg, ← Matrix.realify_neg, ← Matrix.realify_add, ← sub_eq_add_neg]
    congr 1
    simp only [Y₁, idNoisePlusSignal_def, Matrix.mul_sub, Matrix.sub_mul, smul_sub]
    abel
  rw [hinv, hdiff, ← Matrix.realify_mul] at htan
  have htr_realify : (Y₁⁻¹ * (((1 / sigmaIDSq : ℝ) : ℂ) •
      (H_ID * (S₂ - S₁) * H_IDᴴ))).realify.trace =
      2 * (Y₁⁻¹ * (((1 / sigmaIDSq : ℝ) : ℂ) • (H_ID * (S₂ - S₁) * H_IDᴴ))).trace.re := by
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
      Matrix.realify_apply_inl_inl, Matrix.realify_apply_inr_inr, RCLike.re_eq_complex_re,
      Complex.re_sum, two_mul]
  rw [htr_realify] at htan
  have hcyc : (Y₁⁻¹ * (((1 / sigmaIDSq : ℝ) : ℂ) • (H_ID * (S₂ - S₁) * H_IDᴴ))).trace =
      (((1 / sigmaIDSq : ℝ) : ℂ) • (H_IDᴴ * Y₁⁻¹ * H_ID * (S₂ - S₁))).trace := by
    rw [mul_smul_comm, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    congr 1
    calc (Y₁⁻¹ * (H_ID * (S₂ - S₁) * H_IDᴴ)).trace
        = (Y₁⁻¹ * (H_ID * (S₂ - S₁)) * H_IDᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (H_IDᴴ * (Y₁⁻¹ * (H_ID * (S₂ - S₁)))).trace :=
          Matrix.trace_mul_comm (Y₁⁻¹ * (H_ID * (S₂ - S₁))) H_IDᴴ
      _ = (H_IDᴴ * Y₁⁻¹ * H_ID * (S₂ - S₁)).trace := by simp only [Matrix.mul_assoc]
  rw [achievableRate_eq_log_realify H_ID hsigma hS₂,
    achievableRate_eq_log_realify H_ID hsigma hS₁]
  have hre : (Y₁⁻¹ * (((1 / sigmaIDSq : ℝ) : ℂ) • (H_ID * (S₂ - S₁) * H_IDᴴ))).trace.re =
      (((1 / sigmaIDSq : ℝ) : ℂ) • (H_IDᴴ * Y₁⁻¹ * H_ID * (S₂ - S₁))).trace.re :=
    congrArg Complex.re hcyc
  rw [hre] at htan
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [div_le_iff₀ (mul_pos two_pos hlog2)]
  field_simp [hlog2.ne']
  linarith

/-- Harvested RF power (energy over a unit time period) `E(S) = tr(H_EH S H_EH^H)`. -/
noncomputable def harvestedEnergy {NEH M : ℕ} (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  (H_EH * S * H_EHᴴ).trace.re

lemma harvestedEnergy_def {NEH M : ℕ} (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ) :
    harvestedEnergy H_EH S = (H_EH * S * H_EHᴴ).trace.re := rfl

/-- Cyclic trace form `E(S) = Re tr(H_EH^H H_EH S)`. -/
theorem harvestedEnergy_eq_re_trace_gram {NEH M : ℕ} (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ) :
    harvestedEnergy H_EH S = (H_EHᴴ * H_EH * S).trace.re := by
  rw [harvestedEnergy_def]
  congr 1
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc]

@[simp]
lemma harvestedEnergy_zero {NEH M : ℕ} (H_EH : Matrix (Fin NEH) (Fin M) ℂ) :
    harvestedEnergy H_EH 0 = 0 := by
  simp [harvestedEnergy_def]

@[simp]
lemma harvestedEnergy_add {NEH M : ℕ} (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (S₁ S₂ : Matrix (Fin M) (Fin M) ℂ) :
    harvestedEnergy H_EH (S₁ + S₂) = harvestedEnergy H_EH S₁ + harvestedEnergy H_EH S₂ := by
  simp [harvestedEnergy_def, Matrix.mul_add, Matrix.add_mul]

@[simp]
lemma harvestedEnergy_smul {NEH M : ℕ} (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (c : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    harvestedEnergy H_EH (c • S) = c * harvestedEnergy H_EH S := by
  simp [harvestedEnergy_def, Matrix.mul_smul, Matrix.smul_mul]

/-- Nonnegativity of `harvestedEnergy` for any `S.PosSemidef`. -/
theorem harvestedEnergy_nonneg {NEH M : ℕ} (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    {S : Matrix (Fin M) (Fin M) ℂ} (hS : S.PosSemidef) :
    0 ≤ harvestedEnergy H_EH S := by
  rw [harvestedEnergy_def]
  have hgram : (H_EH * S * H_EHᴴ).PosSemidef := by
    simpa [Matrix.mul_assoc] using hS.mul_mul_conjTranspose_same H_EH
  exact (RCLike.nonneg_iff.mp hgram.trace_nonneg).1

/-- Achievable CRB-rate-energy (C-R-E) region `C`, restricted to transmit covariances with
positive target illumination power `0 < Re tr(A^H A S)` so that the angle-estimation Fisher
information matrix is nonsingular. -/
def creRegion {NID NEH M : ℕ} (NS : ℕ) (H_ID : Matrix (Fin NID) (Fin M) ℂ)
    (H_EH : Matrix (Fin NEH) (Fin M) ℂ) (theta : ℝ) (alpha : ℂ) (L : ℕ)
    (sigmaSSq sigmaIDSq P : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {pt | ∃ S : Matrix (Fin M) (Fin M) ℂ,
    S.PosSemidef ∧
    (S.trace).re ≤ P ∧
    0 < (((targetResponse NS M theta)ᴴ * targetResponse NS M theta * S).trace).re ∧
    crb NS M theta alpha L sigmaSSq S ≤ pt.1 ∧
    pt.2.1 ≤ achievableRate H_ID sigmaIDSq S ∧
    pt.2.2 ≤ harvestedEnergy H_EH S}

lemma mem_creRegion_iff {NID NEH M : ℕ} (NS : ℕ) (H_ID : Matrix (Fin NID) (Fin M) ℂ)
    (H_EH : Matrix (Fin NEH) (Fin M) ℂ) (theta : ℝ) (alpha : ℂ) (L : ℕ)
    (sigmaSSq sigmaIDSq P : ℝ) (pt : ℝ × ℝ × ℝ) :
    pt ∈ creRegion NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P ↔
      ∃ S : Matrix (Fin M) (Fin M) ℂ,
        S.PosSemidef ∧
        (S.trace).re ≤ P ∧
        0 < (((targetResponse NS M theta)ᴴ * targetResponse NS M theta * S).trace).re ∧
        crb NS M theta alpha L sigmaSSq S ≤ pt.1 ∧
        pt.2.1 ≤ achievableRate H_ID sigmaIDSq S ∧
        pt.2.2 ≤ harvestedEnergy H_EH S := Iff.rfl

private lemma inv_combo_le {a b x₁ x₂ : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    1 / (a * x₁ + b * x₂) ≤ a * (1 / x₁) + b * (1 / x₂) := by
  have hx_pos : 0 < a * x₁ + b * x₂ := add_pos (mul_pos ha hx₁) (mul_pos hb hx₂)
  rw [div_le_iff₀ hx_pos]
  have hx₁_ne : x₁ ≠ 0 := hx₁.ne'
  have hx₂_ne : x₂ ≠ 0 := hx₂.ne'
  have hdiff : (a * (1 / x₁) + b * (1 / x₂)) * (a * x₁ + b * x₂) - 1 =
      a * b * (x₁ - x₂) ^ 2 / (x₁ * x₂) := by
    have hab' : (a + b) ^ 2 = 1 := by rw [hab]; norm_num
    field_simp [hx₁_ne, hx₂_ne]
    linear_combination x₁ * x₂ * hab'
  have hnn : 0 ≤ a * b * (x₁ - x₂) ^ 2 / (x₁ * x₂) :=
    div_nonneg (mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg _)) (mul_pos hx₁ hx₂).le
  linarith

/-- Convexity of the achievable C-R-E region `creRegion`. -/
theorem creRegion_convex {NID NEH M : ℕ} {NS L : ℕ} (hNS : 1 < NS) (hL : 0 < L)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    {theta : ℝ} (hcos : Real.cos theta ≠ 0) {alpha : ℂ} (halpha : alpha ≠ 0)
    {sigmaSSq sigmaIDSq P : ℝ} (hsigmaS : 0 < sigmaSSq) (hsigmaID : 0 < sigmaIDSq) :
    Convex ℝ (creRegion NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P) := by
  rintro ⟨c₁, r₁, e₁⟩ ⟨S₁, hS₁, htr₁, hill₁, hcrb₁, hr₁, he₁⟩
    ⟨c₂, r₂, e₂⟩ ⟨S₂, hS₂, htr₂, hill₂, hcrb₂, hr₂, he₂⟩ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using ⟨S₂, hS₂, htr₂, hill₂, hcrb₂, hr₂, he₂⟩
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simpa using ⟨S₁, hS₁, htr₁, hill₁, hcrb₁, hr₁, he₁⟩
  let S := a • S₁ + b • S₂
  have hS : S.PosSemidef := (hS₁.smul ha).add (hS₂.smul hb)
  have htr : (S.trace).re ≤ P := by
    have htr_eq : (S.trace).re = a * (S₁.trace).re + b * (S₂.trace).re := by
      simp [S, Complex.real_smul]
    rw [htr_eq]
    calc a * (S₁.trace).re + b * (S₂.trace).re
        ≤ a * P + b * P := add_le_add (mul_le_mul_of_nonneg_left htr₁ ha)
          (mul_le_mul_of_nonneg_left htr₂ hb)
      _ = (a + b) * P := by ring
      _ = P := by rw [hab, one_mul]
  let A := targetResponse NS M theta
  let Adot := targetResponseDeriv NS M theta
  have hill_lin : ((Aᴴ * A * S).trace).re =
      a * ((Aᴴ * A * S₁).trace).re + b * ((Aᴴ * A * S₂).trace).re := by
    have hm : Aᴴ * A * S = a • (Aᴴ * A * S₁) + b • (Aᴴ * A * S₂) := by
      simp only [S, Matrix.mul_add, mul_smul_comm]
    rw [hm]
    simp [Complex.real_smul]
  have hill : 0 < ((Aᴴ * A * S).trace).re := by
    rw [hill_lin]
    exact add_pos (mul_pos ha_pos hill₁) (mul_pos hb_pos hill₂)
  have hcrb : crb NS M theta alpha L sigmaSSq S ≤ a * c₁ + b * c₂ := by
    set k := sigmaSSq / (2 * Complex.normSq alpha * (L : ℝ))
    have hk : 0 < k := by
      have : 0 < Complex.normSq alpha := Complex.normSq_pos.mpr halpha
      have : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
      positivity
    have hden₁ : 0 < crbDenom NS M theta S₁ := (crbDenom_pos_iff hNS M hcos hS₁).mpr hill₁
    have hden₂ : 0 < crbDenom NS M theta S₂ := (crbDenom_pos_iff hNS M hcos hS₂).mpr hill₂
    have hden : 0 < crbDenom NS M theta S := (crbDenom_pos_iff hNS M hcos hS).mpr hill
    have hc₁_pos : 0 < c₁ := lt_of_lt_of_le (mul_pos hk (div_pos hill₁ hden₁)) hcrb₁
    have hc₂_pos : 0 < c₂ := lt_of_lt_of_le (mul_pos hk (div_pos hill₂ hden₂)) hcrb₂
    have hc_pos : 0 < a * c₁ + b * c₂ := add_pos (mul_pos ha_pos hc₁_pos) (mul_pos hb_pos hc₂_pos)
    set u₁ := ((Adotᴴ * Adot * S₁).trace).re
    set u₂ := ((Adotᴴ * Adot * S₂).trace).re
    set v₁ := ((Aᴴ * A * S₁).trace).re
    set v₂ := ((Aᴴ * A * S₂).trace).re
    set w₁ := (Adotᴴ * A * S₁).trace
    set w₂ := (Adotᴴ * A * S₂).trace
    have hv₁_ne : v₁ ≠ 0 := hill₁.ne'
    have hv₂_ne : v₂ ≠ 0 := hill₂.ne'
    have hu_lin : ((Adotᴴ * Adot * S).trace).re = a * u₁ + b * u₂ := by
      have hm : Adotᴴ * Adot * S = a • (Adotᴴ * Adot * S₁) + b • (Adotᴴ * Adot * S₂) := by
        simp only [S, Matrix.mul_add, mul_smul_comm]
      rw [hm]
      simp [u₁, u₂, Complex.real_smul]
    have hw_lin : (Adotᴴ * A * S).trace = (a : ℂ) * w₁ + (b : ℂ) * w₂ := by
      have hm : Adotᴴ * A * S = a • (Adotᴴ * A * S₁) + b • (Adotᴴ * A * S₂) := by
        simp only [S, Matrix.mul_add, mul_smul_comm]
      rw [hm]
      simp [w₁, w₂, Complex.real_smul]
    have hpersp : Complex.normSq ((a : ℂ) * w₁ + (b : ℂ) * w₂) / (a * v₁ + b * v₂) ≤
        a * (Complex.normSq w₁ / v₁) + b * (Complex.normSq w₂ / v₂) := by
      have hv_pos : 0 < a * v₁ + b * v₂ := add_pos (mul_pos ha_pos hill₁) (mul_pos hb_pos hill₂)
      rw [div_le_iff₀ hv_pos]
      have htri : Complex.normSq ((a : ℂ) * w₁ + (b : ℂ) * w₂) ≤
          (a * ‖w₁‖ + b * ‖w₂‖) ^ 2 := by
        have hnorm_le : ‖(a : ℂ) * w₁ + (b : ℂ) * w₂‖ ≤ a * ‖w₁‖ + b * ‖w₂‖ := by
          calc ‖(a : ℂ) * w₁ + (b : ℂ) * w₂‖
              ≤ ‖(a : ℂ) * w₁‖ + ‖(b : ℂ) * w₂‖ := norm_add_le _ _
            _ = a * ‖w₁‖ + b * ‖w₂‖ := by
                rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                  Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
        rwa [Complex.normSq_eq_norm_sq]
      have hcs_real : (a * ‖w₁‖ + b * ‖w₂‖) ^ 2 ≤
          (a * (‖w₁‖ ^ 2 / v₁) + b * (‖w₂‖ ^ 2 / v₂)) * (a * v₁ + b * v₂) := by
        have hdiff : (a * (‖w₁‖ ^ 2 / v₁) + b * (‖w₂‖ ^ 2 / v₂)) * (a * v₁ + b * v₂) -
            (a * ‖w₁‖ + b * ‖w₂‖) ^ 2 =
            a * b * (‖w₁‖ * v₂ - ‖w₂‖ * v₁) ^ 2 / (v₁ * v₂) := by
          field_simp [hv₁_ne, hv₂_ne]
          ring
        have hnonneg : 0 ≤ a * b * (‖w₁‖ * v₂ - ‖w₂‖ * v₁) ^ 2 / (v₁ * v₂) :=
          div_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)) (mul_pos hill₁ hill₂).le
        linarith
      simpa only [Complex.normSq_eq_norm_sq] using htri.trans hcs_real
    have hrec1 : 1 / (c₁ / k) ≤ u₁ - Complex.normSq w₁ / v₁ := by
      have h1 : k * (v₁ / (u₁ * v₁ - Complex.normSq w₁)) ≤ c₁ := hcrb₁
      have hd1 : 0 < u₁ * v₁ - Complex.normSq w₁ := hden₁
      rw [← le_div_iff₀' hk, div_le_iff₀ hd1] at h1
      have hc1_div : 0 < c₁ / k := div_pos hc₁_pos hk
      have heq : u₁ - Complex.normSq w₁ / v₁ = (u₁ * v₁ - Complex.normSq w₁) / v₁ := by
        field_simp [hv₁_ne]
      rw [heq, div_le_div_iff₀ hc1_div hill₁]
      nlinarith
    have hrec2 : 1 / (c₂ / k) ≤ u₂ - Complex.normSq w₂ / v₂ := by
      have h2 : k * (v₂ / (u₂ * v₂ - Complex.normSq w₂)) ≤ c₂ := hcrb₂
      have hd2 : 0 < u₂ * v₂ - Complex.normSq w₂ := hden₂
      rw [← le_div_iff₀' hk, div_le_iff₀ hd2] at h2
      have hc2_div : 0 < c₂ / k := div_pos hc₂_pos hk
      have heq : u₂ - Complex.normSq w₂ / v₂ = (u₂ * v₂ - Complex.normSq w₂) / v₂ := by
        field_simp [hv₂_ne]
      rw [heq, div_le_div_iff₀ hc2_div hill₂]
      nlinarith
    have hinv_conv : 1 / ((a * c₁ + b * c₂) / k) ≤ a * (1 / (c₁ / k)) + b * (1 / (c₂ / k)) := by
      have hlinx : (a * c₁ + b * c₂) / k = a * (c₁ / k) + b * (c₂ / k) := by
        simp [add_div, mul_div_assoc]
      rw [hlinx]
      exact inv_combo_le ha_pos hb_pos hab (div_pos hc₁_pos hk) (div_pos hc₂_pos hk)
    have hcomb : 1 / ((a * c₁ + b * c₂) / k) ≤
        ((Adotᴴ * Adot * S).trace).re -
          Complex.normSq ((Adotᴴ * A * S).trace) / ((Aᴴ * A * S).trace).re := by
      rw [hu_lin, hw_lin, hill_lin]
      linarith [mul_le_mul_of_nonneg_left hrec1 ha, mul_le_mul_of_nonneg_left hrec2 hb, hpersp]
    rw [crb_def]
    change k * (((Aᴴ * A * S).trace).re / crbDenom NS M theta S) ≤ a * c₁ + b * c₂
    rw [← le_div_iff₀' hk, div_le_iff₀ hden]
    have hden_eq : crbDenom NS M theta S =
        ((Adotᴴ * Adot * S).trace).re * ((Aᴴ * A * S).trace).re -
          Complex.normSq ((Adotᴴ * A * S).trace) := rfl
    have hill_ne : ((Aᴴ * A * S).trace).re ≠ 0 := hill.ne'
    have heq : ((Adotᴴ * Adot * S).trace).re -
        Complex.normSq ((Adotᴴ * A * S).trace) / ((Aᴴ * A * S).trace).re =
        crbDenom NS M theta S / ((Aᴴ * A * S).trace).re := by
      rw [hden_eq]; field_simp [hill_ne]
    have hc_div : 0 < (a * c₁ + b * c₂) / k := div_pos hc_pos hk
    rw [heq] at hcomb
    linarith [(div_le_div_iff₀ hc_div hill).mp hcomb]
  have hr : a * r₁ + b * r₂ ≤ achievableRate H_ID sigmaIDSq S := by
    calc a * r₁ + b * r₂
        ≤ a * achievableRate H_ID sigmaIDSq S₁ + b * achievableRate H_ID sigmaIDSq S₂ :=
          add_le_add (mul_le_mul_of_nonneg_left hr₁ ha) (mul_le_mul_of_nonneg_left hr₂ hb)
      _ ≤ achievableRate H_ID sigmaIDSq S :=
          (concaveOn_achievableRate H_ID hsigmaID).2 hS₁ hS₂ ha hb hab
  have he : a * e₁ + b * e₂ ≤ harvestedEnergy H_EH S := by
    simp only [S, harvestedEnergy_add, harvestedEnergy_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left he₁ ha) (mul_le_mul_of_nonneg_left he₂ hb)
  exact ⟨S, hS, htr, hill, hcrb, hr, he⟩

end PerformanceMetrics

end Papers.arxiv_2210_16716
