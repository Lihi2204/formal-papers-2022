module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoya Ozaki, Stefano Campagnola, and Ryu
   Funase, "Tube Stochastic Optimal Control for Nonlinear Constrained Trajectory Optimization
   Problems", arXiv:2202.12158 (v1), https://arxiv.org/abs/2202.12158 (DOI:
   https://doi.org/10.2514/1.G004363). Original paper copyright (c) 2020-2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2202_12158.UnscentedTransform

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Tube Stochastic Optimal Control: Sigma-Point Ensembles and Policy Interpolation

This module formalizes the sigma-point ensemble representation and feedback control policy
parametrization from Section 3.2 of Naoya Ozaki, Stefano Campagnola, and Ryu Funase, *Tube
Stochastic Optimal Control for Nonlinear Constrained Trajectory Optimization Problems*
(`arXiv:2202.12158v1`):

* `Papers.arxiv_2202_12158.SigmaState`, `Papers.arxiv_2202_12158.SigmaControl`,
  `Papers.arxiv_2202_12158.SigmaNoise`: state, control, and uncertainty sigma-point ensembles.
* `Papers.arxiv_2202_12158.utSigmaEnsemble`, `Papers.arxiv_2202_12158.utNoiseEnsemble`:
  sigma-point ensemble constructors from Gaussian means and covariances.
* `Papers.arxiv_2202_12158.evalPolicyOnSigma`, `Papers.arxiv_2202_12158.affineControlPolicy`:
  evaluation of Markov control policies on sigma points and affine state feedback.
* `Papers.arxiv_2202_12158.utSigmaPoint_injective_of_posDef`: pairwise distinctness of all
  `2 n_x + 1` sigma points for positive-definite covariance.
* `Papers.arxiv_2202_12158.sigmaPointInterpolatingPolicy`,
  `Papers.arxiv_2202_12158.piecewiseLinearSigmaPolicy`: exact interpolation across all sigma
  points by both a globally `C^∞` quadratic axis-interpolant and a globally continuous
  piecewise-linear policy, both reproducing affine policies identically.

## Source correspondence

Anchored to `arXiv:2202.12158v1`, `contents/3_tsoc_by_ut.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_12158

open scoped Matrix MatrixOrder

/-! ### Sigma-point ensembles and control policy parametrization -/

section SigmaEnsembles

/-- Ensemble of `2 n_x + 1` state sigma points `X_k` in `\mathbb{R}^{n_x}` indexed by
`Fin (2 * nx + 1)`. -/
abbrev SigmaState (nx : ℕ) := Fin (2 * nx + 1) → Fin nx → ℝ

/-- Definitional identity for `SigmaState`. -/
theorem SigmaState_def (nx : ℕ) :
    SigmaState nx = (Fin (2 * nx + 1) → Fin nx → ℝ) :=
  rfl

/-- Ensemble of `2 n_x + 1` control vectors `U_k` in `\mathbb{R}^{n_u}` indexed by state sigma
points. -/
abbrev SigmaControl (nx nu : ℕ) := Fin (2 * nx + 1) → Fin nu → ℝ

/-- Definitional identity for `SigmaControl`. -/
theorem SigmaControl_def (nx nu : ℕ) :
    SigmaControl nx nu = (Fin (2 * nx + 1) → Fin nu → ℝ) :=
  rfl

/-- Ensemble of `2 n_w + 1` uncertainty sigma points `W_k` in `\mathbb{R}^{n_w}` indexed by
`Fin (2 * nw + 1)`. -/
abbrev SigmaNoise (nw : ℕ) := Fin (2 * nw + 1) → Fin nw → ℝ

/-- Definitional identity for `SigmaNoise`. -/
theorem SigmaNoise_def (nw : ℕ) :
    SigmaNoise nw = (Fin (2 * nw + 1) → Fin nw → ℝ) :=
  rfl

/-- State sigma-point ensemble `X` constructed from mean `xbar`, covariance `P`, and UT parameter
`κ`. -/
noncomputable def utSigmaEnsemble {n : ℕ} (κ : ℝ) (xbar : Fin n → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) : SigmaState n :=
  utSigmaPoint κ xbar P

/-- Definitional unfolding of `utSigmaEnsemble`. -/
theorem utSigmaEnsemble_def {n : ℕ} (κ : ℝ) (xbar : Fin n → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) :
    utSigmaEnsemble κ xbar P = utSigmaPoint κ xbar P :=
  rfl

@[simp, grind =]
lemma utSigmaEnsemble_apply {n : ℕ} (κ : ℝ) (xbar : Fin n → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (i : Fin (2 * n + 1)) :
    utSigmaEnsemble κ xbar P i = utSigmaPoint κ xbar P i :=
  rfl

/-- Central sigma point (`i = 0`) of `utSigmaEnsemble` equals the mean `xbar`. -/
theorem utSigmaEnsemble_zero {n : ℕ} (κ : ℝ) (xbar : Fin n → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) :
    utSigmaEnsemble κ xbar P 0 = xbar := by
  simp

/-- At zero covariance, every sigma point of `utSigmaEnsemble` equals `xbar`. -/
theorem utSigmaEnsemble_zero_cov {n : ℕ} (κ : ℝ) (xbar : Fin n → ℝ) (i : Fin (2 * n + 1)) :
    utSigmaEnsemble κ xbar 0 i = xbar := by
  simp

/-- Zero-mean uncertainty sigma-point ensemble `W` generated from covariance `R` and UT parameter
`κw`. -/
noncomputable def utNoiseEnsemble {nw : ℕ} (κw : ℝ)
    (R : Matrix (Fin nw) (Fin nw) ℝ) : SigmaNoise nw :=
  utSigmaPoint κw 0 R

/-- Definitional unfolding of `utNoiseEnsemble`. -/
theorem utNoiseEnsemble_def {nw : ℕ} (κw : ℝ) (R : Matrix (Fin nw) (Fin nw) ℝ) :
    utNoiseEnsemble κw R = utSigmaPoint κw 0 R :=
  rfl

@[simp, grind =]
lemma utNoiseEnsemble_apply {nw : ℕ} (κw : ℝ) (R : Matrix (Fin nw) (Fin nw) ℝ)
    (j : Fin (2 * nw + 1)) :
    utNoiseEnsemble κw R j = utSigmaPoint κw 0 R j :=
  rfl

/-- Central uncertainty sigma point (`j = 0`) of `utNoiseEnsemble` vanishes. -/
theorem utNoiseEnsemble_zero {nw : ℕ} (κw : ℝ) (R : Matrix (Fin nw) (Fin nw) ℝ) :
    utNoiseEnsemble κw R 0 = 0 := by
  simp

/-- At zero noise covariance, every uncertainty sigma point vanishes. -/
theorem utNoiseEnsemble_zero_cov {nw : ℕ} (κw : ℝ) (j : Fin (2 * nw + 1)) :
    utNoiseEnsemble κw (0 : Matrix (Fin nw) (Fin nw) ℝ) j = 0 := by
  simp

/-- Evaluate a Markov control policy `μ` on every sigma point of the state ensemble `X`, yielding
the control sigma-point ensemble `U^{(i)} = μ(X^{(i)})`. -/
def evalPolicyOnSigma {nx nu : ℕ} (μ : (Fin nx → ℝ) → (Fin nu → ℝ))
    (X : SigmaState nx) : SigmaControl nx nu :=
  fun i ↦ μ (X i)

/-- Definitional unfolding of `evalPolicyOnSigma`. -/
theorem evalPolicyOnSigma_def {nx nu : ℕ} (μ : (Fin nx → ℝ) → (Fin nu → ℝ))
    (X : SigmaState nx) :
    evalPolicyOnSigma μ X = fun i ↦ μ (X i) :=
  rfl

@[simp, grind =]
lemma evalPolicyOnSigma_apply {nx nu : ℕ} (μ : (Fin nx → ℝ) → (Fin nu → ℝ))
    (X : SigmaState nx) (i : Fin (2 * nx + 1)) :
    evalPolicyOnSigma μ X i = μ (X i) :=
  rfl

/-- Evaluating a constant control policy on any state sigma-point ensemble produces a constant
control ensemble. -/
theorem evalPolicyOnSigma_const {nx nu : ℕ} (u₀ : Fin nu → ℝ) (X : SigmaState nx) :
    evalPolicyOnSigma (fun _ ↦ u₀) X = fun _ ↦ u₀ :=
  rfl

/-- Affine state-feedback control policy `μ(x) = u₀ + K *ᵥ (x - xbar)`. -/
def affineControlPolicy {nx nu : ℕ} (u₀ : Fin nu → ℝ) (K : Matrix (Fin nu) (Fin nx) ℝ)
    (xbar : Fin nx → ℝ) (x : Fin nx → ℝ) : Fin nu → ℝ :=
  u₀ + K *ᵥ (x - xbar)

/-- Definitional unfolding of `affineControlPolicy`. -/
theorem affineControlPolicy_def {nx nu : ℕ} (u₀ : Fin nu → ℝ) (K : Matrix (Fin nu) (Fin nx) ℝ)
    (xbar x : Fin nx → ℝ) :
    affineControlPolicy u₀ K xbar x = u₀ + K *ᵥ (x - xbar) :=
  rfl

@[simp, grind =]
lemma affineControlPolicy_apply {nx nu : ℕ} (u₀ : Fin nu → ℝ) (K : Matrix (Fin nu) (Fin nx) ℝ)
    (xbar x : Fin nx → ℝ) :
    affineControlPolicy u₀ K xbar x = u₀ + K *ᵥ (x - xbar) :=
  rfl

/-- At the nominal state `x = xbar`, an affine feedback policy evaluates to `u₀`. -/
theorem affineControlPolicy_at_mean {nx nu : ℕ} (u₀ : Fin nu → ℝ) (K : Matrix (Fin nu) (Fin nx) ℝ)
    (xbar : Fin nx → ℝ) :
    affineControlPolicy u₀ K xbar xbar = u₀ := by
  simp

/-- Rewrites `affineControlPolicy u₀ K xbar x` in the standard slope-intercept form
`K *ᵥ x + (u₀ - K *ᵥ xbar)`. -/
theorem affineControlPolicy_eq_mulVec_add {nx nu : ℕ} (u₀ : Fin nu → ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (xbar x : Fin nx → ℝ) :
    affineControlPolicy u₀ K xbar x = K *ᵥ x + (u₀ - K *ᵥ xbar) := by
  rw [affineControlPolicy_apply, Matrix.mulVec_sub]
  ext r
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

end SigmaEnsembles

/-! ### Sigma-point injectivity and exact policy interpolation -/

section PolicyInterpolation

private lemma fin_two_mul_add_one_cases {n : ℕ} (i : Fin (2 * n + 1)) :
    i = 0 ∨ (∃ j : Fin n, i = utPosIdx n j) ∨ (∃ j : Fin n, i = utNegIdx n j) := by
  by_cases h0 : i.val = 0
  · exact Or.inl (Fin.ext h0)
  · by_cases h1 : i.val ≤ n
    · refine Or.inr (Or.inl ⟨⟨i.val - 1, by omega⟩, Fin.ext ?_⟩)
      simp [utPosIdx_val]
      omega
    · refine Or.inr (Or.inr ⟨⟨i.val - n - 1, by omega⟩, Fin.ext ?_⟩)
      simp [utNegIdx_val]
      omega

/-- For positive-definite `P` and `n + κ > 0`, the symmetric UT matrix square root
`utSqrtMatrix κ P` is strictly positive definite. -/
theorem utSqrtMatrix_posDef {n : ℕ} {κ : ℝ} (hκ : 0 < (n : ℝ) + κ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    (utSqrtMatrix κ P).PosDef := by
  have hmul := utSqrtMatrix_mul_transpose hP.posSemidef hκ.le
  have hpos : (((n : ℝ) + κ) • P).PosDef := hP.smul hκ
  have hdet_pos := hpos.det_pos
  rw [← hmul, Matrix.det_mul, Matrix.det_transpose, ← sq] at hdet_pos
  have hdet : (utSqrtMatrix κ P).det ≠ 0 := by
    intro h0
    rw [h0, sq, mul_zero] at hdet_pos
    exact lt_irrefl 0 hdet_pos
  exact (utSqrtMatrix_posSemidef κ P).posDef_iff_det_ne_zero.mpr hdet

/-- For positive-definite `P` and `n + κ > 0`, `utSqrtMatrix κ P` has nonzero determinant. -/
theorem utSqrtMatrix_det_ne_zero {n : ℕ} {κ : ℝ} (hκ : 0 < (n : ℝ) + κ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    (utSqrtMatrix κ P).det ≠ 0 :=
  (utSqrtMatrix_posDef hκ hP).det_pos.ne'

private lemma mulVec_single_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    M *ᵥ Pi.single j (1 : ℝ) = fun r ↦ M r j := by
  ext r
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma normalizedSigmaCoord_cases {n : ℕ} {κ : ℝ} (hκ : 0 < (n : ℝ) + κ)
    (xbar : Fin n → ℝ) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    let S := utSqrtMatrix κ P
    S⁻¹ *ᵥ (utSigmaPoint κ xbar P 0 - xbar) = 0 ∧
    (∀ j : Fin n, S⁻¹ *ᵥ (utSigmaPoint κ xbar P (utPosIdx n j) - xbar) = Pi.single j 1) ∧
    (∀ j : Fin n, S⁻¹ *ᵥ (utSigmaPoint κ xbar P (utNegIdx n j) - xbar) = -(Pi.single j 1)) := by
  intro S
  have hunit : IsUnit S.det := isUnit_iff_ne_zero.mpr (utSqrtMatrix_det_ne_zero hκ hP)
  have hinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hunit
  refine ⟨by simp, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [utSigmaPoint_utPosIdx, add_sub_cancel_left, ← mulVec_single_one S j,
      Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  · rw [utSigmaPoint_utNegIdx, sub_sub_cancel_left, ← mulVec_single_one S j,
      Matrix.mulVec_neg, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]

/-- Whenever `P` is positive definite and `n + κ > 0`, all `2n + 1` sigma points
`utSigmaPoint κ xbar P i` are pairwise distinct. -/
theorem utSigmaPoint_injective_of_posDef {n : ℕ} {κ : ℝ} (hκ : 0 < (n : ℝ) + κ)
    (xbar : Fin n → ℝ) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    Function.Injective (utSigmaPoint κ xbar P) := by
  obtain ⟨hz0, hzp, hzn⟩ := normalizedSigmaCoord_cases hκ xbar hP
  let z : Fin (2 * n + 1) → Fin n → ℝ :=
    fun i ↦ (utSqrtMatrix κ P)⁻¹ *ᵥ (utSigmaPoint κ xbar P i - xbar)
  have hz_eq : ∀ {i₁ i₂}, utSigmaPoint κ xbar P i₁ = utSigmaPoint κ xbar P i₂ → z i₁ = z i₂ := by
    intro i₁ i₂ h
    dsimp only [z]
    rw [h]
  have h0p : ∀ j : Fin n, (0 : Fin n → ℝ) ≠ Pi.single j 1 := fun j h ↦ by
    have := congr_fun h j
    simp at this
  have h0n : ∀ j : Fin n, (0 : Fin n → ℝ) ≠ -(Pi.single j 1) := fun j h ↦ by
    have := congr_fun h j
    simp at this
  have hpn : ∀ j₁ j₂ : Fin n, (Pi.single j₁ (1 : ℝ) : Fin n → ℝ) ≠ -(Pi.single j₂ 1) := by
    intro j₁ j₂ h
    have hv := congr_fun h j₁
    by_cases hj : j₁ = j₂
    · subst hj
      simp at hv
      linarith
    · simp [hj] at hv
  have hpp : ∀ j₁ j₂ : Fin n,
      (Pi.single j₁ (1 : ℝ) : Fin n → ℝ) = Pi.single j₂ 1 → j₁ = j₂ := by
    intro j₁ j₂ h
    by_contra hj
    have hv := congr_fun h j₁
    simp [hj] at hv
  intro i₁ i₂ h
  have hzi := hz_eq h
  rcases fin_two_mul_add_one_cases i₁ with rfl | ⟨j₁, rfl⟩ | ⟨j₁, rfl⟩ <;>
    rcases fin_two_mul_add_one_cases i₂ with rfl | ⟨j₂, rfl⟩ | ⟨j₂, rfl⟩
  · rfl
  · exact absurd (hz0.symm.trans (hzi.trans (hzp j₂))) (h0p j₂)
  · exact absurd (hz0.symm.trans (hzi.trans (hzn j₂))) (h0n j₂)
  · exact absurd (hz0.symm.trans (hzi.symm.trans (hzp j₁))) (h0p j₁)
  · congr 1
    exact hpp j₁ j₂ ((hzp j₁).symm.trans (hzi.trans (hzp j₂)))
  · exact absurd ((hzp j₁).symm.trans (hzi.trans (hzn j₂))) (hpn j₁ j₂)
  · exact absurd (hz0.symm.trans (hzi.symm.trans (hzn j₁))) (h0n j₁)
  · exact absurd ((hzp j₂).symm.trans (hzi.symm.trans (hzn j₁))) (hpn j₂ j₁)
  · congr 1
    exact hpp j₁ j₂ (neg_inj.mp ((hzn j₁).symm.trans (hzi.trans (hzn j₂))))

/-- Smooth (`C^∞`) quadratic axis-interpolating feedback policy extending a control sigma-point
ensemble `U` from `(xbar, P)` to all states `x ∈ \mathbb{R}^{n_x}`: in normalized coordinates
`z = (utSqrtMatrix κ P)⁻¹ *ᵥ (x - xbar)`,
`μ(x) = U^{(0)} + ∑_j ((z_j(z_j + 1)/2) (U^{(j)} - U^{(0)}) + (z_j(z_j - 1)/2)
(U^{(j+n_x)} - U^{(0)}))`. -/
noncomputable def sigmaPointInterpolatingPolicy {nx nu : ℕ} (κ : ℝ)
    (xbar : Fin nx → ℝ) (P : Matrix (Fin nx) (Fin nx) ℝ) (U : SigmaControl nx nu)
    (x : Fin nx → ℝ) : Fin nu → ℝ :=
  let z := (utSqrtMatrix κ P)⁻¹ *ᵥ (x - xbar)
  U 0 + ∑ j : Fin nx,
    ((z j * (z j + 1) / 2) • (U (utPosIdx nx j) - U 0) +
      (z j * (z j - 1) / 2) • (U (utNegIdx nx j) - U 0))

/-- Definitional unfolding of `sigmaPointInterpolatingPolicy`. -/
theorem sigmaPointInterpolatingPolicy_def {nx nu : ℕ} (κ : ℝ)
    (xbar : Fin nx → ℝ) (P : Matrix (Fin nx) (Fin nx) ℝ) (U : SigmaControl nx nu)
    (x : Fin nx → ℝ) :
    sigmaPointInterpolatingPolicy κ xbar P U x =
      let z := (utSqrtMatrix κ P)⁻¹ *ᵥ (x - xbar)
      U 0 + ∑ j : Fin nx,
        ((z j * (z j + 1) / 2) • (U (utPosIdx nx j) - U 0) +
          (z j * (z j - 1) / 2) • (U (utNegIdx nx j) - U 0)) :=
  rfl

@[simp, grind =]
lemma sigmaPointInterpolatingPolicy_apply {nx nu : ℕ} (κ : ℝ)
    (xbar : Fin nx → ℝ) (P : Matrix (Fin nx) (Fin nx) ℝ) (U : SigmaControl nx nu)
    (x : Fin nx → ℝ) :
    sigmaPointInterpolatingPolicy κ xbar P U x =
      U 0 + ∑ j : Fin nx,
        ((((utSqrtMatrix κ P)⁻¹ *ᵥ (x - xbar)) j *
            (((utSqrtMatrix κ P)⁻¹ *ᵥ (x - xbar)) j + 1) / 2) •
          (U (utPosIdx nx j) - U 0) +
          (((utSqrtMatrix κ P)⁻¹ *ᵥ (x - xbar)) j *
            (((utSqrtMatrix κ P)⁻¹ *ᵥ (x - xbar)) j - 1) / 2) •
          (U (utNegIdx nx j) - U 0)) :=
  rfl

/-- Exact interpolation property of `sigmaPointInterpolatingPolicy`: whenever `P.PosDef` and
`nx + κ > 0`, `sigmaPointInterpolatingPolicy` reproduces `U i` at every sigma point `i`. -/
theorem sigmaPointInterpolatingPolicy_at_sigmaPoint {nx nu : ℕ} {κ : ℝ}
    (hκ : 0 < (nx : ℝ) + κ) (xbar : Fin nx → ℝ) {P : Matrix (Fin nx) (Fin nx) ℝ} (hP : P.PosDef)
    (U : SigmaControl nx nu) (i : Fin (2 * nx + 1)) :
    sigmaPointInterpolatingPolicy κ xbar P U (utSigmaPoint κ xbar P i) = U i := by
  obtain ⟨hz0, hzp, hzn⟩ := normalizedSigmaCoord_cases hκ xbar hP
  rw [sigmaPointInterpolatingPolicy_apply]
  rcases fin_two_mul_add_one_cases i with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [hz0]
    simp
  · rw [hzp k]
    have hterm : ∀ j : Fin nx,
        ((((Pi.single k (1 : ℝ) : Fin nx → ℝ) j *
            ((Pi.single k (1 : ℝ) : Fin nx → ℝ) j + 1) / 2) •
          (U (utPosIdx nx j) - U 0)) +
          (((Pi.single k (1 : ℝ) : Fin nx → ℝ) j *
            ((Pi.single k (1 : ℝ) : Fin nx → ℝ) j - 1) / 2) •
          (U (utNegIdx nx j) - U 0))) =
          if j = k then U (utPosIdx nx k) - U 0 else 0 := by
      intro j
      by_cases hj : j = k
      · subst hj
        simp
      · simp [hj]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true, add_sub_cancel]
  · rw [hzn k]
    have hterm : ∀ j : Fin nx,
        ((((-(Pi.single k (1 : ℝ) : Fin nx → ℝ)) j *
            ((-(Pi.single k (1 : ℝ) : Fin nx → ℝ)) j + 1) / 2) •
          (U (utPosIdx nx j) - U 0)) +
          (((-(Pi.single k (1 : ℝ) : Fin nx → ℝ)) j *
            ((-(Pi.single k (1 : ℝ) : Fin nx → ℝ)) j - 1) / 2) •
          (U (utNegIdx nx j) - U 0))) =
          if j = k then U (utNegIdx nx k) - U 0 else 0 := by
      intro j
      by_cases hj : j = k
      · subst hj
        simp only [Pi.neg_apply, Pi.single_eq_same, ite_true]
        norm_num
      · simp [hj]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true, add_sub_cancel]

/-- Evaluating `sigmaPointInterpolatingPolicy` on `utSigmaEnsemble κ xbar P` recovers `U`
identically whenever `P.PosDef` and `nx + κ > 0`. -/
theorem evalPolicyOnSigma_sigmaPointInterpolatingPolicy {nx nu : ℕ} {κ : ℝ}
    (hκ : 0 < (nx : ℝ) + κ) (xbar : Fin nx → ℝ) {P : Matrix (Fin nx) (Fin nx) ℝ} (hP : P.PosDef)
    (U : SigmaControl nx nu) :
    evalPolicyOnSigma (sigmaPointInterpolatingPolicy κ xbar P U)
      (utSigmaEnsemble κ xbar P) = U := by
  ext i r
  rw [evalPolicyOnSigma_apply, utSigmaEnsemble_apply,
    sigmaPointInterpolatingPolicy_at_sigmaPoint hκ xbar hP U i]

/-- `sigmaPointInterpolatingPolicy` is globally `C^∞`-smooth on `\mathbb{R}^{n_x}`. -/
theorem contDiff_sigmaPointInterpolatingPolicy {nx nu : ℕ} (κ : ℝ)
    (xbar : Fin nx → ℝ) (P : Matrix (Fin nx) (Fin nx) ℝ) (U : SigmaControl nx nu) :
    ContDiff ℝ (⊤ : ℕ∞) (sigmaPointInterpolatingPolicy κ xbar P U) := by
  have hz : ∀ j : Fin nx,
      ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin nx → ℝ ↦ ((utSqrtMatrix κ P)⁻¹ *ᵥ (x - xbar)) j) := by
    intro j
    have heq : (fun x : Fin nx → ℝ ↦ ((utSqrtMatrix κ P)⁻¹ *ᵥ (x - xbar)) j) =
        fun x ↦ ∑ c : Fin nx, (utSqrtMatrix κ P)⁻¹ j c *
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin nx ↦ ℝ) c x - xbar c) := by
      ext x
      simp [Matrix.mulVec, dotProduct]
    rw [heq]
    exact ContDiff.sum fun c _ ↦
      contDiff_const.mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin nx ↦ ℝ) c).contDiff.sub
          contDiff_const)
  have hfun : sigmaPointInterpolatingPolicy κ xbar P U =
      fun x ↦ U 0 + ∑ j : Fin nx,
        ((((utSqrtMatrix κ P)⁻¹ *ᵥ (x - xbar)) j *
            (((utSqrtMatrix κ P)⁻¹ *ᵥ (x - xbar)) j + 1) / 2) •
          (U (utPosIdx nx j) - U 0) +
          (((utSqrtMatrix κ P)⁻¹ *ᵥ (x - xbar)) j *
            (((utSqrtMatrix κ P)⁻¹ *ᵥ (x - xbar)) j - 1) / 2) •
          (U (utNegIdx nx j) - U 0)) := by
    ext x r
    simp [sigmaPointInterpolatingPolicy_apply]
  rw [hfun]
  refine contDiff_const.add (ContDiff.sum fun j _ ↦ ?_)
  have hp1 := (((hz j).mul ((hz j).add (contDiff_const (c := (1 : ℝ))))).div_const 2).smul_const
    (U (utPosIdx nx j) - U 0)
  have hp2 := (((hz j).mul ((hz j).sub (contDiff_const (c := (1 : ℝ))))).div_const 2).smul_const
    (U (utNegIdx nx j) - U 0)
  exact hp1.add hp2

private lemma sum_smul_mulVec_utSqrtMatrix {nx nu : ℕ} {κ : ℝ} (hκ : 0 < (nx : ℝ) + κ)
    (xbar : Fin nx → ℝ) {P : Matrix (Fin nx) (Fin nx) ℝ} (hP : P.PosDef)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (x : Fin nx → ℝ) :
    ∑ j : Fin nx,
      (((utSqrtMatrix κ P)⁻¹ *ᵥ (x - xbar)) j) •
        (K *ᵥ (fun r ↦ utSqrtMatrix κ P r j)) = K *ᵥ (x - xbar) := by
  have hunit : IsUnit (utSqrtMatrix κ P).det :=
    isUnit_iff_ne_zero.mpr (utSqrtMatrix_det_ne_zero hκ hP)
  have hmul : utSqrtMatrix κ P * (utSqrtMatrix κ P)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (utSqrtMatrix κ P) hunit
  have hrec : utSqrtMatrix κ P *ᵥ ((utSqrtMatrix κ P)⁻¹ *ᵥ (x - xbar)) = x - xbar := by
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  ext r
  calc
    (∑ j : Fin nx,
        (((utSqrtMatrix κ P)⁻¹ *ᵥ (x - xbar)) j) •
          (K *ᵥ (fun c ↦ utSqrtMatrix κ P c j))) r
      = ∑ j : Fin nx, ((utSqrtMatrix κ P)⁻¹ *ᵥ (x - xbar)) j *
          ∑ c : Fin nx, K r c * utSqrtMatrix κ P c j := by
        simp [Finset.sum_apply, Matrix.mulVec, dotProduct]
    _ = ∑ c : Fin nx, K r c *
          ∑ j : Fin nx, utSqrtMatrix κ P c j * ((utSqrtMatrix κ P)⁻¹ *ᵥ (x - xbar)) j := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (K *ᵥ (utSqrtMatrix κ P *ᵥ ((utSqrtMatrix κ P)⁻¹ *ᵥ (x - xbar)))) r := by
        simp [Matrix.mulVec, dotProduct]
    _ = (K *ᵥ (x - xbar)) r := by rw [hrec]

/-- When the sigma-point controls come from an affine state-feedback policy `u₀ + K *ᵥ (x - xbar)`
with `P.PosDef` and `nx + κ > 0`, `sigmaPointInterpolatingPolicy` reduces identically everywhere to
that affine feedback policy. -/
theorem sigmaPointInterpolatingPolicy_affine {nx nu : ℕ} {κ : ℝ} (hκ : 0 < (nx : ℝ) + κ)
    (u₀ : Fin nu → ℝ) (K : Matrix (Fin nu) (Fin nx) ℝ) (xbar : Fin nx → ℝ)
    {P : Matrix (Fin nx) (Fin nx) ℝ} (hP : P.PosDef) :
    sigmaPointInterpolatingPolicy κ xbar P
      (evalPolicyOnSigma (affineControlPolicy u₀ K xbar) (utSigmaEnsemble κ xbar P)) =
      affineControlPolicy u₀ K xbar := by
  ext x r
  rw [sigmaPointInterpolatingPolicy_apply, affineControlPolicy_apply]
  have h0 :
      evalPolicyOnSigma (affineControlPolicy u₀ K xbar) (utSigmaEnsemble κ xbar P) 0 = u₀ := by
    simp
  have hp : ∀ j : Fin nx,
      evalPolicyOnSigma (affineControlPolicy u₀ K xbar) (utSigmaEnsemble κ xbar P)
          (utPosIdx nx j) - u₀ =
        K *ᵥ (fun c ↦ utSqrtMatrix κ P c j) := fun j ↦ by
    simp [utSigmaPoint_utPosIdx]
  have hn : ∀ j : Fin nx,
      evalPolicyOnSigma (affineControlPolicy u₀ K xbar) (utSigmaEnsemble κ xbar P)
          (utNegIdx nx j) - u₀ =
        -(K *ᵥ (fun c ↦ utSqrtMatrix κ P c j)) := fun j ↦ by
    simp [utSigmaPoint_utNegIdx, Matrix.mulVec_neg]
  simp_rw [h0, hp, hn]
  have hsimp : ∀ j : Fin nx,
      ((((utSqrtMatrix κ P)⁻¹ *ᵥ (x - xbar)) j *
          (((utSqrtMatrix κ P)⁻¹ *ᵥ (x - xbar)) j + 1) / 2) •
        (K *ᵥ (fun c ↦ utSqrtMatrix κ P c j)) +
        (((utSqrtMatrix κ P)⁻¹ *ᵥ (x - xbar)) j *
          (((utSqrtMatrix κ P)⁻¹ *ᵥ (x - xbar)) j - 1) / 2) •
        (-(K *ᵥ (fun c ↦ utSqrtMatrix κ P c j)))) =
        (((utSqrtMatrix κ P)⁻¹ *ᵥ (x - xbar)) j) •
          (K *ᵥ (fun c ↦ utSqrtMatrix κ P c j)) := by
    intro j
    rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]
    congr 1
    ring
  simp_rw [hsimp, sum_smul_mulVec_utSqrtMatrix hκ xbar hP K x]

/-- Continuous piecewise-linear interpolating control policy extending `U` from `(xbar, P)` via
signed normalized coordinates `max 0 (z_j)` and `max 0 (-z_j)` where
`z = (utSqrtMatrix κ P)⁻¹ *ᵥ (x - xbar)`. -/
noncomputable def piecewiseLinearSigmaPolicy {nx nu : ℕ} (κ : ℝ)
    (xbar : Fin nx → ℝ) (P : Matrix (Fin nx) (Fin nx) ℝ) (U : SigmaControl nx nu)
    (x : Fin nx → ℝ) : Fin nu → ℝ :=
  let z := (utSqrtMatrix κ P)⁻¹ *ᵥ (x - xbar)
  U 0 + ∑ j : Fin nx,
    ((max 0 (z j)) • (U (utPosIdx nx j) - U 0) +
      (max 0 (-(z j))) • (U (utNegIdx nx j) - U 0))

/-- Definitional unfolding of `piecewiseLinearSigmaPolicy`. -/
theorem piecewiseLinearSigmaPolicy_def {nx nu : ℕ} (κ : ℝ)
    (xbar : Fin nx → ℝ) (P : Matrix (Fin nx) (Fin nx) ℝ) (U : SigmaControl nx nu)
    (x : Fin nx → ℝ) :
    piecewiseLinearSigmaPolicy κ xbar P U x =
      let z := (utSqrtMatrix κ P)⁻¹ *ᵥ (x - xbar)
      U 0 + ∑ j : Fin nx,
        ((max 0 (z j)) • (U (utPosIdx nx j) - U 0) +
          (max 0 (-(z j))) • (U (utNegIdx nx j) - U 0)) :=
  rfl

@[simp, grind =]
lemma piecewiseLinearSigmaPolicy_apply {nx nu : ℕ} (κ : ℝ)
    (xbar : Fin nx → ℝ) (P : Matrix (Fin nx) (Fin nx) ℝ) (U : SigmaControl nx nu)
    (x : Fin nx → ℝ) :
    piecewiseLinearSigmaPolicy κ xbar P U x =
      U 0 + ∑ j : Fin nx,
        ((max 0 (((utSqrtMatrix κ P)⁻¹ *ᵥ (x - xbar)) j)) • (U (utPosIdx nx j) - U 0) +
          (max 0 (-(((utSqrtMatrix κ P)⁻¹ *ᵥ (x - xbar)) j))) • (U (utNegIdx nx j) - U 0)) :=
  rfl

/-- Exact interpolation property of `piecewiseLinearSigmaPolicy`: whenever `P.PosDef` and
`nx + κ > 0`, `piecewiseLinearSigmaPolicy` reproduces `U i` at every sigma point `i`. -/
theorem piecewiseLinearSigmaPolicy_at_sigmaPoint {nx nu : ℕ} {κ : ℝ}
    (hκ : 0 < (nx : ℝ) + κ) (xbar : Fin nx → ℝ) {P : Matrix (Fin nx) (Fin nx) ℝ} (hP : P.PosDef)
    (U : SigmaControl nx nu) (i : Fin (2 * nx + 1)) :
    piecewiseLinearSigmaPolicy κ xbar P U (utSigmaPoint κ xbar P i) = U i := by
  obtain ⟨hz0, hzp, hzn⟩ := normalizedSigmaCoord_cases hκ xbar hP
  rw [piecewiseLinearSigmaPolicy_apply]
  rcases fin_two_mul_add_one_cases i with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [hz0]
    simp
  · rw [hzp k]
    have hterm : ∀ j : Fin nx,
        ((max 0 ((Pi.single k (1 : ℝ) : Fin nx → ℝ) j)) • (U (utPosIdx nx j) - U 0) +
          (max 0 (-((Pi.single k (1 : ℝ) : Fin nx → ℝ) j))) • (U (utNegIdx nx j) - U 0)) =
          if j = k then U (utPosIdx nx k) - U 0 else 0 := by
      intro j
      by_cases hj : j = k
      · subst hj
        simp only [Pi.single_eq_same, ite_true]
        rw [max_eq_right (by norm_num), max_eq_left (by norm_num)]
        simp
      · simp [hj]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true, add_sub_cancel]
  · rw [hzn k]
    have hterm : ∀ j : Fin nx,
        ((max 0 ((-(Pi.single k (1 : ℝ) : Fin nx → ℝ)) j)) • (U (utPosIdx nx j) - U 0) +
          (max 0 (-((-(Pi.single k (1 : ℝ) : Fin nx → ℝ)) j))) • (U (utNegIdx nx j) - U 0)) =
          if j = k then U (utNegIdx nx k) - U 0 else 0 := by
      intro j
      by_cases hj : j = k
      · subst hj
        simp only [Pi.neg_apply, Pi.single_eq_same, neg_neg, ite_true]
        rw [max_eq_left (by norm_num), max_eq_right (by norm_num)]
        simp
      · simp [hj]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true, add_sub_cancel]

/-- Evaluating `piecewiseLinearSigmaPolicy` on `utSigmaEnsemble κ xbar P` recovers `U`
identically whenever `P.PosDef` and `nx + κ > 0`. -/
theorem evalPolicyOnSigma_piecewiseLinearSigmaPolicy {nx nu : ℕ} {κ : ℝ}
    (hκ : 0 < (nx : ℝ) + κ) (xbar : Fin nx → ℝ) {P : Matrix (Fin nx) (Fin nx) ℝ} (hP : P.PosDef)
    (U : SigmaControl nx nu) :
    evalPolicyOnSigma (piecewiseLinearSigmaPolicy κ xbar P U)
      (utSigmaEnsemble κ xbar P) = U := by
  ext i r
  rw [evalPolicyOnSigma_apply, utSigmaEnsemble_apply,
    piecewiseLinearSigmaPolicy_at_sigmaPoint hκ xbar hP U i]

/-- `piecewiseLinearSigmaPolicy` is globally continuous on `\mathbb{R}^{n_x}`. -/
theorem continuous_piecewiseLinearSigmaPolicy {nx nu : ℕ} (κ : ℝ)
    (xbar : Fin nx → ℝ) (P : Matrix (Fin nx) (Fin nx) ℝ) (U : SigmaControl nx nu) :
    Continuous (piecewiseLinearSigmaPolicy κ xbar P U) := by
  have hz : ∀ j : Fin nx,
      Continuous (fun x : Fin nx → ℝ ↦ ((utSqrtMatrix κ P)⁻¹ *ᵥ (x - xbar)) j) := by
    intro j
    have heq : (fun x : Fin nx → ℝ ↦ ((utSqrtMatrix κ P)⁻¹ *ᵥ (x - xbar)) j) =
        fun x ↦ ∑ c : Fin nx, (utSqrtMatrix κ P)⁻¹ j c * (x c - xbar c) := by
      ext x
      simp [Matrix.mulVec, dotProduct]
    rw [heq]
    fun_prop
  have hfun : piecewiseLinearSigmaPolicy κ xbar P U =
      fun x ↦ U 0 + ∑ j : Fin nx,
        ((max 0 (((utSqrtMatrix κ P)⁻¹ *ᵥ (x - xbar)) j)) • (U (utPosIdx nx j) - U 0) +
          (max 0 (-(((utSqrtMatrix κ P)⁻¹ *ᵥ (x - xbar)) j))) • (U (utNegIdx nx j) - U 0)) := by
    ext x r
    simp [piecewiseLinearSigmaPolicy_apply]
  rw [hfun]
  fun_prop

/-- When the sigma-point controls come from an affine state-feedback policy `u₀ + K *ᵥ (x - xbar)`
with `P.PosDef` and `nx + κ > 0`, `piecewiseLinearSigmaPolicy` also reduces identically to that
affine feedback policy. -/
theorem piecewiseLinearSigmaPolicy_affine {nx nu : ℕ} {κ : ℝ} (hκ : 0 < (nx : ℝ) + κ)
    (u₀ : Fin nu → ℝ) (K : Matrix (Fin nu) (Fin nx) ℝ) (xbar : Fin nx → ℝ)
    {P : Matrix (Fin nx) (Fin nx) ℝ} (hP : P.PosDef) :
    piecewiseLinearSigmaPolicy κ xbar P
      (evalPolicyOnSigma (affineControlPolicy u₀ K xbar) (utSigmaEnsemble κ xbar P)) =
      affineControlPolicy u₀ K xbar := by
  ext x r
  rw [piecewiseLinearSigmaPolicy_apply, affineControlPolicy_apply]
  have h0 :
      evalPolicyOnSigma (affineControlPolicy u₀ K xbar) (utSigmaEnsemble κ xbar P) 0 = u₀ := by
    simp
  have hp : ∀ j : Fin nx,
      evalPolicyOnSigma (affineControlPolicy u₀ K xbar) (utSigmaEnsemble κ xbar P)
          (utPosIdx nx j) - u₀ =
        K *ᵥ (fun c ↦ utSqrtMatrix κ P c j) := fun j ↦ by
    simp [utSigmaPoint_utPosIdx]
  have hn : ∀ j : Fin nx,
      evalPolicyOnSigma (affineControlPolicy u₀ K xbar) (utSigmaEnsemble κ xbar P)
          (utNegIdx nx j) - u₀ =
        -(K *ᵥ (fun c ↦ utSqrtMatrix κ P c j)) := fun j ↦ by
    simp [utSigmaPoint_utNegIdx, Matrix.mulVec_neg]
  simp_rw [h0, hp, hn]
  have hsimp : ∀ j : Fin nx,
      ((max 0 (((utSqrtMatrix κ P)⁻¹ *ᵥ (x - xbar)) j)) •
        (K *ᵥ (fun c ↦ utSqrtMatrix κ P c j)) +
        (max 0 (-(((utSqrtMatrix κ P)⁻¹ *ᵥ (x - xbar)) j))) •
        (-(K *ᵥ (fun c ↦ utSqrtMatrix κ P c j)))) =
        (((utSqrtMatrix κ P)⁻¹ *ᵥ (x - xbar)) j) •
          (K *ᵥ (fun c ↦ utSqrtMatrix κ P c j)) := by
    intro j
    rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]
    congr 1
    rcases le_total (((utSqrtMatrix κ P)⁻¹ *ᵥ (x - xbar)) j) 0 with hle | hge
    · rw [max_eq_left hle, max_eq_right (neg_nonneg.mpr hle)]
      ring
    · rw [max_eq_right hge, max_eq_left (neg_nonpos.mpr hge)]
      ring
  simp_rw [hsimp, sum_smul_mulVec_utSqrtMatrix hκ xbar hP K x]

end PolicyInterpolation

end Papers.arxiv_2202_12158
