module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. L. Yakovlev, "Wave function asymptotics
   for scattering of three-particles with Coulomb interaction", arXiv:2206.07374,
   https://arxiv.org/abs/2206.07374, DOI: https://doi.org/10.1134/S0021364022601348. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07374.ShortRange
public import Papers.arxiv_2206_07374.Stage2Waves

import Papers.arxiv_2206_07374.AdiabaticTransform
import PaperLib.Analysis.SpecialFunctions.CoulombWave.Asymptotics
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Stage-2 Coupled-Channel Coulomb Asymptotics and Zero-Charge Reduction

Formalization under standard Lean axioms of the Stage-2 coupled-wave amplitude equations, the
$O(R^{-3})$ truncated and full coupled-channel radial Schrödinger residuals, phase-matched
asymptotic equivalence with Stage-1 waves, and the zero-charge reduction to short-range
Riccati–Hankel asymptotics from Section 3 of S. L. Yakovlev, *Wave function asymptotics for
scattering of three particles with Coulomb interaction* (`arXiv:2206.07374`).

## Main declarations

* Coupled-wave amplitude equations and $O(R^{-3})$ truncated residual:
  `coupledCoulombWavePlus_amplitude_eq`, `coupledCoulombWaveMinus_amplitude_eq`,
  `coupledCoulombWavePlus_transformedTruncatedResidual_isBigO`,
  `coupledCoulombWaveMinus_transformedTruncatedResidual_isBigO`.
* Phase matching, full scattering residual, Stage-1 equivalence, and zero-charge limit:
  `coupledCoulombWavePlus_equiv_stage1Shifted`, `coupledCoulombWaveMinus_equiv_stage1Shifted`,
  `IsAdiabaticDiagonalization.sub_limit_isBigO`,
  `IsAdiabaticDiagonalization.limit_mem_unitaryGroup`,
  `coulombScatteringAsymp_matrixResidual_isBigO`,
  `coulombScatteringAsymp_centrifugal_matrixResidual_isBigO`,
  `coulombScatteringAsymp_equiv_stage1Shifted`, `coulombScatteringTwoSided_equiv_stage1Shifted`,
  `firstOrderEigenvalue_one_centrifugal`, `adiabaticConnection_one_centrifugal`,
  `adiabaticConnection_one_centrifugal_smul`, `zero_charge_constant_frame_diagonalization`,
  `phaseMatchedZ0_zero_charge`, `coulombScatteringAsymp_zero_charge_eq_shortRangeRiccatiHankel`,
  `coulombScatteringAsymp_zero_charge_canonical_eq_shortRangeRiccatiHankel`.

## Source correspondence

* `3B-Coulomb-en.tex` (Section 3, lines 500–618):
  - Coupled-wave amplitude ODE and $O(R^{-3})$ truncated residual (lines 500–558,
    Eqs. `U-ZU`, `TT`, `T12`, `T-0`, `T-1`): `coupledCoulombWavePlus_amplitude_eq`,
    `coupledCoulombWaveMinus_amplitude_eq`,
    `coupledCoulombWavePlus_transformedTruncatedResidual_isBigO`,
    `coupledCoulombWaveMinus_transformedTruncatedResidual_isBigO`.
  - Phase matching, full scattering residual, Stage-1 equivalence, and zero-charge reduction
    (lines 560–612, Eqs. `hat U-hatU-0`, `F-as`, `as-as`, `Psi-as-QL`):
    `coupledCoulombWavePlus_equiv_stage1Shifted`, `coupledCoulombWaveMinus_equiv_stage1Shifted`,
    `coulombScatteringAsymp_matrixResidual_isBigO`, `coulombScatteringAsymp_equiv_stage1Shifted`,
    `coulombScatteringAsymp_zero_charge_eq_shortRangeRiccatiHankel`.

## Formalization Notes

See `Papers/arxiv_2206_07374/README.md` (`## Formalization Notes`) for details on the repaired
logarithm argument `2 * P * R` in Eq. (`u_L-as`), the phase-matched amplitudes
`phaseMatchedZ0Plus` / `phaseMatchedZ0Minus` in Eq. (`hat U-hatU-0`), and the constant right
factor `Vᴴ` in Eq. (`F-as`).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Metric Set
open scoped ComplexOrder ContDiff Matrix Matrix.Norms.Frobenius Real Topology

namespace Papers.arxiv_2206_07374

/-! ### 1. Coupled-wave amplitude equations and $O(R^{-3})$ truncated residual -/

section TruncatedResidual

private lemma inv_diagonal_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ι → ℂ} (hf : ∀ K, f K ≠ 0) :
    (Matrix.diagonal f)⁻¹ = Matrix.diagonal (fun K ↦ (f K)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext K N
  by_cases hKN : K = N
  · subst hKN; simp [mul_inv_cancel₀ (hf K)]
  · simp [hKN]

private lemma contDiffAt_inv_smul_const {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) {R : ℝ}
    (hR : R ≠ 0) : ContDiffAt ℝ 2 (fun r : ℝ ↦ (r : ℂ)⁻¹ • M) R := by
  have hinv : ContDiffAt ℝ 2 (fun r : ℝ ↦ (r : ℂ)⁻¹) R :=
    (contDiffAt_inv ℝ (Complex.ofReal_ne_zero.mpr hR)).comp R
      Complex.ofRealCLM.contDiff.contDiffAt
  exact hinv.smul contDiffAt_const

private lemma hasDerivAt_const_add_inv_smul {ι : Type*} (Z₀ M : Matrix ι ι ℂ) {R : ℝ}
    (hR : R ≠ 0) :
    HasDerivAt (fun r : ℝ ↦ Z₀ + (r : ℂ)⁻¹ • M) (-(((R : ℂ) ^ 2)⁻¹) • M) R := by
  rw [hasDerivAt_matrix_iff]
  intro K N
  have h1 : HasDerivAt (fun r : ℝ ↦ r⁻¹ • M K N) (-(R ^ 2)⁻¹ • M K N) R :=
    (hasDerivAt_inv hR).smul_const (M K N)
  have h2 := (hasDerivAt_const R (Z₀ K N)).add h1
  convert h2 using 1
  · ext r; simp [Complex.real_smul]
  · simp [Complex.real_smul]

private lemma hasDerivAt_neg_inv_sq_smul_const {ι : Type*} (M : Matrix ι ι ℂ) {R : ℝ}
    (hR : R ≠ 0) :
    HasDerivAt (fun r : ℝ ↦ -(((r : ℂ) ^ 2)⁻¹) • M) ((2 / (R : ℂ) ^ 3) • M) R := by
  have hreal : HasDerivAt (fun r : ℝ ↦ -((r ^ 2)⁻¹)) (2 / R ^ 3) R := by
    have hp : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * R) R := by simpa using hasDerivAt_pow 2 R
    convert (hp.inv (pow_ne_zero 2 hR)).neg using 1
    field_simp
  rw [hasDerivAt_matrix_iff]
  intro K N
  convert hreal.smul_const (M K N) using 1
  · ext r; simp [Complex.real_smul]
  · simp [Complex.real_smul]

private lemma hasDerivAt_matrix_const {ι : Type*} (r : ℝ) (S : Matrix ι ι ℂ) :
    HasDerivAt (fun _ : ℝ ↦ S) 0 r :=
  hasDerivAt_matrix_iff.mpr fun i j ↦ hasDerivAt_const r (S i j)

private lemma hasDerivAt_matrix_mul_const {ι : Type*} [Fintype ι] {F : ℝ → Matrix ι ι ℂ}
    {F' : Matrix ι ι ℂ} (S : Matrix ι ι ℂ) {r : ℝ} (hF : HasDerivAt F F' r) :
    HasDerivAt (fun t ↦ F t * S) (F' * S) r := by
  have h := hasDerivAt_matrix_mul hF (hasDerivAt_matrix_const r S)
  rwa [Matrix.mul_zero, add_zero] at h

private lemma contDiffAt_matrix_of_entries {ι : Type*} [Fintype ι] {F : ℝ → Matrix ι ι ℂ}
    {R : ℝ} (h : ∀ K N : ι, ContDiffAt ℝ 2 (fun r ↦ F r K N) R) : ContDiffAt ℝ 2 F R := by
  let lm : (ι → ι → ℂ) →ₗ[ℝ] Matrix ι ι ℂ :=
    { toFun := fun f ↦ Matrix.of f, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact lm.toContinuousLinearMap.contDiff.contDiffAt.comp R
    (contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ h i j)

private lemma contDiffAt_matrix_mul {ι : Type*} [Fintype ι] {A B : ℝ → Matrix ι ι ℂ} {R : ℝ}
    (hA : ContDiffAt ℝ 2 A R) (hB : ContDiffAt ℝ 2 B R) :
    ContDiffAt ℝ 2 (fun r ↦ A r * B r) R := by
  refine contDiffAt_matrix_of_entries fun K N ↦ ?_
  have hfn : (fun r ↦ (A r * B r) K N) = fun r ↦ ∑ J : ι, A r K J * B r J N := by
    ext r; simp [Matrix.mul_apply]
  rw [hfn]
  refine ContDiffAt.sum fun J _ ↦ ?_
  let projA : Matrix ι ι ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M ↦ M K J, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let projB : Matrix ι ι ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M ↦ M J N, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact (projA.toContinuousLinearMap.contDiff.contDiffAt.comp R hA).mul
    (projB.toContinuousLinearMap.contDiff.contDiffAt.comp R hB)

private lemma inv_smul_const_isBigO_inv {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) :
    (fun R : ℝ ↦ (R : ℂ)⁻¹ • M) =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
  refine isBigO_iff.mpr ⟨‖M‖, (eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_⟩
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le,
    Real.norm_of_nonneg (inv_nonneg.mpr hR.le), mul_comm]

private lemma rpow_neg_le_rpow_neg {a b : ℝ} (hab : a ≤ b) :
    (fun R : ℝ ↦ R ^ a) =O[atTop] (fun R : ℝ ↦ R ^ b) := by
  refine isBigO_iff.mpr ⟨1, (eventually_ge_atTop (1 : ℝ)).mono fun R hR ↦ ?_⟩
  have hpos : 0 < R := by linarith
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
  exact Real.rpow_le_rpow_of_exponent_le hR hab

private lemma inv_eq_rpow_neg_one_eventually :
    (fun R : ℝ ↦ R⁻¹) =ᶠ[atTop] (fun R : ℝ ↦ R ^ (-1 : ℝ)) :=
  (eventually_gt_atTop (0 : ℝ)).mono fun R _ ↦ (Real.rpow_neg_one R).symm

private lemma transformedTruncatedResidual_product_at {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V L : Matrix ι ι ℂ) (d : ι → ℝ) (P : ℝ)
    (Z U : ℝ → Matrix ι ι ℂ) {R : ℝ}
    (hZ : ContDiffAt ℝ 2 Z R) (hU : ContDiffAt ℝ 2 U R)
    (hU_ode : -deriv (deriv U) R - ((P : ℂ) ^ 2) • U R +
      ((R : ℂ)⁻¹ • Matrix.diagonal (fun K ↦ (d K : ℂ)) +
        (((R : ℂ) ^ 2)⁻¹) • firstOrderDiagMatrix V L) * U R = 0) :
    let D₀ : Matrix ι ι ℂ := Matrix.diagonal fun K ↦ (d K : ℂ)
    let D₁ : Matrix ι ι ℂ := firstOrderDiagMatrix V L
    let A : Matrix ι ι ℂ := adiabaticConnection V L d
    transformedTruncatedResidual V L d P (fun r ↦ Z r * U r) R =
      ((R : ℂ)⁻¹ • (D₀ * Z R - Z R * D₀) +
        (((R : ℂ) ^ 2)⁻¹) • (D₁ * Z R - Z R * D₁) -
        deriv (deriv Z) R +
        ((2 / (R : ℂ) ^ 2) • A) * deriv Z R) * U R +
      (-(2 : ℂ) • deriv Z R + ((2 / (R : ℂ) ^ 2) • A) * Z R) * deriv U R := by
  dsimp only
  set D₀ : Matrix ι ι ℂ := Matrix.diagonal fun K ↦ (d K : ℂ)
  set D₁ : Matrix ι ι ℂ := firstOrderDiagMatrix V L
  set A : Matrix ι ι ℂ := adiabaticConnection V L d
  have hZ_diff : DifferentiableAt ℝ Z R := hZ.differentiableAt (by norm_num)
  have hU_diff : DifferentiableAt ℝ U R := hU.differentiableAt (by norm_num)
  have hZ'_diff : DifferentiableAt ℝ (deriv Z) R :=
    (hZ.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt (by norm_num)
  have hU'_diff : DifferentiableAt ℝ (deriv U) R :=
    (hU.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt (by norm_num)
  have h1_at : deriv (fun r ↦ Z r * U r) R = deriv Z R * U R + Z R * deriv U R :=
    (hasDerivAt_matrix_mul hZ_diff.hasDerivAt hU_diff.hasDerivAt).deriv
  have h1_ev : deriv (fun r ↦ Z r * U r) =ᶠ[𝓝 R] fun r ↦ deriv Z r * U r + Z r * deriv U r := by
    refine ((hZ.eventually (by norm_num)).and (hU.eventually (by norm_num))).mono
      fun r ⟨hrZ, hrU⟩ ↦ ?_
    exact (hasDerivAt_matrix_mul (hrZ.differentiableAt (by norm_num)).hasDerivAt
      (hrU.differentiableAt (by norm_num)).hasDerivAt).deriv
  have h2_at : deriv (deriv (fun r ↦ Z r * U r)) R =
      deriv (deriv Z) R * U R + (2 : ℂ) • (deriv Z R * deriv U R) + Z R * deriv (deriv U) R := by
    have hd_eq : deriv (deriv (fun r ↦ Z r * U r)) R =
        deriv (fun r ↦ deriv Z r * U r + Z r * deriv U r) R :=
      h1_ev.deriv_eq
    rw [hd_eq]
    have hd1 := hasDerivAt_matrix_mul hZ'_diff.hasDerivAt hU_diff.hasDerivAt
    have hd2 := hasDerivAt_matrix_mul hZ_diff.hasDerivAt hU'_diff.hasDerivAt
    have hd_add : deriv (fun r ↦ deriv Z r * U r + Z r * deriv U r) R =
        (deriv (deriv Z) R * U R + deriv Z R * deriv U R) +
          (deriv Z R * deriv U R + Z R * deriv (deriv U) R) :=
      (hd1.add hd2).deriv
    rw [hd_add, two_smul]
    abel
  have hU_d2 : -deriv (deriv U) R = ((P : ℂ) ^ 2) • U R -
      ((R : ℂ)⁻¹ • D₀ + (((R : ℂ) ^ 2)⁻¹) • D₁) * U R := by
    calc -deriv (deriv U) R
        = (-deriv (deriv U) R - ((P : ℂ) ^ 2) • U R +
            ((R : ℂ)⁻¹ • D₀ + (((R : ℂ) ^ 2)⁻¹) • D₁) * U R) +
          (((P : ℂ) ^ 2) • U R - ((R : ℂ)⁻¹ • D₀ + (((R : ℂ) ^ 2)⁻¹) • D₁) * U R) := by abel
      _ = 0 + (((P : ℂ) ^ 2) • U R - ((R : ℂ)⁻¹ • D₀ + (((R : ℂ) ^ 2)⁻¹) • D₁) * U R) := by
            rw [hU_ode]
      _ = ((P : ℂ) ^ 2) • U R - ((R : ℂ)⁻¹ • D₀ + (((R : ℂ) ^ 2)⁻¹) • D₁) * U R := zero_add _
  rw [transformedTruncatedResidual_def, h2_at, h1_at]
  have hZU2 : -(Z R * deriv (deriv U) R) = Z R * (-deriv (deriv U) R) := by
    rw [Matrix.mul_neg]
  calc -(deriv (deriv Z) R * U R + (2 : ℂ) • (deriv Z R * deriv U R) +
            Z R * deriv (deriv U) R) -
          ((P : ℂ) ^ 2) • (Z R * U R) +
          ((R : ℂ)⁻¹ • D₀ + (((R : ℂ) ^ 2)⁻¹) • D₁) * (Z R * U R) +
          ((2 / (R : ℂ) ^ 2) • A) * (deriv Z R * U R + Z R * deriv U R)
      = -(deriv (deriv Z) R * U R) - (2 : ℂ) • (deriv Z R * deriv U R) +
          Z R * (-deriv (deriv U) R) - ((P : ℂ) ^ 2) • (Z R * U R) +
          ((R : ℂ)⁻¹ • D₀ + (((R : ℂ) ^ 2)⁻¹) • D₁) * (Z R * U R) +
          ((2 / (R : ℂ) ^ 2) • A) * (deriv Z R * U R + Z R * deriv U R) := by
            rw [← hZU2]; abel
    _ = -(deriv (deriv Z) R * U R) - (2 : ℂ) • (deriv Z R * deriv U R) +
          Z R * (((P : ℂ) ^ 2) • U R - ((R : ℂ)⁻¹ • D₀ + (((R : ℂ) ^ 2)⁻¹) • D₁) * U R) -
          ((P : ℂ) ^ 2) • (Z R * U R) +
          ((R : ℂ)⁻¹ • D₀ + (((R : ℂ) ^ 2)⁻¹) • D₁) * (Z R * U R) +
          ((2 / (R : ℂ) ^ 2) • A) * (deriv Z R * U R + Z R * deriv U R) := by
            rw [hU_d2]
    _ = ((R : ℂ)⁻¹ • (D₀ * Z R - Z R * D₀) +
          (((R : ℂ) ^ 2)⁻¹) • (D₁ * Z R - Z R * D₁) -
          deriv (deriv Z) R +
          ((2 / (R : ℂ) ^ 2) • A) * deriv Z R) * U R +
        (-(2 : ℂ) • deriv Z R + ((2 / (R : ℂ) ^ 2) • A) * Z R) * deriv U R := by
          simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_assoc, smul_sub, neg_smul]
          abel

/-- Exact amplitude equation (`Eq. U-ZU` / `T12`) for the outgoing coupled wave
$\hat{\mathbb{U}}^+ = \mathbb{Z}^+ \check{\mathbb{U}}^+$ when $\check{\mathbb{U}}^+(R, P)$ is
invertible (which holds eventually as $R \to \infty$). -/
theorem coupledCoulombWavePlus_amplitude_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (V L : Matrix ι ι ℂ) (d : ι → ℝ) {P R : ℝ} (z0 : ι → ℂ)
    (hd1 : ∀ K, 0 ≤ firstOrderEigenvalue V L K) (hP : 0 < P) (hR : 0 < R)
    (hne : ∀ K, diagCoulombWavePlus deg d (firstOrderEigenvalue V L) P R K K ≠ 0) :
    let d1 := firstOrderEigenvalue V L
    let A := adiabaticConnection V L d
    let D₀ : Matrix ι ι ℂ := Matrix.diagonal fun K ↦ (d K : ℂ)
    let D₁ : Matrix ι ι ℂ := firstOrderDiagMatrix V L
    let Z := coupledAmplitudePlus A d P z0
    let U := diagCoulombWavePlus deg d d1 P
    transformedTruncatedResidual V L d P
        (coupledCoulombWavePlus deg A d d1 P z0) R * (U R)⁻¹ =
      (R : ℂ)⁻¹ • (D₀ * Z R - Z R * D₀) +
        (((R : ℂ) ^ 2)⁻¹) • (D₁ * Z R - Z R * D₁) -
        deriv (deriv Z) R -
        (2 : ℂ) • (deriv Z R * (deriv U R * (U R)⁻¹)) +
        ((2 / (R : ℂ) ^ 2) • A) * deriv Z R +
        ((2 / (R : ℂ) ^ 2) • A) * Z R * (deriv U R * (U R)⁻¹) := by
  dsimp only
  set d1 := firstOrderEigenvalue V L
  set A := adiabaticConnection V L d
  set Z := coupledAmplitudePlus A d P z0
  set U := diagCoulombWavePlus deg d d1 P
  have hZ : ContDiffAt ℝ 2 Z R := by
    have hfn : Z =
        fun r : ℝ ↦ Matrix.diagonal z0 + (r : ℂ)⁻¹ • firstOrderAmplitudePlus A d P z0 :=
      funext fun r ↦ coupledAmplitudePlus_def A d P z0 r
    rw [hfn]
    exact contDiffAt_const.add (contDiffAt_inv_smul_const _ hR.ne')
  have hU := diagCoulombWavePlus_contDiffAt deg d d1 hd1 hP hR
  have hU_ode : -deriv (deriv U) R - ((P : ℂ) ^ 2) • U R +
      ((R : ℂ)⁻¹ • Matrix.diagonal (fun K ↦ (d K : ℂ)) +
        (((R : ℂ) ^ 2)⁻¹) • firstOrderDiagMatrix V L) * U R = 0 := by
    rw [firstOrderDiagMatrix_def]
    exact diagCoulombWavePlus_diagonal_ode deg d d1 hd1 hP hR
  have hUU : U R * (U R)⁻¹ = 1 := by
    have hUd : U R = Matrix.diagonal fun K ↦ U R K K := by
      ext K N; by_cases hKN : K = N <;> simp [U, diagCoulombWavePlus_def, hKN]
    have hinv : (U R)⁻¹ = Matrix.diagonal fun K ↦ (U R K K)⁻¹ := by
      conv_lhs => rw [hUd]
      exact inv_diagonal_of_ne_zero hne
    rw [hinv]
    conv_lhs => arg 1; rw [hUd]
    rw [Matrix.diagonal_mul_diagonal]
    ext K N
    by_cases hKN : K = N
    · subst hKN; simp [mul_inv_cancel₀ (hne K)]
    · simp [hKN]
  have hprod := transformedTruncatedResidual_product_at V L d P Z U hZ hU hU_ode
  have hfn_w : coupledCoulombWavePlus deg A d d1 P z0 = fun r ↦ Z r * U r :=
    funext fun r ↦ coupledCoulombWavePlus_def deg A d d1 P z0 r
  rw [hfn_w, hprod]
  dsimp only [A]
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_assoc, hUU,
    Matrix.mul_one, neg_smul]
  abel

/-- Exact amplitude equation (`Eq. U-ZU` / `T12`) for the incoming coupled wave
$\hat{\mathbb{U}}^- = \mathbb{Z}^- \check{\mathbb{U}}^-$ when $\check{\mathbb{U}}^-(R, P)$ is
invertible (which holds eventually as $R \to \infty$). -/
theorem coupledCoulombWaveMinus_amplitude_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (V L : Matrix ι ι ℂ) (d : ι → ℝ) {P R : ℝ} (z0 : ι → ℂ)
    (hd1 : ∀ K, 0 ≤ firstOrderEigenvalue V L K) (hP : 0 < P) (hR : 0 < R)
    (hne : ∀ K, diagCoulombWaveMinus deg d (firstOrderEigenvalue V L) P R K K ≠ 0) :
    let d1 := firstOrderEigenvalue V L
    let A := adiabaticConnection V L d
    let D₀ : Matrix ι ι ℂ := Matrix.diagonal fun K ↦ (d K : ℂ)
    let D₁ : Matrix ι ι ℂ := firstOrderDiagMatrix V L
    let Z := coupledAmplitudeMinus A d P z0
    let U := diagCoulombWaveMinus deg d d1 P
    transformedTruncatedResidual V L d P
        (coupledCoulombWaveMinus deg A d d1 P z0) R * (U R)⁻¹ =
      (R : ℂ)⁻¹ • (D₀ * Z R - Z R * D₀) +
        (((R : ℂ) ^ 2)⁻¹) • (D₁ * Z R - Z R * D₁) -
        deriv (deriv Z) R -
        (2 : ℂ) • (deriv Z R * (deriv U R * (U R)⁻¹)) +
        ((2 / (R : ℂ) ^ 2) • A) * deriv Z R +
        ((2 / (R : ℂ) ^ 2) • A) * Z R * (deriv U R * (U R)⁻¹) := by
  dsimp only
  set d1 := firstOrderEigenvalue V L
  set A := adiabaticConnection V L d
  set Z := coupledAmplitudeMinus A d P z0
  set U := diagCoulombWaveMinus deg d d1 P
  have hZ : ContDiffAt ℝ 2 Z R := by
    have hfn : Z =
        fun r : ℝ ↦ Matrix.diagonal z0 + (r : ℂ)⁻¹ • firstOrderAmplitudeMinus A d P z0 :=
      funext fun r ↦ coupledAmplitudeMinus_def A d P z0 r
    rw [hfn]
    exact contDiffAt_const.add (contDiffAt_inv_smul_const _ hR.ne')
  have hU := diagCoulombWaveMinus_contDiffAt deg d d1 hd1 hP hR
  have hU_ode : -deriv (deriv U) R - ((P : ℂ) ^ 2) • U R +
      ((R : ℂ)⁻¹ • Matrix.diagonal (fun K ↦ (d K : ℂ)) +
        (((R : ℂ) ^ 2)⁻¹) • firstOrderDiagMatrix V L) * U R = 0 := by
    rw [firstOrderDiagMatrix_def]
    exact diagCoulombWaveMinus_diagonal_ode deg d d1 hd1 hP hR
  have hUU : U R * (U R)⁻¹ = 1 := by
    have hUd : U R = Matrix.diagonal fun K ↦ U R K K := by
      ext K N; by_cases hKN : K = N <;> simp [U, diagCoulombWaveMinus_def, hKN]
    have hinv : (U R)⁻¹ = Matrix.diagonal fun K ↦ (U R K K)⁻¹ := by
      conv_lhs => rw [hUd]
      exact inv_diagonal_of_ne_zero hne
    rw [hinv]
    conv_lhs => arg 1; rw [hUd]
    rw [Matrix.diagonal_mul_diagonal]
    ext K N
    by_cases hKN : K = N
    · subst hKN; simp [mul_inv_cancel₀ (hne K)]
    · simp [hKN]
  have hprod := transformedTruncatedResidual_product_at V L d P Z U hZ hU hU_ode
  have hfn_w : coupledCoulombWaveMinus deg A d d1 P z0 = fun r ↦ Z r * U r :=
    funext fun r ↦ coupledCoulombWaveMinus_def deg A d d1 P z0 r
  rw [hfn_w, hprod]
  dsimp only [A]
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_assoc, hUU,
    Matrix.mul_one, neg_smul]
  abel

private lemma coupledCoulombWave_transformedTruncatedResidual_isBigO_aux
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {sgn : ℂ} (hsgn : sgn = Complex.I ∨ sgn = -Complex.I)
    (V L : Matrix ι ι ℂ) (d : ι → ℝ) {P : ℝ} (hP : 0 < P) (z0 : ι → ℂ)
    (U : ℝ → Matrix ι ι ℂ)
    (hU_cd : ∀ {R : ℝ}, 0 < R → ContDiffAt ℝ 2 U R)
    (hU_ode : ∀ {R : ℝ}, 0 < R →
      -deriv (deriv U) R - ((P : ℂ) ^ 2) • U R +
        ((R : ℂ)⁻¹ • Matrix.diagonal (fun K ↦ (d K : ℂ)) +
          (((R : ℂ) ^ 2)⁻¹) • firstOrderDiagMatrix V L) * U R = 0)
    (hU_O1 : U =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hU_err : (fun R : ℝ ↦ deriv U R - (sgn * (P : ℂ)) • U R) =O[atTop] (fun R : ℝ ↦ R⁻¹)) :
    let A := adiabaticConnection V L d
    let Z : ℝ → Matrix ι ι ℂ :=
      fun R ↦ Matrix.diagonal z0 + (R : ℂ)⁻¹ • firstOrderAmplitude sgn A d P z0
    transformedTruncatedResidual V L d P (fun R ↦ Z R * U R) =O[atTop]
      (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
  dsimp only
  set D₀ : Matrix ι ι ℂ := Matrix.diagonal fun K ↦ (d K : ℂ)
  set D₁ : Matrix ι ι ℂ := firstOrderDiagMatrix V L
  set A : Matrix ι ι ℂ := adiabaticConnection V L d
  set Z₀ : Matrix ι ι ℂ := Matrix.diagonal z0
  set Z₁ : Matrix ι ι ℂ := firstOrderAmplitude sgn A d P z0
  set Z : ℝ → Matrix ι ι ℂ := fun R ↦ Z₀ + (R : ℂ)⁻¹ • Z₁
  set E : ℝ → Matrix ι ι ℂ := fun R ↦ deriv U R - (sgn * (P : ℂ)) • U R
  obtain ⟨hT0, hT1⟩ := firstOrderAmplitude_commutator_eq hsgn V L d hP.ne' z0
  change D₀ * Z₀ - Z₀ * D₀ = 0 at hT0
  change ((2 : ℂ) * sgn * (P : ℂ)) • Z₁ + (D₀ * Z₁ - Z₁ * D₀) =
    -(D₁ * Z₀ - Z₀ * D₁) - ((2 : ℂ) * sgn * (P : ℂ)) • (A * Z₀) at hT1
  have hT1_sum : (D₀ * Z₁ - Z₁ * D₀) + (D₁ * Z₀ - Z₀ * D₁) +
      ((2 : ℂ) * sgn * (P : ℂ)) • Z₁ + ((2 : ℂ) * sgn * (P : ℂ)) • (A * Z₀) = 0 := by
    calc (D₀ * Z₁ - Z₁ * D₀) + (D₁ * Z₀ - Z₀ * D₁) +
            ((2 : ℂ) * sgn * (P : ℂ)) • Z₁ + ((2 : ℂ) * sgn * (P : ℂ)) • (A * Z₀)
        = (((2 : ℂ) * sgn * (P : ℂ)) • Z₁ + (D₀ * Z₁ - Z₁ * D₀)) +
            (D₁ * Z₀ - Z₀ * D₁) + ((2 : ℂ) * sgn * (P : ℂ)) • (A * Z₀) := by abel
      _ = (-(D₁ * Z₀ - Z₀ * D₁) - ((2 : ℂ) * sgn * (P : ℂ)) • (A * Z₀)) +
            (D₁ * Z₀ - Z₀ * D₁) + ((2 : ℂ) * sgn * (P : ℂ)) • (A * Z₀) := by rw [hT1]
      _ = 0 := by abel
  have hdecomp : transformedTruncatedResidual V L d P (fun R ↦ Z R * U R) =ᶠ[atTop]
      fun R ↦
        (((R : ℂ) ^ 3)⁻¹ • (D₁ * Z₁ - Z₁ * D₁) - (2 / (R : ℂ) ^ 3) • Z₁ -
          (2 / (R : ℂ) ^ 4) • (A * Z₁) +
          ((2 * sgn * (P : ℂ)) / (R : ℂ) ^ 3) • (A * Z₁)) * U R +
        (((2 / (R : ℂ) ^ 2) • (Z₁ + A * Z₀)) + (2 / (R : ℂ) ^ 3) • (A * Z₁)) * E R := by
    refine (eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_
    dsimp only
    have hZ_cd : ContDiffAt ℝ 2 Z R := contDiffAt_const.add (contDiffAt_inv_smul_const Z₁ hR.ne')
    have hZ' : deriv Z R = -(((R : ℂ) ^ 2)⁻¹) • Z₁ :=
      (hasDerivAt_const_add_inv_smul Z₀ Z₁ hR.ne').deriv
    have hZ'' : deriv (deriv Z) R = (2 / (R : ℂ) ^ 3) • Z₁ := by
      have hev : deriv Z =ᶠ[𝓝 R] fun r : ℝ ↦ -(((r : ℂ) ^ 2)⁻¹) • Z₁ := by
        filter_upwards [isOpen_ne.mem_nhds hR.ne'] with r hr
        exact (hasDerivAt_const_add_inv_smul Z₀ Z₁ hr).deriv
      have hd_eq : deriv (deriv Z) R = deriv (fun r : ℝ ↦ -(((r : ℂ) ^ 2)⁻¹) • Z₁) R :=
        hev.deriv_eq
      rw [hd_eq]
      exact (hasDerivAt_neg_inv_sq_smul_const Z₁ hR.ne').deriv
    have hprod := transformedTruncatedResidual_product_at V L d P Z U hZ_cd (hU_cd hR) (hU_ode hR)
    change transformedTruncatedResidual V L d P (fun r ↦ Z r * U r) R =
      ((R : ℂ)⁻¹ • (D₀ * Z R - Z R * D₀) + (((R : ℂ) ^ 2)⁻¹) • (D₁ * Z R - Z R * D₁) -
        deriv (deriv Z) R + ((2 / (R : ℂ) ^ 2) • A) * deriv Z R) * U R +
      (-(2 : ℂ) • deriv Z R + ((2 / (R : ℂ) ^ 2) • A) * Z R) * deriv U R at hprod
    rw [hprod, hZ', hZ'']
    have hU' : deriv U R = (sgn * (P : ℂ)) • U R + E R := by simp [E]
    rw [hU']
    have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have hcoeff_U :
        (R : ℂ)⁻¹ • (D₀ * Z R - Z R * D₀) + (((R : ℂ) ^ 2)⁻¹) • (D₁ * Z R - Z R * D₁) -
          (2 / (R : ℂ) ^ 3) • Z₁ +
          ((2 / (R : ℂ) ^ 2) • A) * (-(((R : ℂ) ^ 2)⁻¹) • Z₁) +
          (sgn * (P : ℂ)) • (-(2 : ℂ) • (-(((R : ℂ) ^ 2)⁻¹) • Z₁) +
            ((2 / (R : ℂ) ^ 2) • A) * Z R) =
        (((R : ℂ) ^ 3)⁻¹) • (D₁ * Z₁ - Z₁ * D₁) - (2 / (R : ℂ) ^ 3) • Z₁ -
          (2 / (R : ℂ) ^ 4) • (A * Z₁) +
          ((2 * sgn * (P : ℂ)) / (R : ℂ) ^ 3) • (A * Z₁) := by
      have hZ_D0 : D₀ * Z R - Z R * D₀ =
          (D₀ * Z₀ - Z₀ * D₀) + (R : ℂ)⁻¹ • (D₀ * Z₁ - Z₁ * D₀) := by
        dsimp only [Z]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
        abel
      have hZ_D1 : D₁ * Z R - Z R * D₁ =
          (D₁ * Z₀ - Z₀ * D₁) + (R : ℂ)⁻¹ • (D₁ * Z₁ - Z₁ * D₁) := by
        dsimp only [Z]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
        abel
      have hZ_A : A * Z R = A * Z₀ + (R : ℂ)⁻¹ • (A * Z₁) := by
        dsimp only [Z]
        simp only [Matrix.mul_add, Matrix.mul_smul]
      rw [Matrix.smul_mul ((2 / (R : ℂ) ^ 2)) A (Z R), hZ_D0, hZ_D1, hZ_A]
      ext i j
      have h0_ij : (D₀ * Z₀) i j - (Z₀ * D₀) i j = 0 := by
        simpa only [Matrix.sub_apply, Matrix.zero_apply] using congrFun (congrFun hT0 i) j
      have h1_ij : ((D₀ * Z₁) i j - (Z₁ * D₀) i j) + ((D₁ * Z₀) i j - (Z₀ * D₁) i j) +
          (2 * sgn * (P : ℂ)) * Z₁ i j + (2 * sgn * (P : ℂ)) * (A * Z₀) i j = 0 := by
        simpa only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
          smul_eq_mul] using congrFun (congrFun hT1_sum i) j
      simp only [Matrix.smul_mul, Matrix.mul_smul,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp [hRc]
      linear_combination (R : ℂ) ^ 3 * h0_ij + (R : ℂ) ^ 2 * h1_ij
    have hcoeff_E :
        -(2 : ℂ) • (-(((R : ℂ) ^ 2)⁻¹) • Z₁) + ((2 / (R : ℂ) ^ 2) • A) * Z R =
        (2 / (R : ℂ) ^ 2) • (Z₁ + A * Z₀) + (2 / (R : ℂ) ^ 3) • (A * Z₁) := by
      have hZ_A : A * Z R = A * Z₀ + (R : ℂ)⁻¹ • (A * Z₁) := by
        dsimp only [Z]
        simp only [Matrix.mul_add, Matrix.mul_smul]
      rw [Matrix.smul_mul ((2 / (R : ℂ) ^ 2)) A (Z R), hZ_A]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp [hRc]
      ring
    calc ((R : ℂ)⁻¹ • (D₀ * Z R - Z R * D₀) + (((R : ℂ) ^ 2)⁻¹) • (D₁ * Z R - Z R * D₁) -
            (2 / (R : ℂ) ^ 3) • Z₁ + ((2 / (R : ℂ) ^ 2) • A) * (-(((R : ℂ) ^ 2)⁻¹) • Z₁)) * U R +
          (-(2 : ℂ) • (-(((R : ℂ) ^ 2)⁻¹) • Z₁) + ((2 / (R : ℂ) ^ 2) • A) * Z R) *
            ((sgn * (P : ℂ)) • U R + E R)
        = ((R : ℂ)⁻¹ • (D₀ * Z R - Z R * D₀) + (((R : ℂ) ^ 2)⁻¹) • (D₁ * Z R - Z R * D₁) -
            (2 / (R : ℂ) ^ 3) • Z₁ + ((2 / (R : ℂ) ^ 2) • A) * (-(((R : ℂ) ^ 2)⁻¹) • Z₁) +
            (sgn * (P : ℂ)) • (-(2 : ℂ) • (-(((R : ℂ) ^ 2)⁻¹) • Z₁) +
              ((2 / (R : ℂ) ^ 2) • A) * Z R)) * U R +
          (-(2 : ℂ) • (-(((R : ℂ) ^ 2)⁻¹) • Z₁) + ((2 / (R : ℂ) ^ 2) • A) * Z R) * E R := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
            abel
      _ = (((R : ℂ) ^ 3)⁻¹ • (D₁ * Z₁ - Z₁ * D₁) - (2 / (R : ℂ) ^ 3) • Z₁ -
            (2 / (R : ℂ) ^ 4) • (A * Z₁) +
            ((2 * sgn * (P : ℂ)) / (R : ℂ) ^ 3) • (A * Z₁)) * U R +
          (((2 / (R : ℂ) ^ 2) • (Z₁ + A * Z₀)) + (2 / (R : ℂ) ^ 3) • (A * Z₁)) * E R := by
            rw [hcoeff_U, hcoeff_E]
  refine IsBigO.congr' ?_ hdecomp.symm EventuallyEq.rfl
  have h_inv3 : ∀ M : Matrix ι ι ℂ,
      (fun R : ℝ ↦ (((R : ℂ) ^ 3)⁻¹) • M) =O[atTop] (fun R : ℝ ↦ R ^ (-3 : ℝ)) := fun M ↦ by
    refine isBigO_iff.mpr ⟨‖M‖, (eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_⟩
    rw [norm_smul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hR.le _), Real.rpow_neg hR.le,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_comm]
  have h_div3 : ∀ (c : ℂ) (M : Matrix ι ι ℂ),
      (fun R : ℝ ↦ (c / (R : ℂ) ^ 3) • M) =O[atTop] (fun R : ℝ ↦ R ^ (-3 : ℝ)) := fun c M ↦ by
    refine isBigO_iff.mpr ⟨‖c‖ * ‖M‖, (eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_⟩
    rw [norm_smul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hR.le _), Real.rpow_neg hR.le,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_mul_inv]
    ring_nf; exact le_rfl
  have h_div4 : ∀ (c : ℂ) (M : Matrix ι ι ℂ),
      (fun R : ℝ ↦ (c / (R : ℂ) ^ 4) • M) =O[atTop] (fun R : ℝ ↦ R ^ (-3 : ℝ)) := fun c M ↦ by
    have h4 : (fun R : ℝ ↦ (c / (R : ℂ) ^ 4) • M) =O[atTop] (fun R : ℝ ↦ R ^ (-4 : ℝ)) := by
      refine isBigO_iff.mpr ⟨‖c‖ * ‖M‖, (eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_⟩
      rw [norm_smul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le,
        Real.norm_of_nonneg (Real.rpow_nonneg hR.le _), Real.rpow_neg hR.le,
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_mul_inv]
      ring_nf; exact le_rfl
    exact h4.trans (rpow_neg_le_rpow_neg (by norm_num : (-4 : ℝ) ≤ -3))
  have h_div2 : ∀ (c : ℂ) (M : Matrix ι ι ℂ),
      (fun R : ℝ ↦ (c / (R : ℂ) ^ 2) • M) =O[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) := fun c M ↦ by
    refine isBigO_iff.mpr ⟨‖c‖ * ‖M‖, (eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_⟩
    rw [norm_smul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hR.le _), Real.rpow_neg hR.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_mul_inv]
    ring_nf; exact le_rfl
  have hA_coeff : (fun R : ℝ ↦ (((R : ℂ) ^ 3)⁻¹) • (D₁ * Z₁ - Z₁ * D₁) -
        (2 / (R : ℂ) ^ 3) • Z₁ - (2 / (R : ℂ) ^ 4) • (A * Z₁) +
        ((2 * sgn * (P : ℂ)) / (R : ℂ) ^ 3) • (A * Z₁))
      =O[atTop] (fun R : ℝ ↦ R ^ (-3 : ℝ)) :=
    (((h_inv3 _).sub (h_div3 _ _)).sub (h_div4 _ _)).add (h_div3 _ _)
  have hB_coeff : (fun R : ℝ ↦ (2 / (R : ℂ) ^ 2) • (Z₁ + A * Z₀) +
        (2 / (R : ℂ) ^ 3) • (A * Z₁))
      =O[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) :=
    (h_div2 _ _).add ((h_div3 _ _).trans (rpow_neg_le_rpow_neg (by norm_num : (-3 : ℝ) ≤ -2)))
  have hE_rpow : E =O[atTop] (fun R : ℝ ↦ R ^ (-1 : ℝ)) :=
    hU_err.congr' EventuallyEq.rfl inv_eq_rpow_neg_one_eventually
  have ht1 : (fun R : ℝ ↦ ((((R : ℂ) ^ 3)⁻¹) • (D₁ * Z₁ - Z₁ * D₁) -
        (2 / (R : ℂ) ^ 3) • Z₁ - (2 / (R : ℂ) ^ 4) • (A * Z₁) +
        ((2 * sgn * (P : ℂ)) / (R : ℂ) ^ 3) • (A * Z₁)) * U R)
      =O[atTop] (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
    simpa only [mul_one] using hA_coeff.mul hU_O1
  have ht2 : (fun R : ℝ ↦ ((2 / (R : ℂ) ^ 2) • (Z₁ + A * Z₀) +
        (2 / (R : ℂ) ^ 3) • (A * Z₁)) * E R)
      =O[atTop] (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
    refine (hB_coeff.mul hE_rpow).congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    change R ^ (-2 : ℝ) * R ^ (-1 : ℝ) = R ^ (-3 : ℝ)
    rw [← Real.rpow_add hR]; norm_num
  exact ht1.add ht2

/-- The outgoing coupled Stage-2 wave matrix $\hat{\mathbb{U}}^+(R, P)$ solves the truncated
adiabatic-frame ODE (`Eq. F-hat-eq-02`) to $O(R^{-3})$. -/
theorem coupledCoulombWavePlus_transformedTruncatedResidual_isBigO
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (V L : Matrix ι ι ℂ) (d : ι → ℝ) {P : ℝ} (z0 : ι → ℂ)
    (hd1 : ∀ K, 0 ≤ firstOrderEigenvalue V L K) (hP : 0 < P) :
    transformedTruncatedResidual V L d P
        (coupledCoulombWavePlus deg (adiabaticConnection V L d) d
          (firstOrderEigenvalue V L) P z0)
      =O[atTop] (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
  have h := coupledCoulombWave_transformedTruncatedResidual_isBigO_aux (Or.inl rfl) V L d hP z0
    (diagCoulombWavePlus deg d (firstOrderEigenvalue V L) P)
    (fun hR ↦ diagCoulombWavePlus_contDiffAt deg d (firstOrderEigenvalue V L) hd1 hP hR)
    (fun hR ↦ by
      rw [firstOrderDiagMatrix_def]
      exact diagCoulombWavePlus_diagonal_ode deg d (firstOrderEigenvalue V L) hd1 hP hR)
    (diagCoulombWavePlus_isBigO_one deg d (firstOrderEigenvalue V L) hd1 hP)
    (deriv_diagCoulombWavePlus_sub_smul_isBigO deg d (firstOrderEigenvalue V L) hd1 hP)
  refine h.congr_left fun R ↦ ?_
  have hfn : coupledCoulombWavePlus deg (adiabaticConnection V L d) d
      (firstOrderEigenvalue V L) P z0 =
      fun r : ℝ ↦ (Matrix.diagonal z0 +
        (r : ℂ)⁻¹ • firstOrderAmplitude Complex.I (adiabaticConnection V L d) d P z0) *
        diagCoulombWavePlus deg d (firstOrderEigenvalue V L) P r := by
    ext r K N
    simp [coupledCoulombWavePlus_def, coupledAmplitudePlus_def, firstOrderAmplitudePlus_def]
  rw [hfn]

/-- The incoming coupled Stage-2 wave matrix $\hat{\mathbb{U}}^-(R, P)$ solves the truncated
adiabatic-frame ODE (`Eq. F-hat-eq-02`) to $O(R^{-3})$. -/
theorem coupledCoulombWaveMinus_transformedTruncatedResidual_isBigO
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (V L : Matrix ι ι ℂ) (d : ι → ℝ) {P : ℝ} (z0 : ι → ℂ)
    (hd1 : ∀ K, 0 ≤ firstOrderEigenvalue V L K) (hP : 0 < P) :
    transformedTruncatedResidual V L d P
        (coupledCoulombWaveMinus deg (adiabaticConnection V L d) d
          (firstOrderEigenvalue V L) P z0)
      =O[atTop] (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
  have h := coupledCoulombWave_transformedTruncatedResidual_isBigO_aux (Or.inr rfl) V L d hP z0
    (diagCoulombWaveMinus deg d (firstOrderEigenvalue V L) P)
    (fun hR ↦ diagCoulombWaveMinus_contDiffAt deg d (firstOrderEigenvalue V L) hd1 hP hR)
    (fun hR ↦ by
      rw [firstOrderDiagMatrix_def]
      exact diagCoulombWaveMinus_diagonal_ode deg d (firstOrderEigenvalue V L) hd1 hP hR)
    (diagCoulombWaveMinus_isBigO_one deg d (firstOrderEigenvalue V L) hd1 hP)
    (deriv_diagCoulombWaveMinus_sub_smul_isBigO deg d (firstOrderEigenvalue V L) hd1 hP)
  refine h.congr_left fun R ↦ ?_
  have hfn : coupledCoulombWaveMinus deg (adiabaticConnection V L d) d
      (firstOrderEigenvalue V L) P z0 =
      fun r : ℝ ↦ (Matrix.diagonal z0 +
        (r : ℂ)⁻¹ • firstOrderAmplitude (-Complex.I) (adiabaticConnection V L d) d P z0) *
        diagCoulombWaveMinus deg d (firstOrderEigenvalue V L) P r := by
    ext r K N
    simp [coupledCoulombWaveMinus_def, coupledAmplitudeMinus_def, firstOrderAmplitudeMinus_def]
  rw [hfn]

end TruncatedResidual

/-! ### 2. Phase matching, full scattering residual, Stage-1 equivalence, and zero-charge limit -/

section ScatteringAsymptotics

private lemma abs_log_one_add_le_two_mul_abs {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x)| ≤ 2 * |x| := by
  have hpos : 0 < 1 + x := by linarith [(abs_le.mp hx).1]
  have hhalf : (1 / 2 : ℝ) ≤ 1 + x := by linarith [(abs_le.mp hx).1]
  rw [abs_le]
  constructor
  · have h1 : Real.log ((1 + x)⁻¹) ≤ (1 + x)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h1
    have h2 : (1 + x)⁻¹ - 1 ≤ 2 * |x| := by
      have heq : (1 + x)⁻¹ - 1 = (-x) / (1 + x) := by field_simp [hpos.ne']; ring
      rw [heq]
      have hnum : -x ≤ |x| := neg_le_abs x
      calc (-x) / (1 + x) ≤ |x| / (1 + x) := div_le_div_of_nonneg_right hnum hpos.le
        _ ≤ |x| / (1 / 2) := div_le_div_of_nonneg_left (abs_nonneg x) (by norm_num) hhalf
        _ = 2 * |x| := by ring
    linarith
  · have h1 : Real.log (1 + x) ≤ (1 + x) - 1 := Real.log_le_sub_one_of_pos hpos
    linarith [le_abs_self x, abs_nonneg x]

private lemma norm_cexp_I_mul_sub_cexp_I_mul_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have hfac : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
      Complex.exp (Complex.I * (b : ℂ)) *
        (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    have harg : Complex.I * (a : ℂ) = Complex.I * (b : ℂ) + Complex.I * ((a - b : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg]
  rw [hfac, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  set θ : ℝ := a - b
  have hsq : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I]
    have hre : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1).re =
        Real.cos θ - 1 := by
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.one_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
        mul_zero, mul_one, sub_zero, add_zero]
    have him : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1).im =
        Real.sin θ := by
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.one_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
        mul_zero, mul_one, add_zero, sub_zero, zero_add]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h2
      have hpyth := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have h2 := Real.sin_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h2
      exact h2
    have hpyth := Real.sin_sq_add_cos_sq (θ / 2)
    rw [hcos, hsin]
    linear_combination 4 * Real.sin (θ / 2) ^ 2 * hpyth
  have hnorm : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ = 2 * |Real.sin (θ / 2)| := by
    have hnn1 : 0 ≤ ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ := norm_nonneg _
    have hnn2 : 0 ≤ 2 * |Real.sin (θ / 2)| := by positivity
    have hsq2 : (2 * |Real.sin (θ / 2)|) ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
      rw [mul_pow, sq_abs]; ring
    nlinarith [sq_nonneg (‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ - 2 * |Real.sin (θ / 2)|)]
  rw [hnorm]
  calc 2 * |Real.sin (θ / 2)| ≤ 2 * |θ / 2| :=
        mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = |θ| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring

private lemma shifted_coulombWavePlus_asymptotic (η θ : ℝ) {P : ℝ} (hP : 0 < P) :
    (fun R : ℝ ↦ Complex.coulombWavePlus 0 η (P * R - θ) -
      Complex.exp (Complex.I * ((P * R : ℂ) -
        (η : ℂ) * (Real.log (2 * P * R) : ℂ) - (θ : ℂ))))
      =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
  have htend : Tendsto (fun R : ℝ ↦ P * R - θ) atTop atTop :=
    (Filter.Tendsto.const_mul_atTop hP tendsto_id).atTop_add tendsto_const_nhds
  have h1 : (fun R : ℝ ↦ Complex.coulombWavePlus 0 η (P * R - θ) -
      Complex.exp (Complex.I * (((P * R - θ : ℝ) : ℂ) -
        (η : ℂ) * (Real.log (2 * (P * R - θ)) : ℂ) - (0 : ℂ) * Real.pi / 2)))
      =O[atTop] (fun R : ℝ ↦ (P * R - θ)⁻¹) :=
    (Complex.coulombWavePlus_asymptotic le_rfl η).comp_tendsto htend
  have hinv_comp : (fun R : ℝ ↦ (P * R - θ)⁻¹) =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
    refine isBigO_iff.mpr ⟨2 / P, (eventually_ge_atTop (max 1 (2 * |θ| / P + 1))).mono
      fun R hR ↦ ?_⟩
    have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
    have hRpos : 0 < R := by linarith
    have hR2 : 2 * |θ| / P + 1 ≤ R := (le_max_right _ _).trans hR
    have hPR : P * R / 2 ≤ P * R - θ := by
      have hθ : |θ| ≤ P * R / 2 := by
        have hmul : P * (2 * |θ| / P + 1) ≤ P * R := mul_le_mul_of_nonneg_left hR2 hP.le
        have hEq : P * (2 * |θ| / P + 1) = 2 * |θ| + P := by field_simp [hP.ne']
        linarith
      linarith [le_abs_self θ]
    have hpos_sub : 0 < P * R - θ := by linarith [mul_pos hP hRpos]
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos_sub.le),
      Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le)]
    calc (P * R - θ)⁻¹ ≤ (P * R / 2)⁻¹ := inv_anti₀ (by positivity) hPR
      _ = (2 / P) * R⁻¹ := by field_simp [hP.ne', hRpos.ne']
  have h1' := h1.trans hinv_comp
  have h2 : (fun R : ℝ ↦
      Complex.exp (Complex.I * (((P * R - θ : ℝ) : ℂ) -
        (η : ℂ) * (Real.log (2 * (P * R - θ)) : ℂ) - (0 : ℂ) * Real.pi / 2)) -
      Complex.exp (Complex.I * ((P * R : ℂ) -
        (η : ℂ) * (Real.log (2 * P * R) : ℂ) - (θ : ℂ))))
      =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
    refine isBigO_iff.mpr ⟨2 * |η| * |θ| / P,
      (eventually_ge_atTop (max 1 (2 * |θ| / P + 1))).mono fun R hR ↦ ?_⟩
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hR)
    have hR2 : 2 * |θ| / P + 1 ≤ R := (le_max_right _ _).trans hR
    have hx_le : |-θ / (P * R)| ≤ 1 / 2 := by
      rw [abs_div, abs_neg, abs_of_pos (mul_pos hP hRpos)]
      have hmul : P * (2 * |θ| / P + 1) ≤ P * R := mul_le_mul_of_nonneg_left hR2 hP.le
      have hEq : P * (2 * |θ| / P + 1) = 2 * |θ| + P := by field_simp [hP.ne']
      rw [div_le_iff₀ (mul_pos hP hRpos)]
      linarith
    have hsub_eq : 2 * (P * R - θ) = (2 * P * R) * (1 + (-θ / (P * R))) := by
      field_simp [hP.ne', hRpos.ne']; ring
    have h1x_pos : 0 < 1 + (-θ / (P * R)) := by linarith [(abs_le.mp hx_le).1]
    have hlog : Real.log (2 * (P * R - θ)) - Real.log (2 * P * R) =
        Real.log (1 + (-θ / (P * R))) := by
      rw [hsub_eq, Real.log_mul (by positivity) h1x_pos.ne']
      ring
    have he1 : Complex.I * (((P * R - θ : ℝ) : ℂ) -
        (η : ℂ) * (Real.log (2 * (P * R - θ)) : ℂ) - (0 : ℂ) * Real.pi / 2) =
        Complex.I * ((P * R - θ - η * Real.log (2 * (P * R - θ)) : ℝ) : ℂ) := by
      push_cast; ring
    have he2 : Complex.I * ((P * R : ℂ) -
        (η : ℂ) * (Real.log (2 * P * R) : ℂ) - (θ : ℂ)) =
        Complex.I * ((P * R - θ - η * Real.log (2 * P * R) : ℝ) : ℂ) := by
      push_cast; ring
    rw [he1, he2, Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le)]
    calc ‖Complex.exp (Complex.I * ((P * R - θ - η * Real.log (2 * (P * R - θ)) : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((P * R - θ - η * Real.log (2 * P * R) : ℝ) : ℂ))‖
        ≤ |(P * R - θ - η * Real.log (2 * (P * R - θ))) -
            (P * R - θ - η * Real.log (2 * P * R))| :=
          norm_cexp_I_mul_sub_cexp_I_mul_le _ _
      _ = |η| * |Real.log (2 * (P * R - θ)) - Real.log (2 * P * R)| := by
          rw [show (P * R - θ - η * Real.log (2 * (P * R - θ))) -
              (P * R - θ - η * Real.log (2 * P * R)) =
              -(η * (Real.log (2 * (P * R - θ)) - Real.log (2 * P * R))) by ring,
            abs_neg, abs_mul]
      _ = |η| * |Real.log (1 + (-θ / (P * R)))| := by rw [hlog]
      _ ≤ |η| * (2 * |-θ / (P * R)|) :=
          mul_le_mul_of_nonneg_left (abs_log_one_add_le_two_mul_abs hx_le) (abs_nonneg η)
      _ = (2 * |η| * |θ| / P) * R⁻¹ := by
          rw [abs_div, abs_neg, abs_of_pos (mul_pos hP hRpos)]
          field_simp [hP.ne', hRpos.ne']
  exact (h1'.add h2).congr_left fun R ↦ by ring

private lemma shifted_coulombWaveMinus_asymptotic (η θ : ℝ) {P : ℝ} (hP : 0 < P) :
    (fun R : ℝ ↦ Complex.coulombWaveMinus 0 η (P * R - θ) -
      Complex.exp (-Complex.I * ((P * R : ℂ) -
        (η : ℂ) * (Real.log (2 * P * R) : ℂ) - (θ : ℂ))))
      =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
  have hplus := shifted_coulombWavePlus_asymptotic η θ hP
  obtain ⟨C, hC⟩ := isBigO_iff.mp hplus
  refine isBigO_iff.mpr ⟨C, ((eventually_gt_atTop (max 0 (θ / P))).and hC).mono
    fun R ⟨hR, hbound⟩ ↦ ?_⟩
  have hPR : 0 < P * R - θ := by
    have h1 : θ / P < R := lt_of_le_of_lt (le_max_right _ _) hR
    have h2 : θ < P * R := (div_lt_iff₀' hP).mp h1
    linarith
  have hstar_wave : Complex.coulombWaveMinus 0 η (P * R - θ) =
      star (Complex.coulombWavePlus 0 η (P * R - θ)) :=
    Complex.coulombWaveMinus_eq_star_coulombWavePlus 0 η hPR
  have hstar_exp : Complex.exp (-Complex.I * ((P * R : ℂ) -
      (η : ℂ) * (Real.log (2 * P * R) : ℂ) - (θ : ℂ))) =
      star (Complex.exp (Complex.I * ((P * R : ℂ) -
        (η : ℂ) * (Real.log (2 * P * R) : ℂ) - (θ : ℂ)))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [map_mul, map_sub]
  rw [hstar_wave, hstar_exp, ← star_sub, norm_star]
  exact hbound

/-- Phase-matched asymptotic equivalence (`Eq. hat U-hatU-0`) for the outgoing coupled wave:
$\hat{\mathbb{U}}^+(R, P) - \hat{\mathbb{U}}_0^+(R, P) = O(R^{-1})$ when
$z^{(0)+}_K = e^{i (L_K - \ell_{k(K)}) \pi / 2}$. -/
theorem coupledCoulombWavePlus_equiv_stage1Shifted {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (A : Matrix ι ι ℂ) (d d1 : ι → ℝ) {P : ℝ}
    (hd1 : ∀ K, 0 ≤ d1 K) (hP : 0 < P) :
    (fun R : ℝ ↦
      coupledCoulombWavePlus deg A d d1 P (phaseMatchedZ0Plus deg d1) R -
        stage1ShiftedWavePlus deg d P R)
      =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
  set z0 := phaseMatchedZ0Plus deg d1
  have hdecomp : ∀ R : ℝ,
      coupledCoulombWavePlus deg A d d1 P z0 R - stage1ShiftedWavePlus deg d P R =
      (Matrix.diagonal z0 * diagCoulombWavePlus deg d d1 P R - stage1ShiftedWavePlus deg d P R) +
        ((R : ℂ)⁻¹ • firstOrderAmplitudePlus A d P z0) * diagCoulombWavePlus deg d d1 P R := by
    intro R
    rw [coupledCoulombWavePlus_def, coupledAmplitudePlus_def, Matrix.add_mul]
    abel
  have ht2 : (fun R : ℝ ↦ ((R : ℂ)⁻¹ • firstOrderAmplitudePlus A d P z0) *
      diagCoulombWavePlus deg d d1 P R) =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
    simpa only [mul_one] using (inv_smul_const_isBigO_inv (firstOrderAmplitudePlus A d P z0)).mul
      (diagCoulombWavePlus_isBigO_one deg d d1 hd1 hP)
  have ht1 : (fun R : ℝ ↦ Matrix.diagonal z0 * diagCoulombWavePlus deg d d1 P R -
      stage1ShiftedWavePlus deg d P R) =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
    rw [matrix_isBigO_iff_entry]
    intro K N
    by_cases hKN : K = N
    · subst hKN
      have hU := (diagCoulombWavePlus_asymptotic deg d d1 K (hd1 K) hP).const_mul_left (z0 K)
      have hU0 := (shifted_coulombWavePlus_asymptotic (sommerfeldParam (d K) P)
        (hyperEll (deg K) * Real.pi / 2) hP).const_mul_left (partialWavePrefactor (deg K))
      refine (hU.sub hU0).congr_left fun R ↦ ?_
      simp only [Matrix.sub_apply, Matrix.diagonal_mul, stage1ShiftedWavePlus_def,
        Matrix.diagonal_apply_eq]
      have hphase : z0 K * Complex.exp (Complex.I * ((P * R : ℂ) -
            (sommerfeldParam (d K) P : ℂ) * (Real.log (2 * P * R) : ℂ) -
            (effectiveOrbitalL (d1 K) : ℂ) * Real.pi / 2)) =
          Complex.exp (Complex.I * ((P * R : ℂ) -
            (sommerfeldParam (d K) P : ℂ) * (Real.log (2 * P * R) : ℂ) -
            ((hyperEll (deg K) * Real.pi / 2 : ℝ) : ℂ))) := by
        dsimp only [z0]
        rw [phaseMatchedZ0Plus_def, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      linear_combination -partialWavePrefactor (deg K) * hphase
    · have hzero : (fun R ↦ (Matrix.diagonal z0 * diagCoulombWavePlus deg d d1 P R -
          stage1ShiftedWavePlus deg d P R) K N) = fun _ ↦ (0 : ℂ) := by
        ext R
        simp [Matrix.sub_apply, diagCoulombWavePlus_def, stage1ShiftedWavePlus_def, hKN]
      rw [hzero]
      exact isBigO_zero _ _
  exact (ht1.add ht2).congr_left fun R ↦ (hdecomp R).symm

/-- Phase-matched asymptotic equivalence (`Eq. hat U-hatU-0`) for the incoming coupled wave:
$\hat{\mathbb{U}}^-(R, P) - \hat{\mathbb{U}}_0^-(R, P) = O(R^{-1})$ when
$z^{(0)-}_K = e^{-i (L_K - \ell_{k(K)}) \pi / 2}$. -/
theorem coupledCoulombWaveMinus_equiv_stage1Shifted {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (A : Matrix ι ι ℂ) (d d1 : ι → ℝ) {P : ℝ}
    (hd1 : ∀ K, 0 ≤ d1 K) (hP : 0 < P) :
    (fun R : ℝ ↦
      coupledCoulombWaveMinus deg A d d1 P (phaseMatchedZ0Minus deg d1) R -
        stage1ShiftedWaveMinus deg d P R)
      =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
  set z0 := phaseMatchedZ0Minus deg d1
  have hdecomp : ∀ R : ℝ,
      coupledCoulombWaveMinus deg A d d1 P z0 R - stage1ShiftedWaveMinus deg d P R =
      (Matrix.diagonal z0 * diagCoulombWaveMinus deg d d1 P R - stage1ShiftedWaveMinus deg d P R) +
        ((R : ℂ)⁻¹ • firstOrderAmplitudeMinus A d P z0) * diagCoulombWaveMinus deg d d1 P R := by
    intro R
    rw [coupledCoulombWaveMinus_def, coupledAmplitudeMinus_def, Matrix.add_mul]
    abel
  have ht2 : (fun R : ℝ ↦ ((R : ℂ)⁻¹ • firstOrderAmplitudeMinus A d P z0) *
      diagCoulombWaveMinus deg d d1 P R) =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
    simpa only [mul_one] using (inv_smul_const_isBigO_inv (firstOrderAmplitudeMinus A d P z0)).mul
      (diagCoulombWaveMinus_isBigO_one deg d d1 hd1 hP)
  have ht1 : (fun R : ℝ ↦ Matrix.diagonal z0 * diagCoulombWaveMinus deg d d1 P R -
      stage1ShiftedWaveMinus deg d P R) =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
    rw [matrix_isBigO_iff_entry]
    intro K N
    by_cases hKN : K = N
    · subst hKN
      have hU := (diagCoulombWaveMinus_asymptotic deg d d1 K (hd1 K) hP).const_mul_left (z0 K)
      have hU0 := (shifted_coulombWaveMinus_asymptotic (sommerfeldParam (d K) P)
        (hyperEll (deg K) * Real.pi / 2) hP).const_mul_left (partialWavePrefactor (deg K))
      refine (hU.sub hU0).congr_left fun R ↦ ?_
      simp only [Matrix.sub_apply, Matrix.diagonal_mul, stage1ShiftedWaveMinus_def,
        Matrix.diagonal_apply_eq]
      have hphase : z0 K * Complex.exp (-Complex.I * ((P * R : ℂ) -
            (sommerfeldParam (d K) P : ℂ) * (Real.log (2 * P * R) : ℂ) -
            (effectiveOrbitalL (d1 K) : ℂ) * Real.pi / 2)) =
          Complex.exp (-Complex.I * ((P * R : ℂ) -
            (sommerfeldParam (d K) P : ℂ) * (Real.log (2 * P * R) : ℂ) -
            ((hyperEll (deg K) * Real.pi / 2 : ℝ) : ℂ))) := by
        dsimp only [z0]
        rw [phaseMatchedZ0Minus_def, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      linear_combination -partialWavePrefactor (deg K) * hphase
    · have hzero : (fun R ↦ (Matrix.diagonal z0 * diagCoulombWaveMinus deg d d1 P R -
          stage1ShiftedWaveMinus deg d P R) K N) = fun _ ↦ (0 : ℂ) := by
        ext R
        simp [Matrix.sub_apply, diagCoulombWaveMinus_def, stage1ShiftedWaveMinus_def, hKN]
      rw [hzero]
      exact isBigO_zero _ _
  exact (ht1.add ht2).congr_left fun R ↦ (hdecomp R).symm

/-- Leading-order asymptotic bound $\mathbb{W}(R) - \mathbb{V} = O(R^{-1})$ for any adiabatic
diagonalization. -/
theorem IsAdiabaticDiagonalization.sub_limit_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C L V : Matrix ι ι ℂ} {d : ι → ℝ} {W : ℝ → Matrix ι ι ℂ} {D : ℝ → ι → ℝ}
    (h : IsAdiabaticDiagonalization C L V d W D) :
    (fun R : ℝ ↦ W R - V) =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
  have h1 : (fun R : ℝ ↦ W R - (V + (R : ℂ)⁻¹ • firstOrderUnitary V L d)) =O[atTop]
      (fun R : ℝ ↦ R⁻¹) :=
    (h.unitary_expansion.trans (rpow_neg_le_rpow_neg (by norm_num : (-2 : ℝ) ≤ -1))).congr'
      EventuallyEq.rfl inv_eq_rpow_neg_one_eventually.symm
  have h2 := inv_smul_const_isBigO_inv (firstOrderUnitary V L d)
  exact (h1.add h2).congr_left fun R ↦ by abel

/-- The asymptotic limit matrix $\mathbb{V}$ of any `IsAdiabaticDiagonalization` is unitary. -/
theorem IsAdiabaticDiagonalization.limit_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C L V : Matrix ι ι ℂ} {d : ι → ℝ} {W : ℝ → Matrix ι ι ℂ} {D : ℝ → ι → ℝ}
    (h : IsAdiabaticDiagonalization C L V d W D) :
    V ∈ Matrix.unitaryGroup ι ℂ := by
  have hsub_zero : Tendsto (fun R : ℝ ↦ W R - V) atTop (𝓝 0) :=
    h.sub_limit_isBigO.trans_tendsto tendsto_inv_atTop_zero
  have hW_tend : Tendsto W atTop (𝓝 V) := by
    simpa only [sub_add_cancel, zero_add] using hsub_zero.add (tendsto_const_nhds (x := V))
  have hWh_tend : Tendsto (fun R : ℝ ↦ (W R)ᴴ) atTop (𝓝 Vᴴ) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    exact Complex.continuous_conj.continuousAt.tendsto.comp
      ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hW_tend j)) i)
  have hmul_tend : Tendsto (fun R : ℝ ↦ W R * (W R)ᴴ) atTop (𝓝 (V * Vᴴ)) :=
    hW_tend.mul hWh_tend
  have hmul_one : Tendsto (fun R : ℝ ↦ W R * (W R)ᴴ) atTop (𝓝 (1 : Matrix ι ι ℂ)) :=
    tendsto_const_nhds.congr' (h.eventually_unitary.mono fun R hU ↦
      (Matrix.mem_unitaryGroup_iff.mp hU).symm)
  exact Matrix.mem_unitaryGroup_iff.mpr (tendsto_nhds_unique hmul_tend hmul_one)

private lemma transformedTruncatedResidual_sub_mul_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V L : Matrix ι ι ℂ) (d : ι → ℝ) (P : ℝ)
    (U₁ U₂ : ℝ → Matrix ι ι ℂ) (S : Matrix ι ι ℂ) {R : ℝ}
    (hU₁ : ContDiffAt ℝ 2 U₁ R) (hU₂ : ContDiffAt ℝ 2 U₂ R) :
    transformedTruncatedResidual V L d P (fun r ↦ U₁ r - U₂ r * S) R =
      transformedTruncatedResidual V L d P U₁ R -
        transformedTruncatedResidual V L d P U₂ R * S := by
  have hd1 : ∀ r, ContDiffAt ℝ 2 U₁ r → ContDiffAt ℝ 2 U₂ r →
      deriv (fun t ↦ U₁ t - U₂ t * S) r = deriv U₁ r - deriv U₂ r * S := fun r hr1 hr2 ↦ by
    have h2 : HasDerivAt (fun t ↦ U₂ t * S) (deriv U₂ r * S) r :=
      hasDerivAt_matrix_mul_const S (hr2.differentiableAt (by norm_num)).hasDerivAt
    exact ((hr1.differentiableAt (by norm_num)).hasDerivAt.sub h2).deriv
  have h1_at := hd1 R hU₁ hU₂
  have h1_ev : deriv (fun t ↦ U₁ t - U₂ t * S) =ᶠ[𝓝 R] fun r ↦ deriv U₁ r - deriv U₂ r * S :=
    ((hU₁.eventually (by norm_num)).and (hU₂.eventually (by norm_num))).mono
      fun r ⟨hr1, hr2⟩ ↦ hd1 r hr1 hr2
  have h2_at : deriv (deriv (fun t ↦ U₁ t - U₂ t * S)) R =
      deriv (deriv U₁) R - deriv (deriv U₂) R * S := by
    have hd_eq : deriv (deriv (fun t ↦ U₁ t - U₂ t * S)) R =
        deriv (fun r ↦ deriv U₁ r - deriv U₂ r * S) R :=
      h1_ev.deriv_eq
    rw [hd_eq]
    have hU₁' : DifferentiableAt ℝ (deriv U₁) R :=
      (hU₁.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt (by norm_num)
    have hU₂' : DifferentiableAt ℝ (deriv U₂) R :=
      (hU₂.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt (by norm_num)
    have h2 : HasDerivAt (fun t ↦ deriv U₂ t * S) (deriv (deriv U₂) R * S) R :=
      hasDerivAt_matrix_mul_const S hU₂'.hasDerivAt
    exact (hU₁'.hasDerivAt.sub h2).deriv
  rw [transformedTruncatedResidual_def, transformedTruncatedResidual_def,
    transformedTruncatedResidual_def, h1_at, h2_at]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.neg_mul, Matrix.smul_mul,
    smul_sub, Matrix.mul_assoc]
  abel

/-- **Main Stage-2 coupled-channel Coulomb asymptotic theorem (repaired `Eq. F-as`)**:
along any `IsAdiabaticDiagonalization` of $\mathbb{C} + R^{-1}\mathbb{L}$ with $\mathbb{L} \ge 0$
and $P > 0$, the repaired full Coulomb scattering wave matrix `coulombScatteringAsymp` solves the
full coupled-channel radial Schrödinger system `coulombMatrixResidual` to $O(R^{-3})$. -/
theorem coulombScatteringAsymp_matrixResidual_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) {C L V : Matrix ι ι ℂ} {d : ι → ℝ} {W : ℝ → Matrix ι ι ℂ} {D : ℝ → ι → ℝ}
    (hadiab : IsAdiabaticDiagonalization C L V d W D) (hL : L.PosSemidef)
    (z0Minus z0Plus : ι → ℂ) (S_hat : Matrix ι ι ℂ) {P : ℝ} (hP : 0 < P) :
    coulombMatrixResidual C L P
        (coulombScatteringAsymp deg V W (adiabaticConnection V L d) d
          (firstOrderEigenvalue V L) z0Minus z0Plus S_hat P)
      =O[atTop] (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
  set d1 := firstOrderEigenvalue V L
  set A := adiabaticConnection V L d
  set U_minus := coupledCoulombWaveMinus deg A d d1 P z0Minus
  set U_plus := coupledCoulombWavePlus deg A d d1 P z0Plus
  set F_hat : ℝ → Matrix ι ι ℂ := fun R ↦ U_minus R - U_plus R * S_hat
  have hd1 : ∀ K, 0 ≤ d1 K := fun K ↦ firstOrderEigenvalue_nonneg V hL K
  have hV : V ∈ Matrix.unitaryGroup ι ℂ := hadiab.limit_mem_unitaryGroup
  have hVV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hF_eq : coulombScatteringAsymp deg V W A d d1 z0Minus z0Plus S_hat P =
      fun R ↦ W R * F_hat R * Vᴴ := by
    ext R K N
    have hmat : coulombScatteringAsymp deg V W A d d1 z0Minus z0Plus S_hat P R =
        W R * F_hat R * Vᴴ := by
      rw [coulombScatteringAsymp_def]
      dsimp only [F_hat, U_minus, U_plus]
      calc W R * coupledCoulombWaveMinus deg A d d1 P z0Minus R * Vᴴ -
              W R * coupledCoulombWavePlus deg A d d1 P z0Plus R * Vᴴ * (V * S_hat * Vᴴ)
          = W R * coupledCoulombWaveMinus deg A d d1 P z0Minus R * Vᴴ -
              W R * coupledCoulombWavePlus deg A d d1 P z0Plus R * (Vᴴ * V) * S_hat * Vᴴ := by
                simp only [Matrix.mul_assoc]
        _ = W R * (coupledCoulombWaveMinus deg A d d1 P z0Minus R -
              coupledCoulombWavePlus deg A d d1 P z0Plus R * S_hat) * Vᴴ := by
                rw [hVV, Matrix.mul_one]
                simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    exact congrFun (congrFun hmat K) N
  rw [hF_eq]
  have hF_cd : ∀ᶠ R : ℝ in atTop, ContDiffAt ℝ 2 F_hat R := by
    refine (eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_
    exact (coupledCoulombWaveMinus_contDiffAt deg A d d1 z0Minus hd1 hP hR).sub
      (contDiffAt_matrix_mul (coupledCoulombWavePlus_contDiffAt deg A d d1 z0Plus hd1 hP hR)
        contDiffAt_const)
  have hF_O1 : F_hat =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have h1 := coupledCoulombWaveMinus_isBigO_one deg A d d1 z0Minus hd1 hP
    have h2 : (fun R ↦ U_plus R * S_hat) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
      simpa only [mul_one] using (coupledCoulombWavePlus_isBigO_one deg A d d1 z0Plus hd1 hP).mul
        (isBigO_const_const S_hat one_ne_zero atTop)
    exact h1.sub h2
  have hF'_O1 : deriv F_hat =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have heq : deriv F_hat =ᶠ[atTop] fun R ↦ deriv U_minus R - deriv U_plus R * S_hat := by
      refine (eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_
      have h1 : HasDerivAt U_minus (deriv U_minus R) R :=
        ((coupledCoulombWaveMinus_contDiffAt deg A d d1 z0Minus hd1 hP hR).differentiableAt
          (by norm_num)).hasDerivAt
      have h2 : HasDerivAt U_plus (deriv U_plus R) R :=
        ((coupledCoulombWavePlus_contDiffAt deg A d d1 z0Plus hd1 hP hR).differentiableAt
          (by norm_num)).hasDerivAt
      have h2S : HasDerivAt (fun r ↦ U_plus r * S_hat) (deriv U_plus R * S_hat) R :=
        hasDerivAt_matrix_mul_const S_hat h2
      exact (h1.sub h2S).deriv
    refine IsBigO.congr' ?_ heq.symm EventuallyEq.rfl
    have h1 := deriv_coupledCoulombWaveMinus_isBigO_one deg A d d1 z0Minus hd1 hP
    have h2 : (fun R ↦ deriv U_plus R * S_hat) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
      simpa only [mul_one] using
        (deriv_coupledCoulombWavePlus_isBigO_one deg A d d1 z0Plus hd1 hP).mul
          (isBigO_const_const S_hat one_ne_zero atTop)
    exact h1.sub h2
  have htrunc_O3 : transformedTruncatedResidual V L d P F_hat =O[atTop]
      (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
    have heq : transformedTruncatedResidual V L d P F_hat =ᶠ[atTop]
        fun R ↦ transformedTruncatedResidual V L d P U_minus R -
          transformedTruncatedResidual V L d P U_plus R * S_hat := by
      refine (eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_
      exact transformedTruncatedResidual_sub_mul_right V L d P U_minus U_plus S_hat
        (coupledCoulombWaveMinus_contDiffAt deg A d d1 z0Minus hd1 hP hR)
        (coupledCoulombWavePlus_contDiffAt deg A d d1 z0Plus hd1 hP hR)
    refine IsBigO.congr' ?_ heq.symm EventuallyEq.rfl
    have h1 :=
      coupledCoulombWaveMinus_transformedTruncatedResidual_isBigO deg V L d z0Minus hd1 hP
    have h2 : (fun R ↦ transformedTruncatedResidual V L d P U_plus R * S_hat) =O[atTop]
        (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
      simpa only [mul_one] using
        (coupledCoulombWavePlus_transformedTruncatedResidual_isBigO deg V L d z0Plus hd1 hP).mul
          (isBigO_const_const S_hat one_ne_zero atTop)
    exact h1.sub h2
  have hexact_O3 : transformedExactResidual W D P F_hat =O[atTop]
      (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
    have hdiff := transformedExactResidual_sub_truncated_isBigO hadiab P F_hat hF_O1 hF'_O1
    exact (hdiff.add htrunc_O3).congr_left fun R ↦ sub_add_cancel _ _
  have htrans_eq : coulombMatrixResidual C L P (fun r ↦ W r * F_hat r * Vᴴ) =ᶠ[atTop]
      fun R ↦ W R * transformedExactResidual W D P F_hat R * Vᴴ :=
    coulombMatrixResidual_adiabatic_transform hadiab P F_hat hF_cd
  have hprod : (fun R ↦ W R * transformedExactResidual W D P F_hat R * Vᴴ) =O[atTop]
      (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
    have h1 : (fun R ↦ W R * transformedExactResidual W D P F_hat R) =O[atTop]
        (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
      simpa only [one_mul] using hadiab.isBigO_one.mul hexact_O3
    simpa only [mul_one] using h1.mul (isBigO_const_const Vᴴ one_ne_zero atTop)
  exact hprod.congr' htrans_eq.symm EventuallyEq.rfl

/-- Specialization of `coulombScatteringAsymp_matrixResidual_isBigO` to the physical centrifugal
matrix $\mathbb{L} = \mathrm{centrifugalMatrix}\;\mathrm{deg}$ (`Eq. F-as`). -/
theorem coulombScatteringAsymp_centrifugal_matrixResidual_isBigO
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) {C V : Matrix ι ι ℂ} {d : ι → ℝ} {W : ℝ → Matrix ι ι ℂ} {D : ℝ → ι → ℝ}
    (hadiab : IsAdiabaticDiagonalization C (centrifugalMatrix deg) V d W D)
    (z0Minus z0Plus : ι → ℂ) (S_hat : Matrix ι ι ℂ) {P : ℝ} (hP : 0 < P) :
    coulombMatrixResidual C (centrifugalMatrix deg) P
        (coulombScatteringAsymp deg V W (adiabaticConnection V (centrifugalMatrix deg) d) d
          (firstOrderEigenvalue V (centrifugalMatrix deg)) z0Minus z0Plus S_hat P)
      =O[atTop] (fun R : ℝ ↦ R ^ (-3 : ℝ)) :=
  coulombScatteringAsymp_matrixResidual_isBigO deg hadiab (centrifugalMatrix_posSemidef deg)
    z0Minus z0Plus S_hat hP

/-- Leading-order asymptotic equivalence (`Eq. as-as`) between the repaired Stage-2 Coulomb
scattering matrix $\mathbb{F}(R, P)$ and the Stage-1 scattering matrix $\mathbb{F}_0(R, P)$:
$\mathbb{F}(R, P) - \mathbb{F}_0(R, P) = O(R^{-1})$ under phase-matched amplitudes. -/
theorem coulombScatteringAsymp_equiv_stage1Shifted {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) {C L V : Matrix ι ι ℂ} {d : ι → ℝ} {W : ℝ → Matrix ι ι ℂ} {D : ℝ → ι → ℝ}
    (hadiab : IsAdiabaticDiagonalization C L V d W D) (hL : L.PosSemidef)
    (S_hat : Matrix ι ι ℂ) {P : ℝ} (hP : 0 < P) :
    (fun R : ℝ ↦
      coulombScatteringAsymp deg V W (adiabaticConnection V L d) d (firstOrderEigenvalue V L)
        (phaseMatchedZ0Minus deg (firstOrderEigenvalue V L))
        (phaseMatchedZ0Plus deg (firstOrderEigenvalue V L)) S_hat P R -
      stage1ShiftedScattering deg V d S_hat P R)
      =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
  set d1 := firstOrderEigenvalue V L
  set A := adiabaticConnection V L d
  set U_minus := coupledCoulombWaveMinus deg A d d1 P (phaseMatchedZ0Minus deg d1)
  set U_plus := coupledCoulombWavePlus deg A d d1 P (phaseMatchedZ0Plus deg d1)
  set U0_minus := stage1ShiftedWaveMinus deg d P
  set U0_plus := stage1ShiftedWavePlus deg d P
  set S_lab := V * S_hat * Vᴴ
  have hd1 : ∀ K, 0 ≤ d1 K := fun K ↦ firstOrderEigenvalue_nonneg V hL K
  have hW_sub := hadiab.sub_limit_isBigO
  have hminus : (fun R ↦ W R * U_minus R * Vᴴ - V * U0_minus R * Vᴴ) =O[atTop]
      (fun R : ℝ ↦ R⁻¹) := by
    have ht1 : (fun R ↦ (W R - V) * U_minus R * Vᴴ) =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
      have h1 : (fun R ↦ (W R - V) * U_minus R) =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
        simpa only [mul_one] using hW_sub.mul
          (coupledCoulombWaveMinus_isBigO_one deg A d d1 (phaseMatchedZ0Minus deg d1) hd1 hP)
      simpa only [mul_one] using h1.mul (isBigO_const_const Vᴴ one_ne_zero atTop)
    have ht2 : (fun R ↦ V * (U_minus R - U0_minus R) * Vᴴ) =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
      have h1 : (fun R ↦ V * (U_minus R - U0_minus R)) =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
        simpa only [one_mul] using (isBigO_const_const V one_ne_zero atTop).mul
          (coupledCoulombWaveMinus_equiv_stage1Shifted deg A d d1 hd1 hP)
      simpa only [mul_one] using h1.mul (isBigO_const_const Vᴴ one_ne_zero atTop)
    exact (ht1.add ht2).congr_left fun R ↦ by
      simp only [Matrix.sub_mul, Matrix.mul_sub]
      abel
  have hplus : (fun R ↦ W R * U_plus R * Vᴴ * S_lab - V * U0_plus R * Vᴴ * S_lab) =O[atTop]
      (fun R : ℝ ↦ R⁻¹) := by
    have hcore : (fun R ↦ W R * U_plus R * Vᴴ - V * U0_plus R * Vᴴ) =O[atTop]
        (fun R : ℝ ↦ R⁻¹) := by
      have ht1 : (fun R ↦ (W R - V) * U_plus R * Vᴴ) =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
        have h1 : (fun R ↦ (W R - V) * U_plus R) =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
          simpa only [mul_one] using hW_sub.mul
            (coupledCoulombWavePlus_isBigO_one deg A d d1 (phaseMatchedZ0Plus deg d1) hd1 hP)
        simpa only [mul_one] using h1.mul (isBigO_const_const Vᴴ one_ne_zero atTop)
      have ht2 : (fun R ↦ V * (U_plus R - U0_plus R) * Vᴴ) =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
        have h1 : (fun R ↦ V * (U_plus R - U0_plus R)) =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
          simpa only [one_mul] using (isBigO_const_const V one_ne_zero atTop).mul
            (coupledCoulombWavePlus_equiv_stage1Shifted deg A d d1 hd1 hP)
        simpa only [mul_one] using h1.mul (isBigO_const_const Vᴴ one_ne_zero atTop)
      exact (ht1.add ht2).congr_left fun R ↦ by
        simp only [Matrix.sub_mul, Matrix.mul_sub]
        abel
    simpa only [mul_one, Matrix.sub_mul] using
      hcore.mul (isBigO_const_const S_lab one_ne_zero atTop)
  exact (hminus.sub hplus).congr_left fun R ↦ by
    rw [coulombScatteringAsymp_def, stage1ShiftedScattering_def]
    dsimp only [U_minus, U_plus, U0_minus, U0_plus, S_lab]
    abel

/-- Leading-order asymptotic equivalence (`Eq. as-as`) for the literal two-sided
$\mathbb{W}^\dagger(R)$-conjugated expression `coulombScatteringTwoSided`:
$\mathbb{W}(R)[\hat{\mathbb{U}}^-(R, P) - \hat{\mathbb{U}}^+(R, P)\hat{\mathbb{S}}_c]
\mathbb{W}^\dagger(R) - \mathbb{F}_0(R, P) = O(R^{-1})$. -/
theorem coulombScatteringTwoSided_equiv_stage1Shifted {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) {C L V : Matrix ι ι ℂ} {d : ι → ℝ} {W : ℝ → Matrix ι ι ℂ} {D : ℝ → ι → ℝ}
    (hadiab : IsAdiabaticDiagonalization C L V d W D) (hL : L.PosSemidef)
    (S_hat : Matrix ι ι ℂ) {P : ℝ} (hP : 0 < P) :
    (fun R : ℝ ↦
      coulombScatteringTwoSided deg W (adiabaticConnection V L d) d (firstOrderEigenvalue V L)
        (phaseMatchedZ0Minus deg (firstOrderEigenvalue V L))
        (phaseMatchedZ0Plus deg (firstOrderEigenvalue V L)) S_hat P R -
      stage1ShiftedScattering deg V d S_hat P R)
      =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
  set d1 := firstOrderEigenvalue V L
  set A := adiabaticConnection V L d
  set U_minus := coupledCoulombWaveMinus deg A d d1 P (phaseMatchedZ0Minus deg d1)
  set U_plus := coupledCoulombWavePlus deg A d d1 P (phaseMatchedZ0Plus deg d1)
  have hd1 : ∀ K, 0 ≤ d1 K := fun K ↦ firstOrderEigenvalue_nonneg V hL K
  have hV : V ∈ Matrix.unitaryGroup ι ℂ := hadiab.limit_mem_unitaryGroup
  have hVV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hWh_sub : (fun R : ℝ ↦ (W R)ᴴ - Vᴴ) =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
    obtain ⟨c, hc⟩ := isBigO_iff.mp hadiab.sub_limit_isBigO
    refine isBigO_iff.mpr ⟨c, hc.mono fun R hR ↦ ?_⟩
    rw [← Matrix.conjTranspose_sub, Matrix.frobenius_norm_conjTranspose]
    exact hR
  have hdiff : (fun R : ℝ ↦
      coulombScatteringTwoSided deg W A d d1
        (phaseMatchedZ0Minus deg d1) (phaseMatchedZ0Plus deg d1) S_hat P R -
      coulombScatteringAsymp deg V W A d d1
        (phaseMatchedZ0Minus deg d1) (phaseMatchedZ0Plus deg d1) S_hat P R)
      =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
    have hev : (fun R : ℝ ↦
        coulombScatteringTwoSided deg W A d d1
          (phaseMatchedZ0Minus deg d1) (phaseMatchedZ0Plus deg d1) S_hat P R -
        coulombScatteringAsymp deg V W A d d1
          (phaseMatchedZ0Minus deg d1) (phaseMatchedZ0Plus deg d1) S_hat P R)
        =ᶠ[atTop] fun R ↦ W R * (U_minus R - U_plus R * S_hat) * ((W R)ᴴ - Vᴴ) := by
      refine hadiab.eventually_unitary.mono fun R hU ↦ ?_
      dsimp only
      have hWW : (W R)ᴴ * W R = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
      rw [coulombScatteringTwoSided_def, coulombScatteringAsymp_def]
      dsimp only [U_minus, U_plus]
      have h1 : W R * U_plus R * (W R)ᴴ * (W R * S_hat * (W R)ᴴ) =
          W R * (U_plus R * S_hat) * (W R)ᴴ := by
        calc W R * U_plus R * (W R)ᴴ * (W R * S_hat * (W R)ᴴ)
            = W R * U_plus R * ((W R)ᴴ * W R) * S_hat * (W R)ᴴ := by simp only [Matrix.mul_assoc]
          _ = W R * (U_plus R * S_hat) * (W R)ᴴ := by
              rw [hWW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      have h2 : W R * U_plus R * Vᴴ * (V * S_hat * Vᴴ) =
          W R * (U_plus R * S_hat) * Vᴴ := by
        calc W R * U_plus R * Vᴴ * (V * S_hat * Vᴴ)
            = W R * U_plus R * (Vᴴ * V) * S_hat * Vᴴ := by simp only [Matrix.mul_assoc]
          _ = W R * (U_plus R * S_hat) * Vᴴ := by
              rw [hVV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [h1, h2]
      simp only [Matrix.mul_sub, Matrix.sub_mul]
      abel
    refine IsBigO.congr' ?_ hev.symm EventuallyEq.rfl
    have hF_O1 : (fun R ↦ U_minus R - U_plus R * S_hat) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
      have h1 := coupledCoulombWaveMinus_isBigO_one deg A d d1 (phaseMatchedZ0Minus deg d1) hd1 hP
      have h2 : (fun R ↦ U_plus R * S_hat) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
        simpa only [mul_one] using
          (coupledCoulombWavePlus_isBigO_one deg A d d1 (phaseMatchedZ0Plus deg d1) hd1 hP).mul
            (isBigO_const_const S_hat one_ne_zero atTop)
      exact h1.sub h2
    have hWF :
        (fun R ↦ W R * (U_minus R - U_plus R * S_hat)) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
      simpa only [mul_one] using hadiab.isBigO_one.mul hF_O1
    simpa only [one_mul] using hWF.mul hWh_sub
  exact (hdiff.add (coulombScatteringAsymp_equiv_stage1Shifted deg hadiab hL S_hat hP)).congr_left
    fun R ↦ by abel

/-- In the zero-charge limit ($\mathbb{V} = \mathbb{I}$, $\mathbb{L} = \mathrm{centrifugalMatrix}$),
the first-order eigenvalue correction recovers $\ell_{k(K)}(\ell_{k(K)} + 1)$. -/
theorem firstOrderEigenvalue_one_centrifugal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (K : ι) :
    firstOrderEigenvalue (1 : Matrix ι ι ℂ) (centrifugalMatrix deg) K =
      hyperEll (deg K) * (hyperEll (deg K) + 1) := by
  rw [firstOrderEigenvalue_def, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
    centrifugalMatrix_apply_same, Complex.ofReal_re]

/-- For $\mathbb{V} = \mathbb{I}$, $\mathbb{L} = \mathrm{centrifugalMatrix}$, and any injective
eigenvalue vector $d$, the adiabatic connection vanishes identically without any division by
zero (every off-diagonal denominator $d_i - d_j$ is nonzero). -/
theorem adiabaticConnection_one_centrifugal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) {d : ι → ℝ} (hd : Function.Injective d) :
    adiabaticConnection (1 : Matrix ι ι ℂ) (centrifugalMatrix deg) d = 0 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [adiabaticConnection_apply_same, Matrix.zero_apply]
  · have hden : ((d i - d j : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hd.ne hij))
    rw [adiabaticConnection_apply_ne _ _ _ hij, Matrix.zero_apply, div_eq_iff hden, zero_mul,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, centrifugalMatrix_apply_ne deg hij,
      neg_zero]

/-- Along any rescaled family of distinct charges $\varepsilon d$ ($\varepsilon \ne 0$, $d$
injective), the adiabatic connection for $\mathbb{V} = \mathbb{I}$ and
$\mathbb{L} = \mathrm{centrifugalMatrix}$ vanishes identically before taking $\varepsilon \to 0$. -/
theorem adiabaticConnection_one_centrifugal_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) {d : ι → ℝ} (hd : Function.Injective d) {ε : ℝ} (hε : ε ≠ 0) :
    adiabaticConnection (1 : Matrix ι ι ℂ) (centrifugalMatrix deg) (ε • d) = 0 :=
  adiabaticConnection_one_centrifugal deg fun _ _ hij ↦
    hd (mul_left_cancel₀ hε hij)

/-- At zero charge ($\mathbb{C} = 0$) and $R > 0$, the constant unitary frame
$\mathbb{W}(R) \equiv \mathbb{I}$ exactly diagonalizes $\mathbb{C} + R^{-1}\mathbb{L} =
R^{-1}\mathrm{centrifugalMatrix}$ with eigenvalues $D(R, K) = R^{-1} d^{(1)}_K$ and vanishing
derivative $\mathbb{W}'(R) = 0$, so the canonical zero-charge adiabatic connection is
$\mathbb{A} = 0$. -/
theorem zero_charge_constant_frame_diagonalization {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) {R : ℝ} (_hR : 0 < R) :
    let L := centrifugalMatrix deg
    let d1 := firstOrderEigenvalue (1 : Matrix ι ι ℂ) L
    let W : ℝ → Matrix ι ι ℂ := fun _ ↦ 1
    (W R)ᴴ * ((0 : Matrix ι ι ℂ) + (R : ℂ)⁻¹ • L) * W R =
        Matrix.diagonal (fun K ↦ ((R⁻¹ * d1 K : ℝ) : ℂ)) ∧
      (W R)ᴴ * deriv W R = 0 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · ext i j
    rw [zero_add, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.smul_apply,
      smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      rw [centrifugalMatrix_apply_same, Matrix.diagonal_apply_eq,
        firstOrderEigenvalue_one_centrifugal]
      push_cast
      rfl
    · rw [centrifugalMatrix_apply_ne deg hij, mul_zero, Matrix.diagonal_apply_ne _ hij]
  · exact mul_eq_zero_of_right _ (hasDerivAt_const R (1 : Matrix ι ι ℂ)).deriv

/-- In the zero-charge limit, the phase-matched amplitudes `phaseMatchedZ0Plus` and
`phaseMatchedZ0Minus` reduce identically to $1$. -/
theorem phaseMatchedZ0_zero_charge {ι : Type*} (deg : ι → ℕ) (K : ι) :
    phaseMatchedZ0Plus deg (fun i ↦ hyperEll (deg i) * (hyperEll (deg i) + 1)) K = 1 ∧
    phaseMatchedZ0Minus deg (fun i ↦ hyperEll (deg i) * (hyperEll (deg i) + 1)) K = 1 := by
  have hL : effectiveOrbitalL (hyperEll (deg K) * (hyperEll (deg K) + 1)) = hyperEll (deg K) :=
    effectiveOrbitalL_mul_add_one (hyperEll_nonneg (deg K))
  constructor <;> simp [phaseMatchedZ0Plus_def, phaseMatchedZ0Minus_def, hL]

/-- **Zero-charge reduction (`Eq. Psi-as-QL`)**: for $P, R > 0$, setting $\mathbb{C} = 0$,
$\mathbb{V} = \mathbb{I}$, $\mathbb{W}(R) = \mathbb{I}$, $\mathbb{A} = 0$, $d = 0$,
$d^{(1)}_K = \ell_{k(K)}(\ell_{k(K)} + 1)$, and $z^{(0)\pm}_K = 1$ in `coulombScatteringAsymp`
recovers the short-range Riccati–Hankel asymptotic scattering matrix
`shortRangeRiccatiHankelAsymp` identically. -/
theorem coulombScatteringAsymp_zero_charge_eq_shortRangeRiccatiHankel
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (modes : ι → ℕ) (hmodes : Function.Injective modes)
    (deg_nat : ℕ → ℕ) (S_nat : ℕ → ℕ → ℂ) {P R : ℝ} (_hP : 0 < P) (_hR : 0 < R) (K N : ι) :
    coulombScatteringAsymp (deg_nat ∘ modes) (1 : Matrix ι ι ℂ) (fun _ ↦ 1)
        (0 : Matrix ι ι ℂ) 0
        (fun i ↦ hyperEll (deg_nat (modes i)) * (hyperEll (deg_nat (modes i)) + 1))
        (fun _ ↦ 1) (fun _ ↦ 1)
        (Matrix.of fun i j ↦ S_nat (modes i) (modes j)) P R K N =
      shortRangeRiccatiHankelAsymp deg_nat S_nat P R (modes K) (modes N) := by
  have hZ1p : firstOrderAmplitudePlus (0 : Matrix ι ι ℂ) 0 P (fun _ ↦ 1) = 0 := by
    ext i j
    rw [firstOrderAmplitudePlus_def, firstOrderAmplitude_def, Matrix.of_apply, Matrix.zero_apply]
    split_ifs <;> simp
  have hZ1m : firstOrderAmplitudeMinus (0 : Matrix ι ι ℂ) 0 P (fun _ ↦ 1) = 0 := by
    ext i j
    rw [firstOrderAmplitudeMinus_def, firstOrderAmplitude_def, Matrix.of_apply, Matrix.zero_apply]
    split_ifs <;> simp
  have hZp : coupledAmplitudePlus (0 : Matrix ι ι ℂ) 0 P (fun _ ↦ 1) R = 1 := by
    rw [coupledAmplitudePlus_def, hZ1p, smul_zero, add_zero, Matrix.diagonal_one]
  have hZm : coupledAmplitudeMinus (0 : Matrix ι ι ℂ) 0 P (fun _ ↦ 1) R = 1 := by
    rw [coupledAmplitudeMinus_def, hZ1m, smul_zero, add_zero, Matrix.diagonal_one]
  have hL : effectiveOrbitalL (hyperEll (deg_nat (modes K)) *
      (hyperEll (deg_nat (modes K)) + 1)) = (deg_nat (modes K) : ℝ) + 3 / 2 := by
    rw [effectiveOrbitalL_mul_add_one (hyperEll_nonneg _), hyperEll_def]
  have hmat : coulombScatteringAsymp (deg_nat ∘ modes) (1 : Matrix ι ι ℂ) (fun _ ↦ 1)
      (0 : Matrix ι ι ℂ) 0
      (fun i ↦ hyperEll (deg_nat (modes i)) * (hyperEll (deg_nat (modes i)) + 1))
      (fun _ ↦ 1) (fun _ ↦ 1)
      (Matrix.of fun i j ↦ S_nat (modes i) (modes j)) P R =
      diagCoulombWaveMinus (deg_nat ∘ modes) 0
        (fun i ↦ hyperEll (deg_nat (modes i)) * (hyperEll (deg_nat (modes i)) + 1)) P R -
      diagCoulombWavePlus (deg_nat ∘ modes) 0
        (fun i ↦ hyperEll (deg_nat (modes i)) * (hyperEll (deg_nat (modes i)) + 1)) P R *
        (Matrix.of fun i j ↦ S_nat (modes i) (modes j)) := by
    rw [coulombScatteringAsymp_def, coupledCoulombWaveMinus_def, coupledCoulombWavePlus_def,
      hZm, hZp]
    simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  rw [hmat, Matrix.sub_apply, diagCoulombWaveMinus_def, diagCoulombWavePlus_def,
    Matrix.diagonal_mul, Matrix.of_apply, shortRangeRiccatiHankelAsymp_def]
  by_cases hKN : K = N
  · subst hKN
    simp only [Matrix.diagonal_apply_eq, ↓reduceIte, mul_one, Function.comp_apply, Pi.zero_apply,
      sommerfeldParam_zero_left, hL, partialWavePrefactor_def, Complex.riccatiHankelHalfMinus_def,
      Complex.riccatiHankelHalfPlus_def]
    ring
  · have hm : modes K ≠ modes N := fun h ↦ hKN (hmodes h)
    simp only [Matrix.diagonal_apply_ne _ hKN, hm, ↓reduceIte, mul_zero, zero_sub,
      Function.comp_apply, Pi.zero_apply, sommerfeldParam_zero_left, hL, partialWavePrefactor_def,
      Complex.riccatiHankelHalfPlus_def]
    ring

/-- Zero-charge reduction (`Eq. Psi-as-QL`) for $P, R > 0$ expressed directly with the canonical
Stage-2 ingredients: constant zero-charge frame $\mathbb{W}(R) \equiv \mathbb{I}$ with zero
adiabatic connection $\mathbb{A} = 0$ (justified by `zero_charge_constant_frame_diagonalization` and
the distinct-charge scaling limit `adiabaticConnection_one_centrifugal_smul`),
`firstOrderEigenvalue 1 (centrifugalMatrix _)`, and
`phaseMatchedZ0Minus` / `phaseMatchedZ0Plus`. -/
theorem coulombScatteringAsymp_zero_charge_canonical_eq_shortRangeRiccatiHankel
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (modes : ι → ℕ) (hmodes : Function.Injective modes)
    (deg_nat : ℕ → ℕ) (S_nat : ℕ → ℕ → ℂ) {P R : ℝ} (hP : 0 < P) (hR : 0 < R) (K N : ι) :
    let deg := deg_nat ∘ modes
    let L := centrifugalMatrix deg
    let d1 := firstOrderEigenvalue (1 : Matrix ι ι ℂ) L
    coulombScatteringAsymp deg (1 : Matrix ι ι ℂ) (fun _ ↦ 1)
        (0 : Matrix ι ι ℂ) 0 d1
        (phaseMatchedZ0Minus deg d1) (phaseMatchedZ0Plus deg d1)
        (Matrix.of fun i j ↦ S_nat (modes i) (modes j)) P R K N =
      shortRangeRiccatiHankelAsymp deg_nat S_nat P R (modes K) (modes N) := by
  dsimp only
  have hd1 : firstOrderEigenvalue (1 : Matrix ι ι ℂ) (centrifugalMatrix (deg_nat ∘ modes)) =
      fun i ↦ hyperEll (deg_nat (modes i)) * (hyperEll (deg_nat (modes i)) + 1) :=
    funext fun i ↦ firstOrderEigenvalue_one_centrifugal (deg_nat ∘ modes) i
  have hzm : phaseMatchedZ0Minus (deg_nat ∘ modes)
      (fun i ↦ hyperEll (deg_nat (modes i)) * (hyperEll (deg_nat (modes i)) + 1)) = fun _ ↦ 1 :=
    funext fun i ↦ (phaseMatchedZ0_zero_charge (deg_nat ∘ modes) i).2
  have hzp : phaseMatchedZ0Plus (deg_nat ∘ modes)
      (fun i ↦ hyperEll (deg_nat (modes i)) * (hyperEll (deg_nat (modes i)) + 1)) = fun _ ↦ 1 :=
    funext fun i ↦ (phaseMatchedZ0_zero_charge (deg_nat ∘ modes) i).1
  rw [hd1, hzm, hzp]
  exact coulombScatteringAsymp_zero_charge_eq_shortRangeRiccatiHankel modes hmodes deg_nat S_nat
    hP hR K N

end ScatteringAsymptotics

end Papers.arxiv_2206_07374
