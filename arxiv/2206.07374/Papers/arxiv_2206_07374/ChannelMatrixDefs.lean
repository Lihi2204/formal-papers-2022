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

public import Papers.arxiv_2206_07374.CentrifugalDefs
public import Papers.arxiv_2206_07374.MatrixCalculus
public import PaperLib.Analysis.SpecialFunctions.CoulombWave.Basic

/-!
# Stage-1 and Stage-2 Asymptotic Coulomb Wave Matrix Definitions

Stage-1 shifted and exact Coulomb scattering matrices, Stage-2 diagonal and coupled Coulomb wave
matrices, phase-matched diagonal amplitudes, and full scattering representations for Section 3 of
S. L. Yakovlev, *Wave function asymptotics for scattering of three particles with Coulomb
interaction* (`arXiv:2206.07374`).

## Main declarations

* `firstOrderEigenvalue_centrifugal_nonneg`, `partialWavePrefactor`.
* `stage1ShiftedWavePlus`, `stage1ShiftedWaveMinus`, `stage1ShiftedScattering`,
  `stage1ExactWavePlus`, `stage1ExactWaveMinus`, `stage1ExactScattering`.
* `diagCoulombWavePlus`, `diagCoulombWaveMinus`, `coupledCoulombWavePlus`,
  `coupledCoulombWaveMinus`, `phaseMatchedZ0Plus`, `phaseMatchedZ0Minus`,
  `coulombScatteringAsymp`, `coulombScatteringTwoSided`.

## Source correspondence

* `3B-Coulomb-en.tex` (Section 3, lines 279–611):
  - Stage-1 leading-order waves (`Eqs. E0`, `F-as-0`): `partialWavePrefactor`,
    `stage1ShiftedWavePlus`, `stage1ShiftedWaveMinus`, `stage1ShiftedScattering`,
    `stage1ExactWavePlus`, `stage1ExactWaveMinus`, `stage1ExactScattering`.
  - Stage-2 diagonal and coupled Coulomb waves and scattering asymptotics (`Eqs. d>0`, `U-ZU`,
    `hat U-hatU-0`, `F-as`): `firstOrderEigenvalue_centrifugal_nonneg`, `diagCoulombWavePlus`,
    `diagCoulombWaveMinus`, `coupledCoulombWavePlus`, `coupledCoulombWaveMinus`,
    `phaseMatchedZ0Plus`, `phaseMatchedZ0Minus`, `coulombScatteringAsymp`,
    `coulombScatteringTwoSided`.

See `Papers/arxiv_2206_07374/README.md` (`## Formalization Notes`) regarding Eq. (`E0`),
Eqs. (`F-hat`)–(`F-as`), and the phase-matched diagonal amplitude choice $\mathbb{Z}_0^\pm$.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix Real

namespace Papers.arxiv_2206_07374

/-- Nonnegativity of $d^{(1)}_K \ge 0$ (`Eq. d>0`) for the centrifugal matrix
$\mathbb{L} = \mathrm{centrifugalMatrix}\;\mathrm{deg}$. -/
theorem firstOrderEigenvalue_centrifugal_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℂ) (deg : ι → ℕ) (K : ι) :
    0 ≤ firstOrderEigenvalue V (centrifugalMatrix deg) K := by
  have hpsd : (Vᴴ * centrifugalMatrix deg * V).PosSemidef :=
    (centrifugalMatrix_posSemidef deg).conjTranspose_mul_mul_same V
  have h0 : (0 : ℂ) ≤ (Vᴴ * centrifugalMatrix deg * V) K K := hpsd.diag_nonneg
  have him : ((Vᴴ * centrifugalMatrix deg * V) K K).im = 0 := by
    have h1 := congrArg Complex.im (hpsd.isHermitian.apply K K)
    simp only [Complex.star_def, Complex.conj_im] at h1
    linarith
  have hentry : (firstOrderEigenvalue V (centrifugalMatrix deg) K : ℂ) =
      (Vᴴ * centrifugalMatrix deg * V) K K := by
    rw [firstOrderEigenvalue_def]
    exact Complex.ext rfl him.symm
  rw [← hentry] at h0
  exact_mod_cast h0

/-! ### 1. Stage-1 Coulomb wave matrices and leading scattering representation -/

/-- Partial-wave normalization prefactor $i^{k+1} / \sqrt{2\pi}$. -/
def partialWavePrefactor (k : ℕ) : ℂ :=
  Complex.I ^ (k + 1) / ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)

theorem partialWavePrefactor_def (k : ℕ) :
    partialWavePrefactor k = Complex.I ^ (k + 1) / ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by rfl

/-- Outgoing shifted-argument Stage-1 diagonal wave matrix
$[\hat{\mathbb{U}}_0^+(R, P)]_{K, K'} = \delta_{K, K'} \frac{i^{k+1}}{\sqrt{2\pi}}
u_0^+(\eta_K, P R - \ell_k \pi/2)$. -/
def stage1ShiftedWavePlus {ι : Type*} [DecidableEq ι] (deg : ι → ℕ) (d : ι → ℝ)
    (P R : ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun K ↦ partialWavePrefactor (deg K) *
    Complex.coulombWavePlus 0 (sommerfeldParam (d K) P) (P * R - hyperEll (deg K) * Real.pi / 2)

theorem stage1ShiftedWavePlus_def {ι : Type*} [DecidableEq ι] (deg : ι → ℕ) (d : ι → ℝ)
    (P R : ℝ) :
    stage1ShiftedWavePlus deg d P R = Matrix.diagonal fun K ↦ partialWavePrefactor (deg K) *
      Complex.coulombWavePlus 0 (sommerfeldParam (d K) P)
        (P * R - hyperEll (deg K) * Real.pi / 2) := by rfl

/-- Incoming shifted-argument Stage-1 diagonal wave matrix
$[\hat{\mathbb{U}}_0^-(R, P)]_{K, K'} = \delta_{K, K'} \frac{i^{k+1}}{\sqrt{2\pi}}
u_0^-(\eta_K, P R - \ell_k \pi/2)$. -/
def stage1ShiftedWaveMinus {ι : Type*} [DecidableEq ι] (deg : ι → ℕ) (d : ι → ℝ)
    (P R : ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun K ↦ partialWavePrefactor (deg K) *
    Complex.coulombWaveMinus 0 (sommerfeldParam (d K) P) (P * R - hyperEll (deg K) * Real.pi / 2)

theorem stage1ShiftedWaveMinus_def {ι : Type*} [DecidableEq ι] (deg : ι → ℕ) (d : ι → ℝ)
    (P R : ℝ) :
    stage1ShiftedWaveMinus deg d P R = Matrix.diagonal fun K ↦ partialWavePrefactor (deg K) *
      Complex.coulombWaveMinus 0 (sommerfeldParam (d K) P)
        (P * R - hyperEll (deg K) * Real.pi / 2) := by rfl

/-- Stage-1 scattering wave matrix $\mathbb{F}_0(R, P)$ built from the shifted-argument waves
$\hat{\mathbb{U}}_0^\mp$. -/
def stage1ShiftedScattering {ι : Type*} [Fintype ι] [DecidableEq ι] (deg : ι → ℕ)
    (V : Matrix ι ι ℂ) (d : ι → ℝ) (S_hat : Matrix ι ι ℂ) (P R : ℝ) : Matrix ι ι ℂ :=
  V * stage1ShiftedWaveMinus deg d P R * Vᴴ -
    V * stage1ShiftedWavePlus deg d P R * Vᴴ * (V * S_hat * Vᴴ)

theorem stage1ShiftedScattering_def {ι : Type*} [Fintype ι] [DecidableEq ι] (deg : ι → ℕ)
    (V : Matrix ι ι ℂ) (d : ι → ℝ) (S_hat : Matrix ι ι ℂ) (P R : ℝ) :
    stage1ShiftedScattering deg V d S_hat P R =
      V * stage1ShiftedWaveMinus deg d P R * Vᴴ -
        V * stage1ShiftedWavePlus deg d P R * Vᴴ * (V * S_hat * Vᴴ) := by rfl

/-- Outgoing exact Stage-1 diagonal wave matrix
$\delta_{K, K'} \frac{i^{k+1}}{\sqrt{2\pi}} e^{-i \ell_k \pi/2} u_0^+(\eta_K, P R)$ solving the
diagonal Stage-1 equation identically on $(0, \infty)$. -/
def stage1ExactWavePlus {ι : Type*} [DecidableEq ι] (deg : ι → ℕ) (d : ι → ℝ)
    (P R : ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun K ↦ partialWavePrefactor (deg K) *
    Complex.exp (-Complex.I * (hyperEll (deg K) : ℂ) * Real.pi / 2) *
    Complex.coulombWavePlus 0 (sommerfeldParam (d K) P) (P * R)

theorem stage1ExactWavePlus_def {ι : Type*} [DecidableEq ι] (deg : ι → ℕ) (d : ι → ℝ)
    (P R : ℝ) :
    stage1ExactWavePlus deg d P R = Matrix.diagonal fun K ↦ partialWavePrefactor (deg K) *
      Complex.exp (-Complex.I * (hyperEll (deg K) : ℂ) * Real.pi / 2) *
      Complex.coulombWavePlus 0 (sommerfeldParam (d K) P) (P * R) := by rfl

/-- Incoming exact Stage-1 diagonal wave matrix
$\delta_{K, K'} \frac{i^{k+1}}{\sqrt{2\pi}} e^{+i \ell_k \pi/2} u_0^-(\eta_K, P R)$ solving the
diagonal Stage-1 equation identically on $(0, \infty)$. -/
def stage1ExactWaveMinus {ι : Type*} [DecidableEq ι] (deg : ι → ℕ) (d : ι → ℝ)
    (P R : ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun K ↦ partialWavePrefactor (deg K) *
    Complex.exp (Complex.I * (hyperEll (deg K) : ℂ) * Real.pi / 2) *
    Complex.coulombWaveMinus 0 (sommerfeldParam (d K) P) (P * R)

theorem stage1ExactWaveMinus_def {ι : Type*} [DecidableEq ι] (deg : ι → ℕ) (d : ι → ℝ)
    (P R : ℝ) :
    stage1ExactWaveMinus deg d P R = Matrix.diagonal fun K ↦ partialWavePrefactor (deg K) *
      Complex.exp (Complex.I * (hyperEll (deg K) : ℂ) * Real.pi / 2) *
      Complex.coulombWaveMinus 0 (sommerfeldParam (d K) P) (P * R) := by rfl

/-- Exact Stage-1 scattering solution $\mathbb{F}_0^{\mathrm{exact}}(R, P)$ solving the leading
matrix Coulomb equation identically for all $R > 0$. -/
def stage1ExactScattering {ι : Type*} [Fintype ι] [DecidableEq ι] (deg : ι → ℕ)
    (V : Matrix ι ι ℂ) (d : ι → ℝ) (S_hat : Matrix ι ι ℂ) (P R : ℝ) : Matrix ι ι ℂ :=
  V * stage1ExactWaveMinus deg d P R * Vᴴ -
    V * stage1ExactWavePlus deg d P R * Vᴴ * (V * S_hat * Vᴴ)

theorem stage1ExactScattering_def {ι : Type*} [Fintype ι] [DecidableEq ι] (deg : ι → ℕ)
    (V : Matrix ι ι ℂ) (d : ι → ℝ) (S_hat : Matrix ι ι ℂ) (P R : ℝ) :
    stage1ExactScattering deg V d S_hat P R =
      V * stage1ExactWaveMinus deg d P R * Vᴴ -
        V * stage1ExactWavePlus deg d P R * Vᴴ * (V * S_hat * Vᴴ) := by rfl

/-! ### 2. Stage-2 diagonal Coulomb waves, coupled waves, and full scattering -/

/-- Outgoing diagonal Stage-2 Coulomb wave matrix
$[\check{\mathbb{U}}^+(R, P)]_{K, K'} = \delta_{K, K'} \frac{i^{k+1}}{\sqrt{2\pi}}
u^+_{L_K}(\eta_K, P R)$. -/
def diagCoulombWavePlus {ι : Type*} [DecidableEq ι] (deg : ι → ℕ) (d d1 : ι → ℝ)
    (P R : ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun K ↦ partialWavePrefactor (deg K) *
    Complex.coulombWavePlus (effectiveOrbitalL (d1 K)) (sommerfeldParam (d K) P) (P * R)

theorem diagCoulombWavePlus_def {ι : Type*} [DecidableEq ι] (deg : ι → ℕ) (d d1 : ι → ℝ)
    (P R : ℝ) :
    diagCoulombWavePlus deg d d1 P R = Matrix.diagonal fun K ↦ partialWavePrefactor (deg K) *
      Complex.coulombWavePlus (effectiveOrbitalL (d1 K)) (sommerfeldParam (d K) P) (P * R) := by
  rfl

/-- Incoming diagonal Stage-2 Coulomb wave matrix
$[\check{\mathbb{U}}^-(R, P)]_{K, K'} = \delta_{K, K'} \frac{i^{k+1}}{\sqrt{2\pi}}
u^-_{L_K}(\eta_K, P R)$. -/
def diagCoulombWaveMinus {ι : Type*} [DecidableEq ι] (deg : ι → ℕ) (d d1 : ι → ℝ)
    (P R : ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun K ↦ partialWavePrefactor (deg K) *
    Complex.coulombWaveMinus (effectiveOrbitalL (d1 K)) (sommerfeldParam (d K) P) (P * R)

theorem diagCoulombWaveMinus_def {ι : Type*} [DecidableEq ι] (deg : ι → ℕ) (d d1 : ι → ℝ)
    (P R : ℝ) :
    diagCoulombWaveMinus deg d d1 P R = Matrix.diagonal fun K ↦ partialWavePrefactor (deg K) *
      Complex.coulombWaveMinus (effectiveOrbitalL (d1 K)) (sommerfeldParam (d K) P) (P * R) := by
  rfl

/-- Outgoing coupled Stage-2 wave matrix $\hat{\mathbb{U}}^+(R, P) = \mathbb{Z}^+(R, P)
\check{\mathbb{U}}^+(R, P)$. -/
def coupledCoulombWavePlus {ι : Type*} [Fintype ι] [DecidableEq ι] (deg : ι → ℕ)
    (A : Matrix ι ι ℂ) (d d1 : ι → ℝ) (P : ℝ) (z0 : ι → ℂ) (R : ℝ) : Matrix ι ι ℂ :=
  coupledAmplitudePlus A d P z0 R * diagCoulombWavePlus deg d d1 P R

theorem coupledCoulombWavePlus_def {ι : Type*} [Fintype ι] [DecidableEq ι] (deg : ι → ℕ)
    (A : Matrix ι ι ℂ) (d d1 : ι → ℝ) (P : ℝ) (z0 : ι → ℂ) (R : ℝ) :
    coupledCoulombWavePlus deg A d d1 P z0 R =
      coupledAmplitudePlus A d P z0 R * diagCoulombWavePlus deg d d1 P R := by rfl

/-- Incoming coupled Stage-2 wave matrix $\hat{\mathbb{U}}^-(R, P) = \mathbb{Z}^-(R, P)
\check{\mathbb{U}}^-(R, P)$. -/
def coupledCoulombWaveMinus {ι : Type*} [Fintype ι] [DecidableEq ι] (deg : ι → ℕ)
    (A : Matrix ι ι ℂ) (d d1 : ι → ℝ) (P : ℝ) (z0 : ι → ℂ) (R : ℝ) : Matrix ι ι ℂ :=
  coupledAmplitudeMinus A d P z0 R * diagCoulombWaveMinus deg d d1 P R

theorem coupledCoulombWaveMinus_def {ι : Type*} [Fintype ι] [DecidableEq ι] (deg : ι → ℕ)
    (A : Matrix ι ι ℂ) (d d1 : ι → ℝ) (P : ℝ) (z0 : ι → ℂ) (R : ℝ) :
    coupledCoulombWaveMinus deg A d d1 P z0 R =
      coupledAmplitudeMinus A d P z0 R * diagCoulombWaveMinus deg d d1 P R := by rfl

/-- Phase-matched outgoing leading diagonal amplitude
$z^{(0)+}_K = \exp\bigl(+i (L_K - \ell_{k(K)})\pi/2\bigr)$ aligning $\hat{\mathbb{U}}^+$ with
$\hat{\mathbb{U}}_0^+$ to $O(R^{-1})$. -/
def phaseMatchedZ0Plus {ι : Type*} (deg : ι → ℕ) (d1 : ι → ℝ) (K : ι) : ℂ :=
  Complex.exp (Complex.I * ((effectiveOrbitalL (d1 K) - hyperEll (deg K) : ℝ) : ℂ) * Real.pi / 2)

theorem phaseMatchedZ0Plus_def {ι : Type*} (deg : ι → ℕ) (d1 : ι → ℝ) (K : ι) :
    phaseMatchedZ0Plus deg d1 K = Complex.exp
      (Complex.I * ((effectiveOrbitalL (d1 K) - hyperEll (deg K) : ℝ) : ℂ) * Real.pi / 2) := by
  rfl

/-- Phase-matched incoming leading diagonal amplitude
$z^{(0)-}_K = \exp\bigl(-i (L_K - \ell_{k(K)})\pi/2\bigr)$ aligning $\hat{\mathbb{U}}^-$ with
$\hat{\mathbb{U}}_0^-$ to $O(R^{-1})$. -/
def phaseMatchedZ0Minus {ι : Type*} (deg : ι → ℕ) (d1 : ι → ℝ) (K : ι) : ℂ :=
  Complex.exp (-Complex.I * ((effectiveOrbitalL (d1 K) - hyperEll (deg K) : ℝ) : ℂ) * Real.pi / 2)

theorem phaseMatchedZ0Minus_def {ι : Type*} (deg : ι → ℕ) (d1 : ι → ℝ) (K : ι) :
    phaseMatchedZ0Minus deg d1 K = Complex.exp
      (-Complex.I * ((effectiveOrbitalL (d1 K) - hyperEll (deg K) : ℝ) : ℂ) * Real.pi / 2) := by
  rfl

/-- Repaired full Coulomb asymptotic scattering matrix
$\mathbb{F}_{\mathrm{rep}}(R, P) = \mathbb{W}(R)\hat{\mathbb{U}}^-(R, P)\mathbb{V}^\dagger -
\mathbb{W}(R)\hat{\mathbb{U}}^+(R, P)\mathbb{V}^\dagger (\mathbb{V}\hat{\mathbb{S}}_c
\mathbb{V}^\dagger)$ solving the coupled-channel radial Schrödinger system to $O(R^{-3})$. -/
def coulombScatteringAsymp {ι : Type*} [Fintype ι] [DecidableEq ι] (deg : ι → ℕ)
    (V : Matrix ι ι ℂ) (W : ℝ → Matrix ι ι ℂ) (A : Matrix ι ι ℂ) (d d1 : ι → ℝ)
    (z0Minus z0Plus : ι → ℂ) (S_hat : Matrix ι ι ℂ) (P R : ℝ) : Matrix ι ι ℂ :=
  W R * coupledCoulombWaveMinus deg A d d1 P z0Minus R * Vᴴ -
    W R * coupledCoulombWavePlus deg A d d1 P z0Plus R * Vᴴ * (V * S_hat * Vᴴ)

theorem coulombScatteringAsymp_def {ι : Type*} [Fintype ι] [DecidableEq ι] (deg : ι → ℕ)
    (V : Matrix ι ι ℂ) (W : ℝ → Matrix ι ι ℂ) (A : Matrix ι ι ℂ) (d d1 : ι → ℝ)
    (z0Minus z0Plus : ι → ℂ) (S_hat : Matrix ι ι ℂ) (P R : ℝ) :
    coulombScatteringAsymp deg V W A d d1 z0Minus z0Plus S_hat P R =
      W R * coupledCoulombWaveMinus deg A d d1 P z0Minus R * Vᴴ -
        W R * coupledCoulombWavePlus deg A d d1 P z0Plus R * Vᴴ * (V * S_hat * Vᴴ) := by rfl

/-- Two-sided $\mathbb{W}^\dagger(R)$-conjugated expression written literally in Eq. (`F-as`) of
`3B-Coulomb-en.tex` (used to demonstrate the extra $O(R^{-2})$ right-derivative residual when
$[\mathbb{C}, \mathbb{L}] \ne 0$). -/
def coulombScatteringTwoSided {ι : Type*} [Fintype ι] [DecidableEq ι] (deg : ι → ℕ)
    (W : ℝ → Matrix ι ι ℂ) (A : Matrix ι ι ℂ) (d d1 : ι → ℝ)
    (z0Minus z0Plus : ι → ℂ) (S_hat : Matrix ι ι ℂ) (P R : ℝ) : Matrix ι ι ℂ :=
  W R * coupledCoulombWaveMinus deg A d d1 P z0Minus R * (W R)ᴴ -
    W R * coupledCoulombWavePlus deg A d d1 P z0Plus R * (W R)ᴴ * (W R * S_hat * (W R)ᴴ)

theorem coulombScatteringTwoSided_def {ι : Type*} [Fintype ι] [DecidableEq ι] (deg : ι → ℕ)
    (W : ℝ → Matrix ι ι ℂ) (A : Matrix ι ι ℂ) (d d1 : ι → ℝ)
    (z0Minus z0Plus : ι → ℂ) (S_hat : Matrix ι ι ℂ) (P R : ℝ) :
    coulombScatteringTwoSided deg W A d d1 z0Minus z0Plus S_hat P R =
      W R * coupledCoulombWaveMinus deg A d d1 P z0Minus R * (W R)ᴴ -
        W R * coupledCoulombWavePlus deg A d d1 P z0Plus R * (W R)ᴴ *
          (W R * S_hat * (W R)ᴴ) := by rfl

end Papers.arxiv_2206_07374
