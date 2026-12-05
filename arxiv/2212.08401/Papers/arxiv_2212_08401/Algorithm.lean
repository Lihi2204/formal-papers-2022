module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyao Cui, Linglong Dai, "Near-Field
   Wideband Channel Estimation for Extremely Large-Scale MIMO", arXiv:2212.08401 (v1),
   https://arxiv.org/abs/2212.08401. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_08401.ChannelModel
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Block

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bilinear Pattern Detection Channel Estimation Algorithm and Complexity

Formalizes Sections 3.2–3.3 and the Section 4
NMSE metric (`scis_paper.tex:489`) of Cui and Dai (`arXiv:2212.08401v1`).

## Main declarations

* `combiningGramBlock`, `coloredNoiseCov`, `preWhiteningMatrix`, `preWhitening_cov_eq_white`,
  `coloredNoiseCov_preWhitened`: block-diagonal colored noise covariance
  $\mathbf{C} = \sigma^2 \mathrm{diag}\{\mathbf{A}_1\mathbf{A}_1^H, \dots,
  \mathbf{A}_P\mathbf{A}_P^H\}$, spectral whitening $\mathbf{D} = \mathbf{S}\bm{\Sigma}^{1/2}$,
  and $\mathbf{D}^{-1}\mathbf{C}\mathbf{D}^{-H} = \sigma^2 \mathbf{I}$ for $\mathbf{C} \succ 0$.
* `preWhitenedDict`, `preWhitenedReceivedSignal`, `preWhitenedNoise`,
  `preWhitenedReceivedSignal_eq`: pre-whitened dictionary
  $\bm{\Psi} = \mathbf{D}^{-1}\mathbf{A}\mathbf{W}$ and observation model
  $\bar{\mathbf{Y}} = \bm{\Psi}\bar{\mathbf{H}} + \bar{\mathbf{N}}$.
* `angleLinearPattern`, `polarSampleAlpha`, `distLinearPattern`: bilinear linear pattern maps
  $\Gamma(n_a, m)$ and $\Lambda(n_d, m)$ with argmin optimality specifications.
* `bpdCorrelationMatrix`, `bpdPatternPower`, `bpdSelectSupport`, `subcarrierSupport`,
  `restrictedDict`, `subcarrierRestrictedLS`, `bpdStep`, `bpdIterate`, `bpdChannelEstimate`:
  $\hat{L}$-iteration BPD greedy recovery, normal-equation residual
  orthogonality via `Matrix.pinv`, and exact noiseless single-path recovery.
* `bpdStep8Ops`, `bpdStep9Ops`, `bpdStep13Ops`, `bpdStep15Ops`, `bpdTotalOps`,
  `bpdTotalOps_closedForm`, `bpdTotalOps_le_asymptotic`, `bpdTotalOps_le_asymptotic_of_le`,
  `exists_bpdTotalOps_gt_literal_of_unconstrained`, `polarSompTotalOps`, `angleSompTotalOps`,
  `angleSompTotalOps_le_asymptotic_of_le`: operation counts, closed-form identity, unconstrained
  and rank-constrained asymptotic bounds, and sharpness.
* `frobeniusNormSq`, `channelNMSE`, `expectedChannelNMSE`: Section 4 NMSE metric.

## Source correspondence

* `scis_paper.tex` (`arXiv:2212.08401v1`), Subsections 3.2–3.3
  (`\label{alg1}`, lines 299–449) and Section 4 NMSE (l. 489).
-/

public section

namespace Papers.arxiv_2212_08401

open scoped Matrix ComplexOrder

/-! ### Pre-Whitening Stage (`\label{alg1}`, Steps 1–3) -/

/-- Slot-indexed block-diagonal Gram matrix
$\mathrm{diag}\{\mathbf{A}_1\mathbf{A}_1^H, \dots, \mathbf{A}_P\mathbf{A}_P^H\}
\in \mathbb{C}^{P N_{\mathrm{RF}} \times P N_{\mathrm{RF}}}$. -/
def combiningGramBlock (P Nrf N : ℕ) (Ap : Fin P → Matrix (Fin Nrf) (Fin N) ℂ) :
    Matrix (Fin P × Fin Nrf) (Fin P × Fin Nrf) ℂ :=
  (Matrix.blockDiagonal fun p => Ap p * (Ap p)ᴴ).submatrix Prod.swap Prod.swap

@[simp]
theorem combiningGramBlock_apply (P Nrf N : ℕ) (Ap : Fin P → Matrix (Fin Nrf) (Fin N) ℂ)
    (p₁ p₂ : Fin P) (r₁ r₂ : Fin Nrf) :
    combiningGramBlock P Nrf N Ap (p₁, r₁) (p₂, r₂) =
      if p₁ = p₂ then (Ap p₁ * (Ap p₁)ᴴ) r₁ r₂ else 0 := by
  simp only [combiningGramBlock, Matrix.submatrix_apply, Prod.swap_prod_mk,
    Matrix.blockDiagonal_apply]

/-- The block-diagonal combining Gram matrix is Hermitian. -/
theorem isHermitian_combiningGramBlock (P Nrf N : ℕ)
    (Ap : Fin P → Matrix (Fin Nrf) (Fin N) ℂ) :
    (combiningGramBlock P Nrf N Ap).IsHermitian := by
  ext a b
  rcases a with ⟨p₁, r₁⟩; rcases b with ⟨p₂, r₂⟩
  simp only [Matrix.conjTranspose_apply, combiningGramBlock_apply]
  split_ifs with h12 h21 h21
  · subst h12; exact (Matrix.isHermitian_mul_conjTranspose_self (Ap p₂)).apply r₁ r₂
  · exact absurd h12.symm h21
  · exact absurd h21.symm h12
  · simp

private lemma combiningGramBlock_dotProduct_mulVec (P Nrf N : ℕ)
    (Ap : Fin P → Matrix (Fin Nrf) (Fin N) ℂ) (x : Fin P × Fin Nrf → ℂ) :
    star x ⬝ᵥ (combiningGramBlock P Nrf N Ap *ᵥ x) =
      ∑ p : Fin P, star (fun r => x (p, r)) ⬝ᵥ
        ((Ap p * (Ap p)ᴴ) *ᵥ (fun r => x (p, r))) := by
  simp only [dotProduct, Matrix.mulVec, combiningGramBlock_apply, Pi.star_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1; ext r₁
  rw [Finset.sum_eq_single p]
  · simp only [↓reduceIte, Finset.mul_sum]
  · intro p₂ _ hp₂; simp [Ne.symm hp₂]
  · intro hp; exact absurd (Finset.mem_univ p) hp

/-- The block-diagonal combining Gram matrix is positive semidefinite. -/
theorem posSemidef_combiningGramBlock (P Nrf N : ℕ)
    (Ap : Fin P → Matrix (Fin Nrf) (Fin N) ℂ) :
    (combiningGramBlock P Nrf N Ap).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_combiningGramBlock P Nrf N Ap) fun x => ?_
  rw [combiningGramBlock_dotProduct_mulVec]
  exact Finset.sum_nonneg fun p _ =>
    (Matrix.posSemidef_self_mul_conjTranspose (Ap p)).dotProduct_mulVec_nonneg _

/-- The block-diagonal combining Gram matrix is positive definite whenever every block
$\mathbf{A}_p \mathbf{A}_p^H$ is positive definite (e.g. full row rank combining matrices). -/
theorem posDef_combiningGramBlock {P Nrf N : ℕ}
    {Ap : Fin P → Matrix (Fin Nrf) (Fin N) ℂ}
    (hAp : ∀ p : Fin P, (Ap p * (Ap p)ᴴ).PosDef) :
    (combiningGramBlock P Nrf N Ap).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_combiningGramBlock P Nrf N Ap) fun x hx => ?_
  rcases Function.ne_iff.mp hx with ⟨⟨p₀, r₀⟩, hpr⟩
  have hxp₀ : (fun r => x (p₀, r)) ≠ 0 := fun h0 => hpr (congrFun h0 r₀)
  rw [combiningGramBlock_dotProduct_mulVec]
  exact Finset.sum_pos'
    (fun p _ => (Matrix.posSemidef_self_mul_conjTranspose (Ap p)).dotProduct_mulVec_nonneg _)
    ⟨p₀, Finset.mem_univ p₀, (hAp p₀).dotProduct_mulVec_pos hxp₀⟩

/-- Colored noise covariance matrix
$\mathbf{C} = \sigma^2 \mathrm{diag}\{\mathbf{A}_1\mathbf{A}_1^H, \dots,
\mathbf{A}_P\mathbf{A}_P^H\}$ (`\label{alg1}`, steps 1–2). -/
def coloredNoiseCov (P Nrf N : ℕ) (sigma : ℝ) (Ap : Fin P → Matrix (Fin Nrf) (Fin N) ℂ) :
    Matrix (Fin P × Fin Nrf) (Fin P × Fin Nrf) ℂ :=
  ((sigma ^ 2 : ℝ) : ℂ) • combiningGramBlock P Nrf N Ap

theorem coloredNoiseCov_def (P Nrf N : ℕ) (sigma : ℝ)
    (Ap : Fin P → Matrix (Fin Nrf) (Fin N) ℂ) :
    coloredNoiseCov P Nrf N sigma Ap =
      ((sigma ^ 2 : ℝ) : ℂ) • combiningGramBlock P Nrf N Ap := by rfl

@[simp]
theorem coloredNoiseCov_apply (P Nrf N : ℕ) (sigma : ℝ)
    (Ap : Fin P → Matrix (Fin Nrf) (Fin N) ℂ) (p₁ p₂ : Fin P) (r₁ r₂ : Fin Nrf) :
    coloredNoiseCov P Nrf N sigma Ap (p₁, r₁) (p₂, r₂) =
      if p₁ = p₂ then ((sigma ^ 2 : ℝ) : ℂ) * (Ap p₁ * (Ap p₁)ᴴ) r₁ r₂ else 0 := by
  simp only [coloredNoiseCov_def, Matrix.smul_apply, combiningGramBlock_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The colored noise covariance matrix $\mathbf{C}$ is Hermitian for every real $\sigma$. -/
theorem isHermitian_coloredNoiseCov (P Nrf N : ℕ) (sigma : ℝ)
    (Ap : Fin P → Matrix (Fin Nrf) (Fin N) ℂ) :
    (coloredNoiseCov P Nrf N sigma Ap).IsHermitian := by
  rw [coloredNoiseCov_def]; ext i j
  simp [(isHermitian_combiningGramBlock P Nrf N Ap).apply i j]

/-- The colored noise covariance matrix $\mathbf{C}$ is positive semidefinite. -/
theorem posSemidef_coloredNoiseCov (P Nrf N : ℕ) (sigma : ℝ)
    (Ap : Fin P → Matrix (Fin Nrf) (Fin N) ℂ) :
    (coloredNoiseCov P Nrf N sigma Ap).PosSemidef := by
  have hsmul : coloredNoiseCov P Nrf N sigma Ap =
      (sigma ^ 2 : ℝ) • combiningGramBlock P Nrf N Ap := by
    ext i j; simp [coloredNoiseCov_def, Complex.real_smul]
  rw [hsmul]; exact (posSemidef_combiningGramBlock P Nrf N Ap).smul (sq_nonneg sigma)

/-- When $\sigma \neq 0$ and each $\mathbf{A}_p\mathbf{A}_p^H \succ 0$, the colored noise
covariance matrix $\mathbf{C}$ is positive definite. -/
theorem posDef_coloredNoiseCov {P Nrf N : ℕ} {sigma : ℝ} (hsigma : sigma ≠ 0)
    {Ap : Fin P → Matrix (Fin Nrf) (Fin N) ℂ}
    (hAp : ∀ p : Fin P, (Ap p * (Ap p)ᴴ).PosDef) :
    (coloredNoiseCov P Nrf N sigma Ap).PosDef := by
  have hsmul : coloredNoiseCov P Nrf N sigma Ap =
      (sigma ^ 2 : ℝ) • combiningGramBlock P Nrf N Ap := by
    ext i j; simp [coloredNoiseCov_def, Complex.real_smul]
  rw [hsmul]
  exact (posDef_combiningGramBlock hAp).smul (sq_pos_of_ne_zero hsigma)

/-- Pre-whitening matrix $\mathbf{D} = \mathbf{S}\bm{\Sigma}^{1/2}$ constructed from the
spectral decomposition $\mathbf{B} = \mathbf{S}\bm{\Sigma}\mathbf{S}^H$ of a Hermitian matrix
$\mathbf{B}$ (`\label{alg1}`, step 2). -/
noncomputable def preWhiteningMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.IsHermitian) : Matrix n n ℂ :=
  (hB.eigenvectorUnitary : Matrix n n ℂ) *
    Matrix.diagonal fun i => ((Real.sqrt (hB.eigenvalues i) : ℝ) : ℂ)

theorem preWhiteningMatrix_def {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.IsHermitian) :
    preWhiteningMatrix hB =
      (hB.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal fun i => ((Real.sqrt (hB.eigenvalues i) : ℝ) : ℂ) := by
  rfl

/-- When $\mathbf{B} \succ 0$, its pre-whitening matrix $\mathbf{D} = \mathbf{S}\bm{\Sigma}^{1/2}$
is invertible (`IsUnit D`). -/
theorem isUnit_preWhiteningMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.PosDef) :
    IsUnit (preWhiteningMatrix hB.isHermitian) := by
  rw [preWhiteningMatrix_def]
  refine IsUnit.mul (Units.isUnit (Unitary.toUnits hB.isHermitian.eigenvectorUnitary)) ?_
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  intro i _
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hB.eigenvalues_pos i)))

/-- Pre-whitening covariance identity (`scis_paper.tex:357`): for any positive-definite
$\mathbf{B} \succ 0$, $\mathbf{D} = \mathbf{S}\bm{\Sigma}^{1/2}$ satisfies
$\mathbf{D}^{-1} (\sigma^2 \mathbf{B}) \mathbf{D}^{-H} = \sigma^2 \mathbf{I}$. -/
theorem preWhitening_cov_eq_white {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.PosDef) (sigma : ℝ) :
    let D := preWhiteningMatrix hB.isHermitian
    D⁻¹ * (((sigma ^ 2 : ℝ) : ℂ) • B) * (D⁻¹)ᴴ = ((sigma ^ 2 : ℝ) : ℂ) • 1 := by
  intro D
  let hH := hB.isHermitian
  let S : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  let d : n → ℂ := fun i => ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ)
  let dinv : n → ℂ := fun i => ((Real.sqrt (hH.eigenvalues i))⁻¹ : ℝ)
  have hS_inv : S⁻¹ = star S := Matrix.inv_eq_right_inv (Unitary.coe_mul_star_self _)
  have hS_star_mul : star S * S = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hdiag_inv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal dinv := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij; dsimp [d, dinv]
      rw [← Complex.ofReal_mul,
        mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hB.eigenvalues_pos i))),
        Complex.ofReal_one]
    · rfl
  have hD_inv : D⁻¹ = Matrix.diagonal dinv * star S := by
    change (S * Matrix.diagonal d)⁻¹ = Matrix.diagonal dinv * star S
    rw [Matrix.mul_inv_rev, hdiag_inv, hS_inv]
  have hD_inv_star : (D⁻¹)ᴴ = S * Matrix.diagonal dinv := by
    rw [hD_inv, Matrix.conjTranspose_mul, ← Matrix.star_eq_conjTranspose, star_star,
      Matrix.diagonal_conjTranspose]
    congr 1; ext i j
    simp only [dinv, Matrix.diagonal_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  have hspec : B = S * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star S := by
    simpa [S, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  calc
    D⁻¹ * (((sigma ^ 2 : ℝ) : ℂ) • B) * (D⁻¹)ᴴ
        = ((sigma ^ 2 : ℝ) : ℂ) • (D⁻¹ * B * (D⁻¹)ᴴ) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = ((sigma ^ 2 : ℝ) : ℂ) •
          ((Matrix.diagonal dinv * star S) *
            (S * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star S) *
            (S * Matrix.diagonal dinv)) := by
          rw [hD_inv_star, hD_inv]; rw (occs := [1]) [hspec]
    _ = ((sigma ^ 2 : ℝ) : ℂ) •
          (Matrix.diagonal dinv * (star S * S) *
            Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
            (star S * S) * Matrix.diagonal dinv) := by simp only [Matrix.mul_assoc]
    _ = ((sigma ^ 2 : ℝ) : ℂ) •
          (Matrix.diagonal dinv * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
            Matrix.diagonal dinv) := by rw [hS_star_mul, Matrix.mul_one, Matrix.mul_one]
    _ = ((sigma ^ 2 : ℝ) : ℂ) • 1 := by
          congr 1; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply, Function.comp_apply]
          split_ifs with hij
          · subst hij
            have hpos := hB.eigenvalues_pos i
            have hsne : Real.sqrt (hH.eigenvalues i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
            have hsq : Real.sqrt (hH.eigenvalues i) * Real.sqrt (hH.eigenvalues i) =
                hH.eigenvalues i := Real.mul_self_sqrt (le_of_lt hpos)
            dsimp [dinv]
            rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
            congr 1; field_simp [hsne]; linarith
          · rfl

/-- White-noise covariance theorem for the pre-whitened uplink colored noise
(`scis_paper.tex:357`): when $\mathrm{diag}\{\mathbf{A}_1\mathbf{A}_1^H, \dots,
\mathbf{A}_P\mathbf{A}_P^H\} \succ 0$, pre-whitening $\mathbf{C}$ by $\mathbf{D}$ produces
isotropic white noise covariance $\mathbf{D}^{-1}\mathbf{C}\mathbf{D}^{-H} =
\sigma^2 \mathbf{I}$. -/
theorem coloredNoiseCov_preWhitened {P Nrf N : ℕ}
    {Ap : Fin P → Matrix (Fin Nrf) (Fin N) ℂ}
    (hGram : (combiningGramBlock P Nrf N Ap).PosDef) (sigma : ℝ) :
    let D := preWhiteningMatrix hGram.isHermitian
    D⁻¹ * coloredNoiseCov P Nrf N sigma Ap * (D⁻¹)ᴴ = ((sigma ^ 2 : ℝ) : ℂ) • 1 := by
  rw [coloredNoiseCov_def]; exact preWhitening_cov_eq_white hGram sigma

/-- Pre-whitened sensing dictionary $\bm{\Psi} = \mathbf{D}^{-1}\mathbf{A}\mathbf{W}$
(`scis_paper.tex:356`). -/
noncomputable def preWhitenedDict {P Nrf N K : ℕ}
    (D : Matrix (Fin P × Fin Nrf) (Fin P × Fin Nrf) ℂ)
    (A : Matrix (Fin P × Fin Nrf) (Fin N) ℂ) (W : Matrix (Fin N) (Fin K) ℂ) :
    Matrix (Fin P × Fin Nrf) (Fin K) ℂ :=
  D⁻¹ * A * W

/-- Pre-whitened received signal matrix $\bar{\mathbf{Y}} = \mathbf{D}^{-1}\mathbf{Y}$
(`\label{alg1}`, step 3). -/
noncomputable def preWhitenedReceivedSignal {P Nrf M : ℕ}
    (D : Matrix (Fin P × Fin Nrf) (Fin P × Fin Nrf) ℂ)
    (Y : Matrix (Fin P × Fin Nrf) (Fin M) ℂ) :
    Matrix (Fin P × Fin Nrf) (Fin M) ℂ :=
  D⁻¹ * Y

/-- Pre-whitened additive noise matrix $\bar{\mathbf{N}} = \mathbf{D}^{-1}\mathbf{N}$
(`scis_paper.tex:356`). -/
noncomputable def preWhitenedNoise {P Nrf M : ℕ}
    (D : Matrix (Fin P × Fin Nrf) (Fin P × Fin Nrf) ℂ)
    (Nmat : Matrix (Fin P × Fin Nrf) (Fin M) ℂ) :
    Matrix (Fin P × Fin Nrf) (Fin M) ℂ :=
  D⁻¹ * Nmat

/-- Linear observation equation after pre-whitening (`scis_paper.tex:355`):
$\bar{\mathbf{Y}} = \mathbf{D}^{-1}(\mathbf{A}\mathbf{W}\bar{\mathbf{H}} + \mathbf{N}) =
\bm{\Psi}\bar{\mathbf{H}} + \bar{\mathbf{N}}$. -/
theorem preWhitenedReceivedSignal_eq {P Nrf N K M : ℕ}
    (D : Matrix (Fin P × Fin Nrf) (Fin P × Fin Nrf) ℂ)
    (A : Matrix (Fin P × Fin Nrf) (Fin N) ℂ) (W : Matrix (Fin N) (Fin K) ℂ)
    (Hbar : Matrix (Fin K) (Fin M) ℂ) (Nmat : Matrix (Fin P × Fin Nrf) (Fin M) ℂ) :
    preWhitenedReceivedSignal D (A * W * Hbar + Nmat) =
      preWhitenedDict D A W * Hbar + preWhitenedNoise D Nmat := by
  simp only [preWhitenedReceivedSignal, preWhitenedDict, preWhitenedNoise,
    Matrix.mul_add, Matrix.mul_assoc]

/-! ### Bilinear Pattern Detection (BPD) Channel Estimation (`\label{alg1}`, Steps 4–17) -/

/-- Angle-domain linear pattern map
$\Gamma(n_a, m) = \arg\min_n \left|\bar{\theta}_n - \frac{f_m}{f_c}\bar{\theta}_{n_a}\right|$
(`\label{alg1}`, step 5; `scis_paper.tex:363`). -/
noncomputable def angleLinearPattern (Na M : ℕ) (fc B : ℝ) (ia : Fin Na) (m : Fin M) : Fin Na :=
  if hNa : 0 < Na then
    (Finset.exists_min_image (Finset.univ : Finset (Fin Na))
      (fun n => |polarSampleSinAngle Na n -
        (subcarrierFreq fc B M m / fc) * polarSampleSinAngle Na ia|)
      ⟨⟨0, hNa⟩, Finset.mem_univ _⟩).choose
  else
    ⟨0, absurd ia.pos hNa⟩

/-- Optimality specification of $\Gamma(n_a, m)$ (`\label{alg1}`, step 5). -/
theorem angleLinearPattern_spec (Na M : ℕ) (fc B : ℝ) (ia : Fin Na) (m : Fin M) (n : Fin Na) :
    |polarSampleSinAngle Na (angleLinearPattern Na M fc B ia m) -
      (subcarrierFreq fc B M m / fc) * polarSampleSinAngle Na ia| ≤
    |polarSampleSinAngle Na n -
      (subcarrierFreq fc B M m / fc) * polarSampleSinAngle Na ia| := by
  have hNa : 0 < Na := ia.pos
  have heq : angleLinearPattern Na M fc B ia m =
      (Finset.exists_min_image (Finset.univ : Finset (Fin Na))
        (fun k => |polarSampleSinAngle Na k -
          (subcarrierFreq fc B M m / fc) * polarSampleSinAngle Na ia|)
        ⟨⟨0, hNa⟩, Finset.mem_univ _⟩).choose := by
    dsimp [angleLinearPattern]; split_ifs; rfl
  rw [heq]
  exact (Finset.exists_min_image (Finset.univ : Finset (Fin Na))
    (fun k => |polarSampleSinAngle Na k -
      (subcarrierFreq fc B M m / fc) * polarSampleSinAngle Na ia|)
    ⟨⟨0, hNa⟩, Finset.mem_univ _⟩).choose_spec.2 n (Finset.mem_univ n)

/-- At the carrier frequency $f_m = f_c \neq 0$, $\Gamma(n_a, m) = n_a$. -/
theorem angleLinearPattern_eq_self_of_freq_eq {Na M : ℕ} {fc B : ℝ} (hfc : fc ≠ 0)
    (ia : Fin Na) {m : Fin M} (hm : subcarrierFreq fc B M m = fc) :
    angleLinearPattern Na M fc B ia m = ia := by
  have hspec := angleLinearPattern_spec Na M fc B ia m ia
  rw [hm, div_self hfc, one_mul, sub_self, abs_zero] at hspec
  have heq : polarSampleSinAngle Na (angleLinearPattern Na M fc B ia m) =
      polarSampleSinAngle Na ia :=
    sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hspec (abs_nonneg _)))
  have hNa_ne : (Na : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ia.pos)
  simp only [polarSampleSinAngle_def] at heq
  have hcast : ((angleLinearPattern Na M fc B ia m : Fin Na) : ℝ) = (ia : ℝ) := by
    have hmul := congrArg (· * (Na : ℝ)) heq
    rw [div_mul_cancel₀ _ hNa_ne, div_mul_cancel₀ _ hNa_ne] at hmul; linarith
  exact Fin.ext (Nat.cast_injective hcast)

/-- Sampled inverse-distance parameter
$\bar{\alpha}_{n_d} = \frac{\beta^2 \lambda_c n_d}{D^2}$ for `id : Fin Nd`
($n_d = \mathrm{id} + 1$, `scis_paper.tex:222`). -/
noncomputable def polarSampleAlpha (Nd : ℕ) (D beta lamc : ℝ) (id : Fin Nd) : ℝ :=
  beta ^ 2 * lamc * ((id : ℝ) + 1) / D ^ 2

theorem polarSampleAlpha_def (Nd : ℕ) (D beta lamc : ℝ) (id : Fin Nd) :
    polarSampleAlpha Nd D beta lamc id = beta ^ 2 * lamc * ((id : ℝ) + 1) / D ^ 2 := by
  rfl

/-- Algebraic consistency $\frac{\cos^2\bar{\vartheta}_{n_a}}{2 \bar{r}_{n_d, n_a}} =
\bar{\alpha}_{n_d}$ (`scis_paper.tex:222`). -/
theorem polarSampleDist_alpha_identity {Na Nd : ℕ} (hNa : 0 < Na) {D beta lamc : ℝ}
    (hD : D ≠ 0) (hbeta : beta ≠ 0) (hlamc : lamc ≠ 0) (id : Fin Nd)
    {ia : Fin Na} (hia : 0 < ia.val) :
    Real.cos (polarSampleAngle Na ia) ^ 2 /
      (2 * polarSampleDist Na Nd D beta lamc id ia) =
      polarSampleAlpha Nd D beta lamc id := by
  rw [polarSampleDist_def, polarSampleAlpha_def]
  have hcos_pos : 0 < Real.cos (polarSampleAngle Na ia) ^ 2 := by
    rw [cos_sq_polarSampleAngle hNa ia]
    have hNa_pos : (0 : ℝ) < (Na : ℝ) := Nat.cast_pos.mpr hNa
    have hia_pos : (0 : ℝ) < (ia : ℝ) := Nat.cast_pos.mpr hia
    have hmem := polarSampleSinAngle_mem_Ico hNa ia
    have h1 : 0 < 1 + polarSampleSinAngle Na ia := by
      rw [polarSampleSinAngle_def]
      have hgt : -1 < (2 * (ia : ℝ) - (Na : ℝ)) / (Na : ℝ) := by
        rw [lt_div_iff₀ hNa_pos]; linarith
      linarith
    have h2 : 0 < 1 - polarSampleSinAngle Na ia := by linarith [hmem.2]
    nlinarith
  have hcos_ne : Real.cos (polarSampleAngle Na ia) ^ 2 ≠ 0 := ne_of_gt hcos_pos
  have hcos_base_ne : Real.cos (polarSampleAngle Na ia) ≠ 0 := fun h => hcos_ne (by simp [h])
  have hid_ne : ((id : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hD, hbeta, hlamc, hcos_base_ne, hid_ne]

/-- Distance-domain linear pattern map
$\Lambda(n_d, m) = \arg\min_n \left|\bar{\alpha}_n - \frac{f_m}{f_c}\bar{\alpha}_{n_d}\right|$
(`\label{alg1}`, step 6; `scis_paper.tex:364`). -/
noncomputable def distLinearPattern (Nd M : ℕ) (fc B D beta lamc : ℝ)
    (id : Fin Nd) (m : Fin M) : Fin Nd :=
  if hNd : 0 < Nd then
    (Finset.exists_min_image (Finset.univ : Finset (Fin Nd))
      (fun n => |polarSampleAlpha Nd D beta lamc n -
        (subcarrierFreq fc B M m / fc) * polarSampleAlpha Nd D beta lamc id|)
      ⟨⟨0, hNd⟩, Finset.mem_univ _⟩).choose
  else
    ⟨0, absurd id.pos hNd⟩

/-- Optimality specification of $\Lambda(n_d, m)$ (`\label{alg1}`, step 6). -/
theorem distLinearPattern_spec (Nd M : ℕ) (fc B D beta lamc : ℝ)
    (id : Fin Nd) (m : Fin M) (n : Fin Nd) :
    |polarSampleAlpha Nd D beta lamc (distLinearPattern Nd M fc B D beta lamc id m) -
      (subcarrierFreq fc B M m / fc) * polarSampleAlpha Nd D beta lamc id| ≤
    |polarSampleAlpha Nd D beta lamc n -
      (subcarrierFreq fc B M m / fc) * polarSampleAlpha Nd D beta lamc id| := by
  have hNd : 0 < Nd := id.pos
  have heq : distLinearPattern Nd M fc B D beta lamc id m =
      (Finset.exists_min_image (Finset.univ : Finset (Fin Nd))
        (fun k => |polarSampleAlpha Nd D beta lamc k -
          (subcarrierFreq fc B M m / fc) * polarSampleAlpha Nd D beta lamc id|)
        ⟨⟨0, hNd⟩, Finset.mem_univ _⟩).choose := by
    dsimp [distLinearPattern]; split_ifs; rfl
  rw [heq]
  exact (Finset.exists_min_image (Finset.univ : Finset (Fin Nd))
    (fun k => |polarSampleAlpha Nd D beta lamc k -
      (subcarrierFreq fc B M m / fc) * polarSampleAlpha Nd D beta lamc id|)
    ⟨⟨0, hNd⟩, Finset.mem_univ _⟩).choose_spec.2 n (Finset.mem_univ n)

/-- At the carrier frequency $f_m = f_c \neq 0$ (with $D, \beta, \lambda_c \neq 0$),
$\Lambda(n_d, m) = n_d$. -/
theorem distLinearPattern_eq_self_of_freq_eq {Nd M : ℕ} {fc B D beta lamc : ℝ}
    (hfc : fc ≠ 0) (hD : D ≠ 0) (hbeta : beta ≠ 0) (hlamc : lamc ≠ 0)
    (id : Fin Nd) {m : Fin M} (hm : subcarrierFreq fc B M m = fc) :
    distLinearPattern Nd M fc B D beta lamc id m = id := by
  have hspec := distLinearPattern_spec Nd M fc B D beta lamc id m id
  rw [hm, div_self hfc, one_mul, sub_self, abs_zero] at hspec
  have heq : polarSampleAlpha Nd D beta lamc (distLinearPattern Nd M fc B D beta lamc id m) =
      polarSampleAlpha Nd D beta lamc id :=
    sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hspec (abs_nonneg _)))
  simp only [polarSampleAlpha_def] at heq
  have hden_ne : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have hnum_ne : beta ^ 2 * lamc ≠ 0 := mul_ne_zero (pow_ne_zero 2 hbeta) hlamc
  have hmul := congrArg (· * D ^ 2) heq
  rw [div_mul_cancel₀ _ hden_ne, div_mul_cancel₀ _ hden_ne] at hmul
  have hcast : ((distLinearPattern Nd M fc B D beta lamc id m : Fin Nd) : ℝ) = (id : ℝ) := by
    have hdiv := mul_left_cancel₀ hnum_ne hmul; linarith
  exact Fin.ext (Nat.cast_injective hcast)

/-- Residual correlation matrix $\mathbf{U} = \bm{\Psi}^H \mathbf{R} \in
\mathbb{C}^{N_a N_d \times M}$ (`\label{alg1}`, step 8). -/
def bpdCorrelationMatrix {P Nrf Na Nd M : ℕ}
    (Psi : Matrix (Fin P × Fin Nrf) (Fin (Na * Nd)) ℂ)
    (R : Matrix (Fin P × Fin Nrf) (Fin M) ℂ) : Matrix (Fin (Na * Nd)) (Fin M) ℂ :=
  Psiᴴ * R

theorem bpdCorrelationMatrix_def {P Nrf Na Nd M : ℕ}
    (Psi : Matrix (Fin P × Fin Nrf) (Fin (Na * Nd)) ℂ)
    (R : Matrix (Fin P × Fin Nrf) (Fin M) ℂ) :
    bpdCorrelationMatrix Psi R = Psiᴴ * R := by rfl

/-- Accumulated power along the bilinear trajectory
$X(n_a, n_d) = \sum_{m=0}^{M-1} \|u_m((\Lambda(n_d, m) - 1) N_a + \Gamma(n_a, m))\|^2$
(`\label{alg1}`, step 9). -/
noncomputable def bpdPatternPower {Na Nd M : ℕ}
    (Gamma : Fin Na → Fin M → Fin Na) (Lambda : Fin Nd → Fin M → Fin Nd)
    (U : Matrix (Fin (Na * Nd)) (Fin M) ℂ) (ia : Fin Na) (id : Fin Nd) : ℝ :=
  ∑ m : Fin M, ‖U (polarFlatIndex Na Nd (Lambda id m, Gamma ia m)) m‖ ^ 2

theorem bpdPatternPower_nonneg {Na Nd M : ℕ}
    (Gamma : Fin Na → Fin M → Fin Na) (Lambda : Fin Nd → Fin M → Fin Nd)
    (U : Matrix (Fin (Na * Nd)) (Fin M) ℂ) (ia : Fin Na) (id : Fin Nd) :
    0 ≤ bpdPatternPower Gamma Lambda U ia id :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Greedy support selection $(n_{a,l}^\star, n_{d,l}^\star) = \arg\max_{(n_a, n_d)} X(n_a, n_d)$
(`\label{alg1}`, step 9). -/
noncomputable def bpdSelectSupport {Na Nd M : ℕ} (hNa : 0 < Na) (hNd : 0 < Nd)
    (Gamma : Fin Na → Fin M → Fin Na) (Lambda : Fin Nd → Fin M → Fin Nd)
    (U : Matrix (Fin (Na * Nd)) (Fin M) ℂ) : Fin Na × Fin Nd :=
  (Finset.exists_max_image (Finset.univ : Finset (Fin Na × Fin Nd))
    (fun p => bpdPatternPower Gamma Lambda U p.1 p.2)
    ⟨(⟨0, hNa⟩, ⟨0, hNd⟩), Finset.mem_univ _⟩).choose

/-- Optimality specification of `bpdSelectSupport` (`\label{alg1}`, step 9). -/
theorem bpdSelectSupport_spec {Na Nd M : ℕ} (hNa : 0 < Na) (hNd : 0 < Nd)
    (Gamma : Fin Na → Fin M → Fin Na) (Lambda : Fin Nd → Fin M → Fin Nd)
    (U : Matrix (Fin (Na * Nd)) (Fin M) ℂ) (ia : Fin Na) (id : Fin Nd) :
    bpdPatternPower Gamma Lambda U ia id ≤
      bpdPatternPower Gamma Lambda U
        (bpdSelectSupport hNa hNd Gamma Lambda U).1
        (bpdSelectSupport hNa hNd Gamma Lambda U).2 :=
  (Finset.exists_max_image (Finset.univ : Finset (Fin Na × Fin Nd))
    (fun p => bpdPatternPower Gamma Lambda U p.1 p.2)
    ⟨(⟨0, hNa⟩, ⟨0, hNd⟩), Finset.mem_univ _⟩).choose_spec.2 (ia, id) (Finset.mem_univ (ia, id))

/-- Subcarrier-$m$ flattened support set
$\Upsilon_m = \{ (\Lambda(n_d, m) - 1) N_a + \Gamma(n_a, m) \mid (n_a, n_d) \in \Upsilon \}$
(`\label{alg1}`, step 12). -/
def subcarrierSupport {Na Nd M : ℕ}
    (Gamma : Fin Na → Fin M → Fin Na) (Lambda : Fin Nd → Fin M → Fin Nd)
    (Upsilon : Finset (Fin Na × Fin Nd)) (m : Fin M) : Finset (Fin (Na * Nd)) :=
  Upsilon.image fun p => polarFlatIndex Na Nd (Lambda p.2 m, Gamma p.1 m)

theorem card_subcarrierSupport_le {Na Nd M : ℕ}
    (Gamma : Fin Na → Fin M → Fin Na) (Lambda : Fin Nd → Fin M → Fin Nd)
    (Upsilon : Finset (Fin Na × Fin Nd)) (m : Fin M) :
    (subcarrierSupport Gamma Lambda Upsilon m).card ≤ Upsilon.card :=
  Finset.card_image_le

/-- Column submatrix $\bm{\Psi}(:, \Upsilon_m)$ formed by restricting $\bm{\Psi}$ to columns
indexed by $S \subseteq \{0, \dots, K - 1\}$ (`scis_paper.tex:387`). -/
def restrictedDict {P Nrf K : ℕ}
    (Psi : Matrix (Fin P × Fin Nrf) (Fin K) ℂ) (S : Finset (Fin K)) :
    Matrix (Fin P × Fin Nrf) {x : Fin K // x ∈ S} ℂ :=
  Psi.submatrix id Subtype.val

/-- Restricted least-squares polar channel estimate at subcarrier $m$
(`\label{alg1}`, step 13; `scis_paper.tex:385`):
$\hat{\bar{\mathbf{h}}}_m = \mathbf{0}_{N_a N_d \times 1}$,
$\hat{\bar{\mathbf{h}}}_m(\Upsilon_m) = \bm{\Psi}^{\dagger}(:, \Upsilon_m)\bar{\mathbf{y}}_m$. -/
noncomputable def subcarrierRestrictedLS {P Nrf K : ℕ}
    (Psi : Matrix (Fin P × Fin Nrf) (Fin K) ℂ) (S : Finset (Fin K))
    (ym : Fin P × Fin Nrf → ℂ) : Fin K → ℂ :=
  fun j => if hj : j ∈ S then ((restrictedDict Psi S).pinv *ᵥ ym) ⟨j, hj⟩ else 0

/-- Entries outside the active subcarrier support $S$ are zero (`\label{alg1}`, step 13). -/
theorem subcarrierRestrictedLS_eq_zero_of_notMem {P Nrf K : ℕ}
    (Psi : Matrix (Fin P × Fin Nrf) (Fin K) ℂ) (S : Finset (Fin K))
    (ym : Fin P × Fin Nrf → ℂ) {j : Fin K} (hj : j ∉ S) :
    subcarrierRestrictedLS Psi S ym j = 0 :=
  dite_eq_right_iff.mpr fun h => absurd h hj

/-- Matrix-vector product identity
$\bm{\Psi} \hat{\bar{\mathbf{h}}}_m = \bm{\Psi}(:, \Upsilon_m)
\bm{\Psi}^{\dagger}(:, \Upsilon_m) \bar{\mathbf{y}}_m$. -/
theorem subcarrierRestrictedLS_mulVec_eq {P Nrf K : ℕ}
    (Psi : Matrix (Fin P × Fin Nrf) (Fin K) ℂ) (S : Finset (Fin K))
    (ym : Fin P × Fin Nrf → ℂ) :
    Psi *ᵥ subcarrierRestrictedLS Psi S ym =
      restrictedDict Psi S *ᵥ ((restrictedDict Psi S).pinv *ᵥ ym) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, subcarrierRestrictedLS, restrictedDict,
    Matrix.submatrix_apply, id_eq, mul_dite, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · calc
      ∑ x ∈ S, (if hj : x ∈ S then Psi i x * ((Psi.submatrix id Subtype.val).pinv *ᵥ ym) ⟨x, hj⟩
          else 0)
          = ∑ x ∈ S.attach, Psi i x.1 * ((Psi.submatrix id Subtype.val).pinv *ᵥ ym) x := by
            rw [← Finset.sum_attach S]
            refine Finset.sum_congr rfl fun x _ => ?_
            split_ifs with hx
            · rfl
            · exact absurd x.2 hx
      _ = ∑ x : {x : Fin K // x ∈ S},
            Psi i x.1 * ((Psi.submatrix id Subtype.val).pinv *ᵥ ym) x := by
            refine Finset.sum_bij (fun x _ => x) (fun x _ => Finset.mem_univ x)
              (fun _ _ _ _ h => h) (fun x _ => ⟨x, Finset.mem_attach S x, rfl⟩) (fun _ _ => rfl)
  · intro x _ hxS; rw [dite_eq_right_iff.mpr fun h => absurd h hxS]

/-- **Normal equation / residual orthogonality** for the restricted least-squares step
(`\label{alg1}`, step 13):
$\bm{\Psi}^H(:, \Upsilon_m) (\bar{\mathbf{y}}_m - \bm{\Psi} \hat{\bar{\mathbf{h}}}_m) =
\mathbf{0}$. -/
theorem subcarrierRestrictedLS_residual_orthogonal {P Nrf K : ℕ}
    (Psi : Matrix (Fin P × Fin Nrf) (Fin K) ℂ) (S : Finset (Fin K))
    (ym : Fin P × Fin Nrf → ℂ) :
    (restrictedDict Psi S)ᴴ *ᵥ (ym - Psi *ᵥ subcarrierRestrictedLS Psi S ym) = 0 := by
  rw [subcarrierRestrictedLS_mulVec_eq, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    Matrix.conjTranspose_mul_self_mulVec_pinv, sub_self]

/-- **Exact noiseless sparse recovery on support $S$**: if $\mathbf{h}_{\mathrm{true}}$ is
supported on $S$ and $\bm{\Psi}(:, S)$ has full column rank (`Injective mulVec`), then
$\bm{\Psi}^{\dagger}(:, S)(\bm{\Psi}\mathbf{h}_{\mathrm{true}}) = \mathbf{h}_{\mathrm{true}}$. -/
theorem subcarrierRestrictedLS_exact_of_support {P Nrf K : ℕ}
    (Psi : Matrix (Fin P × Fin Nrf) (Fin K) ℂ) (S : Finset (Fin K)) (h_true : Fin K → ℂ)
    (hsupp : ∀ j : Fin K, j ∉ S → h_true j = 0)
    (hinj : Function.Injective (restrictedDict Psi S).mulVec) :
    subcarrierRestrictedLS Psi S (Psi *ᵥ h_true) = h_true := by
  let PsiS := restrictedDict Psi S
  let hS : {x : Fin K // x ∈ S} → ℂ := fun j => h_true j.1
  have hmul : Psi *ᵥ h_true = PsiS *ᵥ hS := by
    ext i
    simp only [Matrix.mulVec, dotProduct, PsiS, hS, restrictedDict, Matrix.submatrix_apply, id_eq]
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_bij (fun (j : Fin K) (hj : j ∈ S) => (⟨j, hj⟩ : {x : Fin K // x ∈ S}))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun ⟨j, hj⟩ _ => ⟨j, hj, rfl⟩) (fun _ _ => rfl)
    · intro j _ hjS; rw [hsupp j hjS, mul_zero]
  have hpinv : PsiS.pinv = (PsiSᴴ * PsiS)⁻¹ * PsiSᴴ :=
    Matrix.pinv_eq_of_mulVec_injective hinj
  have hunit : IsUnit (PsiSᴴ * PsiS) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective PsiS).mpr hinj
  have hrec : PsiS.pinv *ᵥ (PsiS *ᵥ hS) = hS := by
    rw [hpinv, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
      Matrix.one_mulVec]
  ext j
  by_cases hj : j ∈ S
  · have hval : subcarrierRestrictedLS Psi S (Psi *ᵥ h_true) j =
        (PsiS.pinv *ᵥ (Psi *ᵥ h_true)) ⟨j, hj⟩ := by
      dsimp [subcarrierRestrictedLS]; split_ifs; rfl
    rw [hval, hmul, hrec]
  · rw [subcarrierRestrictedLS_eq_zero_of_notMem Psi S (Psi *ᵥ h_true) hj, hsupp j hj]

/-- State of the bilinear pattern detection (BPD) greedy pursuit algorithm. -/
structure BPDState (P Nrf Na Nd M : ℕ) where
  /-- Detected angle-distance support set $\Upsilon$ at carrier frequency $f_c$. -/
  support : Finset (Fin Na × Fin Nd)
  /-- Current polar-domain channel estimate
  $\hat{\bar{\mathbf{H}}} = [\hat{\bar{\mathbf{h}}}_0, \dots, \hat{\bar{\mathbf{h}}}_{M-1}]$. -/
  polarEst : Matrix (Fin (Na * Nd)) (Fin M) ℂ
  /-- Current residual matrix
  $\mathbf{R} = \bar{\mathbf{Y}} - \bm{\Psi}\hat{\bar{\mathbf{H}}}$. -/
  residual : Matrix (Fin P × Fin Nrf) (Fin M) ℂ

/-- Initialization of BPD (`\label{alg1}`, step 4):
$\mathbf{R} = \bar{\mathbf{Y}}$ and $\Upsilon = \emptyset$. -/
def bpdInitState {P Nrf Na Nd M : ℕ}
    (Ybar : Matrix (Fin P × Fin Nrf) (Fin M) ℂ) : BPDState P Nrf Na Nd M where
  support := ∅
  polarEst := 0
  residual := Ybar

/-- Single greedy iteration of BPD (`\label{alg1}`, steps 8–15). -/
noncomputable def bpdStep {P Nrf Na Nd M : ℕ}
    (hNa : 0 < Na) (hNd : 0 < Nd)
    (Gamma : Fin Na → Fin M → Fin Na) (Lambda : Fin Nd → Fin M → Fin Nd)
    (Psi : Matrix (Fin P × Fin Nrf) (Fin (Na * Nd)) ℂ)
    (Ybar : Matrix (Fin P × Fin Nrf) (Fin M) ℂ)
    (st : BPDState P Nrf Na Nd M) : BPDState P Nrf Na Nd M :=
  let U := bpdCorrelationMatrix Psi st.residual
  let idxStar := bpdSelectSupport hNa hNd Gamma Lambda U
  let support' := insert idxStar st.support
  let HbarEst' : Matrix (Fin (Na * Nd)) (Fin M) ℂ :=
    Matrix.of fun k m =>
      subcarrierRestrictedLS Psi (subcarrierSupport Gamma Lambda support' m)
        (fun i => Ybar i m) k
  { support := support', polarEst := HbarEst', residual := Ybar - Psi * HbarEst' }

/-- $\hat{L}$-iteration BPD recursion (`\label{alg1}`, steps 4–16). -/
noncomputable def bpdIterate {P Nrf Na Nd M : ℕ}
    (hNa : 0 < Na) (hNd : 0 < Nd)
    (Gamma : Fin Na → Fin M → Fin Na) (Lambda : Fin Nd → Fin M → Fin Nd)
    (Psi : Matrix (Fin P × Fin Nrf) (Fin (Na * Nd)) ℂ)
    (Ybar : Matrix (Fin P × Fin Nrf) (Fin M) ℂ) : ℕ → BPDState P Nrf Na Nd M
  | 0 => bpdInitState Ybar
  | l + 1 => bpdStep hNa hNd Gamma Lambda Psi Ybar (bpdIterate hNa hNd Gamma Lambda Psi Ybar l)

/-- Final antenna-domain wideband channel estimate
$\hat{\mathbf{H}} = \mathbf{W}[\hat{\bar{\mathbf{h}}}_0, \dots, \hat{\bar{\mathbf{h}}}_{M-1}]$
(`\label{alg1}`, step 17). -/
noncomputable def bpdChannelEstimate {P Nrf N Na Nd M : ℕ}
    (hNa : 0 < Na) (hNd : 0 < Nd) (W : Matrix (Fin N) (Fin (Na * Nd)) ℂ)
    (Gamma : Fin Na → Fin M → Fin Na) (Lambda : Fin Nd → Fin M → Fin Nd)
    (Psi : Matrix (Fin P × Fin Nrf) (Fin (Na * Nd)) ℂ)
    (Ybar : Matrix (Fin P × Fin Nrf) (Fin M) ℂ) (Lhat : ℕ) : Matrix (Fin N) (Fin M) ℂ :=
  W * (bpdIterate hNa hNd Gamma Lambda Psi Ybar Lhat).polarEst

/-- After $l$ iterations of BPD, the carrier-frequency support set has cardinality at most $l$. -/
theorem bpdIterate_support_card_le {P Nrf Na Nd M : ℕ}
    (hNa : 0 < Na) (hNd : 0 < Nd)
    (Gamma : Fin Na → Fin M → Fin Na) (Lambda : Fin Nd → Fin M → Fin Nd)
    (Psi : Matrix (Fin P × Fin Nrf) (Fin (Na * Nd)) ℂ)
    (Ybar : Matrix (Fin P × Fin Nrf) (Fin M) ℂ) (l : ℕ) :
    (bpdIterate hNa hNd Gamma Lambda Psi Ybar l).support.card ≤ l := by
  induction l with
  | zero => simp [bpdIterate, bpdInitState]
  | succ l ih =>
    simp only [bpdIterate, bpdStep]
    exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ih)

/-- Residual invariant
$\mathbf{R}^{(l)} = \bar{\mathbf{Y}} - \bm{\Psi}\hat{\bar{\mathbf{H}}}^{(l)}$ for $l \ge 0$. -/
theorem bpdIterate_residual_eq {P Nrf Na Nd M : ℕ}
    (hNa : 0 < Na) (hNd : 0 < Nd)
    (Gamma : Fin Na → Fin M → Fin Na) (Lambda : Fin Nd → Fin M → Fin Nd)
    (Psi : Matrix (Fin P × Fin Nrf) (Fin (Na * Nd)) ℂ)
    (Ybar : Matrix (Fin P × Fin Nrf) (Fin M) ℂ) (l : ℕ) :
    (bpdIterate hNa hNd Gamma Lambda Psi Ybar l).residual =
      Ybar - Psi * (bpdIterate hNa hNd Gamma Lambda Psi Ybar l).polarEst := by
  cases l with
  | zero => simp [bpdIterate, bpdInitState]
  | succ l => rfl

/-- At every iteration $l + 1 \ge 1$ and subcarrier $m$, the residual column $\mathbf{r}_m$ is
orthogonal to all active columns $\bm{\Psi}(:, \Upsilon_m)$ (`\label{alg1}`, steps 13–15). -/
theorem bpdIterate_residual_orthogonal {P Nrf Na Nd M : ℕ}
    (hNa : 0 < Na) (hNd : 0 < Nd)
    (Gamma : Fin Na → Fin M → Fin Na) (Lambda : Fin Nd → Fin M → Fin Nd)
    (Psi : Matrix (Fin P × Fin Nrf) (Fin (Na * Nd)) ℂ)
    (Ybar : Matrix (Fin P × Fin Nrf) (Fin M) ℂ) (l : ℕ) (m : Fin M) :
    let st := bpdIterate hNa hNd Gamma Lambda Psi Ybar (l + 1)
    (restrictedDict Psi (subcarrierSupport Gamma Lambda st.support m))ᴴ *ᵥ
      (fun i => st.residual i m) = 0 := by
  intro st
  have hcol : (fun i => st.residual i m) =
      (fun i => Ybar i m) -
        Psi *ᵥ subcarrierRestrictedLS Psi (subcarrierSupport Gamma Lambda st.support m)
          (fun i => Ybar i m) := by
    ext i
    simp [st, bpdIterate, bpdStep, Matrix.sub_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol]
  exact subcarrierRestrictedLS_residual_orthogonal Psi
    (subcarrierSupport Gamma Lambda st.support m) (fun i => Ybar i m)

/-- **Exact noiseless single-path recovery** of BPD (`\label{alg1}`, $\hat{L} = 1$): when
$\bar{\mathbf{Y}} = \bm{\Psi}\bar{\mathbf{H}}_{\mathrm{true}}$,
$\bm{\Psi}^H\bm{\Psi} = \mathbf{I}$,
and $\bar{\mathbf{H}}_{\mathrm{true}}$ is supported on the bilinear trajectory of
$(n_{a,0}, n_{d,0})$ with nonzero total energy and no trajectory collision from other grid points,
one iteration of BPD recovers $\hat{\bar{\mathbf{H}}} = \bar{\mathbf{H}}_{\mathrm{true}}$ and
$\hat{\mathbf{H}} = \mathbf{W}\bar{\mathbf{H}}_{\mathrm{true}}$ identically. -/
theorem bpdChannelEstimate_exact_single_path {P Nrf N Na Nd M : ℕ}
    (hNa : 0 < Na) (hNd : 0 < Nd) (W : Matrix (Fin N) (Fin (Na * Nd)) ℂ)
    (Gamma : Fin Na → Fin M → Fin Na) (Lambda : Fin Nd → Fin M → Fin Nd)
    (Psi : Matrix (Fin P × Fin Nrf) (Fin (Na * Nd)) ℂ) (hOrtho : Psiᴴ * Psi = 1)
    (Hbar_true : Matrix (Fin (Na * Nd)) (Fin M) ℂ) (ia₀ : Fin Na) (id₀ : Fin Nd)
    (hsupp : ∀ (k : Fin (Na * Nd)) (m : Fin M),
      k ≠ polarFlatIndex Na Nd (Lambda id₀ m, Gamma ia₀ m) → Hbar_true k m = 0)
    (hnz : ∃ m : Fin M, Hbar_true (polarFlatIndex Na Nd (Lambda id₀ m, Gamma ia₀ m)) m ≠ 0)
    (hdisj : ∀ (ia : Fin Na) (id : Fin Nd) (m : Fin M),
      (ia, id) ≠ (ia₀, id₀) →
        polarFlatIndex Na Nd (Lambda id m, Gamma ia m) ≠
          polarFlatIndex Na Nd (Lambda id₀ m, Gamma ia₀ m)) :
    bpdChannelEstimate hNa hNd W Gamma Lambda Psi (Psi * Hbar_true) 1 = W * Hbar_true := by
  have hU : bpdCorrelationMatrix Psi (Psi * Hbar_true) = Hbar_true := by
    rw [bpdCorrelationMatrix_def, ← Matrix.mul_assoc, hOrtho, Matrix.one_mul]
  have hpow_pos : 0 < bpdPatternPower Gamma Lambda Hbar_true ia₀ id₀ := by
    rcases hnz with ⟨m₀, hm₀⟩
    refine Finset.sum_pos' (fun m _ => sq_nonneg _) ⟨m₀, Finset.mem_univ m₀, ?_⟩
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hm₀)
  have hpow_zero : ∀ (ia : Fin Na) (id : Fin Nd), (ia, id) ≠ (ia₀, id₀) →
      bpdPatternPower Gamma Lambda Hbar_true ia id = 0 := by
    intro ia id hne
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [hsupp _ m (hdisj ia id m hne), norm_zero, sq, mul_zero]
  have hsel : bpdSelectSupport hNa hNd Gamma Lambda
      (bpdCorrelationMatrix Psi (Psi * Hbar_true)) = (ia₀, id₀) := by
    rw [hU]; by_contra hne
    have hmax := bpdSelectSupport_spec hNa hNd Gamma Lambda Hbar_true ia₀ id₀
    have h0 := hpow_zero (bpdSelectSupport hNa hNd Gamma Lambda Hbar_true).1
      (bpdSelectSupport hNa hNd Gamma Lambda Hbar_true).2 hne
    linarith
  have hHbar :
      (bpdIterate hNa hNd Gamma Lambda Psi (Psi * Hbar_true) 1).polarEst = Hbar_true := by
    ext k m
    have hentry : (bpdIterate hNa hNd Gamma Lambda Psi (Psi * Hbar_true) 1).polarEst k m =
        subcarrierRestrictedLS Psi
          (subcarrierSupport Gamma Lambda
            (insert (bpdSelectSupport hNa hNd Gamma Lambda
              (bpdCorrelationMatrix Psi (Psi * Hbar_true))) ∅) m)
          (fun i => (Psi * Hbar_true) i m) k := rfl
    rw [hentry, hsel, Finset.insert_empty]
    have hcolY : (fun i => (Psi * Hbar_true) i m) = Psi *ᵥ (fun r => Hbar_true r m) := by
      ext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hcolY]
    have hsub : subcarrierSupport Gamma Lambda ({(ia₀, id₀)} : Finset (Fin Na × Fin Nd)) m =
        {polarFlatIndex Na Nd (Lambda id₀ m, Gamma ia₀ m)} := by simp [subcarrierSupport]
    have hinj : Function.Injective (restrictedDict Psi
        (subcarrierSupport Gamma Lambda ({(ia₀, id₀)} : Finset (Fin Na × Fin Nd)) m)).mulVec := by
      rw [← Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective]
      have hgram1 : (restrictedDict Psi
          (subcarrierSupport Gamma Lambda ({(ia₀, id₀)} : Finset (Fin Na × Fin Nd)) m))ᴴ *
          restrictedDict Psi
            (subcarrierSupport Gamma Lambda ({(ia₀, id₀)} : Finset (Fin Na × Fin Nd)) m) = 1 := by
        ext a b
        have hdot := congrFun (congrFun hOrtho a.1) b.1
        calc
          ((restrictedDict Psi
              (subcarrierSupport Gamma Lambda ({(ia₀, id₀)} : Finset (Fin Na × Fin Nd)) m))ᴴ *
              restrictedDict Psi
                (subcarrierSupport Gamma Lambda ({(ia₀, id₀)} : Finset (Fin Na × Fin Nd)) m))
              a b
              = (Psiᴴ * Psi) a.1 b.1 := by
                simp only [restrictedDict, Matrix.mul_apply, Matrix.conjTranspose_apply,
                  Matrix.submatrix_apply, id_eq]
          _ = (1 : Matrix (Fin (Na * Nd)) (Fin (Na * Nd)) ℂ) a.1 b.1 := hdot
          _ = (1 : Matrix {x // x ∈ subcarrierSupport Gamma Lambda
                ({(ia₀, id₀)} : Finset (Fin Na × Fin Nd)) m}
                {x // x ∈ subcarrierSupport Gamma Lambda
                ({(ia₀, id₀)} : Finset (Fin Na × Fin Nd)) m} ℂ) a b := by
                simp only [Matrix.one_apply, Subtype.ext_iff]
      rw [hgram1]; exact isUnit_one
    exact congrFun
      (subcarrierRestrictedLS_exact_of_support Psi _ (fun r => Hbar_true r m)
        (fun r hr => hsupp r m (by simpa [hsub] using hr)) hinj) k
  rw [bpdChannelEstimate, hHbar]

/-! ### Computational Complexity and Section 4 NMSE -/

/-- Step 8 complex multiplication count $\mathcal{O}(N_a N_d P N_{\mathrm{RF}} M)$ per iteration
(`scis_paper.tex:425`). -/
def bpdStep8Ops (Na Nd P Nrf M : ℕ) : ℕ := Na * Nd * P * Nrf * M

/-- Step 9 complex multiplication count $\mathcal{O}(N_a N_d M)$ per iteration
(`scis_paper.tex:427`). -/
def bpdStep9Ops (Na Nd M : ℕ) : ℕ := Na * Nd * M

/-- Step 13 restricted pseudoinverse complex multiplication count
$M (2 l^2 P N_{\mathrm{RF}} + l^3)$ at iteration $l$ (`scis_paper.tex:430-431`). -/
def bpdStep13Ops (l P Nrf M : ℕ) : ℕ := M * (2 * l ^ 2 * P * Nrf + l ^ 3)

/-- Step 15 residual update complex multiplication count $P N_{\mathrm{RF}} l M$ at iteration $l$
(`scis_paper.tex:433`). -/
def bpdStep15Ops (l P Nrf M : ℕ) : ℕ := P * Nrf * l * M

/-- Total complex multiplications of the $\hat{L}$-iteration BPD algorithm
(`scis_paper.tex:435-439`). -/
def bpdTotalOps (Lhat Na Nd P Nrf M : ℕ) : ℕ :=
  ∑ k ∈ Finset.range Lhat,
    let l := k + 1
    bpdStep8Ops Na Nd P Nrf M + bpdStep9Ops Na Nd M +
      bpdStep13Ops l P Nrf M + bpdStep15Ops l P Nrf M

private lemma sum_range_succ_linear (n : ℕ) :
    2 * ∑ k ∈ Finset.range n, (k + 1) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Nat.mul_add, ih]; ring

private lemma sum_range_succ_sq (n : ℕ) :
    6 * ∑ k ∈ Finset.range n, (k + 1) ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Nat.mul_add, ih]; ring

private lemma sum_range_succ_cube (n : ℕ) :
    4 * ∑ k ∈ Finset.range n, (k + 1) ^ 3 = n ^ 2 * (n + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Nat.mul_add, ih]; ring

/-- Exact closed-form polynomial formula for `12 * bpdTotalOps` across $\hat{L}$ iterations
(`scis_paper.tex:435-439`). -/
theorem bpdTotalOps_closedForm (Lhat Na Nd P Nrf M : ℕ) :
    12 * bpdTotalOps Lhat Na Nd P Nrf M =
      12 * Lhat * Na * Nd * P * Nrf * M + 12 * Lhat * Na * Nd * M +
        M * (4 * Lhat * (Lhat + 1) * (2 * Lhat + 1) * P * Nrf +
          3 * Lhat ^ 2 * (Lhat + 1) ^ 2) +
        6 * Lhat * (Lhat + 1) * P * Nrf * M := by
  simp only [bpdTotalOps, bpdStep8Ops, bpdStep9Ops, bpdStep13Ops, bpdStep15Ops]
  have h1 : ∑ k ∈ Finset.range Lhat,
      (Na * Nd * P * Nrf * M + Na * Nd * M +
        M * (2 * (k + 1) ^ 2 * P * Nrf + (k + 1) ^ 3) + P * Nrf * (k + 1) * M) =
      Lhat * (Na * Nd * P * Nrf * M) + Lhat * (Na * Nd * M) +
        2 * M * P * Nrf * (∑ k ∈ Finset.range Lhat, (k + 1) ^ 2) +
        M * (∑ k ∈ Finset.range Lhat, (k + 1) ^ 3) +
        P * Nrf * M * (∑ k ∈ Finset.range Lhat, (k + 1)) := by
    induction Lhat with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ]
      ring
  rw [h1]
  have hlin := sum_range_succ_linear Lhat
  have hsq := sum_range_succ_sq Lhat
  have hcub := sum_range_succ_cube Lhat
  calc
    12 * (Lhat * (Na * Nd * P * Nrf * M) + Lhat * (Na * Nd * M) +
        2 * M * P * Nrf * (∑ k ∈ Finset.range Lhat, (k + 1) ^ 2) +
        M * (∑ k ∈ Finset.range Lhat, (k + 1) ^ 3) +
        P * Nrf * M * (∑ k ∈ Finset.range Lhat, (k + 1)))
        = 12 * Lhat * Na * Nd * P * Nrf * M + 12 * Lhat * Na * Nd * M +
          4 * M * P * Nrf * (6 * ∑ k ∈ Finset.range Lhat, (k + 1) ^ 2) +
          3 * M * (4 * ∑ k ∈ Finset.range Lhat, (k + 1) ^ 3) +
          6 * P * Nrf * M * (2 * ∑ k ∈ Finset.range Lhat, (k + 1)) := by ring
    _ = 12 * Lhat * Na * Nd * P * Nrf * M + 12 * Lhat * Na * Nd * M +
          4 * M * P * Nrf * (Lhat * (Lhat + 1) * (2 * Lhat + 1)) +
          3 * M * (Lhat ^ 2 * (Lhat + 1) ^ 2) +
          6 * P * Nrf * M * (Lhat * (Lhat + 1)) := by rw [hsq, hcub, hlin]
    _ = 12 * Lhat * Na * Nd * P * Nrf * M + 12 * Lhat * Na * Nd * M +
          M * (4 * Lhat * (Lhat + 1) * (2 * Lhat + 1) * P * Nrf +
            3 * Lhat ^ 2 * (Lhat + 1) ^ 2) +
          6 * Lhat * (Lhat + 1) * P * Nrf * M := by ring

/-- Unconstrained asymptotic complexity upper bound from summing the Step 13 per-iteration count
$\mathcal{O}(M(l^2 P N_{\mathrm{RF}} + l^3))$ (`scis_paper.tex:431`) over $l = 1, \dots, \hat{L}$
without assuming $\hat{L} \le P N_{\mathrm{RF}}$:
$\mathcal{O}(\hat{L} N_a N_d P N_{\mathrm{RF}} M) +
\mathcal{O}(\hat{L}^3 M P N_{\mathrm{RF}} + \hat{L}^4 M) +
\mathcal{O}(\hat{L}^2 P N_{\mathrm{RF}} M)$. -/
theorem bpdTotalOps_le_asymptotic {Lhat Na Nd P Nrf M : ℕ}
    (hL : 1 ≤ Lhat) (hP : 1 ≤ P) (hNrf : 1 ≤ Nrf) :
    bpdTotalOps Lhat Na Nd P Nrf M ≤
      2 * Lhat * Na * Nd * P * Nrf * M +
        8 * (Lhat ^ 3 * M * P * Nrf + Lhat ^ 4 * M) +
        Lhat ^ 2 * P * Nrf * M := by
  suffices h12 : 12 * bpdTotalOps Lhat Na Nd P Nrf M ≤
      12 * (2 * Lhat * Na * Nd * P * Nrf * M +
        8 * (Lhat ^ 3 * M * P * Nrf + Lhat ^ 4 * M) +
        Lhat ^ 2 * P * Nrf * M) by omega
  rw [bpdTotalOps_closedForm]
  have hPNrf : 1 ≤ P * Nrf := Nat.mul_pos hP hNrf
  have ht1 : 12 * Lhat * Na * Nd * M ≤ 12 * Lhat * Na * Nd * P * Nrf * M := by
    calc
      12 * Lhat * Na * Nd * M = (12 * Lhat * Na * Nd * M) * 1 := by ring
      _ ≤ (12 * Lhat * Na * Nd * M) * (P * Nrf) := Nat.mul_le_mul_left _ hPNrf
      _ = 12 * Lhat * Na * Nd * P * Nrf * M := by ring
  have hL1 : Lhat + 1 ≤ 2 * Lhat := by omega
  have hL2 : 2 * Lhat + 1 ≤ 3 * Lhat := by omega
  have ht2a : 4 * Lhat * (Lhat + 1) * (2 * Lhat + 1) * P * Nrf ≤
      96 * (Lhat ^ 3 * P * Nrf) := by
    calc
      4 * Lhat * (Lhat + 1) * (2 * Lhat + 1) * P * Nrf
          ≤ 4 * Lhat * (2 * Lhat) * (3 * Lhat) * P * Nrf := by gcongr
      _ = 24 * (Lhat ^ 3 * P * Nrf) := by ring
      _ ≤ 96 * (Lhat ^ 3 * P * Nrf) := Nat.mul_le_mul_right _ (by omega)
  have ht2b : 3 * Lhat ^ 2 * (Lhat + 1) ^ 2 ≤ 96 * Lhat ^ 4 := by
    have hsq : (Lhat + 1) ^ 2 ≤ (2 * Lhat) ^ 2 := Nat.pow_le_pow_left hL1 2
    calc
      3 * Lhat ^ 2 * (Lhat + 1) ^ 2 ≤ 3 * Lhat ^ 2 * (2 * Lhat) ^ 2 := by gcongr
      _ = 12 * Lhat ^ 4 := by ring
      _ ≤ 96 * Lhat ^ 4 := Nat.mul_le_mul_right _ (by omega)
  have ht2 : M * (4 * Lhat * (Lhat + 1) * (2 * Lhat + 1) * P * Nrf +
      3 * Lhat ^ 2 * (Lhat + 1) ^ 2) ≤
      96 * (Lhat ^ 3 * M * P * Nrf) + 96 * (Lhat ^ 4 * M) := by
    calc
      M * (4 * Lhat * (Lhat + 1) * (2 * Lhat + 1) * P * Nrf +
          3 * Lhat ^ 2 * (Lhat + 1) ^ 2)
          ≤ M * (96 * (Lhat ^ 3 * P * Nrf) + 96 * Lhat ^ 4) :=
            Nat.mul_le_mul_left M (Nat.add_le_add ht2a ht2b)
      _ = 96 * (Lhat ^ 3 * M * P * Nrf) + 96 * (Lhat ^ 4 * M) := by ring
  have ht3 : 6 * Lhat * (Lhat + 1) * P * Nrf * M ≤ 12 * (Lhat ^ 2 * P * Nrf * M) := by
    calc
      6 * Lhat * (Lhat + 1) * P * Nrf * M
          ≤ 6 * Lhat * (2 * Lhat) * P * Nrf * M := by gcongr
      _ = 12 * (Lhat ^ 2 * P * Nrf * M) := by ring
  have hcombine :
      12 * Lhat * Na * Nd * P * Nrf * M + 12 * Lhat * Na * Nd * M +
        M * (4 * Lhat * (Lhat + 1) * (2 * Lhat + 1) * P * Nrf +
          3 * Lhat ^ 2 * (Lhat + 1) ^ 2) +
        6 * Lhat * (Lhat + 1) * P * Nrf * M ≤
      (12 * Lhat * Na * Nd * P * Nrf * M + 12 * Lhat * Na * Nd * P * Nrf * M) +
        (96 * (Lhat ^ 3 * M * P * Nrf) + 96 * (Lhat ^ 4 * M)) +
        12 * (Lhat ^ 2 * P * Nrf * M) :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left ht1 _) ht2) ht3
  have hrhs :
      (12 * Lhat * Na * Nd * P * Nrf * M + 12 * Lhat * Na * Nd * P * Nrf * M) +
        (96 * (Lhat ^ 3 * M * P * Nrf) + 96 * (Lhat ^ 4 * M)) +
        12 * (Lhat ^ 2 * P * Nrf * M) =
      12 * (2 * Lhat * Na * Nd * P * Nrf * M +
        8 * (Lhat ^ 3 * M * P * Nrf + Lhat ^ 4 * M) +
        Lhat ^ 2 * P * Nrf * M) := by ring
  exact hrhs ▸ hcombine

/-- Literal printed asymptotic complexity bound (`\label{eq:comp}`,
`scis_paper.tex:416-417, 437-439`): under the standing Step 13 full-column-rank condition
$\hat{L} \le P N_{\mathrm{RF}}$, we have $\hat{L}^4 M \le \hat{L}^3 M P N_{\mathrm{RF}}$, so
`bpdTotalOps` is bounded by
$\mathcal{O}(\hat{L} N_a N_d P N_{\mathrm{RF}} M) +
\mathcal{O}(\hat{L}^3 M P N_{\mathrm{RF}} + \hat{L}^4) +
\mathcal{O}(\hat{L}^2 P N_{\mathrm{RF}} M)$. -/
theorem bpdTotalOps_le_asymptotic_of_le {Lhat Na Nd P Nrf M : ℕ}
    (hL : 1 ≤ Lhat) (hP : 1 ≤ P) (hNrf : 1 ≤ Nrf) (hRank : Lhat ≤ P * Nrf) :
    bpdTotalOps Lhat Na Nd P Nrf M ≤
      2 * Lhat * Na * Nd * P * Nrf * M +
        16 * (Lhat ^ 3 * M * P * Nrf + Lhat ^ 4) +
        Lhat ^ 2 * P * Nrf * M := by
  have hbase := bpdTotalOps_le_asymptotic (Na := Na) (Nd := Nd) (M := M) hL hP hNrf
  have hdom : Lhat ^ 4 * M ≤ Lhat ^ 3 * M * P * Nrf := by
    calc
      Lhat ^ 4 * M = Lhat ^ 3 * M * Lhat := by ring
      _ ≤ Lhat ^ 3 * M * (P * Nrf) := Nat.mul_le_mul_left _ hRank
      _ = Lhat ^ 3 * M * P * Nrf := by ring
  have hmid :
      8 * (Lhat ^ 3 * M * P * Nrf + Lhat ^ 4 * M) ≤
        16 * (Lhat ^ 3 * M * P * Nrf + Lhat ^ 4) := by
    calc
      8 * (Lhat ^ 3 * M * P * Nrf + Lhat ^ 4 * M)
          ≤ 8 * (Lhat ^ 3 * M * P * Nrf + Lhat ^ 3 * M * P * Nrf) := by gcongr
      _ = 16 * (Lhat ^ 3 * M * P * Nrf) := by ring
      _ ≤ 16 * (Lhat ^ 3 * M * P * Nrf + Lhat ^ 4) := Nat.mul_le_mul_left 16 (Nat.le_add_right _ _)
  omega

/-- Sharpness of the standing Step 13 rank condition $\hat{L} \le P N_{\mathrm{RF}}$ in
`\label{eq:comp}` / `\label{tab1}`: without $\hat{L} \le P N_{\mathrm{RF}}$, no constant `C` bounds
`bpdTotalOps` by `C * (Lhat * Na * Nd * P * Nrf * M + Lhat ^ 3 * M * P * Nrf + Lhat ^ 4 +
Lhat ^ 2 * P * Nrf * M)`, because the Step 13 cubic inversion term sums to
$\Theta(\hat{L}^4 M)$. -/
theorem exists_bpdTotalOps_gt_literal_of_unconstrained (C : ℕ) :
    ∃ Lhat Na Nd P Nrf M : ℕ,
      1 ≤ Lhat ∧ 1 ≤ Na ∧ 1 ≤ Nd ∧ 1 ≤ P ∧ 1 ≤ Nrf ∧ 1 ≤ M ∧
      C * (Lhat * Na * Nd * P * Nrf * M + Lhat ^ 3 * M * P * Nrf + Lhat ^ 4 +
        Lhat ^ 2 * P * Nrf * M) < bpdTotalOps Lhat Na Nd P Nrf M := by
  let k : ℕ := 16 * C + 1
  have hk : 1 ≤ k := by omega
  refine ⟨k, 1, 1, 1, 1, k, hk, le_rfl, le_rfl, le_rfl, le_rfl, hk, ?_⟩
  suffices h12 :
      12 * (C * (k * 1 * 1 * 1 * 1 * k + k ^ 3 * k * 1 * 1 + k ^ 4 + k ^ 2 * 1 * 1 * k)) <
        12 * bpdTotalOps k 1 1 1 1 k by omega
  have hcf := bpdTotalOps_closedForm k 1 1 1 1 k
  have hk2 : k ^ 2 ≤ k ^ 4 := by
    calc
      k ^ 2 = k ^ 2 * 1 := by ring
      _ ≤ k ^ 2 * k ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow 2 k hk)
      _ = k ^ 4 := by ring
  have hk3 : k ^ 3 ≤ k ^ 4 := by
    calc
      k ^ 3 = k ^ 3 * 1 := by ring
      _ ≤ k ^ 3 * k := Nat.mul_le_mul_left _ hk
      _ = k ^ 4 := by ring
  have hsum_le :
      k * 1 * 1 * 1 * 1 * k + k ^ 3 * k * 1 * 1 + k ^ 4 + k ^ 2 * 1 * 1 * k ≤ 4 * k ^ 4 := by
    have hsimp :
        k * 1 * 1 * 1 * 1 * k + k ^ 3 * k * 1 * 1 + k ^ 4 + k ^ 2 * 1 * 1 * k =
          k ^ 2 + k ^ 4 + k ^ 4 + k ^ 3 := by ring
    rw [hsimp]
    omega
  have hlhs_le :
      12 * (C * (k * 1 * 1 * 1 * 1 * k + k ^ 3 * k * 1 * 1 + k ^ 4 + k ^ 2 * 1 * 1 * k)) ≤
        48 * C * k ^ 4 := by
    calc
      12 * (C * (k * 1 * 1 * 1 * 1 * k + k ^ 3 * k * 1 * 1 + k ^ 4 + k ^ 2 * 1 * 1 * k))
          ≤ 12 * (C * (4 * k ^ 4)) := Nat.mul_le_mul_left 12 (Nat.mul_le_mul_left C hsum_le)
      _ = 48 * C * k ^ 4 := by ring
  have hrhs_ge : 3 * k ^ 5 ≤ 12 * bpdTotalOps k 1 1 1 1 k := by
    rw [hcf]
    have hcube : 3 * k ^ 5 ≤ k * (3 * k ^ 2 * (k + 1) ^ 2) := by
      have hk_sq : k ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ k) 2
      calc
        3 * k ^ 5 = k * (3 * k ^ 2 * k ^ 2) := by ring
        _ ≤ k * (3 * k ^ 2 * (k + 1) ^ 2) := by gcongr
    have hterm :
        k * (3 * k ^ 2 * (k + 1) ^ 2) ≤
          k * (4 * k * (k + 1) * (2 * k + 1) * 1 * 1 + 3 * k ^ 2 * (k + 1) ^ 2) :=
      Nat.mul_le_mul_left k (Nat.le_add_left _ _)
    omega
  have hk4_pos : 0 < k ^ 4 := Nat.pow_pos hk
  have hgap : 48 * C * k ^ 4 < 3 * k ^ 5 := by
    have hk5 : 3 * k ^ 5 = 48 * C * k ^ 4 + 3 * k ^ 4 := by dsimp [k]; ring
    omega
  omega

/-- Polar-domain SOMP complex multiplication count (`\label{tab1}`, `scis_paper.tex:416, 442`),
identical to `bpdTotalOps`. -/
def polarSompTotalOps (Lhat Na Nd P Nrf M : ℕ) : ℕ :=
  bpdTotalOps Lhat Na Nd P Nrf M

theorem polarSompTotalOps_eq_bpdTotalOps (Lhat Na Nd P Nrf M : ℕ) :
    polarSompTotalOps Lhat Na Nd P Nrf M = bpdTotalOps Lhat Na Nd P Nrf M := by rfl

/-- Far-field angle-domain SOMP / BSPD complex multiplication count (`\label{tab1}`,
`scis_paper.tex:414-415, 446`), obtained by setting $N_d = 1$. -/
def angleSompTotalOps (Lhat Na P Nrf M : ℕ) : ℕ :=
  bpdTotalOps Lhat Na 1 P Nrf M

/-- Unconstrained far-field complexity upper bound from `scis_paper.tex:431` (setting $N_d = 1$
without assuming $\hat{L} \le P N_{\mathrm{RF}}$):
$\mathcal{O}(\hat{L} N_a P N_{\mathrm{RF}} M) +
\mathcal{O}(\hat{L}^3 M P N_{\mathrm{RF}} + \hat{L}^4 M) +
\mathcal{O}(\hat{L}^2 P N_{\mathrm{RF}} M)$. -/
theorem angleSompTotalOps_le_asymptotic {Lhat Na P Nrf M : ℕ}
    (hL : 1 ≤ Lhat) (hP : 1 ≤ P) (hNrf : 1 ≤ Nrf) :
    angleSompTotalOps Lhat Na P Nrf M ≤
      2 * Lhat * Na * P * Nrf * M +
        8 * (Lhat ^ 3 * M * P * Nrf + Lhat ^ 4 * M) +
        Lhat ^ 2 * P * Nrf * M := by
  simpa [angleSompTotalOps] using
    bpdTotalOps_le_asymptotic (Na := Na) (Nd := 1) hL hP hNrf

/-- Literal printed far-field complexity bound (`\label{tab1}`, `scis_paper.tex:414-415`) under the
standing Step 13 full-column-rank condition $\hat{L} \le P N_{\mathrm{RF}}$:
$\mathcal{O}(\hat{L} N_a P N_{\mathrm{RF}} M) +
\mathcal{O}(\hat{L}^3 M P N_{\mathrm{RF}} + \hat{L}^4) +
\mathcal{O}(\hat{L}^2 P N_{\mathrm{RF}} M)$. -/
theorem angleSompTotalOps_le_asymptotic_of_le {Lhat Na P Nrf M : ℕ}
    (hL : 1 ≤ Lhat) (hP : 1 ≤ P) (hNrf : 1 ≤ Nrf) (hRank : Lhat ≤ P * Nrf) :
    angleSompTotalOps Lhat Na P Nrf M ≤
      2 * Lhat * Na * P * Nrf * M +
        16 * (Lhat ^ 3 * M * P * Nrf + Lhat ^ 4) +
        Lhat ^ 2 * P * Nrf * M := by
  simpa [angleSompTotalOps] using
    bpdTotalOps_le_asymptotic_of_le (Na := Na) (Nd := 1) hL hP hNrf hRank

/-- Near-field BPD complexity dominates far-field angle-domain SOMP complexity for $N_d \ge 1$
(`scis_paper.tex:444-446`). -/
theorem angleSompTotalOps_le_bpdTotalOps {Lhat Na Nd P Nrf M : ℕ} (hNd : 1 ≤ Nd) :
    angleSompTotalOps Lhat Na P Nrf M ≤ bpdTotalOps Lhat Na Nd P Nrf M := by
  simp only [angleSompTotalOps, bpdTotalOps, bpdStep8Ops, bpdStep9Ops]
  refine Finset.sum_le_sum fun k _ => ?_; gcongr

/-- Squared Frobenius norm $\|\mathbf{A}\|_F^2 = \sum_{i,j} |A_{i,j}|^2$ of a complex matrix
(`scis_paper.tex:487-489`). -/
noncomputable def frobeniusNormSq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : ℝ :=
  ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2

theorem frobeniusNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobeniusNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frobeniusNormSq_self_sub_self {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    frobeniusNormSq (A - A) = 0 := by simp [frobeniusNormSq]

/-- Per-realization normalized squared error
$\frac{\|\mathbf{H} - \hat{\mathbf{H}}\|_F^2}{\|\mathbf{H}\|_F^2}$ (`scis_paper.tex:489`). -/
noncomputable def channelNMSE {N M : ℕ} (H Hhat : Matrix (Fin N) (Fin M) ℂ) : ℝ :=
  frobeniusNormSq (H - Hhat) / frobeniusNormSq H

/-- Empirical Monte Carlo normalized mean square error
$\mathrm{NMSE} = \frac{1}{N_{\mathrm{MC}}} \sum_{k=1}^{N_{\mathrm{MC}}}
\frac{\|\mathbf{H}^{(k)} - \hat{\mathbf{H}}^{(k)}\|_F^2}{\|\mathbf{H}^{(k)}\|_F^2}$
(`scis_paper.tex:489`). -/
noncomputable def expectedChannelNMSE {Nmc N M : ℕ}
    (H Hhat : Fin Nmc → Matrix (Fin N) (Fin M) ℂ) : ℝ :=
  (∑ k : Fin Nmc, channelNMSE (H k) (Hhat k)) / (Nmc : ℝ)

theorem channelNMSE_nonneg {N M : ℕ} (H Hhat : Matrix (Fin N) (Fin M) ℂ) :
    0 ≤ channelNMSE H Hhat :=
  div_nonneg (frobeniusNormSq_nonneg _) (frobeniusNormSq_nonneg _)

theorem channelNMSE_self {N M : ℕ} (H : Matrix (Fin N) (Fin M) ℂ) :
    channelNMSE H H = 0 := by simp [channelNMSE, frobeniusNormSq]

theorem expectedChannelNMSE_nonneg {Nmc N M : ℕ}
    (H Hhat : Fin Nmc → Matrix (Fin N) (Fin M) ℂ) :
    0 ≤ expectedChannelNMSE H Hhat :=
  div_nonneg (Finset.sum_nonneg fun k _ => channelNMSE_nonneg (H k) (Hhat k)) (Nat.cast_nonneg _)

/-- Zero NMSE achieved by BPD in the noiseless on-grid single-path recovery regime. -/
theorem channelNMSE_bpd_exact_single_path {P Nrf N Na Nd M : ℕ}
    (hNa : 0 < Na) (hNd : 0 < Nd) (W : Matrix (Fin N) (Fin (Na * Nd)) ℂ)
    (Gamma : Fin Na → Fin M → Fin Na) (Lambda : Fin Nd → Fin M → Fin Nd)
    (Psi : Matrix (Fin P × Fin Nrf) (Fin (Na * Nd)) ℂ) (hOrtho : Psiᴴ * Psi = 1)
    (Hbar_true : Matrix (Fin (Na * Nd)) (Fin M) ℂ) (ia₀ : Fin Na) (id₀ : Fin Nd)
    (hsupp : ∀ (k : Fin (Na * Nd)) (m : Fin M),
      k ≠ polarFlatIndex Na Nd (Lambda id₀ m, Gamma ia₀ m) → Hbar_true k m = 0)
    (hnz : ∃ m : Fin M, Hbar_true (polarFlatIndex Na Nd (Lambda id₀ m, Gamma ia₀ m)) m ≠ 0)
    (hdisj : ∀ (ia : Fin Na) (id : Fin Nd) (m : Fin M),
      (ia, id) ≠ (ia₀, id₀) →
        polarFlatIndex Na Nd (Lambda id m, Gamma ia m) ≠
          polarFlatIndex Na Nd (Lambda id₀ m, Gamma ia₀ m)) :
    channelNMSE (W * Hbar_true)
      (bpdChannelEstimate hNa hNd W Gamma Lambda Psi (Psi * Hbar_true) 1) = 0 := by
  rw [bpdChannelEstimate_exact_single_path hNa hNd W Gamma Lambda Psi hOrtho Hbar_true
    ia₀ id₀ hsupp hnz hdisj, channelNMSE_self]

end Papers.arxiv_2212_08401
