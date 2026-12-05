module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mohammadali Mohammadi, Hien Quoc Ngo, and
Michail Matthaiou, "When Cell-Free Massive MIMO Meets OTFS Modulation: The Downlink Case",
arXiv:2203.07588 (v1), https://arxiv.org/abs/2203.07588. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Spark
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# OTFS Transforms, Multipath Kinematics, and SFFT Noise Invariance

This module formalizes the orthogonal time-frequency space (OTFS) modulation transforms,
delay-Doppler (DD) multipath channel kinematics, continuous-time uplink waveform and Wigner
transform, fractional-Doppler Dirichlet cross-talk input-output model, and probabilistic SFFT
complex-Gaussian noise invariance from Section II and Section II-A of arXiv:2203.07588v1, built on
canonical `Matrix.dftMatrix` and `TauCeti.Probability.properComplexGaussianMeasure` carriers under
standard Lean axioms.

## Main declarations

* `dftMatrix_mul_conjTranspose`, `dftMatrix_conjTranspose_apply`, `norm_dftMatrix_apply`,
  `sum_conjTranspose_dftMatrix_row`: unitarity, entrywise conjugate-transpose evaluation, modulus,
  and row-sum identities for the canonical unitary DFT matrix `Matrix.dftMatrix`.
* `isfft`, `sfft`, `isfft_apply_exp`, `sfft_apply_exp`, `sfft_isfft`, `isfft_sfft`: 2D inverse
  symplectic and symplectic finite Fourier transforms, exponential expansions, and two-sided
  inversion.
* `map_sfft_properComplexGaussian`: invariance of the i.i.d. circularly symmetric complex-Gaussian
  noise matrix law $\mathcal{CN}(0, \sigma_n^2 \mathbf{I})$ under the 2D SFFT.
* `heisenbergTransform`, `heisenbergTransform_zero`, `heisenbergTransform_add`,
  `heisenbergTransform_smul`: continuous-time Heisenberg transmit modulation and linearity.
* `OtfsPath`, `OtfsPath.delay`, `OtfsPath.totalDoppler`, `OtfsPath.dopplerShift`: delay-Doppler
  propagation path parameters and physical delay/Doppler shifts.
* `uplinkReceivedTimeSignal`, `wignerTransform`: continuous-time received uplink waveform and
  receiver Wigner transform.
* `dopplerDirichletRatio`, `ddCrossTalkAlpha`, `uplinkReceivedDDFrac`: fractional-Doppler
  Dirichlet cross-talk coefficients and DD-domain received uplink signal model.

## Source correspondence

* `ICC-2022_CameraReady.tex` (arXiv:2203.07588v1):
  - : `dftMatrix_mul_conjTranspose`, `dftMatrix_conjTranspose_apply`,
    `norm_dftMatrix_apply`, `sum_conjTranspose_dftMatrix_row`.
  - : `isfft`, `isfft_def`, `isfft_apply`, `isfft_apply_exp`, `sfft`, `sfft_def`,
    `sfft_apply`, `sfft_apply_exp`, `sfft_isfft`, `isfft_sfft`.
  - Line 311 (SFFT noise distribution invariance): `map_sfft_properComplexGaussian`.
  - : `heisenbergTransform`, `heisenbergTransform_def`, `heisenbergTransform_zero`,
    `heisenbergTransform_add`, `heisenbergTransform_smul`.
  - : `OtfsPath`, `OtfsPath.delay`, `OtfsPath.delay_def`,
    `OtfsPath.totalDoppler`, `OtfsPath.totalDoppler_def`, `OtfsPath.dopplerShift`,
    `OtfsPath.dopplerShift_def`.
  - : `uplinkReceivedTimeSignal`, `uplinkReceivedTimeSignal_def`.
  - : `wignerTransform`, `wignerTransform_def`, `wignerTransform_apply`.
  - : `dopplerDirichletRatio`, `dopplerDirichletRatio_def`,
    `ddCrossTalkAlpha`, `ddCrossTalkAlpha_def`, `ddCrossTalkAlpha_of_le`, `ddCrossTalkAlpha_of_lt`,
    `uplinkReceivedDDFrac`, `uplinkReceivedDDFrac_def`, `uplinkReceivedDDFrac_apply`.

## Formalization notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2203_07588

/-! ### Unitary DFT Matrix Helper Lemmas -/

/-- Right unitarity of the canonical unitary DFT matrix:
$\mathbf{F}_X \mathbf{F}_X^\dagger = \mathbf{I}_X$. -/
theorem dftMatrix_mul_conjTranspose (X : ℕ) [NeZero X] :
    Matrix.dftMatrix X * (Matrix.dftMatrix X)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (Matrix.dftMatrix_mem_unitaryGroup X)

/-- Entrywise explicit complex exponential formula for the conjugate transpose
$\mathbf{F}_X^\dagger$: $[\mathbf{F}_X^\dagger]_{k,\ell} = \frac{1}{\sqrt{X}}
e^{j 2\pi \ell k / X}$. -/
theorem dftMatrix_conjTranspose_apply (X : ℕ) (k ℓ : Fin X) :
    (Matrix.dftMatrix X)ᴴ k ℓ =
      (Real.sqrt X : ℂ)⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * (k : ℂ) / (X : ℂ)) := by
  simp only [Matrix.conjTranspose_apply, Matrix.dftMatrix_apply, RCLike.star_def, map_mul,
    map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [map_div₀, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
    map_natCast]
  ring

/-- Every entry of the unitary DFT matrix $\mathbf{F}_X$ has modulus $1 / \sqrt{X}$. -/
theorem norm_dftMatrix_apply (X : ℕ) (k ℓ : Fin X) :
    ‖Matrix.dftMatrix X k ℓ‖ = (Real.sqrt X)⁻¹ := by
  rw [Matrix.dftMatrix_apply, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hexp :
      -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (ℓ : ℂ) / (X : ℂ) =
        ((-2 * Real.pi * (k.val : ℝ) * (ℓ.val : ℝ) / (X : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Row sum of $\mathbf{F}_X^\dagger$: $\sum_{k=0}^{X-1} [\mathbf{F}_X^\dagger]_{n,k}$ equals
$\sqrt{X}$ when $n = 0$ and $0$ otherwise. -/
theorem sum_conjTranspose_dftMatrix_row (X : ℕ) [NeZero X] (n : Fin X) :
    ∑ k : Fin X, (Matrix.dftMatrix X)ᴴ n k = if n.val = 0 then (Real.sqrt X : ℂ) else 0 := by
  let z0 : Fin X := ⟨0, NeZero.pos X⟩
  have hcol : ∀ k : Fin X, Matrix.dftMatrix X k z0 = (Real.sqrt X : ℂ)⁻¹ := fun k ↦ by
    simp [z0, Matrix.dftMatrix_apply]
  have hmul :
      ((Matrix.dftMatrix X)ᴴ * Matrix.dftMatrix X) n z0 =
        (∑ k : Fin X, (Matrix.dftMatrix X)ᴴ n k) * (Real.sqrt X : ℂ)⁻¹ := by
    rw [Matrix.mul_apply]
    simp_rw [hcol, ← Finset.sum_mul]
  have hunit : ((Matrix.dftMatrix X)ᴴ * Matrix.dftMatrix X) n z0 = if n.val = 0 then 1 else 0 := by
    rw [Matrix.dftMatrix_conjTranspose_mul_self X, Matrix.one_apply]
    have hiff : n = z0 ↔ n.val = 0 := ⟨fun h ↦ by simp [h, z0], fun h ↦ Fin.ext h⟩
    simp [hiff]
  have hsqrt_ne : (Real.sqrt X : ℂ) ≠ 0 := by
    norm_cast
    exact Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos X))
  have heq : (∑ k : Fin X, (Matrix.dftMatrix X)ᴴ n k) * (Real.sqrt X : ℂ)⁻¹ =
      if n.val = 0 then 1 else 0 := hmul.symm.trans hunit
  have hres : (∑ k : Fin X, (Matrix.dftMatrix X)ᴴ n k) * (Real.sqrt X : ℂ)⁻¹ *
      (Real.sqrt X : ℂ) = (if n.val = 0 then (1 : ℂ) else 0) * (Real.sqrt X : ℂ) :=
    congrArg (· * (Real.sqrt X : ℂ)) heq
  rw [mul_assoc, inv_mul_cancel₀ hsqrt_ne, mul_one] at hres
  rw [hres]
  split_ifs <;> simp

/-! ### 2D ISFFT and SFFT -/

/-- The 2D inverse symplectic finite Fourier transform (ISFFT) converting delay-Doppler symbols
$x \in \mathbb{C}^{N \times M}$ to time-frequency symbols
$X = \mathbf{F}_N^\dagger x \mathbf{F}_M \in \mathbb{C}^{N \times M}$. -/
noncomputable def isfft {N M : ℕ} (x : Matrix (Fin N) (Fin M) ℂ) : Matrix (Fin N) (Fin M) ℂ :=
  (Matrix.dftMatrix N)ᴴ * x * Matrix.dftMatrix M

/-- Definitional matrix-product formula for `isfft`. -/
theorem isfft_def {N M : ℕ} (x : Matrix (Fin N) (Fin M) ℂ) :
    isfft x = (Matrix.dftMatrix N)ᴴ * x * Matrix.dftMatrix M := by rfl

/-- Entrywise double-sum expansion of `isfft`. -/
@[simp, grind =]
theorem isfft_apply {N M : ℕ} (x : Matrix (Fin N) (Fin M) ℂ) (n : Fin N) (m : Fin M) :
    isfft x n m =
      ∑ k : Fin N, ∑ ℓ : Fin M, (Matrix.dftMatrix N)ᴴ n k * x k ℓ * Matrix.dftMatrix M ℓ m := by
  rw [isfft_def, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Explicit complex exponential formula for the 2D ISFFT:
$X[n,m] = \frac{1}{\sqrt{MN}} \sum_{k=0}^{N-1} \sum_{\ell=0}^{M-1} x[k,\ell]
e^{j 2\pi (n k / N - m \ell / M)}$. -/
theorem isfft_apply_exp {N M : ℕ}
    (x : Matrix (Fin N) (Fin M) ℂ) (n : Fin N) (m : Fin M) :
    isfft x n m =
      (Real.sqrt (M * N) : ℂ)⁻¹ *
        ∑ k : Fin N, ∑ ℓ : Fin M,
          x k ℓ *
            Complex.exp
              (2 * Real.pi * Complex.I *
                ((n.val : ℂ) * (k.val : ℂ) / (N : ℂ) -
                  (m.val : ℂ) * (ℓ.val : ℂ) / (M : ℂ))) := by
  rw [isfft_apply]
  have hsqrt : (Real.sqrt (M * N) : ℂ)⁻¹ = (Real.sqrt N : ℂ)⁻¹ * (Real.sqrt M : ℂ)⁻¹ := by
    rw [Real.sqrt_mul (Nat.cast_nonneg M), Complex.ofReal_mul, mul_inv, mul_comm]
  rw [hsqrt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [dftMatrix_conjTranspose_apply, Matrix.dftMatrix_apply]
  have hexp :
      Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (n.val : ℂ) / (N : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (ℓ.val : ℂ) * (m.val : ℂ) / (M : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I *
          ((n.val : ℂ) * (k.val : ℂ) / (N : ℂ) - (m.val : ℂ) * (ℓ.val : ℂ) / (M : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  calc
    (Real.sqrt N : ℂ)⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (n.val : ℂ) / (N : ℂ)) * x k ℓ *
        ((Real.sqrt M : ℂ)⁻¹ *
          Complex.exp (-2 * Real.pi * Complex.I * (ℓ.val : ℂ) * (m.val : ℂ) / (M : ℂ))) =
      (Real.sqrt N : ℂ)⁻¹ * (Real.sqrt M : ℂ)⁻¹ *
        (x k ℓ * (Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (n.val : ℂ) / (N : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (ℓ.val : ℂ) * (m.val : ℂ) / (M : ℂ)))) := by
      ring
    _ = _ := by rw [hexp]

/-- The 2D symplectic finite Fourier transform (SFFT) converting time-frequency samples
$Y \in \mathbb{C}^{N \times M}$ back to delay-Doppler symbols
$y = \mathbf{F}_N Y \mathbf{F}_M^\dagger \in \mathbb{C}^{N \times M}$. -/
noncomputable def sfft {N M : ℕ} (Y : Matrix (Fin N) (Fin M) ℂ) : Matrix (Fin N) (Fin M) ℂ :=
  Matrix.dftMatrix N * Y * (Matrix.dftMatrix M)ᴴ

/-- Definitional matrix-product formula for `sfft`. -/
theorem sfft_def {N M : ℕ} (Y : Matrix (Fin N) (Fin M) ℂ) :
    sfft Y = Matrix.dftMatrix N * Y * (Matrix.dftMatrix M)ᴴ := by rfl

/-- Entrywise double-sum expansion of `sfft`. -/
@[simp, grind =]
theorem sfft_apply {N M : ℕ} (Y : Matrix (Fin N) (Fin M) ℂ) (k : Fin N) (ℓ : Fin M) :
    sfft Y k ℓ =
      ∑ n : Fin N, ∑ m : Fin M, Matrix.dftMatrix N k n * Y n m * (Matrix.dftMatrix M)ᴴ m ℓ := by
  rw [sfft_def, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Explicit complex exponential formula for the 2D SFFT:
$w[k,\ell] = \frac{1}{\sqrt{MN}} \sum_{n=0}^{N-1} \sum_{m=0}^{M-1} W[n,m]
e^{-j 2\pi (n k / N - m \ell / M)}$. -/
theorem sfft_apply_exp {N M : ℕ}
    (W : Matrix (Fin N) (Fin M) ℂ) (k : Fin N) (ℓ : Fin M) :
    sfft W k ℓ =
      (Real.sqrt (M * N) : ℂ)⁻¹ *
        ∑ n : Fin N, ∑ m : Fin M,
          W n m *
            Complex.exp
              (-2 * Real.pi * Complex.I *
                ((n.val : ℂ) * (k.val : ℂ) / (N : ℂ) -
                  (m.val : ℂ) * (ℓ.val : ℂ) / (M : ℂ))) := by
  rw [sfft_apply]
  have hsqrt : (Real.sqrt (M * N) : ℂ)⁻¹ = (Real.sqrt N : ℂ)⁻¹ * (Real.sqrt M : ℂ)⁻¹ := by
    rw [Real.sqrt_mul (Nat.cast_nonneg M), Complex.ofReal_mul, mul_inv, mul_comm]
  rw [hsqrt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.dftMatrix_apply, dftMatrix_conjTranspose_apply]
  have hexp :
      Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (n.val : ℂ) / (N : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (ℓ.val : ℂ) * (m.val : ℂ) / (M : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I *
          ((n.val : ℂ) * (k.val : ℂ) / (N : ℂ) - (m.val : ℂ) * (ℓ.val : ℂ) / (M : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  calc
    (Real.sqrt N : ℂ)⁻¹ *
        Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (n.val : ℂ) / (N : ℂ)) * W n m *
        ((Real.sqrt M : ℂ)⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * (ℓ.val : ℂ) * (m.val : ℂ) / (M : ℂ))) =
      (Real.sqrt N : ℂ)⁻¹ * (Real.sqrt M : ℂ)⁻¹ *
        (W n m * (Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (n.val : ℂ) / (N : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (ℓ.val : ℂ) * (m.val : ℂ) / (M : ℂ)))) := by
      ring
    _ = _ := by rw [hexp]

/-- The 2D SFFT is a left inverse of the 2D ISFFT. -/
@[simp]
theorem sfft_isfft {N M : ℕ} [NeZero N] [NeZero M] (x : Matrix (Fin N) (Fin M) ℂ) :
    sfft (isfft x) = x := by
  rw [sfft_def, isfft_def]
  calc
    Matrix.dftMatrix N * ((Matrix.dftMatrix N)ᴴ * x * Matrix.dftMatrix M) * (Matrix.dftMatrix M)ᴴ =
        (Matrix.dftMatrix N * (Matrix.dftMatrix N)ᴴ) * x *
          (Matrix.dftMatrix M * (Matrix.dftMatrix M)ᴴ) := by
      simp only [Matrix.mul_assoc]
    _ = x := by
      rw [dftMatrix_mul_conjTranspose, dftMatrix_mul_conjTranspose, Matrix.one_mul, Matrix.mul_one]

/-- The 2D ISFFT is a right inverse of the 2D SFFT. -/
@[simp]
theorem isfft_sfft {N M : ℕ} [NeZero N] [NeZero M] (Y : Matrix (Fin N) (Fin M) ℂ) :
    isfft (sfft Y) = Y := by
  rw [isfft_def, sfft_def]
  calc
    (Matrix.dftMatrix N)ᴴ * (Matrix.dftMatrix N * Y * (Matrix.dftMatrix M)ᴴ) * Matrix.dftMatrix M =
        ((Matrix.dftMatrix N)ᴴ * Matrix.dftMatrix N) * Y *
          ((Matrix.dftMatrix M)ᴴ * Matrix.dftMatrix M) := by
      simp only [Matrix.mul_assoc]
    _ = Y := by
      rw [Matrix.dftMatrix_conjTranspose_mul_self, Matrix.dftMatrix_conjTranspose_mul_self,
        Matrix.one_mul, Matrix.mul_one]

/-! ### Probabilistic SFFT Noise-Distribution Invariance -/

open scoped ComplexOrder Kronecker in
/-- The 2D SFFT preserves the circularly symmetric i.i.d. complex-Gaussian noise distribution
$\mathcal{CN}(0, \sigma_n^2 \mathbf{I})$ on $\mathbb{C}^{N \times M}$. -/
theorem map_sfft_properComplexGaussian (N M : ℕ) [NeZero N] [NeZero M]
    {σ_sq : ℝ} (hσ : 0 ≤ σ_sq) :
    ((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N × Fin M → ℂ)
        ((σ_sq : ℂ) • (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ))).map
        (fun w : Fin N × Fin M → ℂ ↦ Matrix.of fun n m ↦ w (n, m))).map sfft =
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N × Fin M → ℂ)
        ((σ_sq : ℂ) • (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ))).map
        (fun w : Fin N × Fin M → ℂ ↦ Matrix.of fun n m ↦ w (n, m)) := by
  let toMat : (Fin N × Fin M → ℂ) → Matrix (Fin N) (Fin M) ℂ :=
    fun w ↦ Matrix.of fun n m ↦ w (n, m)
  let L : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ :=
    Matrix.dftMatrix N ⊗ₖ ((Matrix.dftMatrix M)ᴴ)ᵀ
  have htoMat_meas : Measurable toMat := by
    refine measurable_pi_iff.mpr fun n ↦ measurable_pi_iff.mpr fun m ↦ ?_
    exact measurable_pi_apply (n, m)
  have hsfft_meas : Measurable (sfft (N := N) (M := M)) := by
    refine measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun ℓ ↦ ?_
    simp_rw [sfft_apply]
    refine Finset.measurable_sum _ fun n _ ↦ Finset.measurable_sum _ fun m _ ↦ ?_
    have hnm : Measurable (fun W : Matrix (Fin N) (Fin M) ℂ ↦ W n m) :=
      (measurable_pi_apply m).comp (measurable_pi_apply n)
    exact (measurable_const.mul hnm).mul measurable_const
  have hcomp : sfft ∘ toMat = toMat ∘ (fun w : Fin N × Fin M → ℂ ↦ L *ᵥ w + 0) := by
    funext w
    ext k ℓ
    simp only [Function.comp_apply, toMat, Matrix.of_apply, sfft_apply, add_zero, Matrix.mulVec,
      dotProduct, L, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have hC : ((σ_sq : ℂ) • (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)).PosSemidef := by
    have hsmul : (σ_sq : ℂ) • (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ) =
        σ_sq • (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ) := by
      ext i j
      simp [Complex.real_smul]
    rw [hsmul]
    exact Matrix.PosDef.one.posSemidef.smul hσ
  have hLLH : L * Lᴴ = 1 := by
    ext ⟨k₁, ℓ₁⟩ ⟨k₂, ℓ₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, L, Matrix.kroneckerMap_apply,
      Matrix.transpose_apply, Matrix.one_apply, Prod.mk.injEq]
    rw [Fintype.sum_prod_type]
    have hsep :
        ∑ n : Fin N, ∑ m : Fin M,
            Matrix.dftMatrix N k₁ n * star (Matrix.dftMatrix M ℓ₁ m) *
              star (Matrix.dftMatrix N k₂ n * star (Matrix.dftMatrix M ℓ₂ m)) =
          (∑ n : Fin N, Matrix.dftMatrix N k₁ n * (Matrix.dftMatrix N)ᴴ n k₂) *
            (∑ m : Fin M, (Matrix.dftMatrix M)ᴴ m ℓ₁ * Matrix.dftMatrix M ℓ₂ m) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [star_mul, Matrix.conjTranspose_apply, star_star]
      ring
    rw [hsep]
    have hN : ∑ n : Fin N, Matrix.dftMatrix N k₁ n * (Matrix.dftMatrix N)ᴴ n k₂ =
        if k₁ = k₂ then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using
        congrFun (congrFun (dftMatrix_mul_conjTranspose N) k₁) k₂
    have hM : ∑ m : Fin M, (Matrix.dftMatrix M)ᴴ m ℓ₁ * Matrix.dftMatrix M ℓ₂ m =
        if ℓ₁ = ℓ₂ then 1 else 0 := by
      have h' : ∑ m : Fin M, Matrix.dftMatrix M ℓ₂ m * (Matrix.dftMatrix M)ᴴ m ℓ₁ =
          if ℓ₂ = ℓ₁ then 1 else 0 := by
        simpa [Matrix.mul_apply, Matrix.one_apply] using
          congrFun (congrFun (dftMatrix_mul_conjTranspose M) ℓ₂) ℓ₁
      simpa [mul_comm, eq_comm] using h'
    rw [hN, hM]
    by_cases hk : k₁ = k₂ <;> by_cases hℓ : ℓ₁ = ℓ₂ <;> simp [hk, hℓ]
  have hmap_aff := TauCeti.Probability.map_affine_properComplexGaussianMeasure
    (0 : Fin N × Fin M → ℂ) hC L 0
  have hcov : L * ((σ_sq : ℂ) • (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)) * Lᴴ =
      (σ_sq : ℂ) • (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hLLH]
  have hmean : L *ᵥ (0 : Fin N × Fin M → ℂ) + 0 = 0 := by simp
  rw [hmean, hcov] at hmap_aff
  have hL_meas : Measurable (fun w : Fin N × Fin M → ℂ ↦ L *ᵥ w + 0) := by
    refine Measurable.add ?_ measurable_const
    refine measurable_pi_iff.mpr fun ij ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun ab _ ↦ measurable_const.mul (measurable_pi_apply ab)
  change ((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N × Fin M → ℂ)
      ((σ_sq : ℂ) • (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ))).map toMat).map sfft = _
  rw [MeasureTheory.Measure.map_map hsfft_meas htoMat_meas, hcomp,
    ← MeasureTheory.Measure.map_map htoMat_meas hL_meas, hmap_aff]

/-! ### Heisenberg Transform -/

/-- The Heisenberg transform converting time-frequency grid symbols
$X \in \mathbb{C}^{N \times M}$ into a continuous-time transmit waveform
$s(t) = \sum_{n=0}^{N-1} \sum_{m=0}^{M-1} X[n,m] g_{\mathrm{tx}}(t - nT)
e^{j 2\pi m \Delta f (t - nT)}$ with symbol duration $T$, subcarrier spacing $\Delta f$,
and transmit pulse $g_{\mathrm{tx}}$. -/
noncomputable def heisenbergTransform {N M : ℕ} (T Δf : ℝ) (g_tx : ℝ → ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (t : ℝ) : ℂ :=
  ∑ n : Fin N, ∑ m : Fin M,
    X n m * g_tx (t - (n.val : ℝ) * T) *
      Complex.exp (2 * Real.pi * Complex.I * (m.val : ℝ) * Δf * (t - (n.val : ℝ) * T))

/-- Definitional formula for `heisenbergTransform`. -/
theorem heisenbergTransform_def {N M : ℕ} (T Δf : ℝ) (g_tx : ℝ → ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (t : ℝ) :
    heisenbergTransform T Δf g_tx X t =
      ∑ n : Fin N, ∑ m : Fin M,
        X n m * g_tx (t - (n.val : ℝ) * T) *
          Complex.exp (2 * Real.pi * Complex.I * (m.val : ℝ) * Δf * (t - (n.val : ℝ) * T)) := by
  rfl

/-- The Heisenberg transform maps the zero time-frequency grid to the zero waveform. -/
@[simp]
theorem heisenbergTransform_zero {N M : ℕ} (T Δf : ℝ) (g_tx : ℝ → ℂ) (t : ℝ) :
    heisenbergTransform T Δf g_tx (0 : Matrix (Fin N) (Fin M) ℂ) t = 0 := by
  simp [heisenbergTransform_def]

/-- Additivity of the Heisenberg transform in the time-frequency symbol matrix $X$. -/
theorem heisenbergTransform_add {N M : ℕ} (T Δf : ℝ) (g_tx : ℝ → ℂ)
    (X₁ X₂ : Matrix (Fin N) (Fin M) ℂ) (t : ℝ) :
    heisenbergTransform T Δf g_tx (X₁ + X₂) t =
      heisenbergTransform T Δf g_tx X₁ t + heisenbergTransform T Δf g_tx X₂ t := by
  simp only [heisenbergTransform_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Complex scalar homogeneity of the Heisenberg transform in the time-frequency symbol matrix. -/
theorem heisenbergTransform_smul {N M : ℕ} (T Δf : ℝ) (g_tx : ℝ → ℂ)
    (c : ℂ) (X : Matrix (Fin N) (Fin M) ℂ) (t : ℝ) :
    heisenbergTransform T Δf g_tx (c • X) t = c * heisenbergTransform T Δf g_tx X t := by
  simp only [heisenbergTransform_def, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-! ### Delay-Doppler Path Kinematics -/

/-- Parameters of a single propagation path in an $N \times M$ delay-Doppler channel model,
comprising an integer delay tap $\ell_{pq,i}$, an integer Doppler tap $k_{pq,i}$,
a fractional Doppler shift $\kappa_{pq,i}$, and an average power gain $\beta_{pq,i}$. -/
@[ext]
structure OtfsPath (N M : ℕ) where
  /-- Integer delay index $\ell_{pq,i}$. -/
  delayIdx : ℕ
  /-- Integer Doppler index $k_{pq,i}$. -/
  dopplerIdx : ℕ
  /-- Fractional Doppler shift $\kappa_{pq,i} \in (-0.5, 0.5)$. -/
  fracDoppler : ℝ
  /-- Path variance (large-scale power gain) $\beta_{pq,i}$. -/
  beta : ℝ

/-- Physical path delay $\tau_{pq,i} = \frac{\ell_{pq,i}}{M \Delta f}$ associated with an
`OtfsPath`. -/
noncomputable def OtfsPath.delay {N M : ℕ} (π_path : OtfsPath N M) (Δf : ℝ) : ℝ :=
  (π_path.delayIdx : ℝ) / ((M : ℝ) * Δf)

/-- Definitional formula for `OtfsPath.delay`. -/
@[simp, grind =]
theorem OtfsPath.delay_def {N M : ℕ} (π_path : OtfsPath N M) (Δf : ℝ) :
    π_path.delay Δf = (π_path.delayIdx : ℝ) / ((M : ℝ) * Δf) := by rfl

/-- Total normalized Doppler tap $k_{pq,i} + \kappa_{pq,i}$ of an `OtfsPath`. -/
noncomputable def OtfsPath.totalDoppler {N M : ℕ} (π_path : OtfsPath N M) : ℝ :=
  (π_path.dopplerIdx : ℝ) + π_path.fracDoppler

/-- Definitional formula for `OtfsPath.totalDoppler`. -/
@[simp, grind =]
theorem OtfsPath.totalDoppler_def {N M : ℕ} (π_path : OtfsPath N M) :
    π_path.totalDoppler = (π_path.dopplerIdx : ℝ) + π_path.fracDoppler := by rfl

/-- Physical Doppler frequency shift $\nu_{pq,i} = \frac{k_{pq,i} + \kappa_{pq,i}}{N T}$
associated with an `OtfsPath`. -/
noncomputable def OtfsPath.dopplerShift {N M : ℕ} (π_path : OtfsPath N M) (T : ℝ) : ℝ :=
  π_path.totalDoppler / ((N : ℝ) * T)

/-- Definitional formula for `OtfsPath.dopplerShift`. -/
@[simp, grind =]
theorem OtfsPath.dopplerShift_def {N M : ℕ} (π_path : OtfsPath N M) (T : ℝ) :
    π_path.dopplerShift T = π_path.totalDoppler / ((N : ℝ) * T) := by rfl

/-! ### Continuous-Time Received Uplink Waveform and Wigner Transform -/

/-- Continuous-time received uplink waveform at an access point from $K_u$ users over sparse
multipath delay-Doppler channels $h_{pq}(\tau, \nu) = \sum_{i=1}^{L_{pq}} h_{pq,i}
\delta(\tau - \tau_{pq,i}) \delta(\nu - \nu_{pq,i})$:
$r_p(t) = \sum_{q=1}^{K_u} \sum_{i=1}^{L_{pq}} h_{pq,i} s_q(t - \tau_{pq,i})
e^{j 2\pi \nu_{pq,i} (t - \tau_{pq,i})} + w_p(t)$. -/
noncomputable def uplinkReceivedTimeSignal {K_u : ℕ} (L_p : Fin K_u → ℕ)
    (τ ν : ∀ q : Fin K_u, Fin (L_p q) → ℝ) (h : ∀ q : Fin K_u, Fin (L_p q) → ℂ)
    (s : Fin K_u → ℝ → ℂ) (w_p : ℝ → ℂ) (t : ℝ) : ℂ :=
  (∑ q : Fin K_u, ∑ i : Fin (L_p q),
    h q i * s q (t - τ q i) * Complex.exp (2 * Real.pi * Complex.I * ν q i * (t - τ q i))) + w_p t

/-- Definitional formula for `uplinkReceivedTimeSignal`. -/
@[simp, grind =]
theorem uplinkReceivedTimeSignal_def {K_u : ℕ} (L_p : Fin K_u → ℕ)
    (τ ν : ∀ q : Fin K_u, Fin (L_p q) → ℝ) (h : ∀ q : Fin K_u, Fin (L_p q) → ℂ)
    (s : Fin K_u → ℝ → ℂ) (w_p : ℝ → ℂ) (t : ℝ) :
    uplinkReceivedTimeSignal L_p τ ν h s w_p t =
      (∑ q : Fin K_u, ∑ i : Fin (L_p q),
        h q i * s q (t - τ q i) *
          Complex.exp (2 * Real.pi * Complex.I * ν q i * (t - τ q i))) + w_p t := by rfl

/-- The Wigner transform at the receiver, projecting a continuous-time received waveform $r_p(t)$
against time-frequency shifts of the receive filter $g_{\mathrm{rx}}(t)$:
$Y_p[n,m] = \int_{\mathbb{R}} r_p(t) g_{\mathrm{rx}}(t - nT)
e^{-j 2\pi m \Delta f (t - nT)}\,dt$. -/
noncomputable def wignerTransform (N M : ℕ) (T Δf : ℝ) (g_rx : ℝ → ℂ) (r_p : ℝ → ℂ) :
    Matrix (Fin N) (Fin M) ℂ :=
  Matrix.of fun n m ↦
    ∫ t : ℝ, r_p t * g_rx (t - (n.val : ℝ) * T) *
      Complex.exp (-2 * Real.pi * Complex.I * (m.val : ℝ) * Δf * (t - (n.val : ℝ) * T))

/-- Definitional formula for `wignerTransform`. -/
theorem wignerTransform_def (N M : ℕ) (T Δf : ℝ) (g_rx : ℝ → ℂ) (r_p : ℝ → ℂ) :
    wignerTransform N M T Δf g_rx r_p =
      Matrix.of fun n m ↦
        ∫ t : ℝ, r_p t * g_rx (t - (n.val : ℝ) * T) *
          Complex.exp (-2 * Real.pi * Complex.I * (m.val : ℝ) * Δf * (t - (n.val : ℝ) * T)) := by
  rfl

/-- Entrywise evaluation of `wignerTransform`. -/
@[simp, grind =]
theorem wignerTransform_apply (N M : ℕ) (T Δf : ℝ) (g_rx : ℝ → ℂ) (r_p : ℝ → ℂ)
    (n : Fin N) (m : Fin M) :
    wignerTransform N M T Δf g_rx r_p n m =
      ∫ t : ℝ, r_p t * g_rx (t - (n.val : ℝ) * T) *
        Complex.exp (-2 * Real.pi * Complex.I * (m.val : ℝ) * Δf * (t - (n.val : ℝ) * T)) := by
  rfl

/-! ### Fractional-Doppler Dirichlet Cross-Talk Model -/

/-- Fractional-Doppler Dirichlet kernel ratio
$\beta_i(c) = \frac{e^{-j 2\pi (-c - \kappa')} - 1}{e^{-j \frac{2\pi}{N}(-c - \kappa')} - 1}$. -/
noncomputable def dopplerDirichletRatio (N : ℕ) (κ' : ℝ) (c : ℤ) : ℂ :=
  (Complex.exp (-2 * Real.pi * Complex.I * ((-c : ℝ) - κ')) - 1) /
    (Complex.exp (-2 * Real.pi * Complex.I * ((-c : ℝ) - κ') / (N : ℂ)) - 1)

/-- Definitional formula for `dopplerDirichletRatio`. -/
theorem dopplerDirichletRatio_def (N : ℕ) (κ' : ℝ) (c : ℤ) :
    dopplerDirichletRatio N κ' c =
      (Complex.exp (-2 * Real.pi * Complex.I * ((-c : ℝ) - κ')) - 1) /
        (Complex.exp (-2 * Real.pi * Complex.I * ((-c : ℝ) - κ') / (N : ℂ)) - 1) := by rfl

/-- Delay-Doppler cross-talk coefficient $\alpha[k,\ell,c]$ for rectangular pulse-shaping filters
under path delay tap $\ell'$, Doppler tap $k'$, and fractional Doppler $\kappa'$. -/
noncomputable def ddCrossTalkAlpha (N M : ℕ) (k' ℓ' : ℕ) (κ' : ℝ) (k ℓ : ℕ) (c : ℤ) : ℂ :=
  if ℓ' ≤ ℓ then
    ((N : ℂ)⁻¹) * dopplerDirichletRatio N κ' c *
      Complex.exp (-2 * Real.pi * Complex.I *
        (((ℓ : ℝ) - (ℓ' : ℝ)) * ((k' : ℝ) + κ')) / ((M * N : ℕ) : ℂ))
  else
    ((N : ℂ)⁻¹) * (dopplerDirichletRatio N κ' c - 1) *
      Complex.exp (-2 * Real.pi * Complex.I *
        (((ℓ : ℝ) - (ℓ' : ℝ)) * ((k' : ℝ) + κ')) / ((M * N : ℕ) : ℂ)) *
      Complex.exp (-2 * Real.pi * Complex.I *
        ((((k : ℤ) - (k' : ℤ) + c) % (N : ℤ) : ℤ) : ℂ) / (N : ℂ))

/-- Definitional formula for `ddCrossTalkAlpha`. -/
theorem ddCrossTalkAlpha_def (N M : ℕ) (k' ℓ' : ℕ) (κ' : ℝ) (k ℓ : ℕ) (c : ℤ) :
    ddCrossTalkAlpha N M k' ℓ' κ' k ℓ c =
      if ℓ' ≤ ℓ then
        ((N : ℂ)⁻¹) * dopplerDirichletRatio N κ' c *
          Complex.exp (-2 * Real.pi * Complex.I *
            (((ℓ : ℝ) - (ℓ' : ℝ)) * ((k' : ℝ) + κ')) / ((M * N : ℕ) : ℂ))
      else
        ((N : ℂ)⁻¹) * (dopplerDirichletRatio N κ' c - 1) *
          Complex.exp (-2 * Real.pi * Complex.I *
            (((ℓ : ℝ) - (ℓ' : ℝ)) * ((k' : ℝ) + κ')) / ((M * N : ℕ) : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I *
            ((((k : ℤ) - (k' : ℤ) + c) % (N : ℤ) : ℤ) : ℂ) / (N : ℂ)) := by rfl

/-- Evaluation of `ddCrossTalkAlpha` in the non-wrapping delay regime $\ell' \le \ell$. -/
theorem ddCrossTalkAlpha_of_le {N M : ℕ} {k' ℓ' : ℕ} {κ' : ℝ} {k ℓ : ℕ} {c : ℤ} (hℓ : ℓ' ≤ ℓ) :
    ddCrossTalkAlpha N M k' ℓ' κ' k ℓ c =
      ((N : ℂ)⁻¹) * dopplerDirichletRatio N κ' c *
        Complex.exp (-2 * Real.pi * Complex.I *
          (((ℓ : ℝ) - (ℓ' : ℝ)) * ((k' : ℝ) + κ')) / ((M * N : ℕ) : ℂ)) := by
  rw [ddCrossTalkAlpha_def, ite_eq_left_iff.mpr fun h ↦ (h hℓ).elim]

/-- Evaluation of `ddCrossTalkAlpha` in the frame-wrapping delay regime $\ell < \ell'$. -/
theorem ddCrossTalkAlpha_of_lt {N M : ℕ} {k' ℓ' : ℕ} {κ' : ℝ} {k ℓ : ℕ} {c : ℤ} (hℓ : ℓ < ℓ') :
    ddCrossTalkAlpha N M k' ℓ' κ' k ℓ c =
      ((N : ℂ)⁻¹) * (dopplerDirichletRatio N κ' c - 1) *
        Complex.exp (-2 * Real.pi * Complex.I *
          (((ℓ : ℝ) - (ℓ' : ℝ)) * ((k' : ℝ) + κ')) / ((M * N : ℕ) : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I *
          ((((k : ℤ) - (k' : ℤ) + c) % (N : ℤ) : ℤ) : ℂ) / (N : ℂ)) := by
  rw [ddCrossTalkAlpha_def, ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hℓ h).elim]

/-- Delay-Doppler domain received uplink signal $y_p[k,\ell]$ at access point $p$ under
fractional Doppler shifts and rectangular pulse shaping. -/
noncomputable def uplinkReceivedDDFrac {N M K_u : ℕ} (ρ_u : ℝ)
    (k_max ℓ_max : Fin K_u → ℕ) (b : Fin K_u → ℕ → ℕ → ℂ)
    (h_pq : Fin K_u → ℕ → ℕ → ℂ) (κ_pq : Fin K_u → ℕ → ℕ → ℝ)
    (x : Fin K_u → Matrix (Fin N) (Fin M) ℂ) (w_p : Matrix (Fin N) (Fin M) ℂ) :
    Matrix (Fin N) (Fin M) ℂ :=
  Matrix.of fun k ℓ ↦
    have : NeZero N := ⟨k.pos.ne'⟩
    have : NeZero M := ⟨ℓ.pos.ne'⟩
    (Real.sqrt ρ_u : ℂ) *
      (∑ q : Fin K_u, ∑ k' ∈ Finset.range (k_max q + 1), ∑ ℓ' ∈ Finset.range (ℓ_max q + 1),
        b q k' ℓ' * ∑ c ∈ Finset.Ico (-((N : ℤ) / 2)) ((N : ℤ) / 2),
          h_pq q k' ℓ' * ddCrossTalkAlpha N M k' ℓ' (κ_pq q k' ℓ') k.val ℓ.val c *
            x q ((ZMod.finEquiv N).symm ((k.val : ZMod N) - (k' : ZMod N) + (c : ZMod N)))
              ((ZMod.finEquiv M).symm ((ℓ.val : ZMod M) - (ℓ' : ZMod M)))) + w_p k ℓ

/-- Definitional formula for `uplinkReceivedDDFrac`. -/
theorem uplinkReceivedDDFrac_def {N M K_u : ℕ} [NeZero N] [NeZero M] (ρ_u : ℝ)
    (k_max ℓ_max : Fin K_u → ℕ) (b : Fin K_u → ℕ → ℕ → ℂ)
    (h_pq : Fin K_u → ℕ → ℕ → ℂ) (κ_pq : Fin K_u → ℕ → ℕ → ℝ)
    (x : Fin K_u → Matrix (Fin N) (Fin M) ℂ) (w_p : Matrix (Fin N) (Fin M) ℂ) :
    uplinkReceivedDDFrac ρ_u k_max ℓ_max b h_pq κ_pq x w_p =
      Matrix.of fun k ℓ ↦
        (Real.sqrt ρ_u : ℂ) *
          (∑ q : Fin K_u, ∑ k' ∈ Finset.range (k_max q + 1), ∑ ℓ' ∈ Finset.range (ℓ_max q + 1),
            b q k' ℓ' * ∑ c ∈ Finset.Ico (-((N : ℤ) / 2)) ((N : ℤ) / 2),
              h_pq q k' ℓ' * ddCrossTalkAlpha N M k' ℓ' (κ_pq q k' ℓ') k.val ℓ.val c *
                x q ((ZMod.finEquiv N).symm ((k.val : ZMod N) - (k' : ZMod N) + (c : ZMod N)))
                  ((ZMod.finEquiv M).symm ((ℓ.val : ZMod M) - (ℓ' : ZMod M)))) + w_p k ℓ := by
  rfl

/-- Entrywise evaluation of `uplinkReceivedDDFrac`. -/
@[simp, grind =]
theorem uplinkReceivedDDFrac_apply {N M K_u : ℕ} [NeZero N] [NeZero M] (ρ_u : ℝ)
    (k_max ℓ_max : Fin K_u → ℕ) (b : Fin K_u → ℕ → ℕ → ℂ)
    (h_pq : Fin K_u → ℕ → ℕ → ℂ) (κ_pq : Fin K_u → ℕ → ℕ → ℝ)
    (x : Fin K_u → Matrix (Fin N) (Fin M) ℂ) (w_p : Matrix (Fin N) (Fin M) ℂ)
    (k : Fin N) (ℓ : Fin M) :
    uplinkReceivedDDFrac ρ_u k_max ℓ_max b h_pq κ_pq x w_p k ℓ =
      (Real.sqrt ρ_u : ℂ) *
        (∑ q : Fin K_u, ∑ k' ∈ Finset.range (k_max q + 1), ∑ ℓ' ∈ Finset.range (ℓ_max q + 1),
          b q k' ℓ' * ∑ c ∈ Finset.Ico (-((N : ℤ) / 2)) ((N : ℤ) / 2),
            h_pq q k' ℓ' * ddCrossTalkAlpha N M k' ℓ' (κ_pq q k' ℓ') k.val ℓ.val c *
              x q ((ZMod.finEquiv N).symm ((k.val : ZMod N) - (k' : ZMod N) + (c : ZMod N)))
                ((ZMod.finEquiv M).symm ((ℓ.val : ZMod M) - (ℓ' : ZMod M)))) + w_p k ℓ := by
  rfl

end Papers.arxiv_2203_07588
