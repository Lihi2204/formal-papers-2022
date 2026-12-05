module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Miaowen Wen, Ertugrul Basar,
   George C. Alexandropoulos, Kyeong Jin Kim, H. Vincent Poor, "Channel Estimation and Multipath
   Diversity Reception for RIS-Empowered Broadband Wireless Systems Based on Cyclic-Prefixed
   Single-Carrier Transmission", arXiv:2201.02053 (v1), https://arxiv.org/abs/2201.02053.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_02053.SystemModel

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Maximum-Likelihood and Frequency-Domain ZF/MMSE Equalization for CPSC-RIS

Formalizes Sections II-B-2 and II-B-3 of Li et al. (`arXiv:2201.02053v1`): the time-domain
maximum-likelihood (ML) detection objective with estimated channel impulse response, the unitary
discrete Fourier transform (DFT) matrix on `ZMod N`, circulant channel eigendecomposition, the
frequency-domain input-output model, single-tap zero-forcing (ZF) and minimum mean-square error
(MMSE) frequency-domain equalization, exact noiseless ZF symbol recovery, ZF noise amplification in
spectral nulls, and equivalence with regularized time-domain linear equalization.

## Main declarations

- `Papers.arxiv_2201_02053.mlDetectorObj`,
  `Papers.arxiv_2201_02053.IsMLDetectorEstimate`,
  `Papers.arxiv_2201_02053.exists_isMLDetectorEstimate`: squared Euclidean distance objective
  $\|\mathbf{y} - \mathrm{cir}(\mathbf{x})\hat{\mathbf{g}}_{eq}\|^2$ minimized by the ML detector
  and existence of an optimal $M$-PSK ML estimate.
- `Papers.arxiv_2201_02053.unitaryDFTMatrix`: normalized $N \times N$ unitary DFT matrix
  $\mathbf{F}_{k,n} = N^{-1/2} e^{-2\pi i n k / N}$.
- `Papers.arxiv_2201_02053.unitaryDFTMatrix_conjTranspose_mul_self`,
  `Papers.arxiv_2201_02053.unitaryDFTMatrix_mul_conjTranspose`: unitarity
  $\mathbf{F}^H \mathbf{F} = \mathbf{I}$ and $\mathbf{F} \mathbf{F}^H = \mathbf{I}$.
- `Papers.arxiv_2201_02053.circulant_eq_conjTranspose_mul_diagonal_mul`: spectral decomposition
  $\mathrm{cir}(\mathbf{g}_{eq}) = \mathbf{F}^H \mathrm{diag}(\mathcal{F}\mathbf{g}_{eq})
  \mathbf{F}$.
- `Papers.arxiv_2201_02053.freqDomainReceived_eq`: frequency-domain received signal model
  $\mathbf{F}\mathbf{y} = \mathbf{\Lambda}\mathbf{x}_F + \mathbf{w}_F$.
- `Papers.arxiv_2201_02053.freqEqualizerWeight`,
  `Papers.arxiv_2201_02053.freqDomainEqualizer`: single-tap ZF ($c = 0$) and MMSE ($c = 1$)
  equalizer weights and time-domain reconstructed symbol estimate.
- `Papers.arxiv_2201_02053.zf_equalizer_exact_noiseless`,
  `Papers.arxiv_2201_02053.zf_equalizer_noisy_noise_amplification`,
  `Papers.arxiv_2201_02053.freqDomainEqualizer_eq_timeDomain_regularized`: exact noiseless ZF
  recovery, additive ZF noise enhancement, and equivalence with regularized time-domain inversion.

## Source correspondence

- `CPSC-RIS.tex`, Sections II-B-2 and II-B-3 (`L177-L205`),
  –.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix ZMod

namespace Papers.arxiv_2201_02053

/-! ### Maximum-Likelihood Detector Objective (Section II-B-2, ) -/

/-- Squared Euclidean distance objective `‖y - cir(x) g_hat‖²` minimized over candidate symbol
vectors `x` by the maximum-likelihood (ML) detector (`CPSC-RIS.tex`, ). -/
noncomputable def mlDetectorObj {N : ℕ} [NeZero N] (y x g_hat : ZMod N → ℂ) : ℝ :=
  ∑ i : ZMod N, ‖y i - (Matrix.circulant x *ᵥ g_hat) i‖ ^ 2

theorem mlDetectorObj_def {N : ℕ} [NeZero N] (y x g_hat : ZMod N → ℂ) :
    mlDetectorObj y x g_hat = ∑ i : ZMod N, ‖y i - (Matrix.circulant x *ᵥ g_hat) i‖ ^ 2 := by
  rfl

theorem mlDetectorObj_nonneg {N : ℕ} [NeZero N] (y x g_hat : ZMod N → ℂ) :
    0 ≤ mlDetectorObj y x g_hat := by
  rw [mlDetectorObj_def]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

theorem mlDetectorObj_noiseless_exact {N : ℕ} [NeZero N] (x g_hat : ZMod N → ℂ) :
    mlDetectorObj (Matrix.circulant x *ᵥ g_hat) x g_hat = 0 := by
  simp [mlDetectorObj_def]

theorem mlDetectorObj_eq_zero_iff {N : ℕ} [NeZero N] (y x g_hat : ZMod N → ℂ) :
    mlDetectorObj y x g_hat = 0 ↔ y = Matrix.circulant x *ᵥ g_hat := by
  rw [mlDetectorObj_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)]
  simp [sub_eq_zero, funext_iff]

/-- Predicate characterizing an optimal `M`-PSK ML detector estimate
`x_hat ∈ argmin_{x ∈ X^N} ‖y - cir(x) g_hat‖²` (`CPSC-RIS.tex`, ). -/
def IsMLDetectorEstimate {N : ℕ} [NeZero N] (M : ℕ) (y g_hat x_hat : ZMod N → ℂ) : Prop :=
  IsPSKVector M x_hat ∧
    ∀ x : ZMod N → ℂ, IsPSKVector M x → mlDetectorObj y x_hat g_hat ≤ mlDetectorObj y x g_hat

theorem isMLDetectorEstimate_def {N : ℕ} [NeZero N] (M : ℕ) (y g_hat x_hat : ZMod N → ℂ) :
    IsMLDetectorEstimate M y g_hat x_hat =
      (IsPSKVector M x_hat ∧
        ∀ x : ZMod N → ℂ, IsPSKVector M x →
          mlDetectorObj y x_hat g_hat ≤ mlDetectorObj y x g_hat) := by
  rfl

/-- Existence of an optimal `M`-PSK ML detector estimate for every `M ≥ 1`
(`CPSC-RIS.tex`, ). -/
theorem exists_isMLDetectorEstimate {N M : ℕ} [NeZero N] (hM : 0 < M)
    (y g_hat : ZMod N → ℂ) : ∃ x_hat : ZMod N → ℂ, IsMLDetectorEstimate M y g_hat x_hat := by
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let codeVec (c : ZMod N → Fin M) : ZMod N → ℂ := fun n ↦ pskSymbol M (c n)
  obtain ⟨c₀, _, hc₀⟩ := Finset.univ.exists_min_image
    (fun c : ZMod N → Fin M ↦ mlDetectorObj y (codeVec c) g_hat) Finset.univ_nonempty
  refine ⟨codeVec c₀, ?_, fun x hx ↦ ?_⟩
  · rw [isPSKVector_def]
    exact fun n ↦ ⟨c₀ n, rfl⟩
  · rw [isPSKVector_def] at hx
    choose c hc using hx
    have hx_eq : x = codeVec c := funext hc
    rw [hx_eq]
    exact hc₀ c (Finset.mem_univ c)

/-! ### Unitary DFT Matrix and Circulant Eigendecomposition (Section II-B-3, eqs. `(15)`–`(16)`) -/

/-- The `N × N` unitary discrete Fourier transform (DFT) matrix `F` with `(k, n)`-entry
`N^(-1/2) * exp(-2π i n k / N)` (`CPSC-RIS.tex`, eqs. `(15)`–`(16)`). -/
noncomputable def unitaryDFTMatrix (N : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.of fun k n ↦ (Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (-(n * k))

theorem unitaryDFTMatrix_def (N : ℕ) [NeZero N] :
    unitaryDFTMatrix N = Matrix.of fun k n ↦ (Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (-(n * k)) := by
  rfl

@[simp]
theorem unitaryDFTMatrix_apply (N : ℕ) [NeZero N] (k n : ZMod N) :
    unitaryDFTMatrix N k n = (Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (-(n * k)) := by
  rfl

private theorem star_stdAddChar {N : ℕ} [NeZero N] (a : ZMod N) :
    star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  have h1 : ZMod.stdAddChar a * ZMod.stdAddChar (-a) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have h2 : ZMod.stdAddChar a * star (ZMod.stdAddChar a) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, AddChar.norm_apply,
      one_pow, Complex.ofReal_one]
  have hne : ZMod.stdAddChar a ≠ 0 := by
    rw [← norm_ne_zero_iff, AddChar.norm_apply]
    exact one_ne_zero
  exact mul_left_cancel₀ hne (h2.trans h1.symm)

theorem unitaryDFTMatrix_conjTranspose_apply (N : ℕ) [NeZero N] (n k : ZMod N) :
    (unitaryDFTMatrix N)ᴴ n k = (Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (n * k) := by
  simp [Matrix.conjTranspose_apply, unitaryDFTMatrix_apply, star_stdAddChar]

/-- Multiplying a time-domain vector `x : ZMod N → ℂ` by `unitaryDFTMatrix N` computes its
unitarily scaled DFT `N^(-1/2) * 𝓕 x`. -/
theorem unitaryDFTMatrix_mulVec_apply {N : ℕ} [NeZero N] (x : ZMod N → ℂ) (k : ZMod N) :
    (unitaryDFTMatrix N *ᵥ x) k = (Real.sqrt N : ℂ)⁻¹ * 𝓕 x k := by
  simp only [Matrix.mulVec, dotProduct, unitaryDFTMatrix_apply, ZMod.dft_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

/-- Multiplying a frequency-domain vector `X : ZMod N → ℂ` by `(unitaryDFTMatrix N)ᴴ` computes
its unitarily scaled inverse DFT `N^(1/2) * 𝓕⁻ X`. -/
theorem unitaryDFTMatrix_conjTranspose_mulVec_apply {N : ℕ} [NeZero N]
    (X : ZMod N → ℂ) (n : ZMod N) :
    ((unitaryDFTMatrix N)ᴴ *ᵥ X) n = (Real.sqrt N : ℂ) * 𝓕⁻ X n := by
  have hsqrt_ne : (Real.sqrt N : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).ne'
  have hscale : (Real.sqrt N : ℂ) * (N : ℂ)⁻¹ = (Real.sqrt N : ℂ)⁻¹ := by
    have hsq : (Real.sqrt N : ℂ) * (Real.sqrt N : ℂ) = (N : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg N)
    rw [← hsq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul]
  simp only [Matrix.mulVec, dotProduct, unitaryDFTMatrix_conjTranspose_apply, ZMod.invDFT_apply,
    smul_eq_mul, Finset.mul_sum, ← mul_assoc, hscale]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm n k]

theorem unitaryDFTMatrix_conjTranspose_mulVec_mulVec {N : ℕ} [NeZero N] (x : ZMod N → ℂ) :
    (unitaryDFTMatrix N)ᴴ *ᵥ (unitaryDFTMatrix N *ᵥ x) = x := by
  have hsqrt_ne : (Real.sqrt N : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).ne'
  ext n
  rw [unitaryDFTMatrix_conjTranspose_mulVec_apply]
  have hvec : (unitaryDFTMatrix N *ᵥ x) = (Real.sqrt N : ℂ)⁻¹ • 𝓕 x := by
    ext k
    exact unitaryDFTMatrix_mulVec_apply x k
  rw [hvec, ZMod.dft.symm.map_smul, Pi.smul_apply, smul_eq_mul, ZMod.dft.symm_apply_apply,
    mul_inv_cancel_left₀ hsqrt_ne]

theorem unitaryDFTMatrix_mulVec_conjTranspose_mulVec {N : ℕ} [NeZero N] (X : ZMod N → ℂ) :
    unitaryDFTMatrix N *ᵥ ((unitaryDFTMatrix N)ᴴ *ᵥ X) = X := by
  have hsqrt_ne : (Real.sqrt N : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).ne'
  ext k
  rw [unitaryDFTMatrix_mulVec_apply]
  have hvec : ((unitaryDFTMatrix N)ᴴ *ᵥ X) = (Real.sqrt N : ℂ) • 𝓕⁻ X := by
    ext n
    exact unitaryDFTMatrix_conjTranspose_mulVec_apply X n
  rw [hvec, ZMod.dft.map_smul, Pi.smul_apply, smul_eq_mul, ZMod.dft.apply_symm_apply,
    inv_mul_cancel_left₀ hsqrt_ne]

/-- Left unitarity `Fᴴ * F = I` of the normalized DFT matrix (`CPSC-RIS.tex`, Section II-B-3). -/
theorem unitaryDFTMatrix_conjTranspose_mul_self (N : ℕ) [NeZero N] :
    (unitaryDFTMatrix N)ᴴ * unitaryDFTMatrix N = 1 := by
  ext i j
  have h := congr_fun (unitaryDFTMatrix_conjTranspose_mulVec_mulVec (Pi.single j (1 : ℂ))) i
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at h
  simpa [Matrix.col_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using h

/-- Right unitarity `F * Fᴴ = I` of the normalized DFT matrix (`CPSC-RIS.tex`, Section II-B-3). -/
theorem unitaryDFTMatrix_mul_conjTranspose (N : ℕ) [NeZero N] :
    unitaryDFTMatrix N * (unitaryDFTMatrix N)ᴴ = 1 := by
  ext i j
  have h := congr_fun (unitaryDFTMatrix_mulVec_conjTranspose_mulVec (Pi.single j (1 : ℂ))) i
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at h
  simpa [Matrix.col_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using h

private theorem circulant_mulVec_eq_cyclicConv {N : ℕ} [NeZero N] (g x : ZMod N → ℂ) :
    Matrix.circulant g *ᵥ x = ZMod.cyclicConv g x := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply, ZMod.cyclicConv_apply]
  have hcomp := Equiv.sum_comp (Equiv.subLeft i) (fun t ↦ g t * x (i - t))
  simp only [Equiv.subLeft_apply, sub_sub_cancel] at hcomp
  exact hcomp

/-- **Circulant Eigendecomposition** (`CPSC-RIS.tex`, eqs. `(15)`–`(16)`):
any right circulant matrix `cir(g_eq)` diagonalizes in the unitary DFT basis as
`cir(g_eq) = Fᴴ * diag(𝓕 g_eq) * F`. -/
theorem circulant_eq_conjTranspose_mul_diagonal_mul {N : ℕ} [NeZero N] (g_eq : ZMod N → ℂ) :
    Matrix.circulant g_eq =
      (unitaryDFTMatrix N)ᴴ * Matrix.diagonal (𝓕 g_eq) * unitaryDFTMatrix N := by
  ext i j
  have hvec : ∀ x : ZMod N → ℂ,
      Matrix.circulant g_eq *ᵥ x =
        ((unitaryDFTMatrix N)ᴴ * Matrix.diagonal (𝓕 g_eq) * unitaryDFTMatrix N) *ᵥ x := by
    intro x
    have hdiag : Matrix.diagonal (𝓕 g_eq) *ᵥ (unitaryDFTMatrix N *ᵥ x) =
        unitaryDFTMatrix N *ᵥ (Matrix.circulant g_eq *ᵥ x) := by
      ext k
      rw [Matrix.mulVec_diagonal, unitaryDFTMatrix_mulVec_apply, unitaryDFTMatrix_mulVec_apply,
        circulant_mulVec_eq_cyclicConv, ZMod.dft_cyclicConv_apply]
      ring
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdiag,
      unitaryDFTMatrix_conjTranspose_mulVec_mulVec]
  have h := congr_fun (hvec (Pi.single j (1 : ℂ))) i
  simpa [Matrix.mulVec_single_one, Matrix.col_apply] using h

/-! ### Frequency-Domain Received Signal and ZF/MMSE Equalization (eqs. `(17)`–`(19)`) -/

/-- **Frequency-Domain Received Signal Model** (`CPSC-RIS.tex`, eq. `(17)`):
applying `unitaryDFTMatrix N` to `y = cir(g_eq) x + w` yields `y_F = Λ x_F + w_F` where
`Λ = diag(𝓕 g_eq)`. -/
theorem freqDomainReceived_eq {N : ℕ} [NeZero N] (g_eq x w : ZMod N → ℂ) :
    unitaryDFTMatrix N *ᵥ (Matrix.circulant g_eq *ᵥ x + w) =
      Matrix.diagonal (𝓕 g_eq) *ᵥ (unitaryDFTMatrix N *ᵥ x) + unitaryDFTMatrix N *ᵥ w := by
  rw [Matrix.mulVec_add, circulant_eq_conjTranspose_mul_diagonal_mul]
  congr 1
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    unitaryDFTMatrix_mul_conjTranspose, Matrix.one_mulVec]

theorem freqDomainReceived_apply {N : ℕ} [NeZero N] (g_eq x w : ZMod N → ℂ) (k : ZMod N) :
    (unitaryDFTMatrix N *ᵥ (Matrix.circulant g_eq *ᵥ x + w)) k =
      𝓕 g_eq k * (unitaryDFTMatrix N *ᵥ x) k + (unitaryDFTMatrix N *ᵥ w) k := by
  rw [freqDomainReceived_eq, Pi.add_apply, Matrix.mulVec_diagonal]

/-- Single-tap frequency-domain ZF/MMSE equalizer weight
`ϕ(k) = lam(k)* / (|lam(k)|² + c N_0)` (`CPSC-RIS.tex`, eq. `(18)`), where `c = 0` yields the ZF
equalizer and `c = 1` yields the MMSE equalizer. -/
noncomputable def freqEqualizerWeight {N : ℕ} (lam : ZMod N → ℂ) (N_0 c : ℝ) (k : ZMod N) : ℂ :=
  star (lam k) / (((‖lam k‖ ^ 2 : ℝ) : ℂ) + ((c * N_0 : ℝ) : ℂ))

theorem freqEqualizerWeight_def {N : ℕ} (lam : ZMod N → ℂ) (N_0 c : ℝ) :
    freqEqualizerWeight lam N_0 c =
      fun k ↦ star (lam k) / (((‖lam k‖ ^ 2 : ℝ) : ℂ) + ((c * N_0 : ℝ) : ℂ)) := by
  rfl

@[simp]
theorem freqEqualizerWeight_apply {N : ℕ} (lam : ZMod N → ℂ) (N_0 c : ℝ) (k : ZMod N) :
    freqEqualizerWeight lam N_0 c k =
      star (lam k) / (((‖lam k‖ ^ 2 : ℝ) : ℂ) + ((c * N_0 : ℝ) : ℂ)) := by
  rfl

theorem freqEqualizerWeight_zf {N : ℕ} (lam : ZMod N → ℂ) (N_0 : ℝ) {k : ZMod N}
    (hk : lam k ≠ 0) : freqEqualizerWeight lam N_0 0 k = (lam k)⁻¹ := by
  rw [freqEqualizerWeight_apply]
  have hnorm : ((‖lam k‖ ^ 2 : ℝ) : ℂ) = lam k * star (lam k) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.star_def, ← Complex.mul_conj]
  have hstar : star (lam k) ≠ 0 := star_ne_zero.mpr hk
  simp only [zero_mul, Complex.ofReal_zero, add_zero, hnorm]
  field_simp [hk, hstar]

theorem freqEqualizerWeight_mmse {N : ℕ} (lam : ZMod N → ℂ) (N_0 : ℝ) (k : ZMod N) :
    freqEqualizerWeight lam N_0 1 k =
      star (lam k) / (((‖lam k‖ ^ 2 : ℝ) : ℂ) + (N_0 : ℂ)) := by
  simp [freqEqualizerWeight_apply]

/-- Frequency-domain ZF/MMSE equalizer output `x_hat = Fᴴ diag(ϕ) F y` (`CPSC-RIS.tex`,
eqs. `(18)`–`(19)`). -/
noncomputable def freqDomainEqualizer {N : ℕ} [NeZero N] (g_eq : ZMod N → ℂ) (N_0 c : ℝ)
    (y : ZMod N → ℂ) : ZMod N → ℂ :=
  (unitaryDFTMatrix N)ᴴ *ᵥ
    (Matrix.diagonal (freqEqualizerWeight (𝓕 g_eq) N_0 c) *ᵥ (unitaryDFTMatrix N *ᵥ y))

theorem freqDomainEqualizer_def {N : ℕ} [NeZero N] (g_eq : ZMod N → ℂ) (N_0 c : ℝ)
    (y : ZMod N → ℂ) :
    freqDomainEqualizer g_eq N_0 c y =
      (unitaryDFTMatrix N)ᴴ *ᵥ
        (Matrix.diagonal (freqEqualizerWeight (𝓕 g_eq) N_0 c) *ᵥ (unitaryDFTMatrix N *ᵥ y)) := by
  rfl

/-- **Exact Noiseless Zero-Forcing Recovery** (`CPSC-RIS.tex`, eqs. `(17)`–`(19)`):
when all channel frequency responses `𝓕 g_eq k` are nonzero and noise vanishes, the ZF equalizer
(`c = 0`) recovers `x` identically. -/
theorem zf_equalizer_exact_noiseless {N : ℕ} [NeZero N] (g_eq x : ZMod N → ℂ) (N_0 : ℝ)
    (h : ∀ k : ZMod N, 𝓕 g_eq k ≠ 0) :
    freqDomainEqualizer g_eq N_0 0 (Matrix.circulant g_eq *ᵥ x) = x := by
  rw [freqDomainEqualizer_def]
  have hfy : unitaryDFTMatrix N *ᵥ (Matrix.circulant g_eq *ᵥ x) =
      Matrix.diagonal (𝓕 g_eq) *ᵥ (unitaryDFTMatrix N *ᵥ x) := by
    have h17 := freqDomainReceived_eq g_eq x 0
    simpa [Matrix.mulVec_zero, add_zero] using h17
  rw [hfy, Matrix.mulVec_mulVec _ (Matrix.diagonal _) (Matrix.diagonal _),
    Matrix.diagonal_mul_diagonal]
  have hdiag : (fun i ↦ freqEqualizerWeight (𝓕 g_eq) N_0 0 i * 𝓕 g_eq i) = fun _ ↦ 1 := by
    ext k
    rw [freqEqualizerWeight_zf (𝓕 g_eq) N_0 (h k), inv_mul_cancel₀ (h k)]
  rw [hdiag, Matrix.diagonal_one, Matrix.one_mulVec, unitaryDFTMatrix_conjTranspose_mulVec_mulVec]

/-- **ZF Additive Noise Decomposition** (`CPSC-RIS.tex`, Section II-B-3):
under additive noise `w`, ZF equalization (`c = 0`) decomposes into the exact transmitted vector `x`
plus spectrally inverted noise `Fᴴ diag((𝓕 g_eq k)⁻¹) F w`, exhibiting noise enhancement at
frequencies in deep fades. -/
theorem zf_equalizer_noisy_noise_amplification {N : ℕ} [NeZero N] (g_eq x w : ZMod N → ℂ)
    (N_0 : ℝ) (h : ∀ k : ZMod N, 𝓕 g_eq k ≠ 0) :
    freqDomainEqualizer g_eq N_0 0 (Matrix.circulant g_eq *ᵥ x + w) =
      x + (unitaryDFTMatrix N)ᴴ *ᵥ
        (Matrix.diagonal (fun k ↦ (𝓕 g_eq k)⁻¹) *ᵥ (unitaryDFTMatrix N *ᵥ w)) := by
  rw [freqDomainEqualizer_def, Matrix.mulVec_add (unitaryDFTMatrix N),
    Matrix.mulVec_add (Matrix.diagonal _), Matrix.mulVec_add (unitaryDFTMatrix N)ᴴ]
  congr 1
  · exact zf_equalizer_exact_noiseless g_eq x N_0 h
  · congr 1
    ext k
    rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal,
      freqEqualizerWeight_zf (𝓕 g_eq) N_0 (h k)]

/-- **Equivalence with Time-Domain Regularized Linear Equalization** (`CPSC-RIS.tex`,
eqs. `(18)`–`(19)`):
whenever `|𝓕 g_eq k|² + c N_0 ≠ 0` for all `k`, frequency-domain ZF/MMSE equalization coincides with
the regularized time-domain linear filter `(G_eq^H G_eq + c N_0 I)⁻¹ G_eq^H y`. -/
theorem freqDomainEqualizer_eq_timeDomain_regularized {N : ℕ} [NeZero N] (g_eq y : ZMod N → ℂ)
    (N_0 c : ℝ) (h : ∀ k : ZMod N, ((‖𝓕 g_eq k‖ ^ 2 : ℝ) : ℂ) + ((c * N_0 : ℝ) : ℂ) ≠ 0) :
    freqDomainEqualizer g_eq N_0 c y =
      ((Matrix.circulant g_eq)ᴴ * Matrix.circulant g_eq + ((c * N_0 : ℝ) : ℂ) • 1)⁻¹ *ᵥ
        ((Matrix.circulant g_eq)ᴴ *ᵥ y) := by
  let F := unitaryDFTMatrix N
  let Λ := Matrix.diagonal (𝓕 g_eq)
  let α : ℂ := ((c * N_0 : ℝ) : ℂ)
  let d : ZMod N → ℂ := fun k ↦ ((‖𝓕 g_eq k‖ ^ 2 : ℝ) : ℂ) + α
  have hFHF : Fᴴ * F = 1 := unitaryDFTMatrix_conjTranspose_mul_self N
  have hFFH : F * Fᴴ = 1 := unitaryDFTMatrix_mul_conjTranspose N
  have hG : Matrix.circulant g_eq = Fᴴ * Λ * F :=
    circulant_eq_conjTranspose_mul_diagonal_mul g_eq
  have hGH : (Matrix.circulant g_eq)ᴴ = Fᴴ * Λᴴ * F := by
    rw [hG, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hΛHΛ : Λᴴ * Λ = Matrix.diagonal (fun k ↦ ((‖𝓕 g_eq k‖ ^ 2 : ℝ) : ℂ)) := by
    dsimp [Λ]
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    ext k
    rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hgram :
      (Matrix.circulant g_eq)ᴴ * Matrix.circulant g_eq + α • 1 =
        Fᴴ * Matrix.diagonal d * F := by
    have hprod :
        (Matrix.circulant g_eq)ᴴ * Matrix.circulant g_eq = Fᴴ * (Λᴴ * Λ) * F := by
      calc (Matrix.circulant g_eq)ᴴ * Matrix.circulant g_eq
          = (Fᴴ * Λᴴ * F) * (Fᴴ * Λ * F) := by rw [hGH, hG]
        _ = Fᴴ * Λᴴ * (F * Fᴴ) * Λ * F := by simp only [Matrix.mul_assoc]
        _ = Fᴴ * (Λᴴ * Λ) * F := by rw [hFFH, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hα : α • (1 : Matrix (ZMod N) (ZMod N) ℂ) = Fᴴ * Matrix.diagonal (fun _ ↦ α) * F := by
      calc α • (1 : Matrix (ZMod N) (ZMod N) ℂ)
          = α • (Fᴴ * F) := by rw [hFHF]
        _ = Fᴴ * (α • (1 : Matrix (ZMod N) (ZMod N) ℂ)) * F := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        _ = Fᴴ * Matrix.diagonal (fun _ ↦ α) * F := by
          rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul]
          simp [Pi.smul_def, smul_eq_mul, mul_one]
    rw [hprod, hα, ← Matrix.add_mul, ← Matrix.mul_add, hΛHΛ, Matrix.diagonal_add]
  have hright_inv :
      (Fᴴ * Matrix.diagonal d * F) * (Fᴴ * Matrix.diagonal (fun k ↦ (d k)⁻¹) * F) = 1 := by
    calc (Fᴴ * Matrix.diagonal d * F) * (Fᴴ * Matrix.diagonal (fun k ↦ (d k)⁻¹) * F)
        = Fᴴ * Matrix.diagonal d * (F * Fᴴ) * Matrix.diagonal (fun k ↦ (d k)⁻¹) * F := by
          simp only [Matrix.mul_assoc]
      _ = Fᴴ * (Matrix.diagonal d * Matrix.diagonal (fun k ↦ (d k)⁻¹)) * F := by
          rw [hFFH, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Fᴴ * 1 * F := by
          rw [Matrix.diagonal_mul_diagonal]
          have h1 : (fun i ↦ d i * (d i)⁻¹) = fun _ ↦ 1 := by
            ext k; exact mul_inv_cancel₀ (h k)
          rw [h1, Matrix.diagonal_one]
      _ = 1 := by rw [Matrix.mul_one, hFHF]
  have hinv :
      ((Matrix.circulant g_eq)ᴴ * Matrix.circulant g_eq + α • 1)⁻¹ =
        Fᴴ * Matrix.diagonal (fun k ↦ (d k)⁻¹) * F := by
    rw [hgram]
    exact Matrix.inv_eq_right_inv hright_inv
  rw [hinv, hGH, Matrix.mulVec_mulVec]
  have hmat :
      (Fᴴ * Matrix.diagonal (fun k ↦ (d k)⁻¹) * F) * (Fᴴ * Λᴴ * F) =
        Fᴴ * Matrix.diagonal (freqEqualizerWeight (𝓕 g_eq) N_0 c) * F := by
    calc (Fᴴ * Matrix.diagonal (fun k ↦ (d k)⁻¹) * F) * (Fᴴ * Λᴴ * F)
        = Fᴴ * Matrix.diagonal (fun k ↦ (d k)⁻¹) * (F * Fᴴ) * Λᴴ * F := by
          simp only [Matrix.mul_assoc]
      _ = Fᴴ * (Matrix.diagonal (fun k ↦ (d k)⁻¹) * Λᴴ) * F := by
          rw [hFFH, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Fᴴ * Matrix.diagonal (freqEqualizerWeight (𝓕 g_eq) N_0 c) * F := by
          dsimp [Λ, d, α]
          rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
          congr 1
          congr 1
          congr 1
          ext k
          rw [Pi.star_apply, freqEqualizerWeight_apply, div_eq_inv_mul]
  rw [hmat, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rfl

end Papers.arxiv_2201_02053

end
