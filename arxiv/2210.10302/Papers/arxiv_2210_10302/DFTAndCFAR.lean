module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Menghuai Xu, Jiang Zhu, Jun Fang, Ning
   Zhang, Zhiwei Xu, "CFAR based NOMP for Line Spectral Estimation and Detection",
   arXiv:2210.10302 (v1), https://arxiv.org/abs/2210.10302. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_10302.Defs
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
public import TauCeti.Probability.Distributions.Exponential.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Normalized Multidimensional DFT, AWGN Preservation, and CA-CFAR (`arXiv:2210.10302v1`)

This module formalizes the normalized multidimensional Discrete Fourier Transform (DFT), unitary
preservation of proper complex additive white Gaussian noise (AWGN), noise-aware NOMP thresholding,
cell-averaging CFAR (CA-CFAR) estimation, soft CFAR scoring, and deterministic and distributional
CFAR scale invariance from Section III-A of Menghuai Xu, Jiang Zhu, Jun Fang, Ning Zhang, and
Zhiwei Xu, *CFAR based NOMP for Line Spectral Estimation and Detection* (`arXiv:2210.10302v1`),
proved in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_10302.normalizedDFT`, `Papers.arxiv_2210_10302.normalizedIDFT`,
  `Papers.arxiv_2210_10302.normalizedDFTMatrix`,
  `Papers.arxiv_2210_10302.normalizedDFTLinearIsometryEquiv`: normalized $D$-dimensional DFT
  and IDFT, unitarity (`normalizedDFTMatrix_mul_conjTranspose`,
  `normalizedDFTMatrix_conjTranspose_mul`), mutual inversion (`normalizedIDFT_normalizedDFT`,
  `normalizedDFT_normalizedIDFT`), and Parseval/Plancherel identities (`inner_normalizedDFT`,
  `sum_normSq_normalizedDFT`, `norm_normalizedDFT`).
- `Papers.arxiv_2210_10302.awgnTensorMeasure`: centered i.i.d. proper complex AWGN tensor law
  $\mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I})$, with unitary DFT invariance
  (`hasLaw_normalizedDFT_of_awgn`), marginal exponential bin-power law
  (`hasLaw_normSq_normalizedDFT_of_awgn`), and mutual bin independence
  (`iIndepFun_normalizedDFT_of_awgn`, `iIndepFun_normSq_normalizedDFT_of_awgn`).
- `Papers.arxiv_2210_10302.peakCell`, `Papers.arxiv_2210_10302.nompThreshold`,
  `Papers.arxiv_2210_10302.glrtNoiseAware`, `Papers.arxiv_2210_10302.caNoiseVarEst`,
  `Papers.arxiv_2210_10302.cfarTestStat`, `Papers.arxiv_2210_10302.softCFARScore`:
  spectral peak localization (`normSq_normalizedDFT_le_peakCell`,
  `normSq_normalizedDFT_peakCell_eq`), NOMP threshold (`one_sub_one_sub_exp_neg_nompThreshold_pow`),
  GLRT, CA-CFAR variance estimator, test statistic, soft CFAR score (`softCFARScore_pos_iff`),
  and deterministic and distributional scale invariance (`normSq_normalizedDFT_peakCell_smul`,
  `caNoiseVarEst_smul_of_eq`, `cfarTestStat_smul`, `softCFARScore_smul`,
  `identDistrib_cfarTestStat_of_awgn`, `identDistrib_softCFARScore_of_awgn`,
  `cfar_invariance_of_randomScale_awgn`).

## Source correspondence

- `single12.tex` (`arXiv:2210.10302v1`), Section III-A
  (`\label{detdesign}`):
  - `\label{GLRTnoiseaware}`: `glrtNoiseAware`; `\label{sigmaest}`: `caNoiseVarEst`;
    `\label{GLRT_noiseunknown}`: `cfarTestStat`.
  - `\label{DdimDFT}`: `normalizedDFT`, `normalizedIDFT`, `normalizedDFTMatrix`,
    `normalizedDFTLinearIsometryEquiv`, `inner_normalizedDFT`, `sum_normSq_normalizedDFT`.
  - `\label{definekpeak}`: `peakCell`, `normSq_normalizedDFT_le_peakCell`,
    `normSq_normalizedDFT_peakCell_eq`.
  - `\label{the threshold of NOMP}`: `nompThreshold`,
    `one_sub_one_sub_exp_neg_nompThreshold_pow`.
  - Spectrum-domain AWGN invariance: `awgnTensorMeasure`, `hasLaw_normalizedDFT_of_awgn`,
    `hasLaw_normSq_normalizedDFT_of_awgn`, `iIndepFun_normalizedDFT_of_awgn`,
    `iIndepFun_normSq_normalizedDFT_of_awgn`.
  - `\label{deltadef}` & Algorithm 1 (`\label{CFARdetector}`): `softCFARScore`,
    `softCFARScore_pos_iff`, and CFAR scale-invariance theorems.
-/

@[expose] public section

namespace Papers.arxiv_2210_10302

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder ENNReal

section NormalizedDFT

private lemma sum_exp_two_pi_mul_I_div_eq {M : ℕ} (hM : M ≠ 0) (a b : Fin M) :
    ∑ m : Fin M, Complex.exp
        (Complex.I * (2 * Real.pi * ((b : ℂ) - (a : ℂ)) * (m : ℂ) / (M : ℂ))) =
      if a = b then (M : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * ((b : ℂ) - (a : ℂ)) / (M : ℂ)))
  have hterm (m : Fin M) :
      Complex.exp (Complex.I * (2 * Real.pi * ((b : ℂ) - (a : ℂ)) * (m : ℂ) / (M : ℂ))) =
        ζ ^ (m : ℕ) := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hterm, Fin.sum_univ_eq_sum_range]
  split_ifs with hab
  · subst hab; simp [ζ]
  · have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
    have hpow : ζ ^ M = 1 := by
      rw [← Complex.exp_nat_mul, show (M : ℂ) *
          (Complex.I * (2 * Real.pi * ((b : ℂ) - (a : ℂ)) / (M : ℂ))) =
          (((b : ℤ) - (a : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) from by
        field_simp [hM_ne]; push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I ((b : ℤ) - (a : ℤ))
    have hζ_ne : ζ ≠ 1 := by
      intro hζ
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hζ
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hcast : (((b : ℤ) - (a : ℤ) : ℤ) : ℂ) = ((k * (M : ℤ) : ℤ) : ℂ) :=
        mul_right_cancel₀ h2piI <| by
          calc (((b : ℤ) - (a : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
              = Complex.I * (2 * Real.pi * ((b : ℂ) - (a : ℂ)) / (M : ℂ)) * (M : ℂ) := by
                field_simp [hM_ne]; push_cast; ring
            _ = (k : ℂ) * (2 * Real.pi * Complex.I) * (M : ℂ) :=
                congrArg (fun z : ℂ ↦ z * (M : ℂ)) hk
            _ = ((k * (M : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      have hint : (b : ℤ) - (a : ℤ) = k * (M : ℤ) := Int.cast_inj.mp hcast
      have ⟨ha_nn, ha_lt⟩ : (0 : ℤ) ≤ a ∧ (a : ℤ) < M :=
        ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr a.isLt⟩
      have ⟨hb_nn, hb_lt⟩ : (0 : ℤ) ≤ b ∧ (b : ℤ) < M :=
        ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr b.isLt⟩
      rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
      · have hk_le : k ≤ -1 := Int.le_sub_one_of_lt hk_neg; nlinarith
      · simp only [zero_mul, sub_eq_zero, Int.ofNat_inj] at hint; exact hab (Fin.ext hint.symm)
      · have hk_ge : (1 : ℤ) ≤ k := Int.add_one_le_of_lt hk_pos; nlinarith
    have hgeom := geom_sum_mul ζ M
    rw [hpow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)

/-- Normalized $D$-dimensional Discrete Fourier Transform (DFT) mapping a signal tensor
$\mathcal{Y}$ in `SignalTensor D N` to its spectrum $\tilde{\mathcal{Y}}$ in `SignalTensor D N`. -/
noncomputable def normalizedDFT {D : ℕ} (N : Fin D → ℕ)
    (Y : SignalTensor D N) : SignalTensor D N :=
  WithLp.toLp 2 fun k : ∀ d : Fin D, Fin (N d) ↦
    ((Real.sqrt (∏ d : Fin D, (N d : ℝ)) : ℝ) : ℂ)⁻¹ * ∑ n : ∀ d : Fin D, Fin (N d),
      (∏ d : Fin D, Complex.exp
        (-(Complex.I * (2 * Real.pi * (k d : ℂ) * (n d : ℂ) / (N d : ℂ))))) * Y n

theorem normalizedDFT_def {D : ℕ} (N : Fin D → ℕ) (Y : SignalTensor D N) :
    normalizedDFT N Y = WithLp.toLp 2 fun k : ∀ d : Fin D, Fin (N d) ↦
      ((Real.sqrt (∏ d : Fin D, (N d : ℝ)) : ℝ) : ℂ)⁻¹ * ∑ n : ∀ d : Fin D, Fin (N d),
        (∏ d : Fin D, Complex.exp
          (-(Complex.I * (2 * Real.pi * (k d : ℂ) * (n d : ℂ) / (N d : ℂ))))) * Y n := rfl

@[simp, grind =]
theorem normalizedDFT_apply {D : ℕ} (N : Fin D → ℕ) (Y : SignalTensor D N)
    (k : ∀ d : Fin D, Fin (N d)) :
    normalizedDFT N Y k = ((Real.sqrt (∏ d : Fin D, (N d : ℝ)) : ℝ) : ℂ)⁻¹ *
      ∑ n : ∀ d : Fin D, Fin (N d), (∏ d : Fin D, Complex.exp
        (-(Complex.I * (2 * Real.pi * (k d : ℂ) * (n d : ℂ) / (N d : ℂ))))) * Y n := rfl

/-- Normalized $D$-dimensional Inverse Discrete Fourier Transform (IDFT) mapping a spectrum
$\tilde{\mathcal{Y}}$ in `SignalTensor D N` back to the spatial/temporal tensor domain. -/
noncomputable def normalizedIDFT {D : ℕ} (N : Fin D → ℕ)
    (Z : SignalTensor D N) : SignalTensor D N :=
  WithLp.toLp 2 fun n : ∀ d : Fin D, Fin (N d) ↦
    ((Real.sqrt (∏ d : Fin D, (N d : ℝ)) : ℝ) : ℂ)⁻¹ * ∑ k : ∀ d : Fin D, Fin (N d),
      (∏ d : Fin D, Complex.exp
        (Complex.I * (2 * Real.pi * (k d : ℂ) * (n d : ℂ) / (N d : ℂ)))) * Z k

theorem normalizedIDFT_def {D : ℕ} (N : Fin D → ℕ) (Z : SignalTensor D N) :
    normalizedIDFT N Z = WithLp.toLp 2 fun n : ∀ d : Fin D, Fin (N d) ↦
      ((Real.sqrt (∏ d : Fin D, (N d : ℝ)) : ℝ) : ℂ)⁻¹ * ∑ k : ∀ d : Fin D, Fin (N d),
        (∏ d : Fin D, Complex.exp
          (Complex.I * (2 * Real.pi * (k d : ℂ) * (n d : ℂ) / (N d : ℂ)))) * Z k := rfl

@[simp, grind =]
theorem normalizedIDFT_apply {D : ℕ} (N : Fin D → ℕ) (Z : SignalTensor D N)
    (n : ∀ d : Fin D, Fin (N d)) :
    normalizedIDFT N Z n = ((Real.sqrt (∏ d : Fin D, (N d : ℝ)) : ℝ) : ℂ)⁻¹ *
      ∑ k : ∀ d : Fin D, Fin (N d), (∏ d : Fin D, Complex.exp
        (Complex.I * (2 * Real.pi * (k d : ℂ) * (n d : ℂ) / (N d : ℂ)))) * Z k := rfl

/-- Unitary matrix representing the normalized $D$-dimensional DFT on tensor coordinates. -/
noncomputable def normalizedDFTMatrix {D : ℕ} (N : Fin D → ℕ) :
    Matrix (∀ d : Fin D, Fin (N d)) (∀ d : Fin D, Fin (N d)) ℂ :=
  Matrix.of fun k n ↦ ((Real.sqrt (∏ d : Fin D, (N d : ℝ)) : ℝ) : ℂ)⁻¹ *
    ∏ d : Fin D, Complex.exp (-(Complex.I * (2 * Real.pi * (k d : ℂ) * (n d : ℂ) / (N d : ℂ))))

theorem normalizedDFTMatrix_def {D : ℕ} (N : Fin D → ℕ) :
    normalizedDFTMatrix N = Matrix.of fun k n ↦
      ((Real.sqrt (∏ d : Fin D, (N d : ℝ)) : ℝ) : ℂ)⁻¹ * ∏ d : Fin D, Complex.exp
        (-(Complex.I * (2 * Real.pi * (k d : ℂ) * (n d : ℂ) / (N d : ℂ)))) := rfl

@[simp, grind =]
theorem normalizedDFTMatrix_apply {D : ℕ} (N : Fin D → ℕ) (k n : ∀ d : Fin D, Fin (N d)) :
    normalizedDFTMatrix N k n = ((Real.sqrt (∏ d : Fin D, (N d : ℝ)) : ℝ) : ℂ)⁻¹ *
      ∏ d : Fin D, Complex.exp
        (-(Complex.I * (2 * Real.pi * (k d : ℂ) * (n d : ℂ) / (N d : ℂ)))) := rfl

private lemma star_prod_dftKernel {D : ℕ} (N : Fin D → ℕ) (k n : ∀ d : Fin D, Fin (N d)) :
    (starRingEnd ℂ) (∏ d : Fin D, Complex.exp
        (-(Complex.I * (2 * Real.pi * (k d : ℂ) * (n d : ℂ) / (N d : ℂ))))) =
      ∏ d : Fin D, Complex.exp
        (Complex.I * (2 * Real.pi * (k d : ℂ) * (n d : ℂ) / (N d : ℂ))) := by
  rw [map_prod]
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  rw [← Complex.exp_conj]; congr 1
  simp only [map_neg, map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_natCast,
    map_ofNat]
  ring

/-- The normalized $D$-dimensional DFT matrix satisfies
$\mathbf{F}\mathbf{F}^{\mathrm{H}} = \mathbf{I}$. -/
@[simp]
theorem normalizedDFTMatrix_mul_conjTranspose {D : ℕ} (N : Fin D → ℕ) :
    normalizedDFTMatrix N * (normalizedDFTMatrix N)ᴴ = 1 := by
  ext k k'
  by_cases hN : ∀ d : Fin D, N d ≠ 0
  · let cNorm : ℂ := ((Real.sqrt (∏ d : Fin D, (N d : ℝ)) : ℝ) : ℂ)
    have hterm (n : ∀ d : Fin D, Fin (N d)) :
        normalizedDFTMatrix N k n * (normalizedDFTMatrix N)ᴴ n k' =
          (cNorm⁻¹ * cNorm⁻¹) * ∏ d : Fin D, Complex.exp
            (Complex.I * (2 * Real.pi * ((k' d : ℂ) - (k d : ℂ)) * (n d : ℂ) / (N d : ℂ))) := by
      simp only [Matrix.conjTranspose_apply, normalizedDFTMatrix_apply, star_mul',
        Complex.star_def, Complex.conj_inv, Complex.conj_ofReal]
      rw [star_prod_dftKernel, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
      exact congrArg _ (Finset.prod_congr rfl fun d _ ↦ by rw [← Complex.exp_add]; congr 1; ring)
    rw [Matrix.mul_apply]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [(Fintype.prod_sum fun d (m : Fin (N d)) ↦ Complex.exp
      (Complex.I * (2 * Real.pi * ((k' d : ℂ) - (k d : ℂ)) * (m : ℂ) / (N d : ℂ)))).symm]
    simp_rw [fun d ↦ sum_exp_two_pi_mul_I_div_eq (hN d) (k d) (k' d)]
    rw [Matrix.one_apply]
    split_ifs with hk
    · subst hk; simp only [↓reduceIte]
      have hsq : cNorm * cNorm = ∏ d : Fin D, (N d : ℂ) := by
        simpa [cNorm] using congrArg Complex.ofReal
          (Real.mul_self_sqrt (Finset.prod_nonneg fun d _ ↦ Nat.cast_nonneg _))
      have hprod_ne : (∏ d : Fin D, (N d : ℂ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun d _ ↦ Nat.cast_ne_zero.mpr (hN d)
      rw [← mul_inv, hsq, inv_mul_cancel₀ hprod_ne]
    · obtain ⟨d₀, hd₀⟩ := Function.ne_iff.mp hk
      rw [Finset.prod_eq_zero (Finset.mem_univ d₀) (by simp [hd₀]), mul_zero]
  · push Not at hN
    obtain ⟨d₀, hd₀⟩ := hN
    exact absurd (k d₀).isLt (by omega)

/-- The normalized $D$-dimensional DFT matrix satisfies
$\mathbf{F}^{\mathrm{H}}\mathbf{F} = \mathbf{I}$. -/
@[simp] theorem normalizedDFTMatrix_conjTranspose_mul {D : ℕ} (N : Fin D → ℕ) :
    (normalizedDFTMatrix N)ᴴ * normalizedDFTMatrix N = 1 :=
  _root_.mul_eq_one_comm.mp (normalizedDFTMatrix_mul_conjTranspose N)

private lemma ofLp_normalizedDFT_eq_mulVec {D : ℕ} (N : Fin D → ℕ) (Y : SignalTensor D N) :
    (normalizedDFT N Y).ofLp = (normalizedDFTMatrix N) *ᵥ Y.ofLp := by
  ext k; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

private lemma ofLp_normalizedIDFT_eq_mulVec {D : ℕ} (N : Fin D → ℕ) (Z : SignalTensor D N) :
    (normalizedIDFT N Z).ofLp = (normalizedDFTMatrix N)ᴴ *ᵥ Z.ofLp := by
  ext n
  simp only [normalizedIDFT_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    normalizedDFTMatrix_apply, star_mul', Complex.star_def, Complex.conj_inv,
    Complex.conj_ofReal, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [star_prod_dftKernel, mul_assoc]

/-- Applying `normalizedIDFT N` after `normalizedDFT N` recovers the original signal tensor. -/
@[simp] theorem normalizedIDFT_normalizedDFT {D : ℕ} (N : Fin D → ℕ) (Y : SignalTensor D N) :
    normalizedIDFT N (normalizedDFT N Y) = Y :=
  WithLp.ofLp_injective (p := 2) (by
    rw [ofLp_normalizedIDFT_eq_mulVec, ofLp_normalizedDFT_eq_mulVec, Matrix.mulVec_mulVec,
      normalizedDFTMatrix_conjTranspose_mul, Matrix.one_mulVec])

/-- Applying `normalizedDFT N` after `normalizedIDFT N` recovers the original spectrum tensor. -/
@[simp] theorem normalizedDFT_normalizedIDFT {D : ℕ} (N : Fin D → ℕ) (Z : SignalTensor D N) :
    normalizedDFT N (normalizedIDFT N Z) = Z :=
  WithLp.ofLp_injective (p := 2) (by
    rw [ofLp_normalizedDFT_eq_mulVec, ofLp_normalizedIDFT_eq_mulVec, Matrix.mulVec_mulVec,
      normalizedDFTMatrix_mul_conjTranspose, Matrix.one_mulVec])

/-- Plancherel / Parseval inner-product identity: the normalized $D$-dimensional DFT preserves the
Euclidean inner product on `SignalTensor D N`. -/
@[simp] theorem inner_normalizedDFT {D : ℕ} (N : Fin D → ℕ) (X Y : SignalTensor D N) :
    inner ℂ (normalizedDFT N X) (normalizedDFT N Y) = inner ℂ X Y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    ofLp_normalizedDFT_eq_mulVec, ofLp_normalizedDFT_eq_mulVec, dotProduct_comm _ (star _),
    dotProduct_comm Y.ofLp (star _), Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, normalizedDFTMatrix_conjTranspose_mul, Matrix.one_mulVec]

/-- Parseval's identity for the sum of squared moduli across all DFT frequency bins. -/
theorem sum_normSq_normalizedDFT {D : ℕ} (N : Fin D → ℕ) (Y : SignalTensor D N) :
    ∑ k : ∀ d : Fin D, Fin (N d), ‖normalizedDFT N Y k‖ ^ 2 =
      ∑ n : ∀ d : Fin D, Fin (N d), ‖Y n‖ ^ 2 := by
  simpa only [PiLp.inner_apply, RCLike.inner_apply, Complex.mul_conj',
    ← Complex.ofReal_pow, map_sum, RCLike.re_to_complex, Complex.ofReal_re] using
    congrArg RCLike.re (inner_normalizedDFT N Y Y)

/-- Norm preservation of the normalized $D$-dimensional DFT on `SignalTensor D N`. -/
@[simp] theorem norm_normalizedDFT {D : ℕ} (N : Fin D → ℕ) (Y : SignalTensor D N) :
    ‖normalizedDFT N Y‖ = ‖Y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, sum_normSq_normalizedDFT]

@[simp] theorem normalizedDFT_add {D : ℕ} (N : Fin D → ℕ) (X Y : SignalTensor D N) :
    normalizedDFT N (X + Y) = normalizedDFT N X + normalizedDFT N Y := by
  ext k; simp [normalizedDFT, mul_add, Finset.sum_add_distrib]

@[simp] theorem normalizedDFT_smul {D : ℕ} (N : Fin D → ℕ) (c : ℂ) (Y : SignalTensor D N) :
    normalizedDFT N (c • Y) = c • normalizedDFT N Y := by
  ext k; simp only [normalizedDFT_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- The normalized $D$-dimensional DFT packaged as a unitary linear isometry equivalence on
`SignalTensor D N`. -/
noncomputable def normalizedDFTLinearIsometryEquiv {D : ℕ} (N : Fin D → ℕ) :
    SignalTensor D N ≃ₗᵢ[ℂ] SignalTensor D N where
  toFun := normalizedDFT N
  invFun := normalizedIDFT N
  left_inv := normalizedIDFT_normalizedDFT N
  right_inv := normalizedDFT_normalizedIDFT N
  map_add' := normalizedDFT_add N
  map_smul' := normalizedDFT_smul N
  norm_map' := norm_normalizedDFT N

end NormalizedDFT

section AWGNPreservation

/-- Proper complex additive white Gaussian noise (AWGN) tensor measure
$\mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I})$ on $D$-dimensional complex tensors of shape `N`. -/
noncomputable def awgnTensorMeasure (D : ℕ) (N : Fin D → ℕ) (σSq : ℝ) :
    Measure ((∀ d : Fin D, Fin (N d)) → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure 0
    (σSq • (1 : Matrix (∀ d : Fin D, Fin (N d)) (∀ d : Fin D, Fin (N d)) ℂ))

theorem awgnTensorMeasure_def (D : ℕ) (N : Fin D → ℕ) (σSq : ℝ) :
    awgnTensorMeasure D N σSq = TauCeti.Probability.properComplexGaussianMeasure 0
      (σSq • (1 : Matrix (∀ d : Fin D, Fin (N d)) (∀ d : Fin D, Fin (N d)) ℂ)) := rfl

instance isProbabilityMeasure_awgnTensorMeasure (D : ℕ) (N : Fin D → ℕ) (σSq : ℝ) :
    IsProbabilityMeasure (awgnTensorMeasure D N σSq) := by
  rw [awgnTensorMeasure_def]; infer_instance

private lemma posSemidef_smul_one_complex {ι : Type*} [DecidableEq ι] {σSq : ℝ} (hσ : 0 ≤ σSq) :
    (σSq • (1 : Matrix ι ι ℂ)).PosSemidef := by
  simpa [Complex.real_smul] using
    (Matrix.PosSemidef.one : (1 : Matrix ι ι ℂ).PosSemidef).smul (RCLike.nonneg_iff.mpr ⟨hσ, rfl⟩)

/-- Measure-level invariance of `awgnTensorMeasure D N σSq` under the normalized $D$-dimensional
DFT for any nonnegative noise variance $\sigma^2 \ge 0$. -/
theorem map_normalizedDFT_awgnTensorMeasure
    (D : ℕ) (N : Fin D → ℕ) {σSq : ℝ} (hσ : 0 ≤ σSq) :
    (awgnTensorMeasure D N σSq).map (fun y ↦ (normalizedDFT N (WithLp.toLp 2 y)).ofLp) =
      awgnTensorMeasure D N σSq := by
  have hmap := TauCeti.Probability.map_affine_properComplexGaussianMeasure
    (0 : (∀ d : Fin D, Fin (N d)) → ℂ) (posSemidef_smul_one_complex hσ) (normalizedDFTMatrix N) 0
  have hcov : normalizedDFTMatrix N *
      (σSq • (1 : Matrix (∀ d : Fin D, Fin (N d)) (∀ d : Fin D, Fin (N d)) ℂ)) *
      (normalizedDFTMatrix N)ᴴ =
      σSq • (1 : Matrix (∀ d : Fin D, Fin (N d)) (∀ d : Fin D, Fin (N d)) ℂ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, normalizedDFTMatrix_mul_conjTranspose]
  rw [hcov, Matrix.mulVec_zero, add_zero] at hmap
  have hfun : (fun y : (∀ d : Fin D, Fin (N d)) → ℂ ↦
      (normalizedDFT N (WithLp.toLp 2 y)).ofLp) = fun z ↦ normalizedDFTMatrix N *ᵥ z + 0 := by
    ext y k; rw [ofLp_normalizedDFT_eq_mulVec, add_zero]
  rw [awgnTensorMeasure_def, hfun]; exact hmap

/-- Unitary preservation of complex AWGN: if
$\mathcal{Y} \sim \mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I})$ with $\sigma^2 \ge 0$, then its
normalized $D$-dimensional DFT $\tilde{\mathcal{Y}}$ also has law
$\mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I})$. -/
theorem hasLaw_normalizedDFT_of_awgn
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : ℕ} {N : Fin D → ℕ} {σSq : ℝ} (hσ : 0 ≤ σSq)
    {Y : Ω → (∀ d : Fin D, Fin (N d)) → ℂ} (hY : HasLaw Y (awgnTensorMeasure D N σSq) P) :
    HasLaw (fun ω ↦ (normalizedDFT N (WithLp.toLp 2 (Y ω))).ofLp)
      (awgnTensorMeasure D N σSq) P := by
  have hmeas : Measurable (fun y : (∀ d : Fin D, Fin (N d)) → ℂ ↦
      (normalizedDFT N (WithLp.toLp 2 y)).ofLp) := by
    rw [show (fun y : (∀ d : Fin D, Fin (N d)) → ℂ ↦
        (normalizedDFT N (WithLp.toLp 2 y)).ofLp) = fun y ↦ normalizedDFTMatrix N *ᵥ y from
      funext fun y ↦ ofLp_normalizedDFT_eq_mulVec N (WithLp.toLp 2 y)]
    fun_prop
  exact (HasLaw.mk hmeas.aemeasurable (map_normalizedDFT_awgnTensorMeasure D N hσ)).comp hY

/-- Each DFT bin power $|\tilde{\mathcal{Y}}_{\mathbf{n}}|^2$ under
$\mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I})$ follows the scaled unit-rate exponential law
$\sigma^2 \cdot \mathrm{Exp}(1)$. -/
theorem hasLaw_normSq_normalizedDFT_of_awgn
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : ℕ} {N : Fin D → ℕ} {σSq : ℝ} (hσ : 0 ≤ σSq)
    {Y : Ω → (∀ d : Fin D, Fin (N d)) → ℂ} (hY : HasLaw Y (awgnTensorMeasure D N σSq) P)
    (n : ∀ d : Fin D, Fin (N d)) :
    HasLaw (fun ω ↦ ‖normalizedDFT N (WithLp.toLp 2 (Y ω)) n‖ ^ 2)
      ((ProbabilityTheory.expMeasure 1).map (fun x ↦ σSq * x)) P := by
  have hnorm := (hasLaw_normalizedDFT_of_awgn hσ hY).norm_sq_sub_eval_properComplexGaussianMeasure
    (posSemidef_smul_one_complex hσ) n
  simpa [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using hnorm

/-- Mutual independence of the complex DFT spectrum coordinates $\tilde{\mathcal{Y}}_{\mathbf{n}}$
across all frequency bins $\mathbf{n}$ under $\mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I})$. -/
theorem iIndepFun_normalizedDFT_of_awgn
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : ℕ} {N : Fin D → ℕ} {σSq : ℝ} (hσ : 0 ≤ σSq)
    {Y : Ω → (∀ d : Fin D, Fin (N d)) → ℂ} (hY : HasLaw Y (awgnTensorMeasure D N σSq) P) :
    ProbabilityTheory.iIndepFun
      (fun (n : ∀ d : Fin D, Fin (N d)) ω ↦ normalizedDFT N (WithLp.toLp 2 (Y ω)) n) P := by
  let ι := ∀ d : Fin D, Fin (N d)
  let Z : Ω → ι → ℂ := fun ω ↦ (normalizedDFT N (WithLp.toLp 2 (Y ω))).ofLp
  have hZ : HasLaw Z (awgnTensorMeasure D N σSq) P := hasLaw_normalizedDFT_of_awgn hσ hY
  have hS : (TauCeti.Probability.complexGaussianRealCovariance
      (σSq • (1 : Matrix ι ι ℂ))).PosSemidef :=
    (TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff _).mpr
      (posSemidef_smul_one_complex hσ)
  have hW := hZ.complexToRealEuclidean_properComplexGaussianMeasure
  let W : Ω → EuclideanSpace ℝ (ι ⊕ ι) := fun ω ↦ TauCeti.complexToRealEuclidean ι (Z ω)
  let idx : ι → Bool → ι ⊕ ι := fun i b ↦ if b then Sum.inr i else Sum.inl i
  let L : EuclideanSpace ℝ (ι ⊕ ι) →L[ℝ] (ι → Bool → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun x i b ↦ x (idx i b)
      map_add' := fun x y ↦ by ext i b; simp
      map_smul' := fun r x ↦ by ext i b; simp }
  have hG : HasGaussianLaw (fun ω i b ↦ W ω (idx i b)) P := hW.hasGaussianLaw.map_fun L
  have hcov : ∀ i j : ι, i ≠ j → ∀ b₁ b₂ : Bool,
      cov[fun ω ↦ W ω (idx i b₁), fun ω ↦ W ω (idx j b₂); P] = 0 := by
    intro i j hij b₁ b₂
    have hmap_cov := covariance_map_fun
      (by fun_prop : Measurable (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦
        x (idx i b₁))).aestronglyMeasurable
      (by fun_prop : Measurable (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦
        x (idx j b₂))).aestronglyMeasurable hW.aemeasurable
    rw [← hmap_cov, hW.map_eq, covariance_eval_multivariateGaussian hS]
    cases b₁ <;> cases b₂ <;> simp [idx, hij]
  have hind_real := hG.iIndepFun_of_covariance_eval hcov
  let g : (Bool → ℝ) → ℂ := fun f ↦ (f false : ℂ) + (f true : ℂ) * Complex.I
  have hind_c := hind_real.comp (fun _ ↦ g) (fun _ ↦ (by fun_prop : Measurable g))
  have heq : (fun (i : ι) ↦ g ∘ fun ω (b : Bool) ↦ W ω (idx i b)) =
      fun (n : ι) ω ↦ normalizedDFT N (WithLp.toLp 2 (Y ω)) n := by
    ext n ω
    simp only [Function.comp_apply, g, W, idx, Bool.false_eq_true, ↓reduceIte,
      TauCeti.complexToRealEuclidean_apply, Sum.elim_inl, Sum.elim_inr]
    exact Complex.re_add_im (Z ω n)
  rwa [heq] at hind_c

/-- Mutual independence of the DFT bin powers $|\tilde{\mathcal{Y}}_{\mathbf{n}}|^2$ across all
frequency bins $\mathbf{n}$ under $\mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I})$. -/
theorem iIndepFun_normSq_normalizedDFT_of_awgn
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : ℕ} {N : Fin D → ℕ} {σSq : ℝ} (hσ : 0 ≤ σSq)
    {Y : Ω → (∀ d : Fin D, Fin (N d)) → ℂ} (hY : HasLaw Y (awgnTensorMeasure D N σSq) P) :
    ProbabilityTheory.iIndepFun
      (fun (n : ∀ d : Fin D, Fin (N d)) ω ↦ ‖normalizedDFT N (WithLp.toLp 2 (Y ω)) n‖ ^ 2) P :=
  (iIndepFun_normalizedDFT_of_awgn hσ hY).comp (fun _ (z : ℂ) ↦ ‖z‖ ^ 2) (fun _ ↦ by fun_prop)

end AWGNPreservation

section PeakAndThresholds

/-- Peak frequency bin $\tilde{\mathbf{n}}_{\mathrm{peak}}$ maximizing
$|\tilde{\mathcal{Y}}_{\tilde{\mathbf{n}}}|^2$ over all DFT frequency cells. -/
noncomputable def peakCell {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (Y : SignalTensor D N) : ∀ d : Fin D, Fin (N d) :=
  Classical.choose
    (Finset.univ.exists_max_image (fun n ↦ ‖normalizedDFT N Y n‖ ^ 2) Finset.univ_nonempty)

/-- Every DFT bin power is bounded above by the peak bin power at `peakCell N Y`. -/
theorem normSq_normalizedDFT_le_peakCell {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (Y : SignalTensor D N) (n : ∀ d : Fin D, Fin (N d)) :
    ‖normalizedDFT N Y n‖ ^ 2 ≤ ‖normalizedDFT N Y (peakCell N Y)‖ ^ 2 :=
  (Classical.choose_spec
    (Finset.univ.exists_max_image
      (fun k ↦ ‖normalizedDFT N Y k‖ ^ 2) Finset.univ_nonempty)).2 n (Finset.mem_univ n)

/-- The peak DFT bin power equals the maximum of $|\tilde{\mathcal{Y}}_{\mathbf{n}}|^2$ over
all frequency bins. -/
theorem normSq_normalizedDFT_peakCell_eq {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (Y : SignalTensor D N) :
    ‖normalizedDFT N Y (peakCell N Y)‖ ^ 2 =
      Finset.univ.sup' Finset.univ_nonempty (fun n ↦ ‖normalizedDFT N Y n‖ ^ 2) :=
  le_antisymm
    (Finset.le_sup' (fun n ↦ ‖normalizedDFT N Y n‖ ^ 2) (Finset.mem_univ (peakCell N Y)))
    (Finset.sup'_le Finset.univ_nonempty _ fun n _ ↦ normSq_normalizedDFT_le_peakCell N Y n)

/-- Noise-aware NOMP threshold multiplier
$\alpha'_{\mathrm{NOMP}} = -\ln\bigl(1 - (1 - \bar{\mathrm{P}}_{\mathrm{FA}})^{1/N}\bigr)$
for total sample count $N$ and target false alarm probability $\bar{\mathrm{P}}_{\mathrm{FA}}$. -/
noncomputable def nompThreshold (N : ℕ) (pFA : ℝ) : ℝ :=
  -Real.log (1 - (1 - pFA) ^ ((1 : ℝ) / N))

theorem nompThreshold_def (N : ℕ) (pFA : ℝ) :
    nompThreshold N pFA = -Real.log (1 - (1 - pFA) ^ ((1 : ℝ) / N)) := rfl

/-- Exact inversion identity for `nompThreshold`:
$(1 - \mathrm{e}^{-\alpha'_{\mathrm{NOMP}}})^N = 1 - \bar{\mathrm{P}}_{\mathrm{FA}}$ whenever
$N > 0$ and $0 < \bar{\mathrm{P}}_{\mathrm{FA}} \le 1$. -/
theorem one_sub_one_sub_exp_neg_nompThreshold_pow {N : ℕ} {pFA : ℝ}
    (hN : 0 < N) (hp0 : 0 < pFA) (hp1 : pFA ≤ 1) :
    (1 - Real.exp (-nompThreshold N pFA)) ^ N = 1 - pFA := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsub_nn : 0 ≤ 1 - pFA := sub_nonneg.mpr hp1
  have hrpow_lt : (1 - pFA) ^ ((1 : ℝ) / N) < 1 :=
    Real.rpow_lt_one hsub_nn (sub_lt_self 1 hp0) (one_div_pos.mpr hN_pos)
  rw [nompThreshold_def, neg_neg, Real.exp_log (sub_pos.mpr hrpow_lt), sub_sub_cancel,
    ← Real.rpow_natCast, ← Real.rpow_mul hsub_nn, one_div_mul_cancel hN_pos.ne', Real.rpow_one]

/-- Noise-aware GLRT detector statistic
$T(\mathcal{Y}, \sigma^2) =
|\tilde{\mathcal{Y}}_{\tilde{\mathbf{n}}_{\mathrm{peak}}}|^2 / \sigma^2$. -/
noncomputable def glrtNoiseAware {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (Y : SignalTensor D N) (σSq : ℝ) : ℝ := ‖normalizedDFT N Y (peakCell N Y)‖ ^ 2 / σSq

theorem glrtNoiseAware_def {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (Y : SignalTensor D N) (σSq : ℝ) :
    glrtNoiseAware N Y σSq = ‖normalizedDFT N Y (peakCell N Y)‖ ^ 2 / σSq := rfl

/-- Cell-averaging CFAR (CA-CFAR) noise variance estimate
$\hat{\sigma}^2 = \frac{1}{N_r} \sum_{\tilde{\mathbf{n}} \in
\mathcal{T}_{\tilde{\mathbf{n}}_{\mathrm{peak}}}} |\tilde{\mathcal{Y}}_{\tilde{\mathbf{n}}}|^2$
computed from the reference cells `refCells (peakCell N Y)`. -/
noncomputable def caNoiseVarEst {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (Y : SignalTensor D N) : ℝ :=
  (∑ n ∈ refCells (peakCell N Y), ‖normalizedDFT N Y n‖ ^ 2) / ((refCells (peakCell N Y)).card : ℝ)

theorem caNoiseVarEst_def {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (Y : SignalTensor D N) :
    caNoiseVarEst N refCells Y = (∑ n ∈ refCells (peakCell N Y), ‖normalizedDFT N Y n‖ ^ 2) /
      ((refCells (peakCell N Y)).card : ℝ) := rfl

/-- CA-CFAR detector test statistic
$T(\mathcal{Y}) = |\tilde{\mathcal{Y}}_{\tilde{\mathbf{n}}_{\mathrm{peak}}}|^2 / \hat{\sigma}^2$
for unknown noise variance. -/
noncomputable def cfarTestStat {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (Y : SignalTensor D N) : ℝ :=
  ‖normalizedDFT N Y (peakCell N Y)‖ ^ 2 / caNoiseVarEst N refCells Y

theorem cfarTestStat_def {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (Y : SignalTensor D N) :
    cfarTestStat N refCells Y =
      ‖normalizedDFT N Y (peakCell N Y)‖ ^ 2 / caNoiseVarEst N refCells Y := rfl

/-- Soft CFAR detector score in decibels:
$\Delta = 10 \log_{10}\bigl(|\tilde{\mathcal{Y}}_{\tilde{\mathbf{n}}_{\mathrm{peak}}}|^2 /
(\alpha \hat{\sigma}^2)\bigr)$. -/
noncomputable def softCFARScore {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (Y : SignalTensor D N) (α : ℝ) : ℝ :=
  10 * Real.logb 10 (‖normalizedDFT N Y (peakCell N Y)‖ ^ 2 / (α * caNoiseVarEst N refCells Y))

theorem softCFARScore_def {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (Y : SignalTensor D N) (α : ℝ) :
    softCFARScore N refCells Y α = 10 * Real.logb 10
      (‖normalizedDFT N Y (peakCell N Y)‖ ^ 2 / (α * caNoiseVarEst N refCells Y)) := rfl

theorem caNoiseVarEst_nonneg {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (Y : SignalTensor D N) : 0 ≤ caNoiseVarEst N refCells Y :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

theorem cfarTestStat_nonneg {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (Y : SignalTensor D N) : 0 ≤ cfarTestStat N refCells Y :=
  div_nonneg (sq_nonneg _) (caNoiseVarEst_nonneg N refCells Y)

theorem softCFARScore_eq_logb_cfarTestStat {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (Y : SignalTensor D N) (α : ℝ) :
    softCFARScore N refCells Y α = 10 * Real.logb 10 (cfarTestStat N refCells Y / α) := by
  rw [softCFARScore_def, cfarTestStat_def, div_div, mul_comm (caNoiseVarEst N refCells Y) α]

/-- Positivity of the soft CFAR score $\Delta > 0$ is equivalent to the CA-CFAR test statistic
exceeding the threshold multiplier $\alpha$ whenever $\alpha > 0$. -/
theorem softCFARScore_pos_iff {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (Y : SignalTensor D N) {α : ℝ} (hα : 0 < α) :
    0 < softCFARScore N refCells Y α ↔ α < cfarTestStat N refCells Y := by
  rw [softCFARScore_eq_logb_cfarTestStat, mul_pos_iff_of_pos_left (by norm_num), Real.logb,
    div_pos_iff_of_pos_right (Real.log_pos (by norm_num))]
  constructor
  · intro hlog
    by_cases hzero : cfarTestStat N refCells Y / α = 0
    · simp [hzero] at hlog
    · exact (one_lt_div hα).mp ((Real.log_pos_iff
        (div_nonneg (cfarTestStat_nonneg N refCells Y) hα.le)).mp hlog)
  · intro hlt; exact Real.log_pos ((one_lt_div hα).mpr hlt)

end PeakAndThresholds

section CFARScaleInvariance

/-- Scaling a signal tensor by $c \in \mathbb{C}$ scales its peak DFT bin power by $\|c\|^2$. -/
theorem normSq_normalizedDFT_peakCell_smul {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (c : ℂ) (Y : SignalTensor D N) :
    ‖normalizedDFT N (c • Y) (peakCell N (c • Y))‖ ^ 2 =
      ‖c‖ ^ 2 * ‖normalizedDFT N Y (peakCell N Y)‖ ^ 2 := by
  have hpt (n : ∀ d : Fin D, Fin (N d)) : ‖normalizedDFT N (c • Y) n‖ ^ 2 =
      ‖c‖ ^ 2 * ‖normalizedDFT N Y n‖ ^ 2 := by
    rw [normalizedDFT_smul, PiLp.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  refine le_antisymm ?_ ?_
  · rw [hpt]; exact mul_le_mul_of_nonneg_left (normSq_normalizedDFT_le_peakCell N Y _) (sq_nonneg _)
  · rw [← hpt (peakCell N Y)]; exact normSq_normalizedDFT_le_peakCell N (c • Y) (peakCell N Y)

/-- Scaling a signal tensor by $c \in \mathbb{C}$ scales the CA-CFAR noise variance estimate by
$\|c\|^2$ whenever the peak cell location is unchanged. -/
theorem caNoiseVarEst_smul_of_eq {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (c : ℂ) (Y : SignalTensor D N) (hpeak : peakCell N (c • Y) = peakCell N Y) :
    caNoiseVarEst N refCells (c • Y) = ‖c‖ ^ 2 * caNoiseVarEst N refCells Y := by
  rw [caNoiseVarEst_def, caNoiseVarEst_def, hpeak, ← mul_div_assoc]
  congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [normalizedDFT_smul, PiLp.smul_apply, smul_eq_mul, norm_mul, mul_pow]

/-- Exact scale invariance of the CA-CFAR test statistic $T(c \mathcal{Y}) = T(\mathcal{Y})$ for
any nonzero complex scalar $c \neq 0$ when the peak cell is preserved. -/
theorem cfarTestStat_smul {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    {c : ℂ} (hc : c ≠ 0) (Y : SignalTensor D N) (hpeak : peakCell N (c • Y) = peakCell N Y) :
    cfarTestStat N refCells (c • Y) = cfarTestStat N refCells Y := by
  rw [cfarTestStat_def, cfarTestStat_def, normSq_normalizedDFT_peakCell_smul,
    caNoiseVarEst_smul_of_eq N refCells c Y hpeak,
    mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))]

/-- Exact scale invariance of the soft CFAR score
$\Delta(c \mathcal{Y}, \alpha) = \Delta(\mathcal{Y}, \alpha)$ for any nonzero complex scalar
$c \neq 0$ when the peak cell is preserved. -/
theorem softCFARScore_smul {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    {c : ℂ} (hc : c ≠ 0) (Y : SignalTensor D N) (α : ℝ)
    (hpeak : peakCell N (c • Y) = peakCell N Y) :
    softCFARScore N refCells (c • Y) α = softCFARScore N refCells Y α := by
  rw [softCFARScore_eq_logb_cfarTestStat, softCFARScore_eq_logb_cfarTestStat,
    cfarTestStat_smul N refCells hc Y hpeak]

/-- When a signal tensor has a strict unique spectral peak, nonzero complex scaling preserves
`peakCell` automatically. -/
theorem peakCell_smul_eq_of_unique {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    {c : ℂ} (hc : c ≠ 0) (Y : SignalTensor D N)
    (huniq : ∀ k, k ≠ peakCell N Y →
      ‖normalizedDFT N Y k‖ ^ 2 < ‖normalizedDFT N Y (peakCell N Y)‖ ^ 2) :
    peakCell N (c • Y) = peakCell N Y := by
  by_contra hne
  have hlt := mul_lt_mul_of_pos_left (huniq _ hne) (sq_pos_of_pos (norm_pos_iff.mpr hc))
  rw [← show ‖normalizedDFT N (c • Y) (peakCell N (c • Y))‖ ^ 2 =
      ‖c‖ ^ 2 * ‖normalizedDFT N Y (peakCell N (c • Y))‖ ^ 2 from by
    rw [normalizedDFT_smul, PiLp.smul_apply, smul_eq_mul, norm_mul, mul_pow],
    ← normSq_normalizedDFT_peakCell_smul] at hlt
  exact lt_irrefl _ hlt

/-- Exact scale invariance of `cfarTestStat` and `softCFARScore` under an equivariant reference
window permutation on tied peaks. -/
theorem cfarTestStat_smul_of_equiv {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    {c : ℂ} (hc : c ≠ 0) (Y : SignalTensor D N) (α : ℝ)
    (σ : (∀ d : Fin D, Fin (N d)) ≃ (∀ d : Fin D, Fin (N d)))
    (hσ_peak : σ (peakCell N Y) = peakCell N (c • Y))
    (hσ_ref : refCells (σ (peakCell N Y)) = (refCells (peakCell N Y)).map σ.toEmbedding)
    (hσ_pow : ∀ n ∈ refCells (peakCell N Y),
      ‖normalizedDFT N Y (σ n)‖ ^ 2 = ‖normalizedDFT N Y n‖ ^ 2) :
    cfarTestStat N refCells (c • Y) = cfarTestStat N refCells Y ∧
      softCFARScore N refCells (c • Y) α = softCFARScore N refCells Y α := by
  have hca : caNoiseVarEst N refCells (c • Y) = ‖c‖ ^ 2 * caNoiseVarEst N refCells Y := by
    rw [caNoiseVarEst_def, caNoiseVarEst_def, ← hσ_peak, hσ_ref, Finset.card_map,
      Finset.sum_map, ← mul_div_assoc]
    congr 1; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n hn ↦ by
      rw [normalizedDFT_smul, PiLp.smul_apply, smul_eq_mul, norm_mul, mul_pow,
        Equiv.coe_toEmbedding, hσ_pow n hn]
  have hstat : cfarTestStat N refCells (c • Y) = cfarTestStat N refCells Y := by
    rw [cfarTestStat_def, cfarTestStat_def, normSq_normalizedDFT_peakCell_smul, hca,
      mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))]
  refine ⟨hstat, ?_⟩
  rw [softCFARScore_eq_logb_cfarTestStat, softCFARScore_eq_logb_cfarTestStat, hstat]

private lemma measurable_normSq_normalizedDFT {D : ℕ} (N : Fin D → ℕ)
    (n : ∀ d : Fin D, Fin (N d)) :
    Measurable (fun Y : SignalTensor D N ↦ ‖normalizedDFT N Y n‖ ^ 2) := by
  change Measurable (fun Y : SignalTensor D N ↦ ‖normalizedDFTLinearIsometryEquiv N Y n‖ ^ 2)
  fun_prop

private lemma measurable_peakCell {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)] :
    Measurable (peakCell N) := by
  classical
  let ι := ∀ d : Fin D, Fin (N d)
  let P : SignalTensor D N → ι → Prop := fun Y k ↦ k ∈ (Finset.univ : Finset ι) ∧
    ∀ n ∈ (Finset.univ : Finset ι), ‖normalizedDFT N Y n‖ ^ 2 ≤ ‖normalizedDFT N Y k‖ ^ 2
  let A : Finset ι → Set (SignalTensor D N) := fun S ↦ {Y | ∀ k, P Y k ↔ k ∈ S}
  have hle (n k : ι) : MeasurableSet
      {Y : SignalTensor D N | ‖normalizedDFT N Y n‖ ^ 2 ≤ ‖normalizedDFT N Y k‖ ^ 2} :=
    measurableSet_le (measurable_normSq_normalizedDFT N n) (measurable_normSq_normalizedDFT N k)
  have hA_meas (S : Finset ι) : MeasurableSet (A S) := by
    rw [show A S = ⋂ k : ι, if k ∈ S then ⋂ n : ι,
          {Y : SignalTensor D N | ‖normalizedDFT N Y n‖ ^ 2 ≤ ‖normalizedDFT N Y k‖ ^ 2}
        else (⋂ n : ι,
          {Y : SignalTensor D N | ‖normalizedDFT N Y n‖ ^ 2 ≤ ‖normalizedDFT N Y k‖ ^ 2})ᶜ from by
      ext Y
      simp only [A, P, Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_univ, true_and]
      exact forall_congr' fun k ↦ by split_ifs with hk <;> simp [hk]]
    exact MeasurableSet.iInter fun k ↦ by
      split_ifs
      · exact MeasurableSet.iInter fun n ↦ hle n k
      · exact (MeasurableSet.iInter fun n ↦ hle n k).compl
  have hch_eq (Y : SignalTensor D N) (S : Finset ι) (hYS : Y ∈ A S) (hS : ∃ k, k ∈ S) :
      peakCell N Y = Classical.choose hS := by
    have : P Y = fun k ↦ k ∈ S := funext fun k ↦ propext (hYS k)
    rw [peakCell]; congr 1
  intro s _
  rw [show (peakCell N) ⁻¹' s = ⋃ k₀ ∈ Finset.univ.filter (· ∈ s),
      ⋃ S ∈ (Finset.univ : Finset (Finset ι)).filter
        (fun S ↦ ∃ hS : (∃ k, k ∈ S), Classical.choose hS = k₀), A S from by
    ext Y
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hY
      let S : Finset ι := Finset.univ.filter (fun k ↦ P Y k)
      have hYS : Y ∈ A S := fun k ↦ by simp [S]
      have hS_ne : ∃ k, k ∈ S := ⟨peakCell N Y, (hYS _).mp (Classical.choose_spec
        (Finset.univ.exists_max_image (fun n ↦ ‖normalizedDFT N Y n‖ ^ 2) Finset.univ_nonempty))⟩
      exact ⟨peakCell N Y, hY, S, ⟨hS_ne, (hch_eq Y S hYS hS_ne).symm⟩, hYS⟩
    · rintro ⟨k₀, hk₀, S, ⟨hS_ne, hchoose⟩, hYS⟩; rwa [hch_eq Y S hYS hS_ne, hchoose]]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun k₀ _ ↦
    MeasurableSet.biUnion (Finset.countable_toSet _) fun S _ ↦ hA_meas S

private lemma measurable_peakCase {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (g : (∀ d : Fin D, Fin (N d)) → SignalTensor D N → ℝ) (hg : ∀ k, Measurable (g k)) :
    Measurable (fun Y : SignalTensor D N ↦ g (peakCell N Y) Y) := by
  rw [show (fun Y : SignalTensor D N ↦ g (peakCell N Y) Y) =
      fun Y ↦ ∑ k : ∀ d : Fin D, Fin (N d), if peakCell N Y = k then g k Y else 0 from
    funext fun Y ↦ by simp]
  exact Finset.measurable_sum Finset.univ fun k _ ↦ Measurable.ite
    (measurableSet_eq_fun (measurable_peakCell N) measurable_const) (hg k) measurable_const

private lemma measurable_caNoiseVarEst {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d))) :
    Measurable (caNoiseVarEst N refCells) :=
  measurable_peakCase N
    (fun k Y ↦ (∑ n ∈ refCells k, ‖normalizedDFT N Y n‖ ^ 2) / ((refCells k).card : ℝ))
    fun k ↦ (Finset.measurable_sum (refCells k) fun n _ ↦
      measurable_normSq_normalizedDFT N n).div_const _

private lemma measurable_cfarTestStat {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d))) :
    Measurable (cfarTestStat N refCells) :=
  (measurable_peakCase N (fun k Y ↦ ‖normalizedDFT N Y k‖ ^ 2)
    (measurable_normSq_normalizedDFT N)).div
    (measurable_caNoiseVarEst N refCells)

private lemma measurable_softCFARScore {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d))) (α : ℝ) :
    Measurable (fun Y : SignalTensor D N ↦ softCFARScore N refCells Y α) := by
  simp_rw [softCFARScore_eq_logb_cfarTestStat, Real.logb]
  exact ((Real.measurable_log.comp ((measurable_cfarTestStat N refCells).div_const α)).div_const
    (Real.log 10)).const_mul 10

private lemma ae_unique_peak_of_awgn
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {D : ℕ} {N : Fin D → ℕ} [∀ d, NeZero (N d)]
    {Y₀ : Ω → (∀ d : Fin D, Fin (N d)) → ℂ} (hY₀ : HasLaw Y₀ (awgnTensorMeasure D N 1) P) :
    ∀ᵐ ω ∂P, ∀ k, k ≠ peakCell N (WithLp.toLp 2 (Y₀ ω)) →
      ‖normalizedDFT N (WithLp.toLp 2 (Y₀ ω)) k‖ ^ 2 <
        ‖normalizedDFT N (WithLp.toLp 2 (Y₀ ω)) (peakCell N (WithLp.toLp 2 (Y₀ ω)))‖ ^ 2 := by
  have hprob : IsProbabilityMeasure P := hY₀.isProbabilityMeasure
  have hprob_exp : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let ι := ∀ d : Fin D, Fin (N d)
  let Z : ι → Ω → ℝ := fun n ω ↦ ‖normalizedDFT N (WithLp.toLp 2 (Y₀ ω)) n‖ ^ 2
  have hlaw (n : ι) : HasLaw (Z n) (expMeasure 1) P := by
    simpa [Z] using hasLaw_normSq_normalizedDFT_of_awgn zero_le_one hY₀ n
  have hindep : iIndepFun Z P := iIndepFun_normSq_normalizedDFT_of_awgn zero_le_one hY₀
  have hpair_ne (k₁ k₂ : ι) (hne : k₁ ≠ k₂) : ∀ᵐ ω ∂P, Z k₁ ω ≠ Z k₂ ω := by
    have hprod := (hindep.indepFun hne).hasLaw_prod (hlaw k₁) (hlaw k₂)
    have hs_meas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    have hzero : P ((fun ω ↦ (Z k₁ ω, Z k₂ ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable hprod.aemeasurable hs_meas, hprod.map_eq,
        Measure.prod_apply hs_meas]
      simp [MeasureTheory.measure_singleton]
    exact ae_iff.mpr (by simpa [ne_eq] using hzero)
  have hall : ∀ᵐ ω ∂P, ∀ k₁ k₂ : ι, k₁ ≠ k₂ → Z k₁ ω ≠ Z k₂ ω :=
    ae_all_iff.mpr fun k₁ ↦ ae_all_iff.mpr fun k₂ ↦
      if hne : k₁ ≠ k₂ then (hpair_ne k₁ k₂ hne).mono fun _ hω _ ↦ hω
      else ae_of_all P fun _ h ↦ absurd h hne
  filter_upwards [hall] with ω hω k hk
  exact lt_of_le_of_ne (normSq_normalizedDFT_le_peakCell N (WithLp.toLp 2 (Y₀ ω)) k)
    (hω k (peakCell N (WithLp.toLp 2 (Y₀ ω))) hk)

/-- Almost-sure simultaneous scale invariance of `cfarTestStat` and `softCFARScore` under
standard complex AWGN across all nonzero complex scalings $c \neq 0$. -/
theorem ae_cfar_smul_of_awgn
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {D : ℕ} {N : Fin D → ℕ} [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    {Y₀ : Ω → (∀ d : Fin D, Fin (N d)) → ℂ} (hY₀ : HasLaw Y₀ (awgnTensorMeasure D N 1) P) :
    ∀ᵐ ω ∂P, ∀ {c : ℂ} (α : ℝ), c ≠ 0 →
      cfarTestStat N refCells (c • WithLp.toLp 2 (Y₀ ω)) =
        cfarTestStat N refCells (WithLp.toLp 2 (Y₀ ω)) ∧
      softCFARScore N refCells (c • WithLp.toLp 2 (Y₀ ω)) α =
        softCFARScore N refCells (WithLp.toLp 2 (Y₀ ω)) α := by
  filter_upwards [ae_unique_peak_of_awgn hY₀] with ω huniq c α hc
  have hpeak := peakCell_smul_eq_of_unique N hc (WithLp.toLp 2 (Y₀ ω)) huniq
  exact ⟨cfarTestStat_smul N refCells hc (WithLp.toLp 2 (Y₀ ω)) hpeak,
    softCFARScore_smul N refCells hc (WithLp.toLp 2 (Y₀ ω)) α hpeak⟩

private lemma hasLaw_sqrt_smul_awgn
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {D : ℕ} {N : Fin D → ℕ}
    {σSq : ℝ} (hσ : 0 < σSq)
    {Y₀ : Ω → (∀ d : Fin D, Fin (N d)) → ℂ} (hY₀ : HasLaw Y₀ (awgnTensorMeasure D N 1) P) :
    HasLaw (fun ω ↦ ((Real.sqrt σSq : ℝ) : ℂ) • Y₀ ω) (awgnTensorMeasure D N σSq) P := by
  let ι := ∀ d : Fin D, Fin (N d)
  let c : ℂ := ((Real.sqrt σSq : ℝ) : ℂ)
  have hmap := TauCeti.Probability.map_affine_properComplexGaussianMeasure
    (0 : ι → ℂ) (posSemidef_smul_one_complex zero_le_one) (c • (1 : Matrix ι ι ℂ)) 0
  have hcov : (c • (1 : Matrix ι ι ℂ)) * ((1 : ℝ) • (1 : Matrix ι ι ℂ)) *
      (c • (1 : Matrix ι ι ℂ))ᴴ = σSq • (1 : Matrix ι ι ℂ) := by
    ext i j
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with hij
    · subst hij
      simp only [mul_one, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_one,
        Complex.real_smul, one_mul, c]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hσ.le]
    · simp
  rw [hcov, Matrix.mulVec_zero, add_zero, ← awgnTensorMeasure_def, ← awgnTensorMeasure_def,
    show (fun z ↦ (c • (1 : Matrix ι ι ℂ)) *ᵥ z + 0) = fun z : ι → ℂ ↦ c • z from
      funext fun z ↦ by ext i; simp [Matrix.smul_mulVec]] at hmap
  exact (HasLaw.mk (by fun_prop : Measurable (fun z : ι → ℂ ↦ c • z)).aemeasurable hmap).comp hY₀

private lemma ae_scaleInvariant_of_awgn
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    {σ : Ω → ℝ} (hσ_pos : ∀ ω, 0 < σ ω)
    {Y₀ : Ω → (∀ d : Fin D, Fin (N d)) → ℂ} (hY₀ : HasLaw Y₀ (awgnTensorMeasure D N 1) P)
    (f : SignalTensor D N → ℝ) (hf_smul : ∀ {c : ℂ} {Z : SignalTensor D N},
      c ≠ 0 → peakCell N (c • Z) = peakCell N Z → f (c • Z) = f Z) :
    (fun ω ↦ f (WithLp.toLp 2 ((σ ω : ℂ) • Y₀ ω))) =ᵐ[P]
      fun ω ↦ f (WithLp.toLp 2 (Y₀ ω)) := by
  filter_upwards [ae_unique_peak_of_awgn hY₀] with ω huniq
  have hc : (σ ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hσ_pos ω).ne'
  simpa [WithLp.toLp_smul] using
    hf_smul hc (peakCell_smul_eq_of_unique N hc (WithLp.toLp 2 (Y₀ ω)) huniq)

private lemma identDistrib_smul_awgn
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    {σ : Ω → ℝ} (hσ_ae : AEMeasurable σ P) (hσ_pos : ∀ ω, 0 < σ ω)
    {Y₀ : Ω → (∀ d : Fin D, Fin (N d)) → ℂ} (hY₀ : HasLaw Y₀ (awgnTensorMeasure D N 1) P)
    (f : SignalTensor D N → ℝ) (hf_meas : Measurable f)
    (hf_smul : ∀ {c : ℂ} {Z : SignalTensor D N},
      c ≠ 0 → peakCell N (c • Z) = peakCell N Z → f (c • Z) = f Z) :
    ProbabilityTheory.IdentDistrib
      (fun ω ↦ f (WithLp.toLp 2 ((σ ω : ℂ) • Y₀ ω)))
      (fun ω ↦ f (WithLp.toLp 2 (Y₀ ω))) P P :=
  ⟨(hf_meas.comp (PiLp.continuous_toLp 2 _).measurable).comp_aemeasurable
      ((Complex.continuous_ofReal.measurable.comp_aemeasurable hσ_ae).smul hY₀.aemeasurable),
    (hf_meas.comp (PiLp.continuous_toLp 2 _).measurable).comp_aemeasurable hY₀.aemeasurable,
    Measure.map_congr (ae_scaleInvariant_of_awgn N hσ_pos hY₀ f hf_smul)⟩

private lemma identDistrib_of_scaleInvariant_awgn
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)] {σSq : ℝ} (hσ : 0 < σSq)
    {Y : Ω₁ → (∀ d : Fin D, Fin (N d)) → ℂ} (hY : HasLaw Y (awgnTensorMeasure D N σSq) P₁)
    {Y₀ : Ω₂ → (∀ d : Fin D, Fin (N d)) → ℂ} (hY₀ : HasLaw Y₀ (awgnTensorMeasure D N 1) P₂)
    (f : SignalTensor D N → ℝ) (hf_meas : Measurable f)
    (hf_smul : ∀ {c : ℂ} {Z : SignalTensor D N},
      c ≠ 0 → peakCell N (c • Z) = peakCell N Z → f (c • Z) = f Z) :
    ProbabilityTheory.IdentDistrib
      (fun ω ↦ f (WithLp.toLp 2 (Y ω))) (fun ω ↦ f (WithLp.toLp 2 (Y₀ ω))) P₁ P₂ :=
  ((hY.identDistrib (hasLaw_sqrt_smul_awgn hσ hY₀)).comp
    (hf_meas.comp (PiLp.continuous_toLp 2 _).measurable)).trans
    (identDistrib_smul_awgn N aemeasurable_const (fun _ ↦ Real.sqrt_pos.mpr hσ)
      hY₀ f hf_meas hf_smul)

private lemma indepFun_smul_awgn
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    {σ : Ω → ℝ} (hσ_pos : ∀ ω, 0 < σ ω)
    {Y₀ : Ω → (∀ d : Fin D, Fin (N d)) → ℂ} (hY₀ : HasLaw Y₀ (awgnTensorMeasure D N 1) P)
    (hindep : ProbabilityTheory.IndepFun σ Y₀ P)
    (f : SignalTensor D N → ℝ) (hf_meas : Measurable f)
    (hf_smul : ∀ {c : ℂ} {Z : SignalTensor D N},
      c ≠ 0 → peakCell N (c • Z) = peakCell N Z → f (c • Z) = f Z) :
    ProbabilityTheory.IndepFun (fun ω ↦ f (WithLp.toLp 2 ((σ ω : ℂ) • Y₀ ω))) σ P :=
  (hindep.symm.comp (hf_meas.comp (PiLp.continuous_toLp 2 _).measurable) measurable_id).congr
    (ae_scaleInvariant_of_awgn N hσ_pos hY₀ f hf_smul).symm Filter.EventuallyEq.rfl

/-- Distributional invariance of the CA-CFAR test statistic $T(\mathcal{Y})$ across any positive
noise variance $\sigma^2 > 0$: the law under $\mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I})$
matches the law under unit-variance standard complex AWGN $\mathcal{CN}(\mathbf{0}, \mathbf{I})$. -/
theorem identDistrib_cfarTestStat_of_awgn
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    {σSq : ℝ} (hσ : 0 < σSq)
    {Y : Ω₁ → (∀ d : Fin D, Fin (N d)) → ℂ} (hY : HasLaw Y (awgnTensorMeasure D N σSq) P₁)
    {Y₀ : Ω₂ → (∀ d : Fin D, Fin (N d)) → ℂ} (hY₀ : HasLaw Y₀ (awgnTensorMeasure D N 1) P₂) :
    ProbabilityTheory.IdentDistrib (fun ω ↦ cfarTestStat N refCells (WithLp.toLp 2 (Y ω)))
      (fun ω ↦ cfarTestStat N refCells (WithLp.toLp 2 (Y₀ ω))) P₁ P₂ :=
  identDistrib_of_scaleInvariant_awgn N hσ hY hY₀ _ (measurable_cfarTestStat N refCells)
    (fun hc hpeak ↦ cfarTestStat_smul N refCells hc _ hpeak)

/-- Distributional invariance of the soft CFAR score $\Delta(\mathcal{Y}, \alpha)$ across any
positive noise variance $\sigma^2 > 0$. -/
theorem identDistrib_softCFARScore_of_awgn
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    {σSq : ℝ} (hσ : 0 < σSq)
    {Y : Ω₁ → (∀ d : Fin D, Fin (N d)) → ℂ} (hY : HasLaw Y (awgnTensorMeasure D N σSq) P₁)
    {Y₀ : Ω₂ → (∀ d : Fin D, Fin (N d)) → ℂ} (hY₀ : HasLaw Y₀ (awgnTensorMeasure D N 1) P₂)
    (α : ℝ) :
    ProbabilityTheory.IdentDistrib (fun ω ↦ softCFARScore N refCells (WithLp.toLp 2 (Y ω)) α)
      (fun ω ↦ softCFARScore N refCells (WithLp.toLp 2 (Y₀ ω)) α) P₁ P₂ :=
  identDistrib_of_scaleInvariant_awgn N hσ hY hY₀ _ (measurable_softCFARScore N refCells α)
    (fun hc hpeak ↦ softCFARScore_smul N refCells hc _ α hpeak)

/-- Distributional CFAR invariance under a positive random noise scale
$\sigma : \Omega \to \mathbb{R}$ independent of standard complex AWGN $\mathcal{Y}_0$: both the
CA-CFAR test statistic and the soft CFAR score of $\sigma(\omega) \mathcal{Y}_0(\omega)$ are
independent of $\sigma$ and identically distributed to those of unit-variance standard complex
AWGN $\mathcal{Y}_0$. -/
theorem cfar_invariance_of_randomScale_awgn
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    {σ : Ω → ℝ} (hσ_meas : Measurable σ) (hσ_pos : ∀ ω, 0 < σ ω)
    {Y₀ : Ω → (∀ d : Fin D, Fin (N d)) → ℂ} (hY₀ : HasLaw Y₀ (awgnTensorMeasure D N 1) P)
    (hindep : ProbabilityTheory.IndepFun σ Y₀ P) (α : ℝ) :
    ProbabilityTheory.IdentDistrib
        (fun ω ↦ cfarTestStat N refCells (WithLp.toLp 2 ((σ ω : ℂ) • Y₀ ω)))
        (fun ω ↦ cfarTestStat N refCells (WithLp.toLp 2 (Y₀ ω))) P P ∧
      ProbabilityTheory.IndepFun
        (fun ω ↦ cfarTestStat N refCells (WithLp.toLp 2 ((σ ω : ℂ) • Y₀ ω))) σ P ∧
      ProbabilityTheory.IdentDistrib
        (fun ω ↦ softCFARScore N refCells (WithLp.toLp 2 ((σ ω : ℂ) • Y₀ ω)) α)
        (fun ω ↦ softCFARScore N refCells (WithLp.toLp 2 (Y₀ ω)) α) P P ∧
      ProbabilityTheory.IndepFun
        (fun ω ↦ softCFARScore N refCells (WithLp.toLp 2 ((σ ω : ℂ) • Y₀ ω)) α) σ P := by
  have h1 : ∀ {c : ℂ} {Z : SignalTensor D N}, c ≠ 0 → peakCell N (c • Z) = peakCell N Z →
      cfarTestStat N refCells (c • Z) = cfarTestStat N refCells Z :=
    fun hc hpeak ↦ cfarTestStat_smul N refCells hc _ hpeak
  have h2 : ∀ {c : ℂ} {Z : SignalTensor D N}, c ≠ 0 → peakCell N (c • Z) = peakCell N Z →
      softCFARScore N refCells (c • Z) α = softCFARScore N refCells Z α :=
    fun hc hpeak ↦ softCFARScore_smul N refCells hc _ α hpeak
  exact ⟨identDistrib_smul_awgn N hσ_meas.aemeasurable hσ_pos hY₀ _
      (measurable_cfarTestStat N refCells) h1,
    indepFun_smul_awgn N hσ_pos hY₀ hindep _ (measurable_cfarTestStat N refCells) h1,
    identDistrib_smul_awgn N hσ_meas.aemeasurable hσ_pos hY₀ _
      (measurable_softCFARScore N refCells α) h2,
    indepFun_smul_awgn N hσ_pos hY₀ hindep _ (measurable_softCFARScore N refCells α) h2⟩

end CFARScaleInvariance

end Papers.arxiv_2210_10302
