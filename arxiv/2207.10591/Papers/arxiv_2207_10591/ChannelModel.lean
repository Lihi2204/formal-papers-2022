module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Barzegar Khalilsarai, Yi Song, Tianyu
   Yang, Giuseppe Caire, "FDD Massive MIMO Channel Training Optimal Rate Distortion Bounds and
   the Efficiency of one-shot Schemes", arXiv:2207.10591 (v1), https://arxiv.org/abs/2207.10591.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Complex.Euclidean.Space
import TauCeti.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Wideband FDD MIMO-OFDM Channel, Pilot Training, Linear MMSE, and QSE Foundations

This module formalizes the system model, training signal representations, complex Gaussian pilot
and noise probability laws, uplink capacity formula, linear minimum mean squared error (MMSE)
channel estimator with its Gaussian law and orthogonality principle, and high-SNR quality scaling
exponent (QSE) machinery for wideband FDD massive MIMO-OFDM systems.

## Main declarations

* **Channel and pilot grid carriers**: `ChannelIndex`, `subcarrierVecEquiv`, `ofdmTrainingMatrix`,
  `subcarrierPilotSignal`, `ofdmPilotSignal`, and `ofdmPilotSignal_eq`.
* **Pilot and noise laws**: `complexMatrixGaussianMeasure`, `ofdmPilotMeasure`,
  `isotropicPilotMeasure`, scaling laws under `Real.sqrt snr`, and conjugation invariance
  `properComplexGaussianMeasure_star`.
* **Uplink capacity**: `uplinkCapacity`, `uplinkCapacity_nonneg`, `uplinkCapacity_pos`, and
  `tendsto_uplinkCapacity_atTop`.
* **Linear MMSE estimation**: `mmseGain`, `mmseEstimate`, `mmseCovariance`, `mmseDistortion`,
  Loewner order dominance `mmseCovariance_le`, distortion bounds `mmseDistortion_nonneg` and
  `mmseDistortion_le_trace`, estimator law `law_mmseEstimate`, MSE identity
  `mmseDistortion_eq_mse`, and orthogonality decomposition `mse_eq_mmseDistortion_add`.
* **Asymptotic scaling and QSE**: `HasAsympScaling`, `HasQualityScalingExponent`,
  `hasQualityScalingExponent_of_hasAsympScaling`, and big-Theta algebra rules.

## Source correspondence

Formalizes Section `\label{sec:ch_training}` and the linear MMSE / big-Theta / QSE preliminaries
of Section `\label{sec:RD_LB}` and Appendix `\label{app:rate_asymp_thm_proof}` in
`main-one-col.tex` (`arXiv:2207.10591v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder MatrixOrder ENNReal

namespace Papers.arxiv_2207_10591

/-! ### 1. Channel and pilot grid carriers -/

/-- Wideband MIMO-OFDM channel index pairing subcarrier `n : Fin N` and antenna `m : Fin M`. -/
abbrev ChannelIndex (M N : ℕ) : Type := Fin N × Fin M

/-- Linear equivalence flattening subcarrier-indexed channel vectors `Fin N → Fin M → ℂ` into
concatenated wideband channel vectors `ChannelIndex M N → ℂ`. -/
@[expose]
def subcarrierVecEquiv (M N : ℕ) : (Fin N → Fin M → ℂ) ≃ₗ[ℂ] (ChannelIndex M N → ℂ) where
  toFun h nm := h nm.1 nm.2
  invFun v n m := v (n, m)
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  left_inv _ := by rfl
  right_inv _ := by rfl

/-- Definitional expansion of `subcarrierVecEquiv`. -/
theorem subcarrierVecEquiv_def (M N : ℕ) :
    subcarrierVecEquiv M N =
      { toFun := fun h nm ↦ h nm.1 nm.2
        invFun := fun v n m ↦ v (n, m)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } := by rfl

/-- Evaluation of `subcarrierVecEquiv M N h` at `(n, m)`. -/
@[simp, grind =]
theorem subcarrierVecEquiv_apply {M N : ℕ} (h : Fin N → Fin M → ℂ) (nm : ChannelIndex M N) :
    subcarrierVecEquiv M N h nm = h nm.1 nm.2 := by rfl

/-- Evaluation of `(subcarrierVecEquiv M N).symm v` at subcarrier `n` and antenna `m`. -/
@[simp, grind =]
theorem subcarrierVecEquiv_symm_apply {M N : ℕ} (v : ChannelIndex M N → ℂ) (n : Fin N)
    (m : Fin M) :
    (subcarrierVecEquiv M N).symm v n m = v (n, m) := by rfl

/-- Block-diagonal OFDM downlink training matrix placing `Xsub n'` in the `(n', n')` subcarrier
block for `n' ∈ NpSet` and `0` on non-pilot subcarriers. -/
@[expose]
def ofdmTrainingMatrix {M N T_p : ℕ} (NpSet : Finset (Fin N))
    (Xsub : ↥NpSet → Matrix (Fin M) (Fin T_p) ℂ) :
    Matrix (ChannelIndex M N) (↥NpSet × Fin T_p) ℂ :=
  Matrix.of fun nm n't ↦ if nm.1 = n't.1.1 then Xsub n't.1 nm.2 n't.2 else 0

/-- Definitional expansion of `ofdmTrainingMatrix`. -/
theorem ofdmTrainingMatrix_def {M N T_p : ℕ} (NpSet : Finset (Fin N))
    (Xsub : ↥NpSet → Matrix (Fin M) (Fin T_p) ℂ) :
    ofdmTrainingMatrix NpSet Xsub =
      Matrix.of fun nm n't ↦ if nm.1 = n't.1.1 then Xsub n't.1 nm.2 n't.2 else 0 := by rfl

/-- Entrywise formula for `ofdmTrainingMatrix`. -/
@[simp, grind =]
theorem ofdmTrainingMatrix_apply {M N T_p : ℕ} (NpSet : Finset (Fin N))
    (Xsub : ↥NpSet → Matrix (Fin M) (Fin T_p) ℂ) (n : Fin N) (m : Fin M)
    (n' : ↥NpSet) (t : Fin T_p) :
    ofdmTrainingMatrix NpSet Xsub (n, m) (n', t) =
      if n = n'.1 then Xsub n' m t else 0 := by rfl

/-- Diagonal subcarrier block entry of `ofdmTrainingMatrix`. -/
theorem ofdmTrainingMatrix_apply_self {M N T_p : ℕ} (NpSet : Finset (Fin N))
    (Xsub : ↥NpSet → Matrix (Fin M) (Fin T_p) ℂ) (n' : ↥NpSet) (m : Fin M) (t : Fin T_p) :
    ofdmTrainingMatrix NpSet Xsub (n'.1, m) (n', t) = Xsub n' m t := by
  simp

/-- Off-diagonal subcarrier block entry of `ofdmTrainingMatrix` vanishes. -/
theorem ofdmTrainingMatrix_apply_of_ne {M N T_p : ℕ} (NpSet : Finset (Fin N))
    (Xsub : ↥NpSet → Matrix (Fin M) (Fin T_p) ℂ) {n : Fin N} {n' : ↥NpSet} (hne : n ≠ n'.1)
    (m : Fin M) (t : Fin T_p) :
    ofdmTrainingMatrix NpSet Xsub (n, m) (n', t) = 0 := by
  simp [hne]

/-- Per-subcarrier received pilot signal vector `(Xsub n)ᴴ *ᵥ h n.1 + z n` at each pilot
subcarrier `n ∈ NpSet`. -/
@[expose]
def subcarrierPilotSignal {M N T_p : ℕ} (NpSet : Finset (Fin N))
    (Xsub : ↥NpSet → Matrix (Fin M) (Fin T_p) ℂ) (h : Fin N → Fin M → ℂ)
    (z : ↥NpSet → Fin T_p → ℂ) : ↥NpSet → Fin T_p → ℂ :=
  fun n ↦ (Xsub n)ᴴ *ᵥ h n.1 + z n

/-- Definitional expansion of `subcarrierPilotSignal`. -/
theorem subcarrierPilotSignal_def {M N T_p : ℕ} (NpSet : Finset (Fin N))
    (Xsub : ↥NpSet → Matrix (Fin M) (Fin T_p) ℂ) (h : Fin N → Fin M → ℂ)
    (z : ↥NpSet → Fin T_p → ℂ) :
    subcarrierPilotSignal NpSet Xsub h z = fun n ↦ (Xsub n)ᴴ *ᵥ h n.1 + z n := by rfl

/-- Evaluation of `subcarrierPilotSignal` at pilot subcarrier `n`. -/
@[simp, grind =]
theorem subcarrierPilotSignal_apply {M N T_p : ℕ} (NpSet : Finset (Fin N))
    (Xsub : ↥NpSet → Matrix (Fin M) (Fin T_p) ℂ) (h : Fin N → Fin M → ℂ)
    (z : ↥NpSet → Fin T_p → ℂ) (n : ↥NpSet) :
    subcarrierPilotSignal NpSet Xsub h z n = (Xsub n)ᴴ *ᵥ h n.1 + z n := by rfl

/-- Concatenated received downlink pilot observation vector `Xtrᴴ *ᵥ h + z` in column-vector
convention. -/
@[expose]
def ofdmPilotSignal {ι κ : Type*} [Fintype ι] (Xtr : Matrix ι κ ℂ) (h : ι → ℂ) (z : κ → ℂ) :
    κ → ℂ :=
  Xtrᴴ *ᵥ h + z

/-- Definitional expansion of `ofdmPilotSignal`. -/
theorem ofdmPilotSignal_def {ι κ : Type*} [Fintype ι] (Xtr : Matrix ι κ ℂ) (h : ι → ℂ)
    (z : κ → ℂ) :
    ofdmPilotSignal Xtr h z = Xtrᴴ *ᵥ h + z := by rfl

/-- Evaluation of `ofdmPilotSignal`. -/
@[simp, grind =]
theorem ofdmPilotSignal_apply {ι κ : Type*} [Fintype ι] (Xtr : Matrix ι κ ℂ) (h : ι → ℂ)
    (z : κ → ℂ) (k : κ) :
    ofdmPilotSignal Xtr h z k = (Xtrᴴ *ᵥ h) k + z k := by rfl

/-- Entrywise agreement between the concatenated `ofdmPilotSignal` and the per-subcarrier
`subcarrierPilotSignal`. -/
theorem ofdmPilotSignal_ofdmTrainingMatrix_apply {M N T_p : ℕ} (NpSet : Finset (Fin N))
    (Xsub : ↥NpSet → Matrix (Fin M) (Fin T_p) ℂ) (h : Fin N → Fin M → ℂ)
    (z : ↥NpSet → Fin T_p → ℂ) (n' : ↥NpSet) (t : Fin T_p) :
    ofdmPilotSignal (ofdmTrainingMatrix NpSet Xsub) (subcarrierVecEquiv M N h)
        (Function.uncurry z) (n', t) =
      subcarrierPilotSignal NpSet Xsub h z n' t := by
  simp only [ofdmPilotSignal_apply, subcarrierPilotSignal_apply, Pi.add_apply,
    Function.uncurry_apply_pair, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    ofdmTrainingMatrix_apply, subcarrierVecEquiv_apply, Fintype.sum_prod_type]
  congr 1
  rw [Finset.sum_eq_single n'.1]
  · simp
  · intro n _ hne
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ n'.1) hmem

/-- Blockwise agreement between the concatenated `ofdmPilotSignal` and the uncurried
`subcarrierPilotSignal`. -/
theorem ofdmPilotSignal_eq {M N T_p : ℕ} (NpSet : Finset (Fin N))
    (Xsub : ↥NpSet → Matrix (Fin M) (Fin T_p) ℂ) (h : Fin N → Fin M → ℂ)
    (z : ↥NpSet → Fin T_p → ℂ) :
    ofdmPilotSignal (ofdmTrainingMatrix NpSet Xsub) (subcarrierVecEquiv M N h)
        (Function.uncurry z) =
      Function.uncurry (subcarrierPilotSignal NpSet Xsub h z) := by
  ext ⟨n', t⟩
  exact ofdmPilotSignal_ofdmTrainingMatrix_apply NpSet Xsub h z n' t

/-- Conjugating the row-vector pilot model `star h ᵥ* Xtr + z` yields the column-vector pilot
model `ofdmPilotSignal Xtr h (star z)`. -/
theorem star_vecMul_add_eq_ofdmPilotSignal {ι κ : Type*} [Fintype ι]
    (Xtr : Matrix ι κ ℂ) (h : ι → ℂ) (z : κ → ℂ) :
    star (star h ᵥ* Xtr + z) = ofdmPilotSignal Xtr h (star z) := by
  ext k
  simp [ofdmPilotSignal_apply, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]

/-! ### 2. Pilot and noise probability measures -/

/-- Conjugating a proper complex Gaussian random vector conjugates its mean and transposes its
covariance matrix. -/
theorem properComplexGaussianMeasure_star {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℂ) (C : Matrix ι ι ℂ) :
    (TauCeti.Probability.properComplexGaussianMeasure m C).map star =
      TauCeti.Probability.properComplexGaussianMeasure (star m) Cᵀ := by
  by_cases hC : C.PosSemidef
  · have hCT : Cᵀ.PosSemidef := Matrix.posSemidef_transpose_iff.mpr hC
    let d : ι ⊕ ι → ℝ := Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ (-1 : ℝ))
    let J : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.diagonal d
    have hJmul (z : ι → ℂ) :
        J *ᵥ (TauCeti.complexToRealEuclidean ι z).ofLp =
          (TauCeti.complexToRealEuclidean ι (star z)).ofLp := by
      ext (i | i) <;> simp [J, d, Matrix.mulVec_diagonal]
    have hJcov :
        J * TauCeti.Probability.complexGaussianRealCovariance C * Jᵀ =
          TauCeti.Probability.complexGaussianRealCovariance Cᵀ := by
      simp only [J, Matrix.diagonal_transpose]
      ext (i | i) (j | j)
      · have hre : (C i j).re = (C j i).re := by
          simpa using congrArg Complex.re (hC.isHermitian.apply j i)
        simp [d, hre]
      · have him : -(C i j).im = (C j i).im := by
          simpa using congrArg Complex.im (hC.isHermitian.apply j i)
        simp [d]
        linarith
      · have him : -(C i j).im = (C j i).im := by
          simpa using congrArg Complex.im (hC.isHermitian.apply j i)
        simp [d]
        linarith
      · have hre : (C i j).re = (C j i).re := by
          simpa using congrArg Complex.re (hC.isHermitian.apply j i)
        simp [d, hre]
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (TauCeti.complexToRealEuclidean ι m)
      ((TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff C).2 hC) J 0
    have hL :
        (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ J.toEuclideanLin x + 0) =
          TauCeti.complexToRealEuclidean ι ∘ star ∘ (TauCeti.complexToRealEuclidean ι).symm := by
      funext x
      ext k
      simp only [add_zero, Function.comp_apply]
      rw [Matrix.ofLp_toLpLin (p := 2) (q := 2) J x]
      conv_lhs => rw [← (TauCeti.complexToRealEuclidean ι).apply_symm_apply x]
      exact congrFun (hJmul ((TauCeti.complexToRealEuclidean ι).symm x)) k
    have hm' :
        J.toEuclideanLin (TauCeti.complexToRealEuclidean ι m) + 0 =
          TauCeti.complexToRealEuclidean ι (star m) := by
      ext k
      simpa [add_zero] using congrFun (hJmul m) k
    rw [hL, hm', hJcov] at haff
    have hmeas_symm : Measurable (TauCeti.complexToRealEuclidean ι).symm :=
      (TauCeti.complexToRealEuclidean ι).symm.continuous.measurable
    have hmeas_fwd : Measurable (TauCeti.complexToRealEuclidean ι) :=
      (TauCeti.complexToRealEuclidean ι).continuous.measurable
    have h1 := congrArg (Measure.map (TauCeti.complexToRealEuclidean ι).symm) haff
    rw [Measure.map_map hmeas_symm (hmeas_fwd.comp (continuous_star.measurable.comp hmeas_symm))]
      at h1
    have hcancel :
        (⇑(TauCeti.complexToRealEuclidean ι).symm ∘
          (⇑(TauCeti.complexToRealEuclidean ι) ∘ star ∘
            ⇑(TauCeti.complexToRealEuclidean ι).symm)) =
          star ∘ ⇑(TauCeti.complexToRealEuclidean ι).symm := by
      funext x
      simp
    rw [hcancel, ← Measure.map_map continuous_star.measurable hmeas_symm] at h1
    simpa only [TauCeti.Probability.properComplexGaussianMeasure_def] using h1
  · have hCT : ¬ Cᵀ.PosSemidef := fun h ↦ hC (Matrix.posSemidef_transpose_iff.mp h)
    rw [TauCeti.Probability.properComplexGaussianMeasure_of_not_posSemidef m hC,
      TauCeti.Probability.properComplexGaussianMeasure_of_not_posSemidef (star m) hCT,
      Measure.map_dirac' (by fun_prop)]

/-- Conjugating a standard proper complex Gaussian vector preserves its distribution. -/
@[scoped simp]
theorem properComplexGaussianMeasure_star_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) 1).map star =
      TauCeti.Probability.properComplexGaussianMeasure 0 1 := by
  simp

/-- Conjugating a centered isotropic proper complex Gaussian vector preserves its distribution. -/
@[scoped simp]
theorem properComplexGaussianMeasure_star_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ℝ) :
    (TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) (v • 1)).map star =
      TauCeti.Probability.properComplexGaussianMeasure 0 (v • 1) := by
  simp [Matrix.transpose_smul, Matrix.transpose_one]

/-- Matrix-variate proper complex Gaussian law with i.i.d. `CN(0, v)` entries on `Matrix ι κ ℂ`. -/
def complexMatrixGaussianMeasure (ι κ : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (v : ℝ) : Measure (Matrix ι κ ℂ) :=
  (TauCeti.Probability.properComplexGaussianMeasure (0 : κ × ι → ℂ)
    (v • (1 : Matrix (κ × ι) (κ × ι) ℂ))).map (Matrix.vecLinearEquiv ℂ ι κ).symm

/-- Definitional expansion of `complexMatrixGaussianMeasure`. -/
theorem complexMatrixGaussianMeasure_def (ι κ : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (v : ℝ) :
    complexMatrixGaussianMeasure ι κ v =
      (TauCeti.Probability.properComplexGaussianMeasure (0 : κ × ι → ℂ)
        (v • (1 : Matrix (κ × ι) (κ × ι) ℂ))).map (Matrix.vecLinearEquiv ℂ ι κ).symm := by
  rfl

private lemma measurable_vecLinearEquiv_symm (ι κ : Type*) :
    Measurable (Matrix.vecLinearEquiv ℂ ι κ).symm :=
  Matrix.measurable_iff.mpr fun i j ↦ by
    simp only [Matrix.vecLinearEquiv_symm_apply]
    exact measurable_pi_apply (j, i)

/-- Every `complexMatrixGaussianMeasure` is a probability measure. -/
instance isProbabilityMeasure_complexMatrixGaussianMeasure (ι κ : Type*)
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (v : ℝ) :
    IsProbabilityMeasure (complexMatrixGaussianMeasure ι κ v) := by
  rw [complexMatrixGaussianMeasure_def]
  infer_instance

/-- Scaling a matrix-variate complex Gaussian by `Real.sqrt c` scales its entry variance by `c`.
-/
theorem map_smul_sqrt_complexMatrixGaussianMeasure (ι κ : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {c v : ℝ} (hc : 0 ≤ c) (hv : 0 ≤ v) :
    (complexMatrixGaussianMeasure ι κ v).map (fun X₀ : Matrix ι κ ℂ ↦ (Real.sqrt c : ℂ) • X₀) =
      complexMatrixGaussianMeasure ι κ (c * v) := by
  have hmeas_smul : Measurable (fun X₀ : Matrix ι κ ℂ ↦ (Real.sqrt c : ℂ) • X₀) :=
    Matrix.measurable_iff.mpr fun i j ↦ (Matrix.measurable_apply).const_mul _
  have hmeas_vec := measurable_vecLinearEquiv_symm ι κ
  have hcov_psd : (v • (1 : Matrix (κ × ι) (κ × ι) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hv
  let L : Matrix (κ × ι) (κ × ι) ℂ := (Real.sqrt c : ℂ) • (1 : Matrix (κ × ι) (κ × ι) ℂ)
  have hLcov : L * (v • (1 : Matrix (κ × ι) (κ × ι) ℂ)) * Lᴴ =
      (c * v) • (1 : Matrix (κ × ι) (κ × ι) ℂ) := by
    have hLconj : Lᴴ = (Real.sqrt c : ℂ) • (1 : Matrix (κ × ι) (κ × ι) ℂ) := by
      simp [L]
    rw [hLconj]
    simp only [L, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]
    ext a b
    by_cases hab : a = b
    · subst hab
      have hsq : (Real.sqrt c : ℂ) * (Real.sqrt c : ℂ) = (c : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc]
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, Complex.real_smul, smul_eq_mul, mul_one]
      calc
        (Real.sqrt c : ℂ) * ((v : ℂ) * (Real.sqrt c : ℂ))
            = ((Real.sqrt c : ℂ) * (Real.sqrt c : ℂ)) * (v : ℂ) := by ring
        _ = (c : ℂ) * (v : ℂ) := by rw [hsq]
        _ = ((c * v : ℝ) : ℂ) := (Complex.ofReal_mul c v).symm
    · simp [hab]
  have haff := TauCeti.Probability.map_affine_properComplexGaussianMeasure
    (0 : κ × ι → ℂ) hcov_psd L 0
  simp only [Matrix.mulVec_zero, add_zero, hLcov] at haff
  rw [complexMatrixGaussianMeasure_def, complexMatrixGaussianMeasure_def,
    Measure.map_map hmeas_smul hmeas_vec]
  have hcomp :
      ((fun X₀ : Matrix ι κ ℂ ↦ (Real.sqrt c : ℂ) • X₀) ∘
          (Matrix.vecLinearEquiv ℂ ι κ).symm) =
        (Matrix.vecLinearEquiv ℂ ι κ).symm ∘ (fun z : κ × ι → ℂ ↦ L *ᵥ z) := by
    funext z
    ext i j
    simp [L, Matrix.mulVec, dotProduct, Matrix.one_apply]
  rw [hcomp, ← Measure.map_map hmeas_vec (by fun_prop), haff]

/-- Variance scaling from `1 / M` to `snr / M` under multiplication by `Real.sqrt snr`. -/
theorem map_smul_sqrt_complexMatrixGaussianMeasure_div (ι κ : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : ℕ) {snr : ℝ} (hsnr : 0 ≤ snr) :
    (complexMatrixGaussianMeasure ι κ (1 / (M : ℝ))).map
        (fun X₀ : Matrix ι κ ℂ ↦ (Real.sqrt snr : ℂ) • X₀) =
      complexMatrixGaussianMeasure ι κ (snr / (M : ℝ)) := by
  have h1M : 0 ≤ (1 / (M : ℝ)) := one_div_nonneg.mpr (Nat.cast_nonneg M)
  rw [map_smul_sqrt_complexMatrixGaussianMeasure ι κ hsnr h1M, mul_one_div]

/-- Product probability law of independent per-subcarrier OFDM downlink pilot matrices with
entry variance `snrDL / M`. -/
def ofdmPilotMeasure (M N T_p : ℕ) (NpSet : Finset (Fin N)) (snrDL : ℝ) :
    Measure (↥NpSet → Matrix (Fin M) (Fin T_p) ℂ) :=
  Measure.pi fun _ ↦ complexMatrixGaussianMeasure (Fin M) (Fin T_p) (snrDL / M)

/-- Definitional expansion of `ofdmPilotMeasure`. -/
theorem ofdmPilotMeasure_def (M N T_p : ℕ) (NpSet : Finset (Fin N)) (snrDL : ℝ) :
    ofdmPilotMeasure M N T_p NpSet snrDL =
      Measure.pi fun _ ↦ complexMatrixGaussianMeasure (Fin M) (Fin T_p) (snrDL / M) := by rfl

/-- `ofdmPilotMeasure` is a probability measure. -/
instance isProbabilityMeasure_ofdmPilotMeasure (M N T_p : ℕ) (NpSet : Finset (Fin N))
    (snrDL : ℝ) :
    IsProbabilityMeasure (ofdmPilotMeasure M N T_p NpSet snrDL) := by
  rw [ofdmPilotMeasure_def]
  infer_instance

/-- Scaling normalized OFDM pilot matrices (`snrDL = 1`) by `Real.sqrt snrDL` produces
`ofdmPilotMeasure M N T_p NpSet snrDL`. -/
theorem map_smul_sqrt_ofdmPilotMeasure (M N T_p : ℕ) (NpSet : Finset (Fin N))
    {snrDL : ℝ} (hsnr : 0 ≤ snrDL) :
    (ofdmPilotMeasure M N T_p NpSet 1).map
        (fun X₀ : ↥NpSet → Matrix (Fin M) (Fin T_p) ℂ ↦
          fun n ↦ (Real.sqrt snrDL : ℂ) • X₀ n) =
      ofdmPilotMeasure M N T_p NpSet snrDL := by
  have hmeas : ∀ _ : ↥NpSet,
      Measurable (fun X₀ : Matrix (Fin M) (Fin T_p) ℂ ↦ (Real.sqrt snrDL : ℂ) • X₀) :=
    fun _ ↦ Matrix.measurable_iff.mpr fun i j ↦ (Matrix.measurable_apply).const_mul _
  rw [ofdmPilotMeasure_def, ofdmPilotMeasure_def, Measure.pi_map_pi fun i ↦ (hmeas i).aemeasurable]
  congr 1
  funext _
  simpa using map_smul_sqrt_complexMatrixGaussianMeasure_div (Fin M) (Fin T_p) M hsnr

/-- Isotropic wideband Gaussian training matrix law on `Matrix (ChannelIndex M N) (Fin β_tr) ℂ`
with i.i.d. `CN(0, snrDL / M)` entries. -/
def isotropicPilotMeasure (M N β_tr : ℕ) (snrDL : ℝ) :
    Measure (Matrix (ChannelIndex M N) (Fin β_tr) ℂ) :=
  complexMatrixGaussianMeasure (ChannelIndex M N) (Fin β_tr) (snrDL / M)

/-- Definitional expansion of `isotropicPilotMeasure`. -/
theorem isotropicPilotMeasure_def (M N β_tr : ℕ) (snrDL : ℝ) :
    isotropicPilotMeasure M N β_tr snrDL =
      complexMatrixGaussianMeasure (ChannelIndex M N) (Fin β_tr) (snrDL / M) := by rfl

/-- `isotropicPilotMeasure` is a probability measure. -/
instance isProbabilityMeasure_isotropicPilotMeasure (M N β_tr : ℕ) (snrDL : ℝ) :
    IsProbabilityMeasure (isotropicPilotMeasure M N β_tr snrDL) := by
  rw [isotropicPilotMeasure_def]
  infer_instance

/-- Scaling normalized isotropic pilot matrices (`snrDL = 1`) by `Real.sqrt snrDL` produces
`isotropicPilotMeasure M N β_tr snrDL`. -/
theorem map_smul_sqrt_isotropicPilotMeasure (M N β_tr : ℕ) {snrDL : ℝ} (hsnr : 0 ≤ snrDL) :
    (isotropicPilotMeasure M N β_tr 1).map
        (fun X₀ : Matrix (ChannelIndex M N) (Fin β_tr) ℂ ↦ (Real.sqrt snrDL : ℂ) • X₀) =
      isotropicPilotMeasure M N β_tr snrDL := by
  simpa [isotropicPilotMeasure_def] using
    map_smul_sqrt_complexMatrixGaussianMeasure_div (ChannelIndex M N) (Fin β_tr) M hsnr

/-! ### 3. Uplink capacity -/

/-- Per-user MIMO-MAC uplink capacity `logb 2 (1 + M * κ * snrDL)` in bits per channel use. -/
@[expose]
def uplinkCapacity (M : ℕ) (κ snrDL : ℝ) : ℝ :=
  Real.logb 2 (1 + (M : ℝ) * κ * snrDL)

/-- Definitional expansion of `uplinkCapacity`. -/
theorem uplinkCapacity_def (M : ℕ) (κ snrDL : ℝ) :
    uplinkCapacity M κ snrDL = Real.logb 2 (1 + (M : ℝ) * κ * snrDL) := by rfl

/-- Nonnegativity of `uplinkCapacity` for nonnegative power ratio `κ` and `snrDL`. -/
theorem uplinkCapacity_nonneg (M : ℕ) {κ snrDL : ℝ} (hκ : 0 ≤ κ) (hsnr : 0 ≤ snrDL) :
    0 ≤ uplinkCapacity M κ snrDL := by
  rw [uplinkCapacity_def]
  refine Real.logb_nonneg (by norm_num) ?_
  have hprod : 0 ≤ (M : ℝ) * κ * snrDL :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg M) hκ) hsnr
  linarith

/-- Strict positivity of `uplinkCapacity` when `0 < M`, `0 < κ`, and `0 < snrDL`. -/
theorem uplinkCapacity_pos {M : ℕ} (hM : 0 < M) {κ snrDL : ℝ} (hκ : 0 < κ) (hsnr : 0 < snrDL) :
    0 < uplinkCapacity M κ snrDL := by
  rw [uplinkCapacity_def]
  refine Real.logb_pos (by norm_num) ?_
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hprod : 0 < (M : ℝ) * κ * snrDL := mul_pos (mul_pos hM' hκ) hsnr
  linarith

/-- `uplinkCapacity M κ snrDL` diverges to `atTop` as `snrDL → atTop` whenever `0 < M` and
`0 < κ`. -/
theorem tendsto_uplinkCapacity_atTop {M : ℕ} (hM : 0 < M) {κ : ℝ} (hκ : 0 < κ) :
    Filter.Tendsto (fun snrDL ↦ uplinkCapacity M κ snrDL) Filter.atTop Filter.atTop := by
  simp_rw [uplinkCapacity_def]
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hlin : Filter.Tendsto (fun snrDL : ℝ ↦ 1 + (M : ℝ) * κ * snrDL)
      Filter.atTop Filter.atTop :=
    tendsto_const_nhds.add_atTop
      (Filter.Tendsto.const_mul_atTop (mul_pos hM' hκ) Filter.tendsto_id)
  exact (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp hlin

/-! ### 4. Linear MMSE estimator, covariance, distortion, and orthogonality -/

/-- Linear MMSE filter gain matrix `SigmaH * Xtr * (Xtrᴴ * SigmaH * Xtr + 1)⁻¹`. -/
@[expose]
def mmseGain {n p : ℕ} (SigmaH : Matrix (Fin n) (Fin n) ℂ) (Xtr : Matrix (Fin n) (Fin p) ℂ) :
    Matrix (Fin n) (Fin p) ℂ :=
  SigmaH * Xtr * (Xtrᴴ * SigmaH * Xtr + 1)⁻¹

/-- Definitional expansion of `mmseGain`. -/
theorem mmseGain_def {n p : ℕ} (SigmaH : Matrix (Fin n) (Fin n) ℂ)
    (Xtr : Matrix (Fin n) (Fin p) ℂ) :
    mmseGain SigmaH Xtr = SigmaH * Xtr * (Xtrᴴ * SigmaH * Xtr + 1)⁻¹ := by rfl

/-- Linear MMSE channel estimator `μ + mmseGain SigmaH Xtr *ᵥ (ytr - Xtrᴴ *ᵥ μ)` given prior mean
`μ`, covariance `SigmaH`, training matrix `Xtr`, and received pilot vector `ytr`. -/
@[expose]
def mmseEstimate {n p : ℕ} (μ : Fin n → ℂ) (SigmaH : Matrix (Fin n) (Fin n) ℂ)
    (Xtr : Matrix (Fin n) (Fin p) ℂ) (ytr : Fin p → ℂ) : Fin n → ℂ :=
  μ + mmseGain SigmaH Xtr *ᵥ (ytr - Xtrᴴ *ᵥ μ)

/-- Definitional expansion of `mmseEstimate`. -/
theorem mmseEstimate_def {n p : ℕ} (μ : Fin n → ℂ) (SigmaH : Matrix (Fin n) (Fin n) ℂ)
    (Xtr : Matrix (Fin n) (Fin p) ℂ) (ytr : Fin p → ℂ) :
    mmseEstimate μ SigmaH Xtr ytr = μ + mmseGain SigmaH Xtr *ᵥ (ytr - Xtrᴴ *ᵥ μ) := by rfl

/-- Covariance matrix `SigmaH * Xtr * (Xtrᴴ * SigmaH * Xtr + 1)⁻¹ * Xtrᴴ * SigmaH` of the linear
MMSE estimator. -/
@[expose]
def mmseCovariance {n p : ℕ} (SigmaH : Matrix (Fin n) (Fin n) ℂ)
    (Xtr : Matrix (Fin n) (Fin p) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  SigmaH * Xtr * (Xtrᴴ * SigmaH * Xtr + 1)⁻¹ * Xtrᴴ * SigmaH

/-- Definitional expansion of `mmseCovariance`. -/
theorem mmseCovariance_def {n p : ℕ} (SigmaH : Matrix (Fin n) (Fin n) ℂ)
    (Xtr : Matrix (Fin n) (Fin p) ℂ) :
    mmseCovariance SigmaH Xtr = SigmaH * Xtr * (Xtrᴴ * SigmaH * Xtr + 1)⁻¹ * Xtrᴴ * SigmaH := by
  rfl

/-- Minimum mean squared error `Re (trace (SigmaH - mmseCovariance SigmaH Xtr))` achieved by the
linear MMSE estimator. -/
@[expose]
def mmseDistortion {n p : ℕ} (SigmaH : Matrix (Fin n) (Fin n) ℂ)
    (Xtr : Matrix (Fin n) (Fin p) ℂ) : ℝ :=
  (SigmaH - mmseCovariance SigmaH Xtr).trace.re

/-- Definitional expansion of `mmseDistortion`. -/
theorem mmseDistortion_def {n p : ℕ} (SigmaH : Matrix (Fin n) (Fin n) ℂ)
    (Xtr : Matrix (Fin n) (Fin p) ℂ) :
    mmseDistortion SigmaH Xtr = (SigmaH - mmseCovariance SigmaH Xtr).trace.re := by rfl

/-- For any positive-semidefinite channel covariance `SigmaH`, the pilot observation covariance
`Xtrᴴ * SigmaH * Xtr + 1` is positive definite. -/
theorem posDef_conjTranspose_mul_add_one {n p : ℕ} {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH.PosSemidef) (Xtr : Matrix (Fin n) (Fin p) ℂ) :
    (Xtrᴴ * SigmaH * Xtr + 1).PosDef := by
  rw [add_comm]
  exact (Matrix.PosDef.one (n := Fin p) (R := ℂ)).add_conjTranspose_mul_posSemidef_mul hSigma Xtr

/-- The linear MMSE estimator covariance `mmseCovariance SigmaH Xtr` is positive semidefinite. -/
theorem mmseCovariance_posSemidef {n p : ℕ} {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH.PosSemidef) (Xtr : Matrix (Fin n) (Fin p) ℂ) :
    (mmseCovariance SigmaH Xtr).PosSemidef := by
  have hAinv : (Xtrᴴ * SigmaH * Xtr + 1)⁻¹.PosSemidef :=
    (posDef_conjTranspose_mul_add_one hSigma Xtr).inv.posSemidef
  have hcong := hAinv.mul_mul_conjTranspose_same (SigmaH * Xtr)
  have hconj : (SigmaH * Xtr)ᴴ = Xtrᴴ * SigmaH := by
    rw [Matrix.conjTranspose_mul, hSigma.isHermitian.eq]
  simpa only [mmseCovariance_def, hconj, Matrix.mul_assoc] using hcong

/-- The linear MMSE error covariance `SigmaH - mmseCovariance SigmaH Xtr` is positive
semidefinite. -/
theorem posSemidef_sub_mmseCovariance {n p : ℕ} {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH.PosSemidef) (Xtr : Matrix (Fin n) (Fin p) ℂ) :
    (SigmaH - mmseCovariance SigmaH Xtr).PosSemidef := by
  let A : Matrix (Fin p) (Fin p) ℂ := Xtrᴴ * SigmaH * Xtr + 1
  let B : Matrix (Fin p) (Fin n) ℂ := Xtrᴴ * SigmaH
  have hA : A.PosDef := posDef_conjTranspose_mul_add_one hSigma Xtr
  let _ : Invertible A := hA.isUnit.invertible
  have hBconj : Bᴴ = SigmaH * Xtr := by
    simp [B, Matrix.conjTranspose_mul, hSigma.isHermitian.eq]
  let R₁ : Matrix (Fin p ⊕ Fin n) (Fin n) ℂ :=
    Matrix.fromRows Xtrᴴ (1 : Matrix (Fin n) (Fin n) ℂ)
  let R₂ : Matrix (Fin p ⊕ Fin n) (Fin p) ℂ :=
    Matrix.fromRows (1 : Matrix (Fin p) (Fin p) ℂ) (0 : Matrix (Fin n) (Fin p) ℂ)
  have hblk₁ :
      Matrix.fromBlocks (Xtrᴴ * SigmaH * Xtr) B Bᴴ SigmaH = R₁ * SigmaH * R₁ᴴ := by
    ext a b
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        simp [R₁, Matrix.mul_apply, Matrix.conjTranspose_apply]
      | inr j =>
        simp [R₁, B, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    | inr i =>
      cases b with
      | inl j =>
        simp [R₁, hBconj, Matrix.mul_apply, Matrix.conjTranspose_apply]
      | inr j =>
        simp [R₁, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  have hblk₂ :
      Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) (0 : Matrix (Fin p) (Fin n) ℂ)
          (0 : Matrix (Fin n) (Fin p) ℂ) (0 : Matrix (Fin n) (Fin n) ℂ) =
        R₂ * R₂ᴴ := by
    ext a b
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        simp [R₂, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
      | inr j =>
        simp [R₂, Matrix.mul_apply, Matrix.conjTranspose_apply]
    | inr i =>
      cases b with
      | inl j =>
        simp [R₂, Matrix.mul_apply, Matrix.conjTranspose_apply]
      | inr j =>
        simp [R₂, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hblk_eq : Matrix.fromBlocks A B Bᴴ SigmaH = R₁ * SigmaH * R₁ᴴ + R₂ * R₂ᴴ := by
    rw [← hblk₁, ← hblk₂, Matrix.fromBlocks_add]
    simp [A]
  have hR₂_psd : (R₂ * R₂ᴴ).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      Matrix.posSemidef_conjTranspose_mul_self R₂ᴴ
  have hblk_psd : (Matrix.fromBlocks A B Bᴴ SigmaH).PosSemidef := by
    rw [hblk_eq]
    exact (hSigma.mul_mul_conjTranspose_same R₁).add hR₂_psd
  have hschur := (Matrix.PosDef.fromBlocks₁₁ B SigmaH hA).mp hblk_psd
  have heq : SigmaH - Bᴴ * A⁻¹ * B = SigmaH - mmseCovariance SigmaH Xtr := by
    simp [A, B, hBconj, mmseCovariance_def, Matrix.mul_assoc]
  rwa [heq] at hschur

/-- Löwner order dominance: `mmseCovariance SigmaH Xtr ≤ SigmaH` whenever `SigmaH.PosSemidef`. -/
theorem mmseCovariance_le {n p : ℕ} {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH.PosSemidef) (Xtr : Matrix (Fin n) (Fin p) ℂ) :
    mmseCovariance SigmaH Xtr ≤ SigmaH :=
  posSemidef_sub_mmseCovariance hSigma Xtr

/-- Nonnegativity of `mmseDistortion SigmaH Xtr` for positive-semidefinite `SigmaH`. -/
theorem mmseDistortion_nonneg {n p : ℕ} {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH.PosSemidef) (Xtr : Matrix (Fin n) (Fin p) ℂ) :
    0 ≤ mmseDistortion SigmaH Xtr := by
  rw [mmseDistortion_def]
  exact (Complex.nonneg_iff.mp (posSemidef_sub_mmseCovariance hSigma Xtr).trace_nonneg).1

/-- Upper bound `mmseDistortion SigmaH Xtr ≤ SigmaH.trace.re` for positive-semidefinite `SigmaH`.
-/
theorem mmseDistortion_le_trace {n p : ℕ} {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH.PosSemidef) (Xtr : Matrix (Fin n) (Fin p) ℂ) :
    mmseDistortion SigmaH Xtr ≤ SigmaH.trace.re := by
  rw [mmseDistortion_def, Matrix.trace_sub, Complex.sub_re, sub_le_self_iff]
  exact (Complex.nonneg_iff.mp (mmseCovariance_posSemidef hSigma Xtr).trace_nonneg).1

private lemma posSemidef_fromBlocks_diag {ι κ : Type*} [Finite ι] [Finite κ]
    {Sigma1 : Matrix ι ι ℂ} (hSigma1 : Sigma1.PosSemidef)
    {Sigma2 : Matrix κ κ ℂ} (hSigma2 : Sigma2.PosSemidef) :
    (Matrix.fromBlocks Sigma1 0 0 Sigma2).PosSemidef := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  let L₁ : Matrix (ι ⊕ κ) ι ℂ := Matrix.fromRows (1 : Matrix ι ι ℂ) (0 : Matrix κ ι ℂ)
  let L₂ : Matrix (ι ⊕ κ) κ ℂ := Matrix.fromRows (0 : Matrix ι κ ℂ) (1 : Matrix κ κ ℂ)
  have h₁ : Matrix.fromBlocks Sigma1 (0 : Matrix ι κ ℂ) 0 0 = L₁ * Sigma1 * L₁ᴴ := by
    ext (i | i) (j | j) <;>
      simp [L₁, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  have h₂ : Matrix.fromBlocks (0 : Matrix ι ι ℂ) (0 : Matrix ι κ ℂ) 0 Sigma2 =
      L₂ * Sigma2 * L₂ᴴ := by
    ext (i | i) (j | j) <;>
      simp [L₂, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  have hblk : Matrix.fromBlocks Sigma1 0 0 Sigma2 = L₁ * Sigma1 * L₁ᴴ + L₂ * Sigma2 * L₂ᴴ := by
    rw [← h₁, ← h₂, Matrix.fromBlocks_add]
    simp
  rw [hblk]
  exact (hSigma1.mul_mul_conjTranspose_same L₁).add (hSigma2.mul_mul_conjTranspose_same L₂)

/-- Product of two proper complex Gaussian laws equals the projection of a block-diagonal proper
complex Gaussian law on the disjoint union index type. -/
theorem prod_properComplexGaussianMeasure_eq_map
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (μ₁ : ι → ℂ) {Sigma1 : Matrix ι ι ℂ} (hSigma1 : Sigma1.PosSemidef)
    (μ₂ : κ → ℂ) {Sigma2 : Matrix κ κ ℂ} (hSigma2 : Sigma2.PosSemidef) :
    (TauCeti.Probability.properComplexGaussianMeasure μ₁ Sigma1).prod
        (TauCeti.Probability.properComplexGaussianMeasure μ₂ Sigma2) =
      (TauCeti.Probability.properComplexGaussianMeasure (Sum.elim μ₁ μ₂)
        (Matrix.fromBlocks Sigma1 0 0 Sigma2)).map (fun w ↦ (w ∘ Sum.inl, w ∘ Sum.inr)) := by
  let SigmaJ : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := Matrix.fromBlocks Sigma1 0 0 Sigma2
  let μJ : Measure (ι ⊕ κ → ℂ) :=
    TauCeti.Probability.properComplexGaussianMeasure (Sum.elim μ₁ μ₂) SigmaJ
  have hSigmaJ : SigmaJ.PosSemidef := posSemidef_fromBlocks_diag hSigma1 hSigma2
  let X : ι ⊕ ι → (ι ⊕ κ → ℂ) → ℝ := fun a w ↦ match a with
    | Sum.inl i => (w (Sum.inl i)).re
    | Sum.inr i => (w (Sum.inl i)).im
  let Y : κ ⊕ κ → (ι ⊕ κ → ℂ) → ℝ := fun b w ↦ match b with
    | Sum.inl j => (w (Sum.inr j)).re
    | Sum.inr j => (w (Sum.inr j)).im
  let T : (ι ⊕ κ → ℂ) →L[ℝ] (ι ⊕ ι → ℝ) × (κ ⊕ κ → ℝ) :=
    { toFun := fun w ↦ (fun a ↦ X a w, fun b ↦ Y b w)
      map_add' := fun w₁ w₂ ↦ by
        ext (i | i) <;> simp [X, Y]
      map_smul' := fun r w ↦ by
        ext (i | i) <;> simp [X, Y]
      cont := by
        refine Continuous.prodMk (continuous_pi fun a ↦ ?_) (continuous_pi fun b ↦ ?_)
        · cases a <;> simp only [X] <;> fun_prop
        · cases b <;> simp only [Y] <;> fun_prop }
  have hId : HasGaussianLaw id μJ := IsGaussian.hasGaussianLaw_id
  have hXY : HasGaussianLaw (fun w ↦ (fun a ↦ X a w, fun b ↦ Y b w)) μJ :=
    hId.map_of_measurable T (by fun_prop)
  have hcov : ∀ a b, cov[X a, Y b; μJ] = 0 := by
    intro a b
    let e : ι ⊕ ι → (ι ⊕ κ) ⊕ (ι ⊕ κ) := Sum.map Sum.inl Sum.inl
    let f : κ ⊕ κ → (ι ⊕ κ) ⊕ (ι ⊕ κ) := Sum.map Sum.inr Sum.inr
    have hXeq : X a =
        (fun x : EuclideanSpace ℝ ((ι ⊕ κ) ⊕ (ι ⊕ κ)) ↦ x (e a)) ∘
          TauCeti.complexToRealEuclidean (ι ⊕ κ) := by
      funext w
      cases a <;> simp [X, e]
    have hYeq : Y b =
        (fun x : EuclideanSpace ℝ ((ι ⊕ κ) ⊕ (ι ⊕ κ)) ↦ x (f b)) ∘
          TauCeti.complexToRealEuclidean (ι ⊕ κ) := by
      funext w
      cases b <;> simp [Y, f]
    rw [hXeq, hYeq, ← covariance_map (by fun_prop) (by fun_prop) (by fun_prop),
      TauCeti.Probability.map_complexToRealEuclidean_properComplexGaussianMeasure,
      ProbabilityTheory.covariance_eval_multivariateGaussian
        ((TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff SigmaJ).2 hSigmaJ)]
    cases a <;> cases b <;> simp [e, f, SigmaJ]
  have hind_real : IndepFun (fun w a ↦ X a w) (fun w b ↦ Y b w) μJ :=
    hXY.indepFun_of_covariance_eval hcov
  let φ₁ : (ι ⊕ ι → ℝ) → (ι → ℂ) :=
    fun v i ↦ Complex.equivRealProdCLM.symm (v (Sum.inl i), v (Sum.inr i))
  let φ₂ : (κ ⊕ κ → ℝ) → (κ → ℂ) :=
    fun v j ↦ Complex.equivRealProdCLM.symm (v (Sum.inl j), v (Sum.inr j))
  have hmeas₁ : Measurable (fun w : ι ⊕ κ → ℂ ↦ fun i : ι ↦ w (Sum.inl i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (Sum.inl i)
  have hmeas₂ : Measurable (fun w : ι ⊕ κ → ℂ ↦ fun j : κ ↦ w (Sum.inr j)) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (Sum.inr j)
  have hind : IndepFun (fun w : ι ⊕ κ → ℂ ↦ w ∘ Sum.inl) (fun w : ι ⊕ κ → ℂ ↦ w ∘ Sum.inr) μJ := by
    have hφ₁ : φ₁ ∘ (fun w a ↦ X a w) = fun w ↦ w ∘ Sum.inl := by
      funext w
      ext i
      exact Complex.equivRealProdCLM.symm_apply_apply (w (Sum.inl i))
    have hφ₂ : φ₂ ∘ (fun w b ↦ Y b w) = fun w ↦ w ∘ Sum.inr := by
      funext w
      ext j
      exact Complex.equivRealProdCLM.symm_apply_apply (w (Sum.inr j))
    rw [← hφ₁, ← hφ₂]
    exact hind_real.comp (by fun_prop) (by fun_prop)
  have hprod :=
    (indepFun_iff_map_prod_eq_prod_map_map hmeas₁.aemeasurable hmeas₂.aemeasurable).mp hind
  have hsub₁ : SigmaJ.submatrix Sum.inl Sum.inl = Sigma1 := by
    ext i j
    simp [SigmaJ]
  have hsub₂ : SigmaJ.submatrix Sum.inr Sum.inr = Sigma2 := by
    ext i j
    simp [SigmaJ]
  have hm₁ : μJ.map (fun w i ↦ w (Sum.inl i)) =
      TauCeti.Probability.properComplexGaussianMeasure μ₁ Sigma1 := by
    have h := TauCeti.Probability.map_comp_properComplexGaussianMeasure
      (Sum.elim μ₁ μ₂) hSigmaJ Sum.inl
    rw [hsub₁] at h
    exact h
  have hm₂ : μJ.map (fun w j ↦ w (Sum.inr j)) =
      TauCeti.Probability.properComplexGaussianMeasure μ₂ Sigma2 := by
    have h := TauCeti.Probability.map_comp_properComplexGaussianMeasure
      (Sum.elim μ₁ μ₂) hSigmaJ Sum.inr
    rw [hsub₂] at h
    exact h
  symm
  exact hprod.trans (by rw [hm₁, hm₂])

private lemma mmseGain_mul_add_one {n p : ℕ} {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH.PosSemidef) (Xtr : Matrix (Fin n) (Fin p) ℂ) :
    mmseGain SigmaH Xtr * (Xtrᴴ * SigmaH * Xtr + 1) = SigmaH * Xtr := by
  have hdet : IsUnit (Xtrᴴ * SigmaH * Xtr + 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_conjTranspose_mul_add_one hSigma Xtr).isUnit
  rw [mmseGain_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

private lemma conjTranspose_mmseGain {n p : ℕ} {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH.PosSemidef) (Xtr : Matrix (Fin n) (Fin p) ℂ) :
    (mmseGain SigmaH Xtr)ᴴ = (Xtrᴴ * SigmaH * Xtr + 1)⁻¹ * Xtrᴴ * SigmaH := by
  have hAinvH : ((Xtrᴴ * SigmaH * Xtr + 1)⁻¹)ᴴ = (Xtrᴴ * SigmaH * Xtr + 1)⁻¹ :=
    (posDef_conjTranspose_mul_add_one hSigma Xtr).inv.isHermitian.eq
  rw [mmseGain_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hAinvH, hSigma.isHermitian.eq, ← Matrix.mul_assoc]

private lemma add_one_mul_conjTranspose_mmseGain {n p : ℕ} {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH.PosSemidef) (Xtr : Matrix (Fin n) (Fin p) ℂ) :
    (Xtrᴴ * SigmaH * Xtr + 1) * (mmseGain SigmaH Xtr)ᴴ = Xtrᴴ * SigmaH := by
  have hdet : IsUnit (Xtrᴴ * SigmaH * Xtr + 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_conjTranspose_mul_add_one hSigma Xtr).isUnit
  rw [conjTranspose_mmseGain hSigma Xtr, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv (Xtrᴴ * SigmaH * Xtr + 1) hdet, Matrix.one_mul]

private lemma measurable_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    Measurable (fun v : Fin n → ℂ ↦ A *ᵥ v) :=
  Measurable.of_eval fun i ↦ by
    change Measurable fun v : Fin n → ℂ ↦ ∑ j : Fin n, A i j * v j
    exact Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)

private lemma measurable_mmseEstimate {n p : ℕ} (μ : Fin n → ℂ)
    (SigmaH : Matrix (Fin n) (Fin n) ℂ) (Xtr : Matrix (Fin n) (Fin p) ℂ) :
    Measurable (mmseEstimate μ SigmaH Xtr) :=
  measurable_const.add
    ((measurable_mulVec (mmseGain SigmaH Xtr)).comp (measurable_id.sub measurable_const))

/-- The linear MMSE estimator `mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ h + z)` has law
`properComplexGaussianMeasure μ (mmseCovariance SigmaH Xtr)` when `h ~ CN(μ, SigmaH)` and
`z ~ CN(0, 1)` are independent. -/
theorem law_mmseEstimate {n p : ℕ} (μ : Fin n → ℂ) {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH.PosSemidef) (Xtr : Matrix (Fin n) (Fin p) ℂ) :
    ((TauCeti.Probability.properComplexGaussianMeasure μ SigmaH).prod
        (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin p → ℂ) 1)).map
        (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦
          mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ q.1 + q.2)) =
      TauCeti.Probability.properComplexGaussianMeasure μ (mmseCovariance SigmaH Xtr) := by
  have hprod := prod_properComplexGaussianMeasure_eq_map μ hSigma (0 : Fin p → ℂ)
    (Matrix.PosSemidef.one (n := Fin p) (R := ℂ))
  have hSigmaJ : (Matrix.fromBlocks SigmaH (0 : Matrix (Fin n) (Fin p) ℂ) 0 1).PosSemidef :=
    posSemidef_fromBlocks_diag hSigma (Matrix.PosSemidef.one (n := Fin p) (R := ℂ))
  let K := mmseGain SigmaH Xtr
  let L : Matrix (Fin n) (Fin n ⊕ Fin p) ℂ := Matrix.fromCols (K * Xtrᴴ) K
  let c : Fin n → ℂ := μ - K *ᵥ (Xtrᴴ *ᵥ μ)
  have hcomp :
      (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦ mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ q.1 + q.2)) ∘
          (fun w : Fin n ⊕ Fin p → ℂ ↦ (w ∘ Sum.inl, w ∘ Sum.inr)) =
        fun w ↦ L *ᵥ w + c := by
    funext w
    have hsplit : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := (Sum.elim_comp_inl_inr w).symm
    conv_rhs => rw [hsplit]
    ext i
    simp only [Function.comp_apply, mmseEstimate_def, K, L, c, Matrix.fromCols_mulVec,
      Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_sub, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, Pi.add_apply, Pi.sub_apply]
    ring
  have hmean : L *ᵥ Sum.elim μ (0 : Fin p → ℂ) + c = μ := by
    ext i
    simp only [L, c, Matrix.fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.mulVec_zero, add_zero, Matrix.mulVec_mulVec, Pi.add_apply, Pi.sub_apply]
    ring
  have hcov :
      L * Matrix.fromBlocks SigmaH (0 : Matrix (Fin n) (Fin p) ℂ) 0 1 * Lᴴ =
        mmseCovariance SigmaH Xtr := by
    have hLconj : Lᴴ = Matrix.fromRows (Xtr * Kᴴ) Kᴴ := by
      have hKX : (K * Xtrᴴ)ᴴ = Xtr * Kᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      ext (i | i) j
      · simpa [L, Matrix.conjTranspose_apply] using congrFun (congrFun hKX i) j
      · simp [L, Matrix.conjTranspose_apply]
    rw [hLconj, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one]
    calc
      K * Xtrᴴ * SigmaH * (Xtr * Kᴴ) + K * Kᴴ
          = K * (Xtrᴴ * SigmaH * Xtr + 1) * Kᴴ := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = (SigmaH * Xtr) * ((Xtrᴴ * SigmaH * Xtr + 1)⁻¹ * Xtrᴴ * SigmaH) := by
            rw [mmseGain_mul_add_one hSigma Xtr, conjTranspose_mmseGain hSigma Xtr]
      _ = mmseCovariance SigmaH Xtr := by
            simp only [mmseCovariance_def, Matrix.mul_assoc]
  have hmeas_est :
      Measurable (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦
        mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ q.1 + q.2)) :=
    (measurable_mmseEstimate μ SigmaH Xtr).comp
      ((measurable_mulVec Xtrᴴ).comp measurable_fst |>.add measurable_snd)
  have hmeas_proj : Measurable (fun w : Fin n ⊕ Fin p → ℂ ↦ (w ∘ Sum.inl, w ∘ Sum.inr)) :=
    Measurable.prodMk (Measurable.of_eval fun i ↦ measurable_pi_apply (Sum.inl i))
      (Measurable.of_eval fun j ↦ measurable_pi_apply (Sum.inr j))
  rw [hprod, Measure.map_map hmeas_est hmeas_proj, hcomp,
    TauCeti.Probability.map_affine_properComplexGaussianMeasure _ hSigmaJ L c, hmean, hcov]

/-- Joint pushforward of `(h, z) ~ CN(μ, SigmaH) × CN(0, 1)` under the error-and-observation map
`(h, z) ↦ (h - mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ h + z), Xtrᴴ *ᵥ h + z)` splits into the product
of `CN(0, SigmaH - mmseCovariance SigmaH Xtr)` and `CN(Xtrᴴ *ᵥ μ, Xtrᴴ * SigmaH * Xtr + 1)`. -/
private theorem map_err_obs_properComplexGaussianMeasure {n p : ℕ} (μ : Fin n → ℂ)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ} (hSigma : SigmaH.PosSemidef)
    (Xtr : Matrix (Fin n) (Fin p) ℂ) :
    ((TauCeti.Probability.properComplexGaussianMeasure μ SigmaH).prod
        (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin p → ℂ) 1)).map
        (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦
          (q.1 - mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ q.1 + q.2), Xtrᴴ *ᵥ q.1 + q.2)) =
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin n → ℂ)
        (SigmaH - mmseCovariance SigmaH Xtr)).prod
        (TauCeti.Probability.properComplexGaussianMeasure (Xtrᴴ *ᵥ μ)
          (Xtrᴴ * SigmaH * Xtr + 1)) := by
  have hprod_in := prod_properComplexGaussianMeasure_eq_map μ hSigma (0 : Fin p → ℂ)
    (Matrix.PosSemidef.one (n := Fin p) (R := ℂ))
  have hprod_out := prod_properComplexGaussianMeasure_eq_map (0 : Fin n → ℂ)
    (posSemidef_sub_mmseCovariance hSigma Xtr) (Xtrᴴ *ᵥ μ)
    (posDef_conjTranspose_mul_add_one hSigma Xtr).posSemidef
  have hSigmaJ : (Matrix.fromBlocks SigmaH (0 : Matrix (Fin n) (Fin p) ℂ) 0 1).PosSemidef :=
    posSemidef_fromBlocks_diag hSigma (Matrix.PosSemidef.one (n := Fin p) (R := ℂ))
  let K := mmseGain SigmaH Xtr
  let M : Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin p) ℂ :=
    Matrix.fromBlocks (1 - K * Xtrᴴ) (-K) Xtrᴴ 1
  let b : Fin n ⊕ Fin p → ℂ := Sum.elim (K *ᵥ (Xtrᴴ *ᵥ μ) - μ) (0 : Fin p → ℂ)
  have hmean : M *ᵥ Sum.elim μ (0 : Fin p → ℂ) + b = Sum.elim (0 : Fin n → ℂ) (Xtrᴴ *ᵥ μ) := by
    ext (i | i)
    · simp only [M, b, Matrix.fromBlocks_mulVec, Sum.elim_inl, Sum.elim_comp_inl,
        Sum.elim_comp_inr, Matrix.mulVec_zero, add_zero, Matrix.sub_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_mulVec, Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
      ring
    · simp [M, b, Matrix.fromBlocks_mulVec]
  have hcov :
      M * Matrix.fromBlocks SigmaH (0 : Matrix (Fin n) (Fin p) ℂ) 0 1 * Mᴴ =
        Matrix.fromBlocks (SigmaH - mmseCovariance SigmaH Xtr) 0 0
          (Xtrᴴ * SigmaH * Xtr + 1) := by
    have hMconj : Mᴴ = Matrix.fromBlocks (1 - Xtr * Kᴴ) Xtr (-Kᴴ) 1 := by
      have hKX : (1 - K * Xtrᴴ)ᴴ = 1 - Xtr * Kᴴ := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose]
      ext (i | i) (j | j)
      · simpa [M, Matrix.conjTranspose_apply] using congrFun (congrFun hKX i) j
      · simp [M, Matrix.conjTranspose_apply]
      · simp [M, Matrix.conjTranspose_apply]
      · simp [M, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
    have hKgain1 : K * Xtrᴴ * SigmaH = mmseCovariance SigmaH Xtr := by
      simp [K, mmseGain_def, mmseCovariance_def, Matrix.mul_assoc]
    have hKgain2 : SigmaH * Xtr * Kᴴ = mmseCovariance SigmaH Xtr := by
      simp [K, conjTranspose_mmseGain hSigma Xtr, mmseCovariance_def, Matrix.mul_assoc]
    have hKquad : K * (Xtrᴴ * SigmaH * Xtr + 1) * Kᴴ = mmseCovariance SigmaH Xtr := by
      rw [mmseGain_mul_add_one hSigma Xtr, conjTranspose_mmseGain hSigma Xtr]
      simp [mmseCovariance_def, Matrix.mul_assoc]
    rw [hMconj, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul]
    congr 1
    · calc
        (1 - K * Xtrᴴ) * SigmaH * (1 - Xtr * Kᴴ) + (-K) * (-Kᴴ)
            = SigmaH - SigmaH * Xtr * Kᴴ - K * Xtrᴴ * SigmaH +
                K * (Xtrᴴ * SigmaH * Xtr + 1) * Kᴴ := by
                simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
                  Matrix.mul_add, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
                  Matrix.mul_assoc]
                abel
        _ = SigmaH - mmseCovariance SigmaH Xtr := by
              rw [hKgain1, hKgain2, hKquad]
              abel
    · calc
        (1 - K * Xtrᴴ) * SigmaH * Xtr + (-K)
            = SigmaH * Xtr - K * (Xtrᴴ * SigmaH * Xtr + 1) := by
                simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_add,
                  Matrix.mul_assoc]
                abel
        _ = 0 := by rw [mmseGain_mul_add_one hSigma Xtr, sub_self]
    · calc
        Xtrᴴ * SigmaH * (1 - Xtr * Kᴴ) + (-Kᴴ)
            = Xtrᴴ * SigmaH - (Xtrᴴ * SigmaH * Xtr + 1) * Kᴴ := by
                simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, Matrix.add_mul,
                  Matrix.mul_assoc]
                abel
        _ = 0 := by rw [add_one_mul_conjTranspose_mmseGain hSigma Xtr, sub_self]
  have haff := TauCeti.Probability.map_affine_properComplexGaussianMeasure
    (Sum.elim μ (0 : Fin p → ℂ)) hSigmaJ M b
  rw [hmean, hcov] at haff
  have hcomp_left :
      (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦
          (q.1 - mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ q.1 + q.2), Xtrᴴ *ᵥ q.1 + q.2)) ∘
          (fun w : Fin n ⊕ Fin p → ℂ ↦ (w ∘ Sum.inl, w ∘ Sum.inr)) =
        (fun w : Fin n ⊕ Fin p → ℂ ↦ (w ∘ Sum.inl, w ∘ Sum.inr)) ∘
          (fun w ↦ M *ᵥ w + b) := by
    funext w
    have hsplit : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := (Sum.elim_comp_inl_inr w).symm
    conv_rhs => rw [hsplit]
    ext i
    · simp only [Function.comp_apply, mmseEstimate_def, K, M, b, Matrix.fromBlocks_mulVec,
        Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.sub_mulVec, Matrix.one_mulVec,
        Matrix.neg_mulVec, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      ring
    · simp [M, b, Matrix.fromBlocks_mulVec]
  have hmeas_Φ :
      Measurable (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦
        (q.1 - mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ q.1 + q.2), Xtrᴴ *ᵥ q.1 + q.2)) :=
    (measurable_fst.sub ((measurable_mmseEstimate μ SigmaH Xtr).comp
      ((measurable_mulVec Xtrᴴ).comp measurable_fst |>.add measurable_snd))).prodMk
      ((measurable_mulVec Xtrᴴ).comp measurable_fst |>.add measurable_snd)
  have hmeas_proj : Measurable (fun w : Fin n ⊕ Fin p → ℂ ↦ (w ∘ Sum.inl, w ∘ Sum.inr)) :=
    Measurable.prodMk (Measurable.of_eval fun i ↦ measurable_pi_apply (Sum.inl i))
      (Measurable.of_eval fun j ↦ measurable_pi_apply (Sum.inr j))
  rw [hprod_in, hprod_out, Measure.map_map hmeas_Φ hmeas_proj, hcomp_left,
    ← Measure.map_map hmeas_proj (by fun_prop), haff]

/-- The expected squared Euclidean error of the linear MMSE estimator equals `mmseDistortion`.
-/
theorem mmseDistortion_eq_mse {n p : ℕ} (μ : Fin n → ℂ) {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH.PosSemidef) (Xtr : Matrix (Fin n) (Fin p) ℂ) :
    ∫ q : (Fin n → ℂ) × (Fin p → ℂ),
        ∑ i : Fin n, ‖q.1 i - mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ q.1 + q.2) i‖ ^ 2
        ∂((TauCeti.Probability.properComplexGaussianMeasure μ SigmaH).prod
          (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin p → ℂ) 1)) =
      mmseDistortion SigmaH Xtr := by
  let P := (TauCeti.Probability.properComplexGaussianMeasure μ SigmaH).prod
    (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin p → ℂ) 1)
  let Φ : (Fin n → ℂ) × (Fin p → ℂ) → (Fin n → ℂ) × (Fin p → ℂ) :=
    fun q ↦ (q.1 - mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ q.1 + q.2), Xtrᴴ *ᵥ q.1 + q.2)
  have hΦ_meas : Measurable Φ :=
    (measurable_fst.sub ((measurable_mmseEstimate μ SigmaH Xtr).comp
      ((measurable_mulVec Xtrᴴ).comp measurable_fst |>.add measurable_snd))).prodMk
      ((measurable_mulVec Xtrᴴ).comp measurable_fst |>.add measurable_snd)
  have hmap :
      ∫ q, ∑ i : Fin n, ‖q.1 i - mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ q.1 + q.2) i‖ ^ 2 ∂P =
        ∫ r : (Fin n → ℂ) × (Fin p → ℂ), ∑ i : Fin n, ‖r.1 i‖ ^ 2 ∂(P.map Φ) := by
    rw [integral_map hΦ_meas.aemeasurable (by fun_prop)]
    rfl
  rw [hmap, map_err_obs_properComplexGaussianMeasure μ hSigma Xtr]
  let μerr :=
    TauCeti.Probability.properComplexGaussianMeasure (0 : Fin n → ℂ)
      (SigmaH - mmseCovariance SigmaH Xtr)
  let μy :=
    TauCeti.Probability.properComplexGaussianMeasure (Xtrᴴ *ᵥ μ) (Xtrᴴ * SigmaH * Xtr + 1)
  have hint_err : ∀ i : Fin n, Integrable (fun e : Fin n → ℂ ↦ ‖e i‖ ^ 2) μerr := by
    intro i
    simpa using TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Fin n → ℂ) (SigmaH - mmseCovariance SigmaH Xtr) i
  have hmem_prod :
      ∀ i : Fin n, MemLp (fun r : (Fin n → ℂ) × (Fin p → ℂ) ↦ r.1 i) 2 (μerr.prod μy) :=
    fun i ↦ (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure
      (0 : Fin n → ℂ) (SigmaH - mmseCovariance SigmaH Xtr) i 2 (by simp)).comp_measurePreserving
      MeasureTheory.measurePreserving_fst
  have hint_prod :
      Integrable (fun r : (Fin n → ℂ) × (Fin p → ℂ) ↦ ∑ i : Fin n, ‖r.1 i‖ ^ 2)
        (μerr.prod μy) := by
    have hcoord : ∀ i : Fin n,
        Integrable (fun r : (Fin n → ℂ) × (Fin p → ℂ) ↦ ‖r.1 i‖ ^ 2) (μerr.prod μy) :=
      fun i ↦ (hmem_prod i).integrable_norm_rpow (by norm_num) (by norm_num) |>.congr
        (ae_of_all _ fun r ↦ by simp)
    simpa only [Finset.sum_apply] using integrable_finsetSum Finset.univ fun i _ ↦ hcoord i
  rw [integral_prod _ hint_prod]
  simp only [integral_const, Measure.real_def, μy, measure_univ, ENNReal.toReal_one, one_smul]
  rw [integral_finsetSum _ fun i _ ↦ hint_err i]
  rw [mmseDistortion_def, Matrix.trace, Complex.re_sum]
  simp only [Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hval : ∫ z : Fin n → ℂ, ‖z i‖ ^ 2 ∂μerr =
      ((SigmaH - mmseCovariance SigmaH Xtr) i i).re := by
    simpa only [Pi.zero_apply, sub_zero] using
      TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
        (0 : Fin n → ℂ) (posSemidef_sub_mmseCovariance hSigma Xtr) i
  exact hval

/-- **Orthogonality principle / Pythagorean MSE decomposition**: for any measurable estimator `f`
with square-integrable coordinates under the pilot observation law, the MSE decomposes into
`mmseDistortion SigmaH Xtr` plus the expected squared norm of `mmseEstimate - f`. -/
theorem mse_eq_mmseDistortion_add {n p : ℕ} (μ : Fin n → ℂ) {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH.PosSemidef) (Xtr : Matrix (Fin n) (Fin p) ℂ)
    {f : (Fin p → ℂ) → (Fin n → ℂ)} (hf : Measurable f)
    (hf_memLp : ∀ i : Fin n,
      MemLp (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦ f (Xtrᴴ *ᵥ q.1 + q.2) i) 2
        ((TauCeti.Probability.properComplexGaussianMeasure μ SigmaH).prod
          (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin p → ℂ) 1))) :
    ∫ q : (Fin n → ℂ) × (Fin p → ℂ),
        ∑ i : Fin n, ‖q.1 i - f (Xtrᴴ *ᵥ q.1 + q.2) i‖ ^ 2
        ∂((TauCeti.Probability.properComplexGaussianMeasure μ SigmaH).prod
          (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin p → ℂ) 1)) =
      mmseDistortion SigmaH Xtr +
        ∫ q : (Fin n → ℂ) × (Fin p → ℂ),
          ∑ i : Fin n,
            ‖mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ q.1 + q.2) i - f (Xtrᴴ *ᵥ q.1 + q.2) i‖ ^ 2
          ∂((TauCeti.Probability.properComplexGaussianMeasure μ SigmaH).prod
            (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin p → ℂ) 1)) := by
  let P := (TauCeti.Probability.properComplexGaussianMeasure μ SigmaH).prod
    (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin p → ℂ) 1)
  let μerr :=
    TauCeti.Probability.properComplexGaussianMeasure (0 : Fin n → ℂ)
      (SigmaH - mmseCovariance SigmaH Xtr)
  let μy :=
    TauCeti.Probability.properComplexGaussianMeasure (Xtrᴴ *ᵥ μ) (Xtrᴴ * SigmaH * Xtr + 1)
  let Φ : (Fin n → ℂ) × (Fin p → ℂ) → (Fin n → ℂ) × (Fin p → ℂ) :=
    fun q ↦ (q.1 - mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ q.1 + q.2), Xtrᴴ *ᵥ q.1 + q.2)
  have hΦ_meas : Measurable Φ :=
    (measurable_fst.sub ((measurable_mmseEstimate μ SigmaH Xtr).comp
      ((measurable_mulVec Xtrᴴ).comp measurable_fst |>.add measurable_snd))).prodMk
      ((measurable_mulVec Xtrᴴ).comp measurable_fst |>.add measurable_snd)
  have hP_map : P.map Φ = μerr.prod μy :=
    map_err_obs_properComplexGaussianMeasure μ hSigma Xtr
  let err : Fin n → (Fin n → ℂ) × (Fin p → ℂ) → ℂ :=
    fun i q ↦ q.1 i - mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ q.1 + q.2) i
  let diff : Fin n → (Fin n → ℂ) × (Fin p → ℂ) → ℂ :=
    fun i q ↦ mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ q.1 + q.2) i - f (Xtrᴴ *ᵥ q.1 + q.2) i
  have herr_memLp : ∀ i, MemLp (err i) 2 P := by
    intro i
    have hfst : MemLp (fun r : (Fin n → ℂ) × (Fin p → ℂ) ↦ r.1 i) 2 (P.map Φ) := by
      rw [hP_map]
      exact (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure
        (0 : Fin n → ℂ) (SigmaH - mmseCovariance SigmaH Xtr) i 2 (by simp)).comp_measurePreserving
        MeasureTheory.measurePreserving_fst
    exact (memLp_map_measure_iff hfst.aestronglyMeasurable hΦ_meas.aemeasurable).mp hfst
  have hdiff_memLp : ∀ i, MemLp (diff i) 2 P := by
    intro i
    have hq1 : MemLp (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦ q.1 i) 2 P :=
      (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure
        μ SigmaH i 2 (by simp)).comp_measurePreserving MeasureTheory.measurePreserving_fst
    have hmmse : MemLp (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦
        mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ q.1 + q.2) i) 2 P := by
      have heq :
          (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦
            mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ q.1 + q.2) i) =
          fun q ↦ q.1 i - err i q := by
        funext q
        simp [err]
      rw [heq]
      exact hq1.sub (herr_memLp i)
    exact hmmse.sub (hf_memLp i)
  have hint_err : ∀ i, Integrable (fun q ↦ ‖err i q‖ ^ 2) P :=
    fun i ↦ (herr_memLp i).integrable_norm_rpow (by norm_num) (by norm_num) |>.congr
      (ae_of_all _ fun q ↦ by simp)
  have hint_diff : ∀ i, Integrable (fun q ↦ ‖diff i q‖ ^ 2) P :=
    fun i ↦ (hdiff_memLp i).integrable_norm_rpow (by norm_num) (by norm_num) |>.congr
      (ae_of_all _ fun q ↦ by simp)
  have hint_cross : ∀ i, Integrable (fun q ↦ 2 * (err i q * star (diff i q)).re) P := by
    intro i
    have hmul : Integrable (fun q ↦ err i q * star (diff i q)) P :=
      (herr_memLp i).integrable_mul (hdiff_memLp i).star
    exact (Complex.reCLM.integrable_comp hmul).const_mul 2
  have hcross_zero : ∀ i, ∫ q, 2 * (err i q * star (diff i q)).re ∂P = 0 := by
    intro i
    rw [integral_const_mul]
    suffices h : ∫ q, (err i q * star (diff i q)).re ∂P = 0 by rw [h, mul_zero]
    let g : (Fin p → ℂ) → (Fin n → ℂ) := fun y ↦ mmseEstimate μ SigmaH Xtr y - f y
    let F : (Fin n → ℂ) × (Fin p → ℂ) → ℝ := fun r ↦ (r.1 i * star (g r.2 i)).re
    have hF_meas : Measurable F := by
      have hg : Measurable g := (measurable_mmseEstimate μ SigmaH Xtr).sub hf
      exact Complex.continuous_re.measurable.comp
        ((measurable_pi_apply i |>.comp measurable_fst).mul
          (continuous_star.measurable.comp ((measurable_pi_apply i).comp (hg.comp measurable_snd))))
    have hF_comp : F ∘ Φ = fun q ↦ (err i q * star (diff i q)).re := by
      funext q
      simp [F, Φ, err, diff, g]
    have hF_int : Integrable F (μerr.prod μy) := by
      rw [← hP_map]
      refine (integrable_map_measure hF_meas.aestronglyMeasurable hΦ_meas.aemeasurable).mpr ?_
      rw [hF_comp]
      exact Complex.reCLM.integrable_comp ((herr_memLp i).integrable_mul (hdiff_memLp i).star)
    have hF_aestr : AEStronglyMeasurable F (P.map Φ) := by
      rw [hP_map]
      exact hF_meas.aestronglyMeasurable
    calc
      ∫ q, (err i q * star (diff i q)).re ∂P
          = ∫ q, F (Φ q) ∂P := rfl
      _ = ∫ r, F r ∂(P.map Φ) := (integral_map hΦ_meas.aemeasurable hF_aestr).symm
      _ = ∫ r, F r ∂(μerr.prod μy) := by rw [hP_map]
      _ = ∫ y, (∫ e, F (e, y) ∂μerr) ∂μy := integral_prod_symm _ hF_int
      _ = 0 := by
            refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
            let L : (Fin n → ℂ) →L[ℝ] ℝ :=
              { toFun := fun e ↦ (e i * star (g y i)).re
                map_add' := fun e₁ e₂ ↦ by simp [add_mul]
                map_smul' := fun r e ↦ by simp [Complex.real_smul, mul_assoc]
                cont := by fun_prop }
            change ∫ e, L e ∂μerr = 0
            rw [L.integral_comp_id_comm IsGaussian.integrable_id,
              TauCeti.Probability.integral_id_properComplexGaussianMeasure]
            simp [L]
  have hpoint : ∀ q : (Fin n → ℂ) × (Fin p → ℂ),
      (∑ i : Fin n, ‖q.1 i - f (Xtrᴴ *ᵥ q.1 + q.2) i‖ ^ 2) =
        ((∑ i : Fin n, ‖err i q‖ ^ 2) + (∑ i : Fin n, ‖diff i q‖ ^ 2)) +
          ∑ i : Fin n, 2 * (err i q * star (diff i q)).re := by
    intro q
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsplit : q.1 i - f (Xtrᴴ *ᵥ q.1 + q.2) i = err i q + diff i q := by
      simp [err, diff]
    rw [hsplit, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.star_def]
  have hInt₁ : Integrable (fun q ↦ ∑ i : Fin n, ‖err i q‖ ^ 2) P := by
    simpa only [Finset.sum_apply] using integrable_finsetSum Finset.univ fun i _ ↦ hint_err i
  have hInt₂ : Integrable (fun q ↦ ∑ i : Fin n, ‖diff i q‖ ^ 2) P := by
    simpa only [Finset.sum_apply] using integrable_finsetSum Finset.univ fun i _ ↦ hint_diff i
  have hInt₁₂ : Integrable
      (fun q ↦ (∑ i : Fin n, ‖err i q‖ ^ 2) + (∑ i : Fin n, ‖diff i q‖ ^ 2)) P :=
    hInt₁.add hInt₂
  have hInt₃ : Integrable (fun q ↦ ∑ i : Fin n, 2 * (err i q * star (diff i q)).re) P := by
    simpa only [Finset.sum_apply] using integrable_finsetSum Finset.univ fun i _ ↦ hint_cross i
  have hcross_sum :
      ∫ q, ∑ i : Fin n, 2 * (err i q * star (diff i q)).re ∂P = 0 := by
    rw [integral_finsetSum _ fun i _ ↦ hint_cross i]
    simp_rw [hcross_zero, Finset.sum_const_zero]
  change ∫ q, ∑ i : Fin n, ‖q.1 i - f (Xtrᴴ *ᵥ q.1 + q.2) i‖ ^ 2 ∂P = _
  simp_rw [hpoint]
  rw [integral_add hInt₁₂ hInt₃, integral_add hInt₁ hInt₂, hcross_sum, add_zero]
  rw [← mmseDistortion_eq_mse μ hSigma Xtr]

/-- Optimality of the linear MMSE estimator among all square-integrable measurable estimators. -/
theorem mmseDistortion_le_mse {n p : ℕ} (μ : Fin n → ℂ) {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH.PosSemidef) (Xtr : Matrix (Fin n) (Fin p) ℂ)
    {f : (Fin p → ℂ) → (Fin n → ℂ)} (hf : Measurable f)
    (hf_memLp : ∀ i : Fin n,
      MemLp (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦ f (Xtrᴴ *ᵥ q.1 + q.2) i) 2
        ((TauCeti.Probability.properComplexGaussianMeasure μ SigmaH).prod
          (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin p → ℂ) 1))) :
    mmseDistortion SigmaH Xtr ≤
      ∫ q : (Fin n → ℂ) × (Fin p → ℂ),
        ∑ i : Fin n, ‖q.1 i - f (Xtrᴴ *ᵥ q.1 + q.2) i‖ ^ 2
        ∂((TauCeti.Probability.properComplexGaussianMeasure μ SigmaH).prod
          (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin p → ℂ) 1)) := by
  rw [mse_eq_mmseDistortion_add μ hSigma Xtr hf hf_memLp, le_add_iff_nonneg_right]
  exact integral_nonneg fun q ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _

/-! ### 5. High-SNR big-Theta scaling and quality scaling exponent (QSE) -/

/-- Two-sided asymptotic scaling `f(x) = Θ(g(x))` as `x → ∞`: there exist `c₁, c₂, x₀ > 0`
such that `c₁ * g x ≤ f x ≤ c₂ * g x` for all `x ≥ x₀`. -/
@[expose]
def HasAsympScaling (f g : ℝ → ℝ) : Prop :=
  ∃ c₁ c₂ x₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < x₀ ∧ ∀ x ≥ x₀, c₁ * g x ≤ f x ∧ f x ≤ c₂ * g x

/-- Definitional expansion of `HasAsympScaling`. -/
theorem hasAsympScaling_def (f g : ℝ → ℝ) :
    HasAsympScaling f g ↔
      ∃ c₁ c₂ x₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < x₀ ∧ ∀ x ≥ x₀, c₁ * g x ≤ f x ∧ f x ≤ c₂ * g x :=
  Iff.rfl

/-- Quality scaling exponent (QSE) `α` of a distortion curve `d(snr)`:
`-Real.log (d snr) / Real.log snr → α` as `snr → ∞`. -/
@[expose]
def HasQualityScalingExponent (d : ℝ → ℝ) (α : ℝ) : Prop :=
  Filter.Tendsto (fun snr ↦ -Real.log (d snr) / Real.log snr) Filter.atTop (nhds α)

/-- Definitional expansion of `HasQualityScalingExponent`. -/
theorem hasQualityScalingExponent_def (d : ℝ → ℝ) (α : ℝ) :
    HasQualityScalingExponent d α ↔
      Filter.Tendsto (fun snr ↦ -Real.log (d snr) / Real.log snr) Filter.atTop (nhds α) :=
  Iff.rfl

/-- If `d(snr) = Θ(snr ^ (-α))` as `snr → ∞`, then `d` has quality scaling exponent `α`. -/
theorem hasQualityScalingExponent_of_hasAsympScaling {d : ℝ → ℝ} {α : ℝ}
    (hd : HasAsympScaling d (fun snr ↦ snr ^ (-α))) :
    HasQualityScalingExponent d α := by
  obtain ⟨c₁, c₂, x₀, hc₁, hc₂, hx₀, hbound⟩ := hd
  rw [hasQualityScalingExponent_def]
  have hlower : Filter.Tendsto (fun snr : ℝ ↦ α - Real.log c₂ / Real.log snr)
      Filter.atTop (nhds α) := by
    have hdiv : Filter.Tendsto (fun snr : ℝ ↦ Real.log c₂ / Real.log snr) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    simpa using tendsto_const_nhds.sub hdiv
  have hupper : Filter.Tendsto (fun snr : ℝ ↦ α - Real.log c₁ / Real.log snr)
      Filter.atTop (nhds α) := by
    have hdiv : Filter.Tendsto (fun snr : ℝ ↦ Real.log c₁ / Real.log snr) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    simpa using tendsto_const_nhds.sub hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (max x₀ 2)] with snr hsnr
    have hsnr_x₀ : snr ≥ x₀ := le_trans (le_max_left x₀ 2) hsnr
    have hsnr_two : snr ≥ 2 := le_trans (le_max_right x₀ 2) hsnr
    have hsnr_pos : 0 < snr := by linarith
    have hlog_pos : 0 < Real.log snr := Real.log_pos (by linarith)
    have hrpow_pos : 0 < snr ^ (-α) := Real.rpow_pos_of_pos hsnr_pos (-α)
    have hd_pos : 0 < d snr := lt_of_lt_of_le (mul_pos hc₁ hrpow_pos) (hbound snr hsnr_x₀).1
    have hlog_le : Real.log (d snr) ≤ Real.log (c₂ * snr ^ (-α)) :=
      Real.log_le_log hd_pos (hbound snr hsnr_x₀).2
    rw [Real.log_mul hc₂.ne' hrpow_pos.ne', Real.log_rpow hsnr_pos (-α)] at hlog_le
    calc
      α - Real.log c₂ / Real.log snr
          = (α * Real.log snr - Real.log c₂) / Real.log snr := by
              rw [sub_div, mul_div_cancel_right₀ _ hlog_pos.ne']
      _ ≤ -Real.log (d snr) / Real.log snr :=
          div_le_div_of_nonneg_right (by linarith) hlog_pos.le
  · filter_upwards [Filter.eventually_ge_atTop (max x₀ 2)] with snr hsnr
    have hsnr_x₀ : snr ≥ x₀ := le_trans (le_max_left x₀ 2) hsnr
    have hsnr_two : snr ≥ 2 := le_trans (le_max_right x₀ 2) hsnr
    have hsnr_pos : 0 < snr := by linarith
    have hlog_pos : 0 < Real.log snr := Real.log_pos (by linarith)
    have hrpow_pos : 0 < snr ^ (-α) := Real.rpow_pos_of_pos hsnr_pos (-α)
    have hlog_le : Real.log (c₁ * snr ^ (-α)) ≤ Real.log (d snr) :=
      Real.log_le_log (mul_pos hc₁ hrpow_pos) (hbound snr hsnr_x₀).1
    rw [Real.log_mul hc₁.ne' hrpow_pos.ne', Real.log_rpow hsnr_pos (-α)] at hlog_le
    calc
      -Real.log (d snr) / Real.log snr
          ≤ (α * Real.log snr - Real.log c₁) / Real.log snr :=
              div_le_div_of_nonneg_right (by linarith) hlog_pos.le
      _ = α - Real.log c₁ / Real.log snr := by
              rw [sub_div, mul_div_cancel_right₀ _ hlog_pos.ne']

/-- Reflexivity of `HasAsympScaling`. -/
theorem HasAsympScaling.refl (f : ℝ → ℝ) : HasAsympScaling f f :=
  ⟨1, 1, 1, one_pos, one_pos, one_pos, fun x _ ↦ ⟨by simp, by simp⟩⟩

/-- Symmetry of `HasAsympScaling`. -/
theorem HasAsympScaling.symm {f g : ℝ → ℝ} (h : HasAsympScaling f g) : HasAsympScaling g f := by
  obtain ⟨c₁, c₂, x₀, hc₁, hc₂, hx₀, hbound⟩ := h
  refine ⟨c₂⁻¹, c₁⁻¹, x₀, inv_pos.mpr hc₂, inv_pos.mpr hc₁, hx₀, fun x hx ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hbound x hx
  exact ⟨(inv_mul_le_iff₀ hc₂).mpr h2, (le_inv_mul_iff₀ hc₁).mpr h1⟩

/-- Transitivity of `HasAsympScaling`. -/
theorem HasAsympScaling.trans {f g h : ℝ → ℝ}
    (hfg : HasAsympScaling f g) (hgh : HasAsympScaling g h) : HasAsympScaling f h := by
  obtain ⟨c₁, c₂, x₁, hc₁, hc₂, hx₁, hb₁⟩ := hfg
  obtain ⟨d₁, d₂, x₂, hd₁, hd₂, hx₂, hb₂⟩ := hgh
  refine ⟨c₁ * d₁, c₂ * d₂, max x₁ x₂, mul_pos hc₁ hd₁, mul_pos hc₂ hd₂,
    lt_of_lt_of_le hx₁ (le_max_left x₁ x₂), fun x hx ↦ ?_⟩
  obtain ⟨f1, f2⟩ := hb₁ x (le_trans (le_max_left x₁ x₂) hx)
  obtain ⟨g1, g2⟩ := hb₂ x (le_trans (le_max_right x₁ x₂) hx)
  exact ⟨by rw [mul_assoc]; exact le_trans (mul_le_mul_of_nonneg_left g1 hc₁.le) f1,
    by rw [mul_assoc]; exact le_trans f2 (mul_le_mul_of_nonneg_left g2 hc₂.le)⟩

/-- Positive constant scaling on the left preserves `HasAsympScaling`. -/
theorem HasAsympScaling.const_mul {f g : ℝ → ℝ} (h : HasAsympScaling f g) {c : ℝ} (hc : 0 < c) :
    HasAsympScaling (fun x ↦ c * f x) g := by
  obtain ⟨c₁, c₂, x₀, hc₁, hc₂, hx₀, hbound⟩ := h
  refine ⟨c * c₁, c * c₂, x₀, mul_pos hc hc₁, mul_pos hc hc₂, hx₀, fun x hx ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hbound x hx
  exact ⟨by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hc.le,
    by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hc.le⟩

/-- Addition of two asymptotically scaled nonnegative functions scales as the sum of their
reference functions. -/
theorem HasAsympScaling.add_of_nonneg {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (h₁ : HasAsympScaling f₁ g₁) (h₂ : HasAsympScaling f₂ g₂)
    (hg₁ : ∀ᶠ x in Filter.atTop, 0 ≤ g₁ x) (hg₂ : ∀ᶠ x in Filter.atTop, 0 ≤ g₂ x) :
    HasAsympScaling (fun x ↦ f₁ x + f₂ x) (fun x ↦ g₁ x + g₂ x) := by
  obtain ⟨c₁, c₂, x₁, hc₁, hc₂, hx₁, hb₁⟩ := h₁
  obtain ⟨d₁, d₂, x₂, hd₁, hd₂, hx₂, hb₂⟩ := h₂
  obtain ⟨y₁, hy₁⟩ := Filter.eventually_atTop.mp hg₁
  obtain ⟨y₂, hy₂⟩ := Filter.eventually_atTop.mp hg₂
  let x₀ := max (max x₁ x₂) (max y₁ y₂)
  refine ⟨min c₁ d₁, max c₂ d₂, x₀, lt_min hc₁ hd₁, lt_max_of_lt_left hc₂,
    lt_of_lt_of_le hx₁ (le_trans (le_max_left x₁ x₂) (le_max_left _ _)), fun x hx ↦ ?_⟩
  have hx₁' : x ≥ x₁ := le_trans (le_trans (le_max_left x₁ x₂) (le_max_left _ _)) hx
  have hx₂' : x ≥ x₂ := le_trans (le_trans (le_max_right x₁ x₂) (le_max_left _ _)) hx
  have hy₁' : 0 ≤ g₁ x := hy₁ x (le_trans (le_trans (le_max_left y₁ y₂) (le_max_right _ _)) hx)
  have hy₂' : 0 ≤ g₂ x := hy₂ x (le_trans (le_trans (le_max_right y₁ y₂) (le_max_right _ _)) hx)
  obtain ⟨f1L, f1U⟩ := hb₁ x hx₁'
  obtain ⟨f2L, f2U⟩ := hb₂ x hx₂'
  constructor
  · rw [mul_add]
    exact add_le_add
      (le_trans (mul_le_mul_of_nonneg_right (min_le_left c₁ d₁) hy₁') f1L)
      (le_trans (mul_le_mul_of_nonneg_right (min_le_right c₁ d₁) hy₂') f2L)
  · rw [mul_add]
    exact add_le_add
      (le_trans f1U (mul_le_mul_of_nonneg_right (le_max_left c₂ d₂) hy₁'))
      (le_trans f2U (mul_le_mul_of_nonneg_right (le_max_right c₂ d₂) hy₂'))

/-- Sum of two negative powers `x ^ (-a) + x ^ (-b)` scales as `x ^ (-min a b)` as `x → ∞`. -/
theorem hasAsympScaling_add_rpow_neg (a b : ℝ) :
    HasAsympScaling (fun x : ℝ ↦ x ^ (-a) + x ^ (-b)) (fun x : ℝ ↦ x ^ (-min a b)) := by
  refine ⟨1, 2, 1, one_pos, by norm_num, one_pos, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have ha_nonneg : 0 ≤ x ^ (-a) := Real.rpow_nonneg hx_pos.le (-a)
  have hb_nonneg : 0 ≤ x ^ (-b) := Real.rpow_nonneg hx_pos.le (-b)
  constructor
  · rw [one_mul]
    rcases min_cases a b with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin]
      exact le_add_of_nonneg_right hb_nonneg
    · rw [hmin]
      exact le_add_of_nonneg_left ha_nonneg
  · have hle1 : x ^ (-a) ≤ x ^ (-min a b) :=
      Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg (min_le_left a b))
    have hle2 : x ^ (-b) ≤ x ^ (-min a b) :=
      Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg (min_le_right a b))
    linarith

/-- Sum of two functions scaling as `x ^ (-a)` and `x ^ (-b)` scales as `x ^ (-min a b)`. -/
theorem HasAsympScaling.min_rpow_neg {f₁ f₂ : ℝ → ℝ} {a b : ℝ}
    (h₁ : HasAsympScaling f₁ (fun x ↦ x ^ (-a)))
    (h₂ : HasAsympScaling f₂ (fun x ↦ x ^ (-b))) :
    HasAsympScaling (fun x ↦ f₁ x + f₂ x) (fun x ↦ x ^ (-min a b)) :=
  (h₁.add_of_nonneg h₂
    ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun _ hx ↦ Real.rpow_nonneg hx (-a))
    ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun _ hx ↦ Real.rpow_nonneg hx (-b))).trans
    (hasAsympScaling_add_rpow_neg a b)

/-- Congruence of `HasAsympScaling` under eventual equality of functions near `atTop`. -/
theorem HasAsympScaling.congr_eventually {f₁ f₂ g : ℝ → ℝ}
    (hfg : HasAsympScaling f₁ g) (heq : ∀ᶠ x in Filter.atTop, f₁ x = f₂ x) :
    HasAsympScaling f₂ g := by
  obtain ⟨c₁, c₂, x₀, hc₁, hc₂, hx₀, hbound⟩ := hfg
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp heq
  refine ⟨c₁, c₂, max x₀ x₁, hc₁, hc₂, lt_of_lt_of_le hx₀ (le_max_left x₀ x₁), fun x hx ↦ ?_⟩
  rw [← hx₁ x (le_trans (le_max_right x₀ x₁) hx)]
  exact hbound x (le_trans (le_max_left x₀ x₁) hx)

/-- Shifted linear scaling `(1 + c * x) ^ (-a)` scales as `x ^ (-a)` for any `c > 0` and
`a : ℝ`. -/
theorem hasAsympScaling_one_add_mul_rpow {c : ℝ} (hc : 0 < c) (a : ℝ) :
    HasAsympScaling (fun x : ℝ ↦ (1 + c * x) ^ (-a)) (fun x : ℝ ↦ x ^ (-a)) := by
  by_cases ha : 0 ≤ a
  · refine ⟨(c + 1) ^ (-a), c ^ (-a), 1, Real.rpow_pos_of_pos (by linarith) (-a),
      Real.rpow_pos_of_pos hc (-a), one_pos, fun x hx ↦ ?_⟩
    have hx_pos : 0 < x := by linarith
    have hcx_pos : 0 < c * x := mul_pos hc hx_pos
    have hle1 : c * x ≤ 1 + c * x := by linarith
    have hle2 : 1 + c * x ≤ (c + 1) * x := by nlinarith
    have hneg : -a ≤ 0 := neg_nonpos.mpr ha
    constructor
    · calc
        (c + 1) ^ (-a) * x ^ (-a) = ((c + 1) * x) ^ (-a) :=
          (Real.mul_rpow (by linarith) hx_pos.le).symm
        _ ≤ (1 + c * x) ^ (-a) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hle2 hneg
    · calc
        (1 + c * x) ^ (-a) ≤ (c * x) ^ (-a) :=
          Real.rpow_le_rpow_of_nonpos hcx_pos hle1 hneg
        _ = c ^ (-a) * x ^ (-a) := Real.mul_rpow hc.le hx_pos.le
  · push Not at ha
    refine ⟨c ^ (-a), (c + 1) ^ (-a), 1, Real.rpow_pos_of_pos hc (-a),
      Real.rpow_pos_of_pos (by linarith) (-a), one_pos, fun x hx ↦ ?_⟩
    have hx_pos : 0 < x := by linarith
    have hcx_pos : 0 < c * x := mul_pos hc hx_pos
    have hle1 : c * x ≤ 1 + c * x := by linarith
    have hle2 : 1 + c * x ≤ (c + 1) * x := by nlinarith
    have hpos : 0 ≤ -a := neg_nonneg.mpr ha.le
    constructor
    · calc
        c ^ (-a) * x ^ (-a) = (c * x) ^ (-a) :=
          (Real.mul_rpow hc.le hx_pos.le).symm
        _ ≤ (1 + c * x) ^ (-a) :=
          Real.rpow_le_rpow hcx_pos.le hle1 hpos
    · calc
        (1 + c * x) ^ (-a) ≤ ((c + 1) * x) ^ (-a) :=
          Real.rpow_le_rpow (by linarith) hle2 hpos
        _ = (c + 1) ^ (-a) * x ^ (-a) := Real.mul_rpow (by linarith) hx_pos.le

end Papers.arxiv_2207_10591

end
