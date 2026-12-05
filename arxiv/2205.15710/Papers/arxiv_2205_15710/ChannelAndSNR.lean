module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Zaid Abdullah,
   Pandelis Kourtessis, Steven Kisseleff, and Ioannis Krikidis, "Coverage Probability of STAR-RIS
   assisted Massive MIMO systems with Correlation and Phase Errors", arXiv:2205.15710 (v1),
   https://arxiv.org/abs/2205.15710v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2205_15710.Defs
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.MixedMoments
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Cascaded Channel Moments, UatF Downlink SNR, and Proposition 1

This module formalizes the second-order statistical characterization of the cascaded BS--RIS--UE
channel under i.i.d. phase-shift errors and correlated Rayleigh fading (Section II.B), the
Use-and-then-Forget (UatF) achievable downlink SNR with Maximum Ratio Transmission (MRT) precoding
(Section III.A, Eq. (7)), and the closed-form SNR expression of Proposition 1 (Eq. (8) and
Appendix A) from Anastasios Papazafeiropoulos, Zaid Abdullah, Pandelis Kourtessis, Steven
Kisseleff, and Ioannis Krikidis, *"Coverage Probability of STAR-RIS assisted Massive MIMO systems
with Correlation and Phase Errors"* (`arXiv:2205.15710v1`):

1. **Phase-error matrix expectations**: `Papers.arxiv_2205_15710.phaseErrorProductMeasure`,
   `Papers.arxiv_2205_15710.integral_phaseErrorMatrix_apply`, and
   `Papers.arxiv_2205_15710.integral_phaseErrorMatrix_conj_mul_apply`, proving that
   `𝔼[Φ̃_k R Φ̃_kᴴ] = m² R + (1 - m²) I_N = effectiveCorrelation R m` whenever `R`
   has unit diagonal (`∀ i, R i i = 1`) and `Φ̃_k` has i.i.d. symmetric phase-error entries with
   characteristic function `m`.
2. **Cascaded channel mean and covariance**: `Papers.arxiv_2205_15710.cascadedChannelVec`,
   `Papers.arxiv_2205_15710.cascadedJointMeasure`,
   `Papers.arxiv_2205_15710.integral_cascadedChannelVec_apply`, and
   `Papers.arxiv_2205_15710.covariance_cascadedChannelVec`, proving `𝔼[h̄_k] = 0` and
   `𝔼[h̄_k h̄_kᴴ] = β_k G Φ_k R̃_RIS Φ_kᴴ Gᴴ = cascadedCovariance β_k G Φ_k R m`.
3. **UatF SNR, MRT precoding, and Proposition 1**: `Papers.arxiv_2205_15710.cvecInner`,
   `Papers.arxiv_2205_15710.uatfSNR`,
   `Papers.arxiv_2205_15710.mrtPrecoder`, `Papers.arxiv_2205_15710.closedFormSNR`,
   `Papers.arxiv_2205_15710.mrt_signal_expectation`,
   `Papers.arxiv_2205_15710.mrt_total_power_expectation`, and
   `Papers.arxiv_2205_15710.proposition1_snr`, establishing
   `γ_k = tr²(R̄_k) / (tr(R̄_k²) + σ₀ tr(R̄_k))` via proper complex Gaussian fourth moments.

## Main declarations

* `Papers.arxiv_2205_15710.phaseErrorProductMeasure`,
  `Papers.arxiv_2205_15710.integral_phaseErrorMatrix_conj_mul_apply`
* `Papers.arxiv_2205_15710.cascadedChannelVec`, `Papers.arxiv_2205_15710.cascadedJointMeasure`,
  `Papers.arxiv_2205_15710.integral_cascadedChannelVec_apply`,
  `Papers.arxiv_2205_15710.covariance_cascadedChannelVec`
* `Papers.arxiv_2205_15710.cvecInner`, `Papers.arxiv_2205_15710.uatfSNR`,
  `Papers.arxiv_2205_15710.mrtPrecoder`, `Papers.arxiv_2205_15710.closedFormSNR`
* `Papers.arxiv_2205_15710.mrt_signal_expectation`,
  `Papers.arxiv_2205_15710.mrt_total_power_expectation`
* `Papers.arxiv_2205_15710.proposition1_snr`,
  `Papers.arxiv_2205_15710.closedFormSNR_eq_of_effectiveCorrelation_one`

## Source correspondence

* Section II.B (line 144, `R̃_RIS` and `R̄_k` covariance):
  `integral_phaseErrorMatrix_conj_mul_apply`, `covariance_cascadedChannelVec`.
* Section III.A (Eq. (7), MRT precoder, Proposition 1 Eq. (8)): `uatfSNR`, `mrtPrecoder`,
  `closedFormSNR`, `proposition1_snr`.
* Appendix A (Eqs. (18)–(20)): `mrt_signal_expectation`, `mrt_total_power_expectation`.

## Formalization Notes

* Line 144 states that `h̄_k = G Φ_k Φ̃_k h_k` is itself complex Gaussian `CN(0, R̄_k)` and writes
  `𝔼[Φ_k R_RIS Φ_kᴴ]` without tildes or unit-diagonal normalization; `covariance_cascadedChannelVec`
  establishes the exact second-order covariance under unit-diagonal `R` (see `ErrataWitnesses.lean`,
  `MainResults.lean`, and `README.md` (`## Formalization Notes`) for non-Gaussianity of `h̄_k`
  when `|m| < 1` and `R` is non-diagonal).
* Appendix A, Eq. (18) omits the square root on `𝔼[‖h̄_k‖²]` in the intermediate step;
  `mrt_signal_expectation` proves the exact identity `|𝔼[h̄_kᴴ f_k]|² = tr(R̄_k)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexOrder ENNReal Matrix MatrixOrder NNReal

namespace Papers.arxiv_2205_15710

/-! ### Section 1: i.i.d. Phase-Shift Error Expectations -/

/-- Product probability measure of `N` i.i.d. phase-shift errors `φ̃_n ~ ν`. -/
def phaseErrorProductMeasure (N : ℕ) (ν : Measure ℝ) : Measure (Fin N → ℝ) :=
  Measure.pi (fun _ : Fin N ↦ ν)

lemma phaseErrorProductMeasure_def (N : ℕ) (ν : Measure ℝ) :
    phaseErrorProductMeasure N ν = Measure.pi (fun _ : Fin N ↦ ν) := rfl

/-- Product of i.i.d. phase-error probability laws is a probability measure. -/
instance instIsProbabilityMeasurePhaseErrorProductMeasure (N : ℕ) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (phaseErrorProductMeasure N ν) := by
  rw [phaseErrorProductMeasure_def]
  infer_instance

private lemma integral_phaseError_exp {N : ℕ} {ν : Measure ℝ}
    (hν : IsSymmetricPhaseErrorLaw ν) (i : Fin N) :
    (∫ φ_err : Fin N → ℝ, Complex.exp (Complex.I * (φ_err i : ℂ))
      ∂phaseErrorProductMeasure N ν) = (phaseErrorCF ν : ℂ) := by
  have : IsProbabilityMeasure ν := hν.1
  have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ ν) i
  have hmap : (phaseErrorProductMeasure N ν).map (Function.eval i) = ν := hmp.map_eq
  calc
    (∫ φ_err : Fin N → ℝ, Complex.exp (Complex.I * (φ_err i : ℂ))
        ∂phaseErrorProductMeasure N ν)
      = ∫ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ))
          ∂((phaseErrorProductMeasure N ν).map (Function.eval i)) := by
        rw [integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
    _ = ∫ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) ∂ν := by rw [hmap]
    _ = (phaseErrorCF ν : ℂ) := hν.integral_exp_eq_ofReal_cf

private lemma integral_phaseError_conj_exp {N : ℕ} {ν : Measure ℝ}
    (hν : IsSymmetricPhaseErrorLaw ν) (j : Fin N) :
    (∫ φ_err : Fin N → ℝ, star (Complex.exp (Complex.I * (φ_err j : ℂ)))
      ∂phaseErrorProductMeasure N ν) = (phaseErrorCF ν : ℂ) := by
  have hstar :
      (∫ φ_err : Fin N → ℝ, star (Complex.exp (Complex.I * (φ_err j : ℂ)))
        ∂phaseErrorProductMeasure N ν) =
        star (∫ φ_err : Fin N → ℝ, Complex.exp (Complex.I * (φ_err j : ℂ))
          ∂phaseErrorProductMeasure N ν) := by
    simpa [Complex.star_def] using
      (integral_conj (μ := phaseErrorProductMeasure N ν)
        (f := fun φ_err : Fin N → ℝ ↦ Complex.exp (Complex.I * (φ_err j : ℂ))))
  rw [hstar, integral_phaseError_exp hν j]
  simp

/-- Entry-wise expectation of `Φ̃_k` under i.i.d. symmetric phase errors: `𝔼[Φ̃_k] = m I_N`. -/
theorem integral_phaseErrorMatrix_apply {N : ℕ} {ν : Measure ℝ}
    (hν : IsSymmetricPhaseErrorLaw ν) (i j : Fin N) :
    (∫ φ_err : Fin N → ℝ, phaseErrorMatrix φ_err i j ∂phaseErrorProductMeasure N ν) =
      (((phaseErrorCF ν : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) i j := by
  have : IsProbabilityMeasure ν := hν.1
  by_cases hij : i = j
  · subst hij
    simp only [phaseErrorMatrix_apply, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_one]
    exact integral_phaseError_exp hν i
  · simp [phaseErrorMatrix_apply, hij]

/-- Entry-wise expectation `𝔼[(Φ̃_k R Φ̃_kᴴ)_{i,j}] = (R̃_RIS)_{i,j}` for any matrix `R` with unit
diagonal (`∀ n, R n n = 1`) and i.i.d. symmetric phase errors with characteristic function `m`. -/
theorem integral_phaseErrorMatrix_conj_mul_apply {N : ℕ} {ν : Measure ℝ}
    (hν : IsSymmetricPhaseErrorLaw ν) {R : Matrix (Fin N) (Fin N) ℂ}
    (hdiag : ∀ n : Fin N, R n n = 1) (i j : Fin N) :
    (∫ φ_err : Fin N → ℝ,
        (phaseErrorMatrix φ_err * R * (phaseErrorMatrix φ_err)ᴴ) i j
      ∂phaseErrorProductMeasure N ν) =
      effectiveCorrelation R (phaseErrorCF ν) i j := by
  have : IsProbabilityMeasure ν := hν.1
  have hentry (φ_err : Fin N → ℝ) :
      (phaseErrorMatrix φ_err * R * (phaseErrorMatrix φ_err)ᴴ) i j =
        R i j * (Complex.exp (Complex.I * (φ_err i : ℂ)) *
          star (Complex.exp (Complex.I * (φ_err j : ℂ)))) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, phaseErrorMatrix_apply, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, apply_ite star, star_zero,
      mul_ite, mul_zero]
    ring
  simp_rw [hentry]
  rw [integral_const_mul]
  by_cases hij : i = j
  · subst hij
    have hone (φ_err : Fin N → ℝ) :
        Complex.exp (Complex.I * (φ_err i : ℂ)) *
          star (Complex.exp (Complex.I * (φ_err i : ℂ))) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    simp_rw [hone]
    simp only [integral_const, probReal_univ, one_smul, mul_one, hdiag i,
      effectiveCorrelation_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul]
    push_cast
    ring
  · have hind_all :
        ProbabilityTheory.iIndepFun (fun n (φ_err : Fin N → ℝ) ↦ φ_err n)
          (phaseErrorProductMeasure N ν) :=
      ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
    have hind_ij :
        (fun φ_err : Fin N → ℝ ↦ φ_err i) ⟂ᵢ[phaseErrorProductMeasure N ν]
          (fun φ_err : Fin N → ℝ ↦ φ_err j) :=
      hind_all.indepFun hij
    have hprod :
        (∫ φ_err : Fin N → ℝ,
            Complex.exp (Complex.I * (φ_err i : ℂ)) *
              star (Complex.exp (Complex.I * (φ_err j : ℂ)))
          ∂phaseErrorProductMeasure N ν) =
          (∫ φ_err : Fin N → ℝ, Complex.exp (Complex.I * (φ_err i : ℂ))
            ∂phaseErrorProductMeasure N ν) *
          (∫ φ_err : Fin N → ℝ, star (Complex.exp (Complex.I * (φ_err j : ℂ)))
            ∂phaseErrorProductMeasure N ν) := by
      exact hind_ij.integral_fun_comp_mul_comp
        (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
        (by fun_prop : Continuous fun θ : ℝ ↦
          Complex.exp (Complex.I * (θ : ℂ))).aestronglyMeasurable
        (by fun_prop : Continuous fun θ : ℝ ↦
          star (Complex.exp (Complex.I * (θ : ℂ)))).aestronglyMeasurable
    rw [hprod, integral_phaseError_exp hν i, integral_phaseError_conj_exp hν j]
    simp only [effectiveCorrelation_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      hij, ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
    push_cast
    ring

/-! ### Section 2: Cascaded BS--RIS--UE Channel Mean and Covariance -/

/-- Cascaded BS--RIS--UE channel vector `h̄_k = G Φ_k Φ̃_k h_k` with `h_k = √(β_k) R^{1/2} z_k`
(Section II.B, Eq. (3) & line 144). -/
def cascadedChannelVec {M N : ℕ} (β_k : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    (Φ_k : Matrix (Fin N) (Fin N) ℂ) (R : Matrix (Fin N) (Fin N) ℂ)
    (φ_err : Fin N → ℝ) (z : Fin N → ℂ) : Fin M → ℂ :=
  ((Real.sqrt β_k : ℂ) • (G * Φ_k * phaseErrorMatrix φ_err * CFC.sqrt R)) *ᵥ z

lemma cascadedChannelVec_def {M N : ℕ} (β_k : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    (Φ_k : Matrix (Fin N) (Fin N) ℂ) (R : Matrix (Fin N) (Fin N) ℂ)
    (φ_err : Fin N → ℝ) (z : Fin N → ℂ) :
    cascadedChannelVec β_k G Φ_k R φ_err z =
      ((Real.sqrt β_k : ℂ) • (G * Φ_k * phaseErrorMatrix φ_err * CFC.sqrt R)) *ᵥ z := rfl

/-- Joint probability measure over independent i.i.d. phase errors `φ̃_k ~ ν^{⊗ N}` and
standard circularly symmetric complex Gaussian fast fading `z_k ~ CN(0, I_N)`. -/
def cascadedJointMeasure (N : ℕ) (ν : Measure ℝ) : Measure ((Fin N → ℝ) × (Fin N → ℂ)) :=
  (phaseErrorProductMeasure N ν).prod (TauCeti.Probability.properComplexGaussianMeasure 0 1)

lemma cascadedJointMeasure_def (N : ℕ) (ν : Measure ℝ) :
    cascadedJointMeasure N ν =
      (phaseErrorProductMeasure N ν).prod
        (TauCeti.Probability.properComplexGaussianMeasure 0 1) := rfl

/-- Joint measure of phase errors and complex Gaussian fast fading is a probability measure. -/
instance instIsProbabilityMeasureCascadedJointMeasure (N : ℕ) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (cascadedJointMeasure N ν) := by
  rw [cascadedJointMeasure_def]
  infer_instance

private lemma law_cascadedChannelVec_cond {M N : ℕ} (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ_k : Matrix (Fin N) (Fin N) ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) (φ_err : Fin N → ℝ) :
    (TauCeti.Probability.properComplexGaussianMeasure 0 1).map
        (fun z : Fin N → ℂ ↦ cascadedChannelVec β_k G Φ_k R φ_err z) =
      TauCeti.Probability.properComplexGaussianMeasure 0
        (((Real.sqrt β_k : ℂ) • (G * Φ_k * phaseErrorMatrix φ_err * CFC.sqrt R)) *
          ((Real.sqrt β_k : ℂ) • (G * Φ_k * phaseErrorMatrix φ_err * CFC.sqrt R))ᴴ) := by
  let L := (Real.sqrt β_k : ℂ) • (G * Φ_k * phaseErrorMatrix φ_err * CFC.sqrt R)
  have h1 : (fun z : Fin N → ℂ ↦ cascadedChannelVec β_k G Φ_k R φ_err z) =
      fun z : Fin N → ℂ ↦ L *ᵥ z + 0 := by
    funext z
    simp [cascadedChannelVec, L]
  rw [h1, TauCeti.Probability.map_affine_properComplexGaussianMeasure 0 Matrix.PosSemidef.one L 0]
  simp [L]

private lemma cond_matrix_eq {M N : ℕ} {β_k : ℝ} (hβ : 0 ≤ β_k)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ_k : Matrix (Fin N) (Fin N) ℂ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef) (φ_err : Fin N → ℝ) :
    ((Real.sqrt β_k : ℂ) • (G * Φ_k * phaseErrorMatrix φ_err * CFC.sqrt R)) *
        ((Real.sqrt β_k : ℂ) • (G * Φ_k * phaseErrorMatrix φ_err * CFC.sqrt R))ᴴ =
      (β_k : ℂ) • (G * Φ_k * (phaseErrorMatrix φ_err * R * (phaseErrorMatrix φ_err)ᴴ) *
        Φ_kᴴ * Gᴴ) := by
  have hsqrt_herm : (CFC.sqrt R).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg R)).isHermitian
  have hsqrt_sq : CFC.sqrt R * (CFC.sqrt R)ᴴ = R := by
    rw [hsqrt_herm.eq, CFC.sqrt_mul_sqrt_self R hR.nonneg]
  have hscale : (Real.sqrt β_k : ℂ) * star (Real.sqrt β_k : ℂ) = (β_k : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hβ]
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hscale]
  congr 1
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (CFC.sqrt R), hsqrt_sq]

/-- Under ideal zero phase errors (`φ_err = 0`), the cascaded channel vector `h̄_k` has exact
proper complex Gaussian law `CN(0, β_k G Φ_k R Φ_kᴴ Gᴴ)`. -/
theorem hasLaw_cascadedChannelVec_zero_err {M N : ℕ} {β_k : ℝ} (hβ : 0 ≤ β_k)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ_k : Matrix (Fin N) (Fin N) ℂ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef) :
    (TauCeti.Probability.properComplexGaussianMeasure 0 1).map
        (fun z : Fin N → ℂ ↦ cascadedChannelVec β_k G Φ_k R 0 z) =
      TauCeti.Probability.properComplexGaussianMeasure 0
        (cascadedCovariance β_k G Φ_k R 1) := by
  rw [law_cascadedChannelVec_cond β_k G Φ_k R 0, cond_matrix_eq hβ G Φ_k hR 0]
  have h0 : phaseErrorMatrix (0 : Fin N → ℝ) = 1 := by
    ext i j
    simp [phaseErrorMatrix_apply, Matrix.one_apply]
  rw [h0, cascadedCovariance_def, effectiveCorrelation_of_cf_one]
  simp only [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul]

private lemma norm_cascadedChannelVec_apply_le {M N : ℕ} (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ_k : Matrix (Fin N) (Fin N) ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) (i : Fin M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ_err : Fin N → ℝ) (z : Fin N → ℂ),
      ‖cascadedChannelVec β_k G Φ_k R φ_err z i‖ ≤ C * ∑ n : Fin N, ‖z n‖ := by
  let A := (Real.sqrt β_k : ℂ) • (G * Φ_k)
  let B := CFC.sqrt R
  let C : ℝ := ∑ a : Fin N, ∑ n : Fin N, ‖A i a‖ * ‖B a n‖
  refine ⟨C, Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun n _ ↦
    mul_nonneg (norm_nonneg _) (norm_nonneg _), fun φ_err z ↦ ?_⟩
  have hmat : (Real.sqrt β_k : ℂ) • (G * Φ_k * phaseErrorMatrix φ_err * CFC.sqrt R) =
      A * phaseErrorMatrix φ_err * B := by
    simp only [A, B, Matrix.smul_mul, Matrix.mul_assoc]
  have hexpr : cascadedChannelVec β_k G Φ_k R φ_err z i =
      ∑ a : Fin N, ∑ n : Fin N,
        A i a * Complex.exp (Complex.I * (φ_err a : ℂ)) * B a n * z n := by
    rw [cascadedChannelVec_def, hmat]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, phaseErrorMatrix_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hexpr]
  calc
    ‖∑ a : Fin N, ∑ n : Fin N,
        A i a * Complex.exp (Complex.I * (φ_err a : ℂ)) * B a n * z n‖
      ≤ ∑ a : Fin N, ‖∑ n : Fin N,
          A i a * Complex.exp (Complex.I * (φ_err a : ℂ)) * B a n * z n‖ :=
        norm_sum_le _ _
    _ ≤ ∑ a : Fin N, ∑ n : Fin N,
          ‖A i a * Complex.exp (Complex.I * (φ_err a : ℂ)) * B a n * z n‖ :=
        Finset.sum_le_sum fun a _ ↦ norm_sum_le _ _
    _ = ∑ a : Fin N, ∑ n : Fin N, (‖A i a‖ * ‖B a n‖) * ‖z n‖ := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
        simp only [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
    _ ≤ ∑ a : Fin N, ∑ n : Fin N, (‖A i a‖ * ‖B a n‖) * (∑ m : Fin N, ‖z m‖) := by
        refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun n _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        exact Finset.single_le_sum (fun m _ ↦ norm_nonneg (z m)) (Finset.mem_univ n)
    _ = C * ∑ m : Fin N, ‖z m‖ := by
        simp only [C, Finset.sum_mul]

private lemma continuous_cascadedChannelVec_apply {M N : ℕ} (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ_k : Matrix (Fin N) (Fin N) ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) (i : Fin M) :
    Continuous (fun ω : (Fin N → ℝ) × (Fin N → ℂ) ↦
      cascadedChannelVec β_k G Φ_k R ω.1 ω.2 i) := by
  let A := (Real.sqrt β_k : ℂ) • (G * Φ_k)
  let B := CFC.sqrt R
  have hmat (φ_err : Fin N → ℝ) :
      (Real.sqrt β_k : ℂ) • (G * Φ_k * phaseErrorMatrix φ_err * CFC.sqrt R) =
        A * phaseErrorMatrix φ_err * B := by
    simp only [A, B, Matrix.smul_mul, Matrix.mul_assoc]
  have hexpr (ω : (Fin N → ℝ) × (Fin N → ℂ)) :
      cascadedChannelVec β_k G Φ_k R ω.1 ω.2 i =
        ∑ a : Fin N, ∑ n : Fin N,
          A i a * Complex.exp (Complex.I * (ω.1 a : ℂ)) * B a n * ω.2 n := by
    rw [cascadedChannelVec_def, hmat]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, phaseErrorMatrix_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_mul]
    rw [Finset.sum_comm]
  simp_rw [hexpr]
  fun_prop

private lemma integrable_sum_norm_gaussian {N : ℕ} :
    Integrable (fun z : Fin N → ℂ ↦ ∑ n : Fin N, ‖z n‖)
      (TauCeti.Probability.properComplexGaussianMeasure 0 1) := by
  refine integrable_finsetSum Finset.univ fun n _ ↦ ?_
  exact ((TauCeti.Probability.memLp_apply_properComplexGaussianMeasure
    (0 : Fin N → ℂ) 1 n 1 (by simp)).integrable le_rfl).norm

private lemma integrable_sq_sum_norm_gaussian {N : ℕ} :
    Integrable (fun z : Fin N → ℂ ↦ (∑ n : Fin N, ‖z n‖) ^ 2)
      (TauCeti.Probability.properComplexGaussianMeasure 0 1) := by
  have hdom :
      Integrable (fun z : Fin N → ℂ ↦ (N : ℝ) * ∑ n : Fin N, ‖z n‖ ^ 2)
        (TauCeti.Probability.properComplexGaussianMeasure 0 1) := by
    refine Integrable.const_mul (integrable_finsetSum Finset.univ fun n _ ↦ ?_) (N : ℝ)
    simpa using TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Fin N → ℂ) 1 n
  refine hdom.mono'
    (by fun_prop : Continuous fun z : Fin N → ℂ ↦ (∑ n : Fin N, ‖z n‖) ^ 2).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun n : Fin N ↦ ‖z n‖)

private lemma integrable_cascadedChannelVec_apply {M N : ℕ} (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ_k : Matrix (Fin N) (Fin N) ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) {ν : Measure ℝ} (hν : IsProbabilityMeasure ν)
    (i : Fin M) :
    Integrable (fun ω : (Fin N → ℝ) × (Fin N → ℂ) ↦ cascadedChannelVec β_k G Φ_k R ω.1 ω.2 i)
      (cascadedJointMeasure N ν) := by
  obtain ⟨C, _, hC⟩ := norm_cascadedChannelVec_apply_le β_k G Φ_k R i
  have hdom : Integrable (fun ω : (Fin N → ℝ) × (Fin N → ℂ) ↦ C * ∑ n : Fin N, ‖ω.2 n‖)
      (cascadedJointMeasure N ν) :=
    (integrable_sum_norm_gaussian.const_mul C).comp_snd (phaseErrorProductMeasure N ν)
  refine hdom.mono' (continuous_cascadedChannelVec_apply β_k G Φ_k R i).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ hC ω.1 ω.2)

private lemma integrable_cascadedChannelVec_mul_conj {M N : ℕ} (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ_k : Matrix (Fin N) (Fin N) ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) {ν : Measure ℝ} (hν : IsProbabilityMeasure ν)
    (i j : Fin M) :
    Integrable (fun ω : (Fin N → ℝ) × (Fin N → ℂ) ↦
        cascadedChannelVec β_k G Φ_k R ω.1 ω.2 i *
          star (cascadedChannelVec β_k G Φ_k R ω.1 ω.2 j))
      (cascadedJointMeasure N ν) := by
  obtain ⟨Ci, hCi0, hCi⟩ := norm_cascadedChannelVec_apply_le β_k G Φ_k R i
  obtain ⟨Cj, hCj0, hCj⟩ := norm_cascadedChannelVec_apply_le β_k G Φ_k R j
  have hdom :
      Integrable (fun ω : (Fin N → ℝ) × (Fin N → ℂ) ↦ (Ci * Cj) * (∑ n : Fin N, ‖ω.2 n‖) ^ 2)
        (cascadedJointMeasure N ν) :=
    (integrable_sq_sum_norm_gaussian.const_mul (Ci * Cj)).comp_snd (phaseErrorProductMeasure N ν)
  have hcont : Continuous (fun ω : (Fin N → ℝ) × (Fin N → ℂ) ↦
      cascadedChannelVec β_k G Φ_k R ω.1 ω.2 i *
        star (cascadedChannelVec β_k G Φ_k R ω.1 ω.2 j)) :=
    (continuous_cascadedChannelVec_apply β_k G Φ_k R i).mul
      (continuous_cascadedChannelVec_apply β_k G Φ_k R j).star
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [norm_mul, norm_star]
  have hsum0 : 0 ≤ ∑ n : Fin N, ‖ω.2 n‖ := Finset.sum_nonneg fun n _ ↦ norm_nonneg _
  calc
    ‖cascadedChannelVec β_k G Φ_k R ω.1 ω.2 i‖ * ‖cascadedChannelVec β_k G Φ_k R ω.1 ω.2 j‖
      ≤ (Ci * ∑ n : Fin N, ‖ω.2 n‖) * (Cj * ∑ n : Fin N, ‖ω.2 n‖) :=
        mul_le_mul (hCi ω.1 ω.2) (hCj ω.1 ω.2) (norm_nonneg _) (mul_nonneg hCi0 hsum0)
    _ = (Ci * Cj) * (∑ n : Fin N, ‖ω.2 n‖) ^ 2 := by ring

/-- Coordinate-wise mean of the cascaded channel vector vanishes: `𝔼[(h̄_k)_i] = 0`. -/
theorem integral_cascadedChannelVec_apply {M N : ℕ} (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ_k : Matrix (Fin N) (Fin N) ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) {ν : Measure ℝ} (hν : IsProbabilityMeasure ν)
    (i : Fin M) :
    (∫ ω : (Fin N → ℝ) × (Fin N → ℂ), cascadedChannelVec β_k G Φ_k R ω.1 ω.2 i
      ∂cascadedJointMeasure N ν) = 0 := by
  let μ_z := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) 1
  have hinner_zero (φ_err : Fin N → ℝ) :
      (∫ z : Fin N → ℂ, cascadedChannelVec β_k G Φ_k R φ_err z i ∂μ_z) = 0 := by
    have hneg_pres : μ_z.map (fun z : Fin N → ℂ ↦ (-1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ z + 0) =
        μ_z := by
      have h := TauCeti.Probability.map_affine_properComplexGaussianMeasure
        (0 : Fin N → ℂ) Matrix.PosSemidef.one (-1 : Matrix (Fin N) (Fin N) ℂ) 0
      simpa using h
    have hmap_aem : AEMeasurable (fun z : Fin N → ℂ ↦ (-1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ z + 0)
        μ_z :=
      (by fun_prop : Continuous fun z : Fin N → ℂ ↦
        (-1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ z + 0).aemeasurable
    have hmeas : AEStronglyMeasurable
        (fun z : Fin N → ℂ ↦ cascadedChannelVec β_k G Φ_k R φ_err z i)
        (μ_z.map (fun z : Fin N → ℂ ↦ (-1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ z + 0)) :=
      ((continuous_cascadedChannelVec_apply β_k G Φ_k R i).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hneg_eq :
        (∫ z : Fin N → ℂ, cascadedChannelVec β_k G Φ_k R φ_err z i ∂μ_z) =
          -(∫ z : Fin N → ℂ, cascadedChannelVec β_k G Φ_k R φ_err z i ∂μ_z) := by
      conv_lhs => rw [← hneg_pres]
      rw [integral_map hmap_aem hmeas, ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      have hmv : ((-1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ z + 0) = -z := by
        ext n
        simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
      change cascadedChannelVec β_k G Φ_k R φ_err
        ((-1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ z + 0) i =
        -cascadedChannelVec β_k G Φ_k R φ_err z i
      rw [hmv]
      simp [cascadedChannelVec, Matrix.mulVec_neg]
    have htwo : (2 : ℂ) * (∫ z : Fin N → ℂ, cascadedChannelVec β_k G Φ_k R φ_err z i ∂μ_z) = 0 := by
      linear_combination hneg_eq
    exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
  rw [cascadedJointMeasure_def,
    integral_prod _ (integrable_cascadedChannelVec_apply β_k G Φ_k R hν i)]
  have hzero_fn : (fun φ_err : Fin N → ℝ ↦
      ∫ z : Fin N → ℂ, cascadedChannelVec β_k G Φ_k R φ_err z i
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 1) = fun _ ↦ 0 :=
    funext hinner_zero
  rw [hzero_fn, integral_zero]

private lemma integral_mulVec_mul_conj_gaussian {M N : ℕ} (K : Matrix (Fin M) (Fin N) ℂ)
    (i j : Fin M) :
    (∫ z : Fin N → ℂ, (K *ᵥ z) i * star ((K *ᵥ z) j)
      ∂TauCeti.Probability.properComplexGaussianMeasure 0 1) = (K * Kᴴ) i j := by
  have h1 : (fun z : Fin N → ℂ ↦ K *ᵥ z) = fun z : Fin N → ℂ ↦ K *ᵥ z + 0 := by
    funext z; simp
  have hmap : (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) 1).map
      (fun z : Fin N → ℂ ↦ K *ᵥ z) =
      TauCeti.Probability.properComplexGaussianMeasure 0 (K * Kᴴ) := by
    rw [h1, TauCeti.Probability.map_affine_properComplexGaussianMeasure 0 Matrix.PosSemidef.one K 0]
    simp
  have hcont_K : Continuous (fun z : Fin N → ℂ ↦ K *ᵥ z) := by
    refine continuous_pi fun m ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have heval :
      (∫ z : Fin N → ℂ, (K *ᵥ z) i * star ((K *ᵥ z) j)
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 1) =
        ∫ w : Fin M → ℂ, w i * star (w j)
          ∂((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) 1).map
            (fun z ↦ K *ᵥ z)) :=
    (integral_map hcont_K.aemeasurable
      (by fun_prop : Continuous fun w : Fin M → ℂ ↦ w i * star (w j)).aestronglyMeasurable).symm
  rw [heval, hmap]
  have hpos : (K * Kᴴ).PosSemidef := by
    simpa using Matrix.PosSemidef.one.mul_mul_conjTranspose_same K
  have hcov := TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure
    (0 : Fin M → ℂ) hpos i j
  simpa using hcov

/-- Exact second-order covariance of the cascaded channel vector `h̄_k = G Φ_k Φ̃_k h_k` under
i.i.d. symmetric phase errors `ν` and unit-diagonal RIS correlation `R`:
`𝔼[(h̄_k)_i (h̄_k)_j^*] = (β_k G Φ_k R̃_RIS Φ_kᴴ Gᴴ)_{i,j}` (Section II.B, line 144). -/
theorem covariance_cascadedChannelVec {M N : ℕ} {β_k : ℝ} (hβ : 0 ≤ β_k)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ_k : Matrix (Fin N) (Fin N) ℂ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef) (hdiag : ∀ n : Fin N, R n n = 1)
    {ν : Measure ℝ} (hν : IsSymmetricPhaseErrorLaw ν) (i j : Fin M) :
    (∫ ω : (Fin N → ℝ) × (Fin N → ℂ),
        cascadedChannelVec β_k G Φ_k R ω.1 ω.2 i *
          star (cascadedChannelVec β_k G Φ_k R ω.1 ω.2 j)
      ∂cascadedJointMeasure N ν) =
      cascadedCovariance β_k G Φ_k R (phaseErrorCF ν) i j := by
  have : IsProbabilityMeasure ν := hν.1
  have hcond_cov (φ_err : Fin N → ℝ) :
      (∫ z : Fin N → ℂ,
          cascadedChannelVec β_k G Φ_k R φ_err z i *
            star (cascadedChannelVec β_k G Φ_k R φ_err z j)
          ∂TauCeti.Probability.properComplexGaussianMeasure 0 1) =
        ((β_k : ℂ) • (G * Φ_k * (phaseErrorMatrix φ_err * R * (phaseErrorMatrix φ_err)ᴴ) *
          Φ_kᴴ * Gᴴ)) i j := by
    simp only [cascadedChannelVec_def]
    rw [integral_mulVec_mul_conj_gaussian, cond_matrix_eq hβ G Φ_k hR φ_err]
  rw [cascadedJointMeasure_def,
    integral_prod _ (integrable_cascadedChannelVec_mul_conj β_k G Φ_k R this i j)]
  have hcond_fn :
      (fun φ_err : Fin N → ℝ ↦
        ∫ z : Fin N → ℂ,
          cascadedChannelVec β_k G Φ_k R φ_err z i *
            star (cascadedChannelVec β_k G Φ_k R φ_err z j)
          ∂TauCeti.Probability.properComplexGaussianMeasure 0 1) =
        fun φ_err : Fin N → ℝ ↦
          ((β_k : ℂ) • (G * Φ_k * (phaseErrorMatrix φ_err * R * (phaseErrorMatrix φ_err)ᴴ) *
            Φ_kᴴ * Gᴴ)) i j :=
    funext hcond_cov
  rw [hcond_fn]
  have hint_mat (a b : Fin N) :
      Integrable (fun φ_err : Fin N → ℝ ↦
        (phaseErrorMatrix φ_err * R * (phaseErrorMatrix φ_err)ᴴ) a b)
        (phaseErrorProductMeasure N ν) := by
    have hentry (φ_err : Fin N → ℝ) :
        (phaseErrorMatrix φ_err * R * (phaseErrorMatrix φ_err)ᴴ) a b =
          R a b * (Complex.exp (Complex.I * (φ_err a : ℂ)) *
            star (Complex.exp (Complex.I * (φ_err b : ℂ)))) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, phaseErrorMatrix_apply, ite_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, apply_ite star, star_zero,
        mul_ite, mul_zero]
      ring
    have hcont : Continuous (fun φ_err : Fin N → ℝ ↦
        (phaseErrorMatrix φ_err * R * (phaseErrorMatrix φ_err)ᴴ) a b) := by
      simp_rw [hentry]
      fun_prop
    refine Integrable.of_bound hcont.aestronglyMeasurable ‖R a b‖
      (ae_of_all _ fun φ_err ↦ ?_)
    rw [hentry, norm_mul, norm_mul, norm_star, Complex.norm_exp_I_mul_ofReal,
      Complex.norm_exp_I_mul_ofReal]
    simp
  let X := G * Φ_k
  let Y := Φ_kᴴ * Gᴴ
  have hassoc (C : Matrix (Fin N) (Fin N) ℂ) :
      (β_k : ℂ) • (G * Φ_k * C * Φ_kᴴ * Gᴴ) = (β_k : ℂ) • (X * C * Y) := by
    simp only [X, Y, Matrix.mul_assoc]
  have hmul3 (C : Matrix (Fin N) (Fin N) ℂ) :
      ((β_k : ℂ) • (X * C * Y)) i j =
        ∑ a : Fin N, ∑ b : Fin N, ((β_k : ℂ) * X i a * Y b j) * C a b := by
    simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  simp_rw [hassoc, hmul3]
  rw [cascadedCovariance_def, hassoc, hmul3]
  rw [integral_finsetSum Finset.univ fun a _ ↦
    integrable_finsetSum Finset.univ fun b _ ↦ (hint_mat a b).const_mul _]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun b _ ↦ (hint_mat a b).const_mul _]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_const_mul, integral_phaseErrorMatrix_conj_mul_apply hν hdiag]

/-! ### Section 3: UatF Downlink SNR, MRT Precoding, and Proposition 1 -/

/-- Conjugate-transpose inner product `hᴴ f = ∑ i, star (h i) * f i` in `ℂ^M`. -/
def cvecInner {M : ℕ} (h f : Fin M → ℂ) : ℂ :=
  ∑ i : Fin M, star (h i) * f i

lemma cvecInner_def {M : ℕ} (h f : Fin M → ℂ) :
    cvecInner h f = ∑ i : Fin M, star (h i) * f i := rfl

@[simp, grind =]
lemma cvecInner_self {M : ℕ} (h : Fin M → ℂ) :
    cvecInner h h = ((∑ i : Fin M, ‖h i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [cvecInner, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Use-and-then-Forget (UatF) achievable downlink SNR `γ_k` from Eq. (7):
`γ_k = |𝔼[h̄_kᴴ f_k]|² / (𝔼[|h̄_kᴴ f_k|²] - |𝔼[h̄_kᴴ f_k]|² + σ₀)`. -/
def uatfSNR {M : ℕ} (μ : Measure (Fin M → ℂ)) (f : (Fin M → ℂ) → (Fin M → ℂ))
    (σ₀ : ℝ) : ℝ :=
  ‖∫ h, cvecInner h (f h) ∂μ‖ ^ 2 /
    ((∫ h, ‖cvecInner h (f h)‖ ^ 2 ∂μ) - ‖∫ h, cvecInner h (f h) ∂μ‖ ^ 2 + σ₀)

lemma uatfSNR_def {M : ℕ} (μ : Measure (Fin M → ℂ)) (f : (Fin M → ℂ) → (Fin M → ℂ))
    (σ₀ : ℝ) :
    uatfSNR μ f σ₀ =
      ‖∫ h, cvecInner h (f h) ∂μ‖ ^ 2 /
        ((∫ h, ‖cvecInner h (f h)‖ ^ 2 ∂μ) - ‖∫ h, cvecInner h (f h) ∂μ‖ ^ 2 + σ₀) := rfl

/-- Maximum Ratio Transmission (MRT) linear precoding vector `f_k = h̄_k / √(𝔼[‖h̄_k‖²])`
(Section III.A, line 172). -/
def mrtPrecoder {M : ℕ} (μ : Measure (Fin M → ℂ)) (h : Fin M → ℂ) : Fin M → ℂ :=
  ((Real.sqrt (∫ h', ∑ i : Fin M, ‖h' i‖ ^ 2 ∂μ))⁻¹ : ℝ) • h

lemma mrtPrecoder_def {M : ℕ} (μ : Measure (Fin M → ℂ)) (h : Fin M → ℂ) :
    mrtPrecoder μ h = ((Real.sqrt (∫ h', ∑ i : Fin M, ‖h' i‖ ^ 2 ∂μ))⁻¹ : ℝ) • h := rfl

/-- Closed-form downlink SNR `γ_k(R̄_k, σ₀) = tr²(R̄_k) / (tr(R̄_k²) + σ₀ tr(R̄_k))` from
Proposition 1 (Eq. (8)). -/
def closedFormSNR {M : ℕ} (R_bar : Matrix (Fin M) (Fin M) ℂ) (σ₀ : ℝ) : ℝ :=
  (R_bar.trace.re) ^ 2 / ((R_bar ^ 2).trace.re + σ₀ * R_bar.trace.re)

lemma closedFormSNR_def {M : ℕ} (R_bar : Matrix (Fin M) (Fin M) ℂ) (σ₀ : ℝ) :
    closedFormSNR R_bar σ₀ =
      (R_bar.trace.re) ^ 2 / ((R_bar ^ 2).trace.re + σ₀ * R_bar.trace.re) := rfl

/-- Mean squared norm `𝔼[‖h̄_k‖²] = tr(R̄_k)` under `h̄_k ~ CN(0, R̄_k)`. -/
theorem integral_norm_sq_properComplexGaussianMeasure {M : ℕ}
    {R_bar : Matrix (Fin M) (Fin M) ℂ} (hR : R_bar.PosSemidef) :
    (∫ h : Fin M → ℂ, ∑ i : Fin M, ‖h i‖ ^ 2
      ∂TauCeti.Probability.properComplexGaussianMeasure 0 R_bar) = R_bar.trace.re := by
  rw [integral_finsetSum Finset.univ fun i _ ↦ by
    simpa using TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Fin M → ℂ) R_bar i]
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa using TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
    (0 : Fin M → ℂ) hR i

/-- For `h̄_k ~ CN(0, R̄_k)`, the MRT precoder simplifies to `f_k = h̄_k / √(tr(R̄_k))`. -/
theorem mrtPrecoder_properComplexGaussianMeasure {M : ℕ}
    {R_bar : Matrix (Fin M) (Fin M) ℂ} (hR : R_bar.PosSemidef) (h : Fin M → ℂ) :
    mrtPrecoder (TauCeti.Probability.properComplexGaussianMeasure 0 R_bar) h =
      ((Real.sqrt R_bar.trace.re)⁻¹ : ℝ) • h := by
  rw [mrtPrecoder, integral_norm_sq_properComplexGaussianMeasure hR]

private lemma hermitian_trace_eq_re {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) :
    A.trace = (A.trace.re : ℂ) := by
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im, Matrix.trace, Matrix.diag, Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hii := hA.apply i i
    have him := congrArg Complex.im hii
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith

private lemma hermitian_sq_trace_re_eq_sum_norm_sq {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) :
    (A ^ 2).trace.re = ∑ i : Fin M, ∑ j : Fin M, ‖A i j‖ ^ 2 := by
  rw [sq A]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  conv_lhs =>
    rw [← hA.apply j i, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private lemma hermitian_sq_trace_re_nonneg {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) :
    0 ≤ (A ^ 2).trace.re := by
  rw [hermitian_sq_trace_re_eq_sum_norm_sq hA]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _

private lemma hermitian_sq_trace_re_pos {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) (htr : 0 < A.trace.re) :
    0 < (A ^ 2).trace.re := by
  rcases eq_or_lt_of_le (hermitian_sq_trace_re_nonneg hA) with heq | hpos
  · exfalso
    rw [hermitian_sq_trace_re_eq_sum_norm_sq hA] at heq
    have hzero_i : ∀ i ∈ Finset.univ, ∑ j : Fin M, ‖A i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ sq_nonneg _).mp heq.symm
    have htr0 : A.trace.re = 0 := by
      simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hzero_j : ∀ j ∈ Finset.univ, ‖A i j‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp (hzero_i i hi)
      have hii0 : A i i = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (hzero_j i (Finset.mem_univ i)))
      simp [hii0]
    linarith
  · exact hpos

private lemma sq_trace_eq_sum {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) :
    (A ^ 2).trace = ∑ i : Fin M, ∑ j : Fin M, A i j * A j i := by
  simp only [sq, Matrix.trace, Matrix.diag, Matrix.mul_apply]

/-- Desired signal power `|𝔼[h̄_kᴴ f_k]|² = tr(R̄_k)` under MRT precoding (Appendix A, Eq. (18)
repaired). -/
theorem mrt_signal_expectation {M : ℕ} {R_bar : Matrix (Fin M) (Fin M) ℂ}
    (hR : R_bar.PosSemidef) (htr : 0 < R_bar.trace.re) :
    ‖∫ h : Fin M → ℂ,
        cvecInner h (mrtPrecoder (TauCeti.Probability.properComplexGaussianMeasure 0 R_bar) h)
      ∂TauCeti.Probability.properComplexGaussianMeasure 0 R_bar‖ ^ 2 = R_bar.trace.re := by
  let μ := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ) R_bar
  let c : ℝ := (Real.sqrt R_bar.trace.re)⁻¹
  have hinner (h : Fin M → ℂ) :
      cvecInner h (mrtPrecoder μ h) = (c : ℂ) * ∑ i : Fin M, h i * star (h i) := by
    rw [mrtPrecoder_properComplexGaussianMeasure hR]
    simp only [cvecInner, Pi.smul_apply, Complex.real_smul, c, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hint_coord (i : Fin M) : Integrable (fun h : Fin M → ℂ ↦ h i * star (h i)) μ := by
    simpa using TauCeti.Probability.integrable_mul_conj_sub_properComplexGaussianMeasure
      (0 : Fin M → ℂ) R_bar i i
  have hval_coord (i : Fin M) : (∫ h : Fin M → ℂ, h i * star (h i) ∂μ) = R_bar i i := by
    simpa using TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure
      (0 : Fin M → ℂ) hR i i
  have hint_eq :
      (∫ h : Fin M → ℂ, cvecInner h (mrtPrecoder μ h) ∂μ) = (c : ℂ) * R_bar.trace := by
    simp_rw [hinner]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_coord i]
    simp_rw [hval_coord]
    simp only [Matrix.trace, Matrix.diag]
  rw [hint_eq, hermitian_trace_eq_re hR.isHermitian, norm_mul, Complex.norm_real,
    Complex.norm_real, Complex.ofReal_re,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), Real.norm_of_nonneg htr.le]
  rw [mul_pow, inv_pow, Real.sq_sqrt htr.le]
  field_simp [htr.ne']

/-- Fourth-order mixed product `z i * star (z j) * z k * star (z l)` is integrable under a
centered proper complex Gaussian law. -/
theorem integrable_mul_conj_mul_conj_properComplexGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℂ) (i j k l : ι) :
    Integrable (fun z : ι → ℂ ↦ z i * star (z j) * z k * star (z l))
      (TauCeti.Probability.properComplexGaussianMeasure 0 C) := by
  have h := TauCeti.Probability.integrable_prod_mul_prod_conj_sub_properComplexGaussianMeasure
    (0 : ι → ℂ) C (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 2))
    ![i, k] ![j, l] 0 0
  refine h.congr (Filter.Eventually.of_forall fun z ↦ ?_)
  simp [Fin.prod_univ_two]
  ring

/-- Fourth-order complex Wick identity for a centered proper complex Gaussian law:
`𝔼[z_i z_j^* z_k z_l^*] = C_{ij} C_{kl} + C_{il} C_{kj}`. -/
theorem integral_mul_conj_mul_conj_properComplexGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (i j k l : ι) :
    (∫ z : ι → ℂ, z i * star (z j) * z k * star (z l)
      ∂TauCeti.Probability.properComplexGaussianMeasure 0 C) =
      C i j * C k l + C i l * C k j := by
  have hwick := TauCeti.Probability.integral_prod_mul_prod_conj_sub_properComplexGaussianMeasure
    (0 : ι → ℂ) hC ![i, k] ![j, l]
  have hint_eq :
      (∫ z : ι → ℂ, z i * star (z j) * z k * star (z l)
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 C) =
        ∫ z : ι → ℂ, (∏ a : Fin 2, (z (![i, k] a) - (0 : ι → ℂ) (![i, k] a))) *
          ∏ b : Fin 2, star (z (![j, l] b) - (0 : ι → ℂ) (![j, l] b))
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 C := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp [Fin.prod_univ_two]
    ring
  rw [hint_eq, hwick]
  let equivBool : (Fin 2 ≃ Fin 2) ≃ Bool :=
    { toFun := fun e ↦ decide (e 0 = 0)
      invFun := fun b ↦ if b then Equiv.refl (Fin 2) else Equiv.swap (0 : Fin 2) 1
      left_inv := fun e ↦ by
        ext x
        have h0 : e 0 = 0 ∨ e 0 = 1 := by omega
        have h1 : e 1 = 0 ∨ e 1 = 1 := by omega
        have hne : e 0 ≠ e 1 := fun h ↦ absurd (e.injective h) (by decide)
        revert x
        rw [Fin.forall_fin_two]
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> simp_all
      right_inv := fun b ↦ by cases b <;> decide }
  rw [Fintype.sum_equiv equivBool _
    (fun b ↦ ∏ a : Fin 2, C (![i, k] a) (![j, l] ((equivBool.symm b) a)))
    (fun e ↦ by simp)]
  rw [Fintype.sum_bool]
  simp [equivBool, Fin.prod_univ_two]

/-- Total received signal-plus-interference power
`𝔼[|h̄_kᴴ f_k|²] = tr(R̄_k) + tr(R̄_k²) / tr(R̄_k)` under MRT precoding (Appendix A, Eq. (20),
via complex Gaussian fourth moments). -/
theorem mrt_total_power_expectation {M : ℕ} {R_bar : Matrix (Fin M) (Fin M) ℂ}
    (hR : R_bar.PosSemidef) (htr : 0 < R_bar.trace.re) :
    (∫ h : Fin M → ℂ,
        ‖cvecInner h (mrtPrecoder (TauCeti.Probability.properComplexGaussianMeasure 0 R_bar) h)‖ ^ 2
      ∂TauCeti.Probability.properComplexGaussianMeasure 0 R_bar) =
      R_bar.trace.re + (R_bar ^ 2).trace.re / R_bar.trace.re := by
  let μ := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ) R_bar
  let c : ℝ := (Real.sqrt R_bar.trace.re)⁻¹
  have hnorm_sq (h : Fin M → ℂ) :
      ((‖cvecInner h (mrtPrecoder μ h)‖ ^ 2 : ℝ) : ℂ) =
        ((c ^ 2 : ℝ) : ℂ) *
          ∑ i : Fin M, ∑ j : Fin M, (h i * star (h i) * h j * star (h j)) := by
    rw [mrtPrecoder_properComplexGaussianMeasure hR]
    have h1 : cvecInner h (((Real.sqrt R_bar.trace.re)⁻¹ : ℝ) • h) =
        (c : ℂ) * cvecInner h h := by
      simp only [cvecInner, Pi.smul_apply, Complex.real_smul, c, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      mul_pow, Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
      ← Complex.star_def, cvecInner_self]
    have hsum :
        star ((∑ i : Fin M, ‖h i‖ ^ 2 : ℝ) : ℂ) * ((∑ j : Fin M, ‖h j‖ ^ 2 : ℝ) : ℂ) =
          ∑ i : Fin M, ∑ j : Fin M, (h i * star (h i) * h j * star (h j)) := by
      rw [Complex.star_def, Complex.conj_ofReal]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
        ← Complex.star_def]
      ring
    rw [hsum]
  have hint4 (i j : Fin M) :
      Integrable (fun h : Fin M → ℂ ↦ h i * star (h i) * h j * star (h j)) μ :=
    integrable_mul_conj_mul_conj_properComplexGaussian R_bar i i j j
  have hval4 (i j : Fin M) :
      (∫ h : Fin M → ℂ, h i * star (h i) * h j * star (h j) ∂μ) =
        R_bar i i * R_bar j j + R_bar i j * R_bar j i :=
    integral_mul_conj_mul_conj_properComplexGaussian hR i i j j
  have hcast :
      ((∫ h : Fin M → ℂ, ‖cvecInner h (mrtPrecoder μ h)‖ ^ 2 ∂μ : ℝ) : ℂ) =
        ∫ h : Fin M → ℂ, ((‖cvecInner h (mrtPrecoder μ h)‖ ^ 2 : ℝ) : ℂ) ∂μ :=
    (_root_.integral_ofReal (μ := μ)
      (f := fun h : Fin M → ℂ ↦ ‖cvecInner h (mrtPrecoder μ h)‖ ^ 2)).symm
  have hsum_split :
      (∑ i : Fin M, ∑ j : Fin M, (R_bar i i * R_bar j j + R_bar i j * R_bar j i)) =
        R_bar.trace ^ 2 + (R_bar ^ 2).trace := by
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · simp only [Matrix.trace, Matrix.diag, sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    · exact (sq_trace_eq_sum R_bar).symm
  have hre := congrArg Complex.re
    (show ((∫ h : Fin M → ℂ, ‖cvecInner h (mrtPrecoder μ h)‖ ^ 2 ∂μ : ℝ) : ℂ) =
        ((c ^ 2 : ℝ) : ℂ) * ((R_bar.trace.re : ℂ) ^ 2 + ((R_bar ^ 2).trace.re : ℂ)) by
      rw [hcast]
      simp_rw [hnorm_sq]
      rw [integral_const_mul,
        integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hint4 i j]
      simp_rw [fun i ↦ integral_finsetSum Finset.univ fun j _ ↦ hint4 i j, hval4]
      conv_lhs =>
        rw [hsum_split, hermitian_trace_eq_re hR.isHermitian,
          hermitian_trace_eq_re (hR.isHermitian.pow 2)])
  dsimp only [c] at hre
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.add_re] at hre
  change (∫ h : Fin M → ℂ, ‖cvecInner h (mrtPrecoder μ h)‖ ^ 2 ∂μ) = _
  rw [hre]
  have hsq : ((Real.sqrt R_bar.trace.re)⁻¹) ^ 2 = (R_bar.trace.re)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt htr.le]
  have htr_sq : ((R_bar.trace.re : ℂ) ^ 2).re = R_bar.trace.re ^ 2 := by
    simp [sq]
  rw [hsq, htr_sq, sq]
  field_simp [htr.ne']

/-- **Proposition 1 (Eq. (8))**: For `h̄_k ~ CN(0, R̄_k)` with `R̄_k` positive semidefinite and
`tr(R̄_k) > 0`, and noise-to-signal ratio `σ₀ ≥ 0`, the UatF downlink SNR with MRT precoding equals
`γ_k = tr²(R̄_k) / (tr(R̄_k²) + σ₀ tr(R̄_k))`. -/
theorem proposition1_snr {M : ℕ} {R_bar : Matrix (Fin M) (Fin M) ℂ}
    (hR : R_bar.PosSemidef) (htr : 0 < R_bar.trace.re) {σ₀ : ℝ} (hσ : 0 ≤ σ₀) :
    uatfSNR (TauCeti.Probability.properComplexGaussianMeasure 0 R_bar)
        (mrtPrecoder (TauCeti.Probability.properComplexGaussianMeasure 0 R_bar)) σ₀ =
      closedFormSNR R_bar σ₀ := by
  rw [uatfSNR, mrt_signal_expectation hR htr, mrt_total_power_expectation hR htr, closedFormSNR]
  have hsq_pos : 0 < (R_bar ^ 2).trace.re := hermitian_sq_trace_re_pos hR.isHermitian htr
  have hden : (R_bar ^ 2).trace.re + σ₀ * R_bar.trace.re ≠ 0 :=
    (add_pos_of_pos_of_nonneg hsq_pos (mul_nonneg hσ htr.le)).ne'
  have hsub :
      R_bar.trace.re + (R_bar ^ 2).trace.re / R_bar.trace.re - R_bar.trace.re + σ₀ =
        ((R_bar ^ 2).trace.re + σ₀ * R_bar.trace.re) / R_bar.trace.re := by
    field_simp [htr.ne']
    ring
  rw [hsub]
  field_simp [htr.ne', hden]

/-- `closedFormSNR` is nonnegative whenever `R̄_k` is Hermitian and `tr(R̄_k) ≥ 0`, `σ₀ ≥ 0`. -/
theorem closedFormSNR_nonneg {M : ℕ} {R_bar : Matrix (Fin M) (Fin M) ℂ}
    (hR : R_bar.IsHermitian) (htr : 0 ≤ R_bar.trace.re) {σ₀ : ℝ} (hσ : 0 ≤ σ₀) :
    0 ≤ closedFormSNR R_bar σ₀ := by
  rw [closedFormSNR]
  exact div_nonneg (sq_nonneg _)
    (add_nonneg (hermitian_sq_trace_re_nonneg hR) (mul_nonneg hσ htr))

/-- `closedFormSNR` is strictly positive whenever `R̄_k` is Hermitian with `tr(R̄_k) > 0` and
`σ₀ ≥ 0`. -/
theorem closedFormSNR_pos {M : ℕ} {R_bar : Matrix (Fin M) (Fin M) ℂ}
    (hR : R_bar.IsHermitian) (htr : 0 < R_bar.trace.re) {σ₀ : ℝ} (hσ : 0 ≤ σ₀) :
    0 < closedFormSNR R_bar σ₀ := by
  rw [closedFormSNR]
  exact div_pos (sq_pos_of_pos htr)
    (add_pos_of_pos_of_nonneg (hermitian_sq_trace_re_pos hR htr) (mul_nonneg hσ htr.le))

/-- Under uniform phase errors (`m = 0`) or independent Rayleigh fading (`R = I_N`), the closed-form
downlink SNR is completely invariant to the RIS phase shifts `φ` (Section II.B, line 144). -/
theorem closedFormSNR_eq_of_effectiveCorrelation_one {M N : ℕ} (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) {β : Fin N → ℝ} (hβ : ∀ n, 0 ≤ β n) (φ : Fin N → ℝ)
    {R : Matrix (Fin N) (Fin N) ℂ} {m : ℝ} (heff : effectiveCorrelation R m = 1) (σ₀ : ℝ) :
    closedFormSNR (cascadedCovariance β_k G (pbmMatrix β φ) R m) σ₀ =
      closedFormSNR ((β_k : ℂ) • (G * Matrix.diagonal (fun n ↦ (β n : ℂ)) * Gᴴ)) σ₀ := by
  rw [cascadedCovariance_eq_of_effectiveCorrelation_one β_k G hβ φ heff]

end Papers.arxiv_2205_15710
