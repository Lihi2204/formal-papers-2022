module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Yuanwei Liu, Hongwen Yang,
   "Performance of Downlink and Uplink Integrated Sensing and Communications (ISAC) Systems",
   arXiv:2202.06207 (v2), https://arxiv.org/abs/2202.06207. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Gamma.Sum
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# Complex Wishart Matrices and Rayleigh MIMO Channel Gram Statistics

This module establishes the distributional, full-rank, tail-bound, and logarithmic-determinant
properties of complex Gaussian channel matrices $\mathbf{H} \in \mathbb{C}^{d \times K}$ with
independent proper complex Gaussian columns $\mathbf{h}_k \sim \mathcal{CN}(\mathbf{0},
\mathbf{R}_k)$ and their Gram matrices $\mathbf{H}^{\mathsf{H}}\mathbf{H}$, formalized under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_06207.colsToMatrix` — assembles $K$ column vectors in $\mathbb{C}^d$ into a
  $d \times K$ complex matrix.
* `Papers.arxiv_2202_06207.complexGaussianMatrixMeasure` and
  `Papers.arxiv_2202_06207.stdComplexGaussianMatrixMeasure` — the product proper complex Gaussian
  law on $d \times K$ column tuples with per-column covariances $\mathbf{R}_k$ and the isotropic
  specialization $\mathbf{R}_k = \mathbf{I}_d$.
* `Papers.arxiv_2202_06207.properComplexGaussianMeasure_le_smul_one` and
  `Papers.arxiv_2202_06207.complexGaussianMatrixMeasure_le_std_smul` — domination of
  positive-definite proper complex Gaussian vector and matrix laws by scaled isotropic Gaussian
  laws.
* `Papers.arxiv_2202_06207.ae_posDef_gram_stdComplexGaussianMatrixMeasure` and
  `Papers.arxiv_2202_06207.ae_posDef_gram_complexGaussianMatrixMeasure` — almost-sure positive
  definiteness of $\mathbf{H}^{\mathsf{H}}\mathbf{H}$ when $K \le d$ and every $\mathbf{R}_k$ is
  positive definite.
* `Papers.arxiv_2202_06207.frobNormSq`, `Papers.arxiv_2202_06207.frobNormSq_eq_trace_gram`,
  `Papers.arxiv_2202_06207.hasLaw_sum_norm_sq_properComplexGaussianMeasure`, and
  `Papers.arxiv_2202_06207.hasLaw_frobNormSq_stdComplexGaussianMatrixMeasure` — identification
  of $\|\mathbf{H}\|_F^2 = \mathrm{tr}(\mathbf{H}^{\mathsf{H}}\mathbf{H})$ as a
  $\mathrm{Gamma}(dK, 1)$ random variable in the i.i.d. Rayleigh case.
* `Papers.arxiv_2202_06207.gammaMeasure_Iic_le_pow_div_factorial` and
  `Papers.arxiv_2202_06207.pow_div_factorial_le_gammaMeasure_Iic` — matching small-ball lower and
  upper bounds for the $\mathrm{Gamma}(m, 1)$ cumulative distribution function.
* `Papers.arxiv_2202_06207.integrable_log_gammaMeasure` and
  `Papers.arxiv_2202_06207.integral_log_gammaMeasure` — integrability and digamma evaluation of
  $\mathbb{E}[\log X]$ for $X \sim \mathrm{Gamma}(k, 1)$.
* `Papers.arxiv_2202_06207.integrable_frobNormSq_complexGaussianMatrixMeasure`,
  `Papers.arxiv_2202_06207.integrable_abs_log_det_gram_complexGaussianMatrixMeasure`, and
  `Papers.arxiv_2202_06207.integral_log2_det_gram_stdComplexGaussianMatrixMeasure` — integrability
  of $\|\mathbf{H}\|_F^2$ and $|\log \det(\mathbf{H}^{\mathsf{H}}\mathbf{H})|$ under general
  positive-definite column covariances, and the closed-form expectation
  $\mathbb{E}[\log_2 \det(\mathbf{H}^{\mathsf{H}}\mathbf{H})] = (\ln 2)^{-1} \sum_{t=0}^{K-1}
  (\sum_{a=1}^{d-t-1} a^{-1} - \gamma)$ for standard complex Gaussian matrices.

## Source correspondence

These results formalize the random-matrix foundations used in the high-SNR outage probability and
ergodic communication rate analyses of downlink and uplink ISAC channels (Section III.A, Section
IV.A, and Appendices A–B of arXiv:2202.06207v2).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix ENNReal Topology

namespace Papers.arxiv_2202_06207

/-! ### 1. Complex Gaussian column-matrix laws -/

/-- Assemble `K` column vectors in `Fin d → ℂ` into a `d × K` complex matrix. -/
def colsToMatrix {d K : ℕ} (cols : Fin K → Fin d → ℂ) : Matrix (Fin d) (Fin K) ℂ :=
  Matrix.of (fun i k ↦ cols k i)

/-- Definitional unfolding of `colsToMatrix`. -/
theorem colsToMatrix_def {d K : ℕ} (cols : Fin K → Fin d → ℂ) :
    colsToMatrix cols = Matrix.of (fun i k ↦ cols k i) := rfl

/-- Entrywise evaluation of `colsToMatrix`. -/
@[simp]
theorem colsToMatrix_apply {d K : ℕ} (cols : Fin K → Fin d → ℂ) (i : Fin d) (k : Fin K) :
    colsToMatrix cols i k = cols k i := rfl

/-- Assembling column vectors into a matrix is continuous. -/
@[fun_prop]
theorem continuous_colsToMatrix {d K : ℕ} :
    Continuous (colsToMatrix (d := d) (K := K)) :=
  continuous_matrix fun i k ↦ (continuous_apply i).comp (continuous_apply k)

/-- Assembling column vectors into a matrix is Borel measurable. -/
@[fun_prop]
theorem measurable_colsToMatrix {d K : ℕ} :
    Measurable (colsToMatrix (d := d) (K := K)) :=
  continuous_colsToMatrix.measurable

/-- Product law of `K` independent centered proper complex Gaussian columns in `ℂ^d` with
column covariance matrices `R k`. -/
def complexGaussianMatrixMeasure (d K : ℕ) (R : Fin K → Matrix (Fin d) (Fin d) ℂ) :
    Measure (Fin K → Fin d → ℂ) :=
  Measure.pi (fun k ↦ TauCeti.Probability.properComplexGaussianMeasure 0 (R k))

/-- Definitional unfolding of `complexGaussianMatrixMeasure`. -/
theorem complexGaussianMatrixMeasure_def (d K : ℕ) (R : Fin K → Matrix (Fin d) (Fin d) ℂ) :
    complexGaussianMatrixMeasure d K R =
      Measure.pi (fun k ↦ TauCeti.Probability.properComplexGaussianMeasure 0 (R k)) := rfl

/-- Standard isotropic `d × K` complex Gaussian column-matrix law with i.i.d.
$\mathcal{CN}(\mathbf{0}, \mathbf{I}_d)$ columns. -/
def stdComplexGaussianMatrixMeasure (d K : ℕ) : Measure (Fin K → Fin d → ℂ) :=
  complexGaussianMatrixMeasure d K (fun _ ↦ 1)

/-- Definitional unfolding of `stdComplexGaussianMatrixMeasure`. -/
theorem stdComplexGaussianMatrixMeasure_def (d K : ℕ) :
    stdComplexGaussianMatrixMeasure d K = complexGaussianMatrixMeasure d K (fun _ ↦ 1) := rfl

instance isProbabilityMeasure_complexGaussianMatrixMeasure (d K : ℕ)
    (R : Fin K → Matrix (Fin d) (Fin d) ℂ) :
    IsProbabilityMeasure (complexGaussianMatrixMeasure d K R) := by
  rw [complexGaussianMatrixMeasure_def]
  infer_instance

instance isProbabilityMeasure_stdComplexGaussianMatrixMeasure (d K : ℕ) :
    IsProbabilityMeasure (stdComplexGaussianMatrixMeasure d K) := by
  rw [stdComplexGaussianMatrixMeasure_def]
  infer_instance

private lemma posDef_ofReal_smul_one {d : ℕ} {C : ℝ} (hC : 0 < C) :
    ((C : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef := by
  have hdiag : ((C : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      Matrix.diagonal (fun _ ↦ (C : ℂ)) := by
    ext i j
    simp [Matrix.one_apply, Matrix.diagonal_apply]
  rw [hdiag, Matrix.posDef_diagonal_iff]
  exact fun _ ↦ Complex.pos_iff.mpr ⟨hC, rfl⟩

private lemma det_ofReal_smul_one {d : ℕ} (C : ℝ) :
    ((C : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det = ((C ^ d : ℝ) : ℂ) := by
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, Complex.ofReal_pow]

private lemma inv_ofReal_smul_one {d : ℕ} {C : ℝ} (hC : C ≠ 0) :
    ((C : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))⁻¹ =
      ((C⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hC, Complex.ofReal_one, one_smul]

private lemma inv_mul_re_dotProduct_le_of_trace_le {d : ℕ} {R : Matrix (Fin d) (Fin d) ℂ}
    (hR : R.PosDef) {C : ℝ} (hRC : R.trace.re ≤ C) (z : Fin d → ℂ) :
    C⁻¹ * (star z ⬝ᵥ z).re ≤ (star z ⬝ᵥ R⁻¹ *ᵥ z).re := by
  classical
  let hH : R.IsHermitian := hR.isHermitian
  let U : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  let ev : Fin d → ℝ := hH.eigenvalues
  let Dinv : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun i ↦ ((ev i)⁻¹ : ℂ))
  have hev_pos : ∀ i, 0 < ev i := fun i ↦ hR.eigenvalues_pos i
  have htrace : R.trace.re = ∑ i : Fin d, ev i := by rw [hH.trace_eq_sum_eigenvalues]; simp [ev]
  have hev_le : ∀ i, ev i ≤ C := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ (hev_pos j).le) (Finset.mem_univ i)).trans
      (htrace.symm.trans_le hRC)
  have hU_star : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hstar_U : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hR_spec : R = U * Matrix.diagonal (fun i ↦ (ev i : ℂ)) * star U := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Function.comp_def] using hH.spectral_theorem
  have hRinv : R⁻¹ = U * Dinv * star U := by
    apply Matrix.inv_eq_right_inv
    calc R * (U * Dinv * star U)
        = U * (Matrix.diagonal (fun i ↦ (ev i : ℂ)) * (star U * U) * Dinv) * star U := by
          rw [hR_spec]; simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i ↦ (ev i : ℂ)) * Dinv) * star U := by
          rw [hstar_U, Matrix.mul_one]
      _ = 1 := by
          have hdiag : Matrix.diagonal (fun i ↦ (ev i : ℂ)) * Dinv = 1 := by
            rw [Matrix.diagonal_mul_diagonal]
            ext i j
            simp only [Matrix.diagonal_apply, Matrix.one_apply]
            split_ifs with hij
            · subst hij
              exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hev_pos i).ne')
            · rfl
          rw [hdiag, Matrix.mul_one, hU_star]
  let w : Fin d → ℂ := star U *ᵥ z
  have hstar_w : star w = star z ᵥ* U := by
    rw [Matrix.star_mulVec, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  have hnorm_z : (star z ⬝ᵥ z).re = ∑ i : Fin d, (star (w i) * w i).re := by
    have hz : star z ⬝ᵥ z = star w ⬝ᵥ w := by
      rw [hstar_w, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU_star, Matrix.vecMul_one]
    rw [hz, dotProduct, Complex.re_sum]
    simp only [Pi.star_apply]
  have hquad : (star z ⬝ᵥ R⁻¹ *ᵥ z).re = ∑ i : Fin d, (ev i)⁻¹ * (star (w i) * w i).re := by
    have hq : star z ⬝ᵥ R⁻¹ *ᵥ z = star w ⬝ᵥ Dinv *ᵥ w := by
      rw [hRinv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec (star z) U, ← hstar_w]
    rw [hq, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [Dinv]
    rw [Pi.star_apply, Matrix.mulVec_diagonal, ← Complex.ofReal_inv, mul_left_comm (star (w i)),
      Complex.re_ofReal_mul]
  rw [hnorm_z, hquad, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hwi : 0 ≤ (star (w i) * w i).re := by
    rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (w i).re, sq_nonneg (w i).im]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (hev_pos i) (hev_le i)) hwi

private lemma properComplexGaussianMeasure_le_smul_of_trace_le {d : ℕ}
    {R : Matrix (Fin d) (Fin d) ℂ} (hR : R.PosDef) {C : ℝ} (hC : 0 < C) (hRC : R.trace.re ≤ C) :
    TauCeti.Probability.properComplexGaussianMeasure 0 R ≤
      ENNReal.ofReal (C ^ d / R.det.re) •
        TauCeti.Probability.properComplexGaussianMeasure 0 ((C : ℂ) • 1) := by
  have hC_posDef : ((C : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef := posDef_ofReal_smul_one hC
  have hdetR : 0 < R.det.re := (Complex.pos_iff.mp hR.det_pos).1
  have hdetC : ((C : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det.re = C ^ d := by
    rw [det_ofReal_smul_one, Complex.ofReal_re]
  have hinvC : ((C : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))⁻¹ =
      ((C⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := inv_ofReal_smul_one hC.ne'
  have hconst_nonneg : 0 ≤ C ^ d / R.det.re := by positivity
  rw [TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0 hR,
    TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0 hC_posDef]
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [smul_apply, smul_eq_mul, withDensity_apply _ hs, withDensity_apply _ hs,
    ← lintegral_const_mul _
      (TauCeti.Probability.measurable_properComplexGaussianPDF 0 ((C : ℂ) • 1))]
  refine setLIntegral_mono' hs fun z _ ↦ ?_
  rw [TauCeti.Probability.properComplexGaussianPDF_eq_ofReal,
    TauCeti.Probability.properComplexGaussianPDF_eq_ofReal, ← ENNReal.ofReal_mul hconst_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef 0 z hR,
    TauCeti.Probability.properComplexGaussianPDFReal_of_posDef 0 z hC_posDef]
  simp only [sub_zero, Fintype.card_fin, hdetC, hinvC]
  have hquad : (star z ⬝ᵥ (((C⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ z).re =
      C⁻¹ * (star z ⬝ᵥ z).re := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.re_ofReal_mul]
  rw [hquad]
  have hexp : Real.exp (-(star z ⬝ᵥ R⁻¹ *ᵥ z).re) ≤ Real.exp (-(C⁻¹ * (star z ⬝ᵥ z).re)) :=
    Real.exp_le_exp.mpr (neg_le_neg (inv_mul_re_dotProduct_le_of_trace_le hR hRC z))
  have hpi : (0 : ℝ) < Real.pi ^ d := pow_pos Real.pi_pos d
  have hCd : (0 : ℝ) < C ^ d := pow_pos hC d
  calc Real.exp (-(star z ⬝ᵥ R⁻¹ *ᵥ z).re) / (Real.pi ^ d * R.det.re)
      = (C ^ d / R.det.re) *
          (Real.exp (-(star z ⬝ᵥ R⁻¹ *ᵥ z).re) / (Real.pi ^ d * C ^ d)) := by field_simp
    _ ≤ (C ^ d / R.det.re) *
          (Real.exp (-(C⁻¹ * (star z ⬝ᵥ z).re)) / (Real.pi ^ d * C ^ d)) := by gcongr

/-- Domination of a nondegenerate centered proper complex Gaussian measure by a scalar multiple
of the isotropic Gaussian measure with covariance `(tr R) • 1`. -/
theorem properComplexGaussianMeasure_le_smul_one {d : ℕ} (hd : 1 ≤ d)
    {R : Matrix (Fin d) (Fin d) ℂ} (hR : R.PosDef) :
    TauCeti.Probability.properComplexGaussianMeasure 0 R ≤
      ENNReal.ofReal ((R.trace.re) ^ d / R.det.re) •
        TauCeti.Probability.properComplexGaussianMeasure 0 ((R.trace.re : ℂ) • 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact properComplexGaussianMeasure_le_smul_of_trace_le hR
    (Complex.pos_iff.mp hR.trace_pos).1 le_rfl

private lemma measure_pi_mono {α : Type*} [MeasurableSpace α] :
    ∀ {K : ℕ} {μ ν : Fin K → Measure α},
      (∀ k, IsFiniteMeasure (ν k)) → (∀ k, μ k ≤ ν k) → Measure.pi μ ≤ Measure.pi ν
  | 0, _, _, _, _ => by rw [Measure.pi_of_empty, Measure.pi_of_empty]
  | k + 1, μ, ν, hν, hle => by
      have hν' : ∀ i : Fin (k + 1), IsFiniteMeasure (ν i) :=
        Fin.lastCases (hν (Fin.last k)) (fun j ↦ hν j.castSucc)
      have hμ' : ∀ i : Fin (k + 1), IsFiniteMeasure (μ i) := fun i ↦
        ⟨(hle i Set.univ).trans_lt (hν' i).measure_univ_lt_top⟩
      have hmpμ := @measurePreserving_piFinSuccAbove k (fun _ ↦ α) _ μ
        (fun i ↦ @IsFiniteMeasure.toSigmaFinite _ _ (μ i) (hμ' i)) (Fin.last k)
      have hmpν := @measurePreserving_piFinSuccAbove k (fun _ ↦ α) _ ν
        (fun i ↦ @IsFiniteMeasure.toSigmaFinite _ _ (ν i) (hν' i)) (Fin.last k)
      have : SigmaFinite (Measure.pi fun j : Fin k ↦ ν ((Fin.last k).succAbove j)) :=
        @Measure.pi.sigmaFinite (Fin k) (fun _ ↦ α) _ _
          (fun j ↦ ν ((Fin.last k).succAbove j))
          (fun j ↦ @IsFiniteMeasure.toSigmaFinite _ _ _ (hν' ((Fin.last k).succAbove j)))
      rw [← hmpμ.symm.map_eq, ← hmpν.symm.map_eq]
      exact Measure.map_mono
        (Measure.prod_mono (hle (Fin.last k))
          (measure_pi_mono (fun j ↦ hν' ((Fin.last k).succAbove j))
            (fun j ↦ hle ((Fin.last k).succAbove j))))
        (MeasurableEquiv.piFinSuccAbove (fun _ ↦ α) (Fin.last k)).symm.measurable

private lemma measure_pi_smul {K : ℕ} {α : Type*} [MeasurableSpace α]
    (a : Fin K → ℝ≥0∞) (ha : ∀ k, a k ≠ ⊤)
    (ν : Fin K → Measure α) [∀ k, IsProbabilityMeasure (ν k)] :
    Measure.pi (fun k ↦ a k • ν k) = (∏ k : Fin K, a k) • Measure.pi ν := by
  have (k : Fin K) : IsFiniteMeasure (a k • ν k) := ⟨by simp [(ha k).lt_top]⟩
  have : IsFiniteMeasure ((∏ k : Fin K, a k) • Measure.pi ν) :=
    ⟨by simp [ENNReal.prod_lt_top fun k _ ↦ (ha k).lt_top]⟩
  refine Measure.pi_eq fun s _ ↦ ?_
  simp [Measure.pi_pi, Finset.prod_mul_distrib]

/-- Domination of any nondegenerate centered complex Gaussian column-matrix measure by a scalar
multiple of a rescaled standard complex Gaussian matrix measure. -/
theorem complexGaussianMatrixMeasure_le_std_smul {d K : ℕ} (hd : 1 ≤ d)
    {R : Fin K → Matrix (Fin d) (Fin d) ℂ} (hR : ∀ k, (R k).PosDef) :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
      complexGaussianMatrixMeasure d K R ≤
        ENNReal.ofReal c • (stdComplexGaussianMatrixMeasure d K).map
          (fun cols k ↦ (Real.sqrt C : ℂ) • cols k) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have htr : ∀ k, 0 < (R k).trace.re := fun k ↦ (Complex.pos_iff.mp (hR k).trace_pos).1
  have hdet : ∀ k, 0 < (R k).det.re := fun k ↦ (Complex.pos_iff.mp (hR k).det_pos).1
  let C : ℝ := 1 + ∑ k : Fin K, (R k).trace.re
  have hC_pos : 0 < C := by
    have hsum : 0 ≤ ∑ k : Fin K, (R k).trace.re := Finset.sum_nonneg fun k _ ↦ (htr k).le
    linarith
  have hRC : ∀ k, (R k).trace.re ≤ C := fun k ↦ by
    have hle : (R k).trace.re ≤ ∑ j : Fin K, (R j).trace.re :=
      Finset.single_le_sum (fun j _ ↦ (htr j).le) (Finset.mem_univ k)
    linarith
  let w : Fin K → ℝ := fun k ↦ C ^ d / (R k).det.re
  have hw_pos : ∀ k, 0 < w k := fun k ↦ div_pos (pow_pos hC_pos d) (hdet k)
  let c : ℝ := ∏ k : Fin K, w k
  refine ⟨C, c, hC_pos, Finset.prod_pos fun k _ ↦ hw_pos k, ?_⟩
  have hmap_single :
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin d) (Fin d) ℂ)).map
        (fun z : Fin d → ℂ ↦ (Real.sqrt C : ℂ) • z) =
      TauCeti.Probability.properComplexGaussianMeasure 0 ((C : ℂ) • 1) := by
    have haff := TauCeti.Probability.map_affine_properComplexGaussianMeasure (0 : Fin d → ℂ)
      Matrix.PosDef.one.posSemidef ((Real.sqrt C : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) 0
    have hlin : (fun z : Fin d → ℂ ↦
        ((Real.sqrt C : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ z + 0) =
        (fun z : Fin d → ℂ ↦ (Real.sqrt C : ℂ) • z) := by
      ext z i
      rw [Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct]
      refine (Finset.sum_eq_single i (fun j _ hij ↦ ?_)
        (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
      · rw [Matrix.smul_apply, Matrix.one_apply_ne hij.symm, smul_zero, zero_mul]
      · rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Pi.smul_apply,
          smul_eq_mul]
    have hcov : ((Real.sqrt C : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) * 1 *
        ((Real.sqrt C : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ = (C : ℂ) • 1 := by
      rw [Matrix.mul_one, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt hC_pos.le]
    rw [← hlin, ← hcov]
    simpa using haff
  have hmap_pi :
      (stdComplexGaussianMatrixMeasure d K).map (fun cols k ↦ (Real.sqrt C : ℂ) • cols k) =
        Measure.pi (fun _ : Fin K ↦
          TauCeti.Probability.properComplexGaussianMeasure 0 ((C : ℂ) • 1)) := by
    rw [stdComplexGaussianMatrixMeasure_def, complexGaussianMatrixMeasure_def]
    have (k : Fin K) : IsProbabilityMeasure
        ((TauCeti.Probability.properComplexGaussianMeasure 0
          (1 : Matrix (Fin d) (Fin d) ℂ)).map (fun z : Fin d → ℂ ↦ (Real.sqrt C : ℂ) • z)) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable _).aemeasurable).mpr
        inferInstance
    rw [Measure.pi_map_pi (fun _ ↦ by fun_prop)]
    exact congrArg Measure.pi (funext fun _ ↦ hmap_single)
  rw [hmap_pi, complexGaussianMatrixMeasure_def]
  have (k : Fin K) : IsFiniteMeasure (ENNReal.ofReal (w k) •
      TauCeti.Probability.properComplexGaussianMeasure 0
        ((C : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))) := ⟨by simp⟩
  have h1 : Measure.pi (fun k ↦ TauCeti.Probability.properComplexGaussianMeasure 0 (R k)) ≤
      Measure.pi (fun k ↦ ENNReal.ofReal (w k) •
        TauCeti.Probability.properComplexGaussianMeasure 0
          ((C : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))) :=
    measure_pi_mono (fun _ ↦ inferInstance)
      (fun k ↦ properComplexGaussianMeasure_le_smul_of_trace_le (hR k) hC_pos (hRC k))
  have h2 : Measure.pi (fun k ↦ ENNReal.ofReal (w k) •
        TauCeti.Probability.properComplexGaussianMeasure 0
          ((C : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))) =
      ENNReal.ofReal c • Measure.pi (fun _ : Fin K ↦
        TauCeti.Probability.properComplexGaussianMeasure 0
          ((C : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))) := by
    rw [measure_pi_smul _ (fun _ ↦ ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ (hw_pos k).le)]
  exact h1.trans_eq h2

/-! ### 2. Almost-sure full column rank -/

private lemma posDef_empty_fin (A : Matrix (Fin 0) (Fin 0) ℂ) : A.PosDef :=
  Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by ext i; exact Fin.elim0 i, fun x hx ↦ absurd (funext fun i ↦ Fin.elim0 i) hx⟩

private lemma posDef_conjTranspose_mul_self_iff_linearIndependent {d K : ℕ}
    (cols : Fin K → Fin d → ℂ) :
    ((colsToMatrix cols)ᴴ * colsToMatrix cols).PosDef ↔ LinearIndependent ℂ cols := by
  have hmulVec : ∀ x : Fin K → ℂ, (colsToMatrix cols) *ᵥ x = ∑ k : Fin K, x k • cols k := by
    intro x; ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hinj : Function.Injective (colsToMatrix cols).mulVec ↔ LinearIndependent ℂ cols := by
    change Function.Injective (colsToMatrix cols).mulVecLin ↔ _
    rw [injective_iff_map_eq_zero, Fintype.linearIndependent_iff]; simp [hmulVec, funext_iff]
  rw [← hinj]
  refine ⟨fun h x y hxy ↦ h.mulVec_injective ?_, Matrix.PosDef.conjTranspose_mul_self _⟩
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]

private lemma measurableSet_posDef {K : ℕ} :
    MeasurableSet {A : Matrix (Fin K) (Fin K) ℂ | A.PosDef} := by
  have heq : {A : Matrix (Fin K) (Fin K) ℂ | A.PosDef} =
      {A : Matrix (Fin K) (Fin K) ℂ | A.PosSemidef} ∩
        {A : Matrix (Fin K) (Fin K) ℂ | A.det ≠ 0} := by
    ext A; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨h.posSemidef, h.det_pos.ne'⟩, fun ⟨h1, h2⟩ ↦ h1.posDef_iff_det_ne_zero.mpr h2⟩
  rw [heq]
  exact isClosed_setOfPred_posSemidef.measurableSet.inter
    (isOpen_ne.preimage continuous_id.matrix_det).measurableSet

private lemma measurableSet_posDef_gram (d K : ℕ) :
    MeasurableSet {cols : Fin K → Fin d → ℂ |
      ((colsToMatrix cols)ᴴ * colsToMatrix cols).PosDef} :=
  measurableSet_posDef.preimage
    (continuous_colsToMatrix.matrix_conjTranspose.matrix_mul continuous_colsToMatrix).measurable

private lemma linearIndependent_snoc {d k : ℕ} {cols₀ : Fin k → Fin d → ℂ}
    (hcols₀ : LinearIndependent ℂ cols₀) {h : Fin d → ℂ}
    (hh : h ∉ Submodule.span ℂ (Set.range cols₀)) :
    LinearIndependent ℂ (Fin.snoc cols₀ h) := by
  rw [Fintype.linearIndependent_iff] at hcols₀ ⊢
  intro c hc
  rw [Fin.sum_univ_castSucc] at hc; simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
  have hck : c (Fin.last k) = 0 := by
    by_contra hne
    have hmem : ∑ i : Fin k, c i.castSucc • cols₀ i ∈ Submodule.span ℂ (Set.range cols₀) :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have heq : h = (-(c (Fin.last k))⁻¹) • ∑ i : Fin k, c i.castSucc • cols₀ i := by
      have h1 : c (Fin.last k) • h = -∑ i : Fin k, c i.castSucc • cols₀ i :=
        eq_neg_of_add_eq_zero_right hc
      calc h = ((c (Fin.last k))⁻¹ * c (Fin.last k)) • h := by rw [inv_mul_cancel₀ hne, one_smul]
        _ = (c (Fin.last k))⁻¹ • (c (Fin.last k) • h) := mul_smul _ _ _
        _ = (-(c (Fin.last k))⁻¹) • ∑ i : Fin k, c i.castSucc • cols₀ i := by
            rw [h1, smul_neg, neg_smul]
    exact hh (heq ▸ Submodule.smul_mem _ (-(c (Fin.last k))⁻¹) hmem)
  rw [hck, zero_smul, add_zero] at hc
  exact Fin.lastCases hck (hcols₀ (fun i ↦ c i.castSucc) hc)

private lemma properComplexGaussianMeasure_span_eq_zero {d k : ℕ} (hkd : k < d)
    (cols₀ : Fin k → Fin d → ℂ) :
    TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin d) (Fin d) ℂ)
      (Submodule.span ℂ (Set.range cols₀) : Set (Fin d → ℂ)) = 0 := by
  let W : Submodule ℂ (Fin d → ℂ) := Submodule.span ℂ (Set.range cols₀)
  have hfin : Module.finrank ℂ W ≤ k :=
    (finrank_range_le_card (R := ℂ) cols₀).trans_eq (Fintype.card_fin k)
  have hne_top : W ≠ ⊤ := fun htop ↦ by
    have hd : Module.finrank ℂ W = d := by rw [htop, finrank_top, Module.finrank_fin_fun]
    omega
  have hne_top_real : W.restrictScalars ℝ ≠ ⊤ := fun htop ↦ hne_top <| by
    ext x; simp only [Submodule.mem_top, iff_true]
    have hx : x ∈ W.restrictScalars ℝ := by rw [htop]; exact Submodule.mem_top
    exact hx
  have hac : TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin d) (Fin d) ℂ) ≪
      volume := by
    rw [TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0 Matrix.PosDef.one]
    exact withDensity_absolutelyContinuous _ _
  exact hac (Measure.addHaar_submodule volume (W.restrictScalars ℝ) hne_top_real)

private def snocMeasurableEquiv (d k : ℕ) :
    (Fin k → Fin d → ℂ) × (Fin d → ℂ) ≃ᵐ (Fin (k + 1) → Fin d → ℂ) :=
  MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ (Fin d → ℂ)) (Fin.last k)).symm

private lemma snocMeasurableEquiv_apply {d k : ℕ} (p : (Fin k → Fin d → ℂ) × (Fin d → ℂ)) :
    snocMeasurableEquiv d k p = Fin.snoc p.1 p.2 := by
  change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ (Fin d → ℂ))
    (Fin.last k)).symm p.swap = Fin.snoc p.1 p.2
  rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
  exact Fin.insertNth_last' p.2 p.1

private lemma measurePreserving_snocMeasurableEquiv (d k : ℕ) :
    MeasurePreserving (snocMeasurableEquiv d k)
      ((stdComplexGaussianMatrixMeasure d k).prod
        (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin d) (Fin d) ℂ)))
      (stdComplexGaussianMatrixMeasure d (k + 1)) :=
  (measurePreserving_piFinSuccAbove
    (fun _ : Fin (k + 1) ↦
      TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin d) (Fin d) ℂ))
    (Fin.last k)).symm.comp Measure.measurePreserving_swap

/-- Under the standard complex Gaussian matrix measure, the Gram matrix `Hᴴ * H` is almost
surely positive definite whenever `K ≤ d`. -/
theorem ae_posDef_gram_stdComplexGaussianMatrixMeasure {d K : ℕ} (hKd : K ≤ d) :
    ∀ᵐ cols ∂stdComplexGaussianMatrixMeasure d K,
      ((colsToMatrix cols)ᴴ * colsToMatrix cols).PosDef := by
  induction K with
  | zero => exact Filter.Eventually.of_forall fun _ ↦ posDef_empty_fin _
  | succ k ih =>
      have hk_le : k ≤ d := Nat.le_of_succ_le hKd
      have hk_lt : k < d := Nat.lt_of_succ_le hKd
      have hmp := measurePreserving_snocMeasurableEquiv d k
      rw [← hmp.map_eq,
        ae_map_iff hmp.measurable.aemeasurable (measurableSet_posDef_gram d (k + 1))]
      simp_rw [snocMeasurableEquiv_apply]
      let bad : Set ((Fin k → Fin d → ℂ) × (Fin d → ℂ)) :=
        {p | ¬ ((colsToMatrix (Fin.snoc (α := fun _ ↦ (Fin d → ℂ)) p.1 p.2))ᴴ *
          colsToMatrix (Fin.snoc (α := fun _ ↦ (Fin d → ℂ)) p.1 p.2)).PosDef}
      have hbad_meas : MeasurableSet bad := by
        have hcomp : Measurable (fun p : (Fin k → Fin d → ℂ) × (Fin d → ℂ) ↦
            Fin.snoc (α := fun _ ↦ (Fin d → ℂ)) p.1 p.2) := by
          have heq : (fun p : (Fin k → Fin d → ℂ) × (Fin d → ℂ) ↦
              Fin.snoc (α := fun _ ↦ (Fin d → ℂ)) p.1 p.2) =
              snocMeasurableEquiv d k := funext fun p ↦ (snocMeasurableEquiv_apply p).symm
          exact heq ▸ hmp.measurable
        exact (measurableSet_posDef_gram d (k + 1)).compl.preimage hcomp
      change ((stdComplexGaussianMatrixMeasure d k).prod
        (TauCeti.Probability.properComplexGaussianMeasure 0
          (1 : Matrix (Fin d) (Fin d) ℂ))) bad = 0
      rw [Measure.measure_prod_null hbad_meas]
      filter_upwards [ih hk_le] with cols₀ hcols₀
      have hli₀ : LinearIndependent ℂ cols₀ :=
        (posDef_conjTranspose_mul_self_iff_linearIndependent cols₀).mp hcols₀
      have hsub : Prod.mk cols₀ ⁻¹' bad ⊆
          (Submodule.span ℂ (Set.range cols₀) : Set (Fin d → ℂ)) := by
        intro h hh
        simp only [Set.mem_preimage, bad, Set.mem_ofPred_eq] at hh
        by_contra hnot
        exact hh ((posDef_conjTranspose_mul_self_iff_linearIndependent _).mpr
          (linearIndependent_snoc hli₀ hnot))
      exact measure_mono_null hsub (properComplexGaussianMeasure_span_eq_zero hk_lt cols₀)

/-- Under a complex Gaussian column-matrix measure with positive-definite column covariances,
the Gram matrix `Hᴴ * H` is almost surely positive definite whenever `K ≤ d`. -/
theorem ae_posDef_gram_complexGaussianMatrixMeasure {d K : ℕ} (hKd : K ≤ d)
    {R : Fin K → Matrix (Fin d) (Fin d) ℂ} (hR : ∀ k, (R k).PosDef) :
    ∀ᵐ cols ∂complexGaussianMatrixMeasure d K R,
      ((colsToMatrix cols)ᴴ * colsToMatrix cols).PosDef := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hK0 : K = 0 := Nat.le_zero.mp hKd
    subst hK0; exact Filter.Eventually.of_forall fun _ ↦ posDef_empty_fin _
  · obtain ⟨C, c, hC_pos, _, hdom⟩ := complexGaussianMatrixMeasure_le_std_smul hd hR
    let N : Set (Fin K → Fin d → ℂ) :=
      {cols | ¬ ((colsToMatrix cols)ᴴ * colsToMatrix cols).PosDef}
    have hN_meas : MeasurableSet N := (measurableSet_posDef_gram d K).compl
    let scale : (Fin K → Fin d → ℂ) → (Fin K → Fin d → ℂ) :=
      fun cols k ↦ (Real.sqrt C : ℂ) • cols k
    have hscale_meas : Measurable scale :=
      measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k).const_smul (Real.sqrt C : ℂ)
    have hpre : scale ⁻¹' N ⊆ N := by
      intro cols hcols hpos; apply hcols
      rw [posDef_conjTranspose_mul_self_iff_linearIndependent] at hpos ⊢
      exact hpos.units_smul fun _ ↦
        Units.mk0 _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hC_pos).ne')
    have hmap_null : ((stdComplexGaussianMatrixMeasure d K).map scale) N = 0 := by
      rw [Measure.map_apply hscale_meas hN_meas]
      exact measure_mono_null hpre (ae_iff.mp (ae_posDef_gram_stdComplexGaussianMatrixMeasure hKd))
    change complexGaussianMatrixMeasure d K R N = 0
    have hdom_eval := Measure.le_iff.mp hdom N hN_meas
    rw [smul_apply, hmap_null, smul_zero] at hdom_eval
    exact le_antisymm hdom_eval bot_le

/-! ### 3. Frobenius norm squared and Gamma tail bounds -/

/-- Squared Frobenius norm $\sum_{k, i} \|H_{i, k}\|^2$ of a column-indexed complex matrix. -/
def frobNormSq {d K : ℕ} (cols : Fin K → Fin d → ℂ) : ℝ :=
  ∑ k : Fin K, ∑ i : Fin d, ‖cols k i‖ ^ 2

/-- Definitional unfolding of `frobNormSq`. -/
theorem frobNormSq_def {d K : ℕ} (cols : Fin K → Fin d → ℂ) :
    frobNormSq cols = ∑ k : Fin K, ∑ i : Fin d, ‖cols k i‖ ^ 2 := rfl

/-- `frobNormSq` is nonnegative. -/
theorem frobNormSq_nonneg {d K : ℕ} (cols : Fin K → Fin d → ℂ) : 0 ≤ frobNormSq cols :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `frobNormSq` is continuous. -/
@[fun_prop]
theorem continuous_frobNormSq {d K : ℕ} : Continuous (frobNormSq (d := d) (K := K)) := by
  unfold frobNormSq
  fun_prop

/-- `frobNormSq` is Borel measurable. -/
@[fun_prop]
theorem measurable_frobNormSq {d K : ℕ} : Measurable (frobNormSq (d := d) (K := K)) :=
  continuous_frobNormSq.measurable

/-- The squared Frobenius norm equals the real part of the trace of the Gram matrix `Hᴴ * H`. -/
theorem frobNormSq_eq_trace_gram {d K : ℕ} (cols : Fin K → Fin d → ℂ) :
    frobNormSq cols = ((colsToMatrix cols)ᴴ * colsToMatrix cols).trace.re := by
  rw [frobNormSq_def, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.conjTranspose_apply, colsToMatrix_apply, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma indepFun_norm_sq_sum_of_notMem {d : ℕ} {i : Fin d} {S : Finset (Fin d)}
    (hi : i ∉ S) :
    IndepFun (fun z : Fin d → ℂ ↦ ‖z i‖ ^ 2) (fun z : Fin d → ℂ ↦ ∑ j ∈ S, ‖z j‖ ^ 2)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin d) (Fin d) ℂ)) := by
  classical
  let A : Matrix (Fin 2) (Fin d ⊕ Fin d) ℝ := Matrix.of fun r u ↦
    if r = 0 then (if u = Sum.inl i then 1 else 0) else (if u = Sum.inr i then 1 else 0)
  let B : Matrix (S ⊕ S) (Fin d ⊕ Fin d) ℝ := Matrix.of fun c u ↦
    match c with
    | Sum.inl j => if u = Sum.inl j.1 then 1 else 0
    | Sum.inr j => if u = Sum.inr j.1 then 1 else 0
  let C_real := TauCeti.Probability.complexGaussianRealCovariance
    (1 : Matrix (Fin d) (Fin d) ℂ)
  have hC_pos : C_real.PosSemidef :=
    (TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff _).mpr
      Matrix.PosDef.one.posSemidef
  have hC_eq : C_real = (2⁻¹ : ℝ) • (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) := by
    ext (a | a) (b | b) <;>
      by_cases hab : a = b <;>
      simp [C_real, hab, TauCeti.Probability.complexGaussianRealCovariance_inl_inl,
        TauCeti.Probability.complexGaussianRealCovariance_inl_inr,
        TauCeti.Probability.complexGaussianRealCovariance_inr_inl,
        TauCeti.Probability.complexGaussianRealCovariance_inr_inr, div_eq_mul_inv]
  have hcross : A * C_real * Bᵀ = 0 := by
    rw [hC_eq, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_eq_zero]
    right
    ext r c
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hA_or : u = Sum.inl i ∨ u = Sum.inr i ∨ A r u = 0 := by
      fin_cases r
      · by_cases hu : u = Sum.inl i
        · exact Or.inl hu
        · exact Or.inr (Or.inr (by simp [A, hu]))
      · by_cases hu : u = Sum.inr i
        · exact Or.inr (Or.inl hu)
        · exact Or.inr (Or.inr (by simp [A, hu]))
    rcases hA_or with rfl | rfl | hA0
    · suffices (Bᵀ) (Sum.inl i) c = 0 by rw [this, mul_zero]
      rcases c with ⟨j, hj⟩ | ⟨j, hj⟩
      · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
        simp [B, Matrix.transpose_apply, hij]
      · simp [B, Matrix.transpose_apply]
    · suffices (Bᵀ) (Sum.inr i) c = 0 by rw [this, mul_zero]
      rcases c with ⟨j, hj⟩ | ⟨j, hj⟩
      · simp [B, Matrix.transpose_apply]
      · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
        simp [B, Matrix.transpose_apply, hij]
    · rw [hA0, zero_mul]
  have hind_real :=
    (TauCeti.Probability.indepFun_matrix_multivariateGaussian_iff 0 hC_pos A B).mpr hcross
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ v 0 ^ 2 + v 1 ^ 2
  let ψ : EuclideanSpace ℝ (S ⊕ S) → ℝ :=
    fun w ↦ ∑ j : S, (w (Sum.inl j) ^ 2 + w (Sum.inr j) ^ 2)
  have hind_comp := hind_real.comp (by fun_prop : Measurable φ) (by fun_prop : Measurable ψ)
  have hφ : ∀ x : EuclideanSpace ℝ (Fin d ⊕ Fin d),
      φ (A.toEuclideanLin x) = ‖(TauCeti.complexToRealEuclidean (Fin d)).symm x i‖ ^ 2 := fun x ↦ by
    have h0 : A.toEuclideanLin x 0 = x (Sum.inl i) := by
      simp [A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have h1 : A.toEuclideanLin x 1 = x (Sum.inr i) := by
      simp [A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    simp only [φ, h0, h1, Complex.sq_norm, Complex.normSq_apply,
      TauCeti.complexToRealEuclidean_symm_apply_re,
      TauCeti.complexToRealEuclidean_symm_apply_im, ← pow_two]
  have hψ : ∀ x : EuclideanSpace ℝ (Fin d ⊕ Fin d),
      ψ (B.toEuclideanLin x) =
        ∑ j ∈ S, ‖(TauCeti.complexToRealEuclidean (Fin d)).symm x j‖ ^ 2 := fun x ↦ by
    simp only [ψ]
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h0 : B.toEuclideanLin x (Sum.inl j) = x (Sum.inl j.1) := by
      simp [B, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have h1 : B.toEuclideanLin x (Sum.inr j) = x (Sum.inr j.1) := by
      simp [B, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    simp only [h0, h1, Complex.sq_norm, Complex.normSq_apply,
      TauCeti.complexToRealEuclidean_symm_apply_re,
      TauCeti.complexToRealEuclidean_symm_apply_im, ← pow_two]
  let e := TauCeti.complexToRealEuclidean (Fin d)
  have hmp : MeasurePreserving e.symm (multivariateGaussian 0 C_real)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin d) (Fin d) ℂ)) := by
    refine ⟨e.symm.continuous.measurable, ?_⟩
    rw [TauCeti.Probability.properComplexGaussianMeasure_def]
    simp [e, C_real]
  have hind_transfer : IndepFun
      (fun z : Fin d → ℂ ↦ φ (A.toEuclideanLin (e z)))
      (fun z : Fin d → ℂ ↦ ψ (B.toEuclideanLin (e z)))
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin d) (Fin d) ℂ)) := by
    rw [← hmp.map_eq]
    have hpair : IdentDistrib
        (fun x : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦
          (φ (A.toEuclideanLin x), ψ (B.toEuclideanLin x)))
        (fun z : Fin d → ℂ ↦ (φ (A.toEuclideanLin (e z)), ψ (B.toEuclideanLin (e z))))
        (multivariateGaussian 0 C_real)
        ((multivariateGaussian 0 C_real).map e.symm) := by
      refine ⟨(by fun_prop : Measurable _).aemeasurable,
        (by fun_prop : Measurable _).aemeasurable, ?_⟩
      rw [Measure.map_map (by fun_prop) e.symm.continuous.measurable]
      congr 1
      ext x <;> simp [e]
    exact indepFun_of_identDistrib_pair hind_comp hpair
  refine hind_transfer.congr (Filter.Eventually.of_forall fun z ↦ ?_)
    (Filter.Eventually.of_forall fun z ↦ ?_)
  · simpa [e] using hφ (e z)
  · simpa [e] using hψ (e z)

/-- On any nonempty subset `S ⊆ Fin d`, the partial sum $\sum_{i \in S} \|z_i\|^2$ of a standard
proper complex Gaussian vector has law $\mathrm{Gamma}(|S|, 1)$. -/
theorem hasLaw_sum_norm_sq_properComplexGaussianMeasure {d : ℕ}
    (S : Finset (Fin d)) (hS : S.Nonempty) :
    HasLaw (fun z : Fin d → ℂ ↦ ∑ i ∈ S, ‖z i‖ ^ 2)
      (gammaMeasure (S.card : ℝ) 1)
      (TauCeti.Probability.properComplexGaussianMeasure 0 1) := by
  have hsingle : ∀ j : Fin d, HasLaw (fun z : Fin d → ℂ ↦ ‖z j‖ ^ 2) (gammaMeasure 1 1)
      (TauCeti.Probability.properComplexGaussianMeasure 0 1) := fun j ↦
    ⟨(by fun_prop : Measurable _).aemeasurable, by
      simpa [expMeasure] using TauCeti.Probability.map_norm_sq_sub_eval_properComplexGaussianMeasure
        (0 : Fin d → ℂ) Matrix.PosDef.one.posSemidef j⟩
  induction S using Finset.induction_on with
  | empty => exact absurd rfl (Finset.nonempty_iff_ne_empty.mp hS)
  | insert i S hi ih =>
      rcases S.eq_empty_or_nonempty with rfl | hS_ne
      · have heq : (fun z : Fin d → ℂ ↦ ∑ j ∈ insert i (∅ : Finset (Fin d)), ‖z j‖ ^ 2) =
            fun z ↦ ‖z i‖ ^ 2 := by ext z; simp
        have hcard1 : (insert i (∅ : Finset (Fin d))).card = 1 := by simp
        rw [hcard1, Nat.cast_one, heq]; exact hsingle i
      · have hcard_pos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
        have : IsProbabilityMeasure (gammaMeasure (1 : ℝ) 1) :=
          isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
        have : IsProbabilityMeasure (gammaMeasure (S.card : ℝ) 1) :=
          isProbabilityMeasure_gammaMeasure hcard_pos zero_lt_one
        have hadd := (indepFun_norm_sq_sum_of_notMem hi).hasLaw_add (hsingle i) (ih hS_ne)
        rw [TauCeti.Probability.gammaMeasure_conv_gammaMeasure zero_lt_one hcard_pos zero_lt_one]
          at hadd
        have hsum_eq : (fun z : Fin d → ℂ ↦ ∑ j ∈ insert i S, ‖z j‖ ^ 2) =
            (fun z : Fin d → ℂ ↦ ‖z i‖ ^ 2 + ∑ j ∈ S, ‖z j‖ ^ 2) :=
          funext fun z ↦ Finset.sum_insert hi
        have hcard_eq : (1 : ℝ) + (S.card : ℝ) = ((insert i S).card : ℝ) := by
          rw [Finset.card_insert_of_notMem hi, Nat.cast_add_one, add_comm]
        rwa [hsum_eq, ← hcard_eq]

/-- Under the standard complex Gaussian column-matrix measure with `1 ≤ d` and `1 ≤ K`, the
squared Frobenius norm has law $\mathrm{Gamma}(dK, 1)$. -/
theorem hasLaw_frobNormSq_stdComplexGaussianMatrixMeasure {d K : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K) :
    HasLaw (frobNormSq (d := d) (K := K))
      (gammaMeasure ((d * K : ℕ) : ℝ) 1)
      (stdComplexGaussianMatrixMeasure d K) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hK_ne : (Finset.univ : Finset (Fin K)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩
  let colNormSq : (Fin d → ℂ) → ℝ := fun z ↦ ∑ i : Fin d, ‖z i‖ ^ 2
  have hind : iIndepFun (fun k (cols : Fin K → Fin d → ℂ) ↦ colNormSq (cols k))
      (stdComplexGaussianMatrixMeasure d K) := by
    rw [stdComplexGaussianMatrixMeasure_def, complexGaussianMatrixMeasure_def]
    exact iIndepFun_pi fun _ ↦ (by unfold colNormSq; fun_prop : Measurable colNormSq).aemeasurable
  have hlaw_col : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      HasLaw (fun cols : Fin K → Fin d → ℂ ↦ colNormSq (cols k))
        (gammaMeasure (d : ℝ) 1) (stdComplexGaussianMatrixMeasure d K) := fun k _ ↦ by
    have hsingle := hasLaw_sum_norm_sq_properComplexGaussianMeasure
      (Finset.univ : Finset (Fin d)) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
    rw [Finset.card_univ, Fintype.card_fin] at hsingle
    exact hsingle.comp ⟨(measurable_pi_apply k).aemeasurable, (measurePreserving_eval _ k).map_eq⟩
  have hsum := hind.hasLaw_sum_gammaMeasure zero_lt_one hK_ne (fun _ _ ↦ hd_pos) hlaw_col
  have hcard : (∑ _ ∈ (Finset.univ : Finset (Fin K)), (d : ℝ)) = ((d * K : ℕ) : ℝ) := by
    simp [Nat.cast_mul, mul_comm]
  rwa [hcard] at hsum

/-- Upper tail bound on the lower half-line probability of $\mathrm{Gamma}(m, 1)$ for `1 ≤ m` and
`0 ≤ u`: $\mathbb{P}(X \le u) \le u^m / m!$. -/
theorem gammaMeasure_Iic_le_pow_div_factorial {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu : 0 ≤ u) :
    (gammaMeasure (m : ℝ) 1).real (Set.Iic u) ≤ u ^ m / (m.factorial : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hm_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hcast_sub : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
  rw [TauCeti.Probability.measureReal_Iic_gammaMeasure hm_pos zero_lt_one u, one_mul,
    TauCeti.regularizedGamma_eq_div, TauCeti.lowerIncompleteGamma_eq_integral hu,
    Nat.cast_succ, Real.Gamma_nat_eq_factorial]
  simp_rw [add_sub_cancel_right, Real.rpow_natCast]
  have hint_le : (∫ t in (0 : ℝ)..u, t ^ n * Real.exp (-t)) ≤ ∫ t in (0 : ℝ)..u, t ^ n := by
    refine intervalIntegral.integral_mono_on hu
      (by simpa [hcast_sub, Real.rpow_natCast] using
        TauCeti.intervalIntegrable_rpow_mul_exp_neg (p := ((n + 1 : ℕ) : ℝ) - 1) (by linarith) 0 u)
      (intervalIntegral.intervalIntegrable_pow n) fun t ht ↦ ?_
    exact mul_le_of_le_one_right (pow_nonneg ht.1 n) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1))
  have hpow_int : (∫ t in (0 : ℝ)..u, t ^ n) = u ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
    rw [integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.cast_succ]
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  calc (∫ t in (0 : ℝ)..u, t ^ n * Real.exp (-t)) / (n.factorial : ℝ)
      ≤ (u ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) / (n.factorial : ℝ) := by
        rw [← hpow_int]; exact div_le_div_of_nonneg_right hint_le hfac_pos.le
    _ = u ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, div_div, mul_comm]

/-- Lower small-ball bound on the lower half-line probability of $\mathrm{Gamma}(m, 1)$ for `1 ≤ m`
and `0 ≤ u ≤ 1`: $e^{-1} u^m / m! \le \mathbb{P}(X \le u)$. -/
theorem pow_div_factorial_le_gammaMeasure_Iic {m : ℕ} (hm : 1 ≤ m) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp (-1) * u ^ m / (m.factorial : ℝ) ≤ (gammaMeasure (m : ℝ) 1).real (Set.Iic u) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hm_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hcast_sub : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
  rw [TauCeti.Probability.measureReal_Iic_gammaMeasure hm_pos zero_lt_one u, one_mul,
    TauCeti.regularizedGamma_eq_div, TauCeti.lowerIncompleteGamma_eq_integral hu0,
    Nat.cast_succ, Real.Gamma_nat_eq_factorial]
  simp_rw [add_sub_cancel_right, Real.rpow_natCast]
  have hle_int : (∫ t in (0 : ℝ)..u, Real.exp (-1) * t ^ n) ≤
      ∫ t in (0 : ℝ)..u, t ^ n * Real.exp (-t) := by
    refine intervalIntegral.integral_mono_on hu0
      ((intervalIntegral.intervalIntegrable_pow n).const_mul (Real.exp (-1)))
      (by simpa [hcast_sub, Real.rpow_natCast] using
        TauCeti.intervalIntegrable_rpow_mul_exp_neg (p := ((n + 1 : ℕ) : ℝ) - 1) (by linarith) 0 u)
      fun t ht ↦ ?_
    rw [mul_comm (Real.exp (-1))]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (ht.2.trans hu1))) (pow_nonneg ht.1 n)
  have hpow_int : (∫ t in (0 : ℝ)..u, Real.exp (-1) * t ^ n) =
      Real.exp (-1) * (u ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
    rw [intervalIntegral.integral_const_mul, integral_pow,
      zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.cast_succ]
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  calc Real.exp (-1) * u ^ (n + 1) / ((n + 1).factorial : ℝ)
      = (Real.exp (-1) * (u ^ (n + 1) / ((n + 1 : ℕ) : ℝ))) / (n.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]; field_simp
    _ ≤ (∫ t in (0 : ℝ)..u, t ^ n * Real.exp (-t)) / (n.factorial : ℝ) := by
        rw [← hpow_int]; exact div_le_div_of_nonneg_right hle_int hfac_pos.le

/-! ### 4. Gamma log-moment and Wishart log-determinant expectation -/

/-- The natural logarithm is integrable under $\mathrm{Gamma}(k, 1)$ for every `1 ≤ k`. -/
theorem integrable_log_gammaMeasure {k : ℕ} (hk : 1 ≤ k) :
    Integrable Real.log (gammaMeasure (k : ℝ) 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hmem : MemLp Real.log 1 (gammaMeasure (k : ℝ) 1) := by
    apply memLp_of_mem_interior_integrableExpSet
    apply interior_mono (s := Set.Ioi (-1 : ℝ))
    · intro t ht
      rw [integrableExpSet]
      have ht_gt : -(k : ℝ) < t := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith [Set.mem_Ioi.mp ht]
      refine ((TauCeti.Probability.integrable_rpow_gammaMeasure_iff hk_pos zero_lt_one t).2
        ht_gt).congr ?_
      filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (k : ℝ) 1] with x hx
      rw [Real.rpow_def_of_pos hx]; congr 1; ring
    · simp
  exact memLp_one_iff_integrable.mp hmem

private lemma integrableOn_pow_mul_log_mul_exp_neg (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * Real.log x * Real.exp (-x)) (Set.Ioi 0) := by
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hint := (TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi
    hn_pos zero_lt_one Real.log).mp (integrable_log_gammaMeasure (Nat.succ_le_succ (Nat.zero_le n)))
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne'
  refine IntegrableOn.congr_fun (hint.const_mul (n.factorial : ℝ)) (fun x _ ↦ ?_) measurableSet_Ioi
  rw [smul_eq_mul, Real.one_rpow, Nat.cast_succ, Real.Gamma_nat_eq_factorial,
    add_sub_cancel_right, Real.rpow_natCast]
  field_simp

private lemma integral_pow_mul_exp_neg_Ioi (n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-x) = (n.factorial : ℝ) := by
  have hgam := Real.Gamma_eq_integral (Nat.cast_pos.mpr (Nat.succ_pos n) : (0 : ℝ) < ↑(n + 1))
  simp_rw [Nat.cast_succ, Real.Gamma_nat_eq_factorial, add_sub_cancel_right,
    Real.rpow_natCast] at hgam
  rw [hgam]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ mul_comm _ _

private lemma tendsto_pow_mul_log_mul_exp_neg_atTop (n : ℕ) :
    Filter.Tendsto (fun x : ℝ ↦ x ^ (n + 1) * Real.log x * Real.exp (-x))
      Filter.atTop (𝓝 0) := by
  refine squeeze_zero' (g := fun x : ℝ ↦ x ^ (n + 2) * Real.exp (-x)) ?_ ?_
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n + 2))
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    exact mul_nonneg (mul_nonneg (pow_nonneg (zero_lt_one.trans_le hx).le _) (Real.log_nonneg hx))
      (Real.exp_pos _).le
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := zero_lt_one.trans_le hx
    have hlog : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx_pos).trans (by linarith)
    calc x ^ (n + 1) * Real.log x * Real.exp (-x)
        ≤ x ^ (n + 1) * x * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog (pow_nonneg hx_pos.le _)) (Real.exp_pos _).le
      _ = x ^ (n + 2) * Real.exp (-x) := by ring

private lemma integral_pow_mul_log_mul_exp_neg_succ (n : ℕ) :
    (∫ x in Set.Ioi (0 : ℝ), x ^ (n + 1) * Real.log x * Real.exp (-x)) =
      (n + 1 : ℝ) * (∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.log x * Real.exp (-x)) +
        (n.factorial : ℝ) := by
  let f : ℝ → ℝ := fun x ↦ x ^ (n + 1) * Real.log x * Real.exp (-x)
  let g₁ : ℝ → ℝ := fun x ↦ (n + 1 : ℝ) * (x ^ n * Real.log x * Real.exp (-x))
  let g₂ : ℝ → ℝ := fun x ↦ x ^ n * Real.exp (-x)
  let g₃ : ℝ → ℝ := fun x ↦ x ^ (n + 1) * Real.log x * Real.exp (-x)
  have hf_cont : Continuous f := by
    have heq : f = fun x : ℝ ↦ x ^ n * (x * Real.log x) * Real.exp (-x) := by
      ext x; simp only [f]; ring
    rw [heq]
    exact ((continuous_pow n).mul Real.continuous_mul_log).mul
      (Real.continuous_exp.comp continuous_neg)
  have hf_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (g₁ x + g₂ x - g₃ x) x := by
    intro x hx
    have hx_pos : 0 < x := hx
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (n + 1)) ((n + 1 : ℝ) * x ^ n) x := by
      simpa using hasDerivAt_pow (n + 1) x
    have h2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx_pos.ne'
    have h3 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    refine ((h1.mul h2).mul h3).congr_deriv ?_
    have hxpow : x ^ (n + 1) * x⁻¹ = x ^ n := by
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ hx_pos.ne', mul_one]
    simp only [g₁, g₂, g₃]
    calc (((n + 1 : ℝ) * x ^ n) * Real.log x + x ^ (n + 1) * x⁻¹) * Real.exp (-x) +
            (x ^ (n + 1) * Real.log x) * (-Real.exp (-x))
        = ((n + 1 : ℝ) * x ^ n * Real.log x + x ^ n) * Real.exp (-x) -
            x ^ (n + 1) * Real.log x * Real.exp (-x) := by rw [hxpow]; ring
      _ = (n + 1 : ℝ) * (x ^ n * Real.log x * Real.exp (-x)) +
            x ^ n * Real.exp (-x) - x ^ (n + 1) * Real.log x * Real.exp (-x) := by ring
  have hg₁ : IntegrableOn g₁ (Set.Ioi 0) :=
    (integrableOn_pow_mul_log_mul_exp_neg n).const_mul (n + 1 : ℝ)
  have hg₂ : IntegrableOn g₂ (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun (Real.GammaIntegral_convergent
      (Nat.cast_pos.mpr (Nat.succ_pos n))) (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only [g₂]
    rw [Nat.cast_succ, add_sub_cancel_right, Real.rpow_natCast, mul_comm]
  have hg₃ : IntegrableOn g₃ (Set.Ioi 0) := integrableOn_pow_mul_log_mul_exp_neg (n + 1)
  have hg₁₂ : IntegrableOn (fun x ↦ g₁ x + g₂ x) (Set.Ioi 0) := hg₁.add hg₂
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hf_cont.continuousWithinAt
    hf_deriv (hg₁₂.sub hg₃) (tendsto_pow_mul_log_mul_exp_neg_atTop n)
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0, sub_zero, integral_sub hg₁₂ hg₃, integral_add hg₁ hg₂,
    integral_const_mul, integral_pow_mul_exp_neg_Ioi n] at hftc
  linarith

private lemma integral_pow_mul_log_mul_exp_neg_div_factorial (n : ℕ) :
    (∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.log x * Real.exp (-x)) / (n.factorial : ℝ) =
      (∑ a ∈ Finset.Icc 1 n, (1 / (a : ℝ))) - Real.eulerMascheroniConstant := by
  induction n with
  | zero =>
      simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one,
        Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, zero_sub]
      rw [Real.eulerMascheroniConstant_eq_neg_integral_log, neg_neg]
  | succ n ih =>
      have hfac_n : (n.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne'
      have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
      have hstep :
          (∫ x in Set.Ioi (0 : ℝ), x ^ (n + 1) * Real.log x * Real.exp (-x)) /
            ((n + 1).factorial : ℝ) =
          (∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.log x * Real.exp (-x)) / (n.factorial : ℝ) +
            1 / ((n + 1 : ℕ) : ℝ) := by
        rw [integral_pow_mul_log_mul_exp_neg_succ n, Nat.factorial_succ, Nat.cast_mul,
          Nat.cast_succ]
        field_simp
      have hicc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotMem : n + 1 ∉ Finset.Icc 1 n := by simp only [Finset.mem_Icc]; omega
      rw [hstep, ih, hicc, Finset.sum_insert hnotMem]
      ring

/-- The expected natural logarithm under $\mathrm{Gamma}(k, 1)$ is
$\sum_{a=1}^{k-1} a^{-1} - \gamma$ for every `1 ≤ k`. -/
theorem integral_log_gammaMeasure {k : ℕ} (hk : 1 ≤ k) :
    ∫ x, Real.log x ∂gammaMeasure (k : ℝ) 1 =
      (∑ a ∈ Finset.Icc 1 (k - 1), (1 / (a : ℝ))) - Real.eulerMascheroniConstant := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hn_pos zero_lt_one Real.log,
    Nat.add_sub_cancel]
  have hrew : (∫ x in Set.Ioi (0 : ℝ),
        ((1 : ℝ) ^ ((n + 1 : ℕ) : ℝ) / Real.Gamma ((n + 1 : ℕ) : ℝ) *
          x ^ (((n + 1 : ℕ) : ℝ) - 1) * Real.exp (-(1 * x))) • Real.log x) =
      (∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.log x * Real.exp (-x)) / (n.factorial : ℝ) := by
    rw [← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [smul_eq_mul, Real.one_rpow, Nat.cast_succ, Real.Gamma_nat_eq_factorial,
      add_sub_cancel_right, Real.rpow_natCast, one_mul]
    ring
  rw [hrew, integral_pow_mul_log_mul_exp_neg_div_factorial n]

/-- The squared Frobenius norm is integrable under any complex Gaussian column-matrix measure
with positive-definite column covariances. -/
theorem integrable_frobNormSq_complexGaussianMatrixMeasure {d K : ℕ}
    {R : Fin K → Matrix (Fin d) (Fin d) ℂ} (hR : ∀ k, (R k).PosDef) :
    Integrable (frobNormSq (d := d) (K := K)) (complexGaussianMatrixMeasure d K R) := by
  unfold frobNormSq
  refine integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun i _ ↦ ?_
  have hcol : Integrable (fun z : Fin d → ℂ ↦ ‖z i‖ ^ 2)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (R k)) := by
    have hlaw := ProbabilityTheory.HasLaw.norm_sq_sub_eval_properComplexGaussianMeasure
      (HasLaw.id (μ := TauCeti.Probability.properComplexGaussianMeasure 0 (R k)))
      (hR k).posSemidef i
    have hdiag : 0 < ((R k) i i).re := (Complex.pos_iff.mp (hR k).diag_pos).1
    have hlaw' : HasLaw (fun z : Fin d → ℂ ↦ ‖z i‖ ^ 2)
        (gammaMeasure 1 (((R k) i i).re)⁻¹)
        (TauCeti.Probability.properComplexGaussianMeasure 0 (R k)) := by
      have heq : (expMeasure (1 : ℝ)).map (fun x : ℝ ↦ ((R k) i i).re * x) =
          gammaMeasure 1 (((R k) i i).re)⁻¹ := by
        rw [expMeasure, TauCeti.Probability.gammaMeasure_map_const_mul hdiag, one_div]
      simpa [sub_zero, heq] using hlaw
    have hid : Integrable (fun x : ℝ ↦ x) (gammaMeasure 1 (((R k) i i).re)⁻¹) := by
      simpa using TauCeti.Probability.integrable_pow_gammaMeasure zero_lt_one
        (inv_pos.mpr hdiag) 1
    exact hlaw'.integrable_fun_comp hid
  have hmp : MeasurePreserving (Function.eval k : (Fin K → Fin d → ℂ) → Fin d → ℂ)
      (complexGaussianMatrixMeasure d K R)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (R k)) := by
    rw [complexGaussianMatrixMeasure_def]
    exact measurePreserving_eval _ k
  exact hmp.integrable_comp_of_integrable hcol

private def schurProjQuadForm {d k : ℕ} (cols₀ : Fin k → Fin d → ℂ) (h : Fin d → ℂ) : ℝ :=
  (star h ⬝ᵥ (1 - colsToMatrix cols₀ *
    ((colsToMatrix cols₀)ᴴ * colsToMatrix cols₀)⁻¹ *
      (colsToMatrix cols₀)ᴴ) *ᵥ h).re

private lemma det_gram_snoc {d k : ℕ} (cols₀ : Fin k → Fin d → ℂ) (h : Fin d → ℂ)
    (hW₀ : ((colsToMatrix cols₀)ᴴ * colsToMatrix cols₀).PosDef) :
    ((colsToMatrix (Fin.snoc cols₀ h))ᴴ * colsToMatrix (Fin.snoc cols₀ h)).det =
      ((colsToMatrix cols₀)ᴴ * colsToMatrix cols₀).det *
        (star h ⬝ᵥ (1 - colsToMatrix cols₀ *
          ((colsToMatrix cols₀)ᴴ * colsToMatrix cols₀)⁻¹ *
            (colsToMatrix cols₀)ᴴ) *ᵥ h) := by
  let H₀ := colsToMatrix cols₀
  let H := colsToMatrix (Fin.snoc (α := fun _ ↦ (Fin d → ℂ)) cols₀ h)
  let W₀ := H₀ᴴ * H₀
  let _ : Invertible W₀ := hW₀.isUnit.invertible
  let B : Matrix (Fin k) (Fin 1) ℂ := H₀ᴴ * Matrix.replicateCol (Fin 1) h
  let C : Matrix (Fin 1) (Fin k) ℂ := Matrix.replicateRow (Fin 1) (star h) * H₀
  let D : Matrix (Fin 1) (Fin 1) ℂ :=
    Matrix.replicateRow (Fin 1) (star h) * Matrix.replicateCol (Fin 1) h
  have hcast : ∀ i : Fin k, finSumFinEquiv (Sum.inl i) = Fin.castAdd 1 i := fun _ ↦ rfl
  have hlast : finSumFinEquiv (Sum.inr (0 : Fin 1)) = Fin.last k := by ext; simp
  have hsnoc_cast : ∀ i : Fin k,
      Fin.snoc (α := fun _ ↦ (Fin d → ℂ)) cols₀ h (Fin.castAdd 1 i) = cols₀ i := by
    intro i
    change Fin.snoc (α := fun _ ↦ (Fin d → ℂ)) cols₀ h i.castSucc = cols₀ i
    simp
  have hblk : (Hᴴ * H).submatrix finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks W₀ B C D := by
    ext (i | i) (j | j)
    · rw [Matrix.submatrix_apply, hcast]; simp [H, H₀, W₀, Matrix.mul_apply, hsnoc_cast]
    · rw [Subsingleton.elim j 0, Matrix.submatrix_apply, hcast, hlast]
      simp [B, H, H₀, Matrix.mul_apply, hsnoc_cast]
    · rw [Subsingleton.elim i 0, Matrix.submatrix_apply, hlast, hcast]
      simp [C, H, H₀, Matrix.mul_apply, hsnoc_cast]
    · rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.submatrix_apply, hlast]
      simp [D, H, Matrix.mul_apply]
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv (Hᴴ * H), hblk,
    Matrix.det_fromBlocks₁₁, Matrix.det_unique (D - C * ⅟W₀ * B)]
  congr 1
  change (D - C * ⅟W₀ * B) 0 0 = star h ⬝ᵥ (1 - H₀ * W₀⁻¹ * H₀ᴴ) *ᵥ h
  have hD : D 0 0 = star h ⬝ᵥ h := by simp [D, Matrix.mul_apply, dotProduct]
  have hC : ∀ j : Fin k, (C * ⅟W₀) 0 j = ((star h ᵥ* H₀) ᵥ* W₀⁻¹) j := fun j ↦ by
    simp [C, Matrix.invOf_eq_nonsing_inv, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  have hB : ∀ j : Fin k, B j 0 = (H₀ᴴ *ᵥ h) j := fun j ↦ by
    simp [B, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hquad : (C * ⅟W₀ * B) 0 0 = star h ⬝ᵥ (H₀ * W₀⁻¹ * H₀ᴴ) *ᵥ h := by
    rw [Matrix.mul_apply]; simp_rw [hC, hB]
    change ((star h ᵥ* H₀) ᵥ* W₀⁻¹) ⬝ᵥ (H₀ᴴ *ᵥ h) = _
    rw [Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  rw [Matrix.sub_apply, hD, hquad, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]

private lemma hasLaw_schurProjQuadForm {d k : ℕ} (hkd : k < d)
    (cols₀ : Fin k → Fin d → ℂ)
    (hW₀ : ((colsToMatrix cols₀)ᴴ * colsToMatrix cols₀).PosDef) :
    HasLaw (schurProjQuadForm cols₀) (gammaMeasure ((d - k : ℕ) : ℝ) 1)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin d) (Fin d) ℂ)) := by
  classical
  let H₀ := colsToMatrix cols₀
  let W₀ := H₀ᴴ * H₀
  let P : Matrix (Fin d) (Fin d) ℂ := 1 - H₀ * W₀⁻¹ * H₀ᴴ
  have hP_herm : P.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hW₀.inv.isHermitian.eq, ← Matrix.mul_assoc]
  have hW₀_det : IsUnit W₀.det := (Matrix.isUnit_iff_isUnit_det W₀).mp hW₀.isUnit
  have hP_idem : P * P = P := by
    calc (1 - H₀ * W₀⁻¹ * H₀ᴴ) * (1 - H₀ * W₀⁻¹ * H₀ᴴ)
        = 1 - H₀ * W₀⁻¹ * H₀ᴴ - H₀ * W₀⁻¹ * H₀ᴴ + H₀ * (W₀⁻¹ * W₀) * W₀⁻¹ * H₀ᴴ := by
          simp only [W₀, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_assoc]; abel
      _ = 1 - H₀ * W₀⁻¹ * H₀ᴴ := by rw [Matrix.nonsing_inv_mul W₀ hW₀_det, Matrix.mul_one]; abel
  have hP_trace : P.trace.re = ((d - k : ℕ) : ℝ) := by
    have htr : P.trace = (d : ℂ) - (k : ℂ) := by
      rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
        Matrix.trace_mul_comm (H₀ * W₀⁻¹) H₀ᴴ, ← Matrix.mul_assoc H₀ᴴ H₀ W₀⁻¹]
      change (d : ℂ) - (W₀ * W₀⁻¹).trace = (d : ℂ) - (k : ℂ)
      rw [Matrix.mul_nonsing_inv W₀ hW₀_det, Matrix.trace_one, Fintype.card_fin]
    rw [htr, Complex.sub_re, Complex.natCast_re, Complex.natCast_re, Nat.cast_sub hkd.le]
  let U : Matrix (Fin d) (Fin d) ℂ := (hP_herm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  let ev : Fin d → ℝ := hP_herm.eigenvalues
  have hU_star : U * star U = 1 := Unitary.coe_mul_star_self hP_herm.eigenvectorUnitary
  have hstar_U : star U * U = 1 := Unitary.coe_star_mul_self hP_herm.eigenvectorUnitary
  have hP_spec : P = U * Matrix.diagonal (fun i ↦ (ev i : ℂ)) * star U := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Function.comp_def] using hP_herm.spectral_theorem
  have hconj : star U * P * U = Matrix.diagonal (fun j : Fin d ↦ (ev j : ℂ)) := by
    rw [hP_spec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hstar_U, Matrix.one_mul,
      Matrix.mul_assoc, hstar_U, Matrix.mul_one]
  have hev_zero_or_one : ∀ i : Fin d, ev i = 0 ∨ ev i = 1 := fun i ↦ by
    have hdiag_idem : Matrix.diagonal (fun j : Fin d ↦ (ev j : ℂ)) *
        Matrix.diagonal (fun j : Fin d ↦ (ev j : ℂ)) =
        Matrix.diagonal (fun j : Fin d ↦ (ev j : ℂ)) := by
      calc Matrix.diagonal (fun j : Fin d ↦ (ev j : ℂ)) *
            Matrix.diagonal (fun j : Fin d ↦ (ev j : ℂ))
          = (star U * P * U) * (star U * P * U) := by rw [hconj]
        _ = star U * (P * (U * star U) * P) * U := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun j : Fin d ↦ (ev j : ℂ)) := by
            rw [hU_star, Matrix.mul_one, hP_idem, hconj]
    have hii := congrFun (congrFun hdiag_idem i) i
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
      ← Complex.ofReal_mul, Complex.ofReal_inj] at hii
    rcases mul_eq_zero.mp (by linarith : ev i * (ev i - 1) = 0) with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  let S : Finset (Fin d) := Finset.univ.filter (fun i ↦ ev i = 1)
  have hS_card : S.card = d - k := by
    have hsum_ev : ∑ i : Fin d, ev i = (S.card : ℝ) := by
      have hite : ∀ i : Fin d, ev i = if i ∈ S then 1 else 0 := fun i ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hev_zero_or_one i with h0 | h1
        · simp [h0]
        · simp [h1]
      simp_rw [hite]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have htr_ev : P.trace.re = ∑ i : Fin d, ev i := by
      rw [hP_herm.trace_eq_sum_eigenvalues]; simp [ev]
    rw [hP_trace, hsum_ev] at htr_ev; exact Nat.cast_injective htr_ev.symm
  have hquad_eq : ∀ h : Fin d → ℂ,
      schurProjQuadForm cols₀ h = ∑ i ∈ S, ‖(star U *ᵥ h) i‖ ^ 2 := fun h ↦ by
    change (star h ⬝ᵥ P *ᵥ h).re = _
    let u : Fin d → ℂ := star U *ᵥ h
    have hstar_u : star u = star h ᵥ* U := by
      rw [Matrix.star_mulVec, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    have hq : star h ⬝ᵥ P *ᵥ h = star u ⬝ᵥ Matrix.diagonal (fun i ↦ (ev i : ℂ)) *ᵥ u := by
      rw [hP_spec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec (star h) U, ← hstar_u]
    rw [hq, dotProduct, Complex.re_sum]; simp only [Pi.star_apply]
    have hterm : ∀ i : Fin d,
        (star (u i) * (Matrix.diagonal (fun j ↦ (ev j : ℂ)) *ᵥ u) i).re =
          if i ∈ S then ‖u i‖ ^ 2 else 0 := fun i ↦ by
      simp only [Matrix.mulVec_diagonal, mul_left_comm (star (u i)), Complex.re_ofReal_mul]
      have hnorm : (star (u i) * u i).re = ‖u i‖ ^ 2 := by
        rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          Complex.sq_norm, Complex.normSq_apply]; ring
      rw [hnorm]; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hev_zero_or_one i with h0 | h1
      · simp [h0]
      · simp [h1]
    simp_rw [hterm]; rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hu_law : HasLaw (fun h : Fin d → ℂ ↦ star U *ᵥ h)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin d) (Fin d) ℂ))
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin d) (Fin d) ℂ)) := by
    refine ⟨(by fun_prop : Measurable _).aemeasurable, ?_⟩
    have haff := TauCeti.Probability.map_affine_properComplexGaussianMeasure (0 : Fin d → ℂ)
      Matrix.PosDef.one.posSemidef (star U) 0
    have hcov : star U * (1 : Matrix (Fin d) (Fin d) ℂ) * (star U)ᴴ = 1 := by
      rw [Matrix.mul_one, ← Matrix.star_eq_conjTranspose, star_star, hstar_U]
    rw [hcov] at haff; simpa using haff
  have hsum_law :=
    (hasLaw_sum_norm_sq_properComplexGaussianMeasure S (Finset.card_pos.mp (by omega))).comp hu_law
  rw [hS_card] at hsum_law; exact hsum_law.congr (Filter.Eventually.of_forall hquad_eq)

private lemma measurable_schurProjQuadForm (d k : ℕ) :
    Measurable (fun p : (Fin k → Fin d → ℂ) × (Fin d → ℂ) ↦ schurProjQuadForm p.1 p.2) := by
  unfold schurProjQuadForm
  have hmat_mul : ∀ {l m n : ℕ}
      {f : (Fin k → Fin d → ℂ) × (Fin d → ℂ) → Matrix (Fin l) (Fin m) ℂ}
      {g : (Fin k → Fin d → ℂ) × (Fin d → ℂ) → Matrix (Fin m) (Fin n) ℂ},
      Measurable f → Measurable g → Measurable (fun x ↦ f x * g x) := fun hf hg ↦ by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun r _ ↦
      ((measurable_pi_apply r).comp ((measurable_pi_apply i).comp hf)).mul
        ((measurable_pi_apply j).comp ((measurable_pi_apply r).comp hg))
  have hadj_c : Continuous (Matrix.adjugate : Matrix (Fin k) (Fin k) ℂ → _) :=
    continuous_id.matrix_adjugate
  have hinv : Measurable (Inv.inv : Matrix (Fin k) (Fin k) ℂ → Matrix (Fin k) (Fin k) ℂ) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    have hentry : (fun A : Matrix (Fin k) (Fin k) ℂ ↦ A⁻¹ i j) =
        fun A ↦ A.det⁻¹ * A.adjugate i j := by ext A; simp [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hentry]
    exact (Measurable.inv continuous_id.matrix_det.measurable).mul
      ((continuous_apply j).comp ((continuous_apply i).comp hadj_c)).measurable
  have hH : Measurable (fun p : (Fin k → Fin d → ℂ) × (Fin d → ℂ) ↦ colsToMatrix p.1) :=
    measurable_colsToMatrix.comp measurable_fst
  have hH_adj : Measurable (fun p : (Fin k → Fin d → ℂ) × (Fin d → ℂ) ↦ (colsToMatrix p.1)ᴴ) :=
    continuous_id.matrix_conjTranspose.measurable.comp hH
  have hprod := hmat_mul (hmat_mul hH (hinv.comp (hmat_mul hH_adj hH))) hH_adj
  have hP : Measurable (fun p : (Fin k → Fin d → ℂ) × (Fin d → ℂ) ↦
      1 - colsToMatrix p.1 * ((colsToMatrix p.1)ᴴ * colsToMatrix p.1)⁻¹ *
        (colsToMatrix p.1)ᴴ) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_const)).sub
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hprod))
  have hmulVec : Measurable (fun p : (Fin k → Fin d → ℂ) × (Fin d → ℂ) ↦
      (1 - colsToMatrix p.1 * ((colsToMatrix p.1)ᴴ * colsToMatrix p.1)⁻¹ *
        (colsToMatrix p.1)ᴴ) *ᵥ p.2) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun j _ ↦
      (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hP))).mul
        ((measurable_pi_apply j).comp measurable_snd)
  have hdot : Measurable (fun p : (Fin k → Fin d → ℂ) × (Fin d → ℂ) ↦
      star p.2 ⬝ᵥ (1 - colsToMatrix p.1 * ((colsToMatrix p.1)ᴴ * colsToMatrix p.1)⁻¹ *
        (colsToMatrix p.1)ᴴ) *ᵥ p.2) := by
    simp only [dotProduct]
    exact Finset.measurable_sum _ fun i _ ↦
      (continuous_star.measurable.comp ((measurable_pi_apply i).comp measurable_snd)).mul
        ((measurable_pi_apply i).comp hmulVec)
  exact Complex.continuous_re.measurable.comp hdot

private lemma ae_log_det_gram_snoc {d k : ℕ} (hkd : k < d) :
    ∀ᵐ p : (Fin k → Fin d → ℂ) × (Fin d → ℂ)
      ∂(stdComplexGaussianMatrixMeasure d k).prod
        (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin d) (Fin d) ℂ)),
      Real.log ((colsToMatrix (Fin.snoc p.1 p.2))ᴴ *
        colsToMatrix (Fin.snoc p.1 p.2)).det.re =
        Real.log ((colsToMatrix p.1)ᴴ * colsToMatrix p.1).det.re +
          Real.log (schurProjQuadForm p.1 p.2) := by
  let bad₁ : Set ((Fin k → Fin d → ℂ) × (Fin d → ℂ)) :=
    {p | ¬ ((colsToMatrix p.1)ᴴ * colsToMatrix p.1).PosDef}
  let bad₂ : Set ((Fin k → Fin d → ℂ) × (Fin d → ℂ)) :=
    {p | ((colsToMatrix p.1)ᴴ * colsToMatrix p.1).PosDef ∧ ¬ (0 < schurProjQuadForm p.1 p.2)}
  have hbad₁_eq : bad₁ = Prod.fst ⁻¹'
      {cols : Fin k → Fin d → ℂ | ((colsToMatrix cols)ᴴ * colsToMatrix cols).PosDef}ᶜ := rfl
  have hbad₁_null : ((stdComplexGaussianMatrixMeasure d k).prod
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Fin d) (Fin d) ℂ))) bad₁ = 0 := by
    rw [hbad₁_eq, Measure.measure_prod_null
      ((measurableSet_posDef_gram d k).compl.preimage measurable_fst)]
    filter_upwards [ae_posDef_gram_stdComplexGaussianMatrixMeasure hkd.le] with cols₀ hcols₀
    simp [hcols₀]
  have hbad₂_eq : bad₂ =
      (Prod.fst ⁻¹'
        {cols : Fin k → Fin d → ℂ | ((colsToMatrix cols)ᴴ * colsToMatrix cols).PosDef}) ∩
        ((fun p : (Fin k → Fin d → ℂ) × (Fin d → ℂ) ↦
          schurProjQuadForm p.1 p.2) ⁻¹' Set.Ioi 0)ᶜ := by
    ext p; simp [bad₂]
  have hbad₂_null : ((stdComplexGaussianMatrixMeasure d k).prod
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Fin d) (Fin d) ℂ))) bad₂ = 0 := by
    rw [hbad₂_eq, Measure.measure_prod_null
      (((measurableSet_posDef_gram d k).preimage measurable_fst).inter
        (isOpen_Ioi.measurableSet.preimage (measurable_schurProjQuadForm d k)).compl)]
    filter_upwards [ae_posDef_gram_stdComplexGaussianMatrixMeasure hkd.le] with cols₀ hcols₀
    have hlaw := hasLaw_schurProjQuadForm hkd cols₀ hcols₀
    have hpos_ae : ∀ᵐ h
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin d) (Fin d) ℂ),
        0 < schurProjQuadForm cols₀ h := by
      have hae := TauCeti.Probability.ae_pos_gammaMeasure ((d - k : ℕ) : ℝ) 1
      rw [← hlaw.map_eq, ae_map_iff hlaw.aemeasurable isOpen_Ioi.measurableSet] at hae
      exact hae
    exact measure_mono_null (fun h hh ↦ hh.2) (ae_iff.mp hpos_ae)
  have hgood : ∀ᵐ p
      ∂(stdComplexGaussianMatrixMeasure d k).prod
        (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin d) (Fin d) ℂ)),
      ((colsToMatrix p.1)ᴴ * colsToMatrix p.1).PosDef ∧ 0 < schurProjQuadForm p.1 p.2 := by
    rw [ae_iff]
    refine measure_mono_null (fun p hp ↦ ?_) (measure_union_null hbad₁_null hbad₂_null)
    simp only [Set.mem_ofPred_eq, not_and] at hp
    simp only [Set.mem_union, bad₁, bad₂, Set.mem_ofPred_eq]
    by_cases h1 : ((colsToMatrix p.1)ᴴ * colsToMatrix p.1).PosDef
    · exact Or.inr ⟨h1, hp h1⟩
    · exact Or.inl h1
  filter_upwards [hgood] with p ⟨hW₀, hq_pos⟩
  let H₀ := colsToMatrix p.1
  let W₀ := H₀ᴴ * H₀
  let P : Matrix (Fin d) (Fin d) ℂ := 1 - H₀ * W₀⁻¹ * H₀ᴴ
  have hP_herm : P.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hW₀.inv.isHermitian.eq, ← Matrix.mul_assoc]
  have him : (star p.2 ⬝ᵥ P *ᵥ p.2).im = 0 :=
    Complex.conj_eq_iff_im.mp (hP_herm.star_dotProduct_mulVec_comm p.2 p.2)
  have hreal_eq : star p.2 ⬝ᵥ P *ᵥ p.2 = ((schurProjQuadForm p.1 p.2 : ℝ) : ℂ) := by
    apply Complex.ext
    · rfl
    · simp [him]
  have hdet := det_gram_snoc p.1 p.2 hW₀
  change ((colsToMatrix (Fin.snoc p.1 p.2))ᴴ * colsToMatrix (Fin.snoc p.1 p.2)).det =
    W₀.det * (star p.2 ⬝ᵥ P *ᵥ p.2) at hdet
  rw [hreal_eq] at hdet
  have hdet_re : ((colsToMatrix (Fin.snoc p.1 p.2))ᴴ *
      colsToMatrix (Fin.snoc p.1 p.2)).det.re = W₀.det.re * schurProjQuadForm p.1 p.2 := by
    rw [hdet, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [hdet_re, Real.log_mul (Complex.pos_iff.mp hW₀.det_pos).1.ne' hq_pos.ne']

private lemma integrable_fst_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure ν]
    {f : α → ℝ} (hf : Integrable f μ) :
    Integrable (fun p : α × β ↦ f p.1) (μ.prod ν) :=
  measurePreserving_fst.integrable_comp_of_integrable hf

private lemma integrable_schurProjQuadForm_log {d k : ℕ} (hkd : k < d) :
    Integrable (fun p : (Fin k → Fin d → ℂ) × (Fin d → ℂ) ↦ Real.log (schurProjQuadForm p.1 p.2))
      ((stdComplexGaussianMatrixMeasure d k).prod
        (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin d) (Fin d) ℂ))) := by
  have hmeas : Measurable
      (fun p : (Fin k → Fin d → ℂ) × (Fin d → ℂ) ↦ Real.log (schurProjQuadForm p.1 p.2)) :=
    Real.measurable_log.comp (measurable_schurProjQuadForm d k)
  rw [integrable_prod_iff hmeas.aestronglyMeasurable]
  have hdk : 1 ≤ d - k := by omega
  let C_abs : ℝ := ∫ x, |Real.log x| ∂gammaMeasure ((d - k : ℕ) : ℝ) 1
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_posDef_gram_stdComplexGaussianMatrixMeasure hkd.le] with cols₀ hW₀
    exact (hasLaw_schurProjQuadForm hkd cols₀ hW₀).integrable_fun_comp
      (integrable_log_gammaMeasure hdk)
  · have hae_int : (fun cols₀ ↦ ∫ h, ‖Real.log (schurProjQuadForm cols₀ h)‖
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin d) (Fin d) ℂ)) =ᵐ[
          stdComplexGaussianMatrixMeasure d k] fun _ ↦ C_abs := by
      filter_upwards [ae_posDef_gram_stdComplexGaussianMatrixMeasure hkd.le] with cols₀ hW₀
      simp_rw [Real.norm_eq_abs]
      exact (hasLaw_schurProjQuadForm hkd cols₀ hW₀).integral_comp
        (continuous_abs.measurable.comp Real.measurable_log).aestronglyMeasurable
    exact (integrable_const C_abs).congr hae_int.symm

private lemma integrable_log_det_gram_stdComplexGaussianMatrixMeasure {d K : ℕ} (hKd : K ≤ d) :
    Integrable
      (fun cols : Fin K → Fin d → ℂ ↦
        Real.log ((colsToMatrix cols)ᴴ * colsToMatrix cols).det.re)
      (stdComplexGaussianMatrixMeasure d K) := by
  induction K with
  | zero =>
      have hconst : (fun cols : Fin 0 → Fin d → ℂ ↦
          Real.log ((colsToMatrix cols)ᴴ * colsToMatrix cols).det.re) = fun _ ↦ 0 := by
        ext cols; simp [Matrix.det_isEmpty]
      rw [hconst]; exact integrable_const 0
  | succ k ih =>
      have hk_le : k ≤ d := Nat.le_of_succ_le hKd
      have hk_lt : k < d := Nat.lt_of_succ_le hKd
      have hmp := measurePreserving_snocMeasurableEquiv d k
      rw [← hmp.integrable_comp_emb (snocMeasurableEquiv d k).measurableEmbedding]
      simp_rw [Function.comp_def, snocMeasurableEquiv_apply]
      have hae : ((fun p : (Fin k → Fin d → ℂ) × (Fin d → ℂ) ↦
            Real.log ((colsToMatrix p.1)ᴴ * colsToMatrix p.1).det.re) +
          fun p ↦ Real.log (schurProjQuadForm p.1 p.2)) =ᵐ[
            (stdComplexGaussianMatrixMeasure d k).prod
              (TauCeti.Probability.properComplexGaussianMeasure 0
                (1 : Matrix (Fin d) (Fin d) ℂ))]
          fun p ↦ Real.log ((colsToMatrix (Fin.snoc p.1 p.2))ᴴ *
            colsToMatrix (Fin.snoc p.1 p.2)).det.re := by
        filter_upwards [ae_log_det_gram_snoc hk_lt] with p hp; exact hp.symm
      exact ((integrable_fst_prod (ih hk_le)).add
        (integrable_schurProjQuadForm_log hk_lt)).congr hae

/-- The absolute value of `log det (Hᴴ * H)` is integrable under any complex Gaussian
column-matrix measure with positive-definite column covariances whenever `K ≤ d`. -/
theorem integrable_abs_log_det_gram_complexGaussianMatrixMeasure {d K : ℕ} (hKd : K ≤ d)
    {R : Fin K → Matrix (Fin d) (Fin d) ℂ} (hR : ∀ k, (R k).PosDef) :
    Integrable
      (fun cols ↦ |Real.log ((colsToMatrix cols)ᴴ * colsToMatrix cols).det.re|)
      (complexGaussianMatrixMeasure d K R) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK_pos
  · have hconst : (fun cols : Fin 0 → Fin d → ℂ ↦
        |Real.log ((colsToMatrix cols)ᴴ * colsToMatrix cols).det.re|) = fun _ ↦ 0 := by
      ext cols; simp [Matrix.det_isEmpty]
    rw [hconst]; exact integrable_const 0
  · obtain ⟨C, c, hC_pos, _, hdom⟩ :=
      complexGaussianMatrixMeasure_le_std_smul (hK_pos.trans_le hKd) hR
    let scale : (Fin K → Fin d → ℂ) → (Fin K → Fin d → ℂ) :=
      fun cols k ↦ (Real.sqrt C : ℂ) • cols k
    have hscale_meas : Measurable scale :=
      measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k).const_smul (Real.sqrt C : ℂ)
    let g : (Fin K → Fin d → ℂ) → ℝ :=
      fun cols ↦ |Real.log ((colsToMatrix cols)ᴴ * colsToMatrix cols).det.re|
    have hg_meas : Measurable g :=
      (continuous_abs.measurable.comp Real.measurable_log).comp
        (Complex.continuous_re.measurable.comp
          (continuous_id.matrix_det.comp
            (continuous_colsToMatrix.matrix_conjTranspose.matrix_mul
              continuous_colsToMatrix)).measurable)
    have hg_std : Integrable g (stdComplexGaussianMatrixMeasure d K) :=
      (integrable_log_det_gram_stdComplexGaussianMatrixMeasure hKd).abs
    have hg_scale : Integrable (g ∘ scale) (stdComplexGaussianMatrixMeasure d K) := by
      have hCK_pos : 0 < C ^ K := pow_pos hC_pos K
      have hae : (g ∘ scale) =ᵐ[stdComplexGaussianMatrixMeasure d K]
          fun cols ↦ |Real.log (C ^ K) +
            Real.log ((colsToMatrix cols)ᴴ * colsToMatrix cols).det.re| := by
        filter_upwards [ae_posDef_gram_stdComplexGaussianMatrixMeasure hKd] with cols hpos
        have hmat : colsToMatrix (scale cols) = (Real.sqrt C : ℂ) • colsToMatrix cols := by
          ext i k; simp [scale]
        have hgram : (colsToMatrix (scale cols))ᴴ * colsToMatrix (scale cols) =
            (C : ℂ) • ((colsToMatrix cols)ᴴ * colsToMatrix cols) := by
          rw [hmat, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
            Real.mul_self_sqrt hC_pos.le]
        have hdet_re : ((colsToMatrix (scale cols))ᴴ *
            colsToMatrix (scale cols)).det.re =
            C ^ K * ((colsToMatrix cols)ᴴ * colsToMatrix cols).det.re := by
          rw [hgram, Matrix.det_smul, Fintype.card_fin, ← Complex.ofReal_pow,
            Complex.re_ofReal_mul]
        simp only [Function.comp_apply, g, hdet_re,
          Real.log_mul hCK_pos.ne' (Complex.pos_iff.mp hpos.det_pos).1.ne']
      refine Integrable.congr ?_ hae.symm
      refine ((integrable_const |Real.log (C ^ K)|).add hg_std).mono'
        ((hg_meas.comp hscale_meas).aestronglyMeasurable.congr hae) ?_
      filter_upwards with cols; rw [Real.norm_eq_abs, abs_abs]; exact abs_add_le _ _
    have hg_map : Integrable g ((stdComplexGaussianMatrixMeasure d K).map scale) :=
      (integrable_map_measure hg_meas.aestronglyMeasurable hscale_meas.aemeasurable).mpr hg_scale
    exact (hg_map.smul_measure ENNReal.ofReal_ne_top).mono_measure hdom

private lemma integral_log_det_gram_stdComplexGaussianMatrixMeasure {d K : ℕ} (hKd : K ≤ d) :
    ∫ cols, Real.log ((colsToMatrix cols)ᴴ * colsToMatrix cols).det.re
        ∂stdComplexGaussianMatrixMeasure d K =
      ∑ t ∈ Finset.range K,
        ((∑ a ∈ Finset.Icc 1 (d - t - 1), (1 / (a : ℝ))) - Real.eulerMascheroniConstant) := by
  induction K with
  | zero =>
      have hconst : (fun cols : Fin 0 → Fin d → ℂ ↦
          Real.log ((colsToMatrix cols)ᴴ * colsToMatrix cols).det.re) = fun _ ↦ 0 := by
        ext cols; simp [Matrix.det_isEmpty]
      rw [hconst, integral_zero, Finset.sum_range_zero]
  | succ k ih =>
      have hk_le : k ≤ d := Nat.le_of_succ_le hKd
      have hk_lt : k < d := Nat.lt_of_succ_le hKd
      have hmp := measurePreserving_snocMeasurableEquiv d k
      rw [← hmp.integral_comp']
      simp_rw [snocMeasurableEquiv_apply]
      have hf₁ := integrable_fst_prod
        (ν := TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin d) (Fin d) ℂ))
        (integrable_log_det_gram_stdComplexGaussianMatrixMeasure hk_le)
      have hf₂ := integrable_schurProjQuadForm_log hk_lt
      rw [integral_congr_ae (ae_log_det_gram_snoc hk_lt), integral_add hf₁ hf₂,
        integral_prod _ hf₁, integral_prod _ hf₂]
      have hint₁ : (∫ cols₀, ∫ _ : Fin d → ℂ,
          Real.log ((colsToMatrix cols₀)ᴴ * colsToMatrix cols₀).det.re
            ∂TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin d) (Fin d) ℂ)
            ∂stdComplexGaussianMatrixMeasure d k) =
          ∫ cols₀, Real.log ((colsToMatrix cols₀)ᴴ * colsToMatrix cols₀).det.re
            ∂stdComplexGaussianMatrixMeasure d k := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun cols₀ ↦ ?_)
        dsimp only; rw [integral_const, probReal_univ, one_smul]
      have hdk : 1 ≤ d - k := by omega
      let C_log : ℝ := ∫ x, Real.log x ∂gammaMeasure ((d - k : ℕ) : ℝ) 1
      have hae₂ : (fun cols₀ ↦ ∫ h, Real.log (schurProjQuadForm cols₀ h)
          ∂TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin d) (Fin d) ℂ)) =ᵐ[
            stdComplexGaussianMatrixMeasure d k] fun _ ↦ C_log := by
        filter_upwards [ae_posDef_gram_stdComplexGaussianMatrixMeasure hk_le] with cols₀ hW₀
        exact (hasLaw_schurProjQuadForm hk_lt cols₀ hW₀).integral_comp
          Real.measurable_log.aestronglyMeasurable
      have hint₂ : (∫ cols₀, ∫ h, Real.log (schurProjQuadForm cols₀ h)
          ∂TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin d) (Fin d) ℂ)
          ∂stdComplexGaussianMatrixMeasure d k) = C_log := by
        rw [integral_congr_ae hae₂, integral_const, probReal_univ, one_smul]
      rw [hint₁, hint₂, ih hk_le, Finset.sum_range_succ]
      congr 1; exact integral_log_gammaMeasure hdk

/-- For `K ≤ d`, the expected base-2 logarithm of `det (Hᴴ * H)` under the standard complex
Gaussian column-matrix measure is
$(\ln 2)^{-1} \sum_{t=0}^{K-1} (\sum_{a=1}^{d-t-1} a^{-1} - \gamma)$. -/
theorem integral_log2_det_gram_stdComplexGaussianMatrixMeasure {d K : ℕ} (hKd : K ≤ d) :
    ∫ cols, Real.logb 2 ((colsToMatrix cols)ᴴ * colsToMatrix cols).det.re
        ∂stdComplexGaussianMatrixMeasure d K =
      (1 / Real.log 2) * ∑ t ∈ Finset.range K,
        ((∑ a ∈ Finset.Icc 1 (d - t - 1), (1 / (a : ℝ))) - Real.eulerMascheroniConstant) := by
  have heq : (fun cols : Fin K → Fin d → ℂ ↦
      Real.logb 2 ((colsToMatrix cols)ᴴ * colsToMatrix cols).det.re) =
      fun cols ↦ (1 / Real.log 2) *
        Real.log ((colsToMatrix cols)ᴴ * colsToMatrix cols).det.re := by
    ext cols; rw [Real.logb, div_eq_mul_inv, one_div, mul_comm]
  rw [heq, integral_const_mul, integral_log_det_gram_stdComplexGaussianMatrixMeasure hKd]

end Papers.arxiv_2202_06207
