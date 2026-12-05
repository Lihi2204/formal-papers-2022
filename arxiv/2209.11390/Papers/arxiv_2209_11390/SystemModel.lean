module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Hong Wang, Yaru Fu, Guanghua
   Yang, Shaodan Ma, Xinrong Ye, "Outage Performance and Optimal Design of MIMO-NOMA Enhanced
   Small Cell Networks With Imperfect Channel-State Information", arXiv:2209.11390 (v1),
   https://arxiv.org/abs/2209.11390. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11390.Defs
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.SpecialFunctions.Exp.Negative
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# System Model Properties for MIMO-NOMA Enhanced Small Cell Networks With Imperfect CSI

This module establishes the foundational distributional and stochastic-geometry results for
the MIMO-NOMA small cell system model under standard Lean axioms:

1. Voronoi-cell Rayleigh distance density, CDF, and probability-measure normalization.
2. Kronecker imperfect CSI covariance positive (semi)definiteness, proper complex Gaussian law
   of the vectorized estimation error, expected squared Frobenius norm, and channel K-factor.
3. Projected channel estimation error proper complex Gaussian law and covariance definiteness.
4. Planar Poisson point process shot-noise Laplace functional on the real half-line and its
   analytic continuation to the open right half-plane.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_11390

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped Matrix MatrixOrder Kronecker ENNReal ComplexOrder

/-! ### 1. Voronoi Rayleigh Distance Model -/

/-- For positive Voronoi calibration constant `c` and base-station density `λ_b`, the Voronoi
distance distribution is a probability measure on `ℝ`. -/
theorem voronoiDistanceMeasure_isProbabilityMeasure {c lamB : ℝ} (hc : 0 < c) (hlam : 0 < lamB) :
    IsProbabilityMeasure (voronoiDistanceMeasure c lamB) := by
  rw [voronoiDistanceMeasure_def]
  exact ProbabilityTheory.isProbabilityMeasure_rayleighMeasure (rayleighScale_pos hc hlam)

/-- Closed-form Voronoi-cell Rayleigh probability density function on `(0, ∞)`. -/
theorem voronoiRayleighPDFReal_eq {c lamB x : ℝ} (hc : 0 < c) (hlam : 0 < lamB) (hx : 0 < x) :
    ProbabilityTheory.rayleighPDFReal (rayleighScale c lamB) x =
      2 * c * lamB * Real.pi * x * Real.exp (-(c * lamB * Real.pi * x ^ 2)) := by
  rw [ProbabilityTheory.rayleighPDFReal_of_pos (rayleighScale_pos hc hlam) hx]
  have hsq : (rayleighScale c lamB) ^ 2 = (2 * c * lamB * Real.pi)⁻¹ := by
    rw [rayleighScale_def, Real.sq_sqrt (by positivity)]
  have h2sq := two_mul_rayleighScale_sq hc hlam
  rw [h2sq, hsq]
  have hpos : 0 < c * lamB * Real.pi := by positivity
  field_simp [hpos.ne']

/-- Closed-form cumulative distribution function of the Voronoi-cell Rayleigh distance model on
`[0, ∞)`. -/
theorem voronoiDistanceMeasure_cdf {c lamB x : ℝ} (hc : 0 < c) (hlam : 0 < lamB) (hx : 0 ≤ x) :
    ProbabilityTheory.cdf (voronoiDistanceMeasure c lamB) x =
      1 - Real.exp (-(c * lamB * Real.pi * x ^ 2)) := by
  rw [voronoiDistanceMeasure_def,
    ProbabilityTheory.cdf_rayleighMeasure_of_nonneg (rayleighScale_pos hc hlam) hx,
    two_mul_rayleighScale_sq hc hlam]
  congr 2
  have hpos : 0 < c * lamB * Real.pi := by positivity
  field_simp [hpos.ne']

/-! ### 2. Kronecker Imperfect CSI Distribution and Channel K-Factor -/

/-- Column-major vectorization identity `vec(A X B) = (Bᵀ ⊗ A) vec(X)` for complex matrices. -/
theorem matVec_mul_eq_kronecker {N M N' M' : ℕ} (A : Matrix (Fin N') (Fin N) ℂ)
    (X : Matrix (Fin N) (Fin M) ℂ) (B : Matrix (Fin M) (Fin M') ℂ) :
    matVec (A * X * B) = (Bᵀ ⊗ₖ A) *ᵥ matVec X := by
  ext ⟨c, r⟩
  simp only [matVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, Fintype.sum_prod_type]
  trans ∑ k : Fin M, ∑ l : Fin N, A r l * X l k * B k c
  · simp_rw [Finset.sum_mul]
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring

/-- Positive semidefiniteness of the Kronecker covariance matrix `σ_h^2 (R_tᵀ ⊗ R_r)`. -/
theorem kroneckerCov_posSemidef {N M : ℕ} {σhSq : ℝ}
    {R_r : Matrix (Fin N) (Fin N) ℂ} {R_t : Matrix (Fin M) (Fin M) ℂ}
    (hσ : 0 ≤ σhSq) (hRr : R_r.PosSemidef) (hRt : R_t.PosSemidef) :
    (kroneckerCov σhSq R_r R_t).PosSemidef := by
  rw [kroneckerCov_def]
  have hsmul : ((σhSq : ℂ) • (R_tᵀ ⊗ₖ R_r)) = σhSq • (R_tᵀ ⊗ₖ R_r) := by
    ext i j; simp [Complex.real_smul]
  rw [hsmul]
  exact (hRt.transpose.kronecker hRr).smul hσ

/-- Positive definiteness of the Kronecker covariance matrix `σ_h^2 (R_tᵀ ⊗ R_r)`. -/
theorem kroneckerCov_posDef {N M : ℕ} {σhSq : ℝ}
    {R_r : Matrix (Fin N) (Fin N) ℂ} {R_t : Matrix (Fin M) (Fin M) ℂ}
    (hσ : 0 < σhSq) (hRr : R_r.PosDef) (hRt : R_t.PosDef) :
    (kroneckerCov σhSq R_r R_t).PosDef := by
  rw [kroneckerCov_def]
  have hsmul : ((σhSq : ℂ) • (R_tᵀ ⊗ₖ R_r)) = σhSq • (R_tᵀ ⊗ₖ R_r) := by
    ext i j; simp [Complex.real_smul]
  rw [hsmul]
  exact (hRt.transpose.kronecker hRr).smul hσ

private theorem cfc_sqrt_isHermitian {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ) :
    (CFC.sqrt R).IsHermitian := by
  have h0 : (0 : Matrix (Fin N) (Fin N) ℂ) ≤ CFC.sqrt R :=
    CFC.sqrt_nonneg R
  exact (Matrix.nonneg_iff_posSemidef.mp h0).isHermitian

private theorem kronecker_conjTranspose_mul_self_sqrt {N M : ℕ}
    {R_r : Matrix (Fin N) (Fin N) ℂ} {R_t : Matrix (Fin M) (Fin M) ℂ}
    (hRr : R_r.PosSemidef) (hRt : R_t.PosSemidef) :
    ((CFC.sqrt R_t)ᵀ ⊗ₖ CFC.sqrt R_r) * ((CFC.sqrt R_t)ᵀ ⊗ₖ CFC.sqrt R_r)ᴴ = R_tᵀ ⊗ₖ R_r := by
  have hSrH : (CFC.sqrt R_r)ᴴ = CFC.sqrt R_r := (cfc_sqrt_isHermitian R_r).eq
  have hStH : (CFC.sqrt R_t)ᴴ = CFC.sqrt R_t := (cfc_sqrt_isHermitian R_t).eq
  have hStTH : ((CFC.sqrt R_t)ᵀ)ᴴ = (CFC.sqrt R_t)ᵀ := by
    ext i j
    have hij := congrFun (congrFun hStH j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using hij
  have hSrSq : CFC.sqrt R_r * CFC.sqrt R_r = R_r :=
    CFC.sqrt_mul_sqrt_self R_r (Matrix.nonneg_iff_posSemidef.mpr hRr)
  have hStSq : CFC.sqrt R_t * CFC.sqrt R_t = R_t :=
    CFC.sqrt_mul_sqrt_self R_t (Matrix.nonneg_iff_posSemidef.mpr hRt)
  have hL : ((CFC.sqrt R_t)ᵀ ⊗ₖ CFC.sqrt R_r)ᴴ = ((CFC.sqrt R_t)ᵀ)ᴴ ⊗ₖ (CFC.sqrt R_r)ᴴ := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
  rw [hL, hStTH, hSrH, ← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul, hStSq, hSrSq]

/-- Vectorized Kronecker-correlated channel estimation error `vec(R_r^(1/2) E_w R_t^(1/2))`
follows a zero-mean proper complex Gaussian law with covariance `σ_h^2 (R_tᵀ ⊗ R_r)`. -/
theorem kroneckerError_hasLaw_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {Pmeas : Measure Ω} {N M : ℕ} {σhSq : ℝ}
    {R_r : Matrix (Fin N) (Fin N) ℂ} {R_t : Matrix (Fin M) (Fin M) ℂ}
    {E_w : Ω → Matrix (Fin N) (Fin M) ℂ}
    (hσ : 0 ≤ σhSq) (hRr : R_r.PosSemidef) (hRt : R_t.PosSemidef)
    (hEw : HasLaw (fun ω ↦ matVec (E_w ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((σhSq : ℂ) • 1)) Pmeas) :
    HasLaw (fun ω ↦ matVec (kroneckerErrorMatrix R_r R_t (E_w ω)))
      (TauCeti.Probability.properComplexGaussianMeasure 0 (kroneckerCov σhSq R_r R_t)) Pmeas := by
  have hC : ((σhSq : ℂ) • (1 : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)).PosSemidef := by
    have hsmul : ((σhSq : ℂ) • (1 : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)) =
        σhSq • (1 : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) := by
      ext i j; simp [Complex.real_smul]
    rw [hsmul]
    exact Matrix.PosSemidef.one.smul hσ
  let L : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ := (CFC.sqrt R_t)ᵀ ⊗ₖ CFC.sqrt R_r
  have hAff := hEw.affine_properComplexGaussianMeasure hC L 0
  have hfun : (fun ω ↦ L *ᵥ matVec (E_w ω) + 0) =
      (fun ω ↦ matVec (kroneckerErrorMatrix R_r R_t (E_w ω))) := by
    funext ω
    rw [add_zero, kroneckerErrorMatrix_def, matVec_mul_eq_kronecker]
  have hmean : L *ᵥ (0 : Fin M × Fin N → ℂ) + 0 = 0 := by simp
  have hcov : L * ((σhSq : ℂ) • 1) * Lᴴ = kroneckerCov σhSq R_r R_t := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, kroneckerCov_def]
    congr 1
    exact kronecker_conjTranspose_mul_self_sqrt hRr hRt
  rwa [hfun, hmean, hcov] at hAff

private theorem hermitian_diag_im_zero {N : ℕ} {R : Matrix (Fin N) (Fin N) ℂ}
    (hR : R.IsHermitian) (i : Fin N) : (R i i).im = 0 := by
  have h := congrFun (congrFun hR.eq i) i
  simp only [Matrix.conjTranspose_apply, RCLike.star_def] at h
  have him := congrArg Complex.im h
  simp only [Complex.conj_im] at him
  linarith

private theorem integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf_a : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact hf_a.add (ih hf_s)

private theorem integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf_a : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := integrable_finset_sum_real s hf_s
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hf_a hsum, ih hf_s]

/-- Expected squared Frobenius norm of the Kronecker-correlated channel estimation error equals
`σ_h^2 Re(Tr(R_t)) Re(Tr(R_r))`. -/
theorem integral_frobeniusNormSq_kroneckerError {N M : ℕ} {σhSq : ℝ}
    {R_r : Matrix (Fin N) (Fin N) ℂ} {R_t : Matrix (Fin M) (Fin M) ℂ}
    (hσ : 0 ≤ σhSq) (hRr : R_r.PosSemidef) (hRt : R_t.PosSemidef) :
    ∫ v, frobeniusNormSq (unvec v) ∂(TauCeti.Probability.properComplexGaussianMeasure 0
      (kroneckerCov σhSq R_r R_t)) = σhSq * (R_t.trace).re * (R_r.trace).re := by
  set μ := TauCeti.Probability.properComplexGaussianMeasure 0 (kroneckerCov σhSq R_r R_t)
  have hC : (kroneckerCov σhSq R_r R_t).PosSemidef := kroneckerCov_posSemidef hσ hRr hRt
  have hint_eval : ∀ r : Fin N, ∀ c : Fin M, Integrable (fun v : Fin M × Fin N → ℂ ↦
      ‖v (c, r)‖ ^ 2) μ := fun r c ↦ by
    simpa using TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure
      0 (kroneckerCov σhSq R_r R_t) (c, r)
  have h1 : ∫ v, frobeniusNormSq (unvec v) ∂μ =
      ∑ r : Fin N, ∑ c : Fin M, ∫ v, ‖v (c, r)‖ ^ 2 ∂μ := by
    simp_rw [frobeniusNormSq_def, unvec_apply]
    rw [integral_finset_sum_real]
    · refine Finset.sum_congr rfl fun r _ ↦ integral_finset_sum_real _ fun c _ ↦ hint_eval r c
    · exact fun r _ ↦ integrable_finset_sum_real _ fun c _ ↦ hint_eval r c
  rw [h1]
  have heval : ∀ r : Fin N, ∀ c : Fin M,
      ∫ v, ‖v (c, r)‖ ^ 2 ∂μ = σhSq * (R_t c c).re * (R_r r r).re := by
    intro r c
    have h0 := TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
      0 hC (c, r)
    simp only [Pi.zero_apply, sub_zero] at h0
    rw [h0, kroneckerCov_def, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.transpose_apply, smul_eq_mul]
    have himt := hermitian_diag_im_zero hRt.isHermitian c
    have himr := hermitian_diag_im_zero hRr.isHermitian r
    simp [Complex.mul_re, Complex.mul_im, himt, himr, mul_assoc]
  simp_rw [heval]
  calc
    ∑ r : Fin N, ∑ c : Fin M, σhSq * (R_t c c).re * (R_r r r).re
      = σhSq * (∑ c : Fin M, (R_t c c).re) * (∑ r : Fin N, (R_r r r).re) := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = σhSq * (R_t.trace).re * (R_r.trace).re := by
          simp [Matrix.trace, Matrix.diag]

/-- The channel K-factor equals the ratio of the estimated channel squared Frobenius norm to
the expected squared Frobenius norm of the Kronecker estimation error. -/
theorem channelKFactor_eq_ratio_expected_error {N M : ℕ}
    (Hhat : Matrix (Fin N) (Fin M) ℂ) {σhSq : ℝ}
    {R_r : Matrix (Fin N) (Fin N) ℂ} {R_t : Matrix (Fin M) (Fin M) ℂ}
    (hσ : 0 ≤ σhSq) (hRr : R_r.PosSemidef) (hRt : R_t.PosSemidef) :
    channelKFactor Hhat σhSq R_t R_r =
      frobeniusNormSq Hhat /
        ∫ v, frobeniusNormSq (unvec v) ∂(TauCeti.Probability.properComplexGaussianMeasure 0
          (kroneckerCov σhSq R_r R_t)) := by
  rw [channelKFactor_def, integral_frobeniusNormSq_kroneckerError hσ hRr hRt]

/-! ### 3. Projected Channel Error CSCG Law -/

/-- Linear projection matrix mapping `vec(E)` to the projected channel error vector
`χ_i = uᴴ E v_i`. -/
def projErrorMatrix {N M K : ℕ} (u : Fin N → ℂ) (V : Matrix (Fin M) (Fin K) ℂ) :
    Matrix (Fin K) (Fin M × Fin N) ℂ :=
  Matrix.of fun i p ↦ V p.1 i * star (u p.2)

/-- Evaluation lemma for `projErrorMatrix`. -/
@[simp]
theorem projErrorMatrix_apply {N M K : ℕ} (u : Fin N → ℂ) (V : Matrix (Fin M) (Fin K) ℂ)
    (i : Fin K) (p : Fin M × Fin N) :
    projErrorMatrix u V i p = V p.1 i * star (u p.2) := by rfl

/-- Representation of the projected error vector `χ = projError u E V` as a matrix-vector
product applied to `vec(E)`. -/
theorem projError_eq_mulVec {N M K : ℕ} (u : Fin N → ℂ) (E : Matrix (Fin N) (Fin M) ℂ)
    (V : Matrix (Fin M) (Fin K) ℂ) :
    projError u E V = projErrorMatrix u V *ᵥ matVec E := by
  ext i
  simp only [projError_apply, Matrix.mulVec, dotProduct, projErrorMatrix_apply, matVec_apply,
    Fintype.sum_prod_type, Pi.star_apply]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  ring

private theorem projErrorMatrix_mul_kronecker_mul_conjTranspose {N M K : ℕ}
    (u : Fin N → ℂ) (R_r : Matrix (Fin N) (Fin N) ℂ)
    (R_t : Matrix (Fin M) (Fin M) ℂ) (V : Matrix (Fin M) (Fin K) ℂ) :
    projErrorMatrix u V * (R_tᵀ ⊗ₖ R_r) * (projErrorMatrix u V)ᴴ =
      projCovBase u R_r R_t V := by
  ext i j
  rw [projCovBase_def]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, projErrorMatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Fintype.sum_prod_type, star_mul', star_star, Pi.star_apply]
  let A : Fin N → Fin N → ℂ := fun n₁ n₂ ↦ star (u n₁) * (R_r n₁ n₂ * u n₂)
  let B : Fin M → Fin M → ℂ := fun m₁ m₂ ↦ star (V m₂ j) * R_t m₂ m₁ * V m₁ i
  calc
    ∑ m₂ : Fin M, ∑ n₂ : Fin N,
        (∑ m₁ : Fin M, ∑ n₁ : Fin N,
          V m₁ i * star (u n₁) * (R_t m₂ m₁ * R_r n₁ n₂)) * (star (V m₂ j) * u n₂)
      = ∑ m₂ : Fin M, ∑ n₂ : Fin N, ∑ m₁ : Fin M, ∑ n₁ : Fin N, A n₁ n₂ * B m₁ m₂ := by
          refine Finset.sum_congr rfl fun m₂ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦ ?_
          simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun n₁ _ ↦ ?_
          dsimp only [A, B]; ring
    _ = ∑ m₂ : Fin M, ∑ n₂ : Fin N, ∑ n₁ : Fin N, ∑ m₁ : Fin M, A n₁ n₂ * B m₁ m₂ := by
          refine Finset.sum_congr rfl fun m₂ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦ Finset.sum_comm
    _ = ∑ m₂ : Fin M, ∑ n₁ : Fin N, ∑ n₂ : Fin N, ∑ m₁ : Fin M, A n₁ n₂ * B m₁ m₂ := by
          refine Finset.sum_congr rfl fun m₂ _ ↦ Finset.sum_comm
    _ = ∑ n₁ : Fin N, ∑ m₂ : Fin M, ∑ n₂ : Fin N, ∑ m₁ : Fin M, A n₁ n₂ * B m₁ m₂ :=
          Finset.sum_comm
    _ = ∑ n₁ : Fin N, ∑ n₂ : Fin N, ∑ m₂ : Fin M, ∑ m₁ : Fin M, A n₁ n₂ * B m₁ m₂ := by
          refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_comm
    _ = ∑ n₁ : Fin N, ∑ n₂ : Fin N, ∑ m₁ : Fin M, ∑ m₂ : Fin M, A n₁ n₂ * B m₁ m₂ := by
          refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦ Finset.sum_comm
    _ = (∑ n₁ : Fin N, ∑ n₂ : Fin N, A n₁ n₂) * (∑ m₁ : Fin M, ∑ m₂ : Fin M, B m₁ m₂) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ n₁ : Fin N, star (u n₁) * ∑ n₂ : Fin N, R_r n₁ n₂ * u n₂) *
          ∑ m₁ : Fin M, (∑ m₂ : Fin M, star (V m₂ j) * R_t m₂ m₁) * V m₁ i := by
          dsimp only [A, B]
          congr 1
          · refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
            rw [Finset.mul_sum]
          · refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
            rw [Finset.sum_mul]

/-- Positive semidefiniteness of the normalized projected covariance matrix `Σ₀`. -/
theorem projCovBase_posSemidef {N M K : ℕ} (u : Fin N → ℂ)
    {R_r : Matrix (Fin N) (Fin N) ℂ} {R_t : Matrix (Fin M) (Fin M) ℂ}
    (V : Matrix (Fin M) (Fin K) ℂ) (hRr : R_r.PosSemidef) (hRt : R_t.PosSemidef) :
    (projCovBase u R_r R_t V).PosSemidef := by
  rw [← projErrorMatrix_mul_kronecker_mul_conjTranspose u R_r R_t V]
  exact (hRt.transpose.kronecker hRr).mul_mul_conjTranspose_same (projErrorMatrix u V)

/-- Positive semidefiniteness of the projected covariance matrix `Σ = σ_h^2 Σ₀`. -/
theorem projCov_posSemidef {N M K : ℕ} {σhSq : ℝ} (u : Fin N → ℂ)
    {R_r : Matrix (Fin N) (Fin N) ℂ} {R_t : Matrix (Fin M) (Fin M) ℂ}
    (V : Matrix (Fin M) (Fin K) ℂ) (hσ : 0 ≤ σhSq) (hRr : R_r.PosSemidef) (hRt : R_t.PosSemidef) :
    (projCov σhSq u R_r R_t V).PosSemidef := by
  rw [projCov_def]
  have hsmul : ((σhSq : ℂ) • projCovBase u R_r R_t V) = σhSq • projCovBase u R_r R_t V := by
    ext i j; simp [Complex.real_smul]
  rw [hsmul]
  exact (projCovBase_posSemidef u V hRr hRt).smul hσ

/-- Positive definiteness of the projected covariance matrix `Σ = σ_h^2 (uᴴ R_r u) (Vᴴ R_t V)ᵀ`
under positive-definite correlation matrices, nonzero receive vector `u`, full-column-rank
precoder `V`, and positive error variance `σ_h^2`. -/
theorem projCov_posDef {N M K : ℕ} {σhSq : ℝ} {u : Fin N → ℂ}
    {R_r : Matrix (Fin N) (Fin N) ℂ} {R_t : Matrix (Fin M) (Fin M) ℂ}
    {V : Matrix (Fin M) (Fin K) ℂ}
    (hσ : 0 < σhSq) (hRr : R_r.PosDef) (hRt : R_t.PosDef)
    (hu : u ≠ 0) (hV : Function.Injective V.mulVec) :
    (projCov σhSq u R_r R_t V).PosDef := by
  rw [projCov_def, projCovBase_def]
  have hquad_pos : 0 < (star u ⬝ᵥ R_r *ᵥ u).re := hRr.re_dotProduct_pos hu
  have hquad_im : (star u ⬝ᵥ R_r *ᵥ u).im = 0 := by
    have h0 := hRr.posSemidef.dotProduct_mulVec_nonneg u
    exact (Complex.le_def.mp h0).2.symm
  have hquad_eq : star u ⬝ᵥ R_r *ᵥ u = ((star u ⬝ᵥ R_r *ᵥ u).re : ℂ) :=
    Complex.ext rfl (by simp [hquad_im])
  have hsmul : ((σhSq : ℂ) • ((star u ⬝ᵥ R_r *ᵥ u) • (Vᴴ * R_t * V)ᵀ)) =
      (σhSq * (star u ⬝ᵥ R_r *ᵥ u).re) • (Vᴴ * R_t * V)ᵀ := by
    ext i j
    rw [hquad_eq]
    simp [Complex.real_smul, mul_assoc]
  rw [hsmul]
  exact (hRt.conjTranspose_mul_mul_same hV).transpose.smul (mul_pos hσ hquad_pos)

/-- Projected channel estimation error `χ = projError u E V` follows a zero-mean proper complex
Gaussian law with covariance `projCov σ_h^2 u R_r R_t V`. -/
theorem projError_hasLaw_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {Pmeas : Measure Ω} {N M K : ℕ} {σhSq : ℝ}
    {u : Fin N → ℂ} {R_r : Matrix (Fin N) (Fin N) ℂ}
    {R_t : Matrix (Fin M) (Fin M) ℂ} {V : Matrix (Fin M) (Fin K) ℂ}
    {E : Ω → Matrix (Fin N) (Fin M) ℂ}
    (hσ : 0 ≤ σhSq) (hRr : R_r.PosSemidef) (hRt : R_t.PosSemidef)
    (hE : HasLaw (fun ω ↦ matVec (E ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0 (kroneckerCov σhSq R_r R_t)) Pmeas) :
    HasLaw (fun ω ↦ projError u (E ω) V)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (projCov σhSq u R_r R_t V)) Pmeas := by
  have hAff := hE.affine_properComplexGaussianMeasure
    (kroneckerCov_posSemidef hσ hRr hRt) (projErrorMatrix u V) 0
  have hfun : (fun ω ↦ projErrorMatrix u V *ᵥ matVec (E ω) + 0) =
      (fun ω ↦ projError u (E ω) V) := by
    funext ω
    rw [add_zero, projError_eq_mulVec]
  have hmean : projErrorMatrix u V *ᵥ (0 : Fin M × Fin N → ℂ) + 0 = 0 := by simp
  have hcov : projErrorMatrix u V * kroneckerCov σhSq R_r R_t * (projErrorMatrix u V)ᴴ =
      projCov σhSq u R_r R_t V := by
    rw [kroneckerCov_def, projCov_def, Matrix.mul_smul, Matrix.smul_mul,
      projErrorMatrix_mul_kronecker_mul_conjTranspose]
  rwa [hfun, hmean, hcov] at hAff

/-! ### 4. Planar PPP Shot-Noise Laplace Functional -/

private theorem ofReal_one_sub_exp_neg (y : ℝ) (hy : 0 ≤ y) :
    1 - (ENNReal.expNeg (ENNReal.ofReal y) : ℝ≥0∞) = ENNReal.ofReal (1 - Real.exp (-y)) := by
  rw [ENNReal.ofReal, ENNReal.expNeg_coe]
  have hexp_le : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)
  have hexp_nn : 0 ≤ Real.exp (-y) := Real.exp_nonneg _
  rw [ENNReal.ofReal, ← ENNReal.coe_one, ← ENNReal.coe_sub]
  congr 1
  ext
  simp only [Real.toNNReal_of_nonneg hy, Real.toNNReal_of_nonneg (sub_nonneg.mpr hexp_le)]
  rw [NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr hexp_le)]
  simp [Real.toNNReal_of_nonneg hexp_nn]

private theorem lintegral_Ioi_exp_neg_indicator {y : ℝ} (hy : 0 ≤ y) :
    ENNReal.ofReal (1 - Real.exp (-y)) =
      ∫⁻ t : ℝ in Set.Ioi 0,
        (Set.Iic y).indicator (fun t ↦ ENNReal.ofReal (Real.exp (-t))) t := by
  rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Set.inter_comm]
  have hset : Set.Ioi (0 : ℝ) ∩ Set.Iic y = Set.Ioc 0 y := rfl
  rw [hset]
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioc 0 y) volume :=
    (Real.continuous_exp.comp continuous_neg).integrableOn_Ioc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
  congr 1
  rw [← intervalIntegral.integral_of_le hy]
  have hderiv : ∀ t ∈ Set.uIcc 0 y,
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-x)) (Real.exp (-t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-t) * (-1)) t :=
      (hasDerivAt_id t).neg.exp
    have h2 : HasDerivAt (fun x : ℝ ↦ -Real.exp (-x)) (-(Real.exp (-t) * (-1))) t :=
      h1.fun_neg
    simpa using h2
  have hcont : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t)) volume 0 y :=
    (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 y
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
  simp [sub_eq_add_neg, add_comm]

private theorem lintegral_Ioi_id_indicator {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ r : ℝ in Set.Ioi 0, (Set.Iic R).indicator (fun r ↦ ENNReal.ofReal r) r =
      ENNReal.ofReal (R ^ 2 / 2) := by
  rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Set.inter_comm]
  have hset : Set.Ioi (0 : ℝ) ∩ Set.Iic R = Set.Ioc 0 R := rfl
  rw [hset]
  have hint : IntegrableOn (fun r : ℝ ↦ r) (Set.Ioc 0 R) volume :=
    continuous_id.integrableOn_Ioc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioc fun _ hr ↦ hr.1.le)]
  congr 1
  rw [← intervalIntegral.integral_of_le hR]
  have hderiv : ∀ r ∈ Set.uIcc 0 R, HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) r r := fun r _ ↦ by
    simpa using ((hasDerivAt_pow 2 r).div_const 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuous_id.intervalIntegrable 0 R)]
  simp

private theorem radial_lintegral_one_sub_exp_neg_rpow {α a : ℝ} (hα : 2 < α) (ha : 0 < a) :
    ∫⁻ r : ℝ in Set.Ioi 0, ENNReal.ofReal r * ENNReal.ofReal (1 - Real.exp (-(a * r ^ (-α)))) =
      ENNReal.ofReal ((1 / 2) * Real.Gamma (1 - 2 / α) * a ^ (2 / α)) := by
  have hα0 : 0 < α := by linarith
  have hstep1 :
      ∫⁻ r : ℝ in Set.Ioi 0, ENNReal.ofReal r * ENNReal.ofReal (1 - Real.exp (-(a * r ^ (-α)))) =
      ∫⁻ r : ℝ in Set.Ioi 0, ∫⁻ t : ℝ in Set.Ioi 0,
        if t ≤ a * r ^ (-α) then ENNReal.ofReal r * ENNReal.ofReal (Real.exp (-t)) else 0 := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := hr
    have hay : 0 ≤ a * r ^ (-α) := mul_nonneg ha.le (Real.rpow_nonneg hr0.le _)
    rw [lintegral_Ioi_exp_neg_indicator hay, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ≤ a * r ^ (-α)
    · simp [Set.indicator, ht]
    · simp [Set.indicator, ht]
  rw [hstep1]
  have hmeas : Measurable (Function.uncurry fun r t : ℝ ↦
      if t ≤ a * r ^ (-α) then ENNReal.ofReal r * ENNReal.ofReal (Real.exp (-t)) else 0) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ a * p.1 ^ (-α)} :=
      measurableSet_le measurable_snd (measurable_const.mul (measurable_fst.pow_const (-α)))
    exact Measurable.ite hset
      ((ENNReal.measurable_ofReal.comp measurable_fst).mul
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp measurable_snd.neg)))
      measurable_const
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  have hinner : ∀ t : ℝ, t ∈ Set.Ioi (0 : ℝ) →
      (∫⁻ r : ℝ in Set.Ioi 0,
        if t ≤ a * r ^ (-α) then ENNReal.ofReal r * ENNReal.ofReal (Real.exp (-t)) else 0) =
      ENNReal.ofReal ((1 / 2) * a ^ (2 / α)) *
        ENNReal.ofReal (Real.exp (-t) * t ^ ((1 - 2 / α) - 1)) := by
    intro t ht
    have ht0 : 0 < t := ht
    set R := (a / t) ^ (1 / α)
    have hR0 : 0 < R := Real.rpow_pos_of_pos (div_pos ha ht0) _
    have hiff : ∀ r : ℝ, 0 < r → (t ≤ a * r ^ (-α) ↔ r ≤ R) := fun r hr ↦ by
      rw [Real.rpow_neg hr.le]
      have hrα : 0 < r ^ α := Real.rpow_pos_of_pos hr α
      constructor
      · intro h
        have h1 : t * r ^ α ≤ a := by
          have := mul_le_mul_of_nonneg_right h hrα.le
          rwa [mul_assoc, inv_mul_cancel₀ hrα.ne', mul_one] at this
        have h2 : r ^ α ≤ a / t := (le_div_iff₀' ht0).mpr h1
        have h3 := Real.rpow_le_rpow hrα.le h2 (by positivity : 0 ≤ 1 / α)
        rwa [← Real.rpow_mul hr.le, mul_one_div_cancel hα0.ne', Real.rpow_one] at h3
      · intro h
        have h1 := Real.rpow_le_rpow hr.le h hα0.le
        rw [← Real.rpow_mul (div_pos ha ht0).le, one_div_mul_cancel hα0.ne', Real.rpow_one] at h1
        have h2 : t * r ^ α ≤ a := (le_div_iff₀' ht0).mp h1
        have := mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hrα.le)
        rwa [mul_assoc, mul_inv_cancel₀ hrα.ne', mul_one] at this
    have hcongr :
        (∫⁻ r : ℝ in Set.Ioi 0,
          if t ≤ a * r ^ (-α) then ENNReal.ofReal r * ENNReal.ofReal (Real.exp (-t)) else 0) =
        (∫⁻ r : ℝ in Set.Ioi 0,
          (Set.Iic R).indicator (fun r ↦ ENNReal.ofReal r) r) *
          ENNReal.ofReal (Real.exp (-t)) := by
      rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      simp only [Set.indicator, Set.mem_Iic, hiff r hr]
      split_ifs <;> simp
    rw [hcongr, lintegral_Ioi_id_indicator hR0.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hRsq : R ^ 2 = a ^ (2 / α) * t ^ (-(2 / α)) := by
      have h1 : R ^ 2 = (a / t) ^ (2 / α) := by
        rw [← Real.rpow_natCast R 2, ← Real.rpow_mul (div_pos ha ht0).le]
        congr 1
        push_cast
        ring
      rw [h1, Real.div_rpow ha.le ht0.le, div_eq_mul_inv, ← Real.rpow_neg ht0.le]
    have hexp : (1 - 2 / α) - 1 = -(2 / α) := by ring
    rw [hRsq, hexp]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hs : 0 < 1 - 2 / α := by
    rw [sub_pos, div_lt_one hα0]
    exact hα
  have hGint : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ ((1 - 2 / α) - 1)) (Set.Ioi 0) :=
    Real.GammaIntegral_convergent hs
  rw [← ofReal_integral_eq_lintegral_ofReal hGint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (le_of_lt ht) _)),
    ← Real.Gamma_eq_integral hs, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Planar Lebesgue integral `∫_{ℂ} (1 - exp(-a ‖x‖^(-α))) dx = π Γ(1 - 2/α) a^(2/α)` for
path-loss exponent `α > 2` and `a ≥ 0`. -/
theorem lintegral_one_sub_exp_neg_rpow_plane {α a : ℝ} (hα : 2 < α) (ha : 0 ≤ a) :
    ∫⁻ x : ℂ, (1 - (ENNReal.expNeg (ENNReal.ofReal (a * ‖x‖ ^ (-α))) : ℝ≥0∞)) =
      ENNReal.ofReal (Real.pi * Real.Gamma (1 - 2 / α) * a ^ (2 / α)) := by
  have hα0 : 0 < α := by linarith
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [Real.zero_rpow (div_pos (by norm_num : (0 : ℝ) < 2) hα0).ne']
  rw [← Complex.lintegral_comp_polarCoord_symm]
  have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
  rw [htarget, Measure.volume_eq_prod, ← Measure.prod_restrict]
  simp_rw [Complex.norm_polarCoord_symm]
  have hmeas : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal p.1 *
        (1 - (ENNReal.expNeg (ENNReal.ofReal (a * |p.1| ^ (-α))) : ℝ≥0∞))) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul
      (measurable_const.sub (ENNReal.continuous_coe.measurable.comp
        (ENNReal.measurable_expNeg.comp (ENNReal.measurable_ofReal.comp
          (measurable_const.mul
            ((continuous_abs.comp continuous_fst).measurable.pow_const (-α)))))))
  have hprod :
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal p.1 *
          (1 - (ENNReal.expNeg (ENNReal.ofReal (a * |p.1| ^ (-α))) : ℝ≥0∞))
        ∂((volume : Measure ℝ).restrict (Set.Ioi 0)).prod
          ((volume : Measure ℝ).restrict (Set.Ioo (-Real.pi) Real.pi)) =
      ∫⁻ r : ℝ in Set.Ioi 0, ∫⁻ _ : ℝ in Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r *
          (1 - (ENNReal.expNeg (ENNReal.ofReal (a * |r| ^ (-α))) : ℝ≥0∞)) :=
    lintegral_prod _ hmeas.aemeasurable
  simpa only [smul_eq_mul] using hprod.trans (by
    have hinner : ∀ r : ℝ, r ∈ Set.Ioi (0 : ℝ) →
        (∫⁻ _ : ℝ in Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal r *
            (1 - (ENNReal.expNeg (ENNReal.ofReal (a * |r| ^ (-α))) : ℝ≥0∞))) =
        ENNReal.ofReal (2 * Real.pi) *
          (ENNReal.ofReal r * ENNReal.ofReal (1 - Real.exp (-(a * r ^ (-α))))) := by
      intro r hr
      have hr0 : 0 < r := hr
      rw [abs_of_pos hr0,
        ofReal_one_sub_exp_neg _ (mul_nonneg ha_pos.le (Real.rpow_nonneg hr0.le _)),
        lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
      have h2pi : Real.pi - -Real.pi = 2 * Real.pi := by ring
      rw [h2pi, mul_comm]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      radial_lintegral_one_sub_exp_neg_rpow hα ha_pos,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring)

private theorem measurable_interferenceKernel {N : ℕ} (ρI α : ℝ) (u : Fin N → ℂ) (o : ℂ) :
    Measurable fun x : ℂ ↦ interferenceKernel ρI α u x o := by
  simp_rw [interferenceKernel_apply, pathLoss_apply]
  exact ENNReal.measurable_ofReal.comp
    (measurable_const.mul
      ((continuous_norm.comp (continuous_id.sub continuous_const)).measurable.pow_const (-α)))

/-- Laplace functional of the planar PPP inter-cell interference shot noise for real `s ≥ 0`. -/
theorem interCellInterference_laplaceFunctional_real {Ω : Type*} [MeasurableSpace Ω]
    {Pmeas : Measure Ω} {N : ℕ} {Φ : Ω → Measure ℂ} {lamB α ρI P d s : ℝ}
    {u : Fin N → ℂ} {o : ℂ}
    (hΦ : TauCeti.Probability.IsPoissonRandomMeasure Pmeas Φ
      ((ENNReal.ofReal lamB) • (volume : Measure ℂ)))
    (hlam : 0 ≤ lamB) (hα : 2 < α) (hρ : 0 ≤ ρI) (hP : 0 < P) (hd : 0 < d) (hs : 0 ≤ s) :
    ∫⁻ ω, (ENNReal.expNeg (ENNReal.ofReal (s / (P * pathLoss α d)) *
        interCellInterferenceENNReal Φ ρI α u ω o) : ℝ≥0∞) ∂Pmeas =
      (ENNReal.expNeg (ENNReal.ofReal
        (Real.pi * lamB * omegaCoeff α ρI P u * d ^ 2 * s ^ (2 / α))) : ℝ≥0∞) := by
  have hα0 : 0 < α := by linarith
  have hpl_pos : 0 < P * pathLoss α d := by
    rw [pathLoss_apply]
    exact mul_pos hP (Real.rpow_pos_of_pos hd _)
  have hc_nn : 0 ≤ interferenceCoupling ρI u := by
    rw [interferenceCoupling_apply]
    exact mul_nonneg hρ (sq_nonneg _)
  simp_rw [interCellInterferenceENNReal_def]
  rw [hΦ.lintegral_expNeg_ennrealShotNoise (measurable_interferenceKernel ρI α u o)
    (ENNReal.ofReal (s / (P * pathLoss α d)))]
  congr 2
  rw [lintegral_smul_measure, smul_eq_mul]
  set a := (s / (P * pathLoss α d)) * interferenceCoupling ρI u
  have ha : 0 ≤ a := mul_nonneg (div_nonneg hs hpl_pos.le) hc_nn
  have hrew : ∀ x : ℂ,
      ENNReal.ofReal (s / (P * pathLoss α d)) * interferenceKernel ρI α u x o =
        ENNReal.ofReal (a * ‖x - o‖ ^ (-α)) := fun x ↦ by
    rw [interferenceKernel_apply, ← ENNReal.ofReal_mul (div_nonneg hs hpl_pos.le)]
    congr 1
    dsimp only [a]
    simp only [pathLoss_apply]
    ring
  simp_rw [hrew]
  have hshift :
      (∫⁻ x : ℂ, (1 - (ENNReal.expNeg (ENNReal.ofReal (a * ‖x - o‖ ^ (-α))) : ℝ≥0∞))) =
      ∫⁻ x : ℂ, (1 - (ENNReal.expNeg (ENNReal.ofReal (a * ‖x‖ ^ (-α))) : ℝ≥0∞)) :=
    lintegral_sub_right_eq_self
      (fun x : ℂ ↦ 1 - (ENNReal.expNeg (ENNReal.ofReal (a * ‖x‖ ^ (-α))) : ℝ≥0∞)) o
  rw [hshift, lintegral_one_sub_exp_neg_rpow_plane hα ha, ← ENNReal.ofReal_mul hlam]
  congr 1
  have ha_eq : a = (interferenceCoupling ρI u / P) * d ^ α * s := by
    dsimp only [a]
    rw [pathLoss_apply, Real.rpow_neg hd.le]
    field_simp [hP.ne', (Real.rpow_pos_of_pos hd α).ne']
  have hd_pow : (d ^ α) ^ (2 / α) = d ^ 2 := by
    rw [← Real.rpow_mul hd.le, mul_div_cancel₀ _ hα0.ne', Real.rpow_two]
  have ha_pow : a ^ (2 / α) =
      (interferenceCoupling ρI u / P) ^ (2 / α) * d ^ 2 * s ^ (2 / α) := by
    rw [ha_eq, Real.mul_rpow (mul_nonneg (div_nonneg hc_nn hP.le) (Real.rpow_nonneg hd.le _)) hs,
      Real.mul_rpow (div_nonneg hc_nn hP.le) (Real.rpow_nonneg hd.le _), hd_pow]
  rw [ha_pow, omegaCoeff_def]
  ring

/-- The planar PPP inter-cell interference shot noise is almost surely finite for `α > 2`. -/
theorem ae_interCellInterferenceENNReal_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {Pmeas : Measure Ω} {N : ℕ} {Φ : Ω → Measure ℂ} {lamB α ρI : ℝ}
    {u : Fin N → ℂ} {o : ℂ}
    (hΦ : TauCeti.Probability.IsPoissonRandomMeasure Pmeas Φ
      ((ENNReal.ofReal lamB) • (volume : Measure ℂ)))
    (hlam : 0 ≤ lamB) (hα : 2 < α) (hρ : 0 ≤ ρI) :
    ∀ᵐ ω ∂Pmeas, interCellInterferenceENNReal Φ ρI α u ω o < ⊤ := by
  have : IsProbabilityMeasure Pmeas := hΦ.isProbabilityMeasure
  have hα0 : 0 < α := by linarith
  have hmeasI : Measurable fun ω ↦ interCellInterferenceENNReal Φ ρI α u ω o := by
    simp_rw [interCellInterferenceENNReal_def]
    exact ProbabilityTheory.measurable_ennrealShotNoise hΦ.measurable
      (measurable_interferenceKernel ρI α u o)
  set S : Set Ω := {ω | interCellInterferenceENNReal Φ ρI α u ω o < ⊤}
  have hS : MeasurableSet S := measurableSet_lt hmeasI measurable_const
  set C₁ : ℝ := Real.pi * lamB * omegaCoeff α ρI 1 u * 1 ^ 2
  have hle : ∀ n : ℕ,
      (ENNReal.expNeg (ENNReal.ofReal (C₁ * ((n + 1 : ℝ)⁻¹) ^ (2 / α))) : ℝ≥0∞) ≤
      Pmeas S := fun n ↦ by
    have hs : 0 < (n + 1 : ℝ)⁻¹ := by positivity
    have hlap := interCellInterference_laplaceFunctional_real (u := u) (o := o) hΦ hlam hα hρ
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) hs.le
    change (ENNReal.expNeg (ENNReal.ofReal (Real.pi * lamB * omegaCoeff α ρI 1 u * 1 ^ 2 *
        ((n + 1 : ℝ)⁻¹) ^ (2 / α))) : ℝ≥0∞) ≤ Pmeas S
    rw [← hlap]
    have hpt : ∀ ω : Ω,
        (ENNReal.expNeg (ENNReal.ofReal ((n + 1 : ℝ)⁻¹ / (1 * pathLoss α 1)) *
          interCellInterferenceENNReal Φ ρI α u ω o) : ℝ≥0∞) ≤ S.indicator 1 ω := fun ω ↦ by
      by_cases hω : ω ∈ S
      · simp only [Set.indicator_of_mem hω, Pi.one_apply]
        exact_mod_cast ENNReal.expNeg_le_one _
      · have htop : interCellInterferenceENNReal Φ ρI α u ω o = ⊤ := by
          simpa [S] using hω
        have hpos : ENNReal.ofReal ((n + 1 : ℝ)⁻¹ / (1 * pathLoss α 1)) ≠ 0 := by
          rw [pathLoss_apply, Real.one_rpow, mul_one, div_one]
          exact (ENNReal.ofReal_pos.mpr hs).ne'
        rw [htop, ENNReal.mul_top hpos, ENNReal.expNeg_top]
        simp
    calc
      ∫⁻ ω, (ENNReal.expNeg (ENNReal.ofReal ((n + 1 : ℝ)⁻¹ / (1 * pathLoss α 1)) *
          interCellInterferenceENNReal Φ ρI α u ω o) : ℝ≥0∞) ∂Pmeas
        ≤ ∫⁻ ω, S.indicator 1 ω ∂Pmeas := lintegral_mono hpt
      _ = Pmeas S := by rw [lintegral_indicator_one hS]
  have htend_arg : Tendsto (fun n : ℕ ↦ C₁ * ((n + 1 : ℝ)⁻¹) ^ (2 / α)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hrpow : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹) ^ (2 / α)) atTop (𝓝 0) := by
      have hcont := (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 2 / α)).continuousAt
        (x := 0)
      have h0 : (0 : ℝ) ^ (2 / α) = 0 :=
        Real.zero_rpow (div_pos (by norm_num : (0 : ℝ) < 2) hα0).ne'
      rw [← h0]
      exact hcont.tendsto.comp hinv
    simpa [mul_zero] using hrpow.const_mul C₁
  have htend : Tendsto (fun n : ℕ ↦
      (ENNReal.expNeg (ENNReal.ofReal (C₁ * ((n + 1 : ℝ)⁻¹) ^ (2 / α))) : ℝ≥0∞))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal (C₁ * ((n + 1 : ℝ)⁻¹) ^ (2 / α))) atTop (𝓝 0) := by
      have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_arg
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using h
    have h2 : Tendsto (fun n : ℕ ↦
        (ENNReal.expNeg (ENNReal.ofReal (C₁ * ((n + 1 : ℝ)⁻¹) ^ (2 / α))) : ℝ≥0∞))
        atTop (𝓝 (ENNReal.expNeg 0 : ℝ≥0∞)) :=
      (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp h1
    simpa [ENNReal.expNeg_zero] using h2
  have h1le : (1 : ℝ≥0∞) ≤ Pmeas S := le_of_tendsto htend (Eventually.of_forall hle)
  have hPS : Pmeas S = 1 := le_antisymm prob_le_one h1le
  rw [ae_iff]
  have hcompl : {ω | ¬ interCellInterferenceENNReal Φ ρI α u ω o < ⊤} = Sᶜ := rfl
  rw [hcompl, prob_compl_eq_one_sub hS, hPS, tsub_self]

/-- Bochner-integral Laplace transform of the normalized inter-cell interference for real
`s ≥ 0`. -/
theorem integral_exp_neg_interCellInterference_real {Ω : Type*} [MeasurableSpace Ω]
    {Pmeas : Measure Ω} {N : ℕ} {Φ : Ω → Measure ℂ} {lamB α ρI P d s : ℝ}
    {u : Fin N → ℂ} {o : ℂ}
    (hΦ : TauCeti.Probability.IsPoissonRandomMeasure Pmeas Φ
      ((ENNReal.ofReal lamB) • (volume : Measure ℂ)))
    (hlam : 0 ≤ lamB) (hα : 2 < α) (hρ : 0 ≤ ρI) (hP : 0 < P) (hd : 0 < d) (hs : 0 ≤ s) :
    ∫ ω, Real.exp (-s * (interCellInterference Φ ρI α u ω o / (P * pathLoss α d))) ∂Pmeas =
      Real.exp (-(Real.pi * lamB * omegaCoeff α ρI P u * d ^ 2 * s ^ (2 / α))) := by
  have : IsProbabilityMeasure Pmeas := hΦ.isProbabilityMeasure
  have hα0 : 0 < α := by linarith
  have hpl_pos : 0 < P * pathLoss α d := by
    rw [pathLoss_apply]
    exact mul_pos hP (Real.rpow_pos_of_pos hd _)
  have hmeasI : Measurable fun ω ↦ interCellInterference Φ ρI α u ω o := by
    simp_rw [interCellInterference_def, interCellInterferenceENNReal_def]
    exact ENNReal.measurable_toReal.comp
      (ProbabilityTheory.measurable_ennrealShotNoise hΦ.measurable
        (measurable_interferenceKernel ρI α u o))
  have hmeasf : Measurable fun ω ↦
      Real.exp (-s * (interCellInterference Φ ρI α u ω o / (P * pathLoss α d))) :=
    Real.measurable_exp.comp (measurable_const.mul (hmeasI.div_const _))
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
    hmeasf.aestronglyMeasurable]
  have hae_fin := ae_interCellInterferenceENNReal_lt_top (u := u) (o := o) hΦ hlam hα hρ
  have hlint_eq :
      (∫⁻ ω, ENNReal.ofReal
        (Real.exp (-s * (interCellInterference Φ ρI α u ω o / (P * pathLoss α d)))) ∂Pmeas) =
      ∫⁻ ω, (ENNReal.expNeg (ENNReal.ofReal (s / (P * pathLoss α d)) *
        interCellInterferenceENNReal Φ ρI α u ω o) : ℝ≥0∞) ∂Pmeas := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae_fin] with ω hω
    have hI_nn : 0 ≤ interCellInterference Φ ρI α u ω o := by
      rw [interCellInterference_def]
      exact ENNReal.toReal_nonneg
    have hI_eq : interCellInterferenceENNReal Φ ρI α u ω o =
        ENNReal.ofReal (interCellInterference Φ ρI α u ω o) := by
      rw [interCellInterference_def, ENNReal.ofReal_toReal hω.ne]
    rw [hI_eq, ← ENNReal.ofReal_mul (div_nonneg hs hpl_pos.le)]
    have harg_nn : 0 ≤ s / (P * pathLoss α d) * interCellInterference Φ ρI α u ω o :=
      mul_nonneg (div_nonneg hs hpl_pos.le) hI_nn
    have hmul : -s * (interCellInterference Φ ρI α u ω o / (P * pathLoss α d)) =
        -(s / (P * pathLoss α d) * interCellInterference Φ ρI α u ω o) := by ring
    rw [hmul]
    simp only [ENNReal.ofReal, ENNReal.expNeg_coe, Real.toNNReal_of_nonneg harg_nn,
      NNReal.coe_mk]
  rw [hlint_eq, interCellInterference_laplaceFunctional_real hΦ hlam hα hρ hP hd hs]
  have hC_nn : 0 ≤ Real.pi * lamB * omegaCoeff α ρI P u * d ^ 2 * s ^ (2 / α) := by
    rw [omegaCoeff_def, interferenceCoupling_apply]
    have hGs : 0 < Real.Gamma (1 - 2 / α) :=
      Real.Gamma_pos_of_pos (by rw [sub_pos, div_lt_one hα0]; exact hα)
    have hc_nn : 0 ≤ ρI * ‖star u ⬝ᵥ onesVec N‖ ^ 2 / P :=
      div_nonneg (mul_nonneg hρ (sq_nonneg _)) hP.le
    positivity
  rw [ENNReal.ofReal, ENNReal.expNeg_coe, ENNReal.coe_toReal]
  simp [Real.toNNReal_of_nonneg hC_nn, Real.toNNReal_of_nonneg (Real.exp_nonneg _)]

private theorem real_mul_exp_neg_le_inv {c y : ℝ} (hc : 0 < c) :
    y * Real.exp (-c * y) ≤ c⁻¹ := by
  have h1 : c * y ≤ Real.exp (c * y) := by
    linarith [Real.add_one_le_exp (c * y)]
  have h2 : y * Real.exp (-c * y) = (c * y) / (c * Real.exp (c * y)) := by
    rw [neg_mul, Real.exp_neg]
    field_simp [hc.ne', (Real.exp_pos (c * y)).ne']
  rw [h2, div_le_iff₀ (mul_pos hc (Real.exp_pos _))]
  calc
    c * y ≤ Real.exp (c * y) := h1
    _ = c⁻¹ * (c * Real.exp (c * y)) := by field_simp [hc.ne']

/-- Analytic continuation of the planar PPP inter-cell interference Laplace transform to the
open right half-plane `{s : ℂ | 0 < s.re}`. -/
theorem integral_cexp_neg_interCellInterference {Ω : Type*} [MeasurableSpace Ω]
    {Pmeas : Measure Ω} {N : ℕ} {Φ : Ω → Measure ℂ} {lamB α ρI P d : ℝ}
    {u : Fin N → ℂ} {o : ℂ}
    (hΦ : TauCeti.Probability.IsPoissonRandomMeasure Pmeas Φ
      ((ENNReal.ofReal lamB) • (volume : Measure ℂ)))
    (hlam : 0 ≤ lamB) (hα : 2 < α) (hρ : 0 ≤ ρI) (hP : 0 < P) (hd : 0 < d)
    {s : ℂ} (hs : 0 < s.re) :
    ∫ ω, Complex.exp (-s * ((interCellInterference Φ ρI α u ω o /
        (P * pathLoss α d) : ℝ) : ℂ)) ∂Pmeas =
      Complex.exp (-((Real.pi * lamB * omegaCoeff α ρI P u * d ^ 2 : ℝ) : ℂ) *
        s ^ ((2 / α : ℝ) : ℂ)) := by
  have : IsProbabilityMeasure Pmeas := hΦ.isProbabilityMeasure
  have hpl_pos : 0 < P * pathLoss α d := by
    rw [pathLoss_apply]
    exact mul_pos hP (Real.rpow_pos_of_pos hd _)
  set Y : Ω → ℝ := fun ω ↦ interCellInterference Φ ρI α u ω o / (P * pathLoss α d)
  have hY_nn : ∀ ω, 0 ≤ Y ω := fun ω ↦ by
    dsimp only [Y]
    rw [interCellInterference_def]
    exact div_nonneg ENNReal.toReal_nonneg hpl_pos.le
  have hY_meas : Measurable Y := by
    dsimp only [Y]
    simp_rw [interCellInterference_def, interCellInterferenceENNReal_def]
    exact (ENNReal.measurable_toReal.comp
      (ProbabilityTheory.measurable_ennrealShotNoise hΦ.measurable
        (measurable_interferenceKernel ρI α u o))).div_const _
  set C : ℝ := Real.pi * lamB * omegaCoeff α ρI P u * d ^ 2
  set U : Set ℂ := {z : ℂ | 0 < z.re}
  set g : ℂ → ℂ := fun z ↦ ∫ ω, Complex.exp (-z * (Y ω : ℂ)) ∂Pmeas
  set h : ℂ → ℂ := fun z ↦ Complex.exp (-(C : ℂ) * z ^ ((2 / α : ℝ) : ℂ))
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := fun x hx y hy a b ha hb hab ↦ by
    have hx' : 0 < x.re := hx
    have hy' : 0 < y.re := hy
    change 0 < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab; subst hab; simpa using hy'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx') (mul_nonneg hb hy'.le)
  have hU_preconn : IsPreconnected U := hU_conv.isPreconnected
  have hg_diff : DifferentiableOn ℂ g U := by
    intro z₀ hz₀
    have hz₀_pos : 0 < z₀.re := hz₀
    set ε : ℝ := z₀.re / 2 with hε_def
    have hε : 0 < ε := half_pos hz₀_pos
    have hball : Metric.ball z₀ ε ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hε
    have hF_meas : ∀ z : ℂ, AEStronglyMeasurable
        (fun ω ↦ Complex.exp (-z * (Y ω : ℂ))) Pmeas := fun z ↦
      (Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.measurable_ofReal.comp hY_meas))).aestronglyMeasurable
    have hF_int : Integrable (fun ω ↦ Complex.exp (-z₀ * (Y ω : ℂ))) Pmeas := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) (hF_meas z₀) (ae_of_all _ fun ω ↦ ?_)
      rw [Complex.norm_exp]
      have hre : (-z₀ * (Y ω : ℂ)).re = -z₀.re * Y ω := by simp
      rw [hre]
      exact Real.exp_le_one_iff.mpr (by nlinarith [hY_nn ω])
    have hF'_meas : AEStronglyMeasurable
        (fun ω ↦ -(Y ω : ℂ) * Complex.exp (-z₀ * (Y ω : ℂ))) Pmeas :=
      ((Complex.measurable_ofReal.comp hY_meas).neg.mul
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.measurable_ofReal.comp hY_meas)))).aestronglyMeasurable
    have hbound : ∀ᵐ ω ∂Pmeas, ∀ z ∈ Metric.ball z₀ ε,
        ‖-(Y ω : ℂ) * Complex.exp (-z * (Y ω : ℂ))‖ ≤ ε⁻¹ := by
      refine ae_of_all _ fun ω z hz ↦ ?_
      have hz_re : ε < z.re := by
        have hdist : |z.re - z₀.re| < ε := by
          have h1 := Complex.abs_re_le_norm (z - z₀)
          rw [Complex.sub_re] at h1
          have h2 : ‖z - z₀‖ < ε := by
            rw [← dist_eq_norm]
            exact Metric.mem_ball.mp hz
          exact h1.trans_lt h2
        linarith [(abs_lt.mp hdist).1, hε_def]
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (hY_nn ω), Complex.norm_exp]
      have hre : (-z * (Y ω : ℂ)).re = -z.re * Y ω := by simp
      rw [hre]
      calc
        Y ω * Real.exp (-z.re * Y ω) ≤ Y ω * Real.exp (-ε * Y ω) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hY_nn ω)
          nlinarith [hY_nn ω]
        _ ≤ ε⁻¹ := real_mul_exp_neg_le_inv hε
    have hderiv : ∀ᵐ ω ∂Pmeas, ∀ z ∈ Metric.ball z₀ ε,
        HasDerivAt (fun w ↦ Complex.exp (-w * (Y ω : ℂ)))
          (-(Y ω : ℂ) * Complex.exp (-z * (Y ω : ℂ))) z := by
      refine ae_of_all _ fun ω z _ ↦ ?_
      have h1 : HasDerivAt (fun w : ℂ ↦ -w * (Y ω : ℂ)) (-(Y ω : ℂ)) z := by
        simpa using (hasDerivAt_id z).neg.mul_const (Y ω : ℂ)
      simpa [mul_comm] using h1.cexp
    have hhas := hasDerivAt_integral_of_dominated_loc_of_deriv_le hball
      (Eventually.of_forall hF_meas) hF_int hF'_meas hbound (integrable_const ε⁻¹) hderiv
    exact hhas.2.differentiableAt.differentiableWithinAt
  have hh_diff : DifferentiableOn ℂ h U := by
    intro z hz
    have hslit : z ∈ Complex.slitPlane := Or.inl hz
    have hcpow : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ ((2 / α : ℝ) : ℂ)) z :=
      differentiableAt_id.cpow_const hslit
    exact ((hcpow.const_mul (-(C : ℂ))).cexp).differentiableWithinAt
  have heq_real : ∀ t : ℝ, 0 < t → g (t : ℂ) = h (t : ℂ) := fun t ht ↦ by
    dsimp only [g, h]
    have hcongr : ∀ ω : Ω, Complex.exp (-(t : ℂ) * (Y ω : ℂ)) =
        ((Real.exp (-t * Y ω) : ℝ) : ℂ) := fun ω ↦ by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_exp]
    simp_rw [hcongr]
    have hint_cast : ∫ ω, ((Real.exp (-t * Y ω) : ℝ) : ℂ) ∂Pmeas =
        ((∫ ω, Real.exp (-t * Y ω) ∂Pmeas : ℝ) : ℂ) := integral_ofReal
    rw [hint_cast,
      integral_exp_neg_interCellInterference_real hΦ hlam hα hρ hP hd ht.le,
      ← Complex.ofReal_cpow ht.le, Complex.ofReal_exp]
    congr 1
    dsimp only [C]
    push_cast
    ring
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), g z = h z := by
    rw [Filter.frequently_iff]
    intro s hs
    rcases Metric.mem_nhdsWithin_iff.mp hs with ⟨ε, hε, hsub⟩
    refine ⟨((1 + ε / 2 : ℝ) : ℂ), hsub ⟨?_, ?_⟩, heq_real (1 + ε / 2) (by linarith)⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : ((1 + ε / 2 : ℝ) : ℂ) - (1 : ℂ) = ((ε / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hdiff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    · intro heq
      have hre := congrArg Complex.re heq
      simp at hre
      linarith
  have heqOn := (hg_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
    (hh_diff.analyticOnNhd hU_open) hU_preconn (by simp [U] : (1 : ℂ) ∈ U) hfreq
  exact heqOn hs

end Papers.arxiv_2209_11390
