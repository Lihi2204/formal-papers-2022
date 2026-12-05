module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhangjie Peng, Xue Liu, Cunhua Pan, Li Li, and Jiangzhou Wang, "Multi-Pair D2D Communications Aided
by An Active RIS over Spatially Correlated Channels with Phase Noise", arXiv:2208.07840 (v1),
https://arxiv.org/abs/2208.07840, DOI: 10.1109/LWC.2022.3193868. Original paper copyright (c) 2022
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2208_07840.SystemModel
public import PaperLib.Probability.Moments.ProperComplexUnshifted
public import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Active RIS Power Balance, Phase-Noise Covariance Masking, and Cosine Double-Sum Identities

This module formalizes the pointwise RIS operator norm identities, the genuine Bochner-integral
power balance and Lemma 1 (uniform amplification factor $\eta$), the dynamic amplification noise
channel second-moment identity from Appendix A, the von Mises phase-noise covariance masking
identities $\mathbb{E}[\bm{\Phi}\mathbf{R}\bm{\Phi}^H] =
\mathbb{E}[\bm{\Phi}^H\mathbf{R}\bm{\Phi}] = \kappa^2 \mathbf{R} + (1 - \kappa^2)\mathbf{I}_N$,
and the Hermitian Euler cosine double-sum identities for arXiv:2208.07840v1. All expectations are
genuine Bochner integrals over probability spaces using canonical
`TauCeti.Probability.properComplexGaussianMeasure` and
`TauCeti.Probability.vonMisesAngleMeasure`. All results use only standard Lean axioms.

## Source correspondence

* Section II–III pointwise RIS norm identities: `norm_sq_risDiagEntry_mul`,
  `norm_sq_mul_risDiagEntry`, `sum_norm_sq_risOperator_mulVec`, `sum_norm_sq_mul_risDiag`.
* Section II, Eq. (6): `activeRisPowerBalance`, `activeRisPowerBalance_eq`.
* Section III, Lemma 1, Eq. (11):
  `integrable_sum_norm_sq_reflectingChannelVec`, `integral_sum_norm_sq_reflectingChannelVec`,
  `integral_sum_norm_sq_risOperator_reflectingChannelVec`,
  `integral_sum_norm_sq_risOperator_noise`,
  `lemma_uniformAmpFactor_iff`, `lemma_uniformAmpFactor_of_powerBalance`.
* Appendix A, line 313: `integrable_cexp_phaseNoise_mul_conj`,
  `integral_cexp_phaseNoise_mul_conj`,
  `integral_phaseNoiseMatrix_mul_mul_conjTranspose`,
  `integral_conjTranspose_mul_mul_phaseNoiseMatrix`,
  `integral_phaseNoise_spatialCorrelationMatrix`.
* Appendix A, Eq. (29): `integral_dynamicNoiseChannelNormSq_eq`.
* Appendix A, Eqs. (22)–(27) helper reductions: `sum_hermitian_masked_phase_eq`,
  `re_sum_hermitian_masked_phase_eq`, `sum_hermitian_masked_exp_mul_star_eq`,
  `re_sum_hermitian_masked_exp_mul_star_eq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2208_07840

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators Matrix ComplexOrder

/-! ### 1. Pointwise RIS Norm Identities -/

/-- Multiplying a complex scalar on the left by a diagonal active-RIS entry $\eta e^{j\varphi}$
scales its squared modulus by $\eta^2$. -/
lemma norm_sq_risDiagEntry_mul (η φ : ℝ) (z : ℂ) :
    ‖((η : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) * z‖ ^ 2 = η ^ 2 * ‖z‖ ^ 2 := by
  have hexp : ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I φ
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hexp, mul_one, mul_pow, sq_abs]

/-- Multiplying a complex scalar on the right by a diagonal active-RIS entry $\eta e^{j\varphi}$
scales its squared modulus by $\eta^2$. -/
lemma norm_sq_mul_risDiagEntry (η φ : ℝ) (z : ℂ) :
    ‖z * ((η : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))‖ ^ 2 = η ^ 2 * ‖z‖ ^ 2 := by
  rw [mul_comm, norm_sq_risDiagEntry_mul]

/-- The squared Euclidean norm of $\bm{\Lambda\Theta\Phi}\mathbf{v}$ equals
$\eta^2 \|\mathbf{v}\|^2$ pointwise for every vector $\mathbf{v} \in \mathbb{C}^N$ and every
phase-shift and phase-noise realization. -/
lemma sum_norm_sq_risOperator_mulVec {N : ℕ} (η : ℝ) (θ θ_tilde : Fin N → ℝ) (v : Fin N → ℂ) :
    (∑ n : Fin N, ‖(risOperator η θ θ_tilde *ᵥ v) n‖ ^ 2) = η ^ 2 * ∑ n : Fin N, ‖v n‖ ^ 2 := by
  rw [risOperator_eq_diagonal]
  simp only [Matrix.mulVec_diagonal, norm_sq_risDiagEntry_mul, ← Finset.mul_sum]

/-- The squared Euclidean norm of the row vector $\mathbf{v}^T \bm{\Lambda\Theta\Phi}$ equals
$\eta^2 \|\mathbf{v}\|^2$ pointwise for every $\mathbf{v} \in \mathbb{C}^N$. -/
lemma sum_norm_sq_mul_risDiag {N : ℕ} (η : ℝ) (θ θ_tilde : Fin N → ℝ) (v : Fin N → ℂ) :
    (∑ n : Fin N, ‖v n * ((η : ℂ) * Complex.exp (Complex.I * ((θ n + θ_tilde n : ℝ) : ℂ)))‖ ^ 2) =
      η ^ 2 * ∑ n : Fin N, ‖v n‖ ^ 2 := by
  simp only [norm_sq_mul_risDiagEntry, ← Finset.mul_sum]

/-! ### 2. Lemma 1 (Uniform Amplification Factor) and Dynamic Noise Norm -/

private lemma integrable_eval_properComplexGaussianMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N : ℕ} {m : Fin N → ℂ} {C : Matrix (Fin N) (Fin N) ℂ}
    {Z : Ω → Fin N → ℂ} (hZ : HasLaw Z (properComplexGaussianMeasure m C) μ) (n : Fin N) :
    Integrable (fun ω ↦ Z ω n) μ := by
  have hmem : MemLp (fun z : Fin N → ℂ ↦ z n) 1 (properComplexGaussianMeasure m C) :=
    memLp_apply_properComplexGaussianMeasure m C n 1 (by simp)
  have hint_law : Integrable (fun z : Fin N → ℂ ↦ z n) (μ.map Z) := by
    rw [hZ.map_eq]; exact memLp_one_iff_integrable.mp hmem
  exact (integrable_map_measure (continuous_apply n).aestronglyMeasurable hZ.aemeasurable).mp
    hint_law

private lemma norm_sq_add_complex (x y : ℂ) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * (x * star y).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_add]
  simp only [Complex.star_def]

private lemma posSemidef_sq_smul_one {N : ℕ} (σ : ℝ) :
    ((((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    by_cases hij : i = j <;> simp [Matrix.conjTranspose_apply, hij, eq_comm]
  · intro x
    have hcalc :
        star x ⬝ᵥ ((((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ x) =
          ((σ ^ 2 * ∑ n : Fin N, ‖x n‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
        Pi.star_apply, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Complex.star_def, mul_left_comm, Complex.conj_mul']
      push_cast
      rfl
    rw [hcalc]
    exact Complex.zero_le_real.mpr
      (mul_nonneg (sq_nonneg σ) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private lemma integrable_norm_sq_reflectingChannelVec_apply {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} (α γ : ℝ)
    {C : Matrix (Fin N) (Fin N) ℂ} (g_bar : Fin N → ℂ) {g_tilde : Ω → Fin N → ℂ}
    (hg_tilde : HasLaw g_tilde (properComplexGaussianMeasure 0 C) μ) (n : Fin N) :
    Integrable (fun ω ↦ ‖reflectingChannelVec α γ g_bar (g_tilde ω) n‖ ^ 2) μ := by
  set c₁ : ℝ := Real.sqrt (α * γ / (1 + γ))
  set c₂ : ℝ := Real.sqrt (α / (1 + γ))
  have hpoint :
      (fun ω ↦ ‖reflectingChannelVec α γ g_bar (g_tilde ω) n‖ ^ 2) =
      fun ω ↦ c₁ ^ 2 * ‖g_bar n‖ ^ 2 + c₂ ^ 2 * ‖g_tilde ω n‖ ^ 2 +
        2 * (((c₁ : ℂ) * g_bar n * (c₂ : ℂ)) * star (g_tilde ω n)).re := by
    funext ω
    rw [reflectingChannelVec_apply, norm_sq_add_complex, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
      star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
    congr 1; congr 1; congr 1
    ring
  rw [hpoint]
  have hint_sq : Integrable (fun ω ↦ ‖g_tilde ω n‖ ^ 2) μ :=
    hg_tilde.integrable_norm_sq_eval_properComplexGaussianMeasure n
  have hint_z : Integrable (fun ω ↦ g_tilde ω n) μ :=
    integrable_eval_properComplexGaussianMeasure hg_tilde n
  have hint_star : Integrable (fun ω ↦ star (g_tilde ω n)) μ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hint_z
  have hint_re :
      Integrable (fun ω ↦ (((c₁ : ℂ) * g_bar n * (c₂ : ℂ)) * star (g_tilde ω n)).re) μ :=
    Complex.reCLM.integrable_comp (hint_star.const_mul ((c₁ : ℂ) * g_bar n * (c₂ : ℂ)))
  exact ((integrable_const _).add (hint_sq.const_mul (c₂ ^ 2))).add (hint_re.const_mul 2)

/-- Integrability of the squared Euclidean norm $\|\mathbf{g}\|^2$ of a spatially correlated Rician
reflecting channel vector $\mathbf{g}$ under a proper complex Gaussian NLoS law. -/
lemma integrable_sum_norm_sq_reflectingChannelVec {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} (α γ : ℝ)
    {C : Matrix (Fin N) (Fin N) ℂ} (g_bar : Fin N → ℂ) {g_tilde : Ω → Fin N → ℂ}
    (hg_tilde : HasLaw g_tilde (properComplexGaussianMeasure 0 C) μ) :
    Integrable (fun ω ↦ ∑ n : Fin N, ‖reflectingChannelVec α γ g_bar (g_tilde ω) n‖ ^ 2) μ :=
  integrable_finsetSum Finset.univ fun n _ ↦
    integrable_norm_sq_reflectingChannelVec_apply α γ g_bar hg_tilde n

/-- Second moment of a spatially correlated Rician reflecting channel vector:
$\mathbb{E}[\|\mathbf{g}\|^2] = N \alpha$ whenever $\alpha \ge 0$, $\gamma \ge 0$, every LoS entry
has unit modulus, and $\tilde{\mathbf{g}} \sim \mathcal{CN}(0, \mathbf{R})$ with unit diagonal. -/
theorem integral_sum_norm_sq_reflectingChannelVec {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
    {α γ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    {R : Matrix (Fin N) (Fin N) ℝ}
    (hR_psd : (R.map Complex.ofReal).PosSemidef) (hR_diag : ∀ n, R n n = 1)
    {g_bar : Fin N → ℂ} (hg_bar : ∀ n, ‖g_bar n‖ = 1)
    {g_tilde : Ω → Fin N → ℂ}
    (hg_tilde : HasLaw g_tilde (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ) :
    ∫ ω, ∑ n : Fin N, ‖reflectingChannelVec α γ g_bar (g_tilde ω) n‖ ^ 2 ∂μ = (N : ℝ) * α := by
  set c₁ : ℝ := Real.sqrt (α * γ / (1 + γ))
  set c₂ : ℝ := Real.sqrt (α / (1 + γ))
  have h1γ_pos : 0 < 1 + γ := by linarith
  have hc1_sq : c₁ ^ 2 = α * γ / (1 + γ) := Real.sq_sqrt (div_nonneg (mul_nonneg hα hγ) h1γ_pos.le)
  have hc2_sq : c₂ ^ 2 = α / (1 + γ) := Real.sq_sqrt (div_nonneg hα h1γ_pos.le)
  have hc_sum : c₁ ^ 2 + c₂ ^ 2 = α := by
    rw [hc1_sq, hc2_sq]
    have h1γ_ne : 1 + γ ≠ 0 := h1γ_pos.ne'
    field_simp; ring
  rw [integral_finsetSum Finset.univ (fun n _ ↦
    integrable_norm_sq_reflectingChannelVec_apply α γ g_bar hg_tilde n)]
  have heach : ∀ n : Fin N,
      ∫ ω, ‖reflectingChannelVec α γ g_bar (g_tilde ω) n‖ ^ 2 ∂μ = α := by
    intro n
    set w : ℂ := (c₁ : ℂ) * g_bar n * (c₂ : ℂ)
    have hpoint :
        (fun ω ↦ ‖reflectingChannelVec α γ g_bar (g_tilde ω) n‖ ^ 2) =
        fun ω ↦ c₁ ^ 2 + c₂ ^ 2 * ‖g_tilde ω n‖ ^ 2 + 2 * (w * star (g_tilde ω n)).re := by
      funext ω
      rw [reflectingChannelVec_apply, norm_sq_add_complex, norm_mul, norm_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
        hg_bar n, one_pow, mul_one, star_mul, Complex.star_def, Complex.conj_ofReal,
        ← Complex.star_def]
      congr 1; congr 1; congr 1
      simp only [w]; ring
    rw [hpoint]
    have hint_sq : Integrable (fun ω ↦ ‖g_tilde ω n‖ ^ 2) μ :=
      hg_tilde.integrable_norm_sq_eval_properComplexGaussianMeasure n
    have hint_z : Integrable (fun ω ↦ g_tilde ω n) μ :=
      integrable_eval_properComplexGaussianMeasure hg_tilde n
    have hint_star : Integrable (fun ω ↦ star (g_tilde ω n)) μ :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp hint_z
    have hint_mul : Integrable (fun ω ↦ w * star (g_tilde ω n)) μ :=
      hint_star.const_mul w
    have hint_re : Integrable (fun ω ↦ (w * star (g_tilde ω n)).re) μ :=
      Complex.reCLM.integrable_comp hint_mul
    have hint12 : Integrable (fun ω ↦ c₁ ^ 2 + c₂ ^ 2 * ‖g_tilde ω n‖ ^ 2) μ :=
      (integrable_const _).add (hint_sq.const_mul (c₂ ^ 2))
    rw [integral_add hint12 (hint_re.const_mul 2),
      integral_add (integrable_const _) (hint_sq.const_mul (c₂ ^ 2)), integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_const_mul]
    have hsq_val : ∫ ω, ‖g_tilde ω n‖ ^ 2 ∂μ = 1 := by
      rw [hg_tilde.integral_norm_sq_eval_properComplexGaussianMeasure hR_psd n]
      simp [hR_diag n]
    have hcross_val : ∫ ω, (w * star (g_tilde ω n)).re ∂μ = 0 := by
      change ∫ ω, Complex.reCLM (w * star (g_tilde ω n)) ∂μ = 0
      rw [Complex.reCLM.integral_comp_comm hint_mul, integral_const_mul]
      have hstar_int : ∫ ω, star (g_tilde ω n) ∂μ = 0 := by
        change ∫ ω, Complex.conjCLE.toContinuousLinearMap (g_tilde ω n) ∂μ = 0
        rw [Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint_z,
          hg_tilde.integral_single_properComplexGaussianMeasure_zero n, map_zero]
      rw [hstar_int, mul_zero, map_zero]
    rw [hsq_val, hcross_val, mul_one, mul_zero, add_zero, hc_sum]
  simp_rw [heach]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- Second moment of the active-RIS reflected channel vector:
$\mathbb{E}[\|\bm{\Lambda\Theta\Phi}\mathbf{g}\|^2] = \eta^2 N \alpha$ for an arbitrary
phase-noise random vector $\tilde{\bm{\theta}}$. -/
theorem integral_sum_norm_sq_risOperator_reflectingChannelVec {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
    (η : ℝ) (θ : Fin N → ℝ) (θ_tilde : Ω → Fin N → ℝ)
    {α γ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    {R : Matrix (Fin N) (Fin N) ℝ}
    (hR_psd : (R.map Complex.ofReal).PosSemidef) (hR_diag : ∀ n, R n n = 1)
    {g_bar : Fin N → ℂ} (hg_bar : ∀ n, ‖g_bar n‖ = 1)
    {g_tilde : Ω → Fin N → ℂ}
    (hg_tilde : HasLaw g_tilde (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ) :
    ∫ ω, ∑ n : Fin N,
      ‖(risOperator η θ (θ_tilde ω) *ᵥ reflectingChannelVec α γ g_bar (g_tilde ω)) n‖ ^ 2 ∂μ =
    η ^ 2 * (N : ℝ) * α := by
  simp_rw [sum_norm_sq_risOperator_mulVec]
  rw [integral_const_mul,
    integral_sum_norm_sq_reflectingChannelVec hα hγ hR_psd hR_diag hg_bar hg_tilde]
  ring

/-- Second moment of the active-RIS amplified dynamic noise vector:
$\mathbb{E}[\|\bm{\Lambda\Theta\Phi}\mathbf{n}_F\|^2] = \eta^2 N \sigma_F^2$ when
$\mathbf{n}_F \sim \mathcal{CN}(0, \sigma_F^2 \mathbf{I}_N)$. -/
theorem integral_sum_norm_sq_risOperator_noise {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N : ℕ} (η : ℝ) (θ : Fin N → ℝ) (θ_tilde : Ω → Fin N → ℝ) (σ_F : ℝ)
    {n_F : Ω → Fin N → ℂ}
    (hn_F : HasLaw n_F
      (properComplexGaussianMeasure 0 (((σ_F ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) μ) :
    ∫ ω, ∑ n : Fin N, ‖(risOperator η θ (θ_tilde ω) *ᵥ n_F ω) n‖ ^ 2 ∂μ =
      η ^ 2 * (N : ℝ) * σ_F ^ 2 := by
  simp_rw [sum_norm_sq_risOperator_mulVec]
  rw [integral_const_mul,
    integral_finsetSum Finset.univ (fun n _ ↦
      hn_F.integrable_norm_sq_eval_properComplexGaussianMeasure n)]
  have heach : ∀ n : Fin N, ∫ ω, ‖n_F ω n‖ ^ 2 ∂μ = σ_F ^ 2 := by
    intro n
    rw [hn_F.integral_norm_sq_eval_properComplexGaussianMeasure (posSemidef_sq_smul_one σ_F) n]
    simp [-Complex.ofReal_pow]
  simp_rw [heach]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Active RIS amplification power balance left-hand side
$\sum_{i=1}^K P_i \mathbb{E}[\|\bm{\Lambda\Theta\Phi}\mathbf{g}_{A,i}\|^2] +
\mathbb{E}[\|\bm{\Lambda\Theta\Phi}\mathbf{n}_F\|^2]$ from Eq. (6). -/
noncomputable def activeRisPowerBalance {Ω : Type*} [MeasurableSpace Ω] {K N : ℕ}
    (μ : Measure Ω) (P : Fin K → ℝ) (η : ℝ) (θ : Fin N → ℝ) (θ_tilde : Ω → Fin N → ℝ)
    (g_A : Fin K → Ω → Fin N → ℂ) (n_F : Ω → Fin N → ℂ) : ℝ :=
  (∑ i : Fin K, P i * ∫ ω, ∑ n : Fin N, ‖(risOperator η θ (θ_tilde ω) *ᵥ g_A i ω) n‖ ^ 2 ∂μ) +
    ∫ ω, ∑ n : Fin N, ‖(risOperator η θ (θ_tilde ω) *ᵥ n_F ω) n‖ ^ 2 ∂μ

lemma activeRisPowerBalance_def {Ω : Type*} [MeasurableSpace Ω] {K N : ℕ}
    (μ : Measure Ω) (P : Fin K → ℝ) (η : ℝ) (θ : Fin N → ℝ) (θ_tilde : Ω → Fin N → ℝ)
    (g_A : Fin K → Ω → Fin N → ℂ) (n_F : Ω → Fin N → ℂ) :
    activeRisPowerBalance μ P η θ θ_tilde g_A n_F =
      (∑ i : Fin K, P i *
        ∫ ω, ∑ n : Fin N, ‖(risOperator η θ (θ_tilde ω) *ᵥ g_A i ω) n‖ ^ 2 ∂μ) +
      ∫ ω, ∑ n : Fin N, ‖(risOperator η θ (θ_tilde ω) *ᵥ n_F ω) n‖ ^ 2 ∂μ := by rfl

/-- Evaluation of the active RIS amplification power balance (Eq. (6)) via Bochner integration:
$\sum_{i=1}^K P_i \mathbb{E}[\|\bm{\Lambda\Theta\Phi}\mathbf{g}_{A,i}\|^2] +
\mathbb{E}[\|\bm{\Lambda\Theta\Phi}\mathbf{n}_F\|^2] =
\eta^2 N (\sum_{i=1}^K P_i \alpha_i + \sigma_F^2)$. -/
theorem activeRisPowerBalance_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K N : ℕ}
    (P : Fin K → ℝ) (η : ℝ) (θ : Fin N → ℝ) (θ_tilde : Ω → Fin N → ℝ)
    {α γ_A : Fin K → ℝ} (hα : ∀ i, 0 ≤ α i) (hγ_A : ∀ i, 0 ≤ γ_A i)
    {R : Matrix (Fin N) (Fin N) ℝ}
    (hR_psd : (R.map Complex.ofReal).PosSemidef) (hR_diag : ∀ n, R n n = 1)
    {g_bar_A : Fin K → Fin N → ℂ} (hg_bar_A : ∀ i n, ‖g_bar_A i n‖ = 1)
    {g_tilde_A : Fin K → Ω → Fin N → ℂ}
    (hg_tilde_A : ∀ i,
      HasLaw (g_tilde_A i) (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ)
    (σ_F : ℝ) {n_F : Ω → Fin N → ℂ}
    (hn_F : HasLaw n_F
      (properComplexGaussianMeasure 0 (((σ_F ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) μ) :
    activeRisPowerBalance μ P η θ θ_tilde
      (fun i ω ↦ reflectingChannelVec (α i) (γ_A i) (g_bar_A i) (g_tilde_A i ω)) n_F =
    η ^ 2 * (N : ℝ) * ((∑ i : Fin K, P i * α i) + σ_F ^ 2) := by
  rw [activeRisPowerBalance_def]
  have husers :
      ∀ i : Fin K,
        P i * ∫ ω, ∑ n : Fin N,
          ‖(risOperator η θ (θ_tilde ω) *ᵥ
            reflectingChannelVec (α i) (γ_A i) (g_bar_A i) (g_tilde_A i ω)) n‖ ^ 2 ∂μ =
        η ^ 2 * (N : ℝ) * (P i * α i) := by
    intro i
    rw [integral_sum_norm_sq_risOperator_reflectingChannelVec η θ θ_tilde
      (hα i) (hγ_A i) hR_psd hR_diag (hg_bar_A i) (hg_tilde_A i)]
    ring
  simp_rw [husers, ← Finset.mul_sum]
  rw [integral_sum_norm_sq_risOperator_noise η θ θ_tilde σ_F hn_F]
  ring

/-- Algebraic characterization of Lemma 1: for $\eta \ge 0$, $P_R \ge 0$, $N > 0$, and
$\sum_{i=1}^K P_i \alpha_i + \sigma_F^2 > 0$, the power balance equation
$\eta^2 N (\sum_{i=1}^K P_i \alpha_i + \sigma_F^2) = P_R$ holds if and only if
$\eta = \sqrt{P_R} / \sqrt{N (\sum_{i=1}^K P_i \alpha_i + \sigma_F^2)}$. -/
theorem lemma_uniformAmpFactor_iff {K N : ℕ} {P_R η σ_F : ℝ} {P α : Fin K → ℝ}
    (hη : 0 ≤ η) (hPR : 0 ≤ P_R) (hN : 0 < N)
    (hden : 0 < (∑ i : Fin K, P i * α i) + σ_F ^ 2) :
    η ^ 2 * (N : ℝ) * ((∑ i : Fin K, P i * α i) + σ_F ^ 2) = P_R ↔
      η = uniformAmpFactor P_R N P α σ_F := by
  set D : ℝ := (N : ℝ) * ((∑ i : Fin K, P i * α i) + σ_F ^ 2)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hD_pos : 0 < D := mul_pos hN_pos hden
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hsqrtD_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
  have hsqrtD_ne : Real.sqrt D ≠ 0 := hsqrtD_pos.ne'
  rw [uniformAmpFactor_def]
  constructor
  · intro hbal
    have hsq : η ^ 2 = P_R / D := by
      have hbal' : η ^ 2 * D = P_R := by simpa only [D, mul_assoc] using hbal
      exact eq_div_of_mul_eq hD_ne hbal'
    have hsqrt_eq : Real.sqrt (η ^ 2) = Real.sqrt (P_R / D) := congr_arg Real.sqrt hsq
    rw [Real.sqrt_sq hη, Real.sqrt_div hPR] at hsqrt_eq
    exact hsqrt_eq
  · intro hη_eq
    rw [hη_eq, div_pow, Real.sq_sqrt hPR, Real.sq_sqrt hD_pos.le]
    have hmul : P_R / D * D = P_R := div_mul_cancel₀ P_R hD_ne
    simpa only [D, mul_assoc] using hmul

/-- Lemma 1 (Eq. (11)): under the active RIS power balance constraint (Eq. (6)) with
$\eta \ge 0$, $P_R \ge 0$, $N > 0$, and $\sum_{i=1}^K P_i \alpha_i + \sigma_F^2 > 0$, the uniform
amplification factor equals $\eta = \sqrt{P_R} / \sqrt{N(\sum_{i=1}^K P_i \alpha_i + \sigma_F^2)}$.
-/
theorem lemma_uniformAmpFactor_of_powerBalance {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K N : ℕ}
    {P_R η σ_F : ℝ} {P α γ_A : Fin K → ℝ} (θ : Fin N → ℝ) (θ_tilde : Ω → Fin N → ℝ)
    (hη : 0 ≤ η) (hPR : 0 ≤ P_R) (hN : 0 < N)
    (hα : ∀ i, 0 ≤ α i) (hγ_A : ∀ i, 0 ≤ γ_A i)
    (hden : 0 < (∑ i : Fin K, P i * α i) + σ_F ^ 2)
    {R : Matrix (Fin N) (Fin N) ℝ}
    (hR_psd : (R.map Complex.ofReal).PosSemidef) (hR_diag : ∀ n, R n n = 1)
    {g_bar_A : Fin K → Fin N → ℂ} (hg_bar_A : ∀ i n, ‖g_bar_A i n‖ = 1)
    {g_tilde_A : Fin K → Ω → Fin N → ℂ}
    (hg_tilde_A : ∀ i,
      HasLaw (g_tilde_A i) (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ)
    {n_F : Ω → Fin N → ℂ}
    (hn_F : HasLaw n_F
      (properComplexGaussianMeasure 0 (((σ_F ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) μ)
    (hbal : activeRisPowerBalance μ P η θ θ_tilde
      (fun i ω ↦ reflectingChannelVec (α i) (γ_A i) (g_bar_A i) (g_tilde_A i ω)) n_F = P_R) :
    η = uniformAmpFactor P_R N P α σ_F := by
  rw [activeRisPowerBalance_eq P η θ θ_tilde hα hγ_A hR_psd hR_diag hg_bar_A hg_tilde_A σ_F hn_F]
    at hbal
  exact (lemma_uniformAmpFactor_iff hη hPR hN hden).mp hbal

/-- Appendix A, Eq. (29): expected squared norm of the dynamic-noise
amplification channel $\mathbb{E}[\|\mathbf{g}_{B,j}^T \bm{\Lambda\Theta\Phi}\|^2] =
\eta^2 N \beta_j$. -/
theorem integral_dynamicNoiseChannelNormSq_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K N : ℕ}
    (N_H : ℕ) (d_H d_V lam : ℝ) (ζ_a ζ_e : Fin K → ℝ) (j : Fin K)
    (η : ℝ) (θ : Fin N → ℝ) (θ_tilde : Ω → Fin N → ℝ)
    {β_j γ_Bj : ℝ} (hβ : 0 ≤ β_j) (hγ : 0 ≤ γ_Bj)
    {R : Matrix (Fin N) (Fin N) ℝ}
    (hR_psd : (R.map Complex.ofReal).PosSemidef) (hR_diag : ∀ n, R n n = 1)
    {g_tilde_B : Ω → Fin N → ℂ}
    (hg_tilde_B : HasLaw g_tilde_B (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ) :
    ∫ ω, ∑ n : Fin N,
      ‖reflectingChannelVec β_j γ_Bj (losVecB N N_H d_H d_V lam ζ_a ζ_e j) (g_tilde_B ω) n *
        ((η : ℂ) * Complex.exp (Complex.I * ((θ n + θ_tilde ω n : ℝ) : ℂ)))‖ ^ 2 ∂μ =
    η ^ 2 * (N : ℝ) * β_j := by
  simp_rw [sum_norm_sq_mul_risDiag]
  rw [integral_const_mul,
    integral_sum_norm_sq_reflectingChannelVec hβ hγ hR_psd hR_diag
      (norm_losVecB_apply N N_H d_H d_V lam ζ_a ζ_e j) hg_tilde_B]
  ring

/-- Matrix-transpose form of Appendix A, Eq. (29):
$\mathbb{E}[\|(\bm{\Lambda\Theta\Phi})^T \mathbf{g}_{B,j}\|^2] = \eta^2 N \beta_j$. -/
theorem integral_norm_sq_risOperator_transpose_mulVec_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K N : ℕ}
    (N_H : ℕ) (d_H d_V lam : ℝ) (ζ_a ζ_e : Fin K → ℝ) (j : Fin K)
    (η : ℝ) (θ : Fin N → ℝ) (θ_tilde : Ω → Fin N → ℝ)
    {β_j γ_Bj : ℝ} (hβ : 0 ≤ β_j) (hγ : 0 ≤ γ_Bj)
    {R : Matrix (Fin N) (Fin N) ℝ}
    (hR_psd : (R.map Complex.ofReal).PosSemidef) (hR_diag : ∀ n, R n n = 1)
    {g_tilde_B : Ω → Fin N → ℂ}
    (hg_tilde_B : HasLaw g_tilde_B (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ) :
    ∫ ω, ∑ n : Fin N,
      ‖((risOperator η θ (θ_tilde ω))ᵀ *ᵥ
        reflectingChannelVec β_j γ_Bj
          (losVecB N N_H d_H d_V lam ζ_a ζ_e j) (g_tilde_B ω)) n‖ ^ 2 ∂μ =
    η ^ 2 * (N : ℝ) * β_j := by
  simp_rw [risOperator_transpose_mulVec_apply]
  exact integral_dynamicNoiseChannelNormSq_eq N_H d_H d_V lam ζ_a ζ_e j η θ θ_tilde
    hβ hγ hR_psd hR_diag hg_tilde_B

/-! ### 3. Phase-Noise Covariance Masking via Bochner Integration -/

private lemma star_cexp_I_mul_ofReal (t : ℝ) :
    star (Complex.exp (Complex.I * (t : ℂ))) = Complex.exp (-Complex.I * (t : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp

/-- Integrability of the phase-noise correlation product
$e^{j\tilde{\theta}_p} e^{-j\tilde{\theta}_q}$ under marginal von Mises phase-noise laws. -/
lemma integrable_cexp_phaseNoise_mul_conj {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
    {θ_tilde : Ω → Fin N → ℝ} {κ_theta : ℝ}
    (hθ_law : ∀ n, HasLaw (fun ω ↦ θ_tilde ω n) (vonMisesAngleMeasure 0 κ_theta) μ)
    (p q : Fin N) :
    Integrable (fun ω ↦
      Complex.exp (Complex.I * (θ_tilde ω p : ℂ)) *
        Complex.exp (-Complex.I * (θ_tilde ω q : ℂ))) μ := by
  have hm₁ : AEStronglyMeasurable (fun ω ↦ Complex.exp (Complex.I * (θ_tilde ω p : ℂ))) μ :=
    ((by fun_prop :
        Continuous (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)))).measurable.comp_aemeasurable
      (hθ_law p).aemeasurable).aestronglyMeasurable
  have hm₂ : AEStronglyMeasurable (fun ω ↦ Complex.exp (-Complex.I * (θ_tilde ω q : ℂ))) μ :=
    ((by fun_prop :
        Continuous (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ)))).measurable.comp_aemeasurable
      (hθ_law q).aemeasurable).aestronglyMeasurable
  refine Integrable.of_bound (hm₁.mul hm₂) 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  have h1 : ‖Complex.exp (Complex.I * (θ_tilde ω p : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have h2 : ‖Complex.exp (-Complex.I * (θ_tilde ω q : ℂ))‖ = 1 := by
    have : -Complex.I * (θ_tilde ω q : ℂ) = (-(θ_tilde ω q) : ℝ) * Complex.I := by push_cast; ring
    rw [this]; exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, h1, h2, mul_one]

/-- Pairwise phase-noise expectation:
$\mathbb{E}[e^{j\tilde{\theta}_p} e^{-j\tilde{\theta}_q}] = 1$ if $p = q$ and $\kappa^2$ if
$p \ne q$, for i.i.d. zero-mean von Mises phase noise angles with concentration
$\kappa_{\tilde{\theta}} \ge 0$. -/
theorem integral_cexp_phaseNoise_mul_conj {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
    {θ_tilde : Ω → Fin N → ℝ} {κ_theta : ℝ} (hκ : 0 ≤ κ_theta)
    (hθ_indep : iIndepFun (fun n ω ↦ θ_tilde ω n) μ)
    (hθ_law : ∀ n, HasLaw (fun ω ↦ θ_tilde ω n) (vonMisesAngleMeasure 0 κ_theta) μ)
    (p q : Fin N) :
    ∫ ω, Complex.exp (Complex.I * (θ_tilde ω p : ℂ)) *
        Complex.exp (-Complex.I * (θ_tilde ω q : ℂ)) ∂μ =
      if p = q then (1 : ℂ) else ((vonMisesKappa κ_theta ^ 2 : ℝ) : ℂ) := by
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte]
    have hpoint :
        (fun ω ↦ Complex.exp (Complex.I * (θ_tilde ω p : ℂ)) *
          Complex.exp (-Complex.I * (θ_tilde ω p : ℂ))) = fun _ ↦ (1 : ℂ) := by
      funext ω
      rw [← Complex.exp_add]
      have hzero : Complex.I * (θ_tilde ω p : ℂ) + -Complex.I * (θ_tilde ω p : ℂ) = 0 := by ring
      rw [hzero, Complex.exp_zero]
    rw [hpoint, integral_const, probReal_univ, one_smul]
  · simp only [hpq, ↓reduceIte]
    have hind :
        IndepFun (fun ω ↦ Complex.exp (Complex.I * (θ_tilde ω p : ℂ)))
          (fun ω ↦ Complex.exp (-Complex.I * (θ_tilde ω q : ℂ))) μ :=
      (hθ_indep.indepFun hpq).comp
        (by fun_prop : Measurable (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))))
        (by fun_prop : Measurable (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ))))
    have hm₁ : AEStronglyMeasurable (fun ω ↦ Complex.exp (Complex.I * (θ_tilde ω p : ℂ))) μ :=
      ((by fun_prop :
          Continuous (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)))).measurable.comp_aemeasurable
        (hθ_law p).aemeasurable).aestronglyMeasurable
    have hm₂ : AEStronglyMeasurable (fun ω ↦ Complex.exp (-Complex.I * (θ_tilde ω q : ℂ))) μ :=
      ((by fun_prop :
          Continuous (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ)))).measurable.comp_aemeasurable
        (hθ_law q).aemeasurable).aestronglyMeasurable
    rw [hind.integral_fun_mul_eq_mul_integral hm₁ hm₂,
      integral_cexp_I_mul_vonMisesAngleMeasure hκ (hθ_law p),
      integral_cexp_neg_I_mul_vonMisesAngleMeasure hκ (hθ_law q),
      ← Complex.ofReal_mul, sq]

/-- Phase-noise covariance masking identity
$\mathbb{E}[\bm{\Phi}\mathbf{R}\bm{\Phi}^H] = \kappa^2 \mathbf{R} + (1 - \kappa^2)\mathbf{I}_N$
established entrywise via Bochner integration. -/
theorem integral_phaseNoiseMatrix_mul_mul_conjTranspose {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
    {θ_tilde : Ω → Fin N → ℝ} {κ_theta : ℝ} (hκ : 0 ≤ κ_theta)
    (hθ_indep : iIndepFun (fun n ω ↦ θ_tilde ω n) μ)
    (hθ_law : ∀ n, HasLaw (fun ω ↦ θ_tilde ω n) (vonMisesAngleMeasure 0 κ_theta) μ)
    {R : Matrix (Fin N) (Fin N) ℝ} (hR_diag : ∀ p, R p p = 1) (p q : Fin N) :
    ∫ ω, (phaseNoiseMatrix (θ_tilde ω) * R.map Complex.ofReal *
        (phaseNoiseMatrix (θ_tilde ω))ᴴ) p q ∂μ =
      ((((vonMisesKappa κ_theta) ^ 2 • R +
        (1 - (vonMisesKappa κ_theta) ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ)) p q : ℝ) : ℂ) := by
  have hentry : ∀ ω,
      (phaseNoiseMatrix (θ_tilde ω) * R.map Complex.ofReal *
        (phaseNoiseMatrix (θ_tilde ω))ᴴ) p q =
      (R p q : ℂ) * (Complex.exp (Complex.I * (θ_tilde ω p : ℂ)) *
        Complex.exp (-Complex.I * (θ_tilde ω q : ℂ))) := by
    intro ω
    rw [phaseNoiseMatrix_def, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
      Matrix.diagonal_mul]
    simp only [Matrix.map_apply, Pi.star_apply, star_cexp_I_mul_ofReal]
    ring
  simp_rw [hentry]
  rw [integral_const_mul, integral_cexp_phaseNoise_mul_conj hκ hθ_indep hθ_law p q]
  by_cases hpq : p = q
  · subst hpq
    simp [hR_diag p]
  · simp [hpq, Matrix.one_apply_ne hpq, mul_comm]

/-- Dual phase-noise covariance masking identity
$\mathbb{E}[\bm{\Phi}^H\mathbf{R}\bm{\Phi}] = \kappa^2 \mathbf{R} + (1 - \kappa^2)\mathbf{I}_N$
established entrywise via Bochner integration. -/
theorem integral_conjTranspose_mul_mul_phaseNoiseMatrix {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
    {θ_tilde : Ω → Fin N → ℝ} {κ_theta : ℝ} (hκ : 0 ≤ κ_theta)
    (hθ_indep : iIndepFun (fun n ω ↦ θ_tilde ω n) μ)
    (hθ_law : ∀ n, HasLaw (fun ω ↦ θ_tilde ω n) (vonMisesAngleMeasure 0 κ_theta) μ)
    {R : Matrix (Fin N) (Fin N) ℝ} (hR_diag : ∀ p, R p p = 1) (p q : Fin N) :
    ∫ ω, ((phaseNoiseMatrix (θ_tilde ω))ᴴ * R.map Complex.ofReal *
        phaseNoiseMatrix (θ_tilde ω)) p q ∂μ =
      ((((vonMisesKappa κ_theta) ^ 2 • R +
        (1 - (vonMisesKappa κ_theta) ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ)) p q : ℝ) : ℂ) := by
  have hentry : ∀ ω,
      ((phaseNoiseMatrix (θ_tilde ω))ᴴ * R.map Complex.ofReal *
        phaseNoiseMatrix (θ_tilde ω)) p q =
      (R p q : ℂ) * (Complex.exp (Complex.I * (θ_tilde ω q : ℂ)) *
        Complex.exp (-Complex.I * (θ_tilde ω p : ℂ))) := by
    intro ω
    rw [phaseNoiseMatrix_def, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
      Matrix.diagonal_mul]
    simp only [Matrix.map_apply, Pi.star_apply, star_cexp_I_mul_ofReal]
    ring
  simp_rw [hentry]
  rw [integral_const_mul, integral_cexp_phaseNoise_mul_conj hκ hθ_indep hθ_law q p]
  by_cases hpq : p = q
  · subst hpq
    simp [hR_diag p]
  · have hqp : q ≠ p := Ne.symm hpq
    simp [hqp, Matrix.one_apply_ne hpq, mul_comm]

/-- Specialization of the phase-noise covariance masking identities to the isotropic-scattering
spatial correlation matrix `spatialCorrelationMatrix`. -/
theorem integral_phaseNoise_spatialCorrelationMatrix {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
    (N_H : ℕ) (d_H d_V lam : ℝ)
    {θ_tilde : Ω → Fin N → ℝ} {κ_theta : ℝ} (hκ : 0 ≤ κ_theta)
    (hθ_indep : iIndepFun (fun n ω ↦ θ_tilde ω n) μ)
    (hθ_law : ∀ n, HasLaw (fun ω ↦ θ_tilde ω n) (vonMisesAngleMeasure 0 κ_theta) μ)
    (p q : Fin N) :
    (∫ ω, (phaseNoiseMatrix (θ_tilde ω) *
        (spatialCorrelationMatrix N N_H d_H d_V lam).map Complex.ofReal *
        (phaseNoiseMatrix (θ_tilde ω))ᴴ) p q ∂μ =
      ((((vonMisesKappa κ_theta) ^ 2 • spatialCorrelationMatrix N N_H d_H d_V lam +
        (1 - (vonMisesKappa κ_theta) ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ)) p q : ℝ) : ℂ)) ∧
    (∫ ω, ((phaseNoiseMatrix (θ_tilde ω))ᴴ *
        (spatialCorrelationMatrix N N_H d_H d_V lam).map Complex.ofReal *
        phaseNoiseMatrix (θ_tilde ω)) p q ∂μ =
      ((((vonMisesKappa κ_theta) ^ 2 • spatialCorrelationMatrix N N_H d_H d_V lam +
        (1 - (vonMisesKappa κ_theta) ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ)) p q : ℝ) : ℂ)) :=
  ⟨integral_phaseNoiseMatrix_mul_mul_conjTranspose hκ hθ_indep hθ_law
      (spatialCorrelationMatrix_diag N N_H d_H d_V lam) p q,
   integral_conjTranspose_mul_mul_phaseNoiseMatrix hκ hθ_indep hθ_law
      (spatialCorrelationMatrix_diag N N_H d_H d_V lam) p q⟩

/-! ### 4. Hermitian Euler Cosine Double-Sum Identities -/

private lemma cexp_I_add_cexp_neg_I (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) + Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) =
      ((2 * Real.cos x : ℝ) : ℂ) := by
  have h1 : Complex.I * (x : ℂ) = (x : ℂ) * Complex.I := mul_comm _ _
  have h2 : Complex.I * ((-x : ℝ) : ℂ) = (-((x : ℂ))) * Complex.I := by push_cast; ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  push_cast
  ring

private lemma finset_sum_split_trichotomy {N : ℕ} {α : Type*} [AddCommMonoid α]
    (f : Fin N → Fin N → α) :
    (∑ p : Fin N, ∑ q : Fin N, f p q) =
      (∑ p : Fin N, f p p) +
        (∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p), (f p q + f q p)) := by
  have hrow : ∀ p : Fin N,
      (∑ q : Fin N, f p q) =
        f p p + (∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p), f p q) +
          (∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ p < q), f p q) := by
    intro p
    have hunion :
        (Finset.univ : Finset (Fin N)) =
          {p} ∪ (Finset.univ.filter (fun q : Fin N ↦ q < p) ∪
            Finset.univ.filter (fun q : Fin N ↦ p < q)) := by
      ext q
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
        true_and, true_iff]
      rcases lt_trichotomy q p with hlt | rfl | hgt
      · exact Or.inr (Or.inl hlt)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hgt)
    have hdisj1 :
        Disjoint ({p} : Finset (Fin N))
          (Finset.univ.filter (fun q : Fin N ↦ q < p) ∪
            Finset.univ.filter (fun q : Fin N ↦ p < q)) := by
      rw [Finset.disjoint_singleton_left]
      simp
    have hdisj2 :
        Disjoint (Finset.univ.filter (fun q : Fin N ↦ q < p))
          (Finset.univ.filter (fun q : Fin N ↦ p < q)) := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact lt_asymm h1 h2
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdisj1, Finset.sum_singleton, Finset.sum_union hdisj2, add_assoc]
  simp_rw [hrow, Finset.sum_add_distrib]
  have hswap :
      (∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ p < q), f p q) =
        ∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p), f q p := by
    have hlhs :
        (∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ p < q), f p q) =
          ∑ p : Fin N, ∑ q : Fin N, if p < q then f p q else 0 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_filter]
    have hrhs :
        (∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p), f q p) =
          ∑ p : Fin N, ∑ q : Fin N, if q < p then f q p else 0 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_filter]
    rw [hlhs, hrhs, Finset.sum_comm]
  rw [add_assoc, hswap]

/-- Hermitian Euler cosine double-sum identity for symmetric unit-diagonal real weights `w`,
real phases `ψ`, and phase-noise mask factor `κ`. -/
theorem sum_hermitian_masked_phase_eq {N : ℕ} {w : Fin N → Fin N → ℝ}
    (hw_symm : ∀ p q, w p q = w q p) (hw_diag : ∀ p, w p p = 1)
    (ψ : Fin N → ℝ) (κ : ℝ) :
    ∑ p : Fin N, ∑ q : Fin N,
      (w p q : ℂ) * (if p = q then (1 : ℂ) else ((κ ^ 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((ψ p - ψ q : ℝ) : ℂ)) =
    (((N : ℝ) + 2 * κ ^ 2 *
      ∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p),
        w p q * Real.cos (ψ p - ψ q) : ℝ) : ℂ) := by
  rw [finset_sum_split_trichotomy]
  have hdiag :
      ∑ p : Fin N,
        (w p p : ℂ) * (if p = p then (1 : ℂ) else ((κ ^ 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((ψ p - ψ p : ℝ) : ℂ)) = (N : ℂ) := by
    simp [hw_diag]
  have hoff :
      (∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p),
        ((w p q : ℂ) * (if p = q then (1 : ℂ) else ((κ ^ 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((ψ p - ψ q : ℝ) : ℂ)) +
          (w q p : ℂ) * (if q = p then (1 : ℂ) else ((κ ^ 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((ψ q - ψ p : ℝ) : ℂ)))) =
      ((2 * κ ^ 2 *
        ∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p),
          w p q * Real.cos (ψ p - ψ q) : ℝ) : ℂ) := by
    have hterm : ∀ p : Fin N, ∀ q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p),
        (w p q : ℂ) * (if p = q then (1 : ℂ) else ((κ ^ 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((ψ p - ψ q : ℝ) : ℂ)) +
          (w q p : ℂ) * (if q = p then (1 : ℂ) else ((κ ^ 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((ψ q - ψ p : ℝ) : ℂ)) =
        ((2 * κ ^ 2 : ℝ) : ℂ) * ((w p q * Real.cos (ψ p - ψ q) : ℝ) : ℂ) := by
      intro p q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hpq : p ≠ q := ne_of_gt hq
      have hqp : q ≠ p := ne_of_lt hq
      simp only [hpq, hqp, ↓reduceIte]
      rw [hw_symm q p]
      have hneg : ψ q - ψ p = -(ψ p - ψ q) := by ring
      rw [hneg, ← mul_add, cexp_I_add_cexp_neg_I]
      push_cast; ring
    have hsum_eq :
        (∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p),
          ((w p q : ℂ) * (if p = q then (1 : ℂ) else ((κ ^ 2 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((ψ p - ψ q : ℝ) : ℂ)) +
            (w q p : ℂ) * (if q = p then (1 : ℂ) else ((κ ^ 2 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((ψ q - ψ p : ℝ) : ℂ)))) =
        ∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p),
          ((2 * κ ^ 2 : ℝ) : ℂ) * ((w p q * Real.cos (ψ p - ψ q) : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q hq ↦ hterm p q hq
    rw [hsum_eq]
    simp only [← Finset.mul_sum, ← Complex.ofReal_sum, ← Complex.ofReal_mul]
  rw [hdiag, hoff]
  push_cast
  rfl

/-- Real-part form of `sum_hermitian_masked_phase_eq`. -/
theorem re_sum_hermitian_masked_phase_eq {N : ℕ} {w : Fin N → Fin N → ℝ}
    (hw_symm : ∀ p q, w p q = w q p) (hw_diag : ∀ p, w p p = 1)
    (ψ : Fin N → ℝ) (κ : ℝ) :
    (∑ p : Fin N, ∑ q : Fin N,
      (w p q : ℂ) * (if p = q then (1 : ℂ) else ((κ ^ 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((ψ p - ψ q : ℝ) : ℂ))).re =
    (N : ℝ) + 2 * κ ^ 2 *
      ∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p),
        w p q * Real.cos (ψ p - ψ q) := by
  rw [sum_hermitian_masked_phase_eq hw_symm hw_diag ψ κ, Complex.ofReal_re]

/-- Hermitian Euler cosine double-sum identity written directly in terms of
$e^{j\psi_p} (e^{j\psi_q})^*$. -/
theorem sum_hermitian_masked_exp_mul_star_eq {N : ℕ} {w : Fin N → Fin N → ℝ}
    (hw_symm : ∀ p q, w p q = w q p) (hw_diag : ∀ p, w p p = 1)
    (ψ : Fin N → ℝ) (κ : ℝ) :
    ∑ p : Fin N, ∑ q : Fin N,
      (w p q : ℂ) * (if p = q then (1 : ℂ) else ((κ ^ 2 : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * (ψ p : ℂ)) * star (Complex.exp (Complex.I * (ψ q : ℂ)))) =
    (((N : ℝ) + 2 * κ ^ 2 *
      ∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p),
        w p q * Real.cos (ψ p - ψ q) : ℝ) : ℂ) := by
  have hpoint : ∀ p q : Fin N,
      Complex.exp (Complex.I * (ψ p : ℂ)) * star (Complex.exp (Complex.I * (ψ q : ℂ))) =
        Complex.exp (Complex.I * ((ψ p - ψ q : ℝ) : ℂ)) := by
    intro p q
    rw [star_cexp_I_mul_ofReal, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [hpoint]
  exact sum_hermitian_masked_phase_eq hw_symm hw_diag ψ κ

/-- Real-part form of `sum_hermitian_masked_exp_mul_star_eq`. -/
theorem re_sum_hermitian_masked_exp_mul_star_eq {N : ℕ} {w : Fin N → Fin N → ℝ}
    (hw_symm : ∀ p q, w p q = w q p) (hw_diag : ∀ p, w p p = 1)
    (ψ : Fin N → ℝ) (κ : ℝ) :
    (∑ p : Fin N, ∑ q : Fin N,
      (w p q : ℂ) * (if p = q then (1 : ℂ) else ((κ ^ 2 : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * (ψ p : ℂ)) * star (Complex.exp (Complex.I * (ψ q : ℂ))))).re =
    (N : ℝ) + 2 * κ ^ 2 *
      ∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q < p),
        w p q * Real.cos (ψ p - ψ q) := by
  rw [sum_hermitian_masked_exp_mul_star_eq hw_symm hw_diag ψ κ, Complex.ofReal_re]

end Papers.arxiv_2208_07840

end
