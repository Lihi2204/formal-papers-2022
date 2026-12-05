module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, "Error Guarantees for Least
   Squares Approximation with Noisy Samples in Domain Adaptation", arXiv:2204.04436,
   https://arxiv.org/abs/2204.04436. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_04436.HansonWrightBernstein
public import Papers.arxiv_2204_04436.WeightedLeastSquaresDefs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration

/-!
# Weighted Least Squares Spectral Conditioning and Noiseless `L₂` Error Bounds

This module formalizes Lemma 3.1 and Theorem 3.2 from
Section 3 of Felix Bartel, *Error Guarantees for Least Squares Approximation with Noisy Samples
in Domain Adaptation* (`arXiv:2204.04436v1`), under standard Lean axioms:

- **Spectral conditioning of the weighted design matrix (Lemma 3.1, )**:
  `spectralLowerEvent`, `spectralUpperEvent`, `weightedDesign_spectral_lower_tail`,
  `weightedDesign_spectral_upper_tail`, `weightedDesign_spectral_lower_prob`,
  `weightedDesign_spectral_upper_prob`, `weightedDesign_spectral_prob`, and `leverageRatioSup`
  specializations.
- **Noiseless weighted least squares `L₂` error bound (Theorem 3.2, )**:
  `discretizationTailEvent`, `weightedLS_discretization_on_good`,
  `weightedLS_discretization_L2_error`, `weightedLS_L2_error_noiseless`, and
  `weightedLS_L2_error_noiseless_of_memLp_top`.

## Source correspondence

* `paper_expand.tex`: Lemma `\ref{l:trand}` (lines 406–451) and
  Theorem `\ref{L2wo}` (lines 457–546).
-/

public section

namespace Papers.arxiv_2204_04436

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder
  Matrix.Norms.L2Operator Topology

/-! ### Measure, Density, Leverage-Ratio, and Eigenvalue Helpers -/

section Helpers

private lemma integrable_christoffel {m : ℕ} {D : Type*} [MeasurableSpace D] {μ : Measure D}
    (η : Fin m → D → ℂ) (ηLp : Fin m → Lp ℂ 2 μ) (hae : ∀ k, (ηLp k : D → ℂ) =ᵐ[μ] η k) :
    Integrable (fun x ↦ christoffel η x) μ := by
  have hint : ∀ k : Fin m, Integrable (fun x ↦ ‖η k x‖ ^ 2) μ := fun k ↦ by
    have hinner := Complex.reCLM.integrable_comp (L2.integrable_inner (𝕜 := ℂ) (ηLp k) (ηLp k))
    have hfun : (fun x ↦ Complex.re (inner ℂ ((ηLp k : D → ℂ) x) ((ηLp k : D → ℂ) x))) =ᵐ[μ]
        fun x ↦ ‖η k x‖ ^ 2 := by
      filter_upwards [hae k] with x hx
      rw [inner_self_eq_norm_sq_to_K, hx]; norm_cast
    exact hinner.congr hfun
  simp_rw [christoffel_apply]
  exact integrable_finsetSum Finset.univ fun k _ ↦ hint k

private lemma aemeasurable_of_ae_lp {D : Type*} [MeasurableSpace D] {μ : Measure D}
    (fLp : Lp ℂ 2 μ) {f : D → ℂ} (hae : (fLp : D → ℂ) =ᵐ[μ] f) : AEMeasurable f μ :=
  (Lp.aestronglyMeasurable fLp).aemeasurable.congr hae

private lemma integrable_density_of_isProbabilityMeasure {D : Type*} [MeasurableSpace D]
    {μ : Measure D} {ϱ : D → ℝ} (hϱ_meas : AEMeasurable ϱ μ) (hϱ_nn : ∀ x, 0 ≤ ϱ x)
    (hprob : IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x)))) :
    Integrable ϱ μ ∧ ∫ x, ϱ x ∂μ = 1 := by
  have hlt : ∫⁻ x, ENNReal.ofReal (ϱ x) ∂μ < ∞ := by
    have h1 : ∫⁻ x, ENNReal.ofReal (ϱ x) ∂μ =
        (μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))) Set.univ := by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    rw [h1, hprob.measure_univ]
    exact ENNReal.one_lt_top
  refine ⟨⟨hϱ_meas.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (.of_forall hϱ_nn)]; exact hlt⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hϱ_nn) hϱ_meas.aestronglyMeasurable]
  have h1 : ∫⁻ x, ENNReal.ofReal (ϱ x) ∂μ =
      (μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))) Set.univ := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  rw [h1, hprob.measure_univ, ENNReal.toReal_one]

private lemma nonneg_of_ae_le_withDensity {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {ϱ : D → ℝ} (hprob : IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))))
    {g : D → ℝ} (hg_nn : ∀ x, 0 ≤ g x) {C : ℝ} (hC : ∀ᵐ x ∂μ, g x ≤ C) : 0 ≤ C := by
  let ν := μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))
  have hC_ν : ∀ᵐ x ∂ν, g x ≤ C := (withDensity_absolutelyContinuous μ _).ae_le hC
  obtain ⟨x, hx⟩ := hC_ν.exists
  exact (hg_nn x).trans hx

private lemma one_le_leverage_of_neZero {m : ℕ} [NeZero m] {D : Type*} [MeasurableSpace D]
    {μ : Measure D} {ϱ : D → ℝ} (hϱ_meas : AEMeasurable ϱ μ) (hϱ_nn : ∀ x, 0 ≤ ϱ x)
    (hϱ_pos : ∀ᵐ x ∂μ, 0 < ϱ x)
    (hprob : IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))))
    {η : Fin m → D → ℂ} {ηLp : Fin m → Lp ℂ 2 μ} (hη : Orthonormal ℂ ηLp)
    (hae : ∀ k, (ηLp k : D → ℂ) =ᵐ[μ] η k)
    {R : ℝ} (hR_ae : ∀ᵐ x ∂μ, christoffel η x / ϱ x ≤ R) :
    1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ R ∧ 0 < R := by
  obtain ⟨hϱ_int, hϱ_one⟩ := integrable_density_of_isProbabilityMeasure hϱ_meas hϱ_nn hprob
  have hle_ae : ∀ᵐ x ∂μ, christoffel η x ≤ R * ϱ x := by
    filter_upwards [hϱ_pos, hR_ae] with x hpos hle
    exact (div_le_iff₀ hpos).mp hle
  have hm_le_R : (m : ℝ) ≤ R := by
    have h1 := integral_mono_ae (integrable_christoffel η ηLp hae) (hϱ_int.const_mul R) hle_ae
    rw [integral_christoffel_eq_card η ηLp hη hae, integral_const_mul, hϱ_one, mul_one] at h1
    exact h1
  have h1_le_m : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  exact ⟨h1_le_m, hm_le_R, lt_of_lt_of_le zero_lt_one (h1_le_m.trans hm_le_R)⟩

private lemma ten_mul_t_le_of_neZero {m n : ℕ} [NeZero m] {D : Type*} [MeasurableSpace D]
    {μ : Measure D} {ϱ : D → ℝ} (hϱ_meas : AEMeasurable ϱ μ) (hϱ_nn : ∀ x, 0 ≤ ϱ x)
    (hϱ_pos : ∀ᵐ x ∂μ, 0 < ϱ x)
    (hprob : IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))))
    {η : Fin m → D → ℂ} {ηLp : Fin m → Lp ℂ 2 μ} (hη : Orthonormal ℂ ηLp)
    (hae : ∀ k, (ηLp k : D → ℂ) =ᵐ[μ] η k)
    {R t : ℝ} (ht : 0 < t) (hR_ae : ∀ᵐ x ∂μ, christoffel η x / ϱ x ≤ R)
    (hle : 10 * R * (Real.log m + t) ≤ n) :
    10 * t ≤ (n : ℝ) ∧ 0 < n ∧ t ≤ (n : ℝ) := by
  obtain ⟨h1m, hmR, _⟩ :=
    one_le_leverage_of_neZero hϱ_meas hϱ_nn hϱ_pos hprob hη hae hR_ae
  have hlog : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg h1m
  have h1R : 1 ≤ R := h1m.trans hmR
  have ht_le : 10 * t ≤ 10 * R * (Real.log m + t) := by
    nlinarith [mul_le_mul_of_nonneg_right h1R ht.le]
  have h10t_le : 10 * t ≤ (n : ℝ) := ht_le.trans hle
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_pos : 0 < n := by exact_mod_cast hn_pos_real
  exact ⟨h10t_le, hn_pos, by linarith⟩

private lemma chernoff_lower_rate_ge_one_tenth :
    (1 / 10 : ℝ) ≤ 1 / 2 + (1 / 2 : ℝ) * Real.log (1 / 2) := by
  rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
  linarith [Real.log_two_lt_d9]

private lemma chernoff_upper_rate_ge_one_tenth :
    (1 / 10 : ℝ) ≤ -(1 / 2 : ℝ) + (3 / 2 : ℝ) * Real.log (3 / 2) := by
  have hexp5 : (Real.exp (2 / 5 : ℝ)) ^ 5 ≤ (3 / 2 : ℝ) ^ 5 := by
    have h1 : (Real.exp (2 / 5 : ℝ)) ^ 5 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    rw [h1]
    have hsq := pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num : 2 ≠ 0)
    nlinarith [show (2.7182818286 : ℝ) ^ 2 < (3 / 2 : ℝ) ^ 5 by norm_num]
  have hexp : Real.exp (2 / 5 : ℝ) ≤ 3 / 2 := by
    by_contra hlt; push Not at hlt
    exact absurd (pow_lt_pow_left₀ hlt (by norm_num) (by norm_num : 5 ≠ 0)) (not_lt.mpr hexp5)
  have hlog : (2 / 5 : ℝ) ≤ Real.log (3 / 2) :=
    (Real.log_exp (2 / 5 : ℝ)).symm ▸ Real.log_le_log (Real.exp_pos _) hexp
  linarith

private lemma symPart_isHermitian {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    (((1 / 2 : ℝ) : ℂ) • (M + Mᴴ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]

private lemma symPart_eq_self {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.IsHermitian) :
    ((1 / 2 : ℝ) : ℂ) • (M + Mᴴ) = M := by
  rw [hM.eq, ← two_smul ℂ M, smul_smul]; norm_num

private noncomputable def symMinEig {m : ℕ} [NeZero m] (M : Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  (symPart_isHermitian M).minEigenvalue

private noncomputable def symMaxEig {m : ℕ} [NeZero m] (M : Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  (symPart_isHermitian M).maxEigenvalue

private lemma continuous_symMinEig {m : ℕ} [NeZero m] : Continuous (@symMinEig m _) := by
  rw [continuous_iff_continuousAt]
  intro M
  change Tendsto symMinEig (𝓝 M) (𝓝 (symMinEig M))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  let δ : ℝ := ε / (2 * (m : ℝ))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hev_entry : ∀ i j : Fin m, ∀ᶠ N in 𝓝 M, ‖N i j - M i j‖ < δ := fun i j ↦ by
    have hcont : Continuous fun N : Matrix (Fin m) (Fin m) ℂ ↦ ‖N i j - M i j‖ := by fun_prop
    exact hcont.tendsto M (IsOpen.mem_nhds isOpen_Iio (by simpa using hδ))
  have hev : ∀ᶠ N in 𝓝 M, ∀ i j : Fin m, ‖N i j - M i j‖ < δ :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ hev_entry i j
  filter_upwards [hev] with N hN
  let sym : Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ :=
    fun A ↦ ((1 / 2 : ℝ) : ℂ) • (A + Aᴴ)
  have hentry : ∀ i j : Fin m, ‖sym N i j - sym M i j‖ ≤ δ := fun i j ↦ by
    have hsub : sym N i j - sym M i j =
        ((1 / 2 : ℝ) : ℂ) * ((N i j - M i j) + star (N j i - M j i)) := by
      simp only [sym, Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, star_sub]
      rw [smul_eq_mul, smul_eq_mul]; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    calc (1 / 2 : ℝ) * ‖(N i j - M i j) + star (N j i - M j i)‖
        ≤ (1 / 2 : ℝ) * (‖N i j - M i j‖ + ‖star (N j i - M j i)‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ = (1 / 2 : ℝ) * (‖N i j - M i j‖ + ‖N j i - M j i‖) := by rw [norm_star]
      _ ≤ (1 / 2 : ℝ) * (δ + δ) := by linarith [(hN i j).le, (hN j i).le]
      _ = δ := by ring
  have hnorm : ‖sym N - sym M‖ ≤ (m : ℝ) * δ := by
    simpa [Fintype.card_fin] using
      Matrix.l2_opNorm_le_card_mul_of_entry_le (A := sym N - sym M) hδ.le hentry
  have hdiff : |symMinEig N - symMinEig M| ≤ ‖sym N - sym M‖ :=
    (symPart_isHermitian N).abs_minEigenvalue_sub_le_l2_opNorm (symPart_isHermitian M)
  rw [Real.dist_eq]
  have hmδ : (m : ℝ) * δ = ε / 2 := by dsimp [δ]; field_simp [hm_pos.ne']
  linarith

private lemma symMaxEig_eq_neg_symMinEig_neg {m : ℕ} [NeZero m]
    (M : Matrix (Fin m) (Fin m) ℂ) : symMaxEig M = -symMinEig (-M) := by
  have hneg_sym : ((1 / 2 : ℝ) : ℂ) • (-M + (-M)ᴴ) = -(((1 / 2 : ℝ) : ℂ) • (M + Mᴴ)) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.conjTranspose_apply,
      star_neg]
    rw [smul_eq_mul, smul_eq_mul]; ring
  rw [symMaxEig, ← neg_neg (symPart_isHermitian M).maxEigenvalue,
    ← (symPart_isHermitian M).minEigenvalue_neg, symMinEig]
  exact congrArg Neg.neg ((symPart_isHermitian (-M)).minEigenvalue_congr hneg_sym
    (symPart_isHermitian M).neg).symm

private lemma continuous_symMaxEig {m : ℕ} [NeZero m] : Continuous (@symMaxEig m _) := by
  have heq : (@symMaxEig m _) = fun M ↦ -symMinEig (-M) := funext symMaxEig_eq_neg_symMinEig_neg
  rw [heq]; exact (continuous_symMinEig.comp continuous_neg).neg

private lemma minEigenvalue_eq_symMinEig {m : ℕ} [NeZero m] {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.IsHermitian) : hM.minEigenvalue = symMinEig M :=
  hM.minEigenvalue_congr (symPart_eq_self hM).symm (symPart_isHermitian M)

private lemma maxEigenvalue_eq_symMaxEig {m : ℕ} [NeZero m] {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.IsHermitian) : hM.maxEigenvalue = symMaxEig M := by
  rw [← neg_neg hM.maxEigenvalue, ← hM.minEigenvalue_neg, symMaxEig_eq_neg_symMinEig_neg]
  congr 1
  exact hM.neg.minEigenvalue_congr (by rw [symPart_eq_self hM.neg]) (symPart_isHermitian (-M))

private lemma minEigenvalue_smul_pos {m : ℕ} [NeZero m] {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hcM : (c • M).IsHermitian) : hcM.minEigenvalue = c * hM.minEigenvalue := by
  have hinner (x : EuclideanSpace ℂ (Fin m)) :
      RCLike.re ⟪x, (c • M).toEuclideanLin x⟫_ℂ = c * RCLike.re ⟪x, M.toEuclideanLin x⟫_ℂ := by
    have hsm : (c • M).toEuclideanLin x = (c : ℂ) • M.toEuclideanLin x := by
      ext i; simp [Matrix.toLpLin_apply, Matrix.smul_mulVec]
    rw [hsm, inner_smul_right, RCLike.re_eq_complex_re, Complex.re_ofReal_mul]
  obtain ⟨i₀, hi₀⟩ := hcM.isLeast_range_eigenvalues_minEigenvalue.1
  obtain ⟨j₀, hj₀⟩ := hM.isLeast_range_eigenvalues_minEigenvalue.1
  have hv1 : ‖hcM.eigenvectorBasis i₀‖ = 1 := hcM.eigenvectorBasis.norm_eq_one i₀
  have hv2 : ‖hM.eigenvectorBasis j₀‖ = 1 := hM.eigenvectorBasis.norm_eq_one j₀
  have hre1 : RCLike.re ⟪hcM.eigenvectorBasis i₀,
      (c • M).toEuclideanLin (hcM.eigenvectorBasis i₀)⟫_ℂ = hcM.minEigenvalue := by
    have hlin : (c • M).toEuclideanLin (hcM.eigenvectorBasis i₀) =
        (hcM.eigenvalues i₀ : ℂ) • hcM.eigenvectorBasis i₀ := by
      ext k; exact congrFun (hcM.mulVec_eigenvectorBasis i₀) k
    rw [hlin, inner_smul_right, inner_self_eq_norm_sq_to_K, hv1, RCLike.re_eq_complex_re]
    simp [hi₀]
  have hre2 : RCLike.re ⟪hM.eigenvectorBasis j₀,
      M.toEuclideanLin (hM.eigenvectorBasis j₀)⟫_ℂ = hM.minEigenvalue := by
    have hlin : M.toEuclideanLin (hM.eigenvectorBasis j₀) =
        (hM.eigenvalues j₀ : ℂ) • hM.eigenvectorBasis j₀ := by
      ext k; exact congrFun (hM.mulVec_eigenvectorBasis j₀) k
    rw [hlin, inner_smul_right, inner_self_eq_norm_sq_to_K, hv2, RCLike.re_eq_complex_re]
    simp [hj₀]
  have hge : c * hM.minEigenvalue ≤ hcM.minEigenvalue := by
    have h1 := hM.minEigenvalue_mul_norm_sq_le_re_inner (hcM.eigenvectorBasis i₀)
    rw [hv1, one_pow, mul_one] at h1
    have h2 := hinner (hcM.eigenvectorBasis i₀); rw [hre1] at h2; nlinarith
  have hle : hcM.minEigenvalue ≤ c * hM.minEigenvalue := by
    have h1 := hcM.minEigenvalue_mul_norm_sq_le_re_inner (hM.eigenvectorBasis j₀)
    rw [hv2, one_pow, mul_one] at h1
    have h2 := hinner (hM.eigenvectorBasis j₀); rw [hre2] at h2; linarith
  exact le_antisymm hle hge

private lemma maxEigenvalue_smul_pos {m : ℕ} [NeZero m] {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hcM : (c • M).IsHermitian) : hcM.maxEigenvalue = c * hM.maxEigenvalue := by
  have hneg : (c • (-M)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_neg,
      hM.eq]
  have heq : -(c • M) = c • (-M) := by ext i j; simp [Complex.real_smul]
  rw [← neg_neg hcM.maxEigenvalue, ← hcM.minEigenvalue_neg,
    hcM.neg.minEigenvalue_congr heq hneg, minEigenvalue_smul_pos hM.neg hc hneg,
    hM.minEigenvalue_neg]
  ring

private noncomputable def rankOneDesign {m : ℕ} {D : Type*} (η : Fin m → D → ℂ) (ϱ : D → ℝ)
    (n : ℕ) (x : D) : Matrix (Fin m) (Fin m) ℂ :=
  ((n : ℝ)⁻¹ * (ϱ x)⁻¹) •
    ((Matrix.of fun (_ : Fin 1) k ↦ η k x)ᴴ * Matrix.of fun (_ : Fin 1) k ↦ η k x)

private lemma rankOneDesign_apply {m : ℕ} {D : Type*} (η : Fin m → D → ℂ) (ϱ : D → ℝ)
    (n : ℕ) (x : D) (k l : Fin m) :
    rankOneDesign η ϱ n x k l =
      (((n : ℝ)⁻¹ * (ϱ x)⁻¹ : ℝ) : ℂ) * (star (η k x) * η l x) := by
  simp [rankOneDesign, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.real_smul]

private lemma rankOneDesign_posSemidef {m : ℕ} {D : Type*} (η : Fin m → D → ℂ) (ϱ : D → ℝ)
    (hϱ_nn : ∀ x, 0 ≤ ϱ x) (n : ℕ) (x : D) : (rankOneDesign η ϱ n x).PosSemidef :=
  (Matrix.posSemidef_conjTranspose_mul_self _).smul
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (inv_nonneg.mpr (hϱ_nn x)))

private lemma sum_rankOneDesign_eq {m n : ℕ} {D : Type*} (η : Fin m → D → ℂ) (ϱ : D → ℝ)
    (xs : Fin n → D) :
    ∑ i : Fin n, rankOneDesign η ϱ n (xs i) =
      (n : ℝ)⁻¹ • gramSampleMatrix η xs (fun i ↦ (ϱ (xs i))⁻¹) := by
  ext k l
  simp only [Matrix.sum_apply, rankOneDesign_apply, Matrix.smul_apply, Complex.real_smul,
    gramSampleMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.ofReal_mul, mul_assoc, mul_assoc]; rfl

private lemma sum_rankOneDesign_one_eq {m n : ℕ} {D : Type*} (η : Fin m → D → ℂ) (ϱ : D → ℝ)
    (xs : Fin n → D) :
    ∑ i : Fin n, rankOneDesign η ϱ 1 (xs i) =
      gramSampleMatrix η xs (fun i ↦ (ϱ (xs i))⁻¹) := by
  ext k l
  simp only [Matrix.sum_apply, rankOneDesign_apply, gramSampleMatrix_apply, Nat.cast_one,
    inv_one, one_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc]; rfl

private lemma rankOneDesign_aemeasurable {m : ℕ} {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {η : Fin m → D → ℂ} {ηLp : Fin m → Lp ℂ 2 μ} (hae : ∀ k, (ηLp k : D → ℂ) =ᵐ[μ] η k)
    {ϱ : D → ℝ} (hϱ_meas : AEMeasurable ϱ μ) (n : ℕ) :
    AEMeasurable (rankOneDesign η ϱ n) μ := by
  change AEMeasurable (fun x k l ↦ rankOneDesign η ϱ n x k l) μ
  rw [aemeasurable_pi_iff]
  intro k
  rw [aemeasurable_pi_iff]
  intro l
  have hfun : (fun x ↦ rankOneDesign η ϱ n x k l) =
      fun x ↦ (((n : ℝ)⁻¹ * (ϱ x)⁻¹ : ℝ) : ℂ) * (star (η k x) * η l x) :=
    funext fun x ↦ rankOneDesign_apply η ϱ n x k l
  rw [hfun]
  exact (Complex.continuous_ofReal.measurable.comp_aemeasurable
    ((hϱ_meas.inv).const_mul (n : ℝ)⁻¹)).mul
    ((continuous_star.measurable.comp_aemeasurable (aemeasurable_of_ae_lp (ηLp k) (hae k))).mul
      (aemeasurable_of_ae_lp (ηLp l) (hae l)))

private lemma rankOneDesign_le_smul_one {m n : ℕ} {D : Type*} (η : Fin m → D → ℂ) (ϱ : D → ℝ)
    {x : D} {R : ℝ} (hR : 0 ≤ R) (hϱ : 0 < ϱ x) (hlex : christoffel η x / ϱ x ≤ R) :
    rankOneDesign η ϱ n x ≤ ((n : ℝ)⁻¹ * R) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  rw [Matrix.le_iff]
  have hA_herm : (rankOneDesign η ϱ n x).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext k l
    simp only [Matrix.conjTranspose_apply, rankOneDesign_apply, star_mul', star_star]
    rw [Complex.star_def, Complex.conj_ofReal]; ring
  have h1_herm : (((n : ℝ)⁻¹ * R) • (1 : Matrix (Fin m) (Fin m) ℂ)).IsHermitian :=
    (Matrix.PosSemidef.one.smul (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) hR)).isHermitian
  have hdiff_herm : (((n : ℝ)⁻¹ * R) • (1 : Matrix (Fin m) (Fin m) ℂ) -
      rankOneDesign η ϱ n x).IsHermitian := h1_herm.sub hA_herm
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hdiff_herm fun z ↦
    RCLike.nonneg_iff.mpr ⟨?_, hdiff_herm.im_star_dotProduct_mulVec_self z⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ ‖η k x‖) (fun k ↦ ‖z k‖)
  have hnorm_sum : ‖∑ k : Fin m, η k x * z k‖ ^ 2 ≤
      christoffel η x * ∑ k : Fin m, ‖z k‖ ^ 2 := by
    have htri : ‖∑ k : Fin m, η k x * z k‖ ≤ ∑ k : Fin m, ‖η k x‖ * ‖z k‖ :=
      (norm_sum_le Finset.univ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ norm_mul _ _)
    rw [christoffel_apply]
    exact (sq_le_sq' (by linarith [norm_nonneg (∑ k : Fin m, η k x * z k)]) htri).trans hcs
  have hdot_z : Complex.re (star z ⬝ᵥ z) = ∑ k : Fin m, ‖z k‖ ^ 2 := by
    simp only [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Pi.star_apply, Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]; ring
  have hdot_A : Complex.re (star z ⬝ᵥ (rankOneDesign η ϱ n x *ᵥ z)) =
      (n : ℝ)⁻¹ * (ϱ x)⁻¹ * ‖∑ k : Fin m, η k x * z k‖ ^ 2 := by
    have hsum : star z ⬝ᵥ (rankOneDesign η ϱ n x *ᵥ z) =
        (((n : ℝ)⁻¹ * (ϱ x)⁻¹ : ℝ) : ℂ) *
          (star (∑ k : Fin m, η k x * z k) * ∑ l : Fin m, η l x * z l) := by
      simp only [dotProduct, Matrix.mulVec, rankOneDesign_apply, star_sum, star_mul',
        Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, Complex.re_ofReal_mul, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hle_form : (n : ℝ)⁻¹ * (ϱ x)⁻¹ * ‖∑ k : Fin m, η k x * z k‖ ^ 2 ≤
      (n : ℝ)⁻¹ * R * Complex.re (star z ⬝ᵥ z) := by
    have hdiv : (ϱ x)⁻¹ * christoffel η x ≤ R := by rwa [inv_mul_eq_div]
    calc (n : ℝ)⁻¹ * (ϱ x)⁻¹ * ‖∑ k : Fin m, η k x * z k‖ ^ 2
        ≤ (n : ℝ)⁻¹ * (ϱ x)⁻¹ * (christoffel η x * ∑ k : Fin m, ‖z k‖ ^ 2) := by
          gcongr
      _ = (n : ℝ)⁻¹ * ((ϱ x)⁻¹ * christoffel η x) * ∑ k : Fin m, ‖z k‖ ^ 2 := by ring
      _ ≤ (n : ℝ)⁻¹ * R * ∑ k : Fin m, ‖z k‖ ^ 2 := by gcongr
      _ = (n : ℝ)⁻¹ * R * Complex.re (star z ⬝ᵥ z) := by rw [hdot_z]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    RCLike.re_eq_complex_re, Complex.sub_re, Complex.real_smul, Complex.re_ofReal_mul, sub_nonneg]
  exact hdot_A ▸ hle_form

private lemma sum_integral_rankOneDesign_eq_one {m n : ℕ} (hn : 0 < n) {D Ω : Type*}
    [MeasurableSpace D] [MeasurableSpace Ω] {μ : Measure D} {ϱ : D → ℝ}
    (hϱ_meas : AEMeasurable ϱ μ) (hϱ_nn : ∀ x, 0 ≤ ϱ x) (hϱ_pos : ∀ᵐ x ∂μ, 0 < ϱ x)
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → D}
    (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_law : ∀ i, Measure.map (X i) P = μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x)))
    {η : Fin m → D → ℂ} {ηLp : Fin m → Lp ℂ 2 μ} (hη : Orthonormal ℂ ηLp)
    (hae : ∀ k, (ηLp k : D → ℂ) =ᵐ[μ] η k)
    {R : ℝ} (hR : 0 ≤ R) (hR_ae : ∀ᵐ x ∂μ, christoffel η x / ϱ x ≤ R) :
    ∑ i : Fin n, ∫ ω, rankOneDesign η ϱ n (X i ω) ∂P = 1 := by
  let ν := μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))
  have hν_ac : ν ≪ μ := withDensity_absolutelyContinuous μ _
  have hA_meas : AEMeasurable (rankOneDesign η ϱ n) ν :=
    (rankOneDesign_aemeasurable hae hϱ_meas n).mono_ac hν_ac
  have hle_ν :
      ∀ᵐ x ∂ν, rankOneDesign η ϱ n x ≤ ((n : ℝ)⁻¹ * R) • (1 : Matrix (Fin m) (Fin m) ℂ) :=
    hν_ac.ae_le (by
      filter_upwards [hϱ_pos, hR_ae] with x hpos hrx
      exact rankOneDesign_le_smul_one η ϱ hR hpos hrx)
  have hA_norm_ν : ∀ᵐ x ∂ν, ‖rankOneDesign η ϱ n x‖ ≤ (n : ℝ)⁻¹ * R := by
    refine hle_ν.mono fun x hx ↦ ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [show rankOneDesign η ϱ n x = 0 from Subsingleton.elim _ _, norm_zero]; positivity
    · have : NeZero m := ⟨hm.ne'⟩
      have hpsd := rankOneDesign_posSemidef η ϱ hϱ_nn n x
      rw [hpsd.l2_opNorm_eq_maxEigenvalue]
      exact (isHermitian_le_smul_one_iff_maxEigenvalue_le hpsd.isHermitian _).mp hx
  have hint_i (i : Fin n) : Integrable (fun ω ↦ rankOneDesign η ϱ n (X i ω)) P :=
    Integrable.of_bound (AEMeasurable.comp_aemeasurable'
      (by rw [hX_law i]; exact hA_meas) (hX_meas i)).aestronglyMeasurable
      ((n : ℝ)⁻¹ * R) (ae_of_ae_map (hX_meas i) (by rw [hX_law i]; exact hA_norm_ν))
  ext k l
  have hproj (i : Fin n) : (∫ ω, rankOneDesign η ϱ n (X i ω) ∂P) k l =
      ∫ ω, rankOneDesign η ϱ n (X i ω) k l ∂P := by
    let proj : Matrix (Fin m) (Fin m) ℂ →L[ℝ] ℂ :=
      { toFun := fun M ↦ M k l, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl, cont := by fun_prop }
    exact (proj.integral_comp_comm (hint_i i)).symm
  have hentry_eq (i : Fin n) : ∫ ω, rankOneDesign η ϱ n (X i ω) k l ∂P =
      ((n : ℝ)⁻¹ : ℂ) * (if k = l then 1 else 0) := by
    have hm_entry : AEStronglyMeasurable (fun x ↦ rankOneDesign η ϱ n x k l) (P.map (X i)) := by
      rw [hX_law i]
      exact (by fun_prop : Continuous fun M : Matrix (Fin m) (Fin m) ℂ ↦ M k l).measurable
        |>.comp_aemeasurable hA_meas |>.aestronglyMeasurable
    have hmap : ∫ ω, rankOneDesign η ϱ n (X i ω) k l ∂P =
        ∫ x, rankOneDesign η ϱ n x k l ∂ν := by
      have hmap_law : ν = P.map (X i) := (hX_law i).symm
      rw [hmap_law, ← integral_map (hX_meas i) hm_entry]
    rw [hmap, integral_withDensity_eq_integral_toReal_smul₀ (E := ℂ) (μ := μ)
      hϱ_meas.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr : (fun x ↦ (ENNReal.ofReal (ϱ x)).toReal • rankOneDesign η ϱ n x k l) =ᵐ[μ]
        fun x ↦ ((n : ℝ)⁻¹ : ℂ) * inner ℂ ((ηLp k : D → ℂ) x) ((ηLp l : D → ℂ) x) := by
      filter_upwards [hϱ_pos, hae k, hae l] with x hpos hxk hxl
      rw [ENNReal.toReal_ofReal hpos.le, rankOneDesign_apply, Complex.real_smul, hxk, hxl]
      push_cast
      have hne : (ϱ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      have hmul : (ϱ x : ℂ) * (((n : ℂ)⁻¹ * (ϱ x : ℂ)⁻¹) * (star (η k x) * η l x)) =
          ((n : ℂ)⁻¹) * (star (η k x) * η l x) := by field_simp [hne]
      rw [hmul, RCLike.inner_apply, starRingEnd_apply, mul_comm (η l x)]
    have hconst := integral_const_mul (μ := μ) ((n : ℝ)⁻¹ : ℂ)
      (fun x ↦ inner ℂ ((ηLp k : D → ℂ) x) ((ηLp l : D → ℂ) x))
    rw [← L2.inner_def, orthonormal_iff_ite.mp hη k l] at hconst
    rw [integral_congr_ae hcongr, hconst]
  simp only [Matrix.sum_apply, hproj, hentry_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  push_cast
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul, Matrix.one_apply]

private lemma re_inner_gram_eq_norm_sq_weightedDesign {m n : ℕ} {D : Type*} (η : Fin m → D → ℂ)
    (xs : Fin n → D) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (g : Fin m → ℂ) :
    RCLike.re ⟪WithLp.toLp 2 g,
        (gramSampleMatrix η xs w).toEuclideanLin (WithLp.toLp 2 g)⟫_ℂ =
      ‖WithLp.toLp 2 (weightedDesignMatrix η xs w *ᵥ g)‖ ^ 2 := by
  have h1 : ⟪WithLp.toLp 2 g, (gramSampleMatrix η xs w).toEuclideanLin (WithLp.toLp 2 g)⟫_ℂ =
      star g ⬝ᵥ (gramSampleMatrix η xs w *ᵥ g) := by
    simp [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [h1, gramSampleMatrix_eq_conjTranspose_mul_weightedDesign η xs hw, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec]
  have hstar : star g ᵥ* (weightedDesignMatrix η xs w)ᴴ =
      star (weightedDesignMatrix η xs w *ᵥ g) :=
    (Matrix.star_mulVec (weightedDesignMatrix η xs w) g).symm
  rw [hstar, EuclideanSpace.norm_sq_eq, dotProduct, RCLike.re_eq_complex_re, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma aemeasurable_gramSampleMatrix {m n : ℕ} {D Ω : Type*}
    [MeasurableSpace D] [MeasurableSpace Ω] {μ : Measure D} {ϱ : D → ℝ}
    (hϱ_meas : AEMeasurable ϱ μ) {P : Measure Ω} {X : Fin n → Ω → D}
    (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_law : ∀ i, Measure.map (X i) P = μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x)))
    {η : Fin m → D → ℂ} {ηLp : Fin m → Lp ℂ 2 μ} (hae : ∀ k, (ηLp k : D → ℂ) =ᵐ[μ] η k) :
    AEMeasurable (fun ω ↦ gramSampleMatrix η (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹)) P := by
  let ν := μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))
  have hν_ac : ν ≪ μ := withDensity_absolutelyContinuous μ _
  have hA_meas (i : Fin n) : AEMeasurable (fun ω ↦ rankOneDesign η ϱ 1 (X i ω)) P :=
    AEMeasurable.comp_aemeasurable'
      (by rw [hX_law i]; exact (rankOneDesign_aemeasurable hae hϱ_meas 1).mono_ac hν_ac)
      (hX_meas i)
  have heq : (fun ω ↦ gramSampleMatrix η (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹)) =
      fun ω ↦ ∑ i : Fin n, rankOneDesign η ϱ 1 (X i ω) := by
    ext ω k l
    exact (congrFun (congrFun (sum_rankOneDesign_one_eq η ϱ (fun i ↦ X i ω)) k) l).symm
  rw [heq]
  exact Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hA_meas i

end Helpers

/-! ### Lemma 3.1: Weighted Design Matrix Spectral Conditioning -/

section Lemma31

/-- The bad spectral lower-tail event `{ω | λ_min(Lᴴ W L) ≤ n / 2}` for `m ≥ 1`. -/
noncomputable def spectralLowerEvent {m n : ℕ} [NeZero m] {D Ω : Type*}
    (η : Fin m → D → ℂ) (ϱ : D → ℝ) (hϱ_nn : ∀ x, 0 ≤ ϱ x) (X : Fin n → Ω → D) : Set Ω :=
  {ω | (gramSampleMatrix_isHermitian η (fun i ↦ X i ω) (w := fun i ↦ (ϱ (X i ω))⁻¹)
    (fun i ↦ inv_nonneg.mpr (hϱ_nn (X i ω)))).minEigenvalue ≤ (n : ℝ) / 2}

theorem spectralLowerEvent_def {m n : ℕ} [NeZero m] {D Ω : Type*}
    (η : Fin m → D → ℂ) (ϱ : D → ℝ) (hϱ_nn : ∀ x, 0 ≤ ϱ x) (X : Fin n → Ω → D) :
    spectralLowerEvent η ϱ hϱ_nn X =
      {ω | (gramSampleMatrix_isHermitian η (fun i ↦ X i ω) (w := fun i ↦ (ϱ (X i ω))⁻¹)
        (fun i ↦ inv_nonneg.mpr (hϱ_nn (X i ω)))).minEigenvalue ≤ (n : ℝ) / 2} := by
  change {ω | _} = _; rfl

/-- The bad spectral upper-tail event `{ω | 3 * n / 2 ≤ λ_max(Lᴴ W L)}` for `m ≥ 1`. -/
noncomputable def spectralUpperEvent {m n : ℕ} [NeZero m] {D Ω : Type*}
    (η : Fin m → D → ℂ) (ϱ : D → ℝ) (hϱ_nn : ∀ x, 0 ≤ ϱ x) (X : Fin n → Ω → D) : Set Ω :=
  {ω | 3 * (n : ℝ) / 2 ≤ (gramSampleMatrix_isHermitian η (fun i ↦ X i ω)
    (w := fun i ↦ (ϱ (X i ω))⁻¹) (fun i ↦ inv_nonneg.mpr (hϱ_nn (X i ω)))).maxEigenvalue}

theorem spectralUpperEvent_def {m n : ℕ} [NeZero m] {D Ω : Type*}
    (η : Fin m → D → ℂ) (ϱ : D → ℝ) (hϱ_nn : ∀ x, 0 ≤ ϱ x) (X : Fin n → Ω → D) :
    spectralUpperEvent η ϱ hϱ_nn X =
      {ω | 3 * (n : ℝ) / 2 ≤ (gramSampleMatrix_isHermitian η (fun i ↦ X i ω)
        (w := fun i ↦ (ϱ (X i ω))⁻¹)
        (fun i ↦ inv_nonneg.mpr (hϱ_nn (X i ω)))).maxEigenvalue} := by
  change {ω | _} = _; rfl

theorem spectralLowerEvent_nullMeasurable {m n : ℕ} [NeZero m] {D Ω : Type*}
    [MeasurableSpace D] [MeasurableSpace Ω] {μ : Measure D} {ϱ : D → ℝ}
    (hϱ_meas : AEMeasurable ϱ μ) (hϱ_nn : ∀ x, 0 ≤ ϱ x)
    {P : Measure Ω} {X : Fin n → Ω → D} (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_law : ∀ i, Measure.map (X i) P = μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x)))
    {η : Fin m → D → ℂ} {ηLp : Fin m → Lp ℂ 2 μ}
    (hae : ∀ k, (ηLp k : D → ℂ) =ᵐ[μ] η k) :
    NullMeasurableSet (spectralLowerEvent η ϱ hϱ_nn X) P := by
  have hG := aemeasurable_gramSampleMatrix hϱ_meas hX_meas hX_law hae
  have hmin : AEMeasurable (fun ω ↦ (gramSampleMatrix_isHermitian η (fun i ↦ X i ω)
      (w := fun i ↦ (ϱ (X i ω))⁻¹) (fun i ↦ inv_nonneg.mpr (hϱ_nn (X i ω)))).minEigenvalue) P :=
    (continuous_symMinEig.measurable.comp_aemeasurable hG).congr
      (.of_forall fun ω ↦ (minEigenvalue_eq_symMinEig _).symm)
  exact hmin.nullMeasurable measurableSet_Iic

theorem spectralUpperEvent_nullMeasurable {m n : ℕ} [NeZero m] {D Ω : Type*}
    [MeasurableSpace D] [MeasurableSpace Ω] {μ : Measure D} {ϱ : D → ℝ}
    (hϱ_meas : AEMeasurable ϱ μ) (hϱ_nn : ∀ x, 0 ≤ ϱ x)
    {P : Measure Ω} {X : Fin n → Ω → D} (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_law : ∀ i, Measure.map (X i) P = μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x)))
    {η : Fin m → D → ℂ} {ηLp : Fin m → Lp ℂ 2 μ}
    (hae : ∀ k, (ηLp k : D → ℂ) =ᵐ[μ] η k) :
    NullMeasurableSet (spectralUpperEvent η ϱ hϱ_nn X) P := by
  have hG := aemeasurable_gramSampleMatrix hϱ_meas hX_meas hX_law hae
  have hmax : AEMeasurable (fun ω ↦ (gramSampleMatrix_isHermitian η (fun i ↦ X i ω)
      (w := fun i ↦ (ϱ (X i ω))⁻¹) (fun i ↦ inv_nonneg.mpr (hϱ_nn (X i ω)))).maxEigenvalue) P :=
    (continuous_symMaxEig.measurable.comp_aemeasurable hG).congr
      (.of_forall fun ω ↦ (maxEigenvalue_eq_symMaxEig _).symm)
  exact hmax.nullMeasurable measurableSet_Ici

private lemma spectral_chernoff_setup {m n : ℕ} [NeZero m] (hn : 0 < n) {D Ω : Type*}
    [MeasurableSpace D] [MeasurableSpace Ω] {μ : Measure D} {ϱ : D → ℝ}
    (hϱ_meas : AEMeasurable ϱ μ) (hϱ_nn : ∀ x, 0 ≤ ϱ x) (hϱ_pos : ∀ᵐ x ∂μ, 0 < ϱ x)
    (hprob : IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))))
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → D}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_law : ∀ i, Measure.map (X i) P = μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x)))
    {η : Fin m → D → ℂ} {ηLp : Fin m → Lp ℂ 2 μ} (hη : Orthonormal ℂ ηLp)
    (hae : ∀ k, (ηLp k : D → ℂ) =ᵐ[μ] η k)
    {R : ℝ} (hR_ae : ∀ᵐ x ∂μ, christoffel η x / ϱ x ≤ R) :
    let A : Fin n → Ω → Matrix (Fin m) (Fin m) ℂ := fun i ω ↦ rankOneDesign η ϱ n (X i ω)
    0 < R ∧ iIndepFun A P ∧ (∀ i, AEMeasurable (A i) P) ∧
      (∀ i ω, (A i ω).PosSemidef) ∧
      (∀ i, ∀ᵐ ω ∂P, A i ω ≤ ((n : ℝ)⁻¹ * R) • (1 : Matrix (Fin m) (Fin m) ℂ)) ∧
      ∑ i : Fin n, ∫ ω, A i ω ∂P = 1 := by
  obtain ⟨_, _, hR_pos⟩ := one_le_leverage_of_neZero hϱ_meas hϱ_nn hϱ_pos hprob hη hae hR_ae
  let ν := μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))
  have hν_ac : ν ≪ μ := withDensity_absolutelyContinuous μ _
  have hle_ν :
      ∀ᵐ x ∂ν, rankOneDesign η ϱ n x ≤ ((n : ℝ)⁻¹ * R) • (1 : Matrix (Fin m) (Fin m) ℂ) :=
    hν_ac.ae_le (by
      filter_upwards [hϱ_pos, hR_ae] with x hpos hrx
      exact rankOneDesign_le_smul_one η ϱ hR_pos.le hpos hrx)
  refine ⟨hR_pos,
    hX_indep.comp₀ (fun _ ↦ rankOneDesign η ϱ n) hX_meas fun i ↦ by
      rw [hX_law i]; exact (rankOneDesign_aemeasurable hae hϱ_meas n).mono_ac hν_ac,
    fun i ↦ AEMeasurable.comp_aemeasurable'
      (by rw [hX_law i]; exact (rankOneDesign_aemeasurable hae hϱ_meas n).mono_ac hν_ac)
      (hX_meas i),
    fun i ω ↦ rankOneDesign_posSemidef η ϱ hϱ_nn n (X i ω),
    fun i ↦ ae_of_ae_map (hX_meas i) (by rw [hX_law i]; exact hle_ν),
    sum_integral_rankOneDesign_eq_one hn hϱ_meas hϱ_nn hϱ_pos hX_meas hX_law hη hae hR_pos.le
      hR_ae⟩

private lemma spectral_chernoff_exp_finish {m n : ℕ} [NeZero m] (hn : 0 < n)
    {R t rate : ℝ} (hR : 0 < R) (hrate : 1 / 10 ≤ rate)
    (hle : 10 * R * (Real.log m + t) ≤ n) :
    (m : ℝ) * Real.exp (-(1 / ((n : ℝ)⁻¹ * R)) * rate) ≤ Real.exp (-t) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : 1 / ((n : ℝ)⁻¹ * R) = (n : ℝ) / R := by field_simp [hn_pos.ne', hR.ne']
  rw [h1]
  have hmul : (n : ℝ) / (10 * R) ≤ ((n : ℝ) / R) * rate := by
    calc (n : ℝ) / (10 * R) = ((n : ℝ) / R) * (1 / 10) := by ring
      _ ≤ ((n : ℝ) / R) * rate := mul_le_mul_of_nonneg_left hrate (div_nonneg hn_pos.le hR.le)
  have hlogt : Real.log (m : ℝ) + t ≤ (n : ℝ) / (10 * R) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 10 * R)]; linarith
  have hexp : Real.exp (-((n : ℝ) / R) * rate) ≤ Real.exp (-(Real.log (m : ℝ) + t)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  refine (mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg m)).trans_eq ?_
  rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hm_pos]
  calc (m : ℝ) * ((m : ℝ)⁻¹ * Real.exp (-t))
      = ((m : ℝ) * (m : ℝ)⁻¹) * Real.exp (-t) := by ring
    _ = Real.exp (-t) := by rw [mul_inv_cancel₀ hm_pos.ne', one_mul]

/-- **Matrix Chernoff spectral lower tail on `gramSampleMatrix`** (`m ≥ 1`, `n ≥ 1`):
`P.real (spectralLowerEvent η ϱ hϱ_nn X) ≤ Real.exp (-t)`. -/
theorem spectralLowerEvent_prob_le {m n : ℕ} [NeZero m] (hn : 0 < n) {D Ω : Type*}
    [MeasurableSpace D] [MeasurableSpace Ω] {μ : Measure D} {ϱ : D → ℝ}
    (hϱ_meas : AEMeasurable ϱ μ) (hϱ_nn : ∀ x, 0 ≤ ϱ x) (hϱ_pos : ∀ᵐ x ∂μ, 0 < ϱ x)
    (hprob : IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))))
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → D}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_law : ∀ i, Measure.map (X i) P = μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x)))
    {η : Fin m → D → ℂ} {ηLp : Fin m → Lp ℂ 2 μ} (hη : Orthonormal ℂ ηLp)
    (hae : ∀ k, (ηLp k : D → ℂ) =ᵐ[μ] η k)
    {R t : ℝ} (hR_ae : ∀ᵐ x ∂μ, christoffel η x / ϱ x ≤ R)
    (hle : 10 * R * (Real.log m + t) ≤ n) :
    P.real (spectralLowerEvent η ϱ hϱ_nn X) ≤ Real.exp (-t) := by
  obtain ⟨hR_pos, hA_indep, hA_meas, hA_psd, hA_le, hmean_eq⟩ :=
    spectral_chernoff_setup hn hϱ_meas hϱ_nn hϱ_pos hprob hX_indep hX_meas hX_law hη hae hR_ae
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hR'_pos : 0 < (n : ℝ)⁻¹ * R := mul_pos (inv_pos.mpr hn_pos) hR_pos
  have hchern := matrix_chernoff_lambdaMin_le_log hA_indep hA_meas hA_psd hR'_pos hA_le
    (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hmean_min :
      (isHermitian_sum_integral_posSemidef hA_meas hA_psd hR'_pos hA_le).minEigenvalue = 1 :=
    ((isHermitian_sum_integral_posSemidef hA_meas hA_psd hR'_pos hA_le).minEigenvalue_congr
      hmean_eq Matrix.isHermitian_one).trans Matrix.IsHermitian.minEigenvalue_one
  have hev_eq : spectralLowerEvent η ϱ hϱ_nn X =
      {ω | (isHermitian_sum_posSemidef hA_psd ω).minEigenvalue ≤
        (1 - 1 / 2) * (isHermitian_sum_integral_posSemidef
          hA_meas hA_psd hR'_pos hA_le).minEigenvalue} := by
    ext ω
    simp only [Set.mem_ofPred_eq, spectralLowerEvent_def, hmean_min, mul_one]
    have hS : (∑ i : Fin n, rankOneDesign η ϱ n (X i ω)) =
        (n : ℝ)⁻¹ • gramSampleMatrix η (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹) :=
      sum_rankOneDesign_eq η ϱ (fun i ↦ X i ω)
    have hG := gramSampleMatrix_isHermitian η (fun i ↦ X i ω) (w := fun i ↦ (ϱ (X i ω))⁻¹)
      (fun i ↦ inv_nonneg.mpr (hϱ_nn (X i ω)))
    have hSc : ((n : ℝ)⁻¹ • gramSampleMatrix η (fun i ↦ X i ω)
        (fun i ↦ (ϱ (X i ω))⁻¹)).IsHermitian := hS ▸ isHermitian_sum_posSemidef hA_psd ω
    have hhalf : (1 - 1 / 2 : ℝ) = (n : ℝ)⁻¹ * ((n : ℝ) / 2) := by
      field_simp [hn_pos.ne']; norm_num
    rw [(isHermitian_sum_posSemidef hA_psd ω).minEigenvalue_congr hS hSc,
      minEigenvalue_smul_pos hG (inv_pos.mpr hn_pos) hSc, hhalf,
      mul_le_mul_iff_right₀ (inv_pos.mpr hn_pos)]
  rw [hev_eq]
  refine hchern.trans ?_
  rw [hmean_min, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  exact spectral_chernoff_exp_finish hn hR_pos chernoff_lower_rate_ge_one_tenth hle

/-- **Matrix Chernoff spectral upper tail on `gramSampleMatrix`** (`m ≥ 1`, `n ≥ 1`):
`P.real (spectralUpperEvent η ϱ hϱ_nn X) ≤ Real.exp (-t)`. -/
theorem spectralUpperEvent_prob_le {m n : ℕ} [NeZero m] (hn : 0 < n) {D Ω : Type*}
    [MeasurableSpace D] [MeasurableSpace Ω] {μ : Measure D} {ϱ : D → ℝ}
    (hϱ_meas : AEMeasurable ϱ μ) (hϱ_nn : ∀ x, 0 ≤ ϱ x) (hϱ_pos : ∀ᵐ x ∂μ, 0 < ϱ x)
    (hprob : IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))))
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → D}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_law : ∀ i, Measure.map (X i) P = μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x)))
    {η : Fin m → D → ℂ} {ηLp : Fin m → Lp ℂ 2 μ} (hη : Orthonormal ℂ ηLp)
    (hae : ∀ k, (ηLp k : D → ℂ) =ᵐ[μ] η k)
    {R t : ℝ} (hR_ae : ∀ᵐ x ∂μ, christoffel η x / ϱ x ≤ R)
    (hle : 10 * R * (Real.log m + t) ≤ n) :
    P.real (spectralUpperEvent η ϱ hϱ_nn X) ≤ Real.exp (-t) := by
  obtain ⟨hR_pos, hA_indep, hA_meas, hA_psd, hA_le, hmean_eq⟩ :=
    spectral_chernoff_setup hn hϱ_meas hϱ_nn hϱ_pos hprob hX_indep hX_meas hX_law hη hae hR_ae
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hR'_pos : 0 < (n : ℝ)⁻¹ * R := mul_pos (inv_pos.mpr hn_pos) hR_pos
  have hchern := matrix_chernoff_lambdaMax_ge_log hA_indep hA_meas hA_psd hR'_pos hA_le
    (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hmean_max :
      (isHermitian_sum_integral_posSemidef hA_meas hA_psd hR'_pos hA_le).maxEigenvalue = 1 := by
    rw [maxEigenvalue_eq_symMaxEig, ← Matrix.IsHermitian.maxEigenvalue_one (n := Fin m) (𝕜 := ℂ),
      maxEigenvalue_eq_symMaxEig Matrix.isHermitian_one]
    simp_rw [hmean_eq]
  have hev_eq : spectralUpperEvent η ϱ hϱ_nn X =
      {ω | (1 + 1 / 2) * (isHermitian_sum_integral_posSemidef
          hA_meas hA_psd hR'_pos hA_le).maxEigenvalue ≤
        (isHermitian_sum_posSemidef hA_psd ω).maxEigenvalue} := by
    ext ω
    simp only [Set.mem_ofPred_eq, spectralUpperEvent_def, hmean_max, mul_one]
    have hS : (∑ i : Fin n, rankOneDesign η ϱ n (X i ω)) =
        (n : ℝ)⁻¹ • gramSampleMatrix η (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹) :=
      sum_rankOneDesign_eq η ϱ (fun i ↦ X i ω)
    have hG := gramSampleMatrix_isHermitian η (fun i ↦ X i ω) (w := fun i ↦ (ϱ (X i ω))⁻¹)
      (fun i ↦ inv_nonneg.mpr (hϱ_nn (X i ω)))
    have hSc : ((n : ℝ)⁻¹ • gramSampleMatrix η (fun i ↦ X i ω)
        (fun i ↦ (ϱ (X i ω))⁻¹)).IsHermitian := hS ▸ isHermitian_sum_posSemidef hA_psd ω
    have heig : (isHermitian_sum_posSemidef hA_psd ω).maxEigenvalue =
        (n : ℝ)⁻¹ * hG.maxEigenvalue := by
      have hc := (isHermitian_sum_posSemidef hA_psd ω).neg.minEigenvalue_congr
        (congrArg Neg.neg hS) hSc.neg
      rw [← neg_neg (isHermitian_sum_posSemidef hA_psd ω).maxEigenvalue,
        ← (isHermitian_sum_posSemidef hA_psd ω).minEigenvalue_neg, hc, hSc.minEigenvalue_neg,
        neg_neg, maxEigenvalue_smul_pos hG (inv_pos.mpr hn_pos) hSc]
    have h32 : (1 + 1 / 2 : ℝ) = (n : ℝ)⁻¹ * (3 * (n : ℝ) / 2) := by
      field_simp [hn_pos.ne']; ring
    rw [heig, h32, mul_le_mul_iff_right₀ (inv_pos.mpr hn_pos)]
  rw [hev_eq]
  refine hchern.trans ?_
  rw [hmean_max, show (1 + 1 / 2 : ℝ) = 3 / 2 by norm_num]
  exact spectral_chernoff_exp_finish hn hR_pos chernoff_upper_rate_ge_one_tenth hle

theorem spectralLowerEvent_gram_bounds {m n : ℕ} [NeZero m] (hn : 0 < n) {D Ω : Type*}
    (η : Fin m → D → ℂ) (ϱ : D → ℝ) (hϱ_nn : ∀ x, 0 ≤ ϱ x) (X : Fin n → Ω → D)
    {ω : Ω} (hω : ω ∉ spectralLowerEvent η ϱ hϱ_nn X) :
    let xs := fun i ↦ X i ω
    let w := fun i ↦ (ϱ (X i ω))⁻¹
    (gramSampleMatrix η xs w).PosDef ∧
      (n : ℝ) / 2 < (gramSampleMatrix_isHermitian η xs (w := w)
        (fun i ↦ inv_nonneg.mpr (hϱ_nn (X i ω)))).minEigenvalue ∧
      (∀ g : Fin m → ℂ, (n / 2 : ℝ) * ‖WithLp.toLp 2 g‖ ^ 2 ≤
        ‖WithLp.toLp 2 (weightedDesignMatrix η xs w *ᵥ g)‖ ^ 2) ∧
      ‖(gramSampleMatrix η xs w)⁻¹ * (sampleMatrix η xs)ᴴ * sqrtWeightMatrix w‖ ^ 2 ≤
        2 / (n : ℝ) := by
  intro xs w
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ inv_nonneg.mpr (hϱ_nn (X i ω))
  have hlt : (n : ℝ) / 2 < (gramSampleMatrix_isHermitian η xs (w := w) hw_nn).minEigenvalue :=
    lt_of_not_ge (by simpa [spectralLowerEvent_def] using hω)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn2_pos : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  have hG_herm := gramSampleMatrix_isHermitian η xs (w := w) hw_nn
  have hG_pd : (gramSampleMatrix η xs w).PosDef :=
    hG_herm.posDef_iff_minEigenvalue_pos.mpr (lt_trans hn2_pos hlt)
  refine ⟨hG_pd, hlt, fun g ↦ ?_, ?_⟩
  · rw [← re_inner_gram_eq_norm_sq_weightedDesign η xs hw_nn g]
    exact (mul_le_mul_of_nonneg_right hlt.le (sq_nonneg _)).trans
      (hG_herm.minEigenvalue_mul_norm_sq_le_re_inner (WithLp.toLp 2 g))
  · have hinv := l2_opNorm_inv_gram_mul_sqrt_sq_le η xs hw_nn hG_pd hn2_pos hlt.le
    simpa only [one_div, inv_div] using hinv

theorem spectralUpperEvent_gram_bounds {m n : ℕ} [NeZero m] {D Ω : Type*}
    (η : Fin m → D → ℂ) (ϱ : D → ℝ) (hϱ_nn : ∀ x, 0 ≤ ϱ x) (X : Fin n → Ω → D)
    {ω : Ω} (hω : ω ∉ spectralUpperEvent η ϱ hϱ_nn X) :
    ∀ g : Fin m → ℂ,
      ‖WithLp.toLp 2
        (weightedDesignMatrix η (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹) *ᵥ g)‖ ^ 2 ≤
        (3 * n / 2 : ℝ) * ‖WithLp.toLp 2 g‖ ^ 2 := by
  intro g
  have hw_nn : ∀ i, 0 ≤ (ϱ (X i ω))⁻¹ := fun i ↦ inv_nonneg.mpr (hϱ_nn (X i ω))
  have hG_herm := gramSampleMatrix_isHermitian η (fun i ↦ X i ω)
    (w := fun i ↦ (ϱ (X i ω))⁻¹) hw_nn
  have hlt : hG_herm.maxEigenvalue < 3 * (n : ℝ) / 2 :=
    lt_of_not_ge (by simpa [spectralUpperEvent_def] using hω)
  rw [← re_inner_gram_eq_norm_sq_weightedDesign η (fun i ↦ X i ω) hw_nn g]
  exact (hG_herm.re_inner_le_maxEigenvalue_mul_norm_sq (WithLp.toLp 2 g)).trans
    (mul_le_mul_of_nonneg_right hlt.le (sq_nonneg _))

private lemma norm_sq_finZero (g : Fin 0 → ℂ) : ‖WithLp.toLp 2 g‖ ^ 2 = 0 := by
  have h0 : WithLp.toLp 2 g = 0 := Subsingleton.elim _ _
  simp [h0]

/-- **Lemma 3.1a (, lower tail)**: failure probability of
`(n / 2) * ‖ĝ‖₂² ≤ ‖W^{1/2} L ĝ‖₂²` for all `ĝ` is at most `exp (-t)`. -/
theorem weightedDesign_spectral_lower_tail {m n : ℕ} {D Ω : Type*}
    [MeasurableSpace D] [MeasurableSpace Ω] {μ : Measure D} {ϱ : D → ℝ}
    (hϱ_meas : AEMeasurable ϱ μ) (hϱ_nn : ∀ x, 0 ≤ ϱ x) (hϱ_pos : ∀ᵐ x ∂μ, 0 < ϱ x)
    (hprob : IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))))
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → D}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_law : ∀ i, Measure.map (X i) P = μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x)))
    {η : Fin m → D → ℂ} {ηLp : Fin m → Lp ℂ 2 μ} (hη : Orthonormal ℂ ηLp)
    (hae : ∀ k, (ηLp k : D → ℂ) =ᵐ[μ] η k)
    {R t : ℝ} (ht : 0 ≤ t) (hR_ae : ∀ᵐ x ∂μ, christoffel η x / ϱ x ≤ R)
    (hle : 10 * R * (Real.log m + t) ≤ n) :
    P.real {ω | ∃ g : Fin m → ℂ,
      ‖WithLp.toLp 2 (weightedDesignMatrix η (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹) *ᵥ g)‖ ^ 2 <
        (n / 2 : ℝ) * ‖WithLp.toLp 2 g‖ ^ 2} ≤ Real.exp (-t) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hsub : {ω : Ω | ∃ g : Fin 0 → ℂ,
        ‖WithLp.toLp 2 (weightedDesignMatrix η (fun i ↦ X i ω)
          (fun i ↦ (ϱ (X i ω))⁻¹) *ᵥ g)‖ ^ 2 < (n / 2 : ℝ) * ‖WithLp.toLp 2 g‖ ^ 2} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_lt]
      intro g; simp [norm_sq_finZero]
    rw [hsub]; simp [Real.exp_nonneg]
  have : NeZero m := ⟨hm.ne'⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [neg_zero, Real.exp_zero]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  obtain ⟨_, hn_pos, _⟩ :=
    ten_mul_t_le_of_neZero hϱ_meas hϱ_nn hϱ_pos hprob hη hae ht_pos hR_ae hle
  have hsub : {ω : Ω | ∃ g : Fin m → ℂ,
      ‖WithLp.toLp 2 (weightedDesignMatrix η (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹) *ᵥ g)‖ ^ 2 <
        (n / 2 : ℝ) * ‖WithLp.toLp 2 g‖ ^ 2} ⊆ spectralLowerEvent η ϱ hϱ_nn X := by
    intro ω ⟨g, hg⟩; by_contra hnot
    exact not_le_of_gt hg ((spectralLowerEvent_gram_bounds hn_pos η ϱ hϱ_nn X hnot).2.2.1 g)
  exact (measureReal_mono hsub).trans
    (spectralLowerEvent_prob_le hn_pos hϱ_meas hϱ_nn hϱ_pos hprob hX_indep hX_meas hX_law
      hη hae hR_ae hle)

/-- **Lemma 3.1b (, upper tail)**: failure probability of
`‖W^{1/2} L ĝ‖₂² ≤ (3 * n / 2) * ‖ĝ‖₂²` for all `ĝ` is at most `exp (-t)`. -/
theorem weightedDesign_spectral_upper_tail {m n : ℕ} {D Ω : Type*}
    [MeasurableSpace D] [MeasurableSpace Ω] {μ : Measure D} {ϱ : D → ℝ}
    (hϱ_meas : AEMeasurable ϱ μ) (hϱ_nn : ∀ x, 0 ≤ ϱ x) (hϱ_pos : ∀ᵐ x ∂μ, 0 < ϱ x)
    (hprob : IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))))
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → D}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_law : ∀ i, Measure.map (X i) P = μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x)))
    {η : Fin m → D → ℂ} {ηLp : Fin m → Lp ℂ 2 μ} (hη : Orthonormal ℂ ηLp)
    (hae : ∀ k, (ηLp k : D → ℂ) =ᵐ[μ] η k)
    {R t : ℝ} (ht : 0 ≤ t) (hR_ae : ∀ᵐ x ∂μ, christoffel η x / ϱ x ≤ R)
    (hle : 10 * R * (Real.log m + t) ≤ n) :
    P.real {ω | ∃ g : Fin m → ℂ,
      (3 * n / 2 : ℝ) * ‖WithLp.toLp 2 g‖ ^ 2 <
        ‖WithLp.toLp 2
          (weightedDesignMatrix η (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹) *ᵥ g)‖ ^ 2} ≤
      Real.exp (-t) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hsub : {ω : Ω | ∃ g : Fin 0 → ℂ,
        (3 * n / 2 : ℝ) * ‖WithLp.toLp 2 g‖ ^ 2 <
          ‖WithLp.toLp 2
            (weightedDesignMatrix η (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹) *ᵥ g)‖ ^ 2} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_lt]
      intro g; simp [norm_sq_finZero]
    rw [hsub]; simp [Real.exp_nonneg]
  have : NeZero m := ⟨hm.ne'⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [neg_zero, Real.exp_zero]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  obtain ⟨_, hn_pos, _⟩ :=
    ten_mul_t_le_of_neZero hϱ_meas hϱ_nn hϱ_pos hprob hη hae ht_pos hR_ae hle
  have hsub : {ω : Ω | ∃ g : Fin m → ℂ,
      (3 * n / 2 : ℝ) * ‖WithLp.toLp 2 g‖ ^ 2 <
        ‖WithLp.toLp 2
          (weightedDesignMatrix η (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹) *ᵥ g)‖ ^ 2} ⊆
      spectralUpperEvent η ϱ hϱ_nn X := by
    intro ω ⟨g, hg⟩; by_contra hnot
    exact not_le_of_gt hg (spectralUpperEvent_gram_bounds η ϱ hϱ_nn X hnot g)
  exact (measureReal_mono hsub).trans
    (spectralUpperEvent_prob_le hn_pos hϱ_meas hϱ_nn hϱ_pos hprob hX_indep hX_meas hX_law
      hη hae hR_ae hle)

private lemma prob_univ_finZero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {p : Ω → Prop} (hp : ∀ ω, p ω) {c : ℝ} (hc : 0 ≤ c) :
    1 - c ≤ P.real {ω | p ω} := by
  have huniv : {ω | p ω} = Set.univ := Set.eq_univ_iff_forall.mpr hp
  rw [huniv, probReal_univ]; linarith

/-- **Lemma 3.1 (, lower bound probability)**:
`1 - exp (-t) ≤ P.real {ω | ∀ g, (n / 2) * ‖g‖₂² ≤ ‖W^{1/2} L g‖₂²}`. -/
theorem weightedDesign_spectral_lower_prob {m n : ℕ} {D Ω : Type*}
    [MeasurableSpace D] [MeasurableSpace Ω] {μ : Measure D} {ϱ : D → ℝ}
    (hϱ_meas : AEMeasurable ϱ μ) (hϱ_nn : ∀ x, 0 ≤ ϱ x) (hϱ_pos : ∀ᵐ x ∂μ, 0 < ϱ x)
    (hprob : IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))))
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → D}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_law : ∀ i, Measure.map (X i) P = μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x)))
    {η : Fin m → D → ℂ} {ηLp : Fin m → Lp ℂ 2 μ} (hη : Orthonormal ℂ ηLp)
    (hae : ∀ k, (ηLp k : D → ℂ) =ᵐ[μ] η k)
    {R t : ℝ} (ht : 0 ≤ t) (hR_ae : ∀ᵐ x ∂μ, christoffel η x / ϱ x ≤ R)
    (hle : 10 * R * (Real.log m + t) ≤ n) :
    1 - Real.exp (-t) ≤ P.real {ω | ∀ g : Fin m → ℂ,
      (n / 2 : ℝ) * ‖WithLp.toLp 2 g‖ ^ 2 ≤
        ‖WithLp.toLp 2
          (weightedDesignMatrix η (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹) *ᵥ g)‖ ^ 2} := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact prob_univ_finZero P (fun _ g ↦ by simp [norm_sq_finZero]) (Real.exp_nonneg (-t))
  have : NeZero m := ⟨hm.ne'⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [neg_zero, Real.exp_zero, sub_self]; exact measureReal_nonneg
  obtain ⟨_, hn_pos, _⟩ :=
    ten_mul_t_le_of_neZero hϱ_meas hϱ_nn hϱ_pos hprob hη hae ht_pos hR_ae hle
  have hB_nm := spectralLowerEvent_nullMeasurable hϱ_meas hϱ_nn hX_meas hX_law hae
  have hB_le := spectralLowerEvent_prob_le hn_pos hϱ_meas hϱ_nn hϱ_pos hprob hX_indep hX_meas
    hX_law hη hae hR_ae hle
  have hcompl : 1 - Real.exp (-t) ≤ P.real (spectralLowerEvent η ϱ hϱ_nn X)ᶜ := by
    rw [measureReal_compl₀ hB_nm, probReal_univ]; linarith
  exact hcompl.trans (measureReal_mono fun ω hω ↦
    (spectralLowerEvent_gram_bounds hn_pos η ϱ hϱ_nn X hω).2.2.1)

/-- **Lemma 3.1 (, upper bound probability)**:
`1 - exp (-t) ≤ P.real {ω | ∀ g, ‖W^{1/2} L g‖₂² ≤ (3 * n / 2) * ‖g‖₂²}`. -/
theorem weightedDesign_spectral_upper_prob {m n : ℕ} {D Ω : Type*}
    [MeasurableSpace D] [MeasurableSpace Ω] {μ : Measure D} {ϱ : D → ℝ}
    (hϱ_meas : AEMeasurable ϱ μ) (hϱ_nn : ∀ x, 0 ≤ ϱ x) (hϱ_pos : ∀ᵐ x ∂μ, 0 < ϱ x)
    (hprob : IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))))
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → D}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_law : ∀ i, Measure.map (X i) P = μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x)))
    {η : Fin m → D → ℂ} {ηLp : Fin m → Lp ℂ 2 μ} (hη : Orthonormal ℂ ηLp)
    (hae : ∀ k, (ηLp k : D → ℂ) =ᵐ[μ] η k)
    {R t : ℝ} (ht : 0 ≤ t) (hR_ae : ∀ᵐ x ∂μ, christoffel η x / ϱ x ≤ R)
    (hle : 10 * R * (Real.log m + t) ≤ n) :
    1 - Real.exp (-t) ≤ P.real {ω | ∀ g : Fin m → ℂ,
      ‖WithLp.toLp 2
        (weightedDesignMatrix η (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹) *ᵥ g)‖ ^ 2 ≤
        (3 * n / 2 : ℝ) * ‖WithLp.toLp 2 g‖ ^ 2} := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact prob_univ_finZero P (fun _ g ↦ by simp [norm_sq_finZero]) (Real.exp_nonneg (-t))
  have : NeZero m := ⟨hm.ne'⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [neg_zero, Real.exp_zero, sub_self]; exact measureReal_nonneg
  obtain ⟨_, hn_pos, _⟩ :=
    ten_mul_t_le_of_neZero hϱ_meas hϱ_nn hϱ_pos hprob hη hae ht_pos hR_ae hle
  have hB_nm := spectralUpperEvent_nullMeasurable hϱ_meas hϱ_nn hX_meas hX_law hae
  have hB_le := spectralUpperEvent_prob_le hn_pos hϱ_meas hϱ_nn hϱ_pos hprob hX_indep hX_meas
    hX_law hη hae hR_ae hle
  have hcompl : 1 - Real.exp (-t) ≤ P.real (spectralUpperEvent η ϱ hϱ_nn X)ᶜ := by
    rw [measureReal_compl₀ hB_nm, probReal_univ]; linarith
  exact hcompl.trans (measureReal_mono fun ω hω ↦
    spectralUpperEvent_gram_bounds η ϱ hϱ_nn X hω)

/-- **Lemma 3.1 (, two-sided spectral conditioning)**:
`1 - 2 * exp (-t) ≤ P.real {ω | ∀ g, (n / 2) * ‖g‖₂² ≤ ‖W^{1/2} L g‖₂² ≤ (3 * n / 2) * ‖g‖₂²}`. -/
theorem weightedDesign_spectral_prob {m n : ℕ} {D Ω : Type*}
    [MeasurableSpace D] [MeasurableSpace Ω] {μ : Measure D} {ϱ : D → ℝ}
    (hϱ_meas : AEMeasurable ϱ μ) (hϱ_nn : ∀ x, 0 ≤ ϱ x) (hϱ_pos : ∀ᵐ x ∂μ, 0 < ϱ x)
    (hprob : IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))))
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → D}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_law : ∀ i, Measure.map (X i) P = μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x)))
    {η : Fin m → D → ℂ} {ηLp : Fin m → Lp ℂ 2 μ} (hη : Orthonormal ℂ ηLp)
    (hae : ∀ k, (ηLp k : D → ℂ) =ᵐ[μ] η k)
    {R t : ℝ} (ht : 0 ≤ t) (hR_ae : ∀ᵐ x ∂μ, christoffel η x / ϱ x ≤ R)
    (hle : 10 * R * (Real.log m + t) ≤ n) :
    1 - 2 * Real.exp (-t) ≤ P.real {ω | ∀ g : Fin m → ℂ,
      (n / 2 : ℝ) * ‖WithLp.toLp 2 g‖ ^ 2 ≤
        ‖WithLp.toLp 2
          (weightedDesignMatrix η (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹) *ᵥ g)‖ ^ 2 ∧
      ‖WithLp.toLp 2
        (weightedDesignMatrix η (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹) *ᵥ g)‖ ^ 2 ≤
        (3 * n / 2 : ℝ) * ‖WithLp.toLp 2 g‖ ^ 2} := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact prob_univ_finZero P (fun _ g ↦ by simp [norm_sq_finZero]) (by positivity)
  have : NeZero m := ⟨hm.ne'⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · refine le_trans ?_ measureReal_nonneg
    simp only [neg_zero, Real.exp_zero]; norm_num
  obtain ⟨_, hn_pos, _⟩ :=
    ten_mul_t_le_of_neZero hϱ_meas hϱ_nn hϱ_pos hprob hη hae ht_pos hR_ae hle
  let B₁ := spectralLowerEvent η ϱ hϱ_nn X
  let B₂ := spectralUpperEvent η ϱ hϱ_nn X
  have hB₁_nm := spectralLowerEvent_nullMeasurable hϱ_meas hϱ_nn hX_meas hX_law hae
  have hB₂_nm := spectralUpperEvent_nullMeasurable hϱ_meas hϱ_nn hX_meas hX_law hae
  have hB₁_le := spectralLowerEvent_prob_le hn_pos hϱ_meas hϱ_nn hϱ_pos hprob hX_indep hX_meas
    hX_law hη hae hR_ae hle
  have hB₂_le := spectralUpperEvent_prob_le hn_pos hϱ_meas hϱ_nn hϱ_pos hprob hX_indep hX_meas
    hX_law hη hae hR_ae hle
  have hU_le : P.real (B₁ ∪ B₂) ≤ 2 * Real.exp (-t) :=
    (measureReal_union_le B₁ B₂).trans (by linarith)
  have hsub : (B₁ ∪ B₂)ᶜ ⊆ {ω | ∀ g : Fin m → ℂ,
      (n / 2 : ℝ) * ‖WithLp.toLp 2 g‖ ^ 2 ≤
        ‖WithLp.toLp 2
          (weightedDesignMatrix η (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹) *ᵥ g)‖ ^ 2 ∧
      ‖WithLp.toLp 2
        (weightedDesignMatrix η (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹) *ᵥ g)‖ ^ 2 ≤
        (3 * n / 2 : ℝ) * ‖WithLp.toLp 2 g‖ ^ 2} := fun ω hω g ↦ by
    rw [Set.mem_compl_iff, Set.mem_union, not_or] at hω
    exact ⟨(spectralLowerEvent_gram_bounds hn_pos η ϱ hϱ_nn X hω.1).2.2.1 g,
      spectralUpperEvent_gram_bounds η ϱ hϱ_nn X hω.2 g⟩
  have hcompl : 1 - 2 * Real.exp (-t) ≤ P.real (B₁ ∪ B₂)ᶜ := by
    rw [measureReal_compl₀ (hB₁_nm.union hB₂_nm), probReal_univ]; linarith
  exact hcompl.trans (measureReal_mono hsub)

/-- Convenience specialization of Lemma 3.1 using `leverageRatioSup η ϱ`. -/
theorem weightedDesign_spectral_prob_of_leverageRatioSup {m n : ℕ} {D Ω : Type*}
    [MeasurableSpace D] [MeasurableSpace Ω] {μ : Measure D} {ϱ : D → ℝ}
    (hϱ_meas : AEMeasurable ϱ μ) (hϱ_nn : ∀ x, 0 ≤ ϱ x) (hϱ_pos : ∀ᵐ x ∂μ, 0 < ϱ x)
    (hprob : IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))))
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → D}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_law : ∀ i, Measure.map (X i) P = μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x)))
    {η : Fin m → D → ℂ} {ηLp : Fin m → Lp ℂ 2 μ} (hη : Orthonormal ℂ ηLp)
    (hae : ∀ k, (ηLp k : D → ℂ) =ᵐ[μ] η k)
    (hbdd : BddAbove (Set.range fun x ↦ christoffel η x / ϱ x))
    {t : ℝ} (ht : 0 ≤ t) (hle : 10 * leverageRatioSup η ϱ * (Real.log m + t) ≤ n) :
    1 - 2 * Real.exp (-t) ≤ P.real {ω | ∀ g : Fin m → ℂ,
      (n / 2 : ℝ) * ‖WithLp.toLp 2 g‖ ^ 2 ≤
        ‖WithLp.toLp 2
          (weightedDesignMatrix η (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹) *ᵥ g)‖ ^ 2 ∧
      ‖WithLp.toLp 2
        (weightedDesignMatrix η (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹) *ᵥ g)‖ ^ 2 ≤
        (3 * n / 2 : ℝ) * ‖WithLp.toLp 2 g‖ ^ 2} :=
  weightedDesign_spectral_prob hϱ_meas hϱ_nn hϱ_pos hprob hX_indep hX_meas hX_law hη hae ht
    (Filter.Eventually.of_forall fun x ↦ christoffel_div_le_leverageRatioSup η ϱ hbdd x) hle

end Lemma31

/-! ### Theorem 3.2: Discretization and Noiseless `L₂` Error Bounds -/

section Theorem32

/-- Bernstein discretization bad event for any span coefficient vector `c : Fin m → ℂ`. -/
noncomputable def discretizationTailEvent {m n : ℕ} {D Ω : Type*}
    (η : Fin m → D → ℂ) (ϱ : D → ℝ) (f : D → ℂ) (c : Fin m → ℂ)
    (e_c eInfW t : ℝ) (X : Fin n → Ω → D) : Set Ω :=
  {ω | 2 * (e_c ^ 2 + eInfW ^ 2) * t / (3 * (n : ℝ)) +
      Real.sqrt (2 * (e_c * eInfW) ^ 2 * t / (n : ℝ)) <
    (n : ℝ)⁻¹ * ∑ i : Fin n,
      ((ϱ (X i ω))⁻¹ * ‖f (X i ω) - evalSpan η c (X i ω)‖ ^ 2 - e_c ^ 2)}

theorem discretizationTailEvent_def {m n : ℕ} {D Ω : Type*}
    (η : Fin m → D → ℂ) (ϱ : D → ℝ) (f : D → ℂ) (c : Fin m → ℂ)
    (e_c eInfW t : ℝ) (X : Fin n → Ω → D) :
    discretizationTailEvent η ϱ f c e_c eInfW t X =
      {ω | 2 * (e_c ^ 2 + eInfW ^ 2) * t / (3 * (n : ℝ)) +
          Real.sqrt (2 * (e_c * eInfW) ^ 2 * t / (n : ℝ)) <
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          ((ϱ (X i ω))⁻¹ * ‖f (X i ω) - evalSpan η c (X i ω)‖ ^ 2 - e_c ^ 2)} := by
  change {ω | _} = _; rfl

private lemma aemeasurable_evalSpan {m : ℕ} {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {η : Fin m → D → ℂ} {ηLp : Fin m → Lp ℂ 2 μ} (hae : ∀ k, (ηLp k : D → ℂ) =ᵐ[μ] η k)
    (c : Fin m → ℂ) : AEMeasurable (evalSpan η c) μ := by
  have heq : evalSpan η c = fun x ↦ ∑ k : Fin m, c k * η k x := funext (evalSpan_apply η c)
  rw [heq]
  exact Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
    (aemeasurable_of_ae_lp (ηLp k) (hae k)).const_mul (c k)

theorem discretizationTailEvent_nullMeasurable {m n : ℕ} {D Ω : Type*}
    [MeasurableSpace D] [MeasurableSpace Ω] {μ : Measure D} {ϱ : D → ℝ}
    (hϱ_meas : AEMeasurable ϱ μ) {P : Measure Ω} {X : Fin n → Ω → D}
    (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_law : ∀ i, Measure.map (X i) P = μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x)))
    {η : Fin m → D → ℂ} {ηLp : Fin m → Lp ℂ 2 μ}
    (hae : ∀ k, (ηLp k : D → ℂ) =ᵐ[μ] η k)
    {f : D → ℂ} {fLp : Lp ℂ 2 μ} (hf_ae : (fLp : D → ℂ) =ᵐ[μ] f)
    (c : Fin m → ℂ) (e_c eInfW t : ℝ) :
    NullMeasurableSet (discretizationTailEvent η ϱ f c e_c eInfW t X) P := by
  let ν := μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))
  let ψ : D → ℝ := fun x ↦ (ϱ x)⁻¹ * ‖f x - evalSpan η c x‖ ^ 2 - e_c ^ 2
  have hψ_meas : AEMeasurable ψ ν :=
    ((hϱ_meas.inv.mul (((aemeasurable_of_ae_lp fLp hf_ae).sub
      (aemeasurable_evalSpan hae c)).norm.pow_const 2)).sub_const
      (e_c ^ 2)).mono_ac (withDensity_absolutelyContinuous μ _)
  have havg_meas : AEMeasurable (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ψ (X i ω)) P :=
    (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      AEMeasurable.comp_aemeasurable' (by rw [hX_law i]; exact hψ_meas) (hX_meas i)).const_mul _
  exact havg_meas.nullMeasurable measurableSet_Ioi

private lemma integral_norm_sq_sub_evalSpan {m : ℕ} {D : Type*} [MeasurableSpace D]
    {μ : Measure D} {η : Fin m → D → ℂ} {ηLp : Fin m → Lp ℂ 2 μ}
    (hae : ∀ k, (ηLp k : D → ℂ) =ᵐ[μ] η k)
    {f : D → ℂ} {fLp : Lp ℂ 2 μ} (hf_ae : (fLp : D → ℂ) =ᵐ[μ] f) (c : Fin m → ℂ) :
    Integrable (fun x ↦ ‖f x - evalSpan η c x‖ ^ 2) μ ∧
      ∫ x, ‖f x - evalSpan η c x‖ ^ 2 ∂μ = ‖fLp - ∑ k : Fin m, c k • ηLp k‖ ^ 2 := by
  let hLp : Lp ℂ 2 μ := fLp - ∑ k : Fin m, c k • ηLp k
  have hae_sub : (hLp : D → ℂ) =ᵐ[μ] fun x ↦ f x - evalSpan η c x := by
    filter_upwards [hf_ae, Lp.coeFn_sub fLp (∑ k : Fin m, c k • ηLp k),
      sum_smul_lp_coeFn_ae η ηLp hae c] with x hfx hsub hxsum
    rw [hsub, Pi.sub_apply, hfx, hxsum]
  have hinner := Complex.reCLM.integrable_comp (L2.integrable_inner (𝕜 := ℂ) hLp hLp)
  have hcongr : (fun x ↦ Complex.re (inner ℂ ((hLp : D → ℂ) x) ((hLp : D → ℂ) x))) =ᵐ[μ]
      fun x ↦ ‖f x - evalSpan η c x‖ ^ 2 := by
    filter_upwards [hae_sub] with x hx
    rw [inner_self_eq_norm_sq_to_K, hx]; norm_cast
  refine ⟨hinner.congr hcongr, ?_⟩
  rw [← integral_congr_ae hcongr]
  change ∫ x, Complex.reCLM (inner ℂ ((hLp : D → ℂ) x) ((hLp : D → ℂ) x)) ∂μ = _
  rw [Complex.reCLM.integral_comp_comm (L2.integrable_inner hLp hLp),
    ← L2.inner_def, inner_self_eq_norm_sq_to_K, Complex.reCLM_apply]; norm_cast

/-- Bernstein tail bound for `discretizationTailEvent` (`P.real ≤ exp (-t)`). -/
theorem discretizationTailEvent_prob_le {m n : ℕ} {D Ω : Type*}
    [MeasurableSpace D] [MeasurableSpace Ω] {μ : Measure D} {ϱ : D → ℝ}
    (hϱ_meas : AEMeasurable ϱ μ) (hϱ_nn : ∀ x, 0 ≤ ϱ x) (hϱ_pos : ∀ᵐ x ∂μ, 0 < ϱ x)
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → D}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_law : ∀ i, Measure.map (X i) P = μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x)))
    {η : Fin m → D → ℂ} {ηLp : Fin m → Lp ℂ 2 μ}
    (hae : ∀ k, (ηLp k : D → ℂ) =ᵐ[μ] η k)
    {f : D → ℂ} {fLp : Lp ℂ 2 μ} (hf_ae : (fLp : D → ℂ) =ᵐ[μ] f)
    (c : Fin m → ℂ) {eInfW t : ℝ} (ht : 0 ≤ t)
    (heInfW_ae : ∀ᵐ x ∂μ, ‖f x - evalSpan η c x‖ / Real.sqrt (ϱ x) ≤ eInfW) :
    let e_c := ‖fLp - ∑ k : Fin m, c k • ηLp k‖
    P.real (discretizationTailEvent η ϱ f c e_c eInfW t X) ≤ Real.exp (-t) := by
  intro e_c
  let ν := μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))
  have hν_ac : ν ≪ μ := withDensity_absolutelyContinuous μ _
  let g : D → ℂ := fun x ↦ f x - evalSpan η c x
  let Yf : D → ℝ := fun x ↦ (ϱ x)⁻¹ * ‖g x‖ ^ 2
  let ξ : Fin n → Ω → ℝ := fun i ω ↦ Yf (X i ω) - e_c ^ 2
  have hYf_meas_ν : AEMeasurable Yf ν :=
    (hϱ_meas.inv.mul (((aemeasurable_of_ae_lp fLp hf_ae).sub
      (aemeasurable_evalSpan hae c)).norm.pow_const 2)).mono_ac hν_ac
  have hξ_indep : iIndepFun ξ P := hX_indep.comp₀ (fun _ x ↦ Yf x - e_c ^ 2) hX_meas fun i ↦ by
    rw [hX_law i]; exact hYf_meas_ν.sub_const (e_c ^ 2)
  have hξ_meas (i : Fin n) : AEMeasurable (ξ i) P :=
    AEMeasurable.comp_aemeasurable' (by rw [hX_law i]; exact hYf_meas_ν.sub_const (e_c ^ 2))
      (hX_meas i)
  have hYf_bdd (i : Fin n) : ∀ᵐ ω ∂P, Yf (X i ω) ≤ eInfW ^ 2 :=
    ae_of_ae_map (hX_meas i) (by
      rw [hX_law i]
      refine hν_ac.ae_le ?_
      filter_upwards [hϱ_pos, heInfW_ae] with x hpos hbd
      have hsq := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) hbd 2
      rw [div_pow, Real.sq_sqrt hpos.le, ← inv_mul_eq_div] at hsq
      exact hsq)
  have hYf_nn (i : Fin n) (ω : Ω) : 0 ≤ Yf (X i ω) :=
    mul_nonneg (inv_nonneg.mpr (hϱ_nn _)) (sq_nonneg _)
  have hYf_int (i : Fin n) : Integrable (fun ω ↦ Yf (X i ω)) P :=
    Integrable.of_bound (AEMeasurable.comp_aemeasurable'
      (by rw [hX_law i]; exact hYf_meas_ν) (hX_meas i)).aestronglyMeasurable
      (eInfW ^ 2) ((hYf_bdd i).mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hYf_nn i ω)]; exact hω)
  have hYf_sq_int (i : Fin n) : Integrable (fun ω ↦ Yf (X i ω) ^ 2) P :=
    Integrable.of_bound ((AEMeasurable.comp_aemeasurable'
      (by rw [hX_law i]; exact hYf_meas_ν) (hX_meas i)).pow_const 2).aestronglyMeasurable
      (eInfW ^ 4) ((hYf_bdd i).mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        linarith [pow_le_pow_left₀ (hYf_nn i ω) hω 2,
          show (eInfW ^ 2) ^ 2 = eInfW ^ 4 by ring])
  have hYf_mean (i : Fin n) : ∫ ω, Yf (X i ω) ∂P = e_c ^ 2 := by
    have hmap : ∫ ω, Yf (X i ω) ∂P = ∫ x, Yf x ∂ν := by
      have hmap_law : ν = P.map (X i) := (hX_law i).symm
      rw [hmap_law, ← integral_map (hX_meas i)
        (by rw [← hmap_law]; exact hYf_meas_ν.aestronglyMeasurable)]
    rw [hmap, integral_withDensity_eq_integral_toReal_smul₀ (E := ℝ) (μ := μ)
      hϱ_meas.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr : (fun x ↦ (ENNReal.ofReal (ϱ x)).toReal • Yf x) =ᵐ[μ] fun x ↦ ‖g x‖ ^ 2 := by
      filter_upwards [hϱ_pos] with x hpos
      rw [ENNReal.toReal_ofReal hpos.le, smul_eq_mul]; dsimp only [Yf]; field_simp [hpos.ne']
    rw [integral_congr_ae hcongr, (integral_norm_sq_sub_evalSpan hae hf_ae c).2]
  have hmean (i : Fin n) : ∫ ω, ξ i ω ∂P = 0 := by
    dsimp only [ξ]
    rw [integral_sub (hYf_int i) (integrable_const _), hYf_mean i, integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self]
  have hvar (i : Fin n) : ∫ ω, ξ i ω ^ 2 ∂P ≤ (e_c * eInfW) ^ 2 := by
    have hexpand : (fun ω ↦ ξ i ω ^ 2) =
        fun ω ↦ (Yf (X i ω) ^ 2 - 2 * e_c ^ 2 * Yf (X i ω)) + e_c ^ 4 := by
      ext ω; dsimp only [ξ]; ring
    have hint1 : Integrable (fun ω ↦ Yf (X i ω) ^ 2 - 2 * e_c ^ 2 * Yf (X i ω)) P :=
      (hYf_sq_int i).sub ((hYf_int i).const_mul (2 * e_c ^ 2))
    rw [hexpand, integral_add hint1 (integrable_const (e_c ^ 4)),
      integral_sub (hYf_sq_int i) ((hYf_int i).const_mul (2 * e_c ^ 2)), integral_const_mul,
      hYf_mean i, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hsq_le : ∫ ω, Yf (X i ω) ^ 2 ∂P ≤ eInfW ^ 2 * ∫ ω, Yf (X i ω) ∂P := by
      rw [← integral_const_mul]
      refine integral_mono_ae (hYf_sq_int i) ((hYf_int i).const_mul _) ?_
      filter_upwards [hYf_bdd i] with ω hω; nlinarith [hYf_nn i ω]
    rw [hYf_mean i] at hsq_le
    nlinarith [sq_nonneg (e_c ^ 2)]
  have hbdd (i : Fin n) : ∀ᵐ ω ∂P, |ξ i ω| ≤ e_c ^ 2 + eInfW ^ 2 := by
    filter_upwards [hYf_bdd i] with ω hω
    rw [abs_le]; constructor <;> linarith [hYf_nn i ω, sq_nonneg e_c]
  exact bernstein_avg_tail hξ_indep hξ_meas hmean (by positivity) hvar hbdd ht

/-- Deterministic discretization error bound on
`(spectralLowerEvent)ᶜ ∩ (discretizationTailEvent)ᶜ` for any span vector `c : Fin m → ℂ`. -/
theorem weightedLS_discretization_on_good {m n : ℕ} [NeZero m] (hn : 0 < n) {D Ω : Type*}
    [MeasurableSpace D] {μ : Measure D} (η : Fin m → D → ℂ) (ηLp : Fin m → Lp ℂ 2 μ)
    (hη : Orthonormal ℂ ηLp) (ϱ : D → ℝ) (hϱ_nn : ∀ x, 0 ≤ ϱ x) (X : Fin n → Ω → D)
    (f : D → ℂ) (fLp : Lp ℂ 2 μ) (c : Fin m → ℂ)
    {eInfW t : ℝ} (ht : 0 ≤ t) (htn : t ≤ (n : ℝ)) (heInfW : 0 ≤ eInfW)
    {ω : Ω} (hω1 : ω ∉ spectralLowerEvent η ϱ hϱ_nn X)
    (hω2 : ω ∉ discretizationTailEvent η ϱ f c ‖fLp - ∑ k : Fin m, c k • ηLp k‖ eInfW t X) :
    ‖(∑ k : Fin m, c k • ηLp k) -
        weightedLSApproxLp η ηLp (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹)
          (fun i ↦ f (X i ω))‖ ^ 2 ≤
      (10 / 3) * (‖fLp - ∑ k : Fin m, c k • ηLp k‖ + Real.sqrt (t / (n : ℝ)) * eInfW) ^ 2 := by
  let xs := fun i ↦ X i ω
  let w := fun i ↦ (ϱ (X i ω))⁻¹
  let e_c := ‖fLp - ∑ k : Fin m, c k • ηLp k‖
  let g : D → ℂ := fun x ↦ f x - evalSpan η c x
  obtain ⟨hG_pd, _, _, hM_op⟩ := spectralLowerEvent_gram_bounds hn η ϱ hϱ_nn X hω1
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ inv_nonneg.mpr (hϱ_nn _)
  have hdiff_hat : c - weightedLSHat η xs w (fun i ↦ f (xs i)) =
      -(weightedLSHat η xs w (fun i ↦ g (xs i))) := by
    conv_lhs => rw [← weightedLSHat_reproduces η xs w hG_pd.isUnit c]
    rw [← weightedLSHat_sub]
    have heq : (fun i ↦ evalSpan η c (xs i)) - (fun i ↦ f (xs i)) =
        (-1 : ℂ) • (fun i ↦ g (xs i)) := by
      ext i; simp [g]
    rw [heq, weightedLSHat_smul, neg_one_smul]
  have hparseval :
      ‖(∑ k : Fin m, c k • ηLp k) - weightedLSApproxLp η ηLp xs w (fun i ↦ f (xs i))‖ ^ 2 =
        ‖WithLp.toLp 2 (weightedLSHat η xs w (fun i ↦ g (xs i)))‖ ^ 2 := by
    rw [weightedLSApproxLp_def, ← Finset.sum_sub_distrib]
    simp_rw [← sub_smul]
    rw [norm_sq_sum_smul_orthonormal hη]
    have hfun (k : Fin m) : c k - weightedLSHat η xs w (fun i ↦ f (xs i)) k =
        -weightedLSHat η xs w (fun i ↦ g (xs i)) k := congrFun hdiff_hat k
    simp_rw [hfun, norm_neg]
    rw [EuclideanSpace.norm_sq_eq]
  let M : Matrix (Fin m) (Fin n) ℂ :=
    (gramSampleMatrix η xs w)⁻¹ * (sampleMatrix η xs)ᴴ * sqrtWeightMatrix w
  have hM_mul : weightedLSHat η xs w (fun i ↦ g (xs i)) =
      M *ᵥ (sqrtWeightMatrix w *ᵥ fun i ↦ g (xs i)) := by
    rw [weightedLSHat_def, weightedLSSolveMatrix_def, Matrix.mulVec_mulVec]
    congr 1; dsimp only [M]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      sqrtWeightMatrix_mul_self (𝕜 := ℂ) hw_nn]
  have hbound1 :
      ‖WithLp.toLp 2 (weightedLSHat η xs w (fun i ↦ g (xs i)))‖ ^ 2 ≤
        (2 / (n : ℝ)) * ∑ i : Fin n, (ϱ (X i ω))⁻¹ * ‖g (X i ω)‖ ^ 2 := by
    rw [hM_mul]
    have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      (M.l2_opNorm_mulVec (WithLp.toLp 2 (sqrtWeightMatrix w *ᵥ fun i ↦ g (xs i))))
    rw [mul_pow] at hsq
    have hW_norm :
        ‖WithLp.toLp 2 (sqrtWeightMatrix w *ᵥ fun i ↦ g (xs i))‖ ^ 2 =
          ∑ i : Fin n, (ϱ (X i ω))⁻¹ * ‖g (X i ω)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmul_i : (sqrtWeightMatrix w *ᵥ fun j ↦ g (xs j)) i =
          (Real.sqrt (w i) : ℂ) * g (xs i) := by
        simp only [Matrix.mulVec, dotProduct, sqrtWeightMatrix_def, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      change ‖(sqrtWeightMatrix w *ᵥ fun j ↦ g (xs j)) i‖ ^ 2 = _
      rw [hmul_i, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (hw_nn i)]
    rw [hW_norm] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_right hM_op (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (hw_nn _) (sq_nonneg _)))
  have hbern : (n : ℝ)⁻¹ * ∑ i : Fin n,
      ((ϱ (X i ω))⁻¹ * ‖g (X i ω)‖ ^ 2 - e_c ^ 2) ≤
        2 * (e_c ^ 2 + eInfW ^ 2) * t / (3 * (n : ℝ)) +
          Real.sqrt (2 * (e_c * eInfW) ^ 2 * t / (n : ℝ)) := by
    rw [discretizationTailEvent_def, Set.mem_ofPred_eq, not_lt] at hω2
    exact hω2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_eq : (2 / (n : ℝ)) * ∑ i : Fin n, (ϱ (X i ω))⁻¹ * ‖g (X i ω)‖ ^ 2 =
      2 * e_c ^ 2 + 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        ((ϱ (X i ω))⁻¹ * ‖g (X i ω)‖ ^ 2 - e_c ^ 2)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']; ring
  have hstep : ‖(∑ k : Fin m, c k • ηLp k) -
      weightedLSApproxLp η ηLp xs w (fun i ↦ f (xs i))‖ ^ 2 ≤
      2 * e_c ^ 2 + 2 * (2 * (e_c ^ 2 + eInfW ^ 2) * t / (3 * (n : ℝ)) +
        Real.sqrt (2 * (e_c * eInfW) ^ 2 * t / (n : ℝ))) := by
    rw [hparseval]; exact hbound1.trans (hsum_eq ▸ by linarith)
  let u : ℝ := Real.sqrt (t / (n : ℝ)) * eInfW
  have hu_nn : 0 ≤ u := mul_nonneg (Real.sqrt_nonneg _) heInfW
  have hec_nn : 0 ≤ e_c := norm_nonneg _
  have hsqrt_u : Real.sqrt (2 * (e_c * eInfW) ^ 2 * t / (n : ℝ)) = Real.sqrt 2 * (e_c * u) := by
    have hmul_eq : 2 * (e_c * eInfW) ^ 2 * t / (n : ℝ) =
        2 * ((e_c * eInfW) ^ 2 * (t / (n : ℝ))) := by ring
    rw [hmul_eq, Real.sqrt_mul (by norm_num), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (mul_nonneg hec_nn heInfW)]
    dsimp only [u]; ring
  have htn_le1 : t / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr htn
  have hterme : 2 * (2 * e_c ^ 2 * t / (3 * (n : ℝ))) ≤ (4 / 3 : ℝ) * e_c ^ 2 := by
    have hmul_eq : 2 * (2 * e_c ^ 2 * t / (3 * (n : ℝ))) =
        (4 / 3 : ℝ) * e_c ^ 2 * (t / (n : ℝ)) := by ring
    rw [hmul_eq]
    nlinarith [sq_nonneg e_c]
  have htermu : 2 * (2 * eInfW ^ 2 * t / (3 * (n : ℝ))) = (4 / 3 : ℝ) * u ^ 2 := by
    dsimp only [u]; rw [mul_pow, Real.sq_sqrt (div_nonneg ht hn_pos.le)]; ring
  have hsqrt2 : 2 * Real.sqrt 2 ≤ (20 / 3 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hcross : 2 * (Real.sqrt 2 * (e_c * u)) ≤ (20 / 3 : ℝ) * (e_c * u) := by
    nlinarith [mul_nonneg hec_nn hu_nn]
  refine hstep.trans ?_
  rw [hsqrt_u]
  calc 2 * e_c ^ 2 + 2 * (2 * (e_c ^ 2 + eInfW ^ 2) * t / (3 * (n : ℝ)) +
        Real.sqrt 2 * (e_c * u))
      = 2 * e_c ^ 2 + 2 * (2 * e_c ^ 2 * t / (3 * (n : ℝ))) +
          2 * (2 * eInfW ^ 2 * t / (3 * (n : ℝ))) + 2 * (Real.sqrt 2 * (e_c * u)) := by ring
    _ ≤ 2 * e_c ^ 2 + (4 / 3 : ℝ) * e_c ^ 2 + (4 / 3 : ℝ) * u ^ 2 + (20 / 3 : ℝ) * (e_c * u) := by
        linarith
    _ ≤ (10 / 3 : ℝ) * (e_c + u) ^ 2 := by nlinarith [sq_nonneg u]

/-- Discretization `L₂` error bound for `P(f, V_m, L₂) - S_m f` with probability
at least `1 - 2 * exp (-t)`. -/
theorem weightedLS_discretization_L2_error {m n : ℕ} {D Ω : Type*}
    [MeasurableSpace D] [MeasurableSpace Ω] {μ : Measure D} {ϱ : D → ℝ}
    (hϱ_meas : AEMeasurable ϱ μ) (hϱ_nn : ∀ x, 0 ≤ ϱ x) (hϱ_pos : ∀ᵐ x ∂μ, 0 < ϱ x)
    (hprob : IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))))
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → D}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_law : ∀ i, Measure.map (X i) P = μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x)))
    {η : Fin m → D → ℂ} {ηLp : Fin m → Lp ℂ 2 μ} (hη : Orthonormal ℂ ηLp)
    (hae : ∀ k, (ηLp k : D → ℂ) =ᵐ[μ] η k)
    {f : D → ℂ} {fLp : Lp ℂ 2 μ} (hf_ae : (fLp : D → ℂ) =ᵐ[μ] f)
    {R eInfW t : ℝ} (ht : 0 ≤ t) (hR_ae : ∀ᵐ x ∂μ, christoffel η x / ϱ x ≤ R)
    (hle : 10 * R * (Real.log m + t) ≤ n)
    (heInfW_ae : ∀ᵐ x ∂μ,
      ‖f x - evalSpan η (bestL2Coeffs ηLp fLp) x‖ / Real.sqrt (ϱ x) ≤ eInfW) :
    1 - 2 * Real.exp (-t) ≤ P.real {ω |
      ‖bestL2Approx ηLp fLp -
          weightedLSApproxLp η ηLp (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹)
            (fun i ↦ f (X i ω))‖ ^ 2 ≤
        (10 / 3 + 2 * Real.sqrt 2) *
          (bestL2Error ηLp fLp + Real.sqrt (t / (n : ℝ)) * eInfW) ^ 2} := by
  have heInfW_nn : 0 ≤ eInfW := nonneg_of_ae_le_withDensity hprob
    (fun x ↦ div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) heInfW_ae
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have huniv : {ω : Ω | ‖bestL2Approx ηLp fLp -
        weightedLSApproxLp η ηLp (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹)
          (fun i ↦ f (X i ω))‖ ^ 2 ≤
        (10 / 3 + 2 * Real.sqrt 2) *
          (bestL2Error ηLp fLp + Real.sqrt (t / (n : ℝ)) * eInfW) ^ 2} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hlhs : ‖bestL2Approx ηLp fLp - weightedLSApproxLp η ηLp (fun i ↦ X i ω)
          (fun i ↦ (ϱ (X i ω))⁻¹) (fun i ↦ f (X i ω))‖ ^ 2 = 0 := by
        rw [bestL2Approx_def, weightedLSApproxLp_def]
        simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_self, norm_zero]; norm_num
      rw [hlhs]
      exact mul_nonneg (by positivity) (sq_nonneg _)
    rw [huniv, probReal_univ]; linarith [Real.exp_pos (-t)]
  have : NeZero m := ⟨hm.ne'⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · refine le_trans ?_ measureReal_nonneg
    simp only [neg_zero, Real.exp_zero]; norm_num
  obtain ⟨_, hn_pos, htn⟩ :=
    ten_mul_t_le_of_neZero hϱ_meas hϱ_nn hϱ_pos hprob hη hae ht_pos hR_ae hle
  let c := bestL2Coeffs ηLp fLp
  let B₁ := spectralLowerEvent η ϱ hϱ_nn X
  let B₂ := discretizationTailEvent η ϱ f c ‖fLp - ∑ k : Fin m, c k • ηLp k‖ eInfW t X
  have hB₁_nm := spectralLowerEvent_nullMeasurable hϱ_meas hϱ_nn hX_meas hX_law hae
  have hB₂_nm := discretizationTailEvent_nullMeasurable hϱ_meas hX_meas hX_law hae hf_ae c
    ‖fLp - ∑ k : Fin m, c k • ηLp k‖ eInfW t
  have hB₁_le := spectralLowerEvent_prob_le hn_pos hϱ_meas hϱ_nn hϱ_pos hprob hX_indep hX_meas
    hX_law hη hae hR_ae hle
  have hB₂_le := discretizationTailEvent_prob_le hϱ_meas hϱ_nn hϱ_pos hX_indep hX_meas
    hX_law hae hf_ae c ht heInfW_ae
  have hU_le : P.real (B₁ ∪ B₂) ≤ 2 * Real.exp (-t) :=
    (measureReal_union_le B₁ B₂).trans (by linarith)
  have hsub : (B₁ ∪ B₂)ᶜ ⊆ {ω | ‖bestL2Approx ηLp fLp -
      weightedLSApproxLp η ηLp (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹)
        (fun i ↦ f (X i ω))‖ ^ 2 ≤
      (10 / 3 + 2 * Real.sqrt 2) *
        (bestL2Error ηLp fLp + Real.sqrt (t / (n : ℝ)) * eInfW) ^ 2} := fun ω hω ↦ by
    rw [Set.mem_compl_iff, Set.mem_union, not_or] at hω
    have hd := weightedLS_discretization_on_good hn_pos η ηLp hη ϱ hϱ_nn X f fLp c ht htn
      heInfW_nn hω.1 hω.2
    rw [← bestL2Approx_eq_sum_coeffs ηLp fLp, ← bestL2Error_apply] at hd
    have hsqrt2 : (0 : ℝ) ≤ 2 * Real.sqrt 2 := mul_nonneg zero_le_two (Real.sqrt_nonneg 2)
    exact hd.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have hcompl : 1 - 2 * Real.exp (-t) ≤ P.real (B₁ ∪ B₂)ᶜ := by
    rw [measureReal_compl₀ (hB₁_nm.union hB₂_nm), probReal_univ]; linarith
  exact hcompl.trans (measureReal_mono hsub)

/-- **Theorem 3.2 (, sharp `e_{∞,ϱ}` form)**:
with probability at least `1 - 2 * exp (-t)`,
`‖f - S_m f‖_{L₂}² ≤ 8 * (e(f, V_m, L₂)_{L₂} + √(t / n) * e_{∞,ϱ})²`. -/
theorem weightedLS_L2_error_noiseless {m n : ℕ} {D Ω : Type*}
    [MeasurableSpace D] [MeasurableSpace Ω] {μ : Measure D} {ϱ : D → ℝ}
    (hϱ_meas : AEMeasurable ϱ μ) (hϱ_nn : ∀ x, 0 ≤ ϱ x) (hϱ_pos : ∀ᵐ x ∂μ, 0 < ϱ x)
    (hprob : IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))))
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → D}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_law : ∀ i, Measure.map (X i) P = μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x)))
    {η : Fin m → D → ℂ} {ηLp : Fin m → Lp ℂ 2 μ} (hη : Orthonormal ℂ ηLp)
    (hae : ∀ k, (ηLp k : D → ℂ) =ᵐ[μ] η k)
    {f : D → ℂ} {fLp : Lp ℂ 2 μ} (hf_ae : (fLp : D → ℂ) =ᵐ[μ] f)
    {R eInfW t : ℝ} (ht : 0 ≤ t) (hR_ae : ∀ᵐ x ∂μ, christoffel η x / ϱ x ≤ R)
    (hle : 10 * R * (Real.log m + t) ≤ n)
    (heInfW_ae : ∀ᵐ x ∂μ,
      ‖f x - evalSpan η (bestL2Coeffs ηLp fLp) x‖ / Real.sqrt (ϱ x) ≤ eInfW) :
    1 - 2 * Real.exp (-t) ≤ P.real {ω |
      ‖fLp - weightedLSApproxLp η ηLp (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹)
          (fun i ↦ f (X i ω))‖ ^ 2 ≤
        8 * (bestL2Error ηLp fLp + Real.sqrt (t / (n : ℝ)) * eInfW) ^ 2} := by
  have heInfW_nn : 0 ≤ eInfW := nonneg_of_ae_le_withDensity hprob
    (fun x ↦ div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) heInfW_ae
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have huniv : {ω : Ω | ‖fLp - weightedLSApproxLp η ηLp (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹)
        (fun i ↦ f (X i ω))‖ ^ 2 ≤
        8 * (bestL2Error ηLp fLp + Real.sqrt (t / (n : ℝ)) * eInfW) ^ 2} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have h0 : weightedLSApproxLp η ηLp (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹)
          (fun i ↦ f (X i ω)) = 0 := by rw [weightedLSApproxLp_def]; simp
      have hb0 : bestL2Approx ηLp fLp = 0 := by rw [bestL2Approx_def]; simp
      rw [h0, sub_zero, bestL2Error_apply, hb0, sub_zero]
      have hnonneg : 0 ≤ Real.sqrt (t / (n : ℝ)) * eInfW :=
        mul_nonneg (Real.sqrt_nonneg _) heInfW_nn
      nlinarith [norm_nonneg fLp]
    rw [huniv, probReal_univ]; linarith [Real.exp_pos (-t)]
  have : NeZero m := ⟨hm.ne'⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · refine le_trans ?_ measureReal_nonneg
    simp only [neg_zero, Real.exp_zero]; norm_num
  obtain ⟨_, hn_pos, htn⟩ :=
    ten_mul_t_le_of_neZero hϱ_meas hϱ_nn hϱ_pos hprob hη hae ht_pos hR_ae hle
  let c := bestL2Coeffs ηLp fLp
  let B₁ := spectralLowerEvent η ϱ hϱ_nn X
  let B₂ := discretizationTailEvent η ϱ f c ‖fLp - ∑ k : Fin m, c k • ηLp k‖ eInfW t X
  have hB₁_nm := spectralLowerEvent_nullMeasurable hϱ_meas hϱ_nn hX_meas hX_law hae
  have hB₂_nm := discretizationTailEvent_nullMeasurable hϱ_meas hX_meas hX_law hae hf_ae c
    ‖fLp - ∑ k : Fin m, c k • ηLp k‖ eInfW t
  have hB₁_le := spectralLowerEvent_prob_le hn_pos hϱ_meas hϱ_nn hϱ_pos hprob hX_indep hX_meas
    hX_law hη hae hR_ae hle
  have hB₂_le := discretizationTailEvent_prob_le hϱ_meas hϱ_nn hϱ_pos hX_indep hX_meas
    hX_law hae hf_ae c ht heInfW_ae
  have hU_le : P.real (B₁ ∪ B₂) ≤ 2 * Real.exp (-t) :=
    (measureReal_union_le B₁ B₂).trans (by linarith)
  have hsub : (B₁ ∪ B₂)ᶜ ⊆ {ω | ‖fLp - weightedLSApproxLp η ηLp (fun i ↦ X i ω)
      (fun i ↦ (ϱ (X i ω))⁻¹) (fun i ↦ f (X i ω))‖ ^ 2 ≤
      8 * (bestL2Error ηLp fLp + Real.sqrt (t / (n : ℝ)) * eInfW) ^ 2} := fun ω hω ↦ by
    rw [Set.mem_compl_iff, Set.mem_union, not_or] at hω
    have hpyth := bestL2Approx_pythagorean hη fLp (weightedLSApproxLp_mem_span η ηLp
      (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹) (fun i ↦ f (X i ω)))
    have hd := weightedLS_discretization_on_good hn_pos η ηLp hη ϱ hϱ_nn X f fLp c ht htn
      heInfW_nn hω.1 hω.2
    rw [← bestL2Approx_eq_sum_coeffs ηLp fLp, ← bestL2Error_apply] at hd
    dsimp only [Set.mem_ofPred_eq]
    rw [hpyth, ← bestL2Error_apply]
    have he2_le : bestL2Error ηLp fLp ^ 2 ≤
        (bestL2Error ηLp fLp + Real.sqrt (t / (n : ℝ)) * eInfW) ^ 2 := by
      have h1 := mul_nonneg (Real.sqrt_nonneg (t / (n : ℝ))) heInfW_nn
      nlinarith [bestL2Error_nonneg ηLp fLp]
    linarith [sq_nonneg (bestL2Error ηLp fLp + Real.sqrt (t / (n : ℝ)) * eInfW)]
  have hcompl : 1 - 2 * Real.exp (-t) ≤ P.real (B₁ ∪ B₂)ᶜ := by
    rw [measureReal_compl₀ (hB₁_nm.union hB₂_nm), probReal_univ]; linarith
  exact hcompl.trans (measureReal_mono hsub)

/-- **Theorem 3.2 (, `‖1/ϱ‖_∞` and `e(f, V_m, L₂)_{L_∞}` corollary)**:
when `(ϱ x)⁻¹ ≤ invSup` `μ`-a.e. and `f - P(f, V_m, L₂) ∈ L_∞(μ)`, the error bound holds with
`√invSup * bestL2LInfError η ηLp f fLp`. -/
theorem weightedLS_L2_error_noiseless_of_memLp_top {m n : ℕ} {D Ω : Type*}
    [MeasurableSpace D] [MeasurableSpace Ω] {μ : Measure D} {ϱ : D → ℝ}
    (hϱ_meas : AEMeasurable ϱ μ) (hϱ_nn : ∀ x, 0 ≤ ϱ x) (hϱ_pos : ∀ᵐ x ∂μ, 0 < ϱ x)
    (hprob : IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))))
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → D}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_law : ∀ i, Measure.map (X i) P = μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x)))
    {η : Fin m → D → ℂ} {ηLp : Fin m → Lp ℂ 2 μ} (hη : Orthonormal ℂ ηLp)
    (hae : ∀ k, (ηLp k : D → ℂ) =ᵐ[μ] η k)
    {f : D → ℂ} {fLp : Lp ℂ 2 μ} (hf_ae : (fLp : D → ℂ) =ᵐ[μ] f)
    {R invSup t : ℝ} (ht : 0 ≤ t) (hR_ae : ∀ᵐ x ∂μ, christoffel η x / ϱ x ≤ R)
    (hle : 10 * R * (Real.log m + t) ≤ n)
    (hinv_ae : ∀ᵐ x ∂μ, (ϱ x)⁻¹ ≤ invSup)
    (hg_mem : MemLp (fun x ↦ f x - evalSpan η (bestL2Coeffs ηLp fLp) x) ∞ μ) :
    1 - 2 * Real.exp (-t) ≤ P.real {ω |
      ‖fLp - weightedLSApproxLp η ηLp (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹)
          (fun i ↦ f (X i ω))‖ ^ 2 ≤
        8 * (bestL2Error ηLp fLp +
          Real.sqrt (t / (n : ℝ)) * (Real.sqrt invSup * bestL2LInfError η ηLp f fLp)) ^ 2} := by
  have heInfW_ae : ∀ᵐ x ∂μ,
      ‖f x - evalSpan η (bestL2Coeffs ηLp fLp) x‖ / Real.sqrt (ϱ x) ≤
        Real.sqrt invSup * bestL2LInfError η ηLp f fLp := by
    have hnorm_ae : ∀ᵐ x ∂μ,
        ‖f x - evalSpan η (bestL2Coeffs ηLp fLp) x‖ ≤ bestL2LInfError η ηLp f fLp := by
      have hae_ess : ∀ᵐ x ∂μ,
          ‖f x - evalSpan η (bestL2Coeffs ηLp fLp) x‖ₑ ≤
            eLpNormEssSup (fun x ↦ f x - evalSpan η (bestL2Coeffs ηLp fLp) x) μ :=
        ae_le_eLpNormEssSup
      filter_upwards [hae_ess] with x hx
      rw [bestL2LInfError_eq_eLpNormEssSup η ηLp f fLp hg_mem.aestronglyMeasurable]
      have hlt : eLpNormEssSup (fun x ↦ f x - evalSpan η (bestL2Coeffs ηLp fLp) x) μ ≠ ⊤ := by
        rw [← eLpNorm_exponent_top hg_mem.aestronglyMeasurable]
        exact hg_mem.eLpNorm_lt_top.ne
      rw [← ENNReal.ofReal_toReal hlt, ← ofReal_norm,
        ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hx
      exact hx
    filter_upwards [hϱ_pos, hinv_ae, hnorm_ae] with x hpos hinv hnorm
    have hsqrt_inv : (Real.sqrt (ϱ x))⁻¹ ≤ Real.sqrt invSup := by
      rw [← Real.sqrt_inv (ϱ x)]; exact Real.sqrt_le_sqrt hinv
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul hsqrt_inv hnorm (norm_nonneg _) (Real.sqrt_nonneg _)
  exact weightedLS_L2_error_noiseless hϱ_meas hϱ_nn hϱ_pos hprob hX_indep hX_meas hX_law
    hη hae hf_ae ht hR_ae hle heInfW_ae

end Theorem32

end Papers.arxiv_2204_04436
