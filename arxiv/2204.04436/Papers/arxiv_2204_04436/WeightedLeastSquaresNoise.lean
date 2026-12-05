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

public import Papers.arxiv_2204_04436.WeightedLeastSquares

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Noisy Weighted Least Squares `L₂` and `L_∞` Error Bounds

This module formalizes the noisy weighted least squares error guarantees from Felix Bartel,
*Error Guarantees for Least Squares Approximation with Noisy Samples in Domain Adaptation*
(`arXiv:2204.04436v1`), under standard Lean axioms:

- **Noise `L₂` tail bounds (`\eqref{eq:L2wC}`)**: `weightedLS_noise_L2_tail` and
  `weightedLS_noise_L2_prob`.
- **Theorem 1.1: Noisy weighted least squares `L₂` error bound**:
  `weightedLS_L2_error_noisy` and `weightedLS_L2_error_noisy_of_memLp_top`.
- **Repaired Theorem 3.4: Noisy `L_∞` error bound**:
  `weightedLS_discretization_LInf_error`, `weightedLS_LInf_error_noisy`, and
  `weightedLS_LInf_error_noisy_of_isBestLInfApprox`.

## Source correspondence

* `paper_expand.tex`: Theorem `\ref{L2w}` (lines 146–167,
  proof lines 568–601) and Theorem `\ref{Linfw}` (lines 605–651).

## Formalization Notes

* In `arXiv:2204.04436v1` Theorem 3.4 (, lines 605–651), lines 636–640 omit the
  leading `2 e₂²` term and `1 / √ϱ` weight in the Bernstein discretization bound for
  `‖P(f, V_m, L_∞) - S_m f‖_{L₂}²`, and swap `e₂ = e(f, V_m, L_∞)_{L₂}` with
  `e_∞ = e(f, V_m, L_∞)_{L_∞}`. Here we prove the corrected discretization bound
  (`weightedLS_discretization_LInf_error`) and the corrected noisy `L_∞` bounds with
  `√((10 / 3) N(V_m))` (`weightedLS_LInf_error_noisy`,
  `weightedLS_LInf_error_noisy_of_isBestLInfApprox`).
-/

public section

namespace Papers.arxiv_2204_04436

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder
  Matrix.Norms.L2Operator Topology

/-! ### Measure, Measurability, and Norm Helpers -/

section Helpers

private lemma aemeasurable_of_ae_lp {D : Type*} [MeasurableSpace D] {μ : Measure D}
    (fLp : Lp ℂ 2 μ) {f : D → ℂ} (hae : (fLp : D → ℂ) =ᵐ[μ] f) : AEMeasurable f μ :=
  (Lp.aestronglyMeasurable fLp).aemeasurable.congr hae

private lemma nonneg_of_ae_le_withDensity {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {ϱ : D → ℝ} (hprob : IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))))
    {g : D → ℝ} (hg_nn : ∀ x, 0 ≤ g x) {C : ℝ} (hC : ∀ᵐ x ∂μ, g x ≤ C) : 0 ≤ C := by
  let ν := μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))
  have hC_ν : ∀ᵐ x ∂ν, g x ≤ C := (withDensity_absolutelyContinuous μ _).ae_le hC
  obtain ⟨x, hx⟩ := hC_ν.exists; exact (hg_nn x).trans hx

private lemma ae_div_sqrt_le_of_memLp_top {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {ϱ : D → ℝ} (hϱ_pos : ∀ᵐ x ∂μ, 0 < ϱ x) {invSup C : ℝ}
    (hinv_ae : ∀ᵐ x ∂μ, (ϱ x)⁻¹ ≤ invSup) {g : D → ℂ} (hg_mem : MemLp g ∞ μ)
    (hC : (eLpNorm g ∞ μ).toReal ≤ C) :
    ∀ᵐ x ∂μ, ‖g x‖ / Real.sqrt (ϱ x) ≤ Real.sqrt invSup * C := by
  have hnorm_ae : ∀ᵐ x ∂μ, ‖g x‖ ≤ C := by
    filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := μ)] with x hx
    have hlt : eLpNormEssSup g μ ≠ ⊤ :=
      eLpNorm_exponent_top hg_mem.aestronglyMeasurable ▸ hg_mem.eLpNorm_lt_top.ne
    rw [← ENNReal.ofReal_toReal hlt, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff
      ENNReal.toReal_nonneg, ← eLpNorm_exponent_top hg_mem.aestronglyMeasurable] at hx
    exact hx.trans hC
  filter_upwards [hϱ_pos, hinv_ae, hnorm_ae] with x _ hinv hnorm
  rw [div_eq_mul_inv, mul_comm, ← Real.sqrt_inv (ϱ x)]
  exact mul_le_mul (Real.sqrt_le_sqrt hinv) hnorm (norm_nonneg _) (Real.sqrt_nonneg _)

private lemma prob_ge_one_sub_exp_cases {m n : ℕ} {D Ω : Type*} [MeasurableSpace D]
    [MeasurableSpace Ω] {μ : Measure D} {ϱ : D → ℝ} (hϱ_meas : AEMeasurable ϱ μ)
    (hϱ_nn : ∀ x, 0 ≤ ϱ x) (hϱ_pos : ∀ᵐ x ∂μ, 0 < ϱ x)
    (hprob : IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))))
    {P : Measure Ω} [IsProbabilityMeasure P] {η : Fin m → D → ℂ} {ηLp : Fin m → Lp ℂ 2 μ}
    (hη : Orthonormal ℂ ηLp) (hae : ∀ k, (ηLp k : D → ℂ) =ᵐ[μ] η k)
    {R t c : ℝ} (hc : 1 ≤ c) (ht : 0 ≤ t) (hR_ae : ∀ᵐ x ∂μ, christoffel η x / ϱ x ≤ R)
    (hle : 10 * R * (Real.log m + t) ≤ n) {S : Set Ω} (hm0 : m = 0 → ∀ ω, ω ∈ S)
    (hmain : ∀ [NeZero m], 0 < n → 0 < t → t ≤ (n : ℝ) → 1 - c * Real.exp (-t) ≤ P.real S) :
    1 - c * Real.exp (-t) ≤ P.real S := by
  by_cases hm : m = 0
  · rw [Set.eq_univ_iff_forall.mpr (hm0 hm), probReal_univ]
    linarith [mul_nonneg (by linarith : 0 ≤ c) (Real.exp_pos (-t)).le]
  have : NeZero m := ⟨hm⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · refine le_trans ?_ measureReal_nonneg; simp only [neg_zero, Real.exp_zero]; linarith
  have huniv : ∫⁻ x, ENNReal.ofReal (ϱ x) ∂μ = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hprob.measure_univ]
  have hϱ_int : Integrable ϱ μ := ⟨hϱ_meas.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (.of_forall hϱ_nn), huniv]; exact ENNReal.one_lt_top⟩
  have hϱ_one : ∫ x, ϱ x ∂μ = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hϱ_nn) hϱ_meas.aestronglyMeasurable,
      huniv, ENNReal.toReal_one]
  have hint_chr : Integrable (fun x ↦ christoffel η x) μ := by
    simp_rw [christoffel_apply]
    refine integrable_finsetSum Finset.univ fun k _ ↦
      (Complex.reCLM.integrable_comp (L2.integrable_inner (𝕜 := ℂ) (ηLp k) (ηLp k))).congr ?_
    filter_upwards [hae k] with x hx
    rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K, hx]; norm_cast
  have hm_le_R : (m : ℝ) ≤ R := by
    have h1 := integral_mono_ae hint_chr (hϱ_int.const_mul R) (by
      filter_upwards [hϱ_pos, hR_ae] with x hpos hx; exact (div_le_iff₀ hpos).mp hx)
    rwa [integral_christoffel_eq_card η ηLp hη hae, integral_const_mul, hϱ_one, mul_one] at h1
  have h1m : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hlog : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg h1m
  have h10t : 10 * t ≤ (n : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_right (h1m.trans hm_le_R) ht_pos.le]
  exact hmain (by exact_mod_cast (by linarith : (0 : ℝ) < (n : ℝ))) ht_pos (by linarith)

private lemma measurable_matrix_inv_fin {m : ℕ} :
    Measurable (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M⁻¹) := by
  have heq : (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M⁻¹) = fun M ↦ M.det⁻¹ • M.adjugate := by
    ext M i j; simp [Matrix.inv_def, Ring.inverse_eq_inv]
  exact heq ▸
    ((continuous_id.matrix_det).measurable.inv).smul (continuous_id.matrix_adjugate).measurable

private lemma measurable_gramSampleMatrix {m n : ℕ} {D : Type*} [MeasurableSpace D]
    {η₀ : Fin m → D → ℂ} (hη₀ : ∀ k, Measurable (η₀ k)) {ϱ₀ : D → ℝ} (hϱ₀ : Measurable ϱ₀) :
    Measurable (fun xs : Fin n → D ↦ gramSampleMatrix η₀ xs (fun i ↦ (ϱ₀ (xs i))⁻¹)) := by
  change Measurable (fun xs k l ↦ gramSampleMatrix η₀ xs (fun i ↦ (ϱ₀ (xs i))⁻¹) k l)
  rw [measurable_pi_iff]; intro k; rw [measurable_pi_iff]; intro l
  have hfun : (fun xs : Fin n → D ↦ gramSampleMatrix η₀ xs (fun i ↦ (ϱ₀ (xs i))⁻¹) k l) =
      fun xs ↦ ∑ i : Fin n, (((ϱ₀ (xs i))⁻¹ : ℝ) : ℂ) * star (η₀ k (xs i)) * η₀ l (xs i) :=
    funext fun xs ↦ gramSampleMatrix_apply η₀ xs (fun i ↦ (ϱ₀ (xs i))⁻¹) k l
  refine hfun ▸ Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hxi : Measurable (fun xs : Fin n → D ↦ xs i) := measurable_pi_apply i
  exact ((Complex.continuous_ofReal.measurable.comp (hϱ₀.comp hxi).inv).mul
    (continuous_star.measurable.comp ((hη₀ k).comp hxi))).mul ((hη₀ l).comp hxi)

private lemma measurable_weightedLSHat_norm_sq {m n : ℕ} {D : Type*} [MeasurableSpace D]
    {η₀ : Fin m → D → ℂ} (hη₀ : ∀ k, Measurable (η₀ k)) {ϱ₀ : D → ℝ} (hϱ₀ : Measurable ϱ₀) :
    Measurable (fun p : (Fin n → D) × (Fin n → ℂ) ↦
      ∑ k : Fin m, ‖weightedLSHat η₀ p.1 (fun i ↦ (ϱ₀ (p.1 i))⁻¹) p.2 k‖ ^ 2) := by
  have hG : Measurable (fun xs : Fin n → D ↦
      (gramSampleMatrix η₀ xs (fun i ↦ (ϱ₀ (xs i))⁻¹))⁻¹) :=
    measurable_matrix_inv_fin.comp (measurable_gramSampleMatrix hη₀ hϱ₀)
  refine Finset.measurable_sum Finset.univ fun k _ ↦
    (continuous_norm.measurable.comp ?_).pow_const 2
  have hfun : (fun p : (Fin n → D) × (Fin n → ℂ) ↦
      weightedLSHat η₀ p.1 (fun i ↦ (ϱ₀ (p.1 i))⁻¹) p.2 k) = fun p ↦ ∑ i : Fin n,
        (∑ j : Fin m, (gramSampleMatrix η₀ p.1 (fun r ↦ (ϱ₀ (p.1 r))⁻¹))⁻¹ k j *
          star (η₀ j (p.1 i))) * (((ϱ₀ (p.1 i))⁻¹ : ℝ) : ℂ) * p.2 i := by
    funext p; rw [weightedLSHat_def, weightedLSSolveMatrix_def, weightMatrix_def]
    simp only [Matrix.mulVec, dotProduct]; simp_rw [Matrix.mul_diagonal]
    simp only [Complex.coe_algebraMap, Matrix.mul_apply, Matrix.conjTranspose_apply,
      sampleMatrix_apply]
  refine hfun ▸ Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hxi : Measurable fun p : (Fin n → D) × (Fin n → ℂ) ↦ p.1 i :=
    (measurable_pi_apply i).comp measurable_fst
  have hsum_j : Measurable fun p : (Fin n → D) × (Fin n → ℂ) ↦ ∑ j : Fin m,
      (gramSampleMatrix η₀ p.1 (fun r ↦ (ϱ₀ (p.1 r))⁻¹))⁻¹ k j * star (η₀ j (p.1 i)) :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      (((measurable_pi_apply j).comp ((measurable_pi_apply k).comp hG)).comp measurable_fst).mul
        (continuous_star.measurable.comp ((hη₀ j).comp hxi))
  exact (hsum_j.mul (Complex.continuous_ofReal.measurable.comp
    (hϱ₀.comp hxi).inv)).mul ((measurable_pi_apply i).comp measurable_snd)

private lemma memLp_top_of_bddAbove_christoffel {m : ℕ} {D : Type*} [MeasurableSpace D]
    {μ : Measure D} {η : Fin m → D → ℂ} {ηLp : Fin m → Lp ℂ 2 μ}
    (hae : ∀ k, (ηLp k : D → ℂ) =ᵐ[μ] η k) (hbdd : BddAbove (Set.range (christoffel η))) :
    ∀ k : Fin m, MemLp (η k) ∞ μ := fun k ↦ by
  refine memLp_top_of_bound ((Lp.aestronglyMeasurable (ηLp k)).congr (hae k))
    (Real.sqrt (christoffelSup η)) (.of_forall fun x ↦ ?_)
  have h1 : ‖η k x‖ ^ 2 ≤ christoffel η x := by
    rw [christoffel_apply]
    exact Finset.single_le_sum (f := fun j ↦ ‖η j x‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ k)
  exact Real.le_sqrt_of_sq_le (h1.trans (christoffel_le_christoffelSup η hbdd x))

private lemma memLp_top_evalSpan {m : ℕ} {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {η : Fin m → D → ℂ} (hη : ∀ k, MemLp (η k) ∞ μ) (a : Fin m → ℂ) :
    MemLp (evalSpan η a) ∞ μ :=
  (show evalSpan η a = fun x ↦ ∑ k : Fin m, (a k • η k) x by
    ext x; simp [evalSpan_apply, smul_eq_mul]) ▸
    MeasureTheory.memLp_finsetSum Finset.univ fun k _ ↦ (hη k).const_smul (a k)

private lemma eLpNorm_top_tri3 {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {g₁ g₂ g₃ : D → ℂ} (h1 : MemLp g₁ ∞ μ) (h2 : MemLp g₂ ∞ μ) (h3 : MemLp g₃ ∞ μ) :
    (eLpNorm (g₁ + g₂ + g₃) ∞ μ).toReal ≤
      (eLpNorm g₁ ∞ μ).toReal + (eLpNorm g₂ ∞ μ).toReal + (eLpNorm g₃ ∞ μ).toReal := by
  have htri_enn : eLpNorm (g₁ + g₂ + g₃) ∞ μ ≤ eLpNorm g₁ ∞ μ + eLpNorm g₂ ∞ μ + eLpNorm g₃ ∞ μ :=
    (eLpNorm_add_le (f := g₁ + g₂) (g := g₃) (p := ∞) le_top).trans
      (add_le_add (eLpNorm_add_le (f := g₁) (g := g₂) (p := ∞) le_top) le_rfl)
  have hfin12 : eLpNorm g₁ ∞ μ + eLpNorm g₂ ∞ μ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨h1.eLpNorm_lt_top.ne, h2.eLpNorm_lt_top.ne⟩
  calc (eLpNorm (g₁ + g₂ + g₃) ∞ μ).toReal
      ≤ (eLpNorm g₁ ∞ μ + eLpNorm g₂ ∞ μ + eLpNorm g₃ ∞ μ).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin12, h3.eLpNorm_lt_top.ne⟩) htri_enn
    _ = (eLpNorm g₁ ∞ μ).toReal + (eLpNorm g₂ ∞ μ).toReal + (eLpNorm g₃ ∞ μ).toReal := by
        rw [ENNReal.toReal_add hfin12 h3.eLpNorm_lt_top.ne,
          ENNReal.toReal_add h1.eLpNorm_lt_top.ne h2.eLpNorm_lt_top.ne]

end Helpers

/-! ### Noise `L₂` Tail Bounds (Fixed Design and Joint Product-Measure Fubini) -/

section NoiseTail

/-- Fixed-design complex Hanson–Wright tail bound on `‖S_m ε‖_{L₂}²` for independent bounded
mean-zero complex noise `ξ`. -/
theorem weightedLS_noise_L2_tail {m n : ℕ} {D Ω' : Type*} [MeasurableSpace D]
    [MeasurableSpace Ω'] {μ : Measure D} {Q : Measure Ω'} [IsProbabilityMeasure Q]
    (η : Fin m → D → ℂ) {ηLp : Fin m → Lp ℂ 2 μ} (hη : Orthonormal ℂ ηLp) (xs : Fin n → D)
    {w : Fin n → ℝ} (hw_nn : ∀ i, 0 ≤ w i) {invSup : ℝ} (hinvSup_nn : 0 ≤ invSup)
    (hw_le : ∀ i, w i ≤ invSup)
    (hM_op : ‖(gramSampleMatrix η xs w)⁻¹ * (sampleMatrix η xs)ᴴ * sqrtWeightMatrix w‖ ^ 2 ≤
      2 / (n : ℝ))
    {ξ : Fin n → Ω' → ℂ} (hξ_indep : iIndepFun ξ Q) (hξ_meas : ∀ i, AEMeasurable (ξ i) Q)
    (hξ_mean : ∀ i, ∫ ω, ξ i ω ∂Q = 0) {B σ : ℝ} (hB : 0 ≤ B)
    (hξ_var : ∀ i, ∫ ω, ‖ξ i ω‖ ^ 2 ∂Q ≤ σ ^ 2) (hξ_bdd : ∀ i, ∀ᵐ ω ∂Q, ‖ξ i ω‖ ≤ B)
    {t : ℝ} (ht : 0 ≤ t) :
    Q.real {ω | (2 * invSup) * (((m : ℝ) / (n : ℝ)) *
          (14 * B * Real.sqrt (t * σ ^ 2) + σ ^ 2) + 128 * B ^ 2 * t / (n : ℝ)) <
        ‖weightedLSApproxLp η ηLp xs w (fun i ↦ ξ i ω)‖ ^ 2} ≤ Real.exp (-t) := by
  let A : Matrix (Fin m) (Fin n) ℂ := weightedLSSolveMatrix η xs w
  let M : Matrix (Fin m) (Fin n) ℂ :=
    (gramSampleMatrix η xs w)⁻¹ * (sampleMatrix η xs)ᴴ * sqrtWeightMatrix w
  have hA_eq : A = M * sqrtWeightMatrix w := by
    dsimp only [A, M]; rw [weightedLSSolveMatrix_def, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc, sqrtWeightMatrix_mul_self (𝕜 := ℂ) hw_nn]
  have hW_op : ‖(sqrtWeightMatrix w : Matrix (Fin n) (Fin n) ℂ)‖ ≤ Real.sqrt invSup := by
    rw [sqrtWeightMatrix_def, Matrix.l2_opNorm_diagonal,
      pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg invSup)]
    intro i; rw [Complex.coe_algebraMap, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hw_le i)
  have hA_op_sq : ‖A‖ ^ 2 ≤ 2 * invSup / (n : ℝ) := by
    have h1 : ‖A‖ ≤ ‖M‖ * Real.sqrt invSup :=
      hA_eq ▸ (Matrix.l2_opNorm_mul M _).trans (mul_le_mul_of_nonneg_left hW_op (norm_nonneg _))
    have hsq := (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).mpr h1
    rw [mul_pow, Real.sq_sqrt hinvSup_nn] at hsq
    exact hsq.trans ((mul_le_mul_of_nonneg_right hM_op hinvSup_nn).trans_eq (by ring))
  have hA_frob_sq : frobeniusNorm A ^ 2 ≤ 2 * (m : ℝ) * invSup / (n : ℝ) := by
    have h1 : frobeniusNorm A ^ 2 ≤ (m : ℝ) * ‖A‖ ^ 2 := by
      simpa [Fintype.card_fin] using sq_frobeniusNorm_le_card_mul_sq_opNorm A
    exact h1.trans ((mul_le_mul_of_nonneg_left hA_op_sq (Nat.cast_nonneg _)).trans_eq (by ring))
  have hhw := hanson_wright_norm_sq_complex hξ_indep hξ_meas hξ_mean hB hξ_var hξ_bdd A ht
  refine (measureReal_mono fun ω hω ↦ ?_).trans hhw
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hnorm_eq : ‖weightedLSApproxLp η ηLp xs w (fun i ↦ ξ i ω)‖ ^ 2 =
      ‖WithLp.toLp 2 (A *ᵥ fun i ↦ ξ i ω)‖ ^ 2 := by
    rw [norm_sq_weightedLSApproxLp hη, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [weightedLSHat_def]
  have hsqrt3 : 8 * Real.sqrt 3 ≤ (14 : ℝ) := by
    have hsq : (8 * Real.sqrt 3) ^ 2 ≤ (14 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hsq
  have hcoef1 : 8 * Real.sqrt 3 * B * Real.sqrt (t * σ ^ 2) + σ ^ 2 ≤
      14 * B * Real.sqrt (t * σ ^ 2) + σ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hsqrt3 (mul_nonneg hB (Real.sqrt_nonneg (t * σ ^ 2)))]
  have hterm1 : 128 * B ^ 2 * ‖A‖ ^ 2 * t ≤ 2 * invSup * (128 * B ^ 2 * t / (n : ℝ)) := by
    calc 128 * B ^ 2 * ‖A‖ ^ 2 * t = (128 * B ^ 2 * t) * ‖A‖ ^ 2 := by ring
      _ ≤ (128 * B ^ 2 * t) * (2 * invSup / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hA_op_sq (by positivity)
      _ = 2 * invSup * (128 * B ^ 2 * t / (n : ℝ)) := by ring
  have hterm2 : (8 * Real.sqrt 3 * B * Real.sqrt (t * σ ^ 2) + σ ^ 2) * frobeniusNorm A ^ 2 ≤
      2 * invSup * (((m : ℝ) / (n : ℝ)) * (14 * B * Real.sqrt (t * σ ^ 2) + σ ^ 2)) := by
    calc (8 * Real.sqrt 3 * B * Real.sqrt (t * σ ^ 2) + σ ^ 2) * frobeniusNorm A ^ 2
        ≤ (14 * B * Real.sqrt (t * σ ^ 2) + σ ^ 2) * frobeniusNorm A ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef1 (sq_nonneg _)
      _ ≤ (14 * B * Real.sqrt (t * σ ^ 2) + σ ^ 2) * (2 * (m : ℝ) * invSup / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hA_frob_sq (by positivity)
      _ = 2 * invSup * (((m : ℝ) / (n : ℝ)) * (14 * B * Real.sqrt (t * σ ^ 2) + σ ^ 2)) := by
          ring
  rw [← hnorm_eq]; linarith

/-- Joint probability tail bound (`P.real ≤ exp (-t)`) on the noisy `L₂` error term `‖S_m ε‖_{L₂}²`
intersected with `(spectralLowerEvent η ϱ hϱ_nn X)ᶜ`, obtained by Fubini integration over
independent sample points `X` and noise `eps`. -/
theorem weightedLS_noise_L2_prob {m n : ℕ} [NeZero m] (hn : 0 < n) {D Ω : Type*}
    [MeasurableSpace D] [MeasurableSpace Ω] {μ : Measure D} {ϱ : D → ℝ}
    (hϱ_meas : AEMeasurable ϱ μ) (hϱ_nn : ∀ x, 0 ≤ ϱ x)
    (hprob : IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))))
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → D}
    (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_law : ∀ i, Measure.map (X i) P = μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x)))
    {eps : Fin n → Ω → ℂ} (hXeps_indep : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ eps i ω) P)
    (heps_indep : iIndepFun eps P) (heps_meas : ∀ i, AEMeasurable (eps i) P)
    (heps_mean : ∀ i, ∫ ω, eps i ω ∂P = 0) {B σ : ℝ} (hB : 0 ≤ B)
    (heps_var : ∀ i, ∫ ω, ‖eps i ω‖ ^ 2 ∂P ≤ σ ^ 2)
    (heps_bdd : ∀ i, ∀ᵐ ω ∂P, ‖eps i ω‖ ≤ B) {η : Fin m → D → ℂ} {ηLp : Fin m → Lp ℂ 2 μ}
    (hη : Orthonormal ℂ ηLp) (hae : ∀ k, (ηLp k : D → ℂ) =ᵐ[μ] η k)
    {invSup t : ℝ} (ht : 0 ≤ t) (hinv_ae : ∀ᵐ x ∂μ, (ϱ x)⁻¹ ≤ invSup) :
    let B₃ : Set Ω := {ω | ω ∉ spectralLowerEvent η ϱ hϱ_nn X ∧
      (2 * invSup) * (((m : ℝ) / (n : ℝ)) *
          (14 * B * Real.sqrt (t * σ ^ 2) + σ ^ 2) + 128 * B ^ 2 * t / (n : ℝ)) <
        ‖weightedLSApproxLp η ηLp (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹)
          (fun i ↦ eps i ω)‖ ^ 2}
    NullMeasurableSet B₃ P ∧ P.real B₃ ≤ Real.exp (-t) := by
  intro B₃
  have hinvSup_nn : 0 ≤ invSup :=
    nonneg_of_ae_le_withDensity hprob (fun x ↦ inv_nonneg.mpr (hϱ_nn x)) hinv_ae
  let T : ℝ := (2 * invSup) * (((m : ℝ) / (n : ℝ)) *
    (14 * B * Real.sqrt (t * σ ^ 2) + σ ^ 2) + 128 * B ^ 2 * t / (n : ℝ))
  let ν : Measure D := μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))
  have hν_ac : ν ≪ μ := withDensity_absolutelyContinuous μ _
  let ϱ₀ : D → ℝ := fun x ↦ max 0 (hϱ_meas.mk ϱ x)
  have hϱ₀_meas : Measurable ϱ₀ := measurable_const.max hϱ_meas.measurable_mk
  have hϱ₀_nn : ∀ x, 0 ≤ ϱ₀ x := fun x ↦ le_max_left 0 _
  have hϱ₀_ae : ϱ =ᵐ[μ] ϱ₀ :=
    hϱ_meas.ae_eq_mk.mono fun x hx ↦ by dsimp only [ϱ₀]; rw [← hx, max_eq_right (hϱ_nn x)]
  let η₀ : Fin m → D → ℂ := fun k ↦ (aemeasurable_of_ae_lp (ηLp k) (hae k)).mk (η k)
  have hη₀_meas : ∀ k, Measurable (η₀ k) :=
    fun k ↦ (aemeasurable_of_ae_lp (ηLp k) (hae k)).measurable_mk
  have hη₀_ae : ∀ k, η k =ᵐ[μ] η₀ k := fun k ↦ (aemeasurable_of_ae_lp (ηLp k) (hae k)).ae_eq_mk
  let XVec : Ω → (Fin n → D) := fun ω i ↦ X i ω
  let epsVec : Ω → (Fin n → ℂ) := fun ω i ↦ eps i ω
  have hXVec_meas : AEMeasurable XVec P := aemeasurable_pi_iff.mpr hX_meas
  have hepsVec_meas : AEMeasurable epsVec P := aemeasurable_pi_iff.mpr heps_meas
  have hgood_P : ∀ᵐ ω ∂P, (∀ i : Fin n, ϱ (X i ω) = ϱ₀ (X i ω)) ∧
      (∀ (i : Fin n) (k : Fin m), η k (X i ω) = η₀ k (X i ω)) ∧
      (∀ i : Fin n, (ϱ (X i ω))⁻¹ ≤ invSup) :=
    (ae_all_iff.mpr fun i ↦ ae_of_ae_map (hX_meas i)
      (by rw [hX_law i]; exact hν_ac.ae_eq hϱ₀_ae)).and
      ((ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦ ae_of_ae_map (hX_meas i)
        (by rw [hX_law i]; exact hν_ac.ae_eq (hη₀_ae k))).and (ae_all_iff.mpr fun i ↦
          ae_of_ae_map (hX_meas i) (by rw [hX_law i]; exact hν_ac.ae_le hinv_ae)))
  let goodX0 : Set (Fin n → D) := (spectralLowerEvent η₀ ϱ₀ hϱ₀_nn (fun i xs ↦ xs i))ᶜ ∩
    {xs | ∀ i : Fin n, (ϱ₀ (xs i))⁻¹ ≤ invSup}
  let normSq0 : (Fin n → D) × (Fin n → ℂ) → ℝ := fun p ↦
    ∑ k : Fin m, ‖weightedLSHat η₀ p.1 (fun i ↦ (ϱ₀ (p.1 i))⁻¹) p.2 k‖ ^ 2
  let badNoise0 : Set ((Fin n → D) × (Fin n → ℂ)) := (goodX0 ×ˢ Set.univ) ∩ {p | T < normSq0 p}
  have hnormSq0_meas : Measurable normSq0 := measurable_weightedLSHat_norm_sq hη₀_meas hϱ₀_meas
  have hXY_meas : AEMeasurable (fun ω ↦ (XVec ω, epsVec ω)) P := hXVec_meas.prodMk hepsVec_meas
  have hG_eq_fn : ∀ ω, (∀ i, ϱ (X i ω) = ϱ₀ (X i ω)) →
      (∀ i k, η k (X i ω) = η₀ k (X i ω)) →
      gramSampleMatrix η (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹) =
        gramSampleMatrix η₀ (XVec ω) (fun i ↦ (ϱ₀ (XVec ω i))⁻¹) := fun ω hϱω hηω ↦ by
    ext r s; simp only [gramSampleMatrix_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hϱω i, hηω i r, hηω i s]
  have hnorm_eq_fn : ∀ ω, (∀ i, ϱ (X i ω) = ϱ₀ (X i ω)) →
      (∀ i k, η k (X i ω) = η₀ k (X i ω)) →
      ‖weightedLSApproxLp η ηLp (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹)
          (fun i ↦ eps i ω)‖ ^ 2 = normSq0 (XVec ω, epsVec ω) := fun ω hϱω hηω ↦ by
    have hL : sampleMatrix η (fun i ↦ X i ω) = sampleMatrix η₀ (XVec ω) := by
      ext i r; simp only [sampleMatrix_apply]; exact hηω i r
    have hW : (weightMatrix (fun i ↦ (ϱ (X i ω))⁻¹) : Matrix (Fin n) (Fin n) ℂ) =
        weightMatrix (fun i ↦ (ϱ₀ (XVec ω i))⁻¹) := by
      rw [weightMatrix_def, weightMatrix_def]; congr 1; ext i; rw [hϱω i]
    rw [norm_sq_weightedLSApproxLp hη]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [weightedLSHat_def, weightedLSSolveMatrix_def, hG_eq_fn ω hϱω hηω, hL, hW,
      ← weightedLSSolveMatrix_def, ← weightedLSHat_def]
  have hB₃_nm : NullMeasurableSet B₃ P := by
    have hcongr : (fun ω ↦ ‖weightedLSApproxLp η ηLp (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹)
        (fun i ↦ eps i ω)‖ ^ 2) =ᵐ[P] fun ω ↦ normSq0 (XVec ω, epsVec ω) :=
      hgood_P.mono fun ω ⟨hϱω, hηω, _⟩ ↦ hnorm_eq_fn ω hϱω hηω
    exact (spectralLowerEvent_nullMeasurable hϱ_meas hϱ_nn hX_meas hX_law hae).compl.inter
      (((hnormSq0_meas.comp_aemeasurable hXY_meas).congr hcongr.symm).nullMeasurable
        measurableSet_Ioi)
  let N : Set Ω := {ω | ¬ ((∀ i : Fin n, ϱ (X i ω) = ϱ₀ (X i ω)) ∧
      (∀ (i : Fin n) (k : Fin m), η k (X i ω) = η₀ k (X i ω)) ∧
      (∀ i : Fin n, (ϱ (X i ω))⁻¹ ≤ invSup))}
  have hB₃_sub : B₃ ⊆ ((fun ω ↦ (XVec ω, epsVec ω)) ⁻¹' badNoise0) ∪ N := fun ω hω ↦ by
    by_cases hNω : ω ∈ N
    · exact Or.inr hNω
    · rcases not_not.mp hNω with ⟨hϱω, hηω, hinvω⟩
      refine Or.inl ⟨⟨⟨?_, fun i ↦ by rw [← hϱω i]; exact hinvω i⟩, trivial⟩, ?_⟩
      · have h1 := hω.1
        rw [spectralLowerEvent_def, Set.mem_ofPred_eq] at h1
        rw [Set.mem_compl_iff, spectralLowerEvent_def, Set.mem_ofPred_eq]
        have hmeq := (gramSampleMatrix_isHermitian η (fun i ↦ X i ω)
          (w := fun i ↦ (ϱ (X i ω))⁻¹) (fun i ↦ inv_nonneg.mpr (hϱ_nn _))).minEigenvalue_congr
          (hG_eq_fn ω hϱω hηω) (gramSampleMatrix_isHermitian η₀ (XVec ω)
            (w := fun i ↦ (ϱ₀ (XVec ω i))⁻¹) (fun i ↦ inv_nonneg.mpr (hϱ₀_nn _)))
        change ¬ (gramSampleMatrix_isHermitian η₀ (XVec ω) (w := fun i ↦ (ϱ₀ (XVec ω i))⁻¹)
          (fun i ↦ inv_nonneg.mpr (hϱ₀_nn _))).minEigenvalue ≤ (n : ℝ) / 2
        rw [← hmeq]; exact h1
      · change T < normSq0 (XVec ω, epsVec ω); exact hnorm_eq_fn ω hϱω hηω ▸ hω.2
  let PX : Measure (Fin n → D) := P.map XVec
  let Q : Measure (Fin n → ℂ) := P.map epsVec
  have : IsProbabilityMeasure PX :=
    (Measure.isProbabilityMeasure_map_iff hXVec_meas).mpr inferInstance
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hepsVec_meas).mpr inferInstance
  have hgoodX0_nm : NullMeasurableSet goodX0 PX := by
    have hPX_law (i : Fin n) : Measure.map (fun xs : Fin n → D ↦ xs i) PX =
        μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ₀ x)) := by
      change Measure.map (fun xs : Fin n → D ↦ xs i) (P.map XVec) = _
      rw [(measurable_pi_apply i).aemeasurable.map_map_of_aemeasurable hXVec_meas,
        show (fun xs ↦ xs i) ∘ XVec = X i from rfl, hX_law i]
      exact withDensity_congr_ae (hϱ₀_ae.mono fun x hx ↦ congrArg ENNReal.ofReal hx)
    have h1 := (spectralLowerEvent_nullMeasurable hϱ₀_meas.aemeasurable hϱ₀_nn
      (fun i ↦ (measurable_pi_apply i).aemeasurable) hPX_law
      (fun k ↦ (hae k).trans (hη₀_ae k))).compl
    have h2 : MeasurableSet {xs : Fin n → D | ∀ i : Fin n, (ϱ₀ (xs i))⁻¹ ≤ invSup} := by
      rw [show {xs : Fin n → D | ∀ i : Fin n, (ϱ₀ (xs i))⁻¹ ≤ invSup} =
          ⋂ i : Fin n, {xs : Fin n → D | (ϱ₀ (xs i))⁻¹ ≤ invSup} by ext; simp]
      exact MeasurableSet.iInter fun i ↦ ((hϱ₀_meas.comp (measurable_pi_apply i)).inv)
        measurableSet_Iic
    exact h1.inter h2.nullMeasurableSet
  have hbad0_nm : NullMeasurableSet badNoise0 (PX.prod Q) :=
    (hgoodX0_nm.prod nullMeasurableSet_univ).inter
      (hnormSq0_meas measurableSet_Ioi).nullMeasurableSet
  have hξ_indep : iIndepFun (fun (i : Fin n) (v : Fin n → ℂ) ↦ v i) Q := by
    change iIndepFun (fun (i : Fin n) (v : Fin n → ℂ) ↦ v i) (P.map epsVec)
    rw [heps_indep.map_fun_eq_pi_map heps_meas]
    exact iIndepFun_pi (X := fun _ ↦ (id : ℂ → ℂ)) fun _ ↦ aemeasurable_id
  have hξ_mean (i : Fin n) : ∫ v : Fin n → ℂ, v i ∂Q = 0 := by
    change ∫ v, (fun u : Fin n → ℂ ↦ u i) v ∂(P.map epsVec) = 0
    rw [integral_map hepsVec_meas (measurable_pi_apply i).aestronglyMeasurable]; exact heps_mean i
  have hξ_var (i : Fin n) : ∫ v : Fin n → ℂ, ‖v i‖ ^ 2 ∂Q ≤ σ ^ 2 := by
    have hm : AEStronglyMeasurable (fun u : Fin n → ℂ ↦ ‖u i‖ ^ 2) (P.map epsVec) :=
      (by fun_prop : Continuous fun u : Fin n → ℂ ↦ ‖u i‖ ^ 2).aestronglyMeasurable
    change ∫ v, (fun u : Fin n → ℂ ↦ ‖u i‖ ^ 2) v ∂(P.map epsVec) ≤ σ ^ 2
    rw [integral_map hepsVec_meas hm]; exact heps_var i
  have hξ_bdd (i : Fin n) : ∀ᵐ v : Fin n → ℂ ∂Q, ‖v i‖ ≤ B :=
    (ae_map_iff hepsVec_meas ((continuous_norm.measurable.comp (measurable_pi_apply i))
      measurableSet_Iic)).mpr (heps_bdd i)
  have hslice_le (xs : Fin n → D) :
      Q (Prod.mk xs ⁻¹' badNoise0) ≤ ENNReal.ofReal (Real.exp (-t)) := by
    by_cases hxs : xs ∈ goodX0
    · have hM_op := (spectralLowerEvent_gram_bounds hn η₀ ϱ₀ hϱ₀_nn (fun i (u : Fin n → D) ↦ u i)
        hxs.1).2.2.2
      have htail := weightedLS_noise_L2_tail η₀ hη xs (fun i ↦ inv_nonneg.mpr (hϱ₀_nn _))
        hinvSup_nn hxs.2 hM_op hξ_indep (fun i ↦ (measurable_pi_apply i).aemeasurable)
        hξ_mean hB hξ_var hξ_bdd ht
      have hsub_slice : Prod.mk xs ⁻¹' badNoise0 ⊆ {v : Fin n → ℂ |
          T < ‖weightedLSApproxLp η₀ ηLp xs (fun i ↦ (ϱ₀ (xs i))⁻¹) v‖ ^ 2} := fun v hv ↦ by
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, badNoise0,
          normSq0] at hv ⊢; rw [norm_sq_weightedLSApproxLp hη]; exact hv.2
      have hreal_le : Q.real (Prod.mk xs ⁻¹' badNoise0) ≤ Real.exp (-t) :=
        (measureReal_mono hsub_slice).trans htail
      rw [measureReal_def] at hreal_le
      exact (ENNReal.ofReal_toReal (measure_ne_top Q _)).symm.trans_le
        (ENNReal.ofReal_le_ofReal hreal_le)
    · have hempty : Prod.mk xs ⁻¹' badNoise0 = ∅ := by ext v; simp [badNoise0, hxs]
      rw [hempty, measure_empty]; exact bot_le
  have hprod_le : P.real ((fun ω ↦ (XVec ω, epsVec ω)) ⁻¹' badNoise0) ≤ Real.exp (-t) := by
    have hmap_prod : P.map (fun ω ↦ (XVec ω, epsVec ω)) = PX.prod Q :=
      (indepFun_iff_map_prod_eq_prod_map_map hXVec_meas hepsVec_meas).mp hXeps_indep
    have hm1 : P ((fun ω ↦ (XVec ω, epsVec ω)) ⁻¹' badNoise0) = (PX.prod Q) badNoise0 := by
      rw [← hmap_prod, Measure.map_apply₀ hXY_meas (hmap_prod.symm ▸ hbad0_nm)]
    have hm2 : (PX.prod Q) badNoise0 ≤ ENNReal.ofReal (Real.exp (-t)) := by
      rw [Measure.prod_apply₀ hbad0_nm]; exact (lintegral_mono hslice_le).trans_eq (by simp)
    rw [measureReal_def, hm1]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm2).trans_eq
      (ENNReal.toReal_ofReal (Real.exp_pos (-t)).le)
  refine ⟨hB₃_nm, ?_⟩
  have hN_real : P.real N = 0 := by
    rw [measureReal_def, show P N = 0 from ae_iff.mp hgood_P, ENNReal.toReal_zero]
  have hu := (measureReal_mono (μ := P) hB₃_sub).trans
    (measureReal_union_le ((fun ω ↦ (XVec ω, epsVec ω)) ⁻¹' badNoise0) N)
  linarith

private lemma good_discretization_event_prob {m n : ℕ} [NeZero m] (hn : 0 < n) {D Ω : Type*}
    [MeasurableSpace D] [MeasurableSpace Ω] {μ : Measure D} {ϱ : D → ℝ}
    (hϱ_meas : AEMeasurable ϱ μ) (hϱ_nn : ∀ x, 0 ≤ ϱ x) (hϱ_pos : ∀ᵐ x ∂μ, 0 < ϱ x)
    (hprob : IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))))
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → D} (hX_indep : iIndepFun X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_law : ∀ i, Measure.map (X i) P = μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x)))
    {η : Fin m → D → ℂ} {ηLp : Fin m → Lp ℂ 2 μ} (hη : Orthonormal ℂ ηLp)
    (hae : ∀ k, (ηLp k : D → ℂ) =ᵐ[μ] η k) {f : D → ℂ} {fLp : Lp ℂ 2 μ}
    (hf_ae : (fLp : D → ℂ) =ᵐ[μ] f) (c : Fin m → ℂ) {R eInfW t : ℝ} (ht : 0 ≤ t)
    (hR_ae : ∀ᵐ x ∂μ, christoffel η x / ϱ x ≤ R) (hle : 10 * R * (Real.log m + t) ≤ n)
    (heInfW_ae : ∀ᵐ x ∂μ, ‖f x - evalSpan η c x‖ / Real.sqrt (ϱ x) ≤ eInfW) :
    let B₁ := spectralLowerEvent η ϱ hϱ_nn X
    let B₂ := discretizationTailEvent η ϱ f c ‖fLp - ∑ k : Fin m, c k • ηLp k‖ eInfW t X
    NullMeasurableSet (B₁ ∪ B₂) P ∧ P.real (B₁ ∪ B₂) ≤ 2 * Real.exp (-t) := by
  intro B₁ B₂
  have hB₁_nm := spectralLowerEvent_nullMeasurable hϱ_meas hϱ_nn hX_meas hX_law hae
  have hB₂_nm := discretizationTailEvent_nullMeasurable hϱ_meas hX_meas hX_law hae hf_ae c
    ‖fLp - ∑ k : Fin m, c k • ηLp k‖ eInfW t
  have hB₁_le := spectralLowerEvent_prob_le hn hϱ_meas hϱ_nn hϱ_pos hprob hX_indep hX_meas
    hX_law hη hae hR_ae hle
  have hB₂_le := discretizationTailEvent_prob_le hϱ_meas hϱ_nn hϱ_pos hX_indep hX_meas
    hX_law hae hf_ae c ht heInfW_ae
  exact ⟨hB₁_nm.union hB₂_nm, (measureReal_union_le B₁ B₂).trans (by linarith)⟩

private lemma weightedLS_good_event_prob {m n : ℕ} [NeZero m] (hn : 0 < n) {D Ω : Type*}
    [MeasurableSpace D] [MeasurableSpace Ω] {μ : Measure D} {ϱ : D → ℝ}
    (hϱ_meas : AEMeasurable ϱ μ) (hϱ_nn : ∀ x, 0 ≤ ϱ x) (hϱ_pos : ∀ᵐ x ∂μ, 0 < ϱ x)
    (hprob : IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))))
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → D} (hX_indep : iIndepFun X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_law : ∀ i, Measure.map (X i) P = μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x)))
    {eps : Fin n → Ω → ℂ} (hXeps_indep : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ eps i ω) P)
    (heps_indep : iIndepFun eps P) (heps_meas : ∀ i, AEMeasurable (eps i) P)
    (heps_mean : ∀ i, ∫ ω, eps i ω ∂P = 0) {B σ : ℝ} (hB : 0 ≤ B)
    (heps_var : ∀ i, ∫ ω, ‖eps i ω‖ ^ 2 ∂P ≤ σ ^ 2)
    (heps_bdd : ∀ i, ∀ᵐ ω ∂P, ‖eps i ω‖ ≤ B) {η : Fin m → D → ℂ} {ηLp : Fin m → Lp ℂ 2 μ}
    (hη : Orthonormal ℂ ηLp) (hae : ∀ k, (ηLp k : D → ℂ) =ᵐ[μ] η k) {f : D → ℂ}
    {fLp : Lp ℂ 2 μ} (hf_ae : (fLp : D → ℂ) =ᵐ[μ] f) (c : Fin m → ℂ) {R eInfW invSup t : ℝ}
    (ht : 0 ≤ t) (hR_ae : ∀ᵐ x ∂μ, christoffel η x / ϱ x ≤ R)
    (hle : 10 * R * (Real.log m + t) ≤ n)
    (heInfW_ae : ∀ᵐ x ∂μ, ‖f x - evalSpan η c x‖ / Real.sqrt (ϱ x) ≤ eInfW)
    (hinv_ae : ∀ᵐ x ∂μ, (ϱ x)⁻¹ ≤ invSup) {G : Set Ω}
    (hG : ∀ ω, ω ∉ spectralLowerEvent η ϱ hϱ_nn X →
      ω ∉ discretizationTailEvent η ϱ f c ‖fLp - ∑ k : Fin m, c k • ηLp k‖ eInfW t X →
      ‖weightedLSApproxLp η ηLp (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹)
          (fun i ↦ eps i ω)‖ ^ 2 ≤
        (2 * invSup) * (((m : ℝ) / (n : ℝ)) * (14 * B * Real.sqrt (t * σ ^ 2) + σ ^ 2) +
          128 * B ^ 2 * t / (n : ℝ)) → ω ∈ G) :
    1 - 3 * Real.exp (-t) ≤ P.real G := by
  let B₁ := spectralLowerEvent η ϱ hϱ_nn X
  let B₂ := discretizationTailEvent η ϱ f c ‖fLp - ∑ k : Fin m, c k • ηLp k‖ eInfW t X
  let B₃ : Set Ω := {ω | ω ∉ B₁ ∧ (2 * invSup) * (((m : ℝ) / (n : ℝ)) *
      (14 * B * Real.sqrt (t * σ ^ 2) + σ ^ 2) + 128 * B ^ 2 * t / (n : ℝ)) <
    ‖weightedLSApproxLp η ηLp (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹) (fun i ↦ eps i ω)‖ ^ 2}
  obtain ⟨h12_nm, h12_le⟩ := good_discretization_event_prob hn hϱ_meas hϱ_nn hϱ_pos hprob
    hX_indep hX_meas hX_law hη hae hf_ae c ht hR_ae hle heInfW_ae
  obtain ⟨hB₃_nm, hB₃_le⟩ := weightedLS_noise_L2_prob hn hϱ_meas hϱ_nn hprob hX_meas hX_law
    hXeps_indep heps_indep heps_meas heps_mean hB heps_var heps_bdd hη hae ht hinv_ae
  have hU_le : P.real ((B₁ ∪ B₂) ∪ B₃) ≤ 3 * Real.exp (-t) :=
    (measureReal_union_le (B₁ ∪ B₂) B₃).trans (by linarith)
  have hcompl : 1 - 3 * Real.exp (-t) ≤ P.real ((B₁ ∪ B₂) ∪ B₃)ᶜ := by
    rw [measureReal_compl₀ (h12_nm.union hB₃_nm), probReal_univ]; linarith
  refine hcompl.trans (measureReal_mono fun ω hω ↦ ?_)
  rw [Set.mem_compl_iff, Set.mem_union, Set.mem_union, not_or, not_or] at hω
  exact hG ω hω.1.1 hω.1.2 (by by_contra hlt; exact hω.2 ⟨hω.1.1, lt_of_not_ge hlt⟩)

end NoiseTail

/-! ### Theorem 1.1: Noisy Weighted Least Squares `L₂` Error Bounds -/

section Theorem11

/-- **Theorem 1.1 (, sharp `e_{∞,ϱ}` form)**: with joint probability at least
`1 - 3 * exp (-t)`, `‖f - S_m y‖_{L₂}² ≤ 14 (e(f, V_m, L₂)_{L₂} + √(t / n) e_{∞,ϱ})² +`
`(4 invSup) * ((m / n)(14 B √(t σ²) + σ²) + 128 B² t / n)`. -/
theorem weightedLS_L2_error_noisy {m n : ℕ} {D Ω : Type*} [MeasurableSpace D]
    [MeasurableSpace Ω] {μ : Measure D} {ϱ : D → ℝ} (hϱ_meas : AEMeasurable ϱ μ)
    (hϱ_nn : ∀ x, 0 ≤ ϱ x) (hϱ_pos : ∀ᵐ x ∂μ, 0 < ϱ x)
    (hprob : IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))))
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → D} (hX_indep : iIndepFun X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_law : ∀ i, Measure.map (X i) P = μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x)))
    {eps : Fin n → Ω → ℂ} (hXeps_indep : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ eps i ω) P)
    (heps_indep : iIndepFun eps P) (heps_meas : ∀ i, AEMeasurable (eps i) P)
    (heps_mean : ∀ i, ∫ ω, eps i ω ∂P = 0) {B σ : ℝ} (hB : 0 ≤ B)
    (heps_var : ∀ i, ∫ ω, ‖eps i ω‖ ^ 2 ∂P ≤ σ ^ 2)
    (heps_bdd : ∀ i, ∀ᵐ ω ∂P, ‖eps i ω‖ ≤ B) {η : Fin m → D → ℂ} {ηLp : Fin m → Lp ℂ 2 μ}
    (hη : Orthonormal ℂ ηLp) (hae : ∀ k, (ηLp k : D → ℂ) =ᵐ[μ] η k) {f : D → ℂ}
    {fLp : Lp ℂ 2 μ} (hf_ae : (fLp : D → ℂ) =ᵐ[μ] f) {R eInfW invSup t : ℝ} (ht : 0 ≤ t)
    (hR_ae : ∀ᵐ x ∂μ, christoffel η x / ϱ x ≤ R) (hle : 10 * R * (Real.log m + t) ≤ n)
    (heInfW_ae : ∀ᵐ x ∂μ, ‖f x - evalSpan η (bestL2Coeffs ηLp fLp) x‖ / Real.sqrt (ϱ x) ≤ eInfW)
    (hinv_ae : ∀ᵐ x ∂μ, (ϱ x)⁻¹ ≤ invSup) :
    1 - 3 * Real.exp (-t) ≤ P.real {ω |
      ‖fLp - weightedLSApproxLp η ηLp (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹)
          (fun i ↦ f (X i ω) + eps i ω)‖ ^ 2 ≤
        14 * (bestL2Error ηLp fLp + Real.sqrt (t / (n : ℝ)) * eInfW) ^ 2 +
          (4 * invSup) * (((m : ℝ) / (n : ℝ)) * (14 * B * Real.sqrt (t * σ ^ 2) + σ ^ 2) +
            128 * B ^ 2 * t / (n : ℝ))} := by
  have heInfW_nn : 0 ≤ eInfW := nonneg_of_ae_le_withDensity hprob
    (fun x ↦ div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) heInfW_ae
  have hinvSup_nn : 0 ≤ invSup :=
    nonneg_of_ae_le_withDensity hprob (fun x ↦ inv_nonneg.mpr (hϱ_nn x)) hinv_ae
  refine prob_ge_one_sub_exp_cases hϱ_meas hϱ_nn hϱ_pos hprob hη hae (by norm_num) ht hR_ae hle
    (fun hm0 ω ↦ ?_) fun hn_pos _ htn ↦ ?_
  · have hk : ∀ k : Fin m, False := fun k ↦ Nat.not_lt_zero k.1 (hm0 ▸ k.2)
    simp only [Set.mem_ofPred_eq, hm0, Nat.cast_zero, zero_div, zero_mul, zero_add]
    rw [show weightedLSApproxLp η ηLp (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹)
        (fun i ↦ f (X i ω) + eps i ω) = 0 by
        rw [weightedLSApproxLp_def]; exact Finset.sum_eq_zero fun k _ ↦ (hk k).elim,
      sub_zero, bestL2Error_apply, show bestL2Approx ηLp fLp = 0 by
        rw [bestL2Approx_def]; exact Finset.sum_eq_zero fun k _ ↦ (hk k).elim, sub_zero]
    have h1 : 0 ≤ Real.sqrt (t / (n : ℝ)) * eInfW := mul_nonneg (Real.sqrt_nonneg _) heInfW_nn
    have h2 : 0 ≤ (4 * invSup) * (128 * B ^ 2 * t / (n : ℝ)) := by positivity
    nlinarith [norm_nonneg fLp]
  · refine weightedLS_good_event_prob hn_pos hϱ_meas hϱ_nn hϱ_pos hprob hX_indep hX_meas hX_law
      hXeps_indep heps_indep heps_meas heps_mean hB heps_var heps_bdd hη hae hf_ae
      (bestL2Coeffs ηLp fLp) ht hR_ae hle heInfW_ae hinv_ae fun ω hω1 hω2 hnoise_le ↦ ?_
    have hd := weightedLS_discretization_on_good hn_pos η ηLp hη ϱ hϱ_nn X f fLp
      (bestL2Coeffs ηLp fLp) ht htn heInfW_nn hω1 hω2
    rw [← bestL2Approx_eq_sum_coeffs ηLp fLp, ← bestL2Error_apply] at hd
    have hsplit := l2_error_splitting η hη (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹) fLp
      (fun i ↦ f (X i ω)) (fun i ↦ eps i ω)
    have he2_le : bestL2Error ηLp fLp ^ 2 ≤
        (bestL2Error ηLp fLp + Real.sqrt (t / (n : ℝ)) * eInfW) ^ 2 := by
      have h1 := mul_nonneg (Real.sqrt_nonneg (t / (n : ℝ))) heInfW_nn
      nlinarith [bestL2Error_nonneg ηLp fLp]
    dsimp only [Set.mem_ofPred_eq]
    rw [show (fun i ↦ f (X i ω) + eps i ω) = (fun i ↦ f (X i ω)) + fun i ↦ eps i ω from rfl]
    nlinarith [sq_nonneg (bestL2Error ηLp fLp + Real.sqrt (t / (n : ℝ)) * eInfW)]

/-- **Theorem 1.1 (, `‖1 / ϱ‖_∞` and `bestL2LInfError` corollary)**:
when `(ϱ x)⁻¹ ≤ invSup` `μ`-a.e. and `f - P(f, V_m, L₂) ∈ L_∞(μ)`, the noisy `L₂` error bound
holds with `√invSup * bestL2LInfError η ηLp f fLp`. -/
theorem weightedLS_L2_error_noisy_of_memLp_top {m n : ℕ} {D Ω : Type*} [MeasurableSpace D]
    [MeasurableSpace Ω] {μ : Measure D} {ϱ : D → ℝ} (hϱ_meas : AEMeasurable ϱ μ)
    (hϱ_nn : ∀ x, 0 ≤ ϱ x) (hϱ_pos : ∀ᵐ x ∂μ, 0 < ϱ x)
    (hprob : IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))))
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → D} (hX_indep : iIndepFun X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_law : ∀ i, Measure.map (X i) P = μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x)))
    {eps : Fin n → Ω → ℂ} (hXeps_indep : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ eps i ω) P)
    (heps_indep : iIndepFun eps P) (heps_meas : ∀ i, AEMeasurable (eps i) P)
    (heps_mean : ∀ i, ∫ ω, eps i ω ∂P = 0) {B σ : ℝ} (hB : 0 ≤ B)
    (heps_var : ∀ i, ∫ ω, ‖eps i ω‖ ^ 2 ∂P ≤ σ ^ 2)
    (heps_bdd : ∀ i, ∀ᵐ ω ∂P, ‖eps i ω‖ ≤ B) {η : Fin m → D → ℂ} {ηLp : Fin m → Lp ℂ 2 μ}
    (hη : Orthonormal ℂ ηLp) (hae : ∀ k, (ηLp k : D → ℂ) =ᵐ[μ] η k) {f : D → ℂ}
    {fLp : Lp ℂ 2 μ} (hf_ae : (fLp : D → ℂ) =ᵐ[μ] f) {R invSup t : ℝ} (ht : 0 ≤ t)
    (hR_ae : ∀ᵐ x ∂μ, christoffel η x / ϱ x ≤ R) (hle : 10 * R * (Real.log m + t) ≤ n)
    (hinv_ae : ∀ᵐ x ∂μ, (ϱ x)⁻¹ ≤ invSup)
    (hg_mem : MemLp (fun x ↦ f x - evalSpan η (bestL2Coeffs ηLp fLp) x) ∞ μ) :
    1 - 3 * Real.exp (-t) ≤ P.real {ω |
      ‖fLp - weightedLSApproxLp η ηLp (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹)
          (fun i ↦ f (X i ω) + eps i ω)‖ ^ 2 ≤
        14 * (bestL2Error ηLp fLp +
            Real.sqrt (t / (n : ℝ)) * (Real.sqrt invSup * bestL2LInfError η ηLp f fLp)) ^ 2 +
          (4 * invSup) * (((m : ℝ) / (n : ℝ)) * (14 * B * Real.sqrt (t * σ ^ 2) + σ ^ 2) +
            128 * B ^ 2 * t / (n : ℝ))} :=
  weightedLS_L2_error_noisy hϱ_meas hϱ_nn hϱ_pos hprob hX_indep hX_meas hX_law
    hXeps_indep heps_indep heps_meas heps_mean hB heps_var heps_bdd hη hae hf_ae ht hR_ae hle
    (ae_div_sqrt_le_of_memLp_top hϱ_pos hinv_ae hg_mem (by rw [bestL2LInfError_def])) hinv_ae

end Theorem11

/-! ### Repaired Theorem 3.4: `L_∞` Discretization and Noisy Error Bounds -/

section Theorem34

private lemma eLpNorm_evalSpan_sub_weightedLSApprox_le {m n : ℕ} {D : Type*}
    [MeasurableSpace D] {μ : Measure D} (η : Fin m → D → ℂ) {ηLp : Fin m → Lp ℂ 2 μ}
    (hη : Orthonormal ℂ ηLp) (hae : ∀ k, (ηLp k : D → ℂ) =ᵐ[μ] η k)
    (hbdd : BddAbove (Set.range (christoffel η))) (xs : Fin n → D) (w : Fin n → ℝ)
    (c : Fin m → ℂ) (fVec : Fin n → ℂ) :
    (eLpNorm (fun x ↦ evalSpan η c x - weightedLSApprox η xs w fVec x) ∞ μ).toReal ≤
      Real.sqrt (christoffelSup η) *
        ‖(∑ k : Fin m, c k • ηLp k) - weightedLSApproxLp η ηLp xs w fVec‖ := by
  have hm : ∀ k, AEStronglyMeasurable (η k) μ := fun k ↦
    (Lp.aestronglyMeasurable (ηLp k)).congr (hae k)
  rw [show (fun x ↦ evalSpan η c x - weightedLSApprox η xs w fVec x) =
      evalSpan η (c - weightedLSHat η xs w fVec) by ext x; rw [weightedLSApprox_def, evalSpan_sub],
    show (∑ k : Fin m, c k • ηLp k) - weightedLSApproxLp η ηLp xs w fVec =
      ∑ k : Fin m, (c k - weightedLSHat η xs w fVec k) • ηLp k by
      rw [weightedLSApproxLp_def, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ (sub_smul _ _ _).symm]
  exact eLpNorm_evalSpan_top_le η hη hbdd hm _

/-- Discretization `L_∞` error bound for `evalSpan η c - S_m f` with probability at least
`1 - 2 * exp (-t)`. -/
theorem weightedLS_discretization_LInf_error {m n : ℕ} {D Ω : Type*} [MeasurableSpace D]
    [MeasurableSpace Ω] {μ : Measure D} {ϱ : D → ℝ} (hϱ_meas : AEMeasurable ϱ μ)
    (hϱ_nn : ∀ x, 0 ≤ ϱ x) (hϱ_pos : ∀ᵐ x ∂μ, 0 < ϱ x)
    (hprob : IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))))
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → D} (hX_indep : iIndepFun X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_law : ∀ i, Measure.map (X i) P = μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x)))
    {η : Fin m → D → ℂ} {ηLp : Fin m → Lp ℂ 2 μ} (hη : Orthonormal ℂ ηLp)
    (hae : ∀ k, (ηLp k : D → ℂ) =ᵐ[μ] η k) (hbdd : BddAbove (Set.range (christoffel η)))
    {f : D → ℂ} {fLp : Lp ℂ 2 μ} (hf_ae : (fLp : D → ℂ) =ᵐ[μ] f) (c : Fin m → ℂ)
    {R eInfW t : ℝ} (ht : 0 ≤ t) (hR_ae : ∀ᵐ x ∂μ, christoffel η x / ϱ x ≤ R)
    (hle : 10 * R * (Real.log m + t) ≤ n)
    (heInfW_ae : ∀ᵐ x ∂μ, ‖f x - evalSpan η c x‖ / Real.sqrt (ϱ x) ≤ eInfW) :
    1 - 2 * Real.exp (-t) ≤ P.real {ω |
      (eLpNorm (fun x ↦ evalSpan η c x -
          weightedLSApprox η (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹)
            (fun i ↦ f (X i ω)) x) ∞ μ).toReal ≤
        Real.sqrt ((10 / 3 : ℝ) * christoffelSup η) *
          (‖fLp - ∑ k : Fin m, c k • ηLp k‖ + Real.sqrt (t / (n : ℝ)) * eInfW)} := by
  have heInfW_nn : 0 ≤ eInfW := nonneg_of_ae_le_withDensity hprob
    (fun x ↦ div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) heInfW_ae
  refine prob_ge_one_sub_exp_cases hϱ_meas hϱ_nn hϱ_pos hprob hη hae (by norm_num) ht hR_ae hle
    (fun hm0 ω ↦ ?_) fun hn_pos _ htn ↦ ?_
  · have hk : ∀ k : Fin m, False := fun k ↦ Nat.not_lt_zero k.1 (hm0 ▸ k.2)
    simp only [Set.mem_ofPred_eq]
    rw [show (fun x ↦ evalSpan η c x - weightedLSApprox η (fun i ↦ X i ω)
        (fun i ↦ (ϱ (X i ω))⁻¹) (fun i ↦ f (X i ω)) x) = 0 by
        ext x; simp [evalSpan_apply, weightedLSApprox_apply,
          Finset.sum_eq_zero fun k _ ↦ (hk k).elim],
      eLpNorm_zero, ENNReal.toReal_zero]
    exact mul_nonneg (Real.sqrt_nonneg _)
      (add_nonneg (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) heInfW_nn))
  · obtain ⟨h12_nm, h12_le⟩ := good_discretization_event_prob hn_pos hϱ_meas hϱ_nn hϱ_pos hprob
      hX_indep hX_meas hX_law hη hae hf_ae c ht hR_ae hle heInfW_ae
    have hcompl : 1 - 2 * Real.exp (-t) ≤
        P.real (spectralLowerEvent η ϱ hϱ_nn X ∪
          discretizationTailEvent η ϱ f c ‖fLp - ∑ k : Fin m, c k • ηLp k‖ eInfW t X)ᶜ := by
      rw [measureReal_compl₀ h12_nm, probReal_univ]; linarith
    refine hcompl.trans (measureReal_mono fun ω hω ↦ ?_)
    rw [Set.mem_compl_iff, Set.mem_union, not_or] at hω
    have hd := weightedLS_discretization_on_good hn_pos η ηLp hη ϱ hϱ_nn X f fLp c ht htn
      heInfW_nn hω.1 hω.2
    have hnorm_le : ‖(∑ k : Fin m, c k • ηLp k) - weightedLSApproxLp η ηLp (fun i ↦ X i ω)
        (fun i ↦ (ϱ (X i ω))⁻¹) (fun i ↦ f (X i ω))‖ ≤ Real.sqrt (10 / 3 : ℝ) *
          (‖fLp - ∑ k : Fin m, c k • ηLp k‖ + Real.sqrt (t / (n : ℝ)) * eInfW) := by
      have hsq := Real.sqrt_le_sqrt hd
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (add_nonneg (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) heInfW_nn))]
        at hsq
    have htop := eLpNorm_evalSpan_sub_weightedLSApprox_le η hη hae hbdd (fun i ↦ X i ω)
      (fun i ↦ (ϱ (X i ω))⁻¹) c (fun i ↦ f (X i ω))
    refine htop.trans ((mul_le_mul_of_nonneg_left hnorm_le (Real.sqrt_nonneg _)).trans_eq ?_)
    rw [← mul_assoc, ← Real.sqrt_mul (christoffelSup_nonneg η), mul_comm (christoffelSup η)]

/-- **Repaired Theorem 3.4 (, sharp `e_{∞,ϱ}` form)**: with joint probability at
least `1 - 3 * exp (-t)`, for any span coefficient vector `c_inf : Fin m → ℂ` with
`f - evalSpan η c_inf ∈ L_∞(μ)`,
`‖f - S_m y‖_{L_∞} ≤ ‖f - evalSpan η c_inf‖_{L_∞} + √((10 / 3) N(V_m)) (‖f - ∑ c_inf,k η_k‖_{L₂} +`
`√(t / n) e_{∞,ϱ}) + √(2 invSup N(V_m)) √((m / n)(14 B √(t σ²) + σ²) + 128 B² t / n)`. -/
theorem weightedLS_LInf_error_noisy {m n : ℕ} {D Ω : Type*} [MeasurableSpace D]
    [MeasurableSpace Ω] {μ : Measure D} {ϱ : D → ℝ} (hϱ_meas : AEMeasurable ϱ μ)
    (hϱ_nn : ∀ x, 0 ≤ ϱ x) (hϱ_pos : ∀ᵐ x ∂μ, 0 < ϱ x)
    (hprob : IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))))
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → D} (hX_indep : iIndepFun X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_law : ∀ i, Measure.map (X i) P = μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x)))
    {eps : Fin n → Ω → ℂ} (hXeps_indep : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ eps i ω) P)
    (heps_indep : iIndepFun eps P) (heps_meas : ∀ i, AEMeasurable (eps i) P)
    (heps_mean : ∀ i, ∫ ω, eps i ω ∂P = 0) {B σ : ℝ} (hB : 0 ≤ B)
    (heps_var : ∀ i, ∫ ω, ‖eps i ω‖ ^ 2 ∂P ≤ σ ^ 2)
    (heps_bdd : ∀ i, ∀ᵐ ω ∂P, ‖eps i ω‖ ≤ B) {η : Fin m → D → ℂ} {ηLp : Fin m → Lp ℂ 2 μ}
    (hη : Orthonormal ℂ ηLp) (hae : ∀ k, (ηLp k : D → ℂ) =ᵐ[μ] η k)
    (hbdd : BddAbove (Set.range (christoffel η))) {f : D → ℂ} {fLp : Lp ℂ 2 μ}
    (hf_ae : (fLp : D → ℂ) =ᵐ[μ] f) (c_inf : Fin m → ℂ)
    (hg_mem : MemLp (fun x ↦ f x - evalSpan η c_inf x) ∞ μ) {R eInfInfW invSup t : ℝ}
    (ht : 0 ≤ t) (hR_ae : ∀ᵐ x ∂μ, christoffel η x / ϱ x ≤ R)
    (hle : 10 * R * (Real.log m + t) ≤ n)
    (heInfInfW_ae : ∀ᵐ x ∂μ, ‖f x - evalSpan η c_inf x‖ / Real.sqrt (ϱ x) ≤ eInfInfW)
    (hinv_ae : ∀ᵐ x ∂μ, (ϱ x)⁻¹ ≤ invSup) :
    1 - 3 * Real.exp (-t) ≤ P.real {ω |
      (eLpNorm (fun x ↦ f x - weightedLSApprox η (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹)
          (fun i ↦ f (X i ω) + eps i ω) x) ∞ μ).toReal ≤
        (eLpNorm (fun x ↦ f x - evalSpan η c_inf x) ∞ μ).toReal +
          Real.sqrt ((10 / 3 : ℝ) * christoffelSup η) *
            (‖fLp - ∑ k : Fin m, c_inf k • ηLp k‖ + Real.sqrt (t / (n : ℝ)) * eInfInfW) +
          Real.sqrt (2 * invSup * christoffelSup η) *
            Real.sqrt (((m : ℝ) / (n : ℝ)) * (14 * B * Real.sqrt (t * σ ^ 2) + σ ^ 2) +
              128 * B ^ 2 * t / (n : ℝ))} := by
  have heInfInfW_nn : 0 ≤ eInfInfW := nonneg_of_ae_le_withDensity hprob
    (fun x ↦ div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) heInfInfW_ae
  have hinvSup_nn : 0 ≤ invSup :=
    nonneg_of_ae_le_withDensity hprob (fun x ↦ inv_nonneg.mpr (hϱ_nn x)) hinv_ae
  refine prob_ge_one_sub_exp_cases hϱ_meas hϱ_nn hϱ_pos hprob hη hae (by norm_num) ht hR_ae hle
    (fun hm0 ω ↦ ?_) fun hn_pos _ htn ↦ ?_
  · have hk : ∀ k : Fin m, False := fun k ↦ Nat.not_lt_zero k.1 (hm0 ▸ k.2)
    simp only [Set.mem_ofPred_eq, hm0, Nat.cast_zero, zero_div, zero_mul, zero_add]
    rw [show (fun x ↦ f x - weightedLSApprox η (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹)
        (fun i ↦ f (X i ω) + eps i ω) x) = f by
        ext x; simp [weightedLSApprox_apply, Finset.sum_eq_zero fun k _ ↦ (hk k).elim],
      show (fun x ↦ f x - evalSpan η c_inf x) = f by
        ext x; simp [evalSpan_apply, Finset.sum_eq_zero fun k _ ↦ (hk k).elim]]
    have h1 : 0 ≤ Real.sqrt ((10 / 3 : ℝ) * christoffelSup η) *
        (‖fLp - ∑ k : Fin m, c_inf k • ηLp k‖ + Real.sqrt (t / (n : ℝ)) * eInfInfW) :=
      mul_nonneg (Real.sqrt_nonneg _)
        (add_nonneg (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) heInfInfW_nn))
    have h2 : 0 ≤ Real.sqrt (2 * invSup * christoffelSup η) *
        Real.sqrt (128 * B ^ 2 * t / (n : ℝ)) := by positivity
    linarith
  · have hη_mem : ∀ k : Fin m, MemLp (η k) ∞ μ := memLp_top_of_bddAbove_christoffel hae hbdd
    refine weightedLS_good_event_prob hn_pos hϱ_meas hϱ_nn hϱ_pos hprob hX_indep hX_meas hX_law
      hXeps_indep heps_indep heps_meas heps_mean hB heps_var heps_bdd hη hae hf_ae c_inf ht
      hR_ae hle heInfInfW_ae hinv_ae fun ω hω1 hω2 hnoise_le ↦ ?_
    let xs := fun i ↦ X i ω
    let w := fun i ↦ (ϱ (X i ω))⁻¹
    let fVec := fun i ↦ f (X i ω)
    let epsVec := fun i ↦ eps i ω
    let g₁ : D → ℂ := fun x ↦ f x - evalSpan η c_inf x
    let g₂ : D → ℂ := fun x ↦ evalSpan η c_inf x - weightedLSApprox η xs w fVec x
    let g₃ : D → ℂ := fun x ↦ -weightedLSApprox η xs w epsVec x
    have hmem2 : MemLp g₂ ∞ μ :=
      (show g₂ = evalSpan η (c_inf - weightedLSHat η xs w fVec) by
        ext x; simp only [g₂, weightedLSApprox_def, evalSpan_sub]) ▸ memLp_top_evalSpan hη_mem _
    have hmem3 : MemLp g₃ ∞ μ :=
      (show g₃ = evalSpan η (-weightedLSHat η xs w epsVec) by
        ext x; simp only [g₃, weightedLSApprox_apply, evalSpan_apply, Pi.neg_apply, neg_mul,
          Finset.sum_neg_distrib]) ▸ memLp_top_evalSpan hη_mem _
    have hsum_eq : (fun x ↦ f x - weightedLSApprox η xs w (fun i ↦ f (X i ω) + eps i ω) x) =
        g₁ + g₂ + g₃ := by
      ext x
      rw [show (fun i ↦ f (X i ω) + eps i ω) = fVec + epsVec from rfl, weightedLSApprox_add]
      dsimp only [Pi.add_apply, g₁, g₂, g₃]; ring
    have hd := weightedLS_discretization_on_good hn_pos η ηLp hη ϱ hϱ_nn X f fLp c_inf ht htn
      heInfInfW_nn hω1 hω2
    have hd_norm : ‖(∑ k : Fin m, c_inf k • ηLp k) - weightedLSApproxLp η ηLp xs w fVec‖ ≤
        Real.sqrt (10 / 3 : ℝ) *
          (‖fLp - ∑ k : Fin m, c_inf k • ηLp k‖ + Real.sqrt (t / (n : ℝ)) * eInfInfW) := by
      have hsq := Real.sqrt_le_sqrt hd
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by norm_num), Real.sqrt_sq (add_nonneg
        (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) heInfInfW_nn))] at hsq
    have hg₂_le : (eLpNorm g₂ ∞ μ).toReal ≤ Real.sqrt ((10 / 3 : ℝ) * christoffelSup η) *
        (‖fLp - ∑ k : Fin m, c_inf k • ηLp k‖ + Real.sqrt (t / (n : ℝ)) * eInfInfW) := by
      refine (eLpNorm_evalSpan_sub_weightedLSApprox_le η hη hae hbdd xs w c_inf fVec).trans
        ((mul_le_mul_of_nonneg_left hd_norm (Real.sqrt_nonneg _)).trans_eq ?_)
      rw [← mul_assoc, ← Real.sqrt_mul (christoffelSup_nonneg η), mul_comm (christoffelSup η)]
    have hg₃_le : (eLpNorm g₃ ∞ μ).toReal ≤ Real.sqrt (2 * invSup * christoffelSup η) *
        Real.sqrt (((m : ℝ) / (n : ℝ)) * (14 * B * Real.sqrt (t * σ ^ 2) + σ ^ 2) +
          128 * B ^ 2 * t / (n : ℝ)) := by
      have heq_neg : eLpNorm g₃ ∞ μ = eLpNorm (evalSpan η (weightedLSHat η xs w epsVec)) ∞ μ := by
        rw [show g₃ = -evalSpan η (weightedLSHat η xs w epsVec) by ext x; simp [g₃], eLpNorm_neg]
      have htop := eLpNorm_evalSpan_top_le η hη hbdd (fun k ↦ (hη_mem k).aestronglyMeasurable)
        (weightedLSHat η xs w epsVec)
      rw [← weightedLSApproxLp_def] at htop
      have hsqrt_noise : ‖weightedLSApproxLp η ηLp xs w epsVec‖ ≤ Real.sqrt (2 * invSup) *
          Real.sqrt (((m : ℝ) / (n : ℝ)) * (14 * B * Real.sqrt (t * σ ^ 2) + σ ^ 2) +
            128 * B ^ 2 * t / (n : ℝ)) := by
        have hsq := Real.sqrt_le_sqrt hnoise_le
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity)] at hsq
      rw [heq_neg]
      refine htop.trans ((mul_le_mul_of_nonneg_left hsqrt_noise (Real.sqrt_nonneg _)).trans_eq ?_)
      rw [← mul_assoc, ← Real.sqrt_mul (christoffelSup_nonneg η), mul_comm (christoffelSup η)]
    dsimp only [Set.mem_ofPred_eq]; rw [hsum_eq]
    exact (eLpNorm_top_tri3 hg_mem hmem2 hmem3).trans
      (add_le_add (add_le_add le_rfl hg₂_le) hg₃_le)

/-- **Repaired Theorem 3.4 (, `IsBestLInfApprox` specialization)**:
for any best `L_∞(μ)` approximation `c_inf : Fin m → ℂ` (`IsBestLInfApprox η μ f c_inf`) when
`f ∈ L_∞(μ)` and `(ϱ x)⁻¹ ≤ invSup` `μ`-a.e., the noisy `L_∞` error bound holds with
`eInfInf = bestLInfError η μ f` and `eInfInfW = √invSup * bestLInfError η μ f`. -/
theorem weightedLS_LInf_error_noisy_of_isBestLInfApprox {m n : ℕ} {D Ω : Type*}
    [MeasurableSpace D] [MeasurableSpace Ω] {μ : Measure D} {ϱ : D → ℝ}
    (hϱ_meas : AEMeasurable ϱ μ) (hϱ_nn : ∀ x, 0 ≤ ϱ x) (hϱ_pos : ∀ᵐ x ∂μ, 0 < ϱ x)
    (hprob : IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x))))
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → D} (hX_indep : iIndepFun X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_law : ∀ i, Measure.map (X i) P = μ.withDensity (fun x ↦ ENNReal.ofReal (ϱ x)))
    {eps : Fin n → Ω → ℂ} (hXeps_indep : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ eps i ω) P)
    (heps_indep : iIndepFun eps P) (heps_meas : ∀ i, AEMeasurable (eps i) P)
    (heps_mean : ∀ i, ∫ ω, eps i ω ∂P = 0) {B σ : ℝ} (hB : 0 ≤ B)
    (heps_var : ∀ i, ∫ ω, ‖eps i ω‖ ^ 2 ∂P ≤ σ ^ 2)
    (heps_bdd : ∀ i, ∀ᵐ ω ∂P, ‖eps i ω‖ ≤ B) {η : Fin m → D → ℂ} {ηLp : Fin m → Lp ℂ 2 μ}
    (hη : Orthonormal ℂ ηLp) (hae : ∀ k, (ηLp k : D → ℂ) =ᵐ[μ] η k)
    (hbdd : BddAbove (Set.range (christoffel η))) {f : D → ℂ} {fLp : Lp ℂ 2 μ}
    (hf_ae : (fLp : D → ℂ) =ᵐ[μ] f) (hf_mem : MemLp f ∞ μ) {c_inf : Fin m → ℂ}
    (hc_inf : IsBestLInfApprox η μ f c_inf) {R invSup t : ℝ} (ht : 0 ≤ t)
    (hR_ae : ∀ᵐ x ∂μ, christoffel η x / ϱ x ≤ R) (hle : 10 * R * (Real.log m + t) ≤ n)
    (hinv_ae : ∀ᵐ x ∂μ, (ϱ x)⁻¹ ≤ invSup) :
    1 - 3 * Real.exp (-t) ≤ P.real {ω |
      (eLpNorm (fun x ↦ f x - weightedLSApprox η (fun i ↦ X i ω) (fun i ↦ (ϱ (X i ω))⁻¹)
          (fun i ↦ f (X i ω) + eps i ω) x) ∞ μ).toReal ≤
        bestLInfError η μ f +
          Real.sqrt ((10 / 3 : ℝ) * christoffelSup η) *
            (‖fLp - ∑ k : Fin m, c_inf k • ηLp k‖ +
              Real.sqrt (t / (n : ℝ)) * (Real.sqrt invSup * bestLInfError η μ f)) +
          Real.sqrt (2 * invSup * christoffelSup η) *
            Real.sqrt (((m : ℝ) / (n : ℝ)) * (14 * B * Real.sqrt (t * σ ^ 2) + σ ^ 2) +
              128 * B ^ 2 * t / (n : ℝ))} := by
  have hη_mem : ∀ k : Fin m, MemLp (η k) ∞ μ := memLp_top_of_bddAbove_christoffel hae hbdd
  have hg_mem : MemLp (fun x ↦ f x - evalSpan η c_inf x) ∞ μ :=
    hf_mem.sub (memLp_top_evalSpan hη_mem c_inf)
  have hbest_eq : (eLpNorm (fun x ↦ f x - evalSpan η c_inf x) ∞ μ).toReal =
      bestLInfError η μ f := (hc_inf.bestLInfError_eq hf_mem hη_mem).symm
  simpa only [hbest_eq] using
    weightedLS_LInf_error_noisy hϱ_meas hϱ_nn hϱ_pos hprob hX_indep hX_meas hX_law
      hXeps_indep heps_indep heps_meas heps_mean hB heps_var heps_bdd hη hae hbdd hf_ae c_inf
      hg_mem ht hR_ae hle
      (ae_div_sqrt_le_of_memLp_top hϱ_pos hinv_ae hg_mem hbest_eq.le) hinv_ae

end Theorem34

end Papers.arxiv_2204_04436
