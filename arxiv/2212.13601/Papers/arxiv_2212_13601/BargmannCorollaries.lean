module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Othmane El Moize, Zouhaïr Mouayn, Khalid
   Ahbli, "$q$-deformed coherent states associated with the sequence $x_n^{q,\alpha }=(1+\alpha
   q^{n-1})[n]_q$", arXiv:2212.13601 (v1), https://arxiv.org/abs/2212.13601. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13601.BargmannTransform

import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integral Representation of Al--Salam--Chihara Polynomials and Arïk--Coon Limit

Formalization of Corollary 1 (Eq. (378), repaired) and Corollary 2 (Eq. (384)) in Section 4 of
El Moize, Mouayn, and Ahbli (`arXiv:2212.13601v1`):

1. **Corollary 1 (Eq. (378), repaired)**:
   - Proves the Abel-dilated integral formula over $\nu_{q,\alpha}$ with $(\bar{z}\sqrt{1-q})^n$
     (`integral_conj_mul_bargmannKernel_dilated_polyBasis` and
     `integral_conj_mul_bargmannKernel_dilated_nuMeasure`) and its radial limit as $\rho \to 1^-$
     (`tendsto_integral_conj_mul_bargmannKernel_dilated_nuMeasure`).
   - Proves the exact integral over the open disk $\mathbb{C}_q$
     (`integral_conj_mul_bargmannKernel_diskQ_nuMeasure`), exhibiting the $m = 0$ boundary-circle
     deficit $1 - (-\alpha q^n; q)_\infty (q^{n+1}; q)_\infty$.
   - Exhibits explicit counterexamples to printed Eq. (378): vanishing of the unconjugated
     integral for $n \ge 1$ (`corollary1_unconjugated_counterexample`), failure at $n = 0$ over
     $\mathbb{C}_q$ (`corollary1_diskQ_n_zero_counterexample`), divergence of the ${}_2\phi_1$
     series on $|z| = (1-q)^{-1/2}$ (`not_summable_bargmannKernel_phi21_on_circle0`), and
     non-integrability of the $\alpha = 0$ kernel on $\nu_{q,0}$
     (`not_integrable_arikCoonKernel_nuMeasure`).
2. **Corollary 2 (Eq. (384), $\alpha = 0$ Arïk--Coon specialization)**:
   `arikCoonKernel`, `bargmannKernel_zero`, and `bargmannTransform_zero`.

## Main declarations

* `Papers.arxiv_2212_13601.integral_conj_mul_bargmannKernel_dilated_nuMeasure`,
  `Papers.arxiv_2212_13601.tendsto_integral_conj_mul_bargmannKernel_dilated_nuMeasure`,
  `Papers.arxiv_2212_13601.integral_conj_mul_bargmannKernel_diskQ_nuMeasure`.
* `Papers.arxiv_2212_13601.corollary1_unconjugated_counterexample`,
  `Papers.arxiv_2212_13601.corollary1_diskQ_n_zero_counterexample`,
  `Papers.arxiv_2212_13601.not_summable_bargmannKernel_phi21_on_circle0`,
  `Papers.arxiv_2212_13601.not_integrable_arikCoonKernel_nuMeasure`.
* `Papers.arxiv_2212_13601.arikCoonKernel`,
  `Papers.arxiv_2212_13601.bargmannKernel_zero`,
  `Papers.arxiv_2212_13601.bargmannTransform_zero`.
-/

public section

namespace Papers.arxiv_2212_13601

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal InnerProductSpace

/-! ### Corollary 1: Repaired integral representations & counterexamples (Eq. (378)) -/

section Corollary1

private lemma polyBasis_mul_sqrt_eq_alSalamChihara {q α : ℝ} (h : IsValidParam q α)
    (hα : α ≠ 0) (n : ℕ) {ξ : ℝ} (hξ : |ξ * Real.sqrt (1 - q) / 2| ≤ 1) :
    ((Real.sqrt (1 - q) : ℝ) : ℂ) ^ n * ((Real.sqrt (qAlphaFactorial q α n) : ℝ) : ℂ) *
      (polyBasis q α n ξ : ℂ) =
      alSalamChihara n (ξ * Real.sqrt (1 - q) / 2)
        ((α : ℂ) ^ (1 / 2 : ℂ)) (-((α : ℂ) ^ (1 / 2 : ℂ))) q := by
  rw [polyBasis_eq_alSalamChihara h hα n hξ, qAlphaFactorial_def,
    QCalculus.qPochhammer_self_eq_one_sub_pow_mul_qFactorial]
  have h1q : 0 < 1 - q := h.one_sub_q_pos
  have hpow : (1 - q) ^ n = (Real.sqrt (1 - q) ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt h1q.le]
  have hfac_pos : 0 < TauCeti.qPochhammer (-α) q n * QAnalogue.qFactorial q n := by
    simpa [qAlphaFactorial_def] using qAlphaFactorial_pos h n
  have hrew : TauCeti.qPochhammer (-α) q n * ((1 - q) ^ n * QAnalogue.qFactorial q n) =
      (Real.sqrt (1 - q) ^ n) ^ 2 * (TauCeti.qPochhammer (-α) q n * QAnalogue.qFactorial q n) := by
    rw [hpow]; ring
  rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) n)]
  have hs1 : ((Real.sqrt (1 - q) : ℝ) : ℂ) ^ n ≠ 0 :=
    pow_ne_zero n (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h1q).ne')
  have hs2 : ((Real.sqrt (TauCeti.qPochhammer (-α) q n * QAnalogue.qFactorial q n) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hfac_pos).ne'
  push_cast; field_simp [hs1, hs2]

private lemma ae_dirac_of {a : ℝ} {p : ℝ → Prop} (hpa : p a) :
    ∀ᵐ r ∂(Measure.dirac a), p r := by
  rw [ae_iff]
  refine le_antisymm ?_ zero_le
  calc Measure.dirac a {r | ¬p r} ≤ Measure.dirac a ({a}ᶜ) :=
        measure_mono fun r hr hmem ↦ by
          simp only [Set.mem_singleton_iff] at hmem
          exact hr (hmem ▸ hpa)
    _ = 0 := by simp [Measure.dirac_apply' _ (measurableSet_singleton _).compl]

private lemma ae_norm_le_inv_sqrt_nuMeasure {q α : ℝ} (h : IsValidParam q α) :
    ∀ᵐ z ∂(nuMeasure q α), ‖z‖ ≤ (Real.sqrt (1 - q))⁻¹ := by
  rw [nuMeasure_def, ae_iff, smul_apply, smul_eq_mul, mul_eq_zero,
    or_iff_right ((ENNReal.ofReal_pos.mpr (by positivity)).ne'), ← ae_iff,
    ae_map_iff continuous_polarToComplex.aemeasurable
      (isClosed_le continuous_norm continuous_const).measurableSet,
    radialMeasure_def, Measure.ae_prod_iff_ae_ae
      (isClosed_le continuous_polarToComplex.norm continuous_const).measurableSet,
    Measure.ae_sum_iff]
  intro m
  rw [ae_iff, smul_apply, smul_eq_mul, mul_eq_zero,
    or_iff_right ((ENNReal.ofReal_pos.mpr (radialWeight_pos h m)).ne'), ← ae_iff]
  refine ae_dirac_of (Filter.Eventually.of_forall fun θ ↦ ?_)
  rw [norm_polarToComplex (radialPoint_nonneg m), radialPoint_def]
  have hq_le : (Real.sqrt q) ^ m ≤ 1 := pow_le_one₀ (Real.sqrt_nonneg _)
    (Real.sqrt_le_one.mpr h.q_lt_one.le)
  nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg (1 - q))]

private lemma bddAbove_bargmannKernel_term {q α : ℝ} (h : IsValidParam q α)
    {ρ' : ℝ} (hρ'0 : 0 ≤ ρ') (hρ'1 : ρ' < 1) {ξ : ℝ}
    (hξ : |ξ * Real.sqrt (1 - q) / 2| ≤ 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ,
      (ρ' / Real.sqrt (1 - q)) ^ k / Real.sqrt (qAlphaFactorial q α k) *
        |polyBasis q α k ξ| ≤ M := by
  have hw_disk : ((ρ' / Real.sqrt (1 - q) : ℝ) : ℂ) ∈ diskQ q := by
    rw [mem_diskQ_iff, Complex.normSq_ofReal, ← sq, div_pow,
      Real.sq_sqrt h.one_sub_q_pos.le, mul_div_cancel₀ _ h.one_sub_q_pos.ne']
    nlinarith [sq_nonneg ρ']
  obtain ⟨M, hM⟩ :=
    (hasSum_bargmannKernel h hw_disk hξ).summable.tendsto_atTop_zero.norm.bddAbove_range
  refine ⟨M, le_trans (norm_nonneg _) (hM ⟨0, rfl⟩), fun k ↦ ?_⟩
  have h1 : ‖(((ρ' / Real.sqrt (1 - q) : ℝ) : ℂ) ^ k / (Real.sqrt (qAlphaFactorial q α k) : ℂ)) *
      (polyBasis q α k ξ : ℂ)‖ ≤ M := hM ⟨k, rfl⟩
  rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg hρ'0 (Real.sqrt_nonneg _)),
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_real, Real.norm_eq_abs] at h1
  exact h1

private lemma isFiniteMeasure_nuMeasure {q α : ℝ} (h : IsValidParam q α) :
    IsFiniteMeasure (nuMeasure q α) := by
  constructor
  rw [nuMeasure_def, smul_apply, smul_eq_mul,
    Measure.map_apply continuous_polarToComplex.measurable MeasurableSet.univ,
    Set.preimage_univ, Measure.prod_apply MeasurableSet.univ, radialMeasure_def]
  have hsum0 : Summable fun m : ℕ ↦ radialWeight q α m := by
    simpa using (hasSum_radialMeasure_moment h 0).summable
  have hlt : (∑' m : ℕ, ENNReal.ofReal (radialWeight q α m) *
      ENNReal.ofReal (2 * Real.pi)) < ⊤ := by
    have hts : (∑' m : ℕ, ENNReal.ofReal (radialWeight q α m * (2 * Real.pi))) =
        ENNReal.ofReal (∑' m : ℕ, radialWeight q α m * (2 * Real.pi)) :=
      (ENNReal.ofReal_tsum_of_nonneg
        (fun m ↦ mul_nonneg (radialWeight_pos h m).le (by positivity))
        (hsum0.mul_right (2 * Real.pi))).symm
    have hrew' : (fun m : ℕ ↦ ENNReal.ofReal (radialWeight q α m) *
        ENNReal.ofReal (2 * Real.pi)) =
        fun m : ℕ ↦ ENNReal.ofReal (radialWeight q α m * (2 * Real.pi)) := by
      ext m; rw [ENNReal.ofReal_mul (radialWeight_pos h m).le]
    rw [hrew', hts]
    exact ENNReal.ofReal_lt_top
  have hprod_eq : (∫⁻ r : ℝ, ((volume : Measure ℝ).restrict (Set.Ioc 0 (2 * Real.pi)))
      (Prod.mk r ⁻¹' Set.univ) ∂(Measure.sum fun m : ℕ ↦
        ENNReal.ofReal (radialWeight q α m) • Measure.dirac (radialPoint q m))) =
      ∑' m : ℕ, ENNReal.ofReal (radialWeight q α m) * ENNReal.ofReal (2 * Real.pi) := by
    rw [lintegral_sum_measure]
    refine tsum_congr fun m ↦ ?_
    rw [lintegral_smul_measure, lintegral_dirac]
    simp [Real.volume_Ioc]
  rw [hprod_eq]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt

private lemma integral_one_nuMeasure {q α : ℝ} (h : IsValidParam q α) :
    ∫ _ : ℂ, (1 : ℝ) ∂(nuMeasure q α) = 1 := by
  have hc : (∫ _ : ℂ, (1 : ℂ) ∂(nuMeasure q α)) = 1 := by
    simpa [qAlphaFactorial_zero] using integral_conj_pow_mul_pow_nuMeasure h 0 0
  have hre := congrArg Complex.re hc
  simpa using hre

/-- **Repaired Corollary 1 (Abel-dilated polynomial form, all $\alpha \in (-1, q)$)**:
for $0 \le \rho < 1$ and $\xi \in [-2/\sqrt{1-q}, 2/\sqrt{1-q}]$,
$$\int_{\mathbb{C}} (\bar{z}\sqrt{1-q})^n \, \mathcal{T}(\rho z, \xi) \, \nu_{q,\alpha}(d^2z) =
\rho^n (1 - q)^{n/2} \sqrt{x_n^{q,\alpha}!} \, \varphi_n^{(q)}(\xi).$$ -/
theorem integral_conj_mul_bargmannKernel_dilated_polyBasis {q α : ℝ} (h : IsValidParam q α)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (n : ℕ)
    {ξ : ℝ} (hξ : |ξ * Real.sqrt (1 - q) / 2| ≤ 1) :
    ∫ z : ℂ, (starRingEnd ℂ z * ((Real.sqrt (1 - q) : ℝ) : ℂ)) ^ n *
        bargmannKernel q α ((ρ : ℂ) * z) ξ ∂(nuMeasure q α) =
      ((ρ : ℂ) ^ n) * ((Real.sqrt (1 - q) : ℝ) : ℂ) ^ n *
        ((Real.sqrt (qAlphaFactorial q α n) : ℝ) : ℂ) * (polyBasis q α n ξ : ℂ) := by
  have : IsFiniteMeasure (nuMeasure q α) := isFiniteMeasure_nuMeasure h
  have hs_pos : 0 < Real.sqrt (1 - q) := Real.sqrt_pos.mpr h.one_sub_q_pos
  let ρ' : ℝ := (ρ + 1) / 2
  have hρ'_pos : 0 < ρ' := by dsimp only [ρ']; linarith
  have hρ'_lt : ρ' < 1 := by dsimp only [ρ']; linarith
  obtain ⟨M, hM_nonneg, hM⟩ := bddAbove_bargmannKernel_term h hρ'_pos.le hρ'_lt hξ
  let F : ℕ → ℂ → ℂ := fun k z ↦
    (starRingEnd ℂ z * ((Real.sqrt (1 - q) : ℝ) : ℂ)) ^ n *
      ((((ρ : ℂ) * z) ^ k / (Real.sqrt (qAlphaFactorial q α k) : ℂ)) *
        (polyBasis q α k ξ : ℂ))
  have hF_int : ∀ k : ℕ, Integrable (F k) (nuMeasure q α) := by
    intro k
    have hrew : F k = fun z : ℂ ↦
        (((Real.sqrt (1 - q) : ℝ) : ℂ) ^ n * (ρ : ℂ) ^ k * (polyBasis q α k ξ : ℂ) /
          (Real.sqrt (qAlphaFactorial q α k) : ℂ)) * (starRingEnd ℂ z ^ n * z ^ k) := by
      ext z; dsimp only [F]; rw [mul_pow, mul_pow]; ring
    rw [hrew]
    refine Integrable.const_mul ?_ _
    have hmeas : Measurable fun z : ℂ ↦ starRingEnd ℂ z ^ n * z ^ k :=
      (Complex.continuous_conj.measurable.pow_const n).mul (measurable_id.pow_const k)
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    have hbound : ∀ᵐ z ∂(nuMeasure q α),
        ‖starRingEnd ℂ z ^ n * z ^ k‖ₑ ≤
          ENNReal.ofReal ((Real.sqrt (1 - q))⁻¹ ^ (n + k)) := by
      filter_upwards [ae_norm_le_inv_sqrt_nuMeasure h] with z hz
      rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity),
        norm_mul, norm_pow, norm_pow, Complex.norm_conj, ← pow_add]
      exact pow_le_pow_left₀ (norm_nonneg z) hz (n + k)
    have hfin : (∫⁻ _ : ℂ, ENNReal.ofReal ((Real.sqrt (1 - q))⁻¹ ^ (n + k))
        ∂(nuMeasure q α)) < ⊤ := by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
    exact lt_of_le_of_lt (lintegral_mono_ae hbound) hfin
  have hF_sum : Summable fun k : ℕ ↦ ∫ z : ℂ, ‖F k z‖ ∂(nuMeasure q α) := by
    have hratio_lt : ρ / ρ' < 1 := (div_lt_one hρ'_pos).mpr (by dsimp only [ρ']; linarith)
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) ((summable_geometric_of_lt_one (by positivity) hratio_lt).mul_left M)
    have hae : ∀ᵐ z ∂(nuMeasure q α), ‖F k z‖ ≤ M * (ρ / ρ') ^ k := by
      filter_upwards [ae_norm_le_inv_sqrt_nuMeasure h] with z hz
      dsimp only [F]
      rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, norm_mul, norm_mul,
        Complex.norm_conj, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hs_pos.le, Real.norm_of_nonneg hρ0,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_real, Real.norm_eq_abs]
      have hz_pow : (‖z‖ * Real.sqrt (1 - q)) ^ n ≤ 1 := by
        refine pow_le_one₀ (by positivity) ?_
        calc ‖z‖ * Real.sqrt (1 - q) ≤ (Real.sqrt (1 - q))⁻¹ * Real.sqrt (1 - q) :=
              mul_le_mul_of_nonneg_right hz hs_pos.le
          _ = 1 := inv_mul_cancel₀ hs_pos.ne'
      have hzk_pow : (ρ * ‖z‖) ^ k ≤ (ρ * (Real.sqrt (1 - q))⁻¹) ^ k :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hz hρ0) k
      have hsplit : (ρ * (Real.sqrt (1 - q))⁻¹) ^ k / Real.sqrt (qAlphaFactorial q α k) *
          |polyBasis q α k ξ| =
          ((ρ' / Real.sqrt (1 - q)) ^ k / Real.sqrt (qAlphaFactorial q α k) *
            |polyBasis q α k ξ|) * (ρ / ρ') ^ k := by
        have h1 : (ρ' / Real.sqrt (1 - q)) ^ k * (ρ / ρ') ^ k =
            (ρ * (Real.sqrt (1 - q))⁻¹) ^ k := by
          rw [← mul_pow]
          congr 1
          field_simp [hρ'_pos.ne', hs_pos.ne']
        calc (ρ * (Real.sqrt (1 - q))⁻¹) ^ k / Real.sqrt (qAlphaFactorial q α k) *
              |polyBasis q α k ξ|
            = ((ρ' / Real.sqrt (1 - q)) ^ k * (ρ / ρ') ^ k) /
                Real.sqrt (qAlphaFactorial q α k) * |polyBasis q α k ξ| := by rw [h1]
          _ = ((ρ' / Real.sqrt (1 - q)) ^ k / Real.sqrt (qAlphaFactorial q α k) *
                |polyBasis q α k ξ|) * (ρ / ρ') ^ k := by ring
      calc (‖z‖ * Real.sqrt (1 - q)) ^ n *
            ((ρ * ‖z‖) ^ k / Real.sqrt (qAlphaFactorial q α k) * |polyBasis q α k ξ|)
          ≤ 1 * ((ρ * (Real.sqrt (1 - q))⁻¹) ^ k / Real.sqrt (qAlphaFactorial q α k) *
              |polyBasis q α k ξ|) := by gcongr
        _ = ((ρ' / Real.sqrt (1 - q)) ^ k / Real.sqrt (qAlphaFactorial q α k) *
              |polyBasis q α k ξ|) * (ρ / ρ') ^ k := by rw [one_mul, hsplit]
        _ ≤ M * (ρ / ρ') ^ k := mul_le_mul_of_nonneg_right (hM k) (pow_nonneg (by positivity) k)
    have hconst_int : Integrable (fun _ : ℂ ↦ M * (ρ / ρ') ^ k) (nuMeasure q α) :=
      (integrable_const _).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
    calc ∫ z : ℂ, ‖F k z‖ ∂(nuMeasure q α)
        ≤ ∫ _ : ℂ, M * (ρ / ρ') ^ k ∂(nuMeasure q α) :=
          integral_mono_ae (hF_int k).norm hconst_int hae
      _ = M * (ρ / ρ') ^ k := by
          have huniv : (nuMeasure q α).real Set.univ = 1 := by
            simpa using integral_one_nuMeasure h
          rw [integral_const, smul_eq_mul, huniv, one_mul]
  have hae_sum : (fun z : ℂ ↦ (starRingEnd ℂ z * ((Real.sqrt (1 - q) : ℝ) : ℂ)) ^ n *
      bargmannKernel q α ((ρ : ℂ) * z) ξ) =ᵐ[nuMeasure q α]
      fun z : ℂ ↦ ∑' k : ℕ, F k z := by
    filter_upwards [ae_norm_le_inv_sqrt_nuMeasure h] with z hz
    have hρz_disk : (ρ : ℂ) * z ∈ diskQ q := by
      rw [mem_diskQ_iff, Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hρ0, mul_pow]
      have hz_sq : (1 - q) * ‖z‖ ^ 2 ≤ 1 := by
        have h1 : ‖z‖ ^ 2 ≤ (Real.sqrt (1 - q))⁻¹ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg z) hz 2
        rw [inv_pow, Real.sq_sqrt h.one_sub_q_pos.le] at h1
        have := mul_le_mul_of_nonneg_left h1 h.one_sub_q_pos.le
        rwa [mul_inv_cancel₀ h.one_sub_q_pos.ne'] at this
      have hρ_sq : ρ ^ 2 < 1 := by nlinarith
      nlinarith [sq_nonneg ρ, sq_nonneg ‖z‖]
    exact ((hasSum_bargmannKernel h hρz_disk hξ).mul_left
      ((starRingEnd ℂ z * ((Real.sqrt (1 - q) : ℝ) : ℂ)) ^ n)).tsum_eq.symm
  rw [integral_congr_ae hae_sum,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum, tsum_eq_single n]
  · dsimp only [F]
    have hrew : (fun z : ℂ ↦ (starRingEnd ℂ z * ((Real.sqrt (1 - q) : ℝ) : ℂ)) ^ n *
        ((((ρ : ℂ) * z) ^ n / (Real.sqrt (qAlphaFactorial q α n) : ℂ)) *
          (polyBasis q α n ξ : ℂ))) =
        fun z : ℂ ↦ (((Real.sqrt (1 - q) : ℝ) : ℂ) ^ n * (ρ : ℂ) ^ n *
          (polyBasis q α n ξ : ℂ) / (Real.sqrt (qAlphaFactorial q α n) : ℂ)) *
          (starRingEnd ℂ z ^ n * z ^ n) := by
      ext z; rw [mul_pow, mul_pow]; ring
    rw [hrew, integral_const_mul, integral_conj_pow_mul_pow_nuMeasure h n n,
      ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' rfl))]
    have hfac_pos : 0 < qAlphaFactorial q α n := qAlphaFactorial_pos h n
    have hsqrt_ne : ((Real.sqrt (qAlphaFactorial q α n) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hfac_pos).ne'
    have hsq : (qAlphaFactorial q α n : ℂ) =
        ((Real.sqrt (qAlphaFactorial q α n) : ℝ) : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hfac_pos.le]
    rw [hsq]
    field_simp [hsqrt_ne]
  · intro k hkn
    dsimp only [F]
    have hrew : (fun z : ℂ ↦ (starRingEnd ℂ z * ((Real.sqrt (1 - q) : ℝ) : ℂ)) ^ n *
        ((((ρ : ℂ) * z) ^ k / (Real.sqrt (qAlphaFactorial q α k) : ℂ)) *
          (polyBasis q α k ξ : ℂ))) =
        fun z : ℂ ↦ (((Real.sqrt (1 - q) : ℝ) : ℂ) ^ n * (ρ : ℂ) ^ k *
          (polyBasis q α k ξ : ℂ) / (Real.sqrt (qAlphaFactorial q α k) : ℂ)) *
          (starRingEnd ℂ z ^ n * z ^ k) := by
      ext z; rw [mul_pow, mul_pow]; ring
    rw [hrew, integral_const_mul, integral_conj_pow_mul_pow_nuMeasure h n k,
      ite_eq_right_iff.mpr fun h' ↦ False.elim (hkn h'.symm), mul_zero]

/-- **Repaired Corollary 1 (Abel-dilated Al--Salam--Chihara form, Eq. (378))**:
for $\alpha \ne 0$, $0 \le \rho < 1$, and $\xi \in [-2/\sqrt{1-q}, 2/\sqrt{1-q}]$,
$$\int_{\mathbb{C}} (\bar{z}\sqrt{1-q})^n \, \mathcal{T}(\rho z, \xi) \, \nu_{q,\alpha}(d^2z) =
\rho^n Q_n\left(\frac{\xi\sqrt{1-q}}{2}; \sqrt{\alpha}, -\sqrt{\alpha} \;\middle|\; q\right).$$ -/
theorem integral_conj_mul_bargmannKernel_dilated_nuMeasure {q α : ℝ} (h : IsValidParam q α)
    (hα : α ≠ 0) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (n : ℕ)
    {ξ : ℝ} (hξ : |ξ * Real.sqrt (1 - q) / 2| ≤ 1) :
    ∫ z : ℂ, (starRingEnd ℂ z * ((Real.sqrt (1 - q) : ℝ) : ℂ)) ^ n *
        bargmannKernel q α ((ρ : ℂ) * z) ξ ∂(nuMeasure q α) =
      ((ρ : ℂ) ^ n) * alSalamChihara n (ξ * Real.sqrt (1 - q) / 2)
        ((α : ℂ) ^ (1 / 2 : ℂ)) (-((α : ℂ) ^ (1 / 2 : ℂ))) q := by
  rw [integral_conj_mul_bargmannKernel_dilated_polyBasis h hρ0 hρ1 n hξ,
    ← polyBasis_mul_sqrt_eq_alSalamChihara h hα n hξ]
  ring

/-- **Repaired Corollary 1 (Radial limit $\rho \to 1^-$)**:
as $\rho \to 1^-$, the Abel-dilated integral over $\nu_{q,\alpha}$ converges to
$Q_n(\frac{\xi\sqrt{1-q}}{2}; \sqrt{\alpha}, -\sqrt{\alpha} \mid q)$. -/
theorem tendsto_integral_conj_mul_bargmannKernel_dilated_nuMeasure {q α : ℝ}
    (h : IsValidParam q α) (hα : α ≠ 0) (n : ℕ)
    {ξ : ℝ} (hξ : |ξ * Real.sqrt (1 - q) / 2| ≤ 1) :
    Tendsto
      (fun ρ : ℝ ↦ ∫ z : ℂ, (starRingEnd ℂ z * ((Real.sqrt (1 - q) : ℝ) : ℂ)) ^ n *
        bargmannKernel q α ((ρ : ℂ) * z) ξ ∂(nuMeasure q α))
      (𝓝[<] 1)
      (𝓝 (alSalamChihara n (ξ * Real.sqrt (1 - q) / 2)
        ((α : ℂ) ^ (1 / 2 : ℂ)) (-((α : ℂ) ^ (1 / 2 : ℂ))) q)) := by
  have hev : (fun ρ : ℝ ↦ ∫ z : ℂ, (starRingEnd ℂ z * ((Real.sqrt (1 - q) : ℝ) : ℂ)) ^ n *
      bargmannKernel q α ((ρ : ℂ) * z) ξ ∂(nuMeasure q α)) =ᶠ[𝓝[<] 1]
      fun ρ : ℝ ↦ ((ρ : ℂ) ^ n) * alSalamChihara n (ξ * Real.sqrt (1 - q) / 2)
        ((α : ℂ) ^ (1 / 2 : ℂ)) (-((α : ℂ) ^ (1 / 2 : ℂ))) q := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ
    exact integral_conj_mul_bargmannKernel_dilated_nuMeasure h hα hρ.1.le hρ.2 n hξ
  rw [tendsto_congr' hev]
  have hlim : Tendsto (fun ρ : ℝ ↦ ((ρ : ℂ) ^ n) * alSalamChihara n (ξ * Real.sqrt (1 - q) / 2)
      ((α : ℂ) ^ (1 / 2 : ℂ)) (-((α : ℂ) ^ (1 / 2 : ℂ))) q) (𝓝[<] 1)
      (𝓝 (((1 : ℝ) : ℂ) ^ n * alSalamChihara n (ξ * Real.sqrt (1 - q) / 2)
        ((α : ℂ) ^ (1 / 2 : ℂ)) (-((α : ℂ) ^ (1 / 2 : ℂ))) q)) :=
    ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).pow n |>.mul_const _
  simpa using hlim

private lemma integral_conj_pow_mul_pow_diskQ_nuMeasure {q α : ℝ} (h : IsValidParam q α)
    (n k : ℕ) :
    ∫ z : ℂ in diskQ q, starRingEnd ℂ z ^ n * z ^ k ∂(nuMeasure q α) =
      if n = k then
        ((qAlphaFactorial q α n -
          TauCeti.qPochhammerInf (-α) q * TauCeti.qPochhammerInf q q * (1 - q)⁻¹ ^ n : ℝ) : ℂ)
      else 0 := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hdisk_meas : MeasurableSet (diskQ q) :=
    (isOpen_lt (continuous_const.mul Complex.continuous_normSq) continuous_const).measurableSet
  set μ_ang : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 (2 * Real.pi))
  have hmeas : Measurable fun z : ℂ ↦ (diskQ q).indicator
      (fun w : ℂ ↦ starRingEnd ℂ w ^ n * w ^ k) z :=
    ((Complex.continuous_conj.measurable.pow_const n).mul
      (measurable_id.pow_const k)).indicator hdisk_meas
  rw [← integral_indicator hdisk_meas]
  have hang_eq : ∀ m : ℕ,
      (∫ θ : ℝ, (diskQ q).indicator (fun w : ℂ ↦ starRingEnd ℂ w ^ n * w ^ k)
        (polarToComplex (radialPoint q m, θ)) ∂μ_ang) =
        if 1 ≤ m ∧ n = k then (2 * Real.pi : ℂ) * ((radialPoint q m ^ (2 * n) : ℝ) : ℂ) else 0 := by
    intro m
    by_cases hm : 1 ≤ m
    · have hind : (fun θ : ℝ ↦ (diskQ q).indicator (fun w : ℂ ↦ starRingEnd ℂ w ^ n * w ^ k)
          (polarToComplex (radialPoint q m, θ))) =
          fun θ : ℝ ↦ starRingEnd ℂ (polarToComplex (radialPoint q m, θ)) ^ n *
            polarToComplex (radialPoint q m, θ) ^ k := by
        ext θ
        exact Set.indicator_of_mem (radialPoint_polarToComplex_mem_diskQ h.q_pos h.q_lt_one hm θ) _
      rw [hind]
      have heq : (fun θ : ℝ ↦ starRingEnd ℂ (polarToComplex (radialPoint q m, θ)) ^ n *
          polarToComplex (radialPoint q m, θ) ^ k) =
          fun θ : ℝ ↦ ((radialPoint q m ^ (n + k) : ℝ) : ℂ) *
            Complex.exp (((k : ℂ) - (n : ℂ)) * (θ : ℂ) * Complex.I) := by
        ext θ
        rw [polarToComplex_def, map_mul, mul_pow, mul_pow, Complex.conj_ofReal, ← Complex.exp_conj,
          map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_nat_mul,
          ← Complex.exp_nat_mul]
        push_cast
        rw [pow_add, mul_mul_mul_comm, ← Complex.exp_add]
        have hexp : (n : ℂ) * ((θ : ℂ) * -Complex.I) + (k : ℂ) * ((θ : ℂ) * Complex.I) =
            ((k : ℂ) - (n : ℂ)) * (θ : ℂ) * Complex.I := by ring
        rw [hexp]
      rw [heq, integral_const_mul, ← intervalIntegral.integral_of_le hpi.le,
        integral_exp_int_sub_mul_I k n]
      by_cases hnk : n = k
      · subst hnk
        simp only [hm, and_self, ↓reduceIte, two_mul, Complex.ofReal_pow]
        ring
      · have hkn : k ≠ n := Ne.symm hnk
        simp [hm, hnk, hkn]
    · have hm0 : m = 0 := by omega
      subst hm0
      have hind : (fun θ : ℝ ↦ (diskQ q).indicator (fun w : ℂ ↦ starRingEnd ℂ w ^ n * w ^ k)
          (polarToComplex (radialPoint q 0, θ))) = fun _ : ℝ ↦ 0 := by
        ext θ
        refine Set.indicator_of_notMem ?_ _
        rw [mem_diskQ_iff, normSq_polarToComplex, radialPoint_sq h.q_pos h.q_lt_one 0,
          pow_zero, mul_one, mul_inv_cancel₀ h.one_sub_q_pos.ne']
        exact lt_irrefl 1
      simp [hind, hm]
  have hang_int : ∀ m : ℕ, Integrable (fun θ : ℝ ↦ (diskQ q).indicator
      (fun w : ℂ ↦ starRingEnd ℂ w ^ n * w ^ k) (polarToComplex (radialPoint q m, θ))) μ_ang := by
    intro m
    have hpol_m : Continuous fun θ : ℝ ↦ polarToComplex (radialPoint q m, θ) :=
      continuous_polarToComplex.comp (continuous_const.prodMk continuous_id)
    have hcont_m : Continuous fun θ : ℝ ↦
        starRingEnd ℂ (polarToComplex (radialPoint q m, θ)) ^ n *
          polarToComplex (radialPoint q m, θ) ^ k :=
      ((Complex.continuous_conj.comp hpol_m).pow n).mul (hpol_m.pow k)
    refine (hcont_m.integrableOn_Ioc.indicator (hpol_m.measurable hdisk_meas)).congr
      (Filter.Eventually.of_forall fun θ ↦ (Set.indicator_comp_right
        (g := fun w : ℂ ↦ starRingEnd ℂ w ^ n * w ^ k)
        (s := diskQ q) (fun θ : ℝ ↦ polarToComplex (radialPoint q m, θ))).symm)
  have hang_sum : Summable fun m : ℕ ↦ radialWeight q α m *
      ∫ θ : ℝ, ‖(diskQ q).indicator (fun w : ℂ ↦ starRingEnd ℂ w ^ n * w ^ k)
        (polarToComplex (radialPoint q m, θ))‖ ∂μ_ang := by
    have h0 := (hasSum_radialMeasure_moment h 0).summable
    have hnk := (hasSum_radialMeasure_moment h (n + k)).summable
    refine Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (radialWeight_pos h _).le (integral_nonneg fun _ ↦ norm_nonneg _))
      (fun m ↦ ?_) ((h0.add hnk).mul_left (2 * Real.pi))
    have hle_ang : (∫ θ : ℝ, ‖(diskQ q).indicator (fun w : ℂ ↦ starRingEnd ℂ w ^ n * w ^ k)
        (polarToComplex (radialPoint q m, θ))‖ ∂μ_ang) ≤
        (2 * Real.pi) * radialPoint q m ^ (n + k) := by
      have hpt : ∀ θ : ℝ, ‖(diskQ q).indicator (fun w : ℂ ↦ starRingEnd ℂ w ^ n * w ^ k)
          (polarToComplex (radialPoint q m, θ))‖ ≤ radialPoint q m ^ (n + k) := by
        intro θ
        by_cases hmem : polarToComplex (radialPoint q m, θ) ∈ diskQ q
        · rw [Set.indicator_of_mem hmem, norm_mul, norm_pow, norm_pow, Complex.norm_conj,
            norm_polarToComplex (radialPoint_nonneg m), ← pow_add]
        · rw [Set.indicator_of_notMem hmem, norm_zero]
          exact pow_nonneg (radialPoint_nonneg m) (n + k)
      have hci : Integrable (fun _ : ℝ ↦ radialPoint q m ^ (n + k)) μ_ang :=
        integrableOn_const (hs := by simp [Real.volume_Ioc, ENNReal.mul_eq_top])
      calc ∫ θ : ℝ, ‖(diskQ q).indicator (fun w : ℂ ↦ starRingEnd ℂ w ^ n * w ^ k)
              (polarToComplex (radialPoint q m, θ))‖ ∂μ_ang
          ≤ ∫ _ : ℝ, radialPoint q m ^ (n + k) ∂μ_ang := integral_mono (hang_int m).norm hci hpt
        _ = (2 * Real.pi) * radialPoint q m ^ (n + k) := by
            rw [integral_const]; dsimp only [μ_ang]
            rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal hpi.le, smul_eq_mul]
    have hpow : radialPoint q m ^ (n + k) ≤ 1 + radialPoint q m ^ (2 * (n + k)) := by
      have hsq : 0 ≤ (radialPoint q m ^ (n + k) - 1) ^ 2 := sq_nonneg _
      have hp : radialPoint q m ^ n * radialPoint q m ^ k = radialPoint q m ^ (n + k) :=
        (pow_add _ n k).symm
      have h2 : radialPoint q m ^ (2 * (n + k)) = (radialPoint q m ^ (n + k)) ^ 2 := by
        rw [mul_comm, pow_mul]
      nlinarith
    calc radialWeight q α m * ∫ θ : ℝ, ‖(diskQ q).indicator
            (fun w : ℂ ↦ starRingEnd ℂ w ^ n * w ^ k)
            (polarToComplex (radialPoint q m, θ))‖ ∂μ_ang
        ≤ radialWeight q α m * ((2 * Real.pi) * radialPoint q m ^ (n + k)) :=
          mul_le_mul_of_nonneg_left hle_ang (radialWeight_pos h m).le
      _ ≤ radialWeight q α m * ((2 * Real.pi) * (1 + radialPoint q m ^ (2 * (n + k)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity))
            (radialWeight_pos h m).le
      _ = 2 * Real.pi * (radialWeight q α m * radialPoint q m ^ (2 * 0) +
            radialWeight q α m * radialPoint q m ^ (2 * (n + k))) := by simp; ring
  rw [integral_nuMeasure_of_measurable h hmeas hang_int hang_sum]
  simp only [μ_ang] at hang_eq; simp only [hang_eq]
  by_cases hnk : n = k
  · subst hnk
    simp only [and_true, ↓reduceIte]
    have hs := (hasSum_radialMeasure_moment h n).tsum_eq
    rw [(hasSum_radialMeasure_moment h n).summable.tsum_eq_zero_add] at hs
    have h0_term : radialWeight q α 0 * radialPoint q 0 ^ (2 * n) =
        TauCeti.qPochhammerInf (-α) q * TauCeti.qPochhammerInf q q * (1 - q)⁻¹ ^ n := by
      simp only [radialWeight_def, pow_mul, radialPoint_sq h.q_pos h.q_lt_one 0, pow_zero,
        TauCeti.qPochhammer_zero, div_one, rogersSzego_zero, mul_one]
    have htail_r : (∑' m : ℕ, radialWeight q α (m + 1) * radialPoint q (m + 1) ^ (2 * n)) =
        qAlphaFactorial q α n -
          TauCeti.qPochhammerInf (-α) q * TauCeti.qPochhammerInf q q * (1 - q)⁻¹ ^ n := by linarith
    have hts_c : (∑' m : ℕ, (radialWeight q α m : ℂ) *
        (if 1 ≤ m then (2 * Real.pi : ℂ) * ((radialPoint q m ^ (2 * n) : ℝ) : ℂ) else 0)) =
        (2 * Real.pi : ℂ) *
          (((∑' m : ℕ, radialWeight q α (m + 1) * radialPoint q (m + 1) ^ (2 * n)) : ℝ) : ℂ) := by
      have hsumm : Summable fun m : ℕ ↦ (radialWeight q α m : ℂ) *
          (if 1 ≤ m then (2 * Real.pi : ℂ) * ((radialPoint q m ^ (2 * n) : ℝ) : ℂ) else 0) := by
        refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
          ((hasSum_radialMeasure_moment h n).summable.mul_left (2 * Real.pi)))
        by_cases hm : 1 ≤ m
        · simp only [hm, ↓reduceIte, norm_mul, Complex.norm_real, Complex.norm_ofNat,
            Real.norm_of_nonneg (radialWeight_pos h m).le, Real.norm_of_nonneg Real.pi_pos.le,
            Real.norm_of_nonneg (pow_nonneg (radialPoint_nonneg (q := q) m) (2 * n))]
          linarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
            (radialWeight_pos h m).le) (pow_nonneg (radialPoint_nonneg (q := q) m) (2 * n))]
        · simp [hm, mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
            (mul_nonneg (radialWeight_pos h m).le
              (pow_nonneg (radialPoint_nonneg (q := q) m) (2 * n)))]
      rw [hsumm.tsum_eq_zero_add]
      have h0_ite : ¬(1 : ℕ) ≤ 0 := by decide
      simp only [h0_ite, ↓reduceIte, mul_zero, zero_add, Nat.le_add_left,
        Complex.ofReal_tsum, Complex.ofReal_mul]
      rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_; ring
    rw [hts_c, htail_r, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    field_simp [hpi_ne]
  · simp [hnk]

/-- **Exact integral over $\mathbb{C}_q$ for Corollary 1 (Eq. (378) deficit)**:
for $\alpha \ne 0$ and $\xi \in [-2/\sqrt{1-q}, 2/\sqrt{1-q}]$, integrating over the open disk
$\mathbb{C}_q$ excludes the $m = 0$ boundary circle $|z| = (1-q)^{-1/2}$ of $\nu_{q,\alpha}$,
yielding
$$\int_{\mathbb{C}_q} (\bar{z}\sqrt{1-q})^n \, \mathcal{T}(z, \xi) \, \nu_{q,\alpha}(d^2z) =
\bigl(1 - (-\alpha q^n; q)_\infty (q^{n+1}; q)_\infty\bigr)
Q_n\left(\frac{\xi\sqrt{1-q}}{2}; \sqrt{\alpha}, -\sqrt{\alpha} \;\middle|\; q\right).$$ -/
theorem integral_conj_mul_bargmannKernel_diskQ_nuMeasure {q α : ℝ} (h : IsValidParam q α)
    (hα : α ≠ 0) (n : ℕ) {ξ : ℝ} (hξ : |ξ * Real.sqrt (1 - q) / 2| ≤ 1) :
    ∫ z : ℂ in diskQ q, (starRingEnd ℂ z * ((Real.sqrt (1 - q) : ℝ) : ℂ)) ^ n *
        bargmannKernel q α z ξ ∂(nuMeasure q α) =
      ((1 - TauCeti.qPochhammerInf (-α * q ^ n) q * TauCeti.qPochhammerInf (q ^ (n + 1)) q : ℝ) :
        ℂ) *
        alSalamChihara n (ξ * Real.sqrt (1 - q) / 2)
          ((α : ℂ) ^ (1 / 2 : ℂ)) (-((α : ℂ) ^ (1 / 2 : ℂ))) q := by
  have : IsFiniteMeasure (nuMeasure q α) := isFiniteMeasure_nuMeasure h
  have hs_pos : 0 < Real.sqrt (1 - q) := Real.sqrt_pos.mpr h.one_sub_q_pos
  have hdisk_meas : MeasurableSet (diskQ q) :=
    (isOpen_lt (continuous_const.mul Complex.continuous_normSq) continuous_const).measurableSet
  have hae_disk : ∀ᵐ z ∂((nuMeasure q α).restrict (diskQ q)),
      ‖z‖ ≤ Real.sqrt q * (Real.sqrt (1 - q))⁻¹ := by
    let P : ℂ → Prop := fun b ↦ ‖b‖ ≤ Real.sqrt q * (Real.sqrt (1 - q))⁻¹ ∨ b ∉ diskQ q
    have hP_meas : MeasurableSet {b | P b} :=
      (isClosed_le continuous_norm continuous_const).measurableSet.union hdisk_meas.compl
    have hP_pre : MeasurableSet {x : ℝ × ℝ | P (polarToComplex x)} :=
      hP_meas.preimage continuous_polarToComplex.measurable
    rw [ae_restrict_iff' hdisk_meas]
    have hset : ∀ a : ℂ, (a ∈ diskQ q → ‖a‖ ≤ Real.sqrt q * (Real.sqrt (1 - q))⁻¹) ↔ P a :=
      fun a ↦ by dsimp only [P]; simp [imp_iff_or_not]
    simp_rw [hset]
    rw [nuMeasure_def, ae_iff, smul_apply, smul_eq_mul, mul_eq_zero,
      or_iff_right ((ENNReal.ofReal_pos.mpr (by positivity)).ne'), ← ae_iff,
      ae_map_iff continuous_polarToComplex.aemeasurable hP_meas,
      radialMeasure_def, Measure.ae_prod_iff_ae_ae hP_pre, Measure.ae_sum_iff]
    intro m
    rw [ae_iff, smul_apply, smul_eq_mul, mul_eq_zero,
      or_iff_right ((ENNReal.ofReal_pos.mpr (radialWeight_pos h m)).ne'), ← ae_iff]
    refine ae_dirac_of (Filter.Eventually.of_forall fun θ ↦ ?_)
    dsimp only [P]
    by_cases hmem : polarToComplex (radialPoint q m, θ) ∈ diskQ q
    · left; cases m with
      | zero =>
        exfalso
        rw [mem_diskQ_iff, normSq_polarToComplex, radialPoint_sq h.q_pos h.q_lt_one 0,
          pow_zero, mul_one, mul_inv_cancel₀ h.one_sub_q_pos.ne'] at hmem
        exact lt_irrefl 1 hmem
      | succ m' =>
        rw [norm_polarToComplex (radialPoint_nonneg _), radialPoint_def, pow_succ', mul_comm,
          mul_right_comm]
        have hq_le : (Real.sqrt q) ^ m' ≤ 1 := pow_le_one₀ (Real.sqrt_nonneg _)
          (Real.sqrt_le_one.mpr h.q_lt_one.le)
        nlinarith [mul_nonneg (Real.sqrt_nonneg q) (inv_nonneg.mpr hs_pos.le)]
    · exact Or.inr hmem
  let ρ : ℝ := Real.sqrt q
  have hρ1 : ρ < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using h.q_lt_one)
  let ρ' : ℝ := (ρ + 1) / 2
  have hρ'_pos : 0 < ρ' := by
    dsimp only [ρ', ρ]
    exact div_pos (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one) zero_lt_two
  have hρ'_lt : ρ' < 1 := by dsimp only [ρ']; linarith
  obtain ⟨M, hM_nonneg, hM⟩ := bddAbove_bargmannKernel_term h hρ'_pos.le hρ'_lt hξ
  let F : ℕ → ℂ → ℂ := fun k z ↦
    (starRingEnd ℂ z * ((Real.sqrt (1 - q) : ℝ) : ℂ)) ^ n *
      ((z ^ k / (Real.sqrt (qAlphaFactorial q α k) : ℂ)) * (polyBasis q α k ξ : ℂ))
  have hF_int : ∀ k : ℕ, Integrable (F k) ((nuMeasure q α).restrict (diskQ q)) := by
    intro k
    have hrew : F k = fun z : ℂ ↦
        (((Real.sqrt (1 - q) : ℝ) : ℂ) ^ n * (polyBasis q α k ξ : ℂ) /
          (Real.sqrt (qAlphaFactorial q α k) : ℂ)) * (starRingEnd ℂ z ^ n * z ^ k) := by
      ext z; dsimp only [F]; rw [mul_pow]; ring
    rw [hrew]
    refine Integrable.const_mul ?_ _
    have hmeas : Measurable fun z : ℂ ↦ starRingEnd ℂ z ^ n * z ^ k :=
      (Complex.continuous_conj.measurable.pow_const n).mul (measurable_id.pow_const k)
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    have hbound : ∀ᵐ z ∂((nuMeasure q α).restrict (diskQ q)),
        ‖starRingEnd ℂ z ^ n * z ^ k‖ₑ ≤
          ENNReal.ofReal ((Real.sqrt (1 - q))⁻¹ ^ (n + k)) := by
      filter_upwards [ae_restrict_of_ae (ae_norm_le_inv_sqrt_nuMeasure h)] with z hz
      rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity),
        norm_mul, norm_pow, norm_pow, Complex.norm_conj, ← pow_add]
      exact pow_le_pow_left₀ (norm_nonneg z) hz (n + k)
    have hfin : (∫⁻ _ : ℂ, ENNReal.ofReal ((Real.sqrt (1 - q))⁻¹ ^ (n + k))
        ∂((nuMeasure q α).restrict (diskQ q))) < ⊤ := by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
    exact lt_of_le_of_lt (lintegral_mono_ae hbound) hfin
  have hF_sum : Summable fun k : ℕ ↦ ∫ z : ℂ in diskQ q, ‖F k z‖ ∂(nuMeasure q α) := by
    have hratio_lt : ρ / ρ' < 1 := (div_lt_one hρ'_pos).mpr (by dsimp only [ρ']; linarith)
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) ((summable_geometric_of_lt_one (by positivity) hratio_lt).mul_left M)
    have hae : ∀ᵐ z ∂((nuMeasure q α).restrict (diskQ q)), ‖F k z‖ ≤ M * (ρ / ρ') ^ k := by
      filter_upwards [hae_disk] with z hz
      dsimp only [F]
      rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, norm_mul,
        Complex.norm_conj, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hs_pos.le, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Complex.norm_real, Real.norm_eq_abs]
      have hz_pow : (‖z‖ * Real.sqrt (1 - q)) ^ n ≤ 1 := by
        refine pow_le_one₀ (by positivity) ?_
        calc ‖z‖ * Real.sqrt (1 - q) ≤
              (ρ * (Real.sqrt (1 - q))⁻¹) * Real.sqrt (1 - q) :=
              mul_le_mul_of_nonneg_right hz hs_pos.le
          _ = ρ * ((Real.sqrt (1 - q))⁻¹ * Real.sqrt (1 - q)) := by ring
          _ = ρ := by rw [inv_mul_cancel₀ hs_pos.ne', mul_one]
          _ ≤ 1 := hρ1.le
      have hzk_pow : ‖z‖ ^ k ≤ (ρ * (Real.sqrt (1 - q))⁻¹) ^ k :=
        pow_le_pow_left₀ (norm_nonneg z) hz k
      have hsplit : (ρ * (Real.sqrt (1 - q))⁻¹) ^ k / Real.sqrt (qAlphaFactorial q α k) *
          |polyBasis q α k ξ| =
          ((ρ' / Real.sqrt (1 - q)) ^ k / Real.sqrt (qAlphaFactorial q α k) *
            |polyBasis q α k ξ|) * (ρ / ρ') ^ k := by
        have h1 : (ρ' / Real.sqrt (1 - q)) ^ k * (ρ / ρ') ^ k =
            (ρ * (Real.sqrt (1 - q))⁻¹) ^ k := by
          rw [← mul_pow]; congr 1; field_simp [hρ'_pos.ne', hs_pos.ne']
        calc (ρ * (Real.sqrt (1 - q))⁻¹) ^ k / Real.sqrt (qAlphaFactorial q α k) *
              |polyBasis q α k ξ|
            = ((ρ' / Real.sqrt (1 - q)) ^ k * (ρ / ρ') ^ k) /
                Real.sqrt (qAlphaFactorial q α k) * |polyBasis q α k ξ| := by rw [h1]
          _ = ((ρ' / Real.sqrt (1 - q)) ^ k / Real.sqrt (qAlphaFactorial q α k) *
                |polyBasis q α k ξ|) * (ρ / ρ') ^ k := by ring
      calc (‖z‖ * Real.sqrt (1 - q)) ^ n *
            (‖z‖ ^ k / Real.sqrt (qAlphaFactorial q α k) * |polyBasis q α k ξ|)
          ≤ 1 * ((ρ * (Real.sqrt (1 - q))⁻¹) ^ k / Real.sqrt (qAlphaFactorial q α k) *
              |polyBasis q α k ξ|) := by gcongr
        _ = ((ρ' / Real.sqrt (1 - q)) ^ k / Real.sqrt (qAlphaFactorial q α k) *
              |polyBasis q α k ξ|) * (ρ / ρ') ^ k := by rw [one_mul, hsplit]
        _ ≤ M * (ρ / ρ') ^ k := mul_le_mul_of_nonneg_right (hM k) (pow_nonneg (by positivity) k)
    have hconst_int : Integrable (fun _ : ℂ ↦ M * (ρ / ρ') ^ k)
        ((nuMeasure q α).restrict (diskQ q)) :=
      (integrable_const _).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
    calc ∫ z : ℂ in diskQ q, ‖F k z‖ ∂(nuMeasure q α)
        ≤ ∫ _ : ℂ in diskQ q, M * (ρ / ρ') ^ k ∂(nuMeasure q α) :=
          integral_mono_ae (hF_int k).norm hconst_int hae
      _ ≤ ∫ _ : ℂ, M * (ρ / ρ') ^ k ∂(nuMeasure q α) :=
          setIntegral_le_integral
            ((integrable_const _).congr (Filter.Eventually.of_forall fun _ ↦ rfl))
            (Filter.Eventually.of_forall fun _ ↦ mul_nonneg hM_nonneg
              (pow_nonneg (by positivity) k))
      _ = M * (ρ / ρ') ^ k := by
          have huniv : (nuMeasure q α).real Set.univ = 1 := by
            simpa using integral_one_nuMeasure h
          rw [integral_const, smul_eq_mul, huniv, one_mul]
  have hae_sum : (fun z : ℂ ↦ (starRingEnd ℂ z * ((Real.sqrt (1 - q) : ℝ) : ℂ)) ^ n *
      bargmannKernel q α z ξ) =ᵐ[(nuMeasure q α).restrict (diskQ q)]
      fun z : ℂ ↦ ∑' k : ℕ, F k z := by
    refine (ae_restrict_iff' hdisk_meas).mpr (Filter.Eventually.of_forall fun z hz ↦ ?_)
    exact ((hasSum_bargmannKernel h hz hξ).mul_left
      ((starRingEnd ℂ z * ((Real.sqrt (1 - q) : ℝ) : ℂ)) ^ n)).tsum_eq.symm
  rw [integral_congr_ae hae_sum,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum, tsum_eq_single n]
  · dsimp only [F]
    have hrew : (fun z : ℂ ↦ (starRingEnd ℂ z * ((Real.sqrt (1 - q) : ℝ) : ℂ)) ^ n *
        ((z ^ n / (Real.sqrt (qAlphaFactorial q α n) : ℂ)) * (polyBasis q α n ξ : ℂ))) =
        fun z : ℂ ↦ (((Real.sqrt (1 - q) : ℝ) : ℂ) ^ n * (polyBasis q α n ξ : ℂ) /
          (Real.sqrt (qAlphaFactorial q α n) : ℂ)) * (starRingEnd ℂ z ^ n * z ^ n) := by
      ext z; rw [mul_pow]; ring
    rw [hrew, integral_const_mul, integral_conj_pow_mul_pow_diskQ_nuMeasure h n n,
      ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' rfl))]
    have hfac_pos : 0 < qAlphaFactorial q α n := qAlphaFactorial_pos h n
    have hsqrt_ne : ((Real.sqrt (qAlphaFactorial q α n) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hfac_pos).ne'
    have hfac_ne : (qAlphaFactorial q α n : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hfac_pos.ne'
    have hsq : (qAlphaFactorial q α n : ℂ) =
        ((Real.sqrt (qAlphaFactorial q α n) : ℝ) : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hfac_pos.le]
    have hratio : (qAlphaFactorial q α n -
        TauCeti.qPochhammerInf (-α) q * TauCeti.qPochhammerInf q q * (1 - q)⁻¹ ^ n) /
        qAlphaFactorial q α n =
        1 - TauCeti.qPochhammerInf (-α * q ^ n) q * TauCeti.qPochhammerInf (q ^ (n + 1)) q := by
      have hfac1 := TauCeti.qPochhammerInf_eq_qPochhammer_mul h.norm_q_lt_one (-α) n
      have hfac2 := TauCeti.qPochhammerInf_eq_qPochhammer_mul h.norm_q_lt_one q n
      rw [← pow_succ' q n] at hfac2
      rw [hfac1, hfac2, qAlphaFactorial_def,
        QCalculus.qPochhammer_self_eq_one_sub_pow_mul_qFactorial]
      have hfac_pos' : 0 < TauCeti.qPochhammer (-α) q n * QAnalogue.qFactorial q n := by
        simpa [qAlphaFactorial_def] using hfac_pos
      have hqp1 : TauCeti.qPochhammer (-α) q n ≠ 0 := (left_ne_zero_of_mul hfac_pos'.ne')
      have hqf1 : QAnalogue.qFactorial q n ≠ 0 := (right_ne_zero_of_mul hfac_pos'.ne')
      have h1q : (1 - q) ^ n ≠ 0 := pow_ne_zero n h.one_sub_q_pos.ne'
      rw [inv_pow]
      field_simp [hqp1, hqf1, h1q]
    have hratio_c : (((qAlphaFactorial q α n -
        TauCeti.qPochhammerInf (-α) q * TauCeti.qPochhammerInf q q * (1 - q)⁻¹ ^ n : ℝ) : ℂ) /
        (qAlphaFactorial q α n : ℂ)) =
        ((1 - TauCeti.qPochhammerInf (-α * q ^ n) q *
          TauCeti.qPochhammerInf (q ^ (n + 1)) q : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div, hratio]
    calc (((Real.sqrt (1 - q) : ℝ) : ℂ) ^ n * (polyBasis q α n ξ : ℂ) /
          (Real.sqrt (qAlphaFactorial q α n) : ℂ)) *
          ((qAlphaFactorial q α n -
            TauCeti.qPochhammerInf (-α) q * TauCeti.qPochhammerInf q q * (1 - q)⁻¹ ^ n : ℝ) : ℂ)
        = (((qAlphaFactorial q α n -
            TauCeti.qPochhammerInf (-α) q * TauCeti.qPochhammerInf q q * (1 - q)⁻¹ ^ n : ℝ) : ℂ) /
            (qAlphaFactorial q α n : ℂ)) *
            (((Real.sqrt (1 - q) : ℝ) : ℂ) ^ n * ((Real.sqrt (qAlphaFactorial q α n) : ℝ) : ℂ) *
              (polyBasis q α n ξ : ℂ)) := by
          rw [hsq]; field_simp [hsqrt_ne]
      _ = ((1 - TauCeti.qPochhammerInf (-α * q ^ n) q *
            TauCeti.qPochhammerInf (q ^ (n + 1)) q : ℝ) : ℂ) *
            alSalamChihara n (ξ * Real.sqrt (1 - q) / 2)
              ((α : ℂ) ^ (1 / 2 : ℂ)) (-((α : ℂ) ^ (1 / 2 : ℂ))) q := by
          rw [hratio_c, polyBasis_mul_sqrt_eq_alSalamChihara h hα n hξ]
  · intro k hkn
    dsimp only [F]
    have hrew : (fun z : ℂ ↦ (starRingEnd ℂ z * ((Real.sqrt (1 - q) : ℝ) : ℂ)) ^ n *
        ((z ^ k / (Real.sqrt (qAlphaFactorial q α k) : ℂ)) * (polyBasis q α k ξ : ℂ))) =
        fun z : ℂ ↦ (((Real.sqrt (1 - q) : ℝ) : ℂ) ^ n * (polyBasis q α k ξ : ℂ) /
          (Real.sqrt (qAlphaFactorial q α k) : ℂ)) * (starRingEnd ℂ z ^ n * z ^ k) := by
      ext z; rw [mul_pow]; ring
    rw [hrew, integral_const_mul, integral_conj_pow_mul_pow_diskQ_nuMeasure h n k,
      ite_eq_right_iff.mpr fun h' ↦ False.elim (hkn h'.symm), mul_zero]

private lemma continuousOn_bargmannKernel_left {q α : ℝ} (h : IsValidParam q α)
    {ξ : ℝ} (hξ : |ξ * Real.sqrt (1 - q) / 2| ≤ 1) :
    ContinuousOn (fun w : ℂ ↦ bargmannKernel q α w ξ) (diskQ q) := by
  intro w₀ hw₀
  have hr0_lt : ‖w₀‖ * Real.sqrt (1 - q) < 1 := by
    have hm := norm_mul_sqrt_one_sub_lt_one_of_mem_diskQ h.q_lt_one hw₀
    rwa [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_pos.mpr h.one_sub_q_pos).le] at hm
  let ρ₀ : ℝ := (‖w₀‖ * Real.sqrt (1 - q) + 1) / 2
  have hρ₀_nonneg : 0 ≤ ρ₀ := by
    dsimp only [ρ₀]
    exact div_nonneg (add_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) zero_le_one)
      zero_le_two
  have hρ₀_lt : ρ₀ < 1 := by dsimp only [ρ₀]; linarith
  let ρ' : ℝ := (ρ₀ + 1) / 2
  have hρ'_pos : 0 < ρ' := by dsimp only [ρ']; linarith
  have hρ'_lt : ρ' < 1 := by dsimp only [ρ']; linarith
  let wB : ℂ := ((ρ' / Real.sqrt (1 - q) : ℝ) : ℂ)
  have hwB_disk : wB ∈ diskQ q := by
    rw [mem_diskQ_iff, Complex.normSq_ofReal, ← sq, div_pow,
      Real.sq_sqrt h.one_sub_q_pos.le, mul_div_cancel₀ _ h.one_sub_q_pos.ne']
    nlinarith [sq_nonneg ρ']
  obtain ⟨M, hM⟩ :=
    (hasSum_bargmannKernel h hwB_disk hξ).summable.tendsto_atTop_zero.norm.bddAbove_range
  let U : Set ℂ := {w | ‖w‖ * Real.sqrt (1 - q) < ρ₀}
  have hU_open : IsOpen U := isOpen_lt (continuous_norm.mul continuous_const) continuous_const
  have hw₀_U : w₀ ∈ U := by change ‖w₀‖ * Real.sqrt (1 - q) < ρ₀; dsimp only [ρ₀]; linarith
  have hrat : ρ₀ / ρ' < 1 := (div_lt_one hρ'_pos).mpr (by dsimp only [ρ']; linarith)
  let g : ℕ → ℂ → ℂ := fun k w ↦
    ((w ^ k / (Real.sqrt (qAlphaFactorial q α k) : ℂ)) * (polyBasis q α k ξ : ℂ))
  have hcont_U : Continuous fun w : ↥U ↦ ∑' k : ℕ, U.domRestrict (g k) w := by
    refine continuous_tsum (fun k ↦ by
        dsimp only [Set.domRestrict_apply, g]
        have hc : Continuous fun w : ↥U ↦ w.1 := continuous_subtype_val
        fun_prop)
      ((summable_geometric_of_lt_one (div_nonneg hρ₀_nonneg hρ'_pos.le) hrat).mul_left M)
      (fun k w ↦ ?_)
    have hwU : ‖w.1‖ * Real.sqrt (1 - q) < ρ₀ := w.2
    have hMk : (ρ' / Real.sqrt (1 - q)) ^ k / Real.sqrt (qAlphaFactorial q α k) *
        |polyBasis q α k ξ| ≤ M := by
      have h1 := hM ⟨k, rfl⟩
      dsimp only [wB] at h1
      rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Complex.norm_real, Real.norm_eq_abs] at h1
      exact h1
    dsimp only [Set.domRestrict_apply, g]
    rw [norm_mul, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_real, Real.norm_eq_abs]
    have h1 : (ρ' / Real.sqrt (1 - q)) ^ k *
        (‖w.1‖ * Real.sqrt (1 - q) / ρ') ^ k = ‖w.1‖ ^ k := by
      rw [← mul_pow]; congr 1
      field_simp [hρ'_pos.ne', (Real.sqrt_pos.mpr h.one_sub_q_pos).ne']
    have hsplit : ‖w.1‖ ^ k / Real.sqrt (qAlphaFactorial q α k) * |polyBasis q α k ξ| =
        ((ρ' / Real.sqrt (1 - q)) ^ k / Real.sqrt (qAlphaFactorial q α k) *
          |polyBasis q α k ξ|) * (‖w.1‖ * Real.sqrt (1 - q) / ρ') ^ k := by
      calc ‖w.1‖ ^ k / Real.sqrt (qAlphaFactorial q α k) * |polyBasis q α k ξ|
          = ((ρ' / Real.sqrt (1 - q)) ^ k * (‖w.1‖ * Real.sqrt (1 - q) / ρ') ^ k) /
              Real.sqrt (qAlphaFactorial q α k) * |polyBasis q α k ξ| := by rw [h1]
        _ = ((ρ' / Real.sqrt (1 - q)) ^ k / Real.sqrt (qAlphaFactorial q α k) *
              |polyBasis q α k ξ|) * (‖w.1‖ * Real.sqrt (1 - q) / ρ') ^ k := by ring
    rw [hsplit]
    have hnonneg_r : 0 ≤ ‖w.1‖ * Real.sqrt (1 - q) / ρ' :=
      div_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) hρ'_pos.le
    exact mul_le_mul hMk
      (pow_le_pow_left₀ hnonneg_r (div_le_div_of_nonneg_right hwU.le hρ'_pos.le) k)
      (pow_nonneg hnonneg_r k) (le_trans (norm_nonneg _) (hM ⟨0, rfl⟩))
  have hev : (fun w : ℂ ↦ bargmannKernel q α w ξ) =ᶠ[𝓝 w₀] fun w : ℂ ↦ ∑' k : ℕ, g k w := by
    filter_upwards [hU_open.mem_nhds hw₀_U] with w hwU
    have hw_disk : w ∈ diskQ q := by
      rw [mem_diskQ_iff, Complex.normSq_eq_norm_sq]
      have h1 : ‖w‖ * Real.sqrt (1 - q) < 1 := lt_trans hwU hρ₀_lt
      have h2 := sq_lt_sq' (by linarith [mul_nonneg (norm_nonneg w) (Real.sqrt_nonneg (1 - q))]) h1
      rw [mul_pow, Real.sq_sqrt h.one_sub_q_pos.le, one_pow, mul_comm] at h2
      exact h2
    exact (hasSum_bargmannKernel h hw_disk hξ).tsum_eq.symm
  have hcont_on : ContinuousOn (fun w : ℂ ↦ ∑' k : ℕ, g k w) U :=
    continuousOn_iff_continuous_domRestrict.mpr hcont_U
  exact ((hcont_on.continuousAt (hU_open.mem_nhds hw₀_U)).congr_of_eventuallyEq
    hev).continuousWithinAt

/-- **Counterexample 1 to printed Eq. (378) (missing complex conjugation)**:
at $q = 1/2$, $\alpha = 1/4$, $n = 1$, and $\xi = 1 \in \mathcal{I}_{1/2}$, the unconjugated
integral $\int_{\mathbb{C}_q} (z\sqrt{1-q})^1 \mathcal{T}(z, 1)\,\nu_{1/2,1/4}(d^2z) = 0$, whereas
$Q_1(\frac{1\cdot\sqrt{1-1/2}}{2}; \sqrt{1/4}, -\sqrt{1/4} \mid 1/2) = \sqrt{1/2} \ne 0$. -/
theorem corollary1_unconjugated_counterexample :
    let q : ℝ := 1 / 2
    let α : ℝ := 1 / 4
    let ξ : ℝ := 1
    IsValidParam q α ∧ ξ ∈ orthogInterval q ∧
      (∫ z : ℂ in diskQ q, (z * ((Real.sqrt (1 - q) : ℝ) : ℂ)) ^ 1 *
        bargmannKernel q α z ξ ∂(nuMeasure q α)) = 0 ∧
      alSalamChihara 1 (ξ * Real.sqrt (1 - q) / 2)
        ((α : ℂ) ^ (1 / 2 : ℂ)) (-((α : ℂ) ^ (1 / 2 : ℂ))) q ≠ 0 := by
  intro q α ξ
  have h : IsValidParam q α := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hξ_mem : ξ ∈ orthogInterval q := by
    rw [mem_orthogInterval_iff h.q_pos h.q_lt_one]
    norm_num [q, ξ]
  have hξ_abs : |ξ * Real.sqrt (1 - q) / 2| ≤ 1 := by
    dsimp only [q, ξ]
    rw [abs_le]
    have hsq_le : Real.sqrt (1 - 1 / 2) ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
    constructor <;> nlinarith [Real.sqrt_nonneg (1 - 1 / 2)]
  have hQ1 : alSalamChihara 1 (ξ * Real.sqrt (1 - q) / 2)
      ((α : ℂ) ^ (1 / 2 : ℂ)) (-((α : ℂ) ^ (1 / 2 : ℂ))) q ≠ 0 := by
    have hpb := polyBasis_mul_sqrt_eq_alSalamChihara h (by norm_num : α ≠ 0) 1 hξ_abs
    rw [← hpb, polyBasis_def, monicPolyRealization_one]
    have hs1 : ((Real.sqrt (1 - q) : ℝ) : ℂ) ^ 1 ≠ 0 :=
      pow_ne_zero 1 (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h.one_sub_q_pos).ne')
    have hs2 : ((Real.sqrt (qAlphaFactorial q α 1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (qAlphaFactorial_pos h 1)).ne'
    have hξ_c : (ξ : ℂ) ≠ 0 := by norm_num [ξ]
    simp only [Complex.ofReal_inv, Complex.ofReal_mul]
    exact mul_ne_zero (mul_ne_zero hs1 hs2) (mul_ne_zero (inv_ne_zero hs2) hξ_c)
  have hint0 : (∫ z : ℂ in diskQ q, (z * ((Real.sqrt (1 - q) : ℝ) : ℂ)) ^ 1 *
      bargmannKernel q α z ξ ∂(nuMeasure q α)) = 0 := by
    have hdisk_meas : MeasurableSet (diskQ q) :=
      (isOpen_lt (continuous_const.mul Complex.continuous_normSq) continuous_const).measurableSet
    rw [← integral_indicator hdisk_meas]
    set μ_ang : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 (2 * Real.pi))
    have hpi : 0 < 2 * Real.pi := by positivity
    have hmeas : Measurable fun z : ℂ ↦ (diskQ q).indicator
        (fun w : ℂ ↦ (w * ((Real.sqrt (1 - q) : ℝ) : ℂ)) ^ 1 * bargmannKernel q α w ξ) z := by
      have hmeas_sum : Measurable fun w : ℂ ↦
          ∑' k : ℕ, ((w ^ k / (Real.sqrt (qAlphaFactorial q α k) : ℂ)) *
            (polyBasis q α k ξ : ℂ)) :=
        Measurable.tsum fun k ↦ ((measurable_id.pow_const k).div_const _).mul_const _
      have heq : (fun z : ℂ ↦ (diskQ q).indicator
          (fun w : ℂ ↦ (w * ((Real.sqrt (1 - q) : ℝ) : ℂ)) ^ 1 * bargmannKernel q α w ξ) z) =
          (diskQ q).indicator fun z : ℂ ↦ (z * ((Real.sqrt (1 - q) : ℝ) : ℂ)) ^ 1 *
            ∑' k : ℕ, ((z ^ k / (Real.sqrt (qAlphaFactorial q α k) : ℂ)) *
              (polyBasis q α k ξ : ℂ)) := by
        ext z
        by_cases hz : z ∈ diskQ q
        · simp [hz, (hasSum_bargmannKernel h hz hξ_abs).tsum_eq]
        · simp [hz]
      rw [heq]
      exact (((measurable_id.mul measurable_const).pow_const 1).mul hmeas_sum).indicator hdisk_meas
    have hang_eq : ∀ m : ℕ,
        (∫ θ : ℝ, (diskQ q).indicator
          (fun w : ℂ ↦ (w * ((Real.sqrt (1 - q) : ℝ) : ℂ)) ^ 1 * bargmannKernel q α w ξ)
          (polarToComplex (radialPoint q m, θ)) ∂μ_ang) = 0 := by
      intro m
      by_cases hm : 1 ≤ m
      · have hind : (fun θ : ℝ ↦ (diskQ q).indicator
            (fun w : ℂ ↦ (w * ((Real.sqrt (1 - q) : ℝ) : ℂ)) ^ 1 * bargmannKernel q α w ξ)
            (polarToComplex (radialPoint q m, θ))) =
            fun θ : ℝ ↦ (polarToComplex (radialPoint q m, θ) * ((Real.sqrt (1 - q) : ℝ) : ℂ)) *
              bargmannKernel q α (polarToComplex (radialPoint q m, θ)) ξ := by
          ext θ
          rw [Set.indicator_of_mem (radialPoint_polarToComplex_mem_diskQ h.q_pos h.q_lt_one hm θ),
            pow_one]
        rw [hind]
        let G : ℕ → ℝ → ℂ := fun k θ ↦
          (polarToComplex (radialPoint q m, θ) * ((Real.sqrt (1 - q) : ℝ) : ℂ)) *
            ((polarToComplex (radialPoint q m, θ) ^ k /
              (Real.sqrt (qAlphaFactorial q α k) : ℂ)) * (polyBasis q α k ξ : ℂ))
        let r_m : ℝ := radialPoint q m * Real.sqrt (1 - q)
        have hr_lt : r_m < 1 := by
          have hz := norm_mul_sqrt_one_sub_lt_one_of_mem_diskQ h.q_lt_one
            (radialPoint_polarToComplex_mem_diskQ h.q_pos h.q_lt_one hm 0)
          rwa [norm_mul, norm_polarToComplex (radialPoint_nonneg m), Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_pos.mpr h.one_sub_q_pos).le] at hz
        let ρ' : ℝ := (r_m + 1) / 2
        have hρ'_pos : 0 < ρ' := by
          dsimp only [ρ', r_m]
          exact div_pos
            (add_pos_of_nonneg_of_pos (mul_nonneg (radialPoint_nonneg m) (Real.sqrt_nonneg _))
              zero_lt_one) zero_lt_two
        have hρ'_lt : ρ' < 1 := by dsimp only [ρ']; linarith
        let w : ℂ := ((ρ' / Real.sqrt (1 - q) : ℝ) : ℂ)
        have hw_disk : w ∈ diskQ q := by
          rw [mem_diskQ_iff, Complex.normSq_ofReal, ← sq, div_pow,
            Real.sq_sqrt h.one_sub_q_pos.le, mul_div_cancel₀ _ h.one_sub_q_pos.ne']
          nlinarith [sq_nonneg ρ']
        obtain ⟨M, hM⟩ :=
          (hasSum_bargmannKernel h hw_disk hξ_abs).summable.tendsto_atTop_zero.norm.bddAbove_range
        have hG_int : ∀ k : ℕ, Integrable (G k) μ_ang := fun k ↦ by
          refine Continuous.integrableOn_Ioc ?_
          have hc : Continuous polarToComplex := continuous_polarToComplex
          dsimp only [G]; fun_prop
        have hG_sum : Summable fun k : ℕ ↦ ∫ θ : ℝ, ‖G k θ‖ ∂μ_ang := by
          have hrat : r_m / ρ' < 1 := (div_lt_one hρ'_pos).mpr (by dsimp only [ρ']; linarith)
          have hnonneg_r : 0 ≤ r_m / ρ' :=
            div_nonneg (mul_nonneg (radialPoint_nonneg m) (Real.sqrt_nonneg _)) hρ'_pos.le
          refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
            (fun k ↦ ?_) ((summable_geometric_of_lt_one hnonneg_r hrat).mul_left
              (2 * Real.pi * (r_m * M)))
          have hpt : ∀ θ : ℝ, ‖G k θ‖ ≤ r_m * M * (r_m / ρ') ^ k := by
            intro θ
            have hMk : (ρ' / Real.sqrt (1 - q)) ^ k / Real.sqrt (qAlphaFactorial q α k) *
                |polyBasis q α k ξ| ≤ M := by
              have h1 := hM ⟨k, rfl⟩
              dsimp only [w] at h1
              rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.sqrt_nonneg _),
                Complex.norm_real, Real.norm_eq_abs] at h1
              exact h1
            dsimp only [G, r_m]
            rw [norm_mul, norm_mul, norm_mul, norm_div, norm_pow,
              norm_polarToComplex (radialPoint_nonneg m), Complex.norm_real,
              Real.norm_of_nonneg (Real.sqrt_pos.mpr h.one_sub_q_pos).le, Complex.norm_real,
              Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_real, Real.norm_eq_abs]
            have h1 : (ρ' / Real.sqrt (1 - q)) ^ k *
                (radialPoint q m * Real.sqrt (1 - q) / ρ') ^ k = radialPoint q m ^ k := by
              rw [← mul_pow]; congr 1
              field_simp [hρ'_pos.ne', (Real.sqrt_pos.mpr h.one_sub_q_pos).ne']
            have hsplit : radialPoint q m ^ k / Real.sqrt (qAlphaFactorial q α k) *
                |polyBasis q α k ξ| =
                ((ρ' / Real.sqrt (1 - q)) ^ k / Real.sqrt (qAlphaFactorial q α k) *
                  |polyBasis q α k ξ|) * (radialPoint q m * Real.sqrt (1 - q) / ρ') ^ k := by
              calc radialPoint q m ^ k / Real.sqrt (qAlphaFactorial q α k) * |polyBasis q α k ξ|
                  = ((ρ' / Real.sqrt (1 - q)) ^ k *
                      (radialPoint q m * Real.sqrt (1 - q) / ρ') ^ k) /
                      Real.sqrt (qAlphaFactorial q α k) * |polyBasis q α k ξ| := by rw [h1]
                _ = ((ρ' / Real.sqrt (1 - q)) ^ k / Real.sqrt (qAlphaFactorial q α k) *
                      |polyBasis q α k ξ|) *
                      (radialPoint q m * Real.sqrt (1 - q) / ρ') ^ k := by ring
            rw [hsplit]
            calc radialPoint q m * Real.sqrt (1 - q) *
                  (((ρ' / Real.sqrt (1 - q)) ^ k / Real.sqrt (qAlphaFactorial q α k) *
                    |polyBasis q α k ξ|) * (radialPoint q m * Real.sqrt (1 - q) / ρ') ^ k)
                ≤ radialPoint q m * Real.sqrt (1 - q) *
                    (M * (radialPoint q m * Real.sqrt (1 - q) / ρ') ^ k) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hMk (pow_nonneg hnonneg_r k))
                    (mul_nonneg (radialPoint_nonneg m) (Real.sqrt_nonneg _))
              _ = radialPoint q m * Real.sqrt (1 - q) * M *
                    (radialPoint q m * Real.sqrt (1 - q) / ρ') ^ k := by ring
          have hci : Integrable (fun _ : ℝ ↦ r_m * M * (r_m / ρ') ^ k) μ_ang :=
            integrableOn_const (hs := by simp [Real.volume_Ioc, ENNReal.mul_eq_top])
          calc ∫ θ : ℝ, ‖G k θ‖ ∂μ_ang
              ≤ ∫ _ : ℝ, r_m * M * (r_m / ρ') ^ k ∂μ_ang := integral_mono (hG_int k).norm hci hpt
            _ = 2 * Real.pi * (r_m * M) * (r_m / ρ') ^ k := by
                rw [integral_const]; dsimp only [μ_ang]
                rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
                  ENNReal.toReal_ofReal hpi.le, smul_eq_mul]; ring
        have hsum_eq : (fun θ : ℝ ↦
            (polarToComplex (radialPoint q m, θ) * ((Real.sqrt (1 - q) : ℝ) : ℂ)) *
              bargmannKernel q α (polarToComplex (radialPoint q m, θ)) ξ) =
            fun θ : ℝ ↦ ∑' k : ℕ, G k θ := by
          ext θ
          exact ((hasSum_bargmannKernel h
            (radialPoint_polarToComplex_mem_diskQ h.q_pos h.q_lt_one hm θ) hξ_abs).mul_left
            (polarToComplex (radialPoint q m, θ) * ((Real.sqrt (1 - q) : ℝ) : ℂ))).tsum_eq.symm
        rw [hsum_eq, ← MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hG_sum]
        have h0 : ∀ k : ℕ, ∫ θ : ℝ, G k θ ∂μ_ang = 0 := by
          intro k
          have hexp_eq : G k = fun θ : ℝ ↦
              (((radialPoint q m ^ (k + 1) : ℝ) : ℂ) * ((Real.sqrt (1 - q) : ℝ) : ℂ) *
                (polyBasis q α k ξ : ℂ) / (Real.sqrt (qAlphaFactorial q α k) : ℂ)) *
                Complex.exp ((((k + 1 : ℕ) : ℂ) - ((0 : ℕ) : ℂ)) * (θ : ℂ) * Complex.I) := by
            ext θ
            have hexp1 :
                Complex.exp ((((k + 1 : ℕ) : ℂ) - ((0 : ℕ) : ℂ)) * (θ : ℂ) * Complex.I) =
                Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I)) *
                  Complex.exp ((θ : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]; congr 1; push_cast; ring
            dsimp only [G]
            rw [polarToComplex_def, mul_pow, ← Complex.exp_nat_mul, hexp1, pow_succ']
            push_cast; ring
          rw [hexp_eq, integral_const_mul, ← intervalIntegral.integral_of_le hpi.le,
            integral_exp_int_sub_mul_I (k + 1) 0, ite_eq_right_iff.mpr (by omega), mul_zero]
        simp [h0]
      · have hm0 : m = 0 := by omega
        subst hm0
        have hind : (fun θ : ℝ ↦ (diskQ q).indicator
            (fun w : ℂ ↦ (w * ((Real.sqrt (1 - q) : ℝ) : ℂ)) ^ 1 * bargmannKernel q α w ξ)
            (polarToComplex (radialPoint q 0, θ))) = fun _ : ℝ ↦ 0 := by
          ext θ
          refine Set.indicator_of_notMem ?_ _
          rw [mem_diskQ_iff, normSq_polarToComplex, radialPoint_sq h.q_pos h.q_lt_one 0,
            pow_zero, mul_one, mul_inv_cancel₀ h.one_sub_q_pos.ne']
          exact lt_irrefl 1
        rw [hind]; simp
    have hang_int : ∀ m : ℕ, Integrable (fun θ : ℝ ↦ (diskQ q).indicator
        (fun w : ℂ ↦ (w * ((Real.sqrt (1 - q) : ℝ) : ℂ)) ^ 1 * bargmannKernel q α w ξ)
        (polarToComplex (radialPoint q m, θ))) μ_ang := by
      intro m
      by_cases hm : 1 ≤ m
      · have hind : (fun θ : ℝ ↦ (diskQ q).indicator
            (fun w : ℂ ↦ (w * ((Real.sqrt (1 - q) : ℝ) : ℂ)) ^ 1 * bargmannKernel q α w ξ)
            (polarToComplex (radialPoint q m, θ))) =
            fun θ : ℝ ↦
              (polarToComplex (radialPoint q m, θ) * ((Real.sqrt (1 - q) : ℝ) : ℂ)) ^ 1 *
                bargmannKernel q α (polarToComplex (radialPoint q m, θ)) ξ := by
          ext θ
          exact Set.indicator_of_mem
            (radialPoint_polarToComplex_mem_diskQ h.q_pos h.q_lt_one hm θ) _
        rw [hind]
        refine Continuous.integrableOn_Ioc ?_
        have hcomp : Continuous fun θ : ℝ ↦
            bargmannKernel q α (polarToComplex (radialPoint q m, θ)) ξ :=
          (continuousOn_bargmannKernel_left h hξ_abs).comp_continuous
            (continuous_polarToComplex.comp (continuous_const.prodMk continuous_id))
            (fun θ ↦ radialPoint_polarToComplex_mem_diskQ h.q_pos h.q_lt_one hm θ)
        have hc : Continuous polarToComplex := continuous_polarToComplex
        fun_prop
      · have hm0 : m = 0 := by omega
        subst hm0
        have hind : (fun θ : ℝ ↦ (diskQ q).indicator
            (fun w : ℂ ↦ (w * ((Real.sqrt (1 - q) : ℝ) : ℂ)) ^ 1 * bargmannKernel q α w ξ)
            (polarToComplex (radialPoint q 0, θ))) = fun _ : ℝ ↦ 0 := by
          ext θ
          refine Set.indicator_of_notMem ?_ _
          rw [mem_diskQ_iff, normSq_polarToComplex, radialPoint_sq h.q_pos h.q_lt_one 0,
            pow_zero, mul_one, mul_inv_cancel₀ h.one_sub_q_pos.ne']
          exact lt_irrefl 1
        rw [hind]; exact integrable_zero _ _ _
    have hang_sum : Summable fun m : ℕ ↦ radialWeight q α m *
        ∫ θ : ℝ, ‖(diskQ q).indicator
          (fun w : ℂ ↦ (w * ((Real.sqrt (1 - q) : ℝ) : ℂ)) ^ 1 * bargmannKernel q α w ξ)
          (polarToComplex (radialPoint q m, θ))‖ ∂μ_ang := by
      let ρ₁ : ℝ := Real.sqrt q
      have hρ₁_nonneg : 0 ≤ ρ₁ := Real.sqrt_nonneg q
      have hρ₁_lt : ρ₁ < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using h.q_lt_one)
      let ρ' : ℝ := (ρ₁ + 1) / 2
      have hρ'_pos : 0 < ρ' := by dsimp only [ρ']; positivity
      have hρ'_lt : ρ' < 1 := by dsimp only [ρ']; linarith
      obtain ⟨M, hM_nonneg, hM⟩ := bddAbove_bargmannKernel_term h hρ'_pos.le hρ'_lt hξ_abs
      have hrat : ρ₁ / ρ' < 1 := (div_lt_one hρ'_pos).mpr (by dsimp only [ρ']; linarith)
      let B : ℝ := ∑' k : ℕ, M * (ρ₁ / ρ') ^ k
      have hB_nonneg : 0 ≤ B :=
        tsum_nonneg fun k ↦ mul_nonneg hM_nonneg (pow_nonneg (by positivity) k)
      refine Summable.of_nonneg_of_le
        (fun _ ↦ mul_nonneg (radialWeight_pos h _).le (integral_nonneg fun _ ↦ norm_nonneg _))
        (fun m ↦ ?_) ((hasSum_radialMeasure_moment h 0).summable.mul_left (2 * Real.pi * B))
      have hpt : ∀ θ : ℝ, ‖(diskQ q).indicator
          (fun w : ℂ ↦ (w * ((Real.sqrt (1 - q) : ℝ) : ℂ)) ^ 1 * bargmannKernel q α w ξ)
          (polarToComplex (radialPoint q m, θ))‖ ≤ B := by
        intro θ
        by_cases hm : 1 ≤ m
        · have hmem := radialPoint_polarToComplex_mem_diskQ h.q_pos h.q_lt_one hm θ
          rw [Set.indicator_of_mem hmem, pow_one, norm_mul, norm_mul,
            norm_polarToComplex (radialPoint_nonneg m), Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_pos.mpr h.one_sub_q_pos).le]
          have hr1_le : radialPoint q m * Real.sqrt (1 - q) ≤ ρ₁ := by
            cases m with
            | zero => omega
            | succ m' =>
              rw [radialPoint_def, pow_succ', mul_comm (Real.sqrt q),
                mul_comm ((Real.sqrt (1 - q))⁻¹ * ((Real.sqrt q) ^ m' * Real.sqrt q)),
                ← mul_assoc,
                mul_inv_cancel₀ (Real.sqrt_pos.mpr h.one_sub_q_pos).ne', one_mul]
              have hq_le : (Real.sqrt q) ^ m' ≤ 1 := pow_le_one₀ (Real.sqrt_nonneg _)
                (Real.sqrt_le_one.mpr h.q_lt_one.le)
              nlinarith [Real.sqrt_nonneg q]
          have hr1_le1 : radialPoint q m * Real.sqrt (1 - q) ≤ 1 := hr1_le.trans hρ₁_lt.le
          have hker_le : ‖bargmannKernel q α (polarToComplex (radialPoint q m, θ)) ξ‖ ≤ B := by
            rw [← (hasSum_bargmannKernel h hmem hξ_abs).tsum_eq]
            refine (norm_tsum_le_tsum_norm
              (hasSum_bargmannKernel h hmem hξ_abs).summable.norm).trans ?_
            refine ((hasSum_bargmannKernel h hmem hξ_abs).summable.norm).tsum_le_tsum (fun k ↦ ?_)
              ((summable_geometric_of_lt_one (by positivity) hrat).mul_left M)
            rw [norm_mul, norm_div, norm_pow,
              norm_polarToComplex (radialPoint_nonneg m), Complex.norm_real,
              Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_real, Real.norm_eq_abs]
            have h1 : (ρ' / Real.sqrt (1 - q)) ^ k *
                (radialPoint q m * Real.sqrt (1 - q) / ρ') ^ k = radialPoint q m ^ k := by
              rw [← mul_pow]; congr 1
              field_simp [hρ'_pos.ne', (Real.sqrt_pos.mpr h.one_sub_q_pos).ne']
            have hsplit : radialPoint q m ^ k / Real.sqrt (qAlphaFactorial q α k) *
                |polyBasis q α k ξ| =
                ((ρ' / Real.sqrt (1 - q)) ^ k / Real.sqrt (qAlphaFactorial q α k) *
                  |polyBasis q α k ξ|) * (radialPoint q m * Real.sqrt (1 - q) / ρ') ^ k := by
              calc radialPoint q m ^ k / Real.sqrt (qAlphaFactorial q α k) * |polyBasis q α k ξ|
                  = ((ρ' / Real.sqrt (1 - q)) ^ k *
                      (radialPoint q m * Real.sqrt (1 - q) / ρ') ^ k) /
                      Real.sqrt (qAlphaFactorial q α k) * |polyBasis q α k ξ| := by rw [h1]
                _ = ((ρ' / Real.sqrt (1 - q)) ^ k / Real.sqrt (qAlphaFactorial q α k) *
                      |polyBasis q α k ξ|) *
                      (radialPoint q m * Real.sqrt (1 - q) / ρ') ^ k := by ring
            rw [hsplit]
            have hnonneg_r : 0 ≤ radialPoint q m * Real.sqrt (1 - q) / ρ' :=
              div_nonneg (mul_nonneg (radialPoint_nonneg m) (Real.sqrt_nonneg _)) hρ'_pos.le
            have hle_r : (radialPoint q m * Real.sqrt (1 - q) / ρ') ^ k ≤ (ρ₁ / ρ') ^ k :=
              pow_le_pow_left₀ hnonneg_r (div_le_div_of_nonneg_right hr1_le hρ'_pos.le) k
            exact mul_le_mul (hM k) hle_r (pow_nonneg hnonneg_r k) hM_nonneg
          nlinarith [norm_nonneg (bargmannKernel q α (polarToComplex (radialPoint q m, θ)) ξ)]
        · have hm0 : m = 0 := by omega
          subst hm0
          have hnot : polarToComplex (radialPoint q 0, θ) ∉ diskQ q := by
            rw [mem_diskQ_iff, normSq_polarToComplex, radialPoint_sq h.q_pos h.q_lt_one 0,
              pow_zero, mul_one, mul_inv_cancel₀ h.one_sub_q_pos.ne']
            exact lt_irrefl 1
          rw [Set.indicator_of_notMem hnot, norm_zero]; exact hB_nonneg
      have hci : Integrable (fun _ : ℝ ↦ B) μ_ang :=
        integrableOn_const (hs := by simp [Real.volume_Ioc, ENNReal.mul_eq_top])
      have hint_le : (∫ θ : ℝ, ‖(diskQ q).indicator
          (fun w : ℂ ↦ (w * ((Real.sqrt (1 - q) : ℝ) : ℂ)) ^ 1 * bargmannKernel q α w ξ)
          (polarToComplex (radialPoint q m, θ))‖ ∂μ_ang) ≤ 2 * Real.pi * B := by
        calc ∫ θ : ℝ, ‖(diskQ q).indicator
                (fun w : ℂ ↦ (w * ((Real.sqrt (1 - q) : ℝ) : ℂ)) ^ 1 * bargmannKernel q α w ξ)
                (polarToComplex (radialPoint q m, θ))‖ ∂μ_ang
            ≤ ∫ _ : ℝ, B ∂μ_ang := integral_mono (hang_int m).norm hci hpt
          _ = 2 * Real.pi * B := by
              rw [integral_const]; dsimp only [μ_ang]
              rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
                ENNReal.toReal_ofReal hpi.le, smul_eq_mul]
      calc radialWeight q α m * ∫ θ : ℝ, ‖(diskQ q).indicator
              (fun w : ℂ ↦ (w * ((Real.sqrt (1 - q) : ℝ) : ℂ)) ^ 1 * bargmannKernel q α w ξ)
              (polarToComplex (radialPoint q m, θ))‖ ∂μ_ang
          ≤ radialWeight q α m * (2 * Real.pi * B) :=
            mul_le_mul_of_nonneg_left hint_le (radialWeight_pos h m).le
        _ = 2 * Real.pi * B * (radialWeight q α m * radialPoint q m ^ (2 * 0)) := by ring
    rw [integral_nuMeasure_of_measurable h hmeas hang_int hang_sum]
    simp only [μ_ang] at hang_eq
    simp only [hang_eq, mul_zero, tsum_zero, smul_zero]
  exact ⟨h, hξ_mem, hint0, hQ1⟩

private lemma qPochhammerInf_pos_real' {a q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : -1 < a) (ha1 : a < 1) : 0 < TauCeti.qPochhammerInf a q := by
  have hnormq : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0.le]; exact hq1
  have hnorma : ‖a‖ < 1 := by rw [Real.norm_eq_abs, abs_lt]; exact ⟨ha0, ha1⟩
  have hne : TauCeti.qPochhammerInf a q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hnormq hnorma
  have hnonneg : 0 ≤ TauCeti.qPochhammerInf a q :=
    ge_of_tendsto' (TauCeti.tendsto_qPochhammer hnormq a) fun m ↦
      (TauCeti.qPochhammer_pos ha1 hq0.le hq1.le m).le
  exact lt_of_le_of_ne hnonneg hne.symm

/-- **Counterexample 2 to printed Eq. (378) ($n = 0$ boundary-circle deficit over $\mathbb{C}_q$)**:
even at $n = 0$ (where conjugation has no effect) with $q = 1/2$, $\alpha = 1/4$, and $\xi = 0$,
$\int_{\mathbb{C}_q} \mathcal{T}(z, 0)\,\nu_{1/2,1/4}(d^2z) =
1 - (-1/4; 1/2)_\infty (1/2; 1/2)_\infty \ne 1 = Q_0(0; \sqrt{1/4}, -\sqrt{1/4} \mid 1/2)$. -/
theorem corollary1_diskQ_n_zero_counterexample :
    let q : ℝ := 1 / 2
    let α : ℝ := 1 / 4
    let ξ : ℝ := 0
    IsValidParam q α ∧ ξ ∈ orthogInterval q ∧
      (∫ z : ℂ in diskQ q, (starRingEnd ℂ z * ((Real.sqrt (1 - q) : ℝ) : ℂ)) ^ 0 *
        bargmannKernel q α z ξ ∂(nuMeasure q α)) ≠
      alSalamChihara 0 (ξ * Real.sqrt (1 - q) / 2)
        ((α : ℂ) ^ (1 / 2 : ℂ)) (-((α : ℂ) ^ (1 / 2 : ℂ))) q := by
  intro q α ξ
  have h : IsValidParam q α := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hξ_mem : ξ ∈ orthogInterval q := by
    rw [mem_orthogInterval_iff h.q_pos h.q_lt_one]; norm_num [q, ξ]
  have hξ_abs : |ξ * Real.sqrt (1 - q) / 2| ≤ 1 := by simp [ξ]
  refine ⟨h, hξ_mem, ?_⟩
  rw [integral_conj_mul_bargmannKernel_diskQ_nuMeasure h (by norm_num : α ≠ 0) 0 hξ_abs]
  have hQ0 : alSalamChihara 0 (ξ * Real.sqrt (1 - q) / 2)
      ((α : ℂ) ^ (1 / 2 : ℂ)) (-((α : ℂ) ^ (1 / 2 : ℂ))) q = 1 := by
    have hpb := polyBasis_mul_sqrt_eq_alSalamChihara h (by norm_num : α ≠ 0) 0 hξ_abs
    rw [← hpb, polyBasis_def, monicPolyRealization_zero]; simp [qAlphaFactorial_zero]
  rw [hQ0, mul_one]
  intro heq
  have hre := congrArg Complex.re heq
  simp only [Complex.ofReal_re, Complex.one_re, pow_zero, pow_one, mul_one, zero_add] at hre
  have hp1 : 0 < TauCeti.qPochhammerInf (-α) q :=
    qPochhammerInf_pos_real' h.q_pos h.q_lt_one (by linarith [h.alpha_lt_one]) h.neg_alpha_lt_one
  have hp2 : 0 < TauCeti.qPochhammerInf q q :=
    qPochhammerInf_pos_real' h.q_pos h.q_lt_one (by linarith [h.q_pos]) h.q_lt_one
  linarith [mul_pos hp1 hp2]

/-- The $\alpha = 0$ Arïk--Coon integral kernel (Corollary 2, Eq. (384)):
$\mathcal{T}_{q,0}(z, \xi) =
\frac{1}{(z\sqrt{1-q}\,e^{-i\theta}, z\sqrt{1-q}\,e^{i\theta}; q)_\infty}$
with $\theta = \arccos(\xi\sqrt{1-q}/2)$. -/
noncomputable def arikCoonKernel (q : ℝ) (z : ℂ) (ξ : ℝ) : ℂ :=
  let θ : ℝ := Real.arccos (ξ * Real.sqrt (1 - q) / 2)
  (TauCeti.qPochhammerInf
      (z * ((Real.sqrt (1 - q) : ℝ) : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))) q *
    TauCeti.qPochhammerInf
      (z * ((Real.sqrt (1 - q) : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) q)⁻¹

/-- **Divergence of the ${}_2\phi_1$ kernel series on the $m = 0$ boundary circle**:
at $\alpha = 0$, $\xi = 0$ ($\theta = \pi/2$), and $z = (1-q)^{-1/2}$ (on the $m = 0$ circle
$|z| = (1-q)^{-1/2}$ of $\nu_{q,0}$), the ${}_2\phi_1$ series defining $\mathcal{T}(z, 0)$ in
Eq. (370) fails to be summable. -/
theorem not_summable_bargmannKernel_phi21_on_circle0 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    let z : ℂ := ((Real.sqrt (1 - q))⁻¹ : ℂ)
    let θ : ℝ := Real.arccos (0 * Real.sqrt (1 - q) / 2)
    ¬ Summable fun k : ℕ ↦
      QCalculus.basicHypergeomTerm
        ![((0 : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))),
          (-((0 : ℂ) ^ (1 / 2 : ℂ)) * Complex.exp (-((θ : ℂ) * Complex.I)))]
        ![-(0 : ℂ)] (q : ℂ)
        (z * ((Real.sqrt (1 - q) : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) k := by
  intro z θ
  have hnormq : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1
  have hs_ne : ((Real.sqrt (1 - q) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hq1)).ne'
  have hz_arg : z * ((Real.sqrt (1 - q) : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    dsimp only [z]; rw [inv_mul_cancel₀ hs_ne, one_mul]
  have hz_norm : 1 ≤ ‖z * ((Real.sqrt (1 - q) : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := by
    rw [hz_arg, Complex.norm_exp_ofReal_mul_I]
  have hnot := QCalculus.not_summable_qBinomial_of_one_le_norm (a := (0 : ℂ)) hnormq hz_norm
    (by simp [TauCeti.qPochhammerInf_zero_left])
  intro hsum
  apply hnot
  refine hsum.congr fun k ↦ ?_
  rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_two, Fin.prod_univ_one]
  have hexp : ((1 : ℤ) + (1 : ℕ) - (2 : ℕ)) = (0 : ℤ) := rfl
  have h0pow : (0 : ℂ) ^ (1 / 2 : ℂ) = 0 := Complex.zero_cpow (by norm_num)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hexp, zpow_zero, mul_one, h0pow,
    zero_mul, neg_zero, TauCeti.qPochhammer_zero_left]

private lemma norm_one_sub_exp_ofReal_mul_I_le (u : ℝ) :
    ‖1 - Complex.exp ((u : ℂ) * Complex.I)‖ ≤ |u| := by
  let f : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * Complex.I)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt f (Complex.exp ((t : ℂ) * Complex.I) * ((1 : ℂ) * Complex.I)) t := fun t _ ↦
    (Complex.hasDerivAt_exp ((t : ℂ) * Complex.I)).comp t
      ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I)
  have hnorm_le : ∀ t ∈ Set.uIcc (0 : ℝ) u,
      ‖Complex.exp ((t : ℂ) * Complex.I) * ((1 : ℂ) * Complex.I)‖ ≤ 1 := by
    intro t _
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_one, Complex.norm_I, mul_one,
      mul_one]
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) hnorm_le (convex_uIcc 0 u)
    Set.left_mem_uIcc Set.right_mem_uIcc
  dsimp only [f] at hmv
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_zero, one_mul,
    Real.norm_eq_abs] at hmv
  rwa [norm_sub_rev]

private lemma norm_qPochhammerInf_unit_le {q : ℂ} (hq : ‖q‖ < 1) {a : ℂ} (ha : ‖a‖ ≤ 1) :
    ‖TauCeti.qPochhammerInf a q‖ ≤ 2 * Real.exp (‖q‖ / (1 - ‖q‖)) := by
  have h1 := TauCeti.norm_qPochhammerInf_le hq a
  have h1a : ‖1 - a‖ ≤ 2 := (norm_sub_le (1 : ℂ) a).trans (by rw [norm_one]; linarith)
  have hexp : Real.exp (‖q‖ * ‖a‖ / (1 - ‖q‖)) ≤ Real.exp (‖q‖ / (1 - ‖q‖)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (by simpa using mul_le_mul_of_nonneg_left ha (norm_nonneg q)) (sub_pos.mpr hq).le)
  calc ‖TauCeti.qPochhammerInf a q‖ ≤ ‖1 - a‖ * Real.exp (‖q‖ * ‖a‖ / (1 - ‖q‖)) := h1
    _ ≤ 2 * Real.exp (‖q‖ / (1 - ‖q‖)) :=
        mul_le_mul h1a hexp (Real.exp_nonneg _) zero_le_two

/-- **Non-integrability of the $\alpha = 0$ Arïk--Coon kernel with respect to $\nu_{q,0}$**:
at $\alpha = 0$ and $\xi = 0$, the product kernel $\mathcal{T}_{q,0}(z, 0)$ has a simple pole at
$z = (1-q)^{-1/2}$ on the $m = 0$ circle of $\nu_{q,0}$ and is not $\nu_{q,0}$-integrable. -/
theorem not_integrable_arikCoonKernel_nuMeasure {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ¬ Integrable (fun z : ℂ ↦ arikCoonKernel q z 0) (nuMeasure q 0) := by
  have h : IsValidParam q 0 := ⟨hq0, hq1, by norm_num, by linarith⟩
  have hnormq : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1
  have hs_pos : 0 < Real.sqrt (1 - q) := Real.sqrt_pos.mpr h.one_sub_q_pos
  have hs_ne : ((Real.sqrt (1 - q) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  set μ_ang : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 (2 * Real.pi))
  have hnot_ang0 : ¬ Integrable
      (fun θ : ℝ ↦ arikCoonKernel q (polarToComplex (radialPoint q 0, θ)) 0) μ_ang := by
    change ¬ IntegrableOn
      (fun θ : ℝ ↦ arikCoonKernel q (polarToComplex (radialPoint q 0, θ)) 0)
      (Set.Ioc 0 (2 * Real.pi))
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    have hpi_mem : Real.pi / 2 ∈ Set.uIcc 0 (2 * Real.pi) := by
      rw [Set.uIcc_of_le (by positivity)]
      constructor <;> linarith [Real.pi_pos]
    refine not_intervalIntegrable_of_sub_inv_isBigO_punctured ?_ (by positivity) hpi_mem
    let C : ℝ := (2 * Real.exp (‖(q : ℂ)‖ / (1 - ‖(q : ℂ)‖))) ^ 2
    rw [Asymptotics.isBigO_iff]
    refine ⟨C, ?_⟩
    have hnhds : {θ : ℝ | θ ≠ Real.pi / 2 ∧ |θ - Real.pi / 2| < 1} ∈ 𝓝[≠] (Real.pi / 2) := by
      rw [mem_nhdsWithin]
      refine ⟨Metric.ball (Real.pi / 2) 1, Metric.isOpen_ball,
        Metric.mem_ball_self zero_lt_one, fun θ hθ ↦ ⟨hθ.2, by simpa [Real.dist_eq] using hθ.1⟩⟩
    filter_upwards [hnhds] with θ hθ
    have hθ0 : Real.arccos (0 * Real.sqrt (1 - q) / 2) = Real.pi / 2 := by simp [Real.arccos_zero]
    have hr0 : (radialPoint q 0 : ℂ) * ((Real.sqrt (1 - q) : ℝ) : ℂ) = 1 := by
      rw [radialPoint_def, pow_zero, mul_one, Complex.ofReal_inv, inv_mul_cancel₀ hs_ne]
    have hval : arikCoonKernel q (polarToComplex (radialPoint q 0, θ)) 0 =
        (TauCeti.qPochhammerInf (Complex.exp (((θ - Real.pi / 2 : ℝ) : ℂ) * Complex.I)) q *
          TauCeti.qPochhammerInf (Complex.exp (((θ + Real.pi / 2 : ℝ) : ℂ) * Complex.I)) q)⁻¹ := by
      dsimp only [arikCoonKernel]
      rw [hθ0, polarToComplex_def]
      dsimp only
      have h1 : (radialPoint q 0 : ℂ) *
          Complex.exp ((θ : ℂ) * Complex.I) * ((Real.sqrt (1 - q) : ℝ) : ℂ) =
          Complex.exp ((θ : ℂ) * Complex.I) := by rw [mul_right_comm, hr0, one_mul]
      have harg1 : (radialPoint q 0 : ℂ) *
          Complex.exp ((θ : ℂ) * Complex.I) * ((Real.sqrt (1 - q) : ℝ) : ℂ) *
          Complex.exp (-(((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) =
          Complex.exp (((θ - Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
        rw [h1, ← Complex.exp_add]; congr 1; push_cast; ring
      have harg2 : (radialPoint q 0 : ℂ) *
          Complex.exp ((θ : ℂ) * Complex.I) * ((Real.sqrt (1 - q) : ℝ) : ℂ) *
          Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((θ + Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
        rw [h1, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [harg1, harg2]
    rw [hval, norm_inv, norm_inv, norm_mul]
    have hshift := TauCeti.qPochhammerInf_eq_mul_shift hnormq
      (Complex.exp (((θ - Real.pi / 2 : ℝ) : ℂ) * Complex.I))
    have hb1 : ‖TauCeti.qPochhammerInf
        (Complex.exp (((θ - Real.pi / 2 : ℝ) : ℂ) * Complex.I) * (q : ℂ)) q‖ ≤
        2 * Real.exp (‖(q : ℂ)‖ / (1 - ‖(q : ℂ)‖)) := by
      refine norm_qPochhammerInf_unit_le hnormq ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact hnormq.le
    have hb2 : ‖TauCeti.qPochhammerInf
        (Complex.exp (((θ + Real.pi / 2 : ℝ) : ℂ) * Complex.I)) q‖ ≤
        2 * Real.exp (‖(q : ℂ)‖ / (1 - ‖(q : ℂ)‖)) :=
      norm_qPochhammerInf_unit_le hnormq (by rw [Complex.norm_exp_ofReal_mul_I])
    have hden_le : ‖TauCeti.qPochhammerInf
        (Complex.exp (((θ - Real.pi / 2 : ℝ) : ℂ) * Complex.I)) q‖ *
        ‖TauCeti.qPochhammerInf (Complex.exp (((θ + Real.pi / 2 : ℝ) : ℂ) * Complex.I)) q‖ ≤
        |θ - Real.pi / 2| * C := by
      rw [hshift, norm_mul]
      have h1u := norm_one_sub_exp_ofReal_mul_I_le (θ - Real.pi / 2)
      dsimp only [C]
      calc ‖1 - Complex.exp (((θ - Real.pi / 2 : ℝ) : ℂ) * Complex.I)‖ *
            ‖TauCeti.qPochhammerInf
              (Complex.exp (((θ - Real.pi / 2 : ℝ) : ℂ) * Complex.I) * (q : ℂ)) q‖ *
            ‖TauCeti.qPochhammerInf
              (Complex.exp (((θ + Real.pi / 2 : ℝ) : ℂ) * Complex.I)) q‖
          ≤ |θ - Real.pi / 2| * (2 * Real.exp (‖(q : ℂ)‖ / (1 - ‖(q : ℂ)‖))) *
              (2 * Real.exp (‖(q : ℂ)‖ / (1 - ‖(q : ℂ)‖))) := by gcongr
        _ = |θ - Real.pi / 2| * (2 * Real.exp (‖(q : ℂ)‖ / (1 - ‖(q : ℂ)‖))) ^ 2 := by ring
    have hexp_ne : ∀ u : ℝ, 0 < |u| → |u| < 2 * Real.pi →
        1 - Complex.exp ((u : ℂ) * Complex.I) ≠ 0 := by
      intro u hu0 hu2 hzero
      have hexp1 : Complex.exp ((u : ℂ) * Complex.I) = 1 := (sub_eq_zero.mp hzero).symm
      rw [Complex.exp_eq_one_iff] at hexp1
      rcases hexp1 with ⟨m, hm⟩
      have hmul : (u : ℂ) * Complex.I = ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using hm
      have hu_eq : u = 2 * Real.pi * (m : ℝ) := by
        have h1 := congrArg (fun z : ℂ ↦ z * (-Complex.I)) hmul
        simp only [mul_assoc, Complex.I_mul_I, mul_neg, mul_one, neg_neg] at h1
        have h2 := Complex.ofReal_injective h1
        linarith
      rw [hu_eq, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hu0 hu2
      have hm_ne : m ≠ 0 := by intro hm0; subst hm0; simp at hu0
      have habs_m : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
      nlinarith [Real.pi_pos]
    have hden_pos : 0 < ‖TauCeti.qPochhammerInf
        (Complex.exp (((θ - Real.pi / 2 : ℝ) : ℂ) * Complex.I)) q‖ *
        ‖TauCeti.qPochhammerInf (Complex.exp (((θ + Real.pi / 2 : ℝ) : ℂ) * Complex.I)) q‖ := by
      refine mul_pos (norm_pos_iff.mpr ?_) (norm_pos_iff.mpr ?_)
      · rw [hshift]
        refine mul_ne_zero (hexp_ne _ (abs_pos.mpr (sub_ne_zero.mpr hθ.1))
          (by linarith [Real.two_le_pi])) ?_
        refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hnormq ?_
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact hnormq
      · rw [TauCeti.qPochhammerInf_eq_mul_shift hnormq]
        have habs_p : 0 < |θ + Real.pi / 2| ∧ |θ + Real.pi / 2| < 2 * Real.pi := by
          rw [abs_lt] at hθ
          have hp_pos : 0 < θ + Real.pi / 2 := by linarith [Real.two_le_pi]
          rw [abs_of_pos hp_pos]
          exact ⟨hp_pos, by linarith [Real.two_le_pi]⟩
        refine mul_ne_zero (hexp_ne _ habs_p.1 habs_p.2) ?_
        refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hnormq ?_
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact hnormq
    rw [Real.norm_eq_abs]
    calc |θ - Real.pi / 2|⁻¹
        ≤ (‖TauCeti.qPochhammerInf
              (Complex.exp (((θ - Real.pi / 2 : ℝ) : ℂ) * Complex.I)) q‖ *
            ‖TauCeti.qPochhammerInf
              (Complex.exp (((θ + Real.pi / 2 : ℝ) : ℂ) * Complex.I)) q‖ / C)⁻¹ :=
          inv_anti₀ (div_pos hden_pos (by dsimp only [C]; positivity))
            ((div_le_iff₀ (by dsimp only [C]; positivity)).mpr hden_le)
      _ = C * (‖TauCeti.qPochhammerInf
              (Complex.exp (((θ - Real.pi / 2 : ℝ) : ℂ) * Complex.I)) q‖ *
            ‖TauCeti.qPochhammerInf
              (Complex.exp (((θ + Real.pi / 2 : ℝ) : ℂ) * Complex.I)) q‖)⁻¹ := by
          rw [inv_div]; ring
  intro hint
  have hmeas : Measurable fun z : ℂ ↦ arikCoonKernel q z 0 :=
    (((TauCeti.continuous_qPochhammerInf_left hnormq).comp
      ((continuous_id.mul continuous_const).mul continuous_const)).mul
      ((TauCeti.continuous_qPochhammerInf_left hnormq).comp
        ((continuous_id.mul continuous_const).mul continuous_const))).measurable.inv
  classical
  rw [nuMeasure_def] at hint
  have hint1 := (integrable_smul_measure
    (ENNReal.ofReal_pos.mpr (by positivity : 0 < (2 * Real.pi)⁻¹)).ne'
    ENNReal.ofReal_ne_top).mp hint
  rw [integrable_map_measure hmeas.aestronglyMeasurable continuous_polarToComplex.aemeasurable,
    integrable_prod_iff (hmeas.stronglyMeasurable.comp_measurable
      continuous_polarToComplex.measurable).aestronglyMeasurable,
    radialMeasure_def, Measure.ae_sum_iff] at hint1
  have hae0 := hint1.1 0
  rw [ae_iff, smul_apply, smul_eq_mul, mul_eq_zero,
    or_iff_right ((ENNReal.ofReal_pos.mpr (radialWeight_pos h 0)).ne'), ← ae_iff, ae_iff] at hae0
  refine hnot_ang0 (by_contra fun hbad ↦ ?_)
  have hle : (1 : ℝ≥0∞) ≤ Measure.dirac (radialPoint q 0)
        {r | ¬Integrable (fun y ↦ ((fun z ↦ arikCoonKernel q z 0) ∘ polarToComplex) (r, y))
          (volume.restrict (Set.Ioc 0 (2 * Real.pi)))} := by
    calc (1 : ℝ≥0∞) = Measure.dirac (radialPoint q 0) {radialPoint q 0} := by
          simp [Measure.dirac_apply' _ (measurableSet_singleton _)]
      _ ≤ _ := measure_mono fun r hr ↦ by
          simp only [Set.mem_singleton_iff] at hr; subst hr; exact hbad
  rw [hae0] at hle
  exact one_ne_zero (le_antisymm hle zero_le)

end Corollary1

/-! ### Corollary 2: $\alpha = 0$ Arïk--Coon specialization (Eq. (384)) -/

section Corollary2

/-- **Kernel reduction at $\alpha = 0$ (Corollary 2, Eq. (384))**:
for $0 < q < 1$ and $z \in \mathbb{C}_q$,
$$\mathcal{T}(z, \xi) = \frac{1}{(z\sqrt{1-q}\,e^{-i\theta}, z\sqrt{1-q}\,e^{i\theta}; q)_\infty},
\qquad \theta = \arccos\Bigl(\frac{\xi\sqrt{1-q}}{2}\Bigr).$$ -/
theorem bargmannKernel_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : z ∈ diskQ q)
    (ξ : ℝ) : bargmannKernel q 0 z ξ = arikCoonKernel q z ξ := by
  have hnormq : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1
  have hz' := norm_mul_sqrt_one_sub_lt_one_of_mem_diskQ hq1 hz
  let θ : ℝ := Real.arccos (ξ * Real.sqrt (1 - q) / 2)
  have hw_norm : ‖z * ((Real.sqrt (1 - q) : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < 1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hz'
  rw [bargmannKernel_def, arikCoonKernel]; dsimp only; simp only [Complex.ofReal_zero]
  have hphi : QCalculus.phi21
      ((0 : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)))
      (-((0 : ℂ) ^ (1 / 2 : ℂ)) * Complex.exp (-((θ : ℂ) * Complex.I))) (-(0 : ℂ)) q
      (z * ((Real.sqrt (1 - q) : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      (TauCeti.qPochhammerInf
        (z * ((Real.sqrt (1 - q) : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) q)⁻¹ := by
    rw [QCalculus.phi21_eq_tsum, Complex.zero_cpow (by norm_num)]
    simp only [zero_mul, neg_zero, TauCeti.qPochhammer_zero_left, mul_one, one_div_mul_eq_div]
    rw [QCalculus.tsum_inv_qPochhammer_mul_pow hnormq hw_norm, one_div]
  rw [hphi, mul_inv]

/-- **Corollary 2 (Arïk--Coon Bargmann transform at $\alpha = 0$, Eq. (384))**:
for $0 < q < 1$, $\varphi \in L^2(\mathcal{I}_q, \omega_{q,0}(x)\,dx)$, and $z \in \mathbb{C}_q$,
$$\mathcal{B}_0^{(q)}[\varphi](z) =
\int_{\mathcal{I}_q}
\frac{\varphi(\xi)\,\omega_{q,0}(\xi)}
{(z\sqrt{1-q}\,e^{-i\theta}, z\sqrt{1-q}\,e^{i\theta}; q)_\infty}\,d\xi,
\qquad \theta = \arccos\Bigl(\frac{\xi\sqrt{1-q}}{2}\Bigr).$$ -/
theorem bargmannTransform_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (h : IsValidParam q 0 := ⟨hq0, hq1, by norm_num, by linarith⟩)
    (φ : Lp ℂ 2 (orthogMeasure q 0)) {z : ℂ} (hz : z ∈ diskQ q) :
    (bargmannTransform h φ : ℂ → ℂ) z =
      ∫ ξ : ℝ, arikCoonKernel q z ξ * (φ : ℝ → ℂ) ξ ∂(orthogMeasure q 0) := by
  rw [bargmannTransform_eq_integral h φ hz]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by
    dsimp only; rw [bargmannKernel_zero hq0 hq1 hz ξ])

end Corollary2
end Papers.arxiv_2212_13601
