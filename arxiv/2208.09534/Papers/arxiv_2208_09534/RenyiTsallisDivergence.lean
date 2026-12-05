module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bobkov, Gennadiy Chistyakov,
   Friedrich Götze, "Richter's local limit theorem, its refinement, and related results",
   arXiv:2208.09534 (arXiv:2208.09534v2), https://arxiv.org/abs/2208.09534, DOI:
   https://doi.org/10.1007/s10986-023-09598-9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.InformationTheory.Renyi.Monotonicity
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2208_09534.NormalizedSumDensity
public import Papers.arxiv_2208_09534.StronglySubgaussian

import Papers.arxiv_2208_09534.ConvolvedMaxDensity
import TauCeti.Probability.Density

/-!
# Rényi, Kullback–Leibler, Max, and Tsallis Divergences for Normalized Sums

Connects the normalized partial-sum density `normalizedSumDensity X P n` and standard Gaussian
density `gaussianPDFReal 0 1` to the canonical information-theoretic divergences
`InformationTheory.renyiDiv`, `InformationTheory.klDiv`, and `InformationTheory.maxDiv`, and
introduces the infinite-order Tsallis divergence `tsallisDivInf` and restricted supremum
`restrictedTsallisSup`, corresponding to Section 1 (`main.tex` lines 269–316) of S. G. Bobkov,
G. P. Chistyakov, and F. Götze, *Richter's local limit theorem, its refinement, and related
results* (`arXiv:2208.09534v2`), under standard Lean axioms.

## Main declarations

- `normalizedSumLaw_absolutelyContinuous_gaussianReal`,
  `rnDeriv_normalizedSumLaw_gaussianReal_ae_eq`, `llr_normalizedSumLaw_gaussianReal_ae_eq`,
  `integrable_llr_normalizedSumLaw_gaussianReal`: Radon–Nikodym and log-likelihood bridges between
  `normalizedSumLaw X P n` and `gaussianReal 0 1`.
- `renyiDiv_normalizedSumLaw_gaussianReal_eq`, `renyiDiv_normalizedSumLaw_gaussianReal_mono`,
  `klDiv_normalizedSumLaw_gaussianReal_eq`, `maxDiv_normalizedSumLaw_gaussianReal_eq`,
  `tendsto_renyiDiv_normalizedSumLaw_gaussianReal_nhdsLT_one`,
  `tendsto_renyiDiv_normalizedSumLaw_gaussianReal_nhdsGT_one`,
  `tendsto_renyiDiv_normalizedSumLaw_gaussianReal_atTop`: integral and supremum representations,
  monotonicity, $\kappa \to 1$ KL limit, and $\kappa \to \infty$ max-divergence limit.
- `tsallisDivInf`, `restrictedTsallisSup`, `exp_maxDiv_normalizedSumLaw_gaussianReal_eq`:
  infinite-order Tsallis divergence $T_\infty(p_n \Vert \varphi)$, restricted supremum over
  $[-r, r]$, and exact exponential relation $\exp(D_\infty(p_n \Vert \varphi)) = 1 + T_\infty$.
- `stdUniformLaw_normalizedSumDensity_eq_zero_of_lt_abs`, `stdUniformLaw_abs_rel_err_eq_one`:
  compact-support phenomenon explaining why absolute values cannot be placed inside $T_\infty$.

## Source correspondence

- `main.tex`, Section 1 (lines 269–316):
  - Rényi divergence $D_\kappa(p_n \Vert \varphi)$ and monotonicity (lines 272–281):
    `renyiDiv_normalizedSumLaw_gaussianReal_eq`, `renyiDiv_normalizedSumLaw_gaussianReal_mono`.
  - Kullback–Leibler limit $\kappa \to 1$ (lines 283–288):
    `klDiv_normalizedSumLaw_gaussianReal_eq`,
    `tendsto_renyiDiv_normalizedSumLaw_gaussianReal_nhdsLT_one`,
    `tendsto_renyiDiv_normalizedSumLaw_gaussianReal_nhdsGT_one`.
  - Infinite-order limit $D_\infty$ and Tsallis distance $T_\infty$ (lines 296–306):
    `tendsto_renyiDiv_normalizedSumLaw_gaussianReal_atTop`,
    `maxDiv_normalizedSumLaw_gaussianReal_eq`, `tsallisDivInf`,
    `exp_maxDiv_normalizedSumLaw_gaussianReal_eq`.
  - Compact-support remark on omitting absolute values (lines 307–308):
    `stdUniformLaw_normalizedSumDensity_eq_zero_of_lt_abs`, `stdUniformLaw_abs_rel_err_eq_one`.
  - Restricted Tsallis supremum over growing intervals $|x| \le r$ (lines 310–316):
    `restrictedTsallisSup`, `restrictedTsallisSup_le_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_09534

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Radon–Nikodym, log-likelihood, and integrability bridges to `gaussianReal 0 1` -/

section RadonNikodymBridge

/-- For all `2 * n₀ ≤ n`, `normalizedSumLaw X P n` is absolutely continuous with respect to
`gaussianReal 0 1`. -/
theorem normalizedSumLaw_absolutelyContinuous_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {n₀ n : ℕ}
    {M : ℝ} (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M)
    (hn : 2 * n₀ ≤ n) :
    normalizedSumLaw X P n ≪ gaussianReal 0 1 := by
  have hac_vol : normalizedSumLaw X P n ≪ volume := by
    rw [eq_withDensity_normalizedSumDensity hX hM hn]
    exact withDensity_absolutelyContinuous _ _
  exact hac_vol.trans (gaussianReal_absolutelyContinuous' 0 one_ne_zero)

/-- Lebesgue-a.e. Radon–Nikodym derivative of `normalizedSumLaw X P n` with respect to
`gaussianReal 0 1` equals `ENNReal.ofReal (normalizedSumDensity X P n x / gaussianPDFReal 0 1 x)`.
-/
theorem rnDeriv_normalizedSumLaw_gaussianReal_ae_eq_volume {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {n₀ n : ℕ}
    {M : ℝ} (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M)
    (hn : 2 * n₀ ≤ n) :
    (normalizedSumLaw X P n).rnDeriv (gaussianReal 0 1) =ᵐ[volume]
      fun x : ℝ ↦ ENNReal.ofReal (normalizedSumDensity X P n x / gaussianPDFReal 0 1 x) := by
  have := isProbabilityMeasure_normalizedSumLaw hX n
  have hg_meas : AEMeasurable (gaussianPDF 0 1) volume :=
    (measurable_gaussianPDF 0 1).aemeasurable
  have hg_ne0 : ∀ᵐ x ∂(volume : Measure ℝ), gaussianPDF 0 1 x ≠ 0 :=
    ae_of_all _ fun x ↦ (gaussianPDF_pos 0 one_ne_zero x).ne'
  have hg_top : ∀ᵐ x ∂(volume : Measure ℝ), gaussianPDF 0 1 x ≠ ∞ :=
    ae_of_all _ fun _ ↦ gaussianPDF_ne_top
  have hrn_right : (normalizedSumLaw X P n).rnDeriv (gaussianReal 0 1) =ᵐ[volume]
      fun x : ℝ ↦ (gaussianPDF 0 1 x)⁻¹ * (normalizedSumLaw X P n).rnDeriv volume x := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
    exact Measure.rnDeriv_withDensity_right (normalizedSumLaw X P n) volume hg_meas hg_ne0 hg_top
  have hrn_left : (normalizedSumLaw X P n).rnDeriv volume =ᵐ[volume]
      fun x : ℝ ↦ ENNReal.ofReal (normalizedSumDensity X P n x) := by
    rw [eq_withDensity_normalizedSumDensity hX hM hn]
    exact Measure.rnDeriv_withDensity volume
      (continuous_normalizedSumDensity hX n).measurable.ennreal_ofReal
  filter_upwards [hrn_right, hrn_left] with x hx1 hx2
  rw [hx1, hx2, gaussianPDF_def]
  have hφ_pos : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
  rw [mul_comm, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos hφ_pos]

/-- `gaussianReal 0 1`-a.e. Radon–Nikodym derivative of `normalizedSumLaw X P n` with respect to
`gaussianReal 0 1`. -/
theorem rnDeriv_normalizedSumLaw_gaussianReal_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {n₀ n : ℕ}
    {M : ℝ} (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M)
    (hn : 2 * n₀ ≤ n) :
    (normalizedSumLaw X P n).rnDeriv (gaussianReal 0 1) =ᵐ[gaussianReal 0 1]
      fun x : ℝ ↦ ENNReal.ofReal (normalizedSumDensity X P n x / gaussianPDFReal 0 1 x) :=
  (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le
    (rnDeriv_normalizedSumLaw_gaussianReal_ae_eq_volume hX hM hn)

/-- Lebesgue-a.e. identification of the log-likelihood ratio `llr` with
`Real.log (p_n x / φ x)`. -/
theorem llr_normalizedSumLaw_gaussianReal_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {n₀ n : ℕ} {M : ℝ}
    (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M) (hn : 2 * n₀ ≤ n) :
    llr (normalizedSumLaw X P n) (gaussianReal 0 1) =ᵐ[volume]
      fun x : ℝ ↦ Real.log (normalizedSumDensity X P n x / gaussianPDFReal 0 1 x) := by
  filter_upwards [rnDeriv_normalizedSumLaw_gaussianReal_ae_eq_volume hX hM hn] with x hx
  have hnn : 0 ≤ normalizedSumDensity X P n x / gaussianPDFReal 0 1 x :=
    div_nonneg (normalizedSumDensity_nonneg hX n x) (gaussianPDFReal_nonneg 0 1 x)
  rw [llr_def]
  dsimp only
  rw [hx, ENNReal.toReal_ofReal hnn]

/-- Finite second moment and bounded $Z_{n_0}$ density ensure integrability of the log-likelihood
ratio `llr (normalizedSumLaw X P n) (gaussianReal 0 1)` for all $n \ge 2 n_0$, hence finite KL
divergence. -/
theorem integrable_llr_normalizedSumLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) {n₀ n : ℕ} {M : ℝ}
    (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M) (hn : 2 * n₀ ≤ n) :
    Integrable (llr (normalizedSumLaw X P n) (gaussianReal 0 1)) (normalizedSumLaw X P n) ∧
      klDiv (normalizedSumLaw X P n) (gaussianReal 0 1) ≠ ∞ := by
  have := isProbabilityMeasure_normalizedSumLaw hX.aemeasurable n
  have := isProbabilityMeasure_normalizedSumLaw hX.aemeasurable n₀
  have hn₀ := pos_of_maxDensity_normalizedSumLaw_le hM
  have hac := normalizedSumLaw_absolutelyContinuous_gaussianReal hX.aemeasurable hM hn
  have hac₀ := (Measure.maxDensity_le_iff ENNReal.ofReal_ne_top).mp hM
  have hM_pos : 0 < M := pos_of_rnDeriv_ae_le hac₀.1 hac₀.2
  have hsq_mem : MemLp id 2 (normalizedSumLaw X P n) := by
    obtain ⟨P', Xseq, hP', hindep, _, hident, hmem⟩ := canonical_iid_seq hX
    have hlaw := hasLaw_normalizedSum (P := P) (P' := P') hindep hident n
    have hsum_mem : MemLp (normalizedSum Xseq n) 2 P' := by
      have hfun : normalizedSum Xseq n = (Real.sqrt n)⁻¹ • (∑ k ∈ Finset.range n, Xseq k) := by
        ext ω; simp [normalizedSum_def, div_eq_inv_mul]
      rw [hfun]; exact (memLp_finsetSum' (Finset.range n) fun k _ ↦ hmem k).const_smul _
    rw [← hlaw.map_eq]
    exact (memLp_map_measure_iff aestronglyMeasurable_id hlaw.aemeasurable).mpr hsum_mem
  have hint_sq_mu : Integrable (fun x : ℝ ↦ x ^ 2) (normalizedSumLaw X P n) := hsq_mem.integrable_sq
  have hint_sq_vol : Integrable (fun x : ℝ ↦ normalizedSumDensity X P n x * x ^ 2) volume := by
    have h1 := hint_sq_mu
    rw [eq_withDensity_normalizedSumDensity hX.aemeasurable hM hn,
      integrable_withDensity_ofReal_iff
        (continuous_normalizedSumDensity hX.aemeasurable n).measurable.aemeasurable
        (ae_of_all _ (normalizedSumDensity_nonneg hX.aemeasurable n))] at h1
    simpa [smul_eq_mul] using h1
  have hint_pn_vol : Integrable (normalizedSumDensity X P n) volume := by
    have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (normalizedSumLaw X P n) := integrable_const 1
    rw [eq_withDensity_normalizedSumDensity hX.aemeasurable hM hn,
      integrable_withDensity_ofReal_iff
        (continuous_normalizedSumDensity hX.aemeasurable n).measurable.aemeasurable
        (ae_of_all _ (normalizedSumDensity_nonneg hX.aemeasurable n))] at h1
    simpa [smul_eq_mul] using h1
  set C₀ : ℝ := max (Real.log (Real.sqrt 3 * M * Real.sqrt (2 * Real.pi))) 0
  have hC₀_nn : 0 ≤ C₀ := le_max_right _ _
  let dom : ℝ → ℝ := fun x ↦
    gaussianPDFReal 0 1 x + normalizedSumDensity X P n x * (C₀ + x ^ 2 / 2)
  have hdom_int : Integrable dom volume :=
    (integrable_gaussianPDFReal 0 1).add
      ((hint_pn_vol.const_mul C₀).add (hint_sq_vol.div_const 2) |>.congr
        (ae_of_all _ fun x ↦ by simp only [Pi.add_apply]; ring))
  have hint_prod : Integrable
      (fun x : ℝ ↦ ((normalizedSumLaw X P n).rnDeriv (gaussianReal 0 1) x).toReal *
        Real.log ((normalizedSumLaw X P n).rnDeriv (gaussianReal 0 1) x).toReal)
      (gaussianReal 0 1) := by
    have hcongr : (fun x : ℝ ↦
        ((normalizedSumLaw X P n).rnDeriv (gaussianReal 0 1) x).toReal *
          Real.log ((normalizedSumLaw X P n).rnDeriv (gaussianReal 0 1) x).toReal)
        =ᵐ[gaussianReal 0 1]
      fun x : ℝ ↦ (normalizedSumDensity X P n x / gaussianPDFReal 0 1 x) *
        Real.log (normalizedSumDensity X P n x / gaussianPDFReal 0 1 x) := by
      filter_upwards [rnDeriv_normalizedSumLaw_gaussianReal_ae_eq hX.aemeasurable hM hn] with x hx
      have hnn : 0 ≤ normalizedSumDensity X P n x / gaussianPDFReal 0 1 x :=
        div_nonneg (normalizedSumDensity_nonneg hX.aemeasurable n x)
          (gaussianPDFReal_nonneg 0 1 x)
      rw [hx, ENNReal.toReal_ofReal hnn]
    have hg_pdf : gaussianPDF 0 1 = fun x : ℝ ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x) := by
      ext x; rw [gaussianPDF_def]
    rw [integrable_congr hcongr, gaussianReal_of_var_ne_zero 0 one_ne_zero, hg_pdf,
      integrable_withDensity_ofReal_iff (measurable_gaussianPDFReal 0 1).aemeasurable
        (ae_of_all _ (gaussianPDFReal_nonneg 0 1))]
    refine hdom_int.mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · have hc' : Continuous (fun x : ℝ ↦ gaussianPDFReal 0 1 x *
          ((normalizedSumDensity X P n x / gaussianPDFReal 0 1 x) *
            Real.log (normalizedSumDensity X P n x / gaussianPDFReal 0 1 x))) := by
        have hg : Continuous (gaussianPDFReal 0 1) := by
          rw [gaussianPDFReal_def 0 1]; fun_prop
        have hp := continuous_normalizedSumDensity hX.aemeasurable n
        have hq : Continuous (fun x : ℝ ↦
            normalizedSumDensity X P n x / gaussianPDFReal 0 1 x) :=
          hp.div hg fun y ↦ (gaussianPDFReal_pos 0 1 y one_ne_zero).ne'
        exact hg.mul (Real.continuous_mul_log.comp hq)
      simpa [smul_eq_mul] using hc'.aestronglyMeasurable
    · set p := normalizedSumDensity X P n x
      set φ := gaussianPDFReal 0 1 x
      set u := p / φ
      have hp_nn : 0 ≤ p := normalizedSumDensity_nonneg hX.aemeasurable n x
      have hφ_pos : 0 < φ := gaussianPDFReal_pos 0 1 x one_ne_zero
      have hu_nn : 0 ≤ u := div_nonneg hp_nn hφ_pos.le
      rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hφ_pos]
      have hmul_eq : φ * u = p := mul_div_cancel₀ p hφ_pos.ne'
      rcases le_or_gt u 1 with hu1 | hu1
      · have hlog_np : Real.log u ≤ 0 := Real.log_nonpos hu_nn hu1
        have hkl := klFun_nonneg hu_nn
        rw [klFun_apply] at hkl
        have habs_ul : |u * Real.log u| = -(u * Real.log u) :=
          abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hu_nn hlog_np)
        have h1 : φ * |u * Real.log u| ≤ φ := by
          rw [habs_ul]
          calc φ * -(u * Real.log u) ≤ φ * (1 - u) :=
                mul_le_mul_of_nonneg_left (by linarith) hφ_pos.le
            _ ≤ φ * 1 := mul_le_mul_of_nonneg_left (by linarith) hφ_pos.le
            _ = φ := mul_one φ
        have h2 : 0 ≤ p * (C₀ + x ^ 2 / 2) := by positivity
        dsimp only [dom]
        linarith
      · have hlog_nn : 0 ≤ Real.log u := (Real.log_pos hu1).le
        have hu_le : u ≤ Real.sqrt 3 * M * Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2) := by
          have hp_le := normalizedSumDensity_le_sqrt_three_mul hX.aemeasurable hM hn x
          have hφ_inv : φ⁻¹ = Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2) := by
            dsimp only [φ]
            rw [gaussianPDFReal_def]
            simp only [sub_zero, NNReal.coe_one, mul_one]
            rw [mul_inv, inv_inv, show -x ^ 2 / (2 : ℝ) = -(x ^ 2 / 2) by ring, Real.exp_neg,
              inv_inv]
          dsimp only [u]
          rw [div_eq_mul_inv, hφ_inv]
          exact (mul_le_mul_of_nonneg_right hp_le (by positivity)).trans_eq (by ring)
        have hlog_le : Real.log u ≤ C₀ + x ^ 2 / 2 := by
          have hpos_c : 0 < Real.sqrt 3 * M * Real.sqrt (2 * Real.pi) := by positivity
          have hpos_u : 0 < u := zero_lt_one.trans hu1
          calc Real.log u
              ≤ Real.log (Real.sqrt 3 * M * Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2)) :=
                Real.log_le_log hpos_u hu_le
            _ = Real.log (Real.sqrt 3 * M * Real.sqrt (2 * Real.pi)) + x ^ 2 / 2 := by
                rw [Real.log_mul hpos_c.ne' (Real.exp_pos _).ne', Real.log_exp]
            _ ≤ C₀ + x ^ 2 / 2 := add_le_add_left (le_max_left _ _) _
        have habs_ul : |u * Real.log u| = u * Real.log u :=
          abs_of_nonneg (mul_nonneg hu_nn hlog_nn)
        rw [habs_ul, ← mul_assoc, hmul_eq]
        dsimp only [dom]
        linarith [mul_le_mul_of_nonneg_left hlog_le hp_nn]
  have hint_llr : Integrable (llr (normalizedSumLaw X P n) (gaussianReal 0 1))
      (normalizedSumLaw X P n) :=
    (integrable_rnDeriv_mul_log_iff hac).mp hint_prod
  exact ⟨hint_llr, klDiv_ne_top hac hint_llr⟩

end RadonNikodymBridge

/-! ### Rényi, Kullback–Leibler, max, and Tsallis divergences (`main.tex` lines 269–316) -/

section Divergences

/-- **Rényi divergence representation** (`main.tex` lines 276–278): for $\kappa > 0$,
$\kappa \ne 1$, and $n \ge 2 n_0$,
$D_\kappa(p_n \Vert \varphi) = \big((\kappa - 1)^{-1} \log \int_{\mathbb{R}}
(p_n(x) / \varphi(x))^\kappa \varphi(x)\,dx\big)^+$. -/
theorem renyiDiv_normalizedSumLaw_gaussianReal_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {n₀ n : ℕ} {M κ : ℝ}
    (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M) (hn : 2 * n₀ ≤ n)
    (hκ₀ : 0 < κ) (hκ₁ : κ ≠ 1) :
    renyiDiv (ENNReal.ofReal κ) (normalizedSumLaw X P n) (gaussianReal 0 1) =
      (((κ - 1)⁻¹ : ℝ) * ENNReal.log (∫⁻ x : ℝ,
        ENNReal.ofReal ((normalizedSumDensity X P n x / gaussianPDFReal 0 1 x) ^ κ *
          gaussianPDFReal 0 1 x))).toENNReal := by
  have hac := normalizedSumLaw_absolutelyContinuous_gaussianReal hX hM hn
  rw [renyiDiv_ofReal hκ₀ hκ₁, hellingerIntegral_of_pos_of_ac hκ₀ hac]
  have hcongr1 : (fun x : ℝ ↦ ((normalizedSumLaw X P n).rnDeriv (gaussianReal 0 1) x) ^ κ)
      =ᵐ[gaussianReal 0 1]
      fun x : ℝ ↦ ENNReal.ofReal ((normalizedSumDensity X P n x / gaussianPDFReal 0 1 x) ^ κ) := by
    filter_upwards [rnDeriv_normalizedSumLaw_gaussianReal_ae_eq hX hM hn] with x hx
    have hnn : 0 ≤ normalizedSumDensity X P n x / gaussianPDFReal 0 1 x :=
      div_nonneg (normalizedSumDensity_nonneg hX n x) (gaussianPDFReal_nonneg 0 1 x)
    rw [hx, ENNReal.ofReal_rpow_of_nonneg hnn hκ₀.le]
  rw [lintegral_congr_ae hcongr1, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1)]
  · congr 3
    refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.mul_apply]
    rw [gaussianPDF_def, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x), mul_comm]
  · exact ((continuous_normalizedSumDensity hX n).measurable.div
      (measurable_gaussianPDFReal 0 1)).pow_const κ |>.ennreal_ofReal

/-- Monotonicity of $D_\kappa(p_n \Vert \varphi)$ in the extended order $\kappa \in [0, \infty]$. -/
theorem renyiDiv_normalizedSumLaw_gaussianReal_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (n : ℕ) :
    Monotone (fun κ : ℝ≥0∞ ↦ renyiDiv κ (normalizedSumLaw X P n) (gaussianReal 0 1)) := by
  have := isProbabilityMeasure_normalizedSumLaw hX n
  exact renyiDiv_mono

/-- **Kullback–Leibler divergence formula** (`main.tex` lines 286–288): under `MemLp X 2 P`,
bounded $Z_{n_0}$ density, and $n \ge 2 n_0$,
$D(p_n \Vert \varphi) = \int p_n(x) \log(p_n(x) / \varphi(x))\,dx$. -/
theorem klDiv_normalizedSumLaw_gaussianReal_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) {n₀ n : ℕ} {M : ℝ}
    (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M) (hn : 2 * n₀ ≤ n) :
    renyiDiv 1 (normalizedSumLaw X P n) (gaussianReal 0 1) =
        klDiv (normalizedSumLaw X P n) (gaussianReal 0 1) ∧
      klDiv (normalizedSumLaw X P n) (gaussianReal 0 1) = ENNReal.ofReal (∫ x : ℝ,
        normalizedSumDensity X P n x *
          Real.log (normalizedSumDensity X P n x / gaussianPDFReal 0 1 x)) := by
  have := isProbabilityMeasure_normalizedSumLaw hX.aemeasurable n
  have hac := normalizedSumLaw_absolutelyContinuous_gaussianReal hX.aemeasurable hM hn
  have hint := (integrable_llr_normalizedSumLaw_gaussianReal hX hM hn).1
  refine ⟨renyiDiv_one _ _, ?_⟩
  rw [klDiv_of_ac_of_integrable hac hint, measureReal_def, measureReal_def, measure_univ,
    measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
  congr 1
  have hwd := eq_withDensity_normalizedSumDensity hX.aemeasurable hM hn
  have hcongr : ∫ x : ℝ, llr (normalizedSumLaw X P n) (gaussianReal 0 1) x
      ∂(normalizedSumLaw X P n) =
      ∫ x : ℝ, Real.log (normalizedSumDensity X P n x / gaussianPDFReal 0 1 x)
        ∂(normalizedSumLaw X P n) := by
    refine integral_congr_ae ?_
    have hac_vol : normalizedSumLaw X P n ≪ volume := by
      rw [hwd]; exact withDensity_absolutelyContinuous _ _
    exact hac_vol.ae_le (llr_normalizedSumLaw_gaussianReal_ae_eq hX.aemeasurable hM hn)
  rw [hcongr, hwd, integral_withDensity_ofReal
    (continuous_normalizedSumDensity hX.aemeasurable n).measurable.aemeasurable
    (ae_of_all _ (normalizedSumDensity_nonneg hX.aemeasurable n))]
  simp_rw [smul_eq_mul]

/-- Left limit $\lim_{\kappa \uparrow 1} D_\kappa(p_n \Vert \varphi) = D(p_n \Vert \varphi)$. -/
theorem tendsto_renyiDiv_normalizedSumLaw_gaussianReal_nhdsLT_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (n : ℕ) :
    Tendsto (fun κ : ℝ ↦ renyiDiv (ENNReal.ofReal κ) (normalizedSumLaw X P n) (gaussianReal 0 1))
      (nhdsWithin 1 (Set.Iio 1)) (𝓝 (klDiv (normalizedSumLaw X P n) (gaussianReal 0 1))) := by
  have := isProbabilityMeasure_normalizedSumLaw hX n
  exact tendsto_renyiDiv_ofReal_nhdsLT_one

/-- Right limit $\lim_{\kappa \downarrow 1} D_\kappa(p_n \Vert \varphi) = D(p_n \Vert \varphi)$
whenever $D_{\kappa_0}(p_n \Vert \varphi) < \infty$ for some $\kappa_0 > 1$. -/
theorem tendsto_renyiDiv_normalizedSumLaw_gaussianReal_nhdsGT_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (n : ℕ)
    {κ₀ : ℝ} (hκ₀ : 1 < κ₀)
    (hfin : renyiDiv (ENNReal.ofReal κ₀) (normalizedSumLaw X P n) (gaussianReal 0 1) ≠ ∞) :
    Tendsto (fun κ : ℝ ↦ renyiDiv (ENNReal.ofReal κ) (normalizedSumLaw X P n) (gaussianReal 0 1))
      (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (klDiv (normalizedSumLaw X P n) (gaussianReal 0 1))) := by
  have := isProbabilityMeasure_normalizedSumLaw hX n
  exact tendsto_renyiDiv_ofReal_nhdsGT_one hκ₀ hfin

/-- Infinite-order limit $\lim_{\kappa \to \infty} D_\kappa(p_n \Vert \varphi) =
D_\infty(p_n \Vert \varphi)$ (`main.tex` lines 296–299). -/
theorem tendsto_renyiDiv_normalizedSumLaw_gaussianReal_atTop {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (n : ℕ) :
    Tendsto (fun κ : ℝ ↦ renyiDiv (ENNReal.ofReal κ) (normalizedSumLaw X P n) (gaussianReal 0 1))
      atTop (𝓝 (maxDiv (normalizedSumLaw X P n) (gaussianReal 0 1))) := by
  have := isProbabilityMeasure_normalizedSumLaw hX n
  exact tendsto_renyiDiv_ofReal_atTop

/-- **Max-divergence supremum formula** (`main.tex` lines 298–300): for $n \ge 2 n_0$,
$D_\infty(p_n \Vert \varphi) = \big(\log \sup_{x \in \mathbb{R}} (p_n(x) / \varphi(x))\big)^+$. -/
theorem maxDiv_normalizedSumLaw_gaussianReal_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {n₀ n : ℕ} {M : ℝ}
    (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M) (hn : 2 * n₀ ≤ n) :
    maxDiv (normalizedSumLaw X P n) (gaussianReal 0 1) =
      (ENNReal.log (⨆ x : ℝ,
        ENNReal.ofReal (normalizedSumDensity X P n x / gaussianPDFReal 0 1 x))).toENNReal := by
  have hac := normalizedSumLaw_absolutelyContinuous_gaussianReal hX hM hn
  rw [maxDiv_of_ac hac]
  congr 2
  set g : ℝ → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (normalizedSumDensity X P n x / gaussianPDFReal 0 1 x)
  have hg_cont : Continuous g := by
    have hφ : Continuous (gaussianPDFReal 0 1) := by rw [gaussianPDFReal_def 0 1]; fun_prop
    have hp := continuous_normalizedSumDensity hX n
    exact ENNReal.continuous_ofReal.comp
      (hp.div hφ fun y ↦ (gaussianPDFReal_pos 0 1 y one_ne_zero).ne')
  have hcongr : essSup ((normalizedSumLaw X P n).rnDeriv (gaussianReal 0 1)) (gaussianReal 0 1) =
      essSup g (gaussianReal 0 1) :=
    essSup_congr_ae (rnDeriv_normalizedSumLaw_gaussianReal_ae_eq hX hM hn)
  rw [hcongr]
  refine le_antisymm essSup_le_iSup (iSup_le fun x ↦ ?_)
  by_contra! hlt
  have hopen : IsOpen {y : ℝ | essSup g (gaussianReal 0 1) < g y} :=
    isOpen_lt continuous_const hg_cont
  have hvol_pos : 0 < volume {y : ℝ | essSup g (gaussianReal 0 1) < g y} :=
    hopen.measure_pos volume ⟨x, hlt⟩
  have hnu_pos : 0 < (gaussianReal 0 1) {y : ℝ | essSup g (gaussianReal 0 1) < g y} := by
    by_contra hzero
    rw [not_lt, nonpos_iff_eq_zero] at hzero
    exact hvol_pos.ne' (gaussianReal_absolutelyContinuous' 0 one_ne_zero hzero)
  have hnu_zero : (gaussianReal 0 1) {y : ℝ | essSup g (gaussianReal 0 1) < g y} = 0 := by
    simpa only [not_le] using ae_iff.mp (ENNReal.ae_le_essSup g (μ := gaussianReal 0 1))
  exact hnu_pos.ne' hnu_zero

/-- The infinite-order Tsallis divergence $T_\infty(p_n \Vert \varphi) =
\sup_{x \in \mathbb{R}} \frac{p_n(x) - \varphi(x)}{\varphi(x)}$ taking values in `EReal`. -/
noncomputable def tsallisDivInf {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    (n : ℕ) : EReal :=
  ⨆ x : ℝ,
    (((normalizedSumDensity X P n x - gaussianPDFReal 0 1 x) / gaussianPDFReal 0 1 x : ℝ) : EReal)

/-- Definitional unfolding of `tsallisDivInf`. -/
theorem tsallisDivInf_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) (n : ℕ) :
    tsallisDivInf X P n = ⨆ x : ℝ, (((normalizedSumDensity X P n x - gaussianPDFReal 0 1 x) /
      gaussianPDFReal 0 1 x : ℝ) : EReal) := by
  rw [tsallisDivInf]

/-- Because both `p_n` and `φ` integrate to `1`, the supremum ratio `⨆ x, ofReal (p_n x / φ x)`
is at least `1` (hence `0 ≤ tsallisDivInf X P n`). -/
theorem one_le_iSup_normalizedSumDensity_div_gaussianPDFReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {n₀ n : ℕ}
    {M : ℝ} (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M)
    (hn : 2 * n₀ ≤ n) :
    1 ≤ ⨆ x : ℝ, ENNReal.ofReal (normalizedSumDensity X P n x / gaussianPDFReal 0 1 x) := by
  have := isProbabilityMeasure_normalizedSumLaw hX n
  by_contra! hlt
  set S : ℝ≥0∞ := ⨆ x : ℝ, ENNReal.ofReal (normalizedSumDensity X P n x / gaussianPDFReal 0 1 x)
  have hS_top : S ≠ ∞ := (hlt.trans ENNReal.one_lt_top).ne
  have hS_lt1 : S.toReal < 1 := ENNReal.toReal_lt_of_lt_ofReal (by simpa using hlt)
  have hle : ∀ x : ℝ, normalizedSumDensity X P n x ≤ S.toReal * gaussianPDFReal 0 1 x := fun x ↦ by
    have h1 : ENNReal.ofReal (normalizedSumDensity X P n x / gaussianPDFReal 0 1 x) ≤ S :=
      le_iSup (fun y : ℝ ↦ ENNReal.ofReal (normalizedSumDensity X P n y / gaussianPDFReal 0 1 y)) x
    have h2 : normalizedSumDensity X P n x / gaussianPDFReal 0 1 x ≤ S.toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hS_top).mp h1
    exact (div_le_iff₀ (gaussianPDFReal_pos 0 1 x one_ne_zero)).mp h2
  have hint_pn : Integrable (normalizedSumDensity X P n) volume := by
    have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (normalizedSumLaw X P n) := integrable_const 1
    rw [eq_withDensity_normalizedSumDensity hX hM hn,
      integrable_withDensity_ofReal_iff
        (continuous_normalizedSumDensity hX n).measurable.aemeasurable
        (ae_of_all _ (normalizedSumDensity_nonneg hX n))] at h1
    simpa [smul_eq_mul] using h1
  have hmass_pn : ∫ x : ℝ, normalizedSumDensity X P n x = 1 := by
    have h := integral_const (1 : ℝ) (μ := normalizedSumLaw X P n)
    rw [probReal_univ, one_smul] at h
    rw [eq_withDensity_normalizedSumDensity hX hM hn,
      integral_withDensity_ofReal
        (continuous_normalizedSumDensity hX n).measurable.aemeasurable
        (ae_of_all _ (normalizedSumDensity_nonneg hX n))] at h
    simpa [smul_eq_mul] using h
  have hint_int : ∫ x : ℝ, normalizedSumDensity X P n x ≤
      ∫ x : ℝ, S.toReal * gaussianPDFReal 0 1 x :=
    integral_mono hint_pn ((integrable_gaussianPDFReal 0 1).const_mul S.toReal) hle
  rw [hmass_pn, integral_const_mul, integral_gaussianPDFReal_eq_one 0 one_ne_zero,
    mul_one] at hint_int
  linarith

/-- Exponential equivalence between `maxDiv` and `tsallisDivInf` (`main.tex` lines 298–306):
`EReal.exp (maxDiv (normalizedSumLaw X P n) (gaussianReal 0 1) : EReal) = 1 + tsallisDivInf X P n`
(and `0 ≤ tsallisDivInf X P n`). -/
theorem exp_maxDiv_normalizedSumLaw_gaussianReal_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {n₀ n : ℕ}
    {M : ℝ} (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M) (hn : 2 * n₀ ≤ n) :
    0 ≤ tsallisDivInf X P n ∧
      (EReal.exp (maxDiv (normalizedSumLaw X P n) (gaussianReal 0 1) : EReal) : EReal) =
        1 + tsallisDivInf X P n := by
  set S : ℝ≥0∞ := ⨆ x : ℝ, ENNReal.ofReal (normalizedSumDensity X P n x / gaussianPDFReal 0 1 x)
  have h1_le_S : 1 ≤ S := one_le_iSup_normalizedSumDensity_div_gaussianPDFReal hX hM hn
  have hlog_nn : 0 ≤ ENNReal.log S := by
    simpa using ENNReal.log_monotone h1_le_S
  have hmax : maxDiv (normalizedSumLaw X P n) (gaussianReal 0 1) = (ENNReal.log S).toENNReal :=
    maxDiv_normalizedSumLaw_gaussianReal_eq hX hM hn
  have hcoe : ((ENNReal.log S).toENNReal : EReal) = ENNReal.log S :=
    EReal.coe_toENNReal hlog_nn
  have hexp_eq : (EReal.exp (maxDiv (normalizedSumLaw X P n) (gaussianReal 0 1) : EReal) : EReal) =
      (S : EReal) := by
    rw [hmax, hcoe, ENNReal.exp_log]
  have hS_eq : (S : EReal) = 1 + tsallisDivInf X P n := by
    have hpt : ∀ x : ℝ, ((ENNReal.ofReal (normalizedSumDensity X P n x / gaussianPDFReal 0 1 x) :
        ℝ≥0∞) : EReal) =
        (1 : EReal) + (((normalizedSumDensity X P n x - gaussianPDFReal 0 1 x) /
          gaussianPDFReal 0 1 x : ℝ) : EReal) := fun x ↦ by
      have hnn : 0 ≤ normalizedSumDensity X P n x / gaussianPDFReal 0 1 x :=
        div_nonneg (normalizedSumDensity_nonneg hX n x) (gaussianPDFReal_nonneg 0 1 x)
      rw [EReal.coe_ennreal_ofReal, max_eq_left hnn, ← EReal.coe_one, ← EReal.coe_add]
      congr 1
      have hφ_ne : gaussianPDFReal 0 1 x ≠ 0 := (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
      field_simp [hφ_ne]; ring
    have hS_ereal : (S : EReal) = ⨆ x : ℝ,
        ((ENNReal.ofReal (normalizedSumDensity X P n x / gaussianPDFReal 0 1 x) : ℝ≥0∞) :
          EReal) := by
      refine le_antisymm ?_ (iSup_le fun x ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mpr
        (le_iSup (fun y : ℝ ↦
          ENNReal.ofReal (normalizedSumDensity X P n y / gaussianPDFReal 0 1 y)) x))
      have hB_nn : (0 : EReal) ≤ ⨆ x : ℝ,
          ((ENNReal.ofReal (normalizedSumDensity X P n x / gaussianPDFReal 0 1 x) : ℝ≥0∞) :
            EReal) :=
        le_trans (EReal.coe_ennreal_nonneg _)
          (le_iSup (fun y : ℝ ↦
            ((ENNReal.ofReal (normalizedSumDensity X P n y / gaussianPDFReal 0 1 y) : ℝ≥0∞) :
              EReal)) 0)
      rw [← EReal.coe_toENNReal hB_nn, EReal.coe_ennreal_le_coe_ennreal_iff]
      refine iSup_le fun x ↦ ?_
      rw [← EReal.toENNReal_coe (x :=
        ENNReal.ofReal (normalizedSumDensity X P n x / gaussianPDFReal 0 1 x))]
      exact EReal.toENNReal_le_toENNReal (le_iSup (fun y : ℝ ↦
        ((ENNReal.ofReal (normalizedSumDensity X P n y / gaussianPDFReal 0 1 y) :
          ℝ≥0∞) : EReal)) x)
    rw [hS_ereal]
    simp_rw [hpt]
    have h1b : (1 : EReal) ≠ ⊥ := EReal.coe_one ▸ EReal.coe_ne_bot 1
    have h1t : (1 : EReal) ≠ ⊤ := EReal.coe_one ▸ EReal.coe_ne_top 1
    have hadd_iSup : (⨆ x : ℝ, (1 : EReal) + (((normalizedSumDensity X P n x -
        gaussianPDFReal 0 1 x) / gaussianPDFReal 0 1 x : ℝ) : EReal)) =
        (1 : EReal) + tsallisDivInf X P n := by
      rw [tsallisDivInf_def]
      refine le_antisymm ?_ ?_
      · refine iSup_le fun x ↦ ?_
        rw [add_comm (1 : EReal), add_comm (1 : EReal)]
        exact add_le_add_left (le_iSup (fun y : ℝ ↦
          (((normalizedSumDensity X P n y - gaussianPDFReal 0 1 y) /
            gaussianPDFReal 0 1 y : ℝ) : EReal)) x) 1
      · rw [add_comm (1 : EReal), ← EReal.le_sub_iff_add_le (Or.inl h1b) (Or.inl h1t)]
        refine iSup_le fun x ↦ ?_
        rw [EReal.le_sub_iff_add_le (Or.inl h1b) (Or.inl h1t), add_comm _ (1 : EReal)]
        exact le_iSup (fun y : ℝ ↦ (1 : EReal) + (((normalizedSumDensity X P n y -
          gaussianPDFReal 0 1 y) / gaussianPDFReal 0 1 y : ℝ) : EReal)) x
    exact hadd_iSup
  have h1_ereal : (1 : EReal) ≤ (S : EReal) := EReal.coe_ennreal_le_coe_ennreal_iff.mpr h1_le_S
  rw [hS_eq] at h1_ereal
  have hts_nn : 0 ≤ tsallisDivInf X P n := by
    generalize tsallisDivInf X P n = z at h1_ereal ⊢
    induction z with
    | bot =>
      exfalso
      simp only [EReal.add_bot, le_bot_iff] at h1_ereal
      exact (EReal.coe_one ▸ EReal.coe_ne_bot 1) h1_ereal
    | top => simp
    | coe r =>
      norm_cast at h1_ereal ⊢
      linarith
  exact ⟨hts_nn, hexp_eq.trans hS_eq⟩

/-- Restricted infinite-order Tsallis supremum over the symmetric interval $[-r, r]$:
$\sup_{|x| \le r} \frac{p_n(x) - \varphi(x)}{\varphi(x)}$. -/
noncomputable def restrictedTsallisSup {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ)
    (P : Measure Ω) (n : ℕ) (r : ℝ) : ℝ :=
  sSup ((fun x : ℝ ↦
    (normalizedSumDensity X P n x - gaussianPDFReal 0 1 x) / gaussianPDFReal 0 1 x) ''
    Set.Icc (-r) r)

/-- Definitional unfolding of `restrictedTsallisSup`. -/
theorem restrictedTsallisSup_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    (n : ℕ) (r : ℝ) :
    restrictedTsallisSup X P n r = sSup ((fun x : ℝ ↦
      (normalizedSumDensity X P n x - gaussianPDFReal 0 1 x) / gaussianPDFReal 0 1 x) ''
      Set.Icc (-r) r) := by
  rw [restrictedTsallisSup]

/-- For `0 ≤ r` and `AEMeasurable X P`, `restrictedTsallisSup X P n r ≤ c` iff the pointwise
relative excess is `≤ c` on `Set.Icc (-r) r`. -/
theorem restrictedTsallisSup_le_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (n : ℕ) {r c : ℝ}
    (hr : 0 ≤ r) :
    restrictedTsallisSup X P n r ≤ c ↔
      ∀ x ∈ Set.Icc (-r) r,
        (normalizedSumDensity X P n x - gaussianPDFReal 0 1 x) / gaussianPDFReal 0 1 x ≤ c := by
  have hcont : Continuous (fun x : ℝ ↦
      (normalizedSumDensity X P n x - gaussianPDFReal 0 1 x) / gaussianPDFReal 0 1 x) := by
    have hφ : Continuous (gaussianPDFReal 0 1) := by rw [gaussianPDFReal_def 0 1]; fun_prop
    exact ((continuous_normalizedSumDensity hX n).sub hφ).div hφ
      fun y ↦ (gaussianPDFReal_pos 0 1 y one_ne_zero).ne'
  have hbdd : BddAbove ((fun x : ℝ ↦
      (normalizedSumDensity X P n x - gaussianPDFReal 0 1 x) / gaussianPDFReal 0 1 x) ''
      Set.Icc (-r) r) :=
    isCompact_Icc.bddAbove_image hcont.continuousOn
  have hne : ((fun x : ℝ ↦
      (normalizedSumDensity X P n x - gaussianPDFReal 0 1 x) / gaussianPDFReal 0 1 x) ''
      Set.Icc (-r) r).Nonempty :=
    ⟨_, 0, ⟨neg_nonpos.mpr hr, hr⟩, rfl⟩
  rw [restrictedTsallisSup_def, csSup_le_iff hbdd hne]
  exact ⟨fun h x hx ↦ h _ ⟨x, hx, rfl⟩, by rintro h _ ⟨x, hx, rfl⟩; exact h x hx⟩

end Divergences

/-! ### Compact-support phenomenon (`main.tex` lines 307–308) -/

section CompactSupportRemark

/-- For `stdUniformLaw` (`n₀ = 1`, `M = 1 / (2√3)`), the normalized sum $Z_n$ has support inside
$[-\sqrt{3 n}, \sqrt{3 n}]$, so `normalizedSumDensity id stdUniformLaw n x = 0` for all `n ≥ 2`
and `√(3 * n) < |x|`. -/
theorem stdUniformLaw_normalizedSumDensity_eq_zero_of_lt_abs {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : Real.sqrt (3 * (n : ℝ)) < |x|) :
    normalizedSumDensity (id : ℝ → ℝ) stdUniformLaw n x = 0 := by
  let P' := stdUniformIIDMeasure
  let Xseq : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  have hlaw : HasLaw (normalizedSum Xseq n) (normalizedSumLaw (id : ℝ → ℝ) stdUniformLaw n) P' :=
    hasLaw_normalizedSum iIndepFun_eval_stdUniformIIDMeasure
      (fun k ↦ ⟨(hasLaw_eval_stdUniformIIDMeasure k).aemeasurable, aemeasurable_id,
        by rw [Measure.map_id, (hasLaw_eval_stdUniformIIDMeasure k).map_eq]⟩) n
  have hae_coord : ∀ k : ℕ, ∀ᵐ ω ∂P', |Xseq k ω| ≤ Real.sqrt 3 := fun k ↦ by
    have hcomp : P' {ω | Real.sqrt 3 < |Xseq k ω|} =
        stdUniformLaw {y : ℝ | Real.sqrt 3 < |y|} := by
      have hm : MeasurableSet {y : ℝ | Real.sqrt 3 < |y|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      rw [← (hasLaw_eval_stdUniformIIDMeasure k).map_eq,
        Measure.map_apply (measurable_pi_apply k) hm]
      rfl
    have hzero_law : stdUniformLaw {y : ℝ | Real.sqrt 3 < |y|} = 0 := by
      have hm : MeasurableSet {y : ℝ | Real.sqrt 3 < |y|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      rw [stdUniformLaw_def, withDensity_apply _ hm,
        lintegral_eq_zero_iff measurable_stdUniformDensity.ennreal_ofReal]
      refine ae_restrict_of_forall_mem hm fun y hy ↦ ?_
      have hnot : y ∉ Set.Ioo (-Real.sqrt 3) (Real.sqrt 3) := fun hmem ↦ by
        have := abs_lt.mpr hmem
        linarith [Set.mem_ofPred_eq.mp hy]
      simp [stdUniformDensity_of_notMem hnot]
    rw [ae_iff]
    simpa [not_le] using hcomp.trans hzero_law
  have hae_all : ∀ᵐ ω ∂P', ∀ k ∈ Finset.range n, |Xseq k ω| ≤ Real.sqrt 3 :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ hae_coord k
  have hae_sum : ∀ᵐ ω ∂P', |normalizedSum Xseq n ω| ≤ Real.sqrt (3 * (n : ℝ)) := by
    filter_upwards [hae_all] with ω hω
    rw [normalizedSum_def, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    calc |∑ k ∈ Finset.range n, Xseq k ω| / Real.sqrt n
        ≤ (∑ k ∈ Finset.range n, |Xseq k ω|) / Real.sqrt n :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hsn_pos.le
      _ ≤ (∑ _k ∈ Finset.range n, Real.sqrt 3) / Real.sqrt n :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum hω) hsn_pos.le
      _ = ((n : ℝ) * Real.sqrt 3) / Real.sqrt n := by simp
      _ = Real.sqrt (3 * (n : ℝ)) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
          calc ((n : ℝ) * Real.sqrt 3) / Real.sqrt n
              = (Real.sqrt n * Real.sqrt n * Real.sqrt 3) / Real.sqrt n := by
                rw [Real.mul_self_sqrt hn_pos.le]
            _ = Real.sqrt 3 * Real.sqrt n := by field_simp [hsn_pos.ne']
  have hlaw_zero : normalizedSumLaw (id : ℝ → ℝ) stdUniformLaw n
      {y : ℝ | Real.sqrt (3 * (n : ℝ)) < |y|} = 0 := by
    have hm : MeasurableSet {y : ℝ | Real.sqrt (3 * (n : ℝ)) < |y|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have hmeas_sum : Measurable (normalizedSum Xseq n) := by
      rw [show normalizedSum Xseq n =
          fun ω ↦ (∑ k ∈ Finset.range n, Xseq k ω) / Real.sqrt n by
        ext ω; rw [normalizedSum_def]]
      exact (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k).div_const _
    rw [← hlaw.map_eq, Measure.map_apply hmeas_sum hm]
    simpa [Set.preimage, not_le] using ae_iff.mp hae_sum
  have hM1 : (normalizedSumLaw (id : ℝ → ℝ) stdUniformLaw 1).maxDensity ≤
      ENNReal.ofReal (1 / (2 * Real.sqrt 3)) := by
    rw [normalizedSumLaw_def, Measure.map_id, Measure.convolutionPower_one, Nat.cast_one,
      Real.sqrt_one, inv_one]
    simp only [one_mul, Measure.map_id']
    exact (Measure.maxDensity_le_iff ENNReal.ofReal_ne_top).mpr
      ⟨by rw [stdUniformLaw_def]; exact withDensity_absolutelyContinuous _ _,
       by rw [stdUniformLaw_def]
          filter_upwards [Measure.rnDeriv_withDensity volume
            measurable_stdUniformDensity.ennreal_ofReal] with y hy
          rw [hy]; exact ENNReal.ofReal_le_ofReal (stdUniformDensity_le y)⟩
  have hwd := eq_withDensity_normalizedSumDensity aemeasurable_id hM1 (by omega : 2 * 1 ≤ n)
  by_contra hne
  have hp_pos : 0 < normalizedSumDensity (id : ℝ → ℝ) stdUniformLaw n x :=
    lt_of_le_of_ne (normalizedSumDensity_nonneg aemeasurable_id n x) (Ne.symm hne)
  let U : Set ℝ := {y : ℝ | Real.sqrt (3 * (n : ℝ)) < |y|} ∩
    {y : ℝ | 0 < normalizedSumDensity (id : ℝ → ℝ) stdUniformLaw n y}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_abs).inter
      (isOpen_lt continuous_const (continuous_normalizedSumDensity aemeasurable_id n))
  have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨x, hx, hp_pos⟩
  have hU_law_zero : normalizedSumLaw (id : ℝ → ℝ) stdUniformLaw n U = 0 :=
    measure_mono_null Set.inter_subset_left hlaw_zero
  rw [hwd, withDensity_apply _ hU_open.measurableSet] at hU_law_zero
  have hae_U : ∀ᵐ y ∂volume.restrict U,
      ENNReal.ofReal (normalizedSumDensity (id : ℝ → ℝ) stdUniformLaw n y) = 0 :=
    (lintegral_eq_zero_iff
      (continuous_normalizedSumDensity aemeasurable_id n).measurable.ennreal_ofReal).mp
      hU_law_zero
  have hae_pos : ∀ᵐ y ∂volume.restrict U,
      0 < ENNReal.ofReal (normalizedSumDensity (id : ℝ → ℝ) stdUniformLaw n y) :=
    ae_restrict_of_forall_mem hU_open.measurableSet fun y hy ↦ ENNReal.ofReal_pos.mpr hy.2
  have hU_empty : volume.restrict U Set.univ = 0 := by
    have : ∀ᵐ y ∂volume.restrict U, False := by
      filter_upwards [hae_U, hae_pos] with y hy0 hypos
      rw [hy0] at hypos
      exact lt_irrefl 0 hypos
    simpa using ae_iff.mp this
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at hU_empty
  exact hU_pos.ne' hU_empty

/-- For `stdUniformLaw` (`n ≥ 2`), at every `|x| > √(3 n)` the absolute relative error
`|p_n(x) - φ(x)| / φ(x)` equals `1` (explaining why `T_∞` cannot use absolute values). -/
theorem stdUniformLaw_abs_rel_err_eq_one {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : Real.sqrt (3 * (n : ℝ)) < |x|) :
    |normalizedSumDensity (id : ℝ → ℝ) stdUniformLaw n x - gaussianPDFReal 0 1 x| /
        gaussianPDFReal 0 1 x = 1 ∧
      (normalizedSumDensity (id : ℝ → ℝ) stdUniformLaw n x - gaussianPDFReal 0 1 x) /
        gaussianPDFReal 0 1 x = -1 := by
  have h0 := stdUniformLaw_normalizedSumDensity_eq_zero_of_lt_abs hn hx
  have hφ := gaussianPDFReal_pos 0 1 x one_ne_zero
  rw [h0, zero_sub, abs_neg, abs_of_pos hφ, div_self hφ.ne', neg_div, div_self hφ.ne']
  exact ⟨rfl, rfl⟩

end CompactSupportRemark

end Papers.arxiv_2208_09534
