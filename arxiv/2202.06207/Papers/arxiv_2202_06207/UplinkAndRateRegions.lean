module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Yuanwei Liu, Hongwen Yang,
   "Performance of Downlink and Uplink Integrated Sensing and Communications (ISAC) Systems",
   arXiv:2202.06207 (v1), https://arxiv.org/abs/2202.06207. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2202_06207.GaussianMI
public import Papers.arxiv_2202_06207.SystemModel

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Uplink ISAC/FDSAC Asymptotics, Rate Regions, and Benchmark Instantiation

This module formalizes the uplink communication outage probability and ergodic rate asymptotics,
the radar sensing mutual information and water-filling maximal sensing rate, the uplink
frequency-division sensing and communications (FDSAC) high-SNR slopes and diversity order, the
downward-closed communication-sensing rate regions, and the Section VI numerical benchmark
instantiation of Ouyang, Liu, and Yang (arXiv:2202.06207v1), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_06207.uplinkOutageProb_isBigO` and
  `Papers.arxiv_2202_06207.uplinkDiversityOrder` — high-SNR $O(p_{\mathrm{c}}^{-NK})$ outage
  tail bound and exact diversity order $KN$ for uplink ISAC.
* `Papers.arxiv_2202_06207.uplinkECR_sub_log_tendsto` and
  `Papers.arxiv_2202_06207.uplinkECR_highSNR_slope` — repaired high-SNR affine asymptotic and
  slope $K$ for the uplink ergodic communication rate.
* `Papers.arxiv_2202_06207.publishedUplinkECRAsymptotic`,
  `Papers.arxiv_2202_06207.published_theorem5_formula_false`, and
  `Papers.arxiv_2202_06207.not_tendsto_publishedUplinkECRAsymptotic` — formalization and
  counterexample for the published high-SNR uplink ECR expression.
* `Papers.arxiv_2202_06207.uplinkSensingMI_eq`,
  `Papers.arxiv_2202_06207.uplinkMaxSR_eq_waterFilling`,
  `Papers.arxiv_2202_06207.uplinkMaxSR_sub_highSNR_tendsto`, and
  `Papers.arxiv_2202_06207.uplinkMaxSR_highSNR_slope` — uplink sensing mutual information after
  SIC, water-filling maximal sensing rate with achieving covariance, and high-SNR slope $NM/L$.
* `Papers.arxiv_2202_06207.uplinkFDSACECR_sub_log_tendsto`,
  `Papers.arxiv_2202_06207.uplinkFDSACECR_highSNR_slope`,
  `Papers.arxiv_2202_06207.uplinkFDSACECR_slope_lt`,
  `Papers.arxiv_2202_06207.uplinkFDSACMaxSR_highSNR_slope`,
  `Papers.arxiv_2202_06207.uplinkFDSACMaxSR_slope_lt`,
  `Papers.arxiv_2202_06207.uplinkFDSACOutageProb`,
  `Papers.arxiv_2202_06207.uplinkFDSACOutageProb_isBigO`, and
  `Papers.arxiv_2202_06207.uplinkFDSACDiversityOrder` — uplink FDSAC high-SNR slopes
  $\alpha K < K$ and $(1 - \alpha) NM/L < NM/L$, outage probability, and diversity order $NK$.
* `Papers.arxiv_2202_06207.downlinkISACRateRegion_downwardClosed`,
  `Papers.arxiv_2202_06207.uplinkISACRateRegion_downwardClosed`,
  `Papers.arxiv_2202_06207.downlinkFDSACRateRegion_downwardClosed`,
  `Papers.arxiv_2202_06207.uplinkFDSACRateRegion_downwardClosed`,
  `Papers.arxiv_2202_06207.zero_mem_downlinkISACRateRegion`,
  `Papers.arxiv_2202_06207.zero_mem_uplinkISACRateRegion`,
  `Papers.arxiv_2202_06207.zero_mem_downlinkFDSACRateRegion`,
  `Papers.arxiv_2202_06207.zero_mem_uplinkFDSACRateRegion`,
  `Papers.arxiv_2202_06207.uplinkFDSACMaxSR_lt_uplinkMaxSR`, and
  `Papers.arxiv_2202_06207.sectionVI_benchmark_joint_nonvacuity` — rate-region structural
  properties, strict U-ISAC over U-FDSAC sensing dominance across all positive SNR budgets, and
  joint non-vacuity on the Section VI $2 \times 2$ Toeplitz benchmark.

## Source correspondence

* Section IV-A (Theorem 4, Remark 4, repaired Theorem 5, and Remark 5):
  `uplinkOutageProb_isBigO`, `uplinkDiversityOrder`, `uplinkECR_sub_log_tendsto`, and
  `uplinkECR_highSNR_slope`.
* Section IV-B (Eqs. (11)–(12), Theorem 6, and Remark 6):
  `uplinkSensingMI_eq`, `uplinkMaxSR_eq_waterFilling`, `uplinkMaxSR_sub_highSNR_tendsto`, and
  `uplinkMaxSR_highSNR_slope`.
* Section IV-C and Remark 7:
  `uplinkFDSACECR_sub_log_tendsto`, `uplinkFDSACECR_highSNR_slope`, `uplinkFDSACECR_slope_lt`,
  `uplinkFDSACMaxSR_highSNR_slope`, `uplinkFDSACMaxSR_slope_lt`, `uplinkFDSACOutageProb`,
  `uplinkFDSACOutageProb_isBigO`, and `uplinkFDSACDiversityOrder`.
* Section V (Eqs. (13)–(16)) and Section VI:
  `downlinkISACRateRegion_downwardClosed`, `uplinkISACRateRegion_downwardClosed`,
  `downlinkFDSACRateRegion_downwardClosed`, `uplinkFDSACRateRegion_downwardClosed`,
  `zero_mem_downlinkISACRateRegion`, `zero_mem_uplinkISACRateRegion`,
  `zero_mem_downlinkFDSACRateRegion`, `zero_mem_uplinkFDSACRateRegion`,
  `uplinkFDSACMaxSR_lt_uplinkMaxSR`, and `sectionVI_benchmark_joint_nonvacuity`.

## Formalization Notes

* Section IV-A, Theorem 5 (, `Manuscript.tex` line 250 of
  `arXiv:2202.06207v1`): the inner harmonic sum upper limit in the high-SNR expansion of the
  uplink ergodic communication rate $\mathcal{R}_{\mathrm{u}, \mathrm{c}}$ is printed as
  $M - t - 1$ (using the BS transmit antenna count $M$) rather than $N - t - 1$ (using the BS
  receive antenna count $N$ of $\mathbf{H}_{\mathrm{u}} \in \mathbb{C}^{N \times K}$). For
  $M = 2, N = 1, K = 1, L = 2$, $\mathbf{R}_{\mathrm{T}} = \mathbf{I}_2$, and
  $\mathbf{S} = \mathbf{0}$, all standing assumptions of the paper hold, yet the true limit is
  $-\gamma / \ln 2$ whereas the published formula evaluates to $(1 - \gamma) / \ln 2$
  (`published_theorem5_formula_false`). The repaired statement is proved in
  `uplinkECR_sub_log_tendsto`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix MatrixOrder ENNReal Topology

namespace Papers.arxiv_2202_06207

/-! ### 0. Internal analytic, matrix, and Gaussian helpers -/

private lemma tendsto_finsetSum {ι α : Type*} {l : Filter α} (s : Finset ι) {f : ι → α → ℝ}
    {a : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (a i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integrable_finsetSum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finsetSum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finsetSum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma isHermitian_det_im_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) : A.det.im = 0 := by
  rw [hA.det_eq_prod_eigenvalues]; simp [← Complex.ofReal_prod]

private lemma isHermitian_mul_det_re {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).det.re = A.det.re * B.det.re := by
  rw [Matrix.det_mul, Complex.mul_re, isHermitian_det_im_zero hA,
    isHermitian_det_im_zero hB, mul_zero, sub_zero]

private lemma det_ofReal_smul_matrix_re {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (c : ℝ) :
    ((c : ℂ) • A).det.re = c ^ n * A.det.re := by
  rw [Matrix.det_smul, Fintype.card_fin, ← Complex.ofReal_pow, Complex.re_ofReal_mul]

private lemma log_det_one_add_le_trace {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.PosSemidef) : Real.log (1 + B).det.re ≤ B.trace.re := by
  let U : Matrix (Fin n) (Fin n) ℂ := hB.isHermitian.eigenvectorUnitary
  have hU_mul : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.mul_star_self_of_mem hB.isHermitian.eigenvectorUnitary.2
  have hB_spec : B = U * Matrix.diagonal (RCLike.ofReal ∘ hB.isHermitian.eigenvalues) * Uᴴ := by
    rw [← Matrix.star_eq_conjTranspose]
    simpa [U, Unitary.conjStarAlgAut_apply] using hB.isHermitian.spectral_theorem
  have hdiag : (1 : Matrix (Fin n) (Fin n) ℂ) +
      Matrix.diagonal (RCLike.ofReal ∘ hB.isHermitian.eigenvalues) =
      Matrix.diagonal (fun i ↦ ((1 + hB.isHermitian.eigenvalues i : ℝ) : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have h1B : 1 + B =
      U * Matrix.diagonal (fun i ↦ ((1 + hB.isHermitian.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    calc 1 + B = U * Uᴴ + U * Matrix.diagonal (RCLike.ofReal ∘ hB.isHermitian.eigenvalues) * Uᴴ :=
          by rw [hU_mul]; exact congrArg (1 + ·) hB_spec
      _ = U * (1 + Matrix.diagonal (RCLike.ofReal ∘ hB.isHermitian.eigenvalues)) * Uᴴ := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
      _ = U * Matrix.diagonal (fun i ↦ ((1 + hB.isHermitian.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
          rw [hdiag]
  have hdet_eq : (1 + B).det.re = ∏ i : Fin n, (1 + hB.isHermitian.eigenvalues i) := by
    rw [h1B, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU_mul,
      Matrix.det_one, one_mul, Matrix.det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re]
  rw [hdet_eq, Real.log_prod]
  · have htr_ev : B.trace.re = ∑ i : Fin n, hB.isHermitian.eigenvalues i := by
      rw [hB.isHermitian.trace_eq_sum_eigenvalues]; simp [Complex.re_sum]
    rw [htr_ev]; refine Finset.sum_le_sum fun i _ ↦ ?_
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + hB.isHermitian.eigenvalues i by
      linarith [hB.eigenvalues_nonneg i])]
  · intro i _; linarith [hB.eigenvalues_nonneg i]

private lemma measureReal_frobNormSq_Iic (N K : ℕ) (hN : 1 ≤ N) (hK : 1 ≤ K) (u : ℝ) :
    (stdComplexGaussianMatrixMeasure N K).real {cols | frobNormSq cols ≤ u} =
      (gammaMeasure ((N * K : ℕ) : ℝ) 1).real (Set.Iic u) := by
  have hlaw := hasLaw_frobNormSq_stdComplexGaussianMatrixMeasure hN hK
  have hpre : {cols : Fin K → Fin N → ℂ | frobNormSq cols ≤ u} = frobNormSq ⁻¹' Set.Iic u := rfl
  rw [hpre, measureReal_def, measureReal_def,
    ← Measure.map_apply measurable_frobNormSq measurableSet_Iic, hlaw.map_eq]

private lemma posSemidef_smul_gram {N K : ℕ} (cols : Fin K → Fin N → ℂ) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • (colsToMatrix cols * (colsToMatrix cols)ᴴ)).PosSemidef :=
  (Matrix.posSemidef_self_mul_conjTranspose _).smul (Complex.le_def.mpr ⟨hc, rfl⟩)

private lemma trace_smul_gram_re {N K : ℕ} (cols : Fin K → Fin N → ℂ) (c : ℝ) :
    ((c : ℂ) • (colsToMatrix cols * (colsToMatrix cols)ᴴ)).trace.re = c * frobNormSq cols := by
  rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, Matrix.trace_mul_comm,
    ← frobNormSq_eq_trace_gram]

private lemma logb_le_uplinkSlotCR {N K : ℕ} (cols : Fin K → Fin N → ℂ)
    {p_c varrho_sq : ℝ} (hpc : 0 ≤ p_c) (hv : 0 < varrho_sq) :
    Real.logb 2 (1 + (p_c / varrho_sq) * frobNormSq cols) ≤
      uplinkSlotCR (colsToMatrix cols) p_c varrho_sq := by
  have hdet := one_add_trace_le_det_one_add (posSemidef_smul_gram cols (div_nonneg hpc hv.le))
  rw [trace_smul_gram_re] at hdet
  rw [uplinkSlotCR_def]
  exact Real.logb_le_logb_of_le one_lt_two (by positivity [frobNormSq_nonneg cols]) hdet

private lemma uplinkSlotCR_le_nat_mul_logb {N K : ℕ} (hN : 1 ≤ N)
    (cols : Fin K → Fin N → ℂ) {p_c varrho_sq : ℝ} (hpc : 0 ≤ p_c) (hv : 0 < varrho_sq) :
    uplinkSlotCR (colsToMatrix cols) p_c varrho_sq ≤
      (N : ℝ) * Real.logb 2 (1 + (p_c / varrho_sq) * frobNormSq cols) := by
  set c : ℝ := p_c / varrho_sq
  have hc : 0 ≤ c := div_nonneg hpc hv.le
  have hB := posSemidef_smul_gram cols hc
  have htr1B : (1 + (c : ℂ) • (colsToMatrix cols * (colsToMatrix cols)ᴴ)).trace.re =
      (N : ℝ) + c * frobNormSq cols := by
    rw [Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, Complex.add_re,
      Complex.natCast_re, trace_smul_gram_re]
  have hdet_pos : 0 < (1 + (c : ℂ) • (colsToMatrix cols * (colsToMatrix cols)ᴴ)).det.re := by
    have htr_nonneg : 0 ≤ ((c : ℂ) • (colsToMatrix cols * (colsToMatrix cols)ᴴ)).trace.re :=
      (Complex.le_def.mp hB.trace_nonneg).1
    linarith [one_add_trace_le_det_one_add hB]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdiv_le : (1 + (c : ℂ) • (colsToMatrix cols * (colsToMatrix cols)ᴴ)).trace.re / (N : ℝ) ≤
      1 + c * frobNormSq cols := by
    rw [htr1B, add_div, div_self hN_pos.ne']
    exact add_le_add_right
      (div_le_self (mul_nonneg hc (frobNormSq_nonneg cols)) (Nat.one_le_cast.mpr hN)) 1
  have hdet_le : (1 + (c : ℂ) • (colsToMatrix cols * (colsToMatrix cols)ᴴ)).det.re ≤
      (1 + c * frobNormSq cols) ^ N := by
    calc (1 + (c : ℂ) • (colsToMatrix cols * (colsToMatrix cols)ᴴ)).det.re
        ≤ ((1 + (c : ℂ) • (colsToMatrix cols * (colsToMatrix cols)ᴴ)).trace.re / (N : ℝ)) ^ N :=
          posSemidef_det_le_trace_div_pow hN (Matrix.PosSemidef.one.add hB)
      _ ≤ (1 + c * frobNormSq cols) ^ N :=
          pow_le_pow_left₀ (div_nonneg (by rw [htr1B]; positivity [frobNormSq_nonneg cols])
            hN_pos.le) hdiv_le N
  rw [uplinkSlotCR_def]
  calc Real.logb 2 (1 + (c : ℂ) • (colsToMatrix cols * (colsToMatrix cols)ᴴ)).det.re
      ≤ Real.logb 2 ((1 + c * frobNormSq cols) ^ N) :=
        Real.logb_le_logb_of_le one_lt_two hdet_pos hdet_le
    _ = (N : ℝ) * Real.logb 2 (1 + c * frobNormSq cols) := Real.logb_pow _ _ N

private lemma isBigO_of_gamma_Iic_le {f : ℝ → ℝ} {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    (hf_nonneg : ∀ p, 0 ≤ f p) (a_up : ℝ) (ha_up : 0 ≤ a_up)
    (hbound : ∀ᶠ p : ℝ in Filter.atTop,
      f p ≤ (gammaMeasure ((N * K : ℕ) : ℝ) 1).real (Set.Iic (a_up / p))) :
    Asymptotics.IsBigO Filter.atTop f (fun p : ℝ ↦ p ^ (-((N * K : ℕ) : ℝ))) := by
  have hm_ge : 1 ≤ N * K := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  rw [Asymptotics.isBigO_iff]
  refine ⟨a_up ^ (N * K) / ((N * K).factorial : ℝ), ?_⟩
  filter_upwards [hbound, Filter.eventually_gt_atTop (0 : ℝ)] with p hp_le hp_pos
  rw [Real.norm_of_nonneg (hf_nonneg p), Real.norm_of_nonneg (Real.rpow_pos_of_pos hp_pos _).le]
  calc f p ≤ (gammaMeasure ((N * K : ℕ) : ℝ) 1).real (Set.Iic (a_up / p)) := hp_le
    _ ≤ (a_up / p) ^ (N * K) / ((N * K).factorial : ℝ) :=
        gammaMeasure_Iic_le_pow_div_factorial hm_ge (div_nonneg ha_up hp_pos.le)
    _ = (a_up ^ (N * K) / ((N * K).factorial : ℝ)) * p ^ (-((N * K : ℕ) : ℝ)) := by
        rw [Real.rpow_neg hp_pos.le, Real.rpow_natCast, div_pow]
        field_simp

private lemma tendsto_neg_log_div_log_of_gamma_bounds {f : ℝ → ℝ} {N K : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (a_lo a_up : ℝ) (ha_lo : 0 < a_lo) (ha_up : 0 < a_up)
    (hbound : ∀ᶠ p : ℝ in Filter.atTop,
      (gammaMeasure ((N * K : ℕ) : ℝ) 1).real (Set.Iic (a_lo / p)) ≤ f p ∧
      f p ≤ (gammaMeasure ((N * K : ℕ) : ℝ) 1).real (Set.Iic (a_up / p))) :
    Filter.Tendsto (fun p : ℝ ↦ -Real.log (f p) / Real.log p)
      Filter.atTop (nhds ((N * K : ℕ) : ℝ)) := by
  let m : ℕ := N * K
  have hm_ge : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  let C_lo : ℝ := Real.exp (-1) * a_lo ^ m / (m.factorial : ℝ)
  let C_up : ℝ := a_up ^ m / (m.factorial : ℝ)
  have hClo_pos : 0 < C_lo := by positivity
  have hCup_pos : 0 < C_up := by positivity
  have hev : ∀ᶠ p : ℝ in Filter.atTop,
      (m : ℝ) - Real.log C_up / Real.log p ≤ -Real.log (f p) / Real.log p ∧
      -Real.log (f p) / Real.log p ≤ (m : ℝ) - Real.log C_lo / Real.log p := by
    filter_upwards [hbound, Filter.eventually_gt_atTop (max 1 a_lo)] with p ⟨hlo, hup⟩ hp_gt
    have hp1 : 1 < p := (le_max_left 1 a_lo).trans_lt hp_gt
    have hp_pos : 0 < p := zero_lt_one.trans hp1
    have hlogp : 0 < Real.log p := Real.log_pos hp1
    have hlo_le1 : a_lo / p ≤ 1 := (div_le_one hp_pos).mpr ((le_max_right 1 a_lo).trans hp_gt.le)
    have hlo_p : C_lo * p ^ (-(m : ℝ)) ≤ f p := by
      calc C_lo * p ^ (-(m : ℝ)) = Real.exp (-1) * (a_lo / p) ^ m / (m.factorial : ℝ) := by
            dsimp only [C_lo]; rw [Real.rpow_neg hp_pos.le, Real.rpow_natCast, div_pow]; field_simp
        _ ≤ (gammaMeasure (m : ℝ) 1).real (Set.Iic (a_lo / p)) :=
            pow_div_factorial_le_gammaMeasure_Iic hm_ge (div_nonneg ha_lo.le hp_pos.le) hlo_le1
        _ ≤ f p := hlo
    have hup_p : f p ≤ C_up * p ^ (-(m : ℝ)) := by
      calc f p ≤ (gammaMeasure (m : ℝ) 1).real (Set.Iic (a_up / p)) := hup
        _ ≤ (a_up / p) ^ m / (m.factorial : ℝ) :=
            gammaMeasure_Iic_le_pow_div_factorial hm_ge (div_nonneg ha_up.le hp_pos.le)
        _ = C_up * p ^ (-(m : ℝ)) := by
            dsimp only [C_up]; rw [Real.rpow_neg hp_pos.le, Real.rpow_natCast, div_pow]; field_simp
    have hrpow_pos : 0 < p ^ (-(m : ℝ)) := Real.rpow_pos_of_pos hp_pos _
    have hf_pos : 0 < f p := lt_of_lt_of_le (mul_pos hClo_pos hrpow_pos) hlo_p
    have h1 := Real.log_le_log (mul_pos hClo_pos hrpow_pos) hlo_p
    have h2 := Real.log_le_log hf_pos hup_p
    rw [Real.log_mul hClo_pos.ne' hrpow_pos.ne', Real.log_rpow hp_pos] at h1
    rw [Real.log_mul hCup_pos.ne' hrpow_pos.ne', Real.log_rpow hp_pos] at h2
    refine ⟨?_, ?_⟩
    · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hlogp]; linarith
    · rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hlogp]; linarith
  have hlim_lo : Filter.Tendsto (fun p : ℝ ↦ (m : ℝ) - Real.log C_up / Real.log p)
      Filter.atTop (nhds (m : ℝ)) := by
    simpa using tendsto_const_nhds.sub (Real.tendsto_log_atTop.const_div_atTop (Real.log C_up))
  have hlim_hi : Filter.Tendsto (fun p : ℝ ↦ (m : ℝ) - Real.log C_lo / Real.log p)
      Filter.atTop (nhds (m : ℝ)) := by
    simpa using tendsto_const_nhds.sub (Real.tendsto_log_atTop.const_div_atTop (Real.log C_lo))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi
    (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)

private lemma integrable_uplinkSlotCR_cols {N K : ℕ} {p_c varrho_sq : ℝ}
    (hpc : 0 ≤ p_c) (hv : 0 < varrho_sq) :
    Integrable (fun cols : Fin K → Fin N → ℂ ↦ uplinkSlotCR (colsToMatrix cols) p_c varrho_sq)
      (stdComplexGaussianMatrixMeasure N K) := by
  have hR_one : ∀ _ : Fin K, (1 : Matrix (Fin N) (Fin N) ℂ).PosDef := fun _ ↦ Matrix.PosDef.one
  rw [stdComplexGaussianMatrixMeasure_def]
  refine ((integrable_frobNormSq_complexGaussianMatrixMeasure hR_one).const_mul
    ((p_c / varrho_sq) / Real.log 2)).mono'
    ((continuous_uplinkSlotCR hpc hv).comp continuous_colsToMatrix).aestronglyMeasurable ?_
  filter_upwards with cols
  rw [Real.norm_of_nonneg (uplinkSlotCR_nonneg _ hpc hv), uplinkSlotCR_def, Real.logb]
  let H := colsToMatrix cols
  let B : Matrix (Fin N) (Fin N) ℂ := ((p_c / varrho_sq : ℝ) : ℂ) • (H * Hᴴ)
  have hB : B.PosSemidef := (Matrix.posSemidef_self_mul_conjTranspose H).smul
    (Complex.le_def.mpr ⟨div_nonneg hpc hv.le, rfl⟩)
  have htr : B.trace.re = (p_c / varrho_sq) * frobNormSq cols := by
    dsimp only [B]; rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
      Matrix.trace_mul_comm H Hᴴ, ← frobNormSq_eq_trace_gram]
  calc Real.log (1 + B).det.re / Real.log 2
      ≤ B.trace.re / Real.log 2 :=
        div_le_div_of_nonneg_right (log_det_one_add_le_trace hB) (Real.log_pos one_lt_two).le
    _ = ((p_c / varrho_sq) / Real.log 2) * frobNormSq cols := by rw [htr]; ring

private lemma det_one_add_smul_self_mul_conjTranspose {N K : ℕ}
    (H : Matrix (Fin N) (Fin K) ℂ) (c : ℂ) :
    (1 + c • (H * Hᴴ)).det = (1 + c • (Hᴴ * H)).det := by
  have h1 : 1 + c • (H * Hᴴ) = 1 + (c • H) * Hᴴ := by rw [Matrix.smul_mul]
  have h2 : 1 + Hᴴ * (c • H) = 1 + c • (Hᴴ * H) := by rw [Matrix.mul_smul]
  rw [h1, Matrix.det_one_add_mul_comm, h2]

private lemma norm_logb_one_add_smul_posDef_sub_le {K : ℕ}
    {W : Matrix (Fin K) (Fin K) ℂ} (hW : W.PosDef)
    {ϱ_sq p_c : ℝ} (hϱ : 0 < ϱ_sq) (hpc_ge : ϱ_sq ≤ p_c) :
    ‖Real.logb 2 (1 + ((p_c / ϱ_sq : ℝ) : ℂ) • W).det.re - (K : ℝ) * Real.logb 2 p_c‖ ≤
      |Real.logb 2 W.det.re| + W.trace.re / Real.log 2 + (K : ℝ) * |Real.logb 2 ϱ_sq| := by
  have hpc_pos : 0 < p_c := lt_of_lt_of_le hϱ hpc_ge
  set c : ℝ := p_c / ϱ_sq
  have hc1 : 1 ≤ c := (one_le_div hϱ).mpr hpc_ge
  have hc_pos : 0 < c := zero_lt_one.trans_le hc1
  have h1c_le : (1 : Matrix (Fin K) (Fin K) ℂ) ≤ (c : ℂ) • 1 := by
    rw [Matrix.le_iff]
    have hdiff : (c : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) - 1 =
        ((c - 1 : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiff]
    exact Matrix.PosSemidef.one.smul (Complex.le_def.mpr ⟨sub_nonneg.mpr hc1, rfl⟩)
  have hlo_det : c ^ K * W.det.re ≤ (1 + (c : ℂ) • W).det.re := by
    have hle_mat : (c : ℂ) • W ≤ 1 + (c : ℂ) • W := by
      rw [Matrix.le_iff]; simpa using Matrix.PosSemidef.one
    have hcW_psd : ((c : ℂ) • W).PosSemidef :=
      hW.posSemidef.smul (Complex.le_def.mpr ⟨hc_pos.le, rfl⟩)
    exact (det_ofReal_smul_matrix_re c) ▸ posSemidef_det_le_of_le hcW_psd hle_mat
  have hup_det : (1 + (c : ℂ) • W).det.re ≤ c ^ K * (1 + W).det.re := by
    have hle_mat : 1 + (c : ℂ) • W ≤ (c : ℂ) • (1 + W) := by
      rw [Matrix.le_iff]
      have hdiff : (c : ℂ) • (1 + W) - (1 + (c : ℂ) • W) =
          (c : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) - 1 := by rw [smul_add]; abel
      rw [hdiff]; exact Matrix.le_iff.mp h1c_le
    have h1cW_psd : (1 + (c : ℂ) • W).PosSemidef :=
      Matrix.PosSemidef.one.add (hW.posSemidef.smul (Complex.le_def.mpr ⟨hc_pos.le, rfl⟩))
    exact (posSemidef_det_le_of_le h1cW_psd hle_mat).trans_eq (det_ofReal_smul_matrix_re c)
  have hW_det_pos : 0 < W.det.re := (Complex.pos_iff.mp hW.det_pos).1
  have h1W_det_pos : 0 < (1 + W).det.re := by
    have htr : 0 ≤ W.trace.re := (Complex.le_def.mp hW.posSemidef.trace_nonneg).1
    linarith [one_add_trace_le_det_one_add hW.posSemidef]
  have h1W_log : Real.logb 2 (1 + W).det.re ≤ W.trace.re / Real.log 2 := by
    rw [Real.logb]
    exact div_le_div_of_nonneg_right (log_det_one_add_le_trace hW.posSemidef)
      (Real.log_pos one_lt_two).le
  have hlog_c : (K : ℝ) * Real.logb 2 c =
      (K : ℝ) * Real.logb 2 p_c - (K : ℝ) * Real.logb 2 ϱ_sq := by
    rw [Real.logb_div hpc_pos.ne' hϱ.ne', mul_sub]
  have hslot_lo : Real.logb 2 W.det.re - (K : ℝ) * Real.logb 2 ϱ_sq ≤
      Real.logb 2 (1 + (c : ℂ) • W).det.re - (K : ℝ) * Real.logb 2 p_c := by
    have hlog := Real.logb_le_logb_of_le one_lt_two (mul_pos (pow_pos hc_pos K) hW_det_pos) hlo_det
    rw [Real.logb_mul (pow_pos hc_pos K).ne' hW_det_pos.ne', Real.logb_pow _ _ K, hlog_c] at hlog
    linarith
  have hslot_hi : Real.logb 2 (1 + (c : ℂ) • W).det.re - (K : ℝ) * Real.logb 2 p_c ≤
      W.trace.re / Real.log 2 - (K : ℝ) * Real.logb 2 ϱ_sq := by
    have hlog := Real.logb_le_logb_of_le one_lt_two
      (lt_of_lt_of_le (mul_pos (pow_pos hc_pos K) hW_det_pos) hlo_det) hup_det
    rw [Real.logb_mul (pow_pos hc_pos K).ne' h1W_det_pos.ne', Real.logb_pow _ _ K, hlog_c] at hlog
    linarith
  rw [Real.norm_eq_abs, abs_le]
  have hK_nonneg : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have htr_nonneg : 0 ≤ W.trace.re / Real.log 2 :=
    div_nonneg (Complex.le_def.mp hW.posSemidef.trace_nonneg).1 (Real.log_pos one_lt_two).le
  have hk_lo := mul_le_mul_of_nonneg_left (neg_abs_le (Real.logb 2 ϱ_sq)) hK_nonneg
  have hk_hi := mul_le_mul_of_nonneg_left (le_abs_self (Real.logb 2 ϱ_sq)) hK_nonneg
  constructor
  · linarith [neg_abs_le (Real.logb 2 W.det.re)]
  · linarith [le_abs_self (Real.logb 2 W.det.re), abs_nonneg (Real.logb 2 W.det.re)]

private lemma tendsto_logb_one_add_smul_posDef {K : ℕ} (hK : 1 ≤ K)
    {W : Matrix (Fin K) (Fin K) ℂ} (hW : W.PosDef) {ϱ_sq : ℝ} (hϱ : 0 < ϱ_sq) :
    Filter.Tendsto
      (fun p_c : ℝ ↦
        Real.logb 2 (1 + ((p_c / ϱ_sq : ℝ) : ℂ) • W).det.re - (K : ℝ) * Real.logb 2 p_c)
      Filter.atTop (nhds (Real.logb 2 W.det.re - (K : ℝ) * Real.logb 2 ϱ_sq)) := by
  let limVal : ℝ := Real.logb 2 W.det.re - (K : ℝ) * Real.logb 2 ϱ_sq
  have hW_det_pos : 0 < W.det.re := (Complex.pos_iff.mp hW.det_pos).1
  have hW_unit : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hev_diff : ∀ᶠ p_c : ℝ in Filter.atTop,
      0 ≤ (Real.logb 2 (1 + ((p_c / ϱ_sq : ℝ) : ℂ) • W).det.re -
        (K : ℝ) * Real.logb 2 p_c) - limVal ∧
      (Real.logb 2 (1 + ((p_c / ϱ_sq : ℝ) : ℂ) • W).det.re -
        (K : ℝ) * Real.logb 2 p_c) - limVal ≤
        (K : ℝ) * Real.logb 2 (1 + W⁻¹.trace.re / ((K : ℝ) * (p_c / ϱ_sq))) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with p_c hpc_pos
    set c : ℝ := p_c / ϱ_sq
    have hc_pos : 0 < c := div_pos hpc_pos hϱ
    have hfactor : 1 + (c : ℂ) • W = W * (W⁻¹ + (c : ℂ) • 1) := by
      rw [Matrix.mul_add, Matrix.mul_nonsing_inv W hW_unit, Matrix.mul_smul, Matrix.mul_one]
    have hc1_psd : ((c : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (Complex.le_def.mpr ⟨hc_pos.le, rfl⟩)
    have hWinv_c : (W⁻¹ + (c : ℂ) • 1).PosDef := by
      rw [add_comm]; exact Matrix.PosDef.posSemidef_add hc1_psd hW.inv
    have hdet_prod : (1 + (c : ℂ) • W).det.re = W.det.re * (W⁻¹ + (c : ℂ) • 1).det.re := by
      rw [hfactor, isHermitian_mul_det_re hW.isHermitian hWinv_c.isHermitian]
    have hlo_cK : c ^ K ≤ (W⁻¹ + (c : ℂ) • 1).det.re := by
      have hle_mat : (c : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) ≤ W⁻¹ + (c : ℂ) • 1 := by
        rw [Matrix.le_iff]; simpa using hW.inv.posSemidef
      have hdet_c1 : ((c : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ)).det.re = c ^ K := by
        rw [det_ofReal_smul_matrix_re, Matrix.det_one, Complex.one_re, mul_one]
      exact hdet_c1 ▸ posSemidef_det_le_of_le hc1_psd hle_mat
    have hup_cK : (W⁻¹ + (c : ℂ) • 1).det.re ≤
        c ^ K * (1 + W⁻¹.trace.re / ((K : ℝ) * c)) ^ K := by
      have htr_eq : (W⁻¹ + (c : ℂ) • 1).trace.re = W⁻¹.trace.re + (K : ℝ) * c := by
        simp [Matrix.trace_add, Matrix.trace_smul, mul_comm]
      have hdiv : (W⁻¹ + (c : ℂ) • 1).trace.re / (K : ℝ) =
          c * (1 + W⁻¹.trace.re / ((K : ℝ) * c)) := by
        rw [htr_eq]
        have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
        have hc_ne : c ≠ 0 := hc_pos.ne'
        field_simp; ring
      calc (W⁻¹ + (c : ℂ) • 1).det.re
          ≤ ((W⁻¹ + (c : ℂ) • 1).trace.re / (K : ℝ)) ^ K :=
            posSemidef_det_le_trace_div_pow hK hWinv_c.posSemidef
        _ = (c * (1 + W⁻¹.trace.re / ((K : ℝ) * c))) ^ K := by rw [hdiv]
        _ = c ^ K * (1 + W⁻¹.trace.re / ((K : ℝ) * c)) ^ K := mul_pow _ _ _
    have hWc_pos : 0 < (W⁻¹ + (c : ℂ) • 1).det.re := (Complex.pos_iff.mp hWinv_c.det_pos).1
    have hlog_lo := Real.logb_le_logb_of_le one_lt_two (pow_pos hc_pos K) hlo_cK
    have hlog_up := Real.logb_le_logb_of_le one_lt_two hWc_pos hup_cK
    have harg_pos : 0 < 1 + W⁻¹.trace.re / ((K : ℝ) * c) := by
      have hinv_nonneg : 0 ≤ W⁻¹.trace.re := (Complex.le_def.mp hW.inv.posSemidef.trace_nonneg).1
      positivity
    rw [Real.logb_pow _ _ K] at hlog_lo
    rw [Real.logb_mul (pow_pos hc_pos K).ne' (pow_pos harg_pos K).ne', Real.logb_pow _ _ K,
      Real.logb_pow _ _ K] at hlog_up
    have hdiff_eq : (Real.logb 2 (1 + (c : ℂ) • W).det.re - (K : ℝ) * Real.logb 2 p_c) - limVal =
        Real.logb 2 (W⁻¹ + (c : ℂ) • 1).det.re - (K : ℝ) * Real.logb 2 c := by
      dsimp only [limVal]
      rw [hdet_prod, Real.logb_mul hW_det_pos.ne' hWc_pos.ne',
        Real.logb_div hpc_pos.ne' hϱ.ne', mul_sub]
      ring
    rw [hdiff_eq]
    exact ⟨sub_nonneg.mpr hlog_lo, sub_le_iff_le_add'.mpr hlog_up⟩
  have hlim_zero : Filter.Tendsto
      (fun p_c : ℝ ↦ (Real.logb 2 (1 + ((p_c / ϱ_sq : ℝ) : ℂ) • W).det.re -
        (K : ℝ) * Real.logb 2 p_c) - limVal) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun p_c : ℝ ↦ (K : ℝ) * (p_c / ϱ_sq)) Filter.atTop Filter.atTop := by
      have hdiv : Filter.Tendsto (fun p_c : ℝ ↦ p_c / ϱ_sq) Filter.atTop Filter.atTop := by
        simpa [div_eq_mul_inv] using
          Filter.Tendsto.atTop_mul_const (inv_pos.mpr hϱ) Filter.tendsto_id
      exact Filter.Tendsto.const_mul_atTop hK_pos hdiv
    have h2 : Filter.Tendsto (fun p_c : ℝ ↦ 1 + W⁻¹.trace.re / ((K : ℝ) * (p_c / ϱ_sq)))
        Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (h1.const_div_atTop W⁻¹.trace.re)
    have h3 : Filter.Tendsto
        (fun p_c : ℝ ↦ (K : ℝ) * Real.logb 2 (1 + W⁻¹.trace.re / ((K : ℝ) * (p_c / ϱ_sq))))
        Filter.atTop (nhds 0) := by
      simpa [Real.logb_one] using (h2.logb one_ne_zero).const_mul (K : ℝ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
      (hev_diff.mono fun _ h ↦ h.1) (hev_diff.mono fun _ h ↦ h.2)
  simpa using hlim_zero.add_const limVal

private lemma tendsto_slotECR_sub_log {N K : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N)
    {ϱ_sq : ℝ} (hϱ : 0 < ϱ_sq) :
    Filter.Tendsto
      (fun p_c : ℝ ↦
        (∫ cols, uplinkSlotCR (colsToMatrix cols) p_c ϱ_sq
          ∂stdComplexGaussianMatrixMeasure N K) - (K : ℝ) * Real.logb 2 p_c)
      Filter.atTop
      (nhds ((1 / Real.log 2) * ∑ t ∈ Finset.range K,
        ((∑ a ∈ Finset.Icc 1 (N - t - 1), (1 / (a : ℝ))) - Real.eulerMascheroniConstant) -
        (K : ℝ) * Real.logb 2 ϱ_sq)) := by
  let bound : (Fin K → Fin N → ℂ) → ℝ := fun cols ↦
    |Real.logb 2 ((colsToMatrix cols)ᴴ * colsToMatrix cols).det.re| +
      frobNormSq cols / Real.log 2 + (K : ℝ) * |Real.logb 2 ϱ_sq|
  have hR_one : ∀ _ : Fin K, (1 : Matrix (Fin N) (Fin N) ℂ).PosDef := fun _ ↦ Matrix.PosDef.one
  have habs_log2 : Integrable
      (fun cols ↦ |Real.logb 2 ((colsToMatrix cols)ᴴ * colsToMatrix cols).det.re|)
      (stdComplexGaussianMatrixMeasure N K) := by
    have heq : (fun cols : Fin K → Fin N → ℂ ↦
          |Real.logb 2 ((colsToMatrix cols)ᴴ * colsToMatrix cols).det.re|) =
        fun cols ↦ (1 / Real.log 2) *
          |Real.log ((colsToMatrix cols)ᴴ * colsToMatrix cols).det.re| := by
      ext cols
      rw [Real.logb, abs_div, abs_of_pos (Real.log_pos one_lt_two), div_eq_mul_inv, one_div,
        mul_comm]
    rw [heq]
    exact (integrable_abs_log_det_gram_complexGaussianMatrixMeasure hKN hR_one).const_mul _
  have hbound_int : Integrable bound (stdComplexGaussianMatrixMeasure N K) := by
    have hfrob : Integrable (fun cols ↦ frobNormSq cols / Real.log 2)
        (stdComplexGaussianMatrixMeasure N K) := by
      rw [stdComplexGaussianMatrixMeasure_def]
      simpa [div_eq_mul_inv] using
        (integrable_frobNormSq_complexGaussianMatrixMeasure hR_one).mul_const (Real.log 2)⁻¹
    exact (habs_log2.add hfrob).add (integrable_const _)
  have hmeas : ∀ᶠ p_c : ℝ in Filter.atTop, AEStronglyMeasurable
      (fun cols ↦ uplinkSlotCR (colsToMatrix cols) p_c ϱ_sq - (K : ℝ) * Real.logb 2 p_c)
      (stdComplexGaussianMatrixMeasure N K) := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with p_c hpc
    exact (((continuous_uplinkSlotCR hpc hϱ).comp continuous_colsToMatrix).sub
      continuous_const).aestronglyMeasurable
  have hae_bound : ∀ᶠ p_c : ℝ in Filter.atTop,
      ∀ᵐ cols ∂stdComplexGaussianMatrixMeasure N K,
        ‖uplinkSlotCR (colsToMatrix cols) p_c ϱ_sq - (K : ℝ) * Real.logb 2 p_c‖ ≤ bound cols := by
    filter_upwards [Filter.eventually_ge_atTop ϱ_sq] with p_c hpc_ge
    filter_upwards [ae_posDef_gram_stdComplexGaussianMatrixMeasure hKN] with cols hW
    have hrew : uplinkSlotCR (colsToMatrix cols) p_c ϱ_sq =
        Real.logb 2 (1 + ((p_c / ϱ_sq : ℝ) : ℂ) •
          ((colsToMatrix cols)ᴴ * colsToMatrix cols)).det.re := by
      rw [uplinkSlotCR_def, det_one_add_smul_self_mul_conjTranspose]
    dsimp only [bound]
    rw [hrew, frobNormSq_eq_trace_gram]
    exact norm_logb_one_add_smul_posDef_sub_le hW hϱ hpc_ge
  have hae_lim : ∀ᵐ cols ∂stdComplexGaussianMatrixMeasure N K,
      Filter.Tendsto
        (fun p_c ↦ uplinkSlotCR (colsToMatrix cols) p_c ϱ_sq - (K : ℝ) * Real.logb 2 p_c)
        Filter.atTop
        (nhds (Real.logb 2 ((colsToMatrix cols)ᴴ * colsToMatrix cols).det.re -
          (K : ℝ) * Real.logb 2 ϱ_sq)) := by
    filter_upwards [ae_posDef_gram_stdComplexGaussianMatrixMeasure hKN] with cols hW
    simpa only [uplinkSlotCR_def, det_one_add_smul_self_mul_conjTranspose] using
      tendsto_logb_one_add_smul_posDef hK hW hϱ
  have hint_lim :
      (∫ cols, (Real.logb 2 ((colsToMatrix cols)ᴴ * colsToMatrix cols).det.re -
          (K : ℝ) * Real.logb 2 ϱ_sq) ∂stdComplexGaussianMatrixMeasure N K) =
      (1 / Real.log 2) * ∑ t ∈ Finset.range K,
        ((∑ a ∈ Finset.Icc 1 (N - t - 1), (1 / (a : ℝ))) - Real.eulerMascheroniConstant) -
      (K : ℝ) * Real.logb 2 ϱ_sq := by
    have hm : AEStronglyMeasurable
        (fun cols : Fin K → Fin N → ℂ ↦
          Real.logb 2 ((colsToMatrix cols)ᴴ * colsToMatrix cols).det.re)
        (stdComplexGaussianMatrixMeasure N K) := by
      have hc : Continuous (fun cols : Fin K → Fin N → ℂ ↦
          ((colsToMatrix cols)ᴴ * colsToMatrix cols).det.re) :=
        Complex.continuous_re.comp
          (continuous_colsToMatrix.matrix_conjTranspose.matrix_mul
            continuous_colsToMatrix).matrix_det
      exact ((Real.measurable_log.comp hc.measurable).div_const (Real.log 2)).aestronglyMeasurable
    have hlog2_int := habs_log2.mono' hm
      (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs])
    rw [integral_sub hlog2_int (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_log2_det_gram_stdComplexGaussianMatrixMeasure hKN]
  have hdct :=
    tendsto_integral_filter_of_dominated_convergence bound hmeas hae_bound hbound_int hae_lim
  rw [hint_lim] at hdct
  refine hdct.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with p_c hpc
  rw [integral_sub (integrable_uplinkSlotCR_cols hpc hϱ) (integrable_const _),
    integral_const, probReal_univ, one_smul]

private lemma tendsto_div_logb_of_sub_logb_tendsto {f : ℝ → ℝ} {s c : ℝ}
    (h : Filter.Tendsto (fun p : ℝ ↦ f p - s * Real.logb 2 p) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun p : ℝ ↦ f p / Real.logb 2 p) Filter.atTop (nhds s) := by
  have hlog2 : Filter.Tendsto (fun p : ℝ ↦ Real.logb 2 p) Filter.atTop Filter.atTop := by
    simp_rw [Real.logb, div_eq_mul_inv]
    exact Filter.Tendsto.atTop_mul_const (inv_pos.mpr (Real.log_pos one_lt_two))
      Real.tendsto_log_atTop
  have hdiv_zero : Filter.Tendsto
      (fun p : ℝ ↦ (f p - s * Real.logb 2 p) / Real.logb 2 p) Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun p : ℝ ↦ (Real.logb 2 p)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hlog2
    simpa [div_eq_mul_inv] using h.mul hinv
  have hev : ∀ᶠ p : ℝ in Filter.atTop,
      s + (f p - s * Real.logb 2 p) / Real.logb 2 p = f p / Real.logb 2 p := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with p hp1
    have hne : Real.logb 2 p ≠ 0 := (Real.logb_pos one_lt_two hp1).ne'
    field_simp
    ring
  exact (by simpa using tendsto_const_nhds.add hdiv_zero :
    Filter.Tendsto (fun p : ℝ ↦ s + (f p - s * Real.logb 2 p) / Real.logb 2 p)
      Filter.atTop (nhds s)).congr' hev

private lemma one_add_mul_lt_rpow_of_one_lt {r x : ℝ} (hr : 1 < r) (hx : 0 < x) :
    1 + r * x < (1 + x) ^ r := by
  let g : ℝ → ℝ := fun t ↦ (1 + t) ^ r - (1 + r * t)
  have hcont : ContinuousOn g (Set.Icc 0 x) := by
    refine ContinuousOn.sub ?_ (by fun_prop)
    exact (continuous_const.add continuous_id).continuousOn.rpow_const fun t ht ↦
      Or.inl (by simp; linarith [ht.1])
  have hderiv : ∀ t ∈ Set.Ioo 0 x, HasDerivAt g (r * ((1 + t) ^ (r - 1) - 1)) t := by
    intro t ht
    have h1 : HasDerivAt (fun y : ℝ ↦ (1 + y) ^ r) (1 * r * (1 + t) ^ (r - 1)) t :=
      ((hasDerivAt_id t).const_add 1).rpow_const (Or.inl (by simp; linarith [ht.1]))
    have h2 : HasDerivAt (fun y : ℝ ↦ 1 + r * y) (r * 1) t :=
      ((hasDerivAt_id t).const_mul r).const_add 1
    exact (h1.sub h2).congr_deriv (by ring)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hx hcont hderiv
  have hc1 : 1 < 1 + c := by linarith [hc.1]
  have hpow : 1 < (1 + c) ^ (r - 1) := Real.one_lt_rpow hc1 (sub_pos.mpr hr)
  have hpos_slope : 0 < r * ((1 + c) ^ (r - 1) - 1) :=
    mul_pos (zero_lt_one.trans hr) (sub_pos.mpr hpow)
  rw [hslope, sub_zero, div_pos_iff_of_pos_right hx] at hpos_slope
  have hg0 : g 0 = 0 := by simp [g]
  dsimp only [g] at hpos_slope
  linarith

private lemma posSemidef_conjTranspose_mul_posSemidef_mul {M L : ℕ}
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosSemidef)
    (S : Matrix (Fin M) (Fin L) ℂ) : (Sᴴ * R_T * S).PosSemidef := by
  let U : Matrix (Fin M) (Fin M) ℂ := hRT.isHermitian.eigenvectorUnitary
  let Dsqrt : Matrix (Fin M) (Fin M) ℂ :=
    Matrix.diagonal (fun m ↦ (Real.sqrt (hRT.isHermitian.eigenvalues m) : ℂ))
  have hD_herm : Dsqrtᴴ = Dsqrt := by
    ext i j; simp only [Dsqrt, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  have hD_sq : Dsqrt * Dsqrt = Matrix.diagonal (RCLike.ofReal ∘ hRT.isHermitian.eigenvalues) := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, Function.comp_apply]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hRT.eigenvalues_nonneg i),
        RCLike.ofReal_eq_complex_ofReal]
    · simp [hij]
  have hR_spec : R_T = U * Matrix.diagonal (RCLike.ofReal ∘ hRT.isHermitian.eigenvalues) * Uᴴ := by
    rw [← Matrix.star_eq_conjTranspose]
    simpa [U, Unitary.conjStarAlgAut_apply] using hRT.isHermitian.spectral_theorem
  have hfactor : Sᴴ * R_T * S = (Dsqrt * (Uᴴ * S))ᴴ * (Dsqrt * (Uᴴ * S)) := by
    rw [hR_spec, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hD_herm]
    have hreassoc : (Sᴴ * U * Dsqrt) * (Dsqrt * (Uᴴ * S)) =
        Sᴴ * U * (Dsqrt * Dsqrt) * Uᴴ * S := by simp only [Matrix.mul_assoc]
    rw [hreassoc, hD_sq]; simp only [Matrix.mul_assoc]
  rw [hfactor]; exact Matrix.posSemidef_conjTranspose_mul_self (Dsqrt * (Uᴴ * S))

private lemma trace_mul_re_nonneg_of_posSemidef {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  let U : Matrix (Fin n) (Fin n) ℂ := hB.isHermitian.eigenvectorUnitary
  have hB_spec : B = U * Matrix.diagonal (RCLike.ofReal ∘ hB.isHermitian.eigenvalues) * Uᴴ := by
    rw [← Matrix.star_eq_conjTranspose]
    simpa [U, Unitary.conjStarAlgAut_apply] using hB.isHermitian.spectral_theorem
  have hUAU : (Uᴴ * A * U).PosSemidef := by
    simpa [Matrix.mul_assoc] using hA.conjTranspose_mul_mul_same U
  rw [hB_spec, ← Matrix.mul_assoc A, Matrix.trace_mul_comm, ← Matrix.mul_assoc Uᴴ,
    ← Matrix.mul_assoc (Uᴴ * A)]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (hB.eigenvalues_nonneg i)
  have hdiag : (0 : ℂ) ≤ star (Pi.single i 1) ⬝ᵥ (Uᴴ * A * U) *ᵥ (Pi.single i 1) :=
    hUAU.dotProduct_mulVec_nonneg (Pi.single i 1)
  have heq : star (Pi.single i 1) ⬝ᵥ (Uᴴ * A * U) *ᵥ (Pi.single i 1) = (Uᴴ * A * U) i i := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [heq] at hdiag
  exact (Complex.nonneg_iff.mp hdiag).1

private lemma zero_le_maxSensingRate_of_nonneg (M N L : ℕ)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosSemidef)
    {σ_sq p_s : ℝ} (hσ : 0 ≤ σ_sq) (hps : 0 ≤ p_s) :
    0 ≤ maxSensingRate M N L R_T σ_sq p_s := by
  have h0_mem : (0 : Matrix (Fin M) (Fin L) ℂ) ∈ {S | SatisfiesRadarPower S p_s} :=
    satisfiesRadarPower_zero hps
  have h0_val : sensingMIFormula N L R_T σ_sq 0 = 0 := by rw [sensingMIFormula_def]; simp
  have hbdd : BddAbove ((fun S : Matrix (Fin M) (Fin L) ℂ ↦ sensingMIFormula N L R_T σ_sq S) ''
      {S | SatisfiesRadarPower S p_s}) := by
    rcases hσ.eq_or_lt with rfl | hσ_pos
    · refine ⟨0, ?_⟩; rintro _ ⟨S, _, rfl⟩; dsimp only; rw [sensingMIFormula_def]; simp
    · let c : ℝ := σ_sq⁻¹
      have hc : 0 < c := inv_pos.mpr hσ_pos
      refine ⟨(N : ℝ) * ((c * R_T.trace.re * p_s) / Real.log 2), ?_⟩
      rintro _ ⟨S, hS, rfl⟩
      dsimp only
      rw [sensingMIFormula_def]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
      have hB : ((c : ℂ) • (Sᴴ * R_T * S)).PosSemidef :=
        (posSemidef_conjTranspose_mul_posSemidef_mul hRT S).smul (Complex.le_def.mpr ⟨hc.le, rfl⟩)
      have htr_SRS : (Sᴴ * R_T * S).trace.re ≤ R_T.trace.re * p_s := by
        have hdiff_psd : ((R_T.trace.re : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - R_T).PosSemidef :=
          Matrix.le_iff.mp (posSemidef_le_trace_smul_one hRT)
        have htr_nonneg : 0 ≤ (((R_T.trace.re : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - R_T) *
            (S * Sᴴ)).trace.re :=
          trace_mul_re_nonneg_of_posSemidef hdiff_psd (Matrix.posSemidef_self_mul_conjTranspose S)
        rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
          Matrix.trace_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul,
          Matrix.trace_mul_comm R_T (S * Sᴴ), ← Matrix.trace_mul_cycle Sᴴ R_T S, sub_nonneg]
          at htr_nonneg
        exact htr_nonneg.trans (mul_le_mul_of_nonneg_left hS (Complex.le_def.mp hRT.trace_nonneg).1)
      rw [Real.logb]
      refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
      have htrB : ((c : ℂ) • (Sᴴ * R_T * S)).trace.re = c * (Sᴴ * R_T * S).trace.re := by
        rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      calc Real.log (1 + (c : ℂ) • (Sᴴ * R_T * S)).det.re
          ≤ ((c : ℂ) • (Sᴴ * R_T * S)).trace.re := log_det_one_add_le_trace hB
        _ = c * (Sᴴ * R_T * S).trace.re := htrB
        _ ≤ c * (R_T.trace.re * p_s) := mul_le_mul_of_nonneg_left htr_SRS hc.le
        _ = c * R_T.trace.re * p_s := by ring
  rw [maxSensingRate_def]
  exact mul_nonneg (by positivity) (h0_val ▸ le_csSup hbdd ⟨0, h0_mem, rfl⟩)

/-! ### 1. Uplink outage probability asymptotic and diversity order -/

private def maxVarrhoSq {M L : ℕ} (hL : 1 ≤ L) (S : Matrix (Fin M) (Fin L) ℂ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  Finset.sup' Finset.univ ⟨⟨0, hL⟩, Finset.mem_univ _⟩
    (fun l : Fin L ↦ varrhoSq R_T (fun m ↦ S m l))

private lemma maxVarrhoSq_pos {M L : ℕ} (hL : 1 ≤ L) (S : Matrix (Fin M) (Fin L) ℂ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) : 0 < maxVarrhoSq hL S R_T :=
  zero_lt_one.trans_le ((one_le_varrhoSq R_T _).trans
    (Finset.le_sup' (fun j : Fin L ↦ varrhoSq R_T (fun m ↦ S m j)) (Finset.mem_univ ⟨0, hL⟩)))

private lemma varrhoSq_le_maxVarrhoSq {M L : ℕ} (hL : 1 ≤ L) (S : Matrix (Fin M) (Fin L) ℂ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (l : Fin L) :
    varrhoSq R_T (fun m ↦ S m l) ≤ maxVarrhoSq hL S R_T :=
  Finset.le_sup' (fun j : Fin L ↦ varrhoSq R_T (fun m ↦ S m j)) (Finset.mem_univ l)

private lemma uplinkOutageProb_le_gamma_Iic {M N K L : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (S : Matrix (Fin M) (Fin L) ℂ) (R_T : Matrix (Fin M) (Fin M) ℂ) (targetRate : ℝ)
    {p_c : ℝ} (hpc : 0 < p_c) :
    uplinkOutageProb M N K L p_c targetRate S R_T ≤
      (gammaMeasure ((N * K : ℕ) : ℝ) 1).real
        (Set.Iic ((maxVarrhoSq hL S R_T * (2 : ℝ) ^ targetRate) / p_c)) := by
  have hϱ_max_pos : 0 < maxVarrhoSq hL S R_T := maxVarrhoSq_pos hL S R_T
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hsub : {cols : Fin K → Fin N → ℂ | uplinkSumCRFromCols cols p_c S R_T < targetRate} ⊆
      {cols | frobNormSq cols ≤ maxVarrhoSq hL S R_T * (2 : ℝ) ^ targetRate / p_c} := by
    intro cols hlt
    simp only [Set.mem_ofPred_eq] at hlt ⊢
    have hslot_ge : ∀ l : Fin L,
        Real.logb 2 (1 + (p_c / maxVarrhoSq hL S R_T) * frobNormSq cols) ≤
          uplinkSlotCR (colsToMatrix cols) p_c (varrhoSq R_T (fun m ↦ S m l)) := fun l ↦ by
      have hϱ_l_pos : 0 < varrhoSq R_T (fun m ↦ S m l) := varrhoSq_pos R_T _
      exact (Real.logb_le_logb_of_le one_lt_two (by positivity [frobNormSq_nonneg cols])
        (add_le_add_right (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left hpc.le hϱ_l_pos (varrhoSq_le_maxVarrhoSq hL S R_T l))
          (frobNormSq_nonneg cols)) 1)).trans
        (logb_le_uplinkSlotCR cols hpc.le hϱ_l_pos)
    have hsum_ge : Real.logb 2 (1 + (p_c / maxVarrhoSq hL S R_T) * frobNormSq cols) ≤
        uplinkSumCRFromCols cols p_c S R_T := by
      rw [uplinkSumCRFromCols_def, uplinkSumCR_def, one_div, le_inv_mul_iff₀ hL_pos]
      simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) fun l _ ↦ hslot_ge l
    have hexp_lt : 1 + (p_c / maxVarrhoSq hL S R_T) * frobNormSq cols < (2 : ℝ) ^ targetRate :=
      (Real.logb_lt_iff_lt_rpow one_lt_two
        (by positivity [frobNormSq_nonneg cols])).mp (lt_of_le_of_lt hsum_ge hlt)
    rw [le_div_iff₀ hpc]
    calc frobNormSq cols * p_c
        = maxVarrhoSq hL S R_T * ((p_c / maxVarrhoSq hL S R_T) * frobNormSq cols) := by field_simp
      _ ≤ maxVarrhoSq hL S R_T * (2 : ℝ) ^ targetRate :=
          mul_le_mul_of_nonneg_left (by linarith) hϱ_max_pos.le
  rw [uplinkOutageProb_def, ← measureReal_frobNormSq_Iic N K hN hK]
  exact measureReal_mono hsub

/-- High-SNR asymptotic tail bound $P_{\mathrm{u}} = O(p_{\mathrm{c}}^{-NK})$ for the uplink sum
communication rate outage probability. -/
theorem uplinkOutageProb_isBigO {M N K L : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (S : Matrix (Fin M) (Fin L) ℂ) (R_T : Matrix (Fin M) (Fin M) ℂ) (targetRate : ℝ) :
    Asymptotics.IsBigO Filter.atTop
      (fun p_c : ℝ ↦ uplinkOutageProb M N K L p_c targetRate S R_T)
      (fun p_c : ℝ ↦ p_c ^ (-((N * K : ℕ) : ℝ))) := by
  have hϱ_max_pos : 0 < maxVarrhoSq hL S R_T := maxVarrhoSq_pos hL S R_T
  refine isBigO_of_gamma_Iic_le hN hK (fun p_c ↦ uplinkOutageProb_nonneg M N K L p_c _ S R_T)
    (maxVarrhoSq hL S R_T * (2 : ℝ) ^ targetRate) (by positivity) ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with p_c hpc
  exact uplinkOutageProb_le_gamma_Iic hN hK hL S R_T targetRate hpc

/-- Exact uplink diversity order $KN$ for any positive target communication rate. -/
theorem uplinkDiversityOrder {M N K L : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (S : Matrix (Fin M) (Fin L) ℂ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    {targetRate : ℝ} (htarget : 0 < targetRate) :
    Filter.Tendsto
      (fun p_c : ℝ ↦
        -Real.log (uplinkOutageProb M N K L p_c targetRate S R_T) / Real.log p_c)
      Filter.atTop (nhds ((N * K : ℕ) : ℝ)) := by
  have hϱ_max_pos : 0 < maxVarrhoSq hL S R_T := maxVarrhoSq_pos hL S R_T
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  let δ : ℝ := (2 : ℝ) ^ (targetRate / (N : ℝ)) - 1
  have hδ_pos : 0 < δ := sub_pos.mpr (Real.one_lt_rpow one_lt_two (div_pos htarget hN_pos))
  refine tendsto_neg_log_div_log_of_gamma_bounds hN hK (δ / 2)
    (maxVarrhoSq hL S R_T * (2 : ℝ) ^ targetRate) (half_pos hδ_pos) (by positivity) ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with p_c hpc
  refine ⟨?_, uplinkOutageProb_le_gamma_Iic hN hK hL S R_T targetRate hpc⟩
  have hsub_lo : {cols : Fin K → Fin N → ℂ | frobNormSq cols ≤ (δ / 2) / p_c} ⊆
      {cols | uplinkSumCRFromCols cols p_c S R_T < targetRate} := by
    intro cols hle
    simp only [Set.mem_ofPred_eq] at hle ⊢
    have hpf : p_c * frobNormSq cols < δ := by
      calc p_c * frobNormSq cols ≤ p_c * ((δ / 2) / p_c) := mul_le_mul_of_nonneg_left hle hpc.le
        _ = δ / 2 := mul_div_cancel₀ _ hpc.ne'
        _ < δ := half_lt_self hδ_pos
    have harg_lt : 1 + p_c * frobNormSq cols < (2 : ℝ) ^ (targetRate / (N : ℝ)) := by
      dsimp only [δ] at hpf; linarith
    have hNlog_lt : (N : ℝ) * Real.logb 2 (1 + p_c * frobNormSq cols) < targetRate :=
      (lt_div_iff₀' hN_pos).mp
        ((Real.logb_lt_iff_lt_rpow one_lt_two (by positivity [frobNormSq_nonneg cols])).mpr harg_lt)
    have hslot_le : ∀ l : Fin L,
        uplinkSlotCR (colsToMatrix cols) p_c (varrhoSq R_T (fun m ↦ S m l)) ≤
          (N : ℝ) * Real.logb 2 (1 + p_c * frobNormSq cols) := fun l ↦ by
      have hϱ_l_ge : 1 ≤ varrhoSq R_T (fun m ↦ S m l) := one_le_varrhoSq R_T _
      refine (uplinkSlotCR_le_nat_mul_logb hN cols hpc.le (zero_lt_one.trans_le hϱ_l_ge)).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two
        (by positivity [frobNormSq_nonneg cols]) ?_) hN_pos.le
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        (div_le_self hpc.le hϱ_l_ge) (frobNormSq_nonneg cols)) 1
    have hsum_le : uplinkSumCRFromCols cols p_c S R_T ≤
        (N : ℝ) * Real.logb 2 (1 + p_c * frobNormSq cols) := by
      rw [uplinkSumCRFromCols_def, uplinkSumCR_def, one_div, mul_comm ((L : ℝ)⁻¹),
        mul_inv_le_iff₀ hL_pos]
      simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) fun l _ ↦ hslot_le l
    exact lt_of_le_of_lt hsum_le hNlog_lt
  rw [uplinkOutageProb_def, ← measureReal_frobNormSq_Iic N K hN hK]
  exact measureReal_mono hsub_lo

/-! ### 2. Uplink ergodic communication rate asymptotic and published formula counterexample -/

/-- Repaired high-SNR affine asymptotic of the uplink ergodic communication rate: as
$p_{\mathrm{c}} \to \infty$, $\mathcal{R}_{\mathrm{u}, \mathrm{c}} - K \log_2 p_{\mathrm{c}}$
converges to $(\ln 2)^{-1} \sum_{t=0}^{K-1} (\sum_{a=1}^{N-t-1} a^{-1} - \gamma) -
\frac{K}{L} \sum_{l=1}^L \log_2 \varrho_l^2$. -/
theorem uplinkECR_sub_log_tendsto {M N K L : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N) (hL : 1 ≤ L)
    (S : Matrix (Fin M) (Fin L) ℂ) (R_T : Matrix (Fin M) (Fin M) ℂ) :
    Filter.Tendsto
      (fun p_c : ℝ ↦ uplinkECR M N K L p_c S R_T - (K : ℝ) * Real.logb 2 p_c)
      Filter.atTop
      (nhds ((1 / Real.log 2) * ∑ t ∈ Finset.range K,
        ((∑ a ∈ Finset.Icc 1 (N - t - 1), (1 / (a : ℝ))) - Real.eulerMascheroniConstant) -
        ((K : ℝ) / (L : ℝ)) * ∑ l : Fin L, Real.logb 2 (varrhoSq R_T (fun m ↦ S m l)))) := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hL_ne : (L : ℝ) ≠ 0 := hL_pos.ne'
  let C_wish : ℝ := (1 / Real.log 2) * ∑ t ∈ Finset.range K,
    ((∑ a ∈ Finset.Icc 1 (N - t - 1), (1 / (a : ℝ))) - Real.eulerMascheroniConstant)
  have hslot_lim : ∀ l : Fin L, Filter.Tendsto
      (fun p_c : ℝ ↦
        (∫ cols, uplinkSlotCR (colsToMatrix cols) p_c (varrhoSq R_T (fun m ↦ S m l))
          ∂stdComplexGaussianMatrixMeasure N K) - (K : ℝ) * Real.logb 2 p_c)
      Filter.atTop (nhds (C_wish - (K : ℝ) * Real.logb 2 (varrhoSq R_T (fun m ↦ S m l)))) :=
    fun l ↦ tendsto_slotECR_sub_log hK hKN (varrhoSq_pos R_T _)
  have hsum_lim : Filter.Tendsto
      (fun p_c : ℝ ↦
        (1 / (L : ℝ)) * ∑ l : Fin L,
          ((∫ cols, uplinkSlotCR (colsToMatrix cols) p_c (varrhoSq R_T (fun m ↦ S m l))
            ∂stdComplexGaussianMatrixMeasure N K) - (K : ℝ) * Real.logb 2 p_c))
      Filter.atTop
      (nhds ((1 / (L : ℝ)) * ∑ l : Fin L,
        (C_wish - (K : ℝ) * Real.logb 2 (varrhoSq R_T (fun m ↦ S m l))))) :=
    (tendsto_finsetSum Finset.univ fun l _ ↦ hslot_lim l).const_mul (1 / (L : ℝ))
  have hev : ∀ᶠ p_c : ℝ in Filter.atTop,
      (1 / (L : ℝ)) * ∑ l : Fin L,
        ((∫ cols, uplinkSlotCR (colsToMatrix cols) p_c (varrhoSq R_T (fun m ↦ S m l))
          ∂stdComplexGaussianMatrixMeasure N K) - (K : ℝ) * Real.logb 2 p_c) =
      uplinkECR M N K L p_c S R_T - (K : ℝ) * Real.logb 2 p_c := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with p_c hpc
    have hint_sum : (∫ cols, ∑ l : Fin L,
          uplinkSlotCR (colsToMatrix cols) p_c (varrhoSq R_T (fun m ↦ S m l))
          ∂stdComplexGaussianMatrixMeasure N K) =
        ∑ l : Fin L, ∫ cols,
          uplinkSlotCR (colsToMatrix cols) p_c (varrhoSq R_T (fun m ↦ S m l))
          ∂stdComplexGaussianMatrixMeasure N K :=
      integral_finsetSum Finset.univ fun l _ ↦
        integrable_uplinkSlotCR_cols hpc (varrhoSq_pos R_T _)
    rw [uplinkECR_def]
    simp_rw [uplinkSumCRFromCols_def, uplinkSumCR_def]
    rw [integral_const_mul, hint_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub]
    congr 1
    field_simp
  have hlim_eq : (1 / (L : ℝ)) * ∑ l : Fin L,
      (C_wish - (K : ℝ) * Real.logb 2 (varrhoSq R_T (fun m ↦ S m l))) =
      C_wish - ((K : ℝ) / (L : ℝ)) * ∑ l : Fin L, Real.logb 2 (varrhoSq R_T (fun m ↦ S m l)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, mul_sub]
    congr 1 <;> field_simp
  rw [← hlim_eq]
  exact hsum_lim.congr' hev

/-- High-SNR slope $K$ of the uplink ergodic communication rate. -/
theorem uplinkECR_highSNR_slope {M N K L : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N) (hL : 1 ≤ L)
    (S : Matrix (Fin M) (Fin L) ℂ) (R_T : Matrix (Fin M) (Fin M) ℂ) :
    Filter.Tendsto (fun p_c : ℝ ↦ uplinkECR M N K L p_c S R_T / Real.logb 2 p_c)
      Filter.atTop (nhds (K : ℝ)) :=
  tendsto_div_logb_of_sub_logb_tendsto (uplinkECR_sub_log_tendsto hK hKN hL S R_T)

/-- The asymptotic uplink ECR offset expression printed in `Manuscript.tex` (with $M - t - 1$ in
place of $N - t - 1$). -/
@[expose] def publishedUplinkECRAsymptotic (M K L : ℕ) (S : Matrix (Fin M) (Fin L) ℂ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  (1 / Real.log 2) * ∑ t ∈ Finset.range K,
    ((∑ a ∈ Finset.Icc 1 (M - t - 1), (1 / (a : ℝ))) - Real.eulerMascheroniConstant) -
  ((K : ℝ) / (L : ℝ)) * ∑ l : Fin L, Real.logb 2 (varrhoSq R_T (fun m ↦ S m l))

/-- Definitional unfolding of `publishedUplinkECRAsymptotic`. -/
theorem publishedUplinkECRAsymptotic_def (M K L : ℕ) (S : Matrix (Fin M) (Fin L) ℂ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) :
    publishedUplinkECRAsymptotic M K L S R_T =
      (1 / Real.log 2) * ∑ t ∈ Finset.range K,
        ((∑ a ∈ Finset.Icc 1 (M - t - 1), (1 / (a : ℝ))) - Real.eulerMascheroniConstant) -
      ((K : ℝ) / (L : ℝ)) * ∑ l : Fin L, Real.logb 2 (varrhoSq R_T (fun m ↦ S m l)) := rfl

/-- Compiling counterexample showing that the published asymptotic uplink ECR formula with
$M - t - 1$ differs from the true limit for $M = 2, N = 1, K = 1, L = 2$, $\mathbf{R}_{\mathrm{T}} =
\mathbf{I}_2$, and $\mathbf{S} = \mathbf{0}$, where all standing assumptions of the paper hold. -/
theorem published_theorem5_formula_false :
    (1 : Matrix (Fin 2) (Fin 2) ℂ).PosDef ∧
    SatisfiesRadarPower (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 ∧
    Filter.Tendsto
      (fun p_c : ℝ ↦
        uplinkECR 2 1 1 2 p_c (0 : Matrix (Fin 2) (Fin 2) ℂ)
          (1 : Matrix (Fin 2) (Fin 2) ℂ) - (1 : ℝ) * Real.logb 2 p_c)
      Filter.atTop (nhds (-Real.eulerMascheroniConstant / Real.log 2)) ∧
    publishedUplinkECRAsymptotic 2 1 2 (0 : Matrix (Fin 2) (Fin 2) ℂ)
      (1 : Matrix (Fin 2) (Fin 2) ℂ) = (1 - Real.eulerMascheroniConstant) / Real.log 2 ∧
    publishedUplinkECRAsymptotic 2 1 2 (0 : Matrix (Fin 2) (Fin 2) ℂ)
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ -Real.eulerMascheroniConstant / Real.log 2 := by
  have hcol : ∀ l : Fin 2, (fun m : Fin 2 ↦ (0 : Matrix (Fin 2) (Fin 2) ℂ) m l) = 0 :=
    fun _ ↦ rfl
  have hlim_raw : Filter.Tendsto
      (fun p_c : ℝ ↦
        uplinkECR 2 1 1 2 p_c (0 : Matrix (Fin 2) (Fin 2) ℂ)
          (1 : Matrix (Fin 2) (Fin 2) ℂ) - (1 : ℝ) * Real.logb 2 p_c)
      Filter.atTop
      (nhds ((1 / Real.log 2) * ∑ t ∈ Finset.range 1,
        ((∑ a ∈ Finset.Icc 1 (1 - t - 1), (1 / (a : ℝ))) - Real.eulerMascheroniConstant) -
        ((1 : ℝ) / (2 : ℝ)) * ∑ l : Fin 2,
          Real.logb 2 (varrhoSq (1 : Matrix (Fin 2) (Fin 2) ℂ)
            (fun m ↦ (0 : Matrix (Fin 2) (Fin 2) ℂ) m l)))) := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using
      uplinkECR_sub_log_tendsto (M := 2) (N := 1) (K := 1) (L := 2)
        le_rfl le_rfl (by omega)
        (0 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hlim_val :
      (1 / Real.log 2) * ∑ t ∈ Finset.range 1,
        ((∑ a ∈ Finset.Icc 1 (1 - t - 1), (1 / (a : ℝ))) - Real.eulerMascheroniConstant) -
      ((1 : ℝ) / (2 : ℝ)) * ∑ l : Fin 2,
        Real.logb 2 (varrhoSq (1 : Matrix (Fin 2) (Fin 2) ℂ)
          (fun m ↦ (0 : Matrix (Fin 2) (Fin 2) ℂ) m l)) =
      -Real.eulerMascheroniConstant / Real.log 2 := by
    simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, Nat.sub_self,
      Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, hcol, varrhoSq_zero, Real.logb_one]
    ring
  have hpub : publishedUplinkECRAsymptotic 2 1 2 (0 : Matrix (Fin 2) (Fin 2) ℂ)
      (1 : Matrix (Fin 2) (Fin 2) ℂ) = (1 - Real.eulerMascheroniConstant) / Real.log 2 := by
    rw [publishedUplinkECRAsymptotic_def]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
      show 2 - 1 = 1 from rfl, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one,
      hcol, varrhoSq_zero, Real.logb_one]
    ring
  have hne : (1 - Real.eulerMascheroniConstant) / Real.log 2 ≠
      -Real.eulerMascheroniConstant / Real.log 2 := by
    intro heq
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have hnum := (div_left_inj₀ hlog2).mp heq
    linarith
  exact ⟨Matrix.PosDef.one, satisfiesRadarPower_zero le_rfl,
    hlim_val ▸ hlim_raw, hpub, hpub ▸ hne⟩

/-- Direct non-convergence of the high-SNR uplink ECR difference to `publishedUplinkECRAsymptotic`
on the benchmark counterexample. -/
theorem not_tendsto_publishedUplinkECRAsymptotic :
    ¬ Filter.Tendsto
      (fun p_c : ℝ ↦
        uplinkECR 2 1 1 2 p_c (0 : Matrix (Fin 2) (Fin 2) ℂ)
          (1 : Matrix (Fin 2) (Fin 2) ℂ) - (1 : ℝ) * Real.logb 2 p_c)
      Filter.atTop
      (nhds (publishedUplinkECRAsymptotic 2 1 2 (0 : Matrix (Fin 2) (Fin 2) ℂ)
        (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
  obtain ⟨_, _, hlim, _, hne⟩ := published_theorem5_formula_false
  exact fun hpub ↦ hne (tendsto_nhds_unique hpub hlim)

/-! ### 3. Uplink sensing mutual information, maximal SR, and high-SNR slope -/

/-- Exact uplink radar sensing mutual information (in bits) after SIC at unit noise variance
$\sigma^2 = 1$: $I(\mathbf{Y}_{\mathrm{s}}; \mathbf{G}) / \ln 2 =
N \log_2 \det(\mathbf{I}_L + \mathbf{S}^{\mathsf{H}} \mathbf{R}_{\mathrm{T}} \mathbf{S})$. -/
theorem uplinkSensingMI_eq {M L N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef)
    (S : Matrix (Fin M) (Fin L) ℂ)
    {G : Ω → Fin N → Fin M → ℂ}
    (hG : ProbabilityTheory.HasLaw G (complexGaussianMatrixMeasure M N (fun _ ↦ R_T)) P)
    {N_cols : Ω → Fin N → Fin L → ℂ}
    (hN : ProbabilityTheory.HasLaw N_cols (stdComplexGaussianMatrixMeasure L N) P)
    (hind : ProbabilityTheory.IndepFun G N_cols P) :
    (InformationTheory.mutualInfoRV
      (fun ω ↦ (colsToMatrix (G ω))ᴴ * S + (colsToMatrix (N_cols ω))ᴴ) G P).toReal /
        Real.log 2 =
      (N : ℝ) * Real.logb 2 (1 + Sᴴ * R_T * S).det.re := by
  have hZ : ProbabilityTheory.HasLaw N_cols
      (complexGaussianMatrixMeasure L N (fun _ ↦ ((1 : ℝ) : ℂ) • 1)) P := by
    simpa [stdComplexGaussianMatrixMeasure_def] using hN
  simpa using toReal_mutualInfoRV_sensingEchoMatrix hRT zero_lt_one S hG hZ hind

/-- Water-filling characterization of the maximal uplink sensing rate
$\mathcal{R}_{\mathrm{u}, \mathrm{s}}$ and attainment of the optimal covariance
$\mathbf{S}\mathbf{S}^{\mathsf{H}} = \mathbf{U}_{\mathrm{T}}^{\mathsf{H}} \mathbf{\Theta}^\star
\mathbf{U}_{\mathrm{T}}$. -/
theorem uplinkMaxSR_eq_waterFilling {M N L : ℕ} (hM : 1 ≤ M) (hML : M ≤ L)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) {p_s : ℝ} (hps : 0 ≤ p_s) :
    maxSensingRate M N L R_T 1 p_s =
      ((N : ℝ) / (L : ℝ)) *
        ∑ m : Fin M, Real.logb 2 (1 + hRT.isHermitian.eigenvalues m *
          waterFillingAlloc (fun m ↦ hRT.isHermitian.eigenvalues m) p_s m) ∧
    ∃ S : Matrix (Fin M) (Fin L) ℂ,
      SatisfiesRadarPower S p_s ∧
      (S * Sᴴ).trace.re = p_s ∧
      S * Sᴴ = (hRT.isHermitian.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ) *
        Matrix.diagonal (fun m ↦
          (waterFillingAlloc (fun m ↦ hRT.isHermitian.eigenvalues m) p_s m : ℂ)) *
        (hRT.isHermitian.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)ᴴ ∧
      (∃ U_T ∈ Matrix.unitaryGroup (Fin M) ℂ,
        R_T = U_Tᴴ * Matrix.diagonal (RCLike.ofReal ∘ hRT.isHermitian.eigenvalues) * U_T ∧
        S * Sᴴ = U_Tᴴ * Matrix.diagonal (fun m ↦
          (waterFillingAlloc (fun m ↦ hRT.isHermitian.eigenvalues m) p_s m : ℂ)) * U_T) ∧
      (1 / (L : ℝ)) * sensingMIFormula N L R_T 1 S = maxSensingRate M N L R_T 1 p_s := by
  have hformula := maxSensingRate_one_eq_waterFilling (N := N) hM hML hRT hps
  obtain ⟨S, hS_tr, hS_cov, hS_mi⟩ :=
    exists_waveform_eq_waterFilling hM hML hRT zero_lt_one hps
  simp only [one_mul, Complex.ofReal_one, one_smul] at hS_cov hS_mi
  let U : Matrix (Fin M) (Fin M) ℂ := hRT.isHermitian.eigenvectorUnitary
  let U_T : Matrix (Fin M) (Fin M) ℂ := Uᴴ
  have hUT_mem : U_T ∈ Matrix.unitaryGroup (Fin M) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; dsimp only [U_T]
    rw [← Matrix.star_eq_conjTranspose, star_star]
    exact Unitary.star_mul_self_of_mem hRT.isHermitian.eigenvectorUnitary.2
  have hRT_ed : R_T =
      U_Tᴴ * Matrix.diagonal (RCLike.ofReal ∘ hRT.isHermitian.eigenvalues) * U_T := by
    dsimp only [U_T]; rw [Matrix.conjTranspose_conjTranspose, ← Matrix.star_eq_conjTranspose]
    simpa [U, Unitary.conjStarAlgAut_apply] using hRT.isHermitian.spectral_theorem
  have hS_cov_UT : S * Sᴴ = U_Tᴴ * Matrix.diagonal (fun m ↦
      (waterFillingAlloc (fun m ↦ hRT.isHermitian.eigenvalues m) p_s m : ℂ)) * U_T := by
    dsimp only [U_T]; rwa [Matrix.conjTranspose_conjTranspose]
  have hachieve :
      (1 / (L : ℝ)) * sensingMIFormula N L R_T 1 S = maxSensingRate M N L R_T 1 p_s := by
    rw [sensingMIFormula_def, inv_one, Complex.ofReal_one, one_smul, hS_mi, hformula]; ring
  exact ⟨hformula, S, le_of_eq hS_tr, hS_tr, hS_cov, ⟨U_T, hUT_mem, hRT_ed, hS_cov_UT⟩, hachieve⟩

/-- High-SNR affine asymptotic of the maximal uplink sensing rate: as $p_{\mathrm{s}} \to \infty$,
$\mathcal{R}_{\mathrm{u}, \mathrm{s}} - \frac{NM}{L}(\log_2 p_{\mathrm{s}} +
\frac{1}{M}\sum_{m=1}^M \log_2(\lambda_m / M)) \to 0$. -/
theorem uplinkMaxSR_sub_highSNR_tendsto {M N L : ℕ} (hM : 1 ≤ M) (hML : M ≤ L)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) :
    Filter.Tendsto
      (fun p_s : ℝ ↦
        maxSensingRate M N L R_T 1 p_s -
          (((N : ℝ) * (M : ℝ)) / (L : ℝ)) *
            (Real.logb 2 p_s +
              (1 / (M : ℝ)) * ∑ m : Fin M,
                Real.logb 2 (hRT.isHermitian.eigenvalues m / (M : ℝ))))
      Filter.atTop (nhds 0) := by
  have hlim :=
    (tendsto_waterFilling_sub_highSNR hM hRT.eigenvalues_pos).const_mul ((N : ℝ) / (L : ℝ))
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with p_s hps
  rw [maxSensingRate_one_eq_waterFilling hM hML hRT hps]
  ring

/-- High-SNR slope $NM/L$ of the maximal uplink sensing rate. -/
theorem uplinkMaxSR_highSNR_slope {M N L : ℕ} (hM : 1 ≤ M) (hML : M ≤ L)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) :
    Filter.Tendsto
      (fun p_s : ℝ ↦ maxSensingRate M N L R_T 1 p_s / Real.logb 2 p_s)
      Filter.atTop (nhds (((N : ℝ) * (M : ℝ)) / (L : ℝ))) := by
  have hsub := uplinkMaxSR_sub_highSNR_tendsto (N := N) hM hML hRT
  let c : ℝ := (((N : ℝ) * (M : ℝ)) / (L : ℝ)) *
    ((1 / (M : ℝ)) * ∑ m : Fin M, Real.logb 2 (hRT.isHermitian.eigenvalues m / (M : ℝ)))
  have hlim_c : Filter.Tendsto
      (fun p_s : ℝ ↦
        maxSensingRate M N L R_T 1 p_s - (((N : ℝ) * (M : ℝ)) / (L : ℝ)) * Real.logb 2 p_s)
      Filter.atTop (nhds c) := by
    convert hsub.add_const c using 1
    · ext p_s; dsimp only [c]; ring
    · rw [zero_add]
  exact tendsto_div_logb_of_sub_logb_tendsto hlim_c

/-! ### 4. Uplink FDSAC performance and diversity order -/

/-- High-SNR affine asymptotic of the uplink FDSAC ergodic communication rate for $\alpha > 0$. -/
theorem uplinkFDSACECR_sub_log_tendsto {N K : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N)
    {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto
      (fun p_c : ℝ ↦ uplinkFDSACECR N K p_c α - (α * (K : ℝ)) * Real.logb 2 p_c)
      Filter.atTop
      (nhds (α * ((1 / Real.log 2) * ∑ t ∈ Finset.range K,
        ((∑ a ∈ Finset.Icc 1 (N - t - 1), (1 / (a : ℝ))) - Real.eulerMascheroniConstant) -
        (K : ℝ) * Real.logb 2 α))) := by
  have hslot := (tendsto_slotECR_sub_log (N := N) hK hKN hα).const_mul α
  refine hslot.congr fun p_c ↦ ?_
  rw [uplinkFDSACECR_eq_mul_integral]
  have hint_eq : (∫ cols, uplinkSlotCR (colsToMatrix cols) (p_c / α) 1
        ∂stdComplexGaussianMatrixMeasure N K) =
      ∫ cols, uplinkSlotCR (colsToMatrix cols) p_c α
        ∂stdComplexGaussianMatrixMeasure N K := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun cols ↦ ?_)
    dsimp only; rw [uplinkSlotCR_def, uplinkSlotCR_def, div_one]
  rw [hint_eq]
  ring

/-- High-SNR slope $\alpha K$ of the uplink FDSAC ergodic communication rate for $\alpha \ge 0$. -/
theorem uplinkFDSACECR_highSNR_slope {N K : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N)
    {α : ℝ} (hα : 0 ≤ α) :
    Filter.Tendsto
      (fun p_c : ℝ ↦ uplinkFDSACECR N K p_c α / Real.logb 2 p_c)
      Filter.atTop (nhds (α * (K : ℝ))) := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · simp [uplinkFDSACECR_zero]
  · exact tendsto_div_logb_of_sub_logb_tendsto (uplinkFDSACECR_sub_log_tendsto hK hKN hα_pos)

/-- Strict high-SNR communication slope loss $\alpha K < K$ of uplink FDSAC relative to uplink ISAC
for $\alpha \in (0, 1)$. -/
theorem uplinkFDSACECR_slope_lt {K : ℕ} (hK : 1 ≤ K) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    α * (K : ℝ) < (K : ℝ) :=
  mul_lt_of_lt_one_left (Nat.cast_pos.mpr hK) hα.2

/-- High-SNR slope $(1 - \alpha) NM / L$ of the maximal uplink FDSAC sensing rate for
$\alpha \le 1$. -/
theorem uplinkFDSACMaxSR_highSNR_slope {M N L : ℕ} (hM : 1 ≤ M) (hML : M ≤ L)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) {α : ℝ} (hα : α ≤ 1) :
    Filter.Tendsto
      (fun p_s : ℝ ↦ uplinkFDSACMaxSR M N L R_T p_s α / Real.logb 2 p_s)
      Filter.atTop (nhds ((1 - α) * (((N : ℝ) * (M : ℝ)) / (L : ℝ)))) := by
  rcases hα.eq_or_lt with rfl | hα_lt
  · simp [uplinkFDSACMaxSR_one]
  · let g : Fin M → ℝ := fun m ↦ (1 - α)⁻¹ * hRT.isHermitian.eigenvalues m
    have hg : ∀ m, 0 < g m :=
      fun m ↦ mul_pos (inv_pos.mpr (sub_pos.mpr hα_lt)) (hRT.eigenvalues_pos m)
    let coeff : ℝ := ((N : ℝ) * (1 - α)) / (L : ℝ)
    have hwf := (tendsto_waterFilling_sub_highSNR hM hg).const_mul coeff
    rw [mul_zero] at hwf
    let c : ℝ := coeff * ((M : ℝ) * ((1 / (M : ℝ)) * ∑ m : Fin M, Real.logb 2 (g m / (M : ℝ))))
    have hsub : Filter.Tendsto
        (fun p_s : ℝ ↦
          uplinkFDSACMaxSR M N L R_T p_s α -
            ((1 - α) * (((N : ℝ) * (M : ℝ)) / (L : ℝ))) * Real.logb 2 p_s)
        Filter.atTop (nhds c) := by
      have h1 : Filter.Tendsto
          (fun p_s : ℝ ↦
            coeff * ((∑ m : Fin M, Real.logb 2 (1 + g m * waterFillingAlloc g p_s m)) -
              (M : ℝ) * (Real.logb 2 p_s +
                (1 / (M : ℝ)) * ∑ m : Fin M, Real.logb 2 (g m / (M : ℝ)))) + c)
          Filter.atTop (nhds c) := by
        simpa using hwf.add_const c
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with p_s hps
      rw [uplinkFDSACMaxSR_eq_waterFilling hM hML hRT hps hα_lt]
      dsimp only [coeff, g, c]
      ring
    exact tendsto_div_logb_of_sub_logb_tendsto hsub

/-- Strict high-SNR sensing slope loss $(1 - \alpha) NM/L < NM/L$ of uplink FDSAC relative to
uplink ISAC for $\alpha \in (0, 1)$. -/
theorem uplinkFDSACMaxSR_slope_lt {M N L : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hL : 1 ≤ L)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - α) * (((N : ℝ) * (M : ℝ)) / (L : ℝ)) < ((N : ℝ) * (M : ℝ)) / (L : ℝ) := by
  have hpos : 0 < ((N : ℝ) * (M : ℝ)) / (L : ℝ) := by positivity
  exact mul_lt_of_lt_one_left hpos (by linarith [hα.1])

/-- Uplink FDSAC communication outage probability
$P_{\mathrm{u}}^{\alpha} = \Pr(\mathcal{R}_{\mathrm{u}}^{\alpha} < \mathcal{R})$. -/
@[expose] def uplinkFDSACOutageProb (N K : ℕ) (p_c targetRate α : ℝ) : ℝ :=
  (stdComplexGaussianMatrixMeasure N K).real
    {cols | α * uplinkSlotCR (colsToMatrix cols) (p_c / α) 1 < targetRate}

/-- Definitional unfolding of `uplinkFDSACOutageProb`. -/
theorem uplinkFDSACOutageProb_def (N K : ℕ) (p_c targetRate α : ℝ) :
    uplinkFDSACOutageProb N K p_c targetRate α =
      (stdComplexGaussianMatrixMeasure N K).real
        {cols | α * uplinkSlotCR (colsToMatrix cols) (p_c / α) 1 < targetRate} := rfl

/-- `uplinkFDSACOutageProb` is nonnegative. -/
theorem uplinkFDSACOutageProb_nonneg (N K : ℕ) (p_c targetRate α : ℝ) :
    0 ≤ uplinkFDSACOutageProb N K p_c targetRate α := measureReal_nonneg

/-- `uplinkFDSACOutageProb` is at most $1$. -/
theorem uplinkFDSACOutageProb_le_one (N K : ℕ) (p_c targetRate α : ℝ) :
    uplinkFDSACOutageProb N K p_c targetRate α ≤ 1 := by
  rw [uplinkFDSACOutageProb_def, measureReal_def,
    ← probReal_univ (μ := stdComplexGaussianMatrixMeasure N K), measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ Set.univ) (measure_mono (Set.subset_univ _))

private lemma uplinkFDSACOutageProb_le_gamma_Iic {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    (targetRate : ℝ) {α : ℝ} (hα_pos : 0 < α) {p_c : ℝ} (hpc : 0 < p_c) :
    uplinkFDSACOutageProb N K p_c targetRate α ≤
      (gammaMeasure ((N * K : ℕ) : ℝ) 1).real
        (Set.Iic ((α * (2 : ℝ) ^ (targetRate / α)) / p_c)) := by
  have hsub : {cols : Fin K → Fin N → ℂ |
        α * uplinkSlotCR (colsToMatrix cols) (p_c / α) 1 < targetRate} ⊆
      {cols | frobNormSq cols ≤ α * (2 : ℝ) ^ (targetRate / α) / p_c} := by
    intro cols hlt
    simp only [Set.mem_ofPred_eq] at hlt ⊢
    have hlog_ge : α * Real.logb 2 (1 + (p_c / α) * frobNormSq cols) ≤
        α * uplinkSlotCR (colsToMatrix cols) (p_c / α) 1 := by
      refine mul_le_mul_of_nonneg_left ?_ hα_pos.le
      simpa using logb_le_uplinkSlotCR cols (div_nonneg hpc.le hα_pos.le) zero_lt_one
    have hlog_lt : Real.logb 2 (1 + (p_c / α) * frobNormSq cols) < targetRate / α :=
      (lt_div_iff₀' hα_pos).mpr (lt_of_le_of_lt hlog_ge hlt)
    have hexp_lt : 1 + (p_c / α) * frobNormSq cols < (2 : ℝ) ^ (targetRate / α) :=
      (Real.logb_lt_iff_lt_rpow one_lt_two
        (by positivity [frobNormSq_nonneg cols])).mp hlog_lt
    rw [le_div_iff₀ hpc]
    calc frobNormSq cols * p_c
        = α * ((p_c / α) * frobNormSq cols) := by field_simp
      _ ≤ α * (2 : ℝ) ^ (targetRate / α) :=
          mul_le_mul_of_nonneg_left (by linarith) hα_pos.le
  rw [uplinkFDSACOutageProb_def, ← measureReal_frobNormSq_Iic N K hN hK]
  exact measureReal_mono hsub

/-- High-SNR asymptotic tail bound $P_{\mathrm{u}}^{\alpha} = O(p_{\mathrm{c}}^{-NK})$ for the
uplink FDSAC communication outage probability with $\alpha \in (0, 1]$. -/
theorem uplinkFDSACOutageProb_isBigO {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    (targetRate : ℝ) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    Asymptotics.IsBigO Filter.atTop
      (fun p_c : ℝ ↦ uplinkFDSACOutageProb N K p_c targetRate α)
      (fun p_c : ℝ ↦ p_c ^ (-((N * K : ℕ) : ℝ))) := by
  have hα_pos : 0 < α := hα.1
  refine isBigO_of_gamma_Iic_le hN hK
    (fun p_c ↦ uplinkFDSACOutageProb_nonneg N K p_c targetRate α)
    (α * (2 : ℝ) ^ (targetRate / α)) (by positivity) ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with p_c hpc
  exact uplinkFDSACOutageProb_le_gamma_Iic hN hK targetRate hα_pos hpc

/-- Exact uplink FDSAC diversity order $NK$ for $\alpha \in (0, 1]$ and positive target rate. -/
theorem uplinkFDSACDiversityOrder {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    {targetRate : ℝ} (htarget : 0 < targetRate) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    Filter.Tendsto
      (fun p_c : ℝ ↦
        -Real.log (uplinkFDSACOutageProb N K p_c targetRate α) / Real.log p_c)
      Filter.atTop (nhds ((N * K : ℕ) : ℝ)) := by
  have hα_pos : 0 < α := hα.1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let δ : ℝ := (2 : ℝ) ^ (targetRate / (α * (N : ℝ))) - 1
  have hδ_pos : 0 < δ := sub_pos.mpr
    (Real.one_lt_rpow one_lt_two (div_pos htarget (mul_pos hα_pos hN_pos)))
  refine tendsto_neg_log_div_log_of_gamma_bounds hN hK (α * δ / 2)
    (α * (2 : ℝ) ^ (targetRate / α)) (by positivity) (by positivity) ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with p_c hpc
  refine ⟨?_, uplinkFDSACOutageProb_le_gamma_Iic hN hK targetRate hα_pos hpc⟩
  have hsub_lo : {cols : Fin K → Fin N → ℂ | frobNormSq cols ≤ (α * δ / 2) / p_c} ⊆
      {cols | α * uplinkSlotCR (colsToMatrix cols) (p_c / α) 1 < targetRate} := by
    intro cols hle
    simp only [Set.mem_ofPred_eq] at hle ⊢
    have hpf : (p_c / α) * frobNormSq cols < δ := by
      calc (p_c / α) * frobNormSq cols ≤ (p_c / α) * ((α * δ / 2) / p_c) :=
            mul_le_mul_of_nonneg_left hle (div_nonneg hpc.le hα_pos.le)
        _ = δ / 2 := by field_simp
        _ < δ := half_lt_self hδ_pos
    have harg_lt : 1 + (p_c / α) * frobNormSq cols <
        (2 : ℝ) ^ (targetRate / (α * (N : ℝ))) := by
      dsimp only [δ] at hpf; linarith
    have hlog_lt : Real.logb 2 (1 + (p_c / α) * frobNormSq cols) <
        targetRate / (α * (N : ℝ)) :=
      (Real.logb_lt_iff_lt_rpow one_lt_two (by positivity [frobNormSq_nonneg cols])).mpr harg_lt
    have hslot_le : α * uplinkSlotCR (colsToMatrix cols) (p_c / α) 1 ≤
        (α * (N : ℝ)) * Real.logb 2 (1 + (p_c / α) * frobNormSq cols) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hα_pos.le
      simpa using uplinkSlotCR_le_nat_mul_logb hN cols (div_nonneg hpc.le hα_pos.le) zero_lt_one
    exact lt_of_le_of_lt hslot_le ((lt_div_iff₀' (mul_pos hα_pos hN_pos)).mp hlog_lt)
  rw [uplinkFDSACOutageProb_def, ← measureReal_frobNormSq_Iic N K hN hK]
  exact measureReal_mono hsub_lo

/-! ### 5. Rate-region structural properties, sensing dominance, and Section VI benchmark -/

/-- Downward-closedness of `downlinkISACRateRegion` in the nonnegative quadrant. -/
theorem downlinkISACRateRegion_downwardClosed {M N K L : ℕ}
    {R : Fin K → Matrix (Fin M) (Fin M) ℂ} {R_T : Matrix (Fin M) (Fin M) ℂ}
    {Sigma : ℝ → Matrix (Fin M) (Fin M) ℂ} {p_c_max p_s_max r_c r_s r_c' r_s' : ℝ}
    (hmem : (r_c, r_s) ∈ downlinkISACRateRegion M N K L R R_T Sigma p_c_max p_s_max)
    (hrc0 : 0 ≤ r_c') (hrc : r_c' ≤ r_c) (hrs0 : 0 ≤ r_s') (hrs : r_s' ≤ r_s) :
    (r_c', r_s') ∈ downlinkISACRateRegion M N K L R R_T Sigma p_c_max p_s_max :=
  let ⟨p_c, hp_c, h1, h2⟩ := hmem
  ⟨p_c, hp_c, ⟨hrc0, hrc.trans h1.2⟩, ⟨hrs0, hrs.trans h2.2⟩⟩

/-- Downward-closedness of `uplinkISACRateRegion` in the nonnegative quadrant. -/
theorem uplinkISACRateRegion_downwardClosed {M N K L : ℕ}
    {R_T : Matrix (Fin M) (Fin M) ℂ} {S : ℝ → Matrix (Fin M) (Fin L) ℂ}
    {p_c_max p_s_max r_c r_s r_c' r_s' : ℝ}
    (hmem : (r_c, r_s) ∈ uplinkISACRateRegion M N K L R_T S p_c_max p_s_max)
    (hrc0 : 0 ≤ r_c') (hrc : r_c' ≤ r_c) (hrs0 : 0 ≤ r_s') (hrs : r_s' ≤ r_s) :
    (r_c', r_s') ∈ uplinkISACRateRegion M N K L R_T S p_c_max p_s_max :=
  let ⟨p_s, hp_s, h1, h2⟩ := hmem
  ⟨p_s, hp_s, ⟨hrc0, hrc.trans h1.2⟩, ⟨hrs0, hrs.trans h2.2⟩⟩

/-- Downward-closedness of `downlinkFDSACRateRegion` in the nonnegative quadrant. -/
theorem downlinkFDSACRateRegion_downwardClosed {M N K L : ℕ}
    {R : Fin K → Matrix (Fin M) (Fin M) ℂ} {R_T : Matrix (Fin M) (Fin M) ℂ}
    {p_c_max p_s_max r_c r_s r_c' r_s' : ℝ}
    (hmem : (r_c, r_s) ∈ downlinkFDSACRateRegion M N K L R R_T p_c_max p_s_max)
    (hrc0 : 0 ≤ r_c') (hrc : r_c' ≤ r_c) (hrs0 : 0 ≤ r_s') (hrs : r_s' ≤ r_s) :
    (r_c', r_s') ∈ downlinkFDSACRateRegion M N K L R R_T p_c_max p_s_max :=
  let ⟨α, hα, h1, h2⟩ := hmem
  ⟨α, hα, ⟨hrc0, hrc.trans h1.2⟩, ⟨hrs0, hrs.trans h2.2⟩⟩

/-- Downward-closedness of `uplinkFDSACRateRegion` in the nonnegative quadrant. -/
theorem uplinkFDSACRateRegion_downwardClosed {M N K L : ℕ}
    {R_T : Matrix (Fin M) (Fin M) ℂ}
    {p_c_max p_s_max r_c r_s r_c' r_s' : ℝ}
    (hmem : (r_c, r_s) ∈ uplinkFDSACRateRegion M N K L R_T p_c_max p_s_max)
    (hrc0 : 0 ≤ r_c') (hrc : r_c' ≤ r_c) (hrs0 : 0 ≤ r_s') (hrs : r_s' ≤ r_s) :
    (r_c', r_s') ∈ uplinkFDSACRateRegion M N K L R_T p_c_max p_s_max :=
  let ⟨α, hα, h1, h2⟩ := hmem
  ⟨α, hα, ⟨hrc0, hrc.trans h1.2⟩, ⟨hrs0, hrs.trans h2.2⟩⟩

/-- Inclusion of the origin `(0, 0)` in `downlinkISACRateRegion` for nonnegative SNR budgets. -/
theorem zero_mem_downlinkISACRateRegion (M N K L : ℕ)
    (R : Fin K → Matrix (Fin M) (Fin M) ℂ) {R_T : Matrix (Fin M) (Fin M) ℂ}
    (hRT : R_T.PosSemidef) {Sigma : ℝ → Matrix (Fin M) (Fin M) ℂ}
    (hSigma : (Sigma 0).PosSemidef) {p_c_max p_s_max : ℝ}
    (hpc : 0 ≤ p_c_max) (hps : 0 ≤ p_s_max) :
    (0, 0) ∈ downlinkISACRateRegion M N K L R R_T Sigma p_c_max p_s_max :=
  ⟨0, ⟨le_rfl, hpc⟩, ⟨le_rfl, downlinkECR_nonneg M K R le_rfl⟩,
    ⟨le_rfl, zero_le_maxSensingRate_of_nonneg M N L hRT
      (by linarith [trace_mul_re_nonneg_of_posSemidef hRT hSigma]) hps⟩⟩

/-- Inclusion of the origin `(0, 0)` in `uplinkISACRateRegion` for nonnegative SNR budgets. -/
theorem zero_mem_uplinkISACRateRegion (M N K L : ℕ)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosSemidef) (S : ℝ → Matrix (Fin M) (Fin L) ℂ)
    {p_c_max p_s_max : ℝ} (hpc : 0 ≤ p_c_max) (hps : 0 ≤ p_s_max) :
    (0, 0) ∈ uplinkISACRateRegion M N K L R_T S p_c_max p_s_max :=
  ⟨0, ⟨le_rfl, hps⟩, ⟨le_rfl, uplinkECR_nonneg M N K L hpc (S 0) R_T⟩,
    ⟨le_rfl, zero_le_maxSensingRate_of_nonneg M N L hRT zero_le_one le_rfl⟩⟩

/-- Inclusion of the origin `(0, 0)` in `downlinkFDSACRateRegion` for nonnegative SNR budgets. -/
theorem zero_mem_downlinkFDSACRateRegion (M N K L : ℕ)
    (R : Fin K → Matrix (Fin M) (Fin M) ℂ) {R_T : Matrix (Fin M) (Fin M) ℂ}
    (hRT : R_T.PosSemidef) {p_c_max p_s_max : ℝ} (hpc : 0 ≤ p_c_max) (hps : 0 ≤ p_s_max) :
    (0, 0) ∈ downlinkFDSACRateRegion M N K L R R_T p_c_max p_s_max :=
  ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
    ⟨le_rfl, mul_nonneg (by norm_num) (downlinkECR_nonneg M K R (by positivity))⟩,
    ⟨le_rfl, mul_nonneg (by norm_num)
      (zero_le_maxSensingRate_of_nonneg M N L hRT (by norm_num) hps)⟩⟩

/-- Inclusion of the origin `(0, 0)` in `uplinkFDSACRateRegion` for nonnegative SNR budgets. -/
theorem zero_mem_uplinkFDSACRateRegion (M N K L : ℕ)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosSemidef)
    {p_c_max p_s_max : ℝ} (hpc : 0 ≤ p_c_max) (hps : 0 ≤ p_s_max) :
    (0, 0) ∈ uplinkFDSACRateRegion M N K L R_T p_c_max p_s_max :=
  ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
    ⟨le_rfl, by
      rw [uplinkFDSACECR_eq_mul_integral]
      exact mul_nonneg (by norm_num) (integral_nonneg fun cols ↦
        uplinkSlotCR_nonneg _ (by positivity) zero_lt_one)⟩,
    ⟨le_rfl, mul_nonneg (by norm_num)
      (zero_le_maxSensingRate_of_nonneg M N L hRT (by norm_num) hps)⟩⟩

/-- Strict uplink sensing rate dominance across all positive sensing SNR budgets: for
$1 \le M \le L$, $1 \le N$, $\mathbf{R}_{\mathrm{T}} \succ \mathbf{0}$, $p_{\mathrm{s}} > 0$,
and $\alpha \in (0, 1]$, $\mathcal{R}_{\mathrm{u}, \mathrm{s}}^{\alpha} <
\mathcal{R}_{\mathrm{u}, \mathrm{s}}$. -/
theorem uplinkFDSACMaxSR_lt_uplinkMaxSR {M N L : ℕ} (hM : 1 ≤ M) (hML : M ≤ L) (hN : 1 ≤ N)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) {p_s : ℝ} (hps : 0 < p_s)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    uplinkFDSACMaxSR M N L R_T p_s α < maxSensingRate M N L R_T 1 p_s := by
  let lam : Fin M → ℝ := hRT.isHermitian.eigenvalues
  have hlam : ∀ m, 0 < lam m := hRT.eigenvalues_pos
  let aOpt : Fin M → ℝ := waterFillingAlloc lam p_s
  have haOpt_sum : ∑ m : Fin M, aOpt m = p_s := sum_waterFillingAlloc hM hlam hps
  have hNL_pos : 0 < (N : ℝ) / (L : ℝ) :=
    div_pos (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr (hM.trans hML))
  rcases hα.2.eq_or_lt with rfl | hα_lt
  · rw [uplinkFDSACMaxSR_one, maxSensingRate_one_eq_waterFilling hM hML hRT hps.le]
    refine mul_pos hNL_pos ?_
    have hex : ∃ m : Fin M, 0 < aOpt m := by
      by_contra! hall
      have hzero : ∑ m : Fin M, aOpt m = 0 :=
        Finset.sum_eq_zero fun m _ ↦ le_antisymm (hall m) (waterFillingAlloc_nonneg lam p_s m)
      linarith
    obtain ⟨m₀, hm₀⟩ := hex
    refine Finset.sum_pos' (fun m _ ↦ Real.logb_nonneg one_lt_two
      (by nlinarith [hlam m, waterFillingAlloc_nonneg lam p_s m])) ⟨m₀, Finset.mem_univ m₀, ?_⟩
    exact Real.logb_pos one_lt_two (by nlinarith [hlam m₀])
  · let β : ℝ := 1 - α
    have hβ_pos : 0 < β := sub_pos.mpr hα_lt
    have hβ_lt_one : β < 1 := by dsimp only [β]; linarith [hα.1]
    have hβ_inv_gt_one : 1 < β⁻¹ := (one_lt_inv₀ hβ_pos).mpr hβ_lt_one
    let g_fd : Fin M → ℝ := fun m ↦ β⁻¹ * lam m
    have hg_fd : ∀ m, 0 < g_fd m := fun m ↦ mul_pos (inv_pos.mpr hβ_pos) (hlam m)
    let s_fd : Fin M → ℝ := waterFillingAlloc g_fd p_s
    have hs_nonneg : ∀ m, 0 ≤ s_fd m := waterFillingAlloc_nonneg g_fd p_s
    have hs_sum : ∑ m : Fin M, s_fd m = p_s := sum_waterFillingAlloc hM hg_fd hps
    have hex : ∃ m : Fin M, 0 < s_fd m := by
      by_contra! hall
      have hzero : ∑ m : Fin M, s_fd m = 0 :=
        Finset.sum_eq_zero fun m _ ↦ le_antisymm (hall m) (hs_nonneg m)
      linarith
    obtain ⟨m₀, hm₀⟩ := hex
    have hterm_pos_lt : ∀ {x : ℝ}, 0 < x →
        β * Real.logb 2 (1 + β⁻¹ * x) < Real.logb 2 (1 + x) := by
      intro x hx_pos
      have hrpow := one_add_mul_lt_rpow_of_one_lt hβ_inv_gt_one hx_pos
      have hlog := Real.logb_lt_logb one_lt_two (by positivity) hrpow
      simp only [Real.logb, Real.log_rpow (by positivity : 0 < 1 + x)] at hlog
      have hmul := mul_lt_mul_of_pos_left hlog hβ_pos
      have heq : β * (β⁻¹ * Real.log (1 + x) / Real.log 2) = Real.log (1 + x) / Real.log 2 := by
        field_simp
      exact hmul.trans_eq heq
    have hterm_le : ∀ m : Fin M,
        β * Real.logb 2 (1 + β⁻¹ * (lam m * s_fd m)) ≤ Real.logb 2 (1 + lam m * s_fd m) := by
      intro m
      rcases (mul_nonneg (hlam m).le (hs_nonneg m)).eq_or_lt with hx0 | hx_pos
      · simp [← hx0]
      · exact (hterm_pos_lt hx_pos).le
    have hsum_lt : (∑ m : Fin M, β * Real.logb 2 (1 + β⁻¹ * (lam m * s_fd m))) <
        ∑ m : Fin M, Real.logb 2 (1 + lam m * s_fd m) :=
      Finset.sum_lt_sum (fun m _ ↦ hterm_le m)
        ⟨m₀, Finset.mem_univ m₀, hterm_pos_lt (mul_pos (hlam m₀) hm₀)⟩
    have hwf_le : (∑ m : Fin M, Real.logb 2 (1 + lam m * s_fd m)) ≤
        ∑ m : Fin M, Real.logb 2 (1 + lam m * aOpt m) :=
      sum_logb_waterFilling_le hM hlam hps hs_nonneg hs_sum.le
    rw [uplinkFDSACMaxSR_eq_waterFilling hM hML hRT hps.le hα_lt,
      maxSensingRate_one_eq_waterFilling hM hML hRT hps.le]
    have hrew : (((N : ℝ) * (1 - α)) / (L : ℝ)) *
          ∑ m : Fin M, Real.logb 2 (1 + (1 - α)⁻¹ * lam m * s_fd m) =
        ((N : ℝ) / (L : ℝ)) *
          ∑ m : Fin M, β * Real.logb 2 (1 + β⁻¹ * (lam m * s_fd m)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [β]
      rw [mul_assoc ((1 - α)⁻¹)]
      ring
    rw [hrew]
    exact mul_lt_mul_of_pos_left (hsum_lt.trans_le hwf_le) hNL_pos

/-- Joint non-vacuity and simultaneous hypothesis satisfaction on the $2 \times 2$ numerical
benchmark ($M = 2, N = 2, L = 4, K = 2$, exponential Toeplitz correlation matrices
$\mathbf{R}_{\mathrm{T}}$ with $\rho = 0.7$ and $\mathbf{R}_k$ with $\rho = 0.8$,
$p_{\mathrm{c}} = 3$, $p_{\mathrm{s}} = 10$, $\mathcal{R} = 5$, $\alpha = 1/2$). -/
theorem sectionVI_benchmark_joint_nonvacuity :
    (1 ≤ (2 : ℕ) ∧ 1 ≤ (4 : ℕ) ∧ (2 : ℕ) ≤ 2 ∧ (2 : ℕ) ≤ 4) ∧
    (toeplitzCorrMatrix 2 (7 / 10)).PosDef ∧
    (∀ _ : Fin 2, (toeplitzCorrMatrix 2 (4 / 5)).PosDef) ∧
    SatisfiesRadarPower (0 : Matrix (Fin 2) (Fin 4) ℂ) 10 ∧
    ((0 : ℝ) < 3 ∧ (0 : ℝ) < 10 ∧ (0 : ℝ) < 5 ∧ (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) ∧
    uplinkFDSACMaxSR 2 2 4 (toeplitzCorrMatrix 2 (7 / 10)) 10 (1 / 2) <
      maxSensingRate 2 2 4 (toeplitzCorrMatrix 2 (7 / 10)) 1 10 ∧
    ((0, 0) ∈ downlinkISACRateRegion 2 2 2 4
        (fun _ ↦ toeplitzCorrMatrix 2 (4 / 5)) (toeplitzCorrMatrix 2 (7 / 10))
        (fun _ ↦ 0) 3 10 ∧
     (0, 0) ∈ uplinkISACRateRegion 2 2 2 4
        (toeplitzCorrMatrix 2 (7 / 10)) (fun _ ↦ 0) 3 10 ∧
     (0, 0) ∈ downlinkFDSACRateRegion 2 2 2 4
        (fun _ ↦ toeplitzCorrMatrix 2 (4 / 5)) (toeplitzCorrMatrix 2 (7 / 10)) 3 10 ∧
     (0, 0) ∈ uplinkFDSACRateRegion 2 2 2 4
        (toeplitzCorrMatrix 2 (7 / 10)) 3 10) := by
  have hRT := posDef_toeplitzCorrMatrix_benchmark_RT
  have hR := posDef_toeplitzCorrMatrix_benchmark_R
  have hα_ioo : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hα_ioc : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact ⟨⟨by omega, by omega, by omega, by omega⟩, hRT, fun _ ↦ hR,
    satisfiesRadarPower_zero (by norm_num),
    ⟨by norm_num, by norm_num, by norm_num, hα_ioo⟩,
    uplinkFDSACMaxSR_lt_uplinkMaxSR (by omega) (by omega) (by omega) hRT (by norm_num) hα_ioc,
    ⟨zero_mem_downlinkISACRateRegion 2 2 2 4 _ hRT.posSemidef Matrix.PosSemidef.zero
      (by norm_num) (by norm_num),
     zero_mem_uplinkISACRateRegion 2 2 2 4 hRT.posSemidef _ (by norm_num) (by norm_num),
     zero_mem_downlinkFDSACRateRegion 2 2 2 4 _ hRT.posSemidef (by norm_num) (by norm_num),
     zero_mem_uplinkFDSACRateRegion 2 2 2 4 hRT.posSemidef (by norm_num) (by norm_num)⟩⟩

end Papers.arxiv_2202_06207
