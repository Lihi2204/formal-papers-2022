module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Agterberg, Jeremias Sulam,
   "Entrywise Recovery Guarantees for Sparse PCA via Sparsistent Algorithms",
   arXiv:2202.04061v1 (v1), https://arxiv.org/abs/2202.04061. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.HansonWright.Basic
public import PaperLib.Probability.Concentration.HansonWright.Decoupling
public import PaperLib.Probability.Moments.OrliczPsiNorm
public import PaperLib.Statistics.HighDimensional.SubgaussianMatrixRIP
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Orlicz $\psi_\alpha$ Calculus, Concentration Inequalities, and Principal Submatrix Bounds

Probabilistic foundations and concentration bounds for `arXiv:2202.04061v1`, proved in Lean under
standard Lean axioms:

1. **Orlicz $\psi_\alpha$ calculus and normalization counterexamples**: exact identification
   between `ProbabilityTheory.psiOrliczNorm` and `ProbabilityTheory.orliczPsiNorm` on real random
   variables, sub-Gaussian product and square bounds in $\psi_1$, emptiness of the literal unshifted
   exponential moment set $\{t > 0 : \mathbb{E}[\exp(|Y|^2 / t)] \le 1\}$ at unit second moment,
   universal strict lower bound $\|Y\|_{\psi_2} \ge (\log 2)^{-1/2} > 1$ for unit-second-moment
   variables under the standard $\psi_2$ Luxemburg quasi-norm, and explicit verification on
   $\mathcal{N}(0, 1)$.
2. **Sub-Gaussian MGF bridge, generalized Bernstein, and Hanson--Wright**: centered $\psi_2$ to
   `ProbabilityTheory.HasSubgaussianMGF` bridge with parameter $8 K^2$, weighted sub-exponential
   Bernstein concentration in $\psi_1$, and centered sub-Gaussian Hanson--Wright quadratic-form
   concentration in $\psi_2$.
3. **Sub-Gaussian noise design, sample-average bilinear tails, and principal submatrix
   concentration**: `IsSubgaussianNoiseMatrix`, `noiseSampleGram`, Gaussian product-space
   inhabitation, uniform max-entry concentration for $A (n^{-1} Y^\top Y - I_p) B$, and
   finite-sample spectral concentration of $(\hat{\Sigma} - \Sigma)_{J, J}$ via a $(1/4)$-sphere
   net on $\mathbb{R}^J$.

## Main declarations

* `Papers.arxiv_2202_04061.psiOrliczNorm_eq_orliczPsiNorm`,
  `Papers.arxiv_2202_04061.psiOrliczNorm_one_mul_le`,
  `Papers.arxiv_2202_04061.psiOrliczNorm_one_sq_le`
* `Papers.arxiv_2202_04061.empty_literal_orliczSet_of_second_moment_one`,
  `Papers.arxiv_2202_04061.one_lt_psiOrliczNorm_two_of_second_moment_one`,
  `Papers.arxiv_2202_04061.gaussianReal_zero_one_psiOrliczNorm_two`
* `Papers.arxiv_2202_04061.hasSubgaussianMGF_of_psiOrliczNorm_two_le`,
  `Papers.arxiv_2202_04061.generalized_bernstein_orliczPsi1_le`,
  `Papers.arxiv_2202_04061.generalized_bernstein_orliczPsi1`,
  `Papers.arxiv_2202_04061.hanson_wright_orliczPsi2_le`,
  `Papers.arxiv_2202_04061.hanson_wright_orliczPsi2`
* `Papers.arxiv_2202_04061.IsSubgaussianNoiseMatrix`,
  `Papers.arxiv_2202_04061.noiseSampleGram`,
  `Papers.arxiv_2202_04061.bilinConcConst`,
  `Papers.arxiv_2202_04061.measurableSet_exists_bilin_noiseSampleGram_gt`,
  `Papers.arxiv_2202_04061.measureReal_exists_bilin_noiseSampleGram_gt_le`,
  `Papers.arxiv_2202_04061.specConcConst`,
  `Papers.arxiv_2202_04061.measurableSet_principal_submatrix_spectralNorm_gt`,
  `Papers.arxiv_2202_04061.measureReal_principal_submatrix_spectralNorm_gt_le`

## Source correspondence

* `main.tex`, Notation (line 126), Assumption 3
  (, lines 349--353), Lemma 1 (,
  lines 505--511 and 1082--1163), Appendix on Orlicz norms (,
  lines 2232--2240), Theorem 3 (, lines 2242--2248), and Theorem 4
  (, lines 2252--2258).

## Formalization Notes

* Line 126 and line 2237 write $\|X\|_{\psi_\alpha} := \inf\{t > 0 : \mathbb{E}\exp(|X|^\alpha/t)
  \le 1\}$ without subtracting $1$ or raising $t$ to $\alpha$, and Assumption 3 (line 350) writes
  $\mathbb{E}[Y_{ij}^2] = 1$ simultaneously with $\|Y_{ij}\|_{\psi_2} = 1$ while line 353 states
  that standard Gaussians satisfy Assumption 3. In fact, when $\mathbb{E}[Y^2] = 1$, the literal
  set $\{t > 0 : \mathbb{E}\exp(|Y|^2/t) \le 1\}$ is empty
  (`empty_literal_orliczSet_of_second_moment_one`), and under the standard Orlicz quasi-norm
  $\inf\{t > 0 : \mathbb{E}[\exp((|Y|/t)^2) - 1] \le 1\}$ every unit-second-moment variable in
  $L^{\psi_2}$ satisfies $\|Y\|_{\psi_2} \ge (\log 2)^{-1/2} > 1$
  (`one_lt_psiOrliczNorm_two_of_second_moment_one`, instantiated on $\mathcal{N}(0, 1)$ in
  `gaussianReal_zero_one_psiOrliczNorm_two`). Relaxing $\|Y_{ij}\|_{\psi_2} = 1$ to bounded
  sub-Gaussian norm $\|Y_{ij}\|_{\psi_2} \le K$ ($K > 0$) in `IsSubgaussianNoiseMatrix` includes
  i.i.d. $\mathcal{N}(0, 1)$ noise (`isSubgaussianNoiseMatrix_pi_gaussianReal` at $K = 2$) and
  yields all concentration bounds with explicit dependence on $K$.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder NNReal

namespace Papers.arxiv_2202_04061

/-! ### 1. Orlicz $\psi_\alpha$ Calculus and Normalization Counterexamples -/

section OrliczCalculusAndErrata

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Exact identification of `ProbabilityTheory.eOrliczPsiNorm` with the extended Luxemburg norm
`MeasureTheory.eLuxemburgNorm (ProbabilityTheory.expPowerYoung α)` on real random variables. -/
theorem eOrliczPsiNorm_eq_eLuxemburgNorm_expPowerYoung (α : ℝ) (X : Ω → ℝ) (P : Measure Ω) :
    eOrliczPsiNorm α X P = MeasureTheory.eLuxemburgNorm (expPowerYoung α) X P := by
  rw [eOrliczPsiNorm_def, MeasureTheory.eLuxemburgNorm_def]; rfl

/-- Exact identification of `ProbabilityTheory.psiOrliczNorm` with
`ProbabilityTheory.orliczPsiNorm` on real random variables for every $\alpha \in \mathbb{R}$. -/
theorem psiOrliczNorm_eq_orliczPsiNorm (α : ℝ) (X : Ω → ℝ) (P : Measure Ω) :
    psiOrliczNorm α X P = orliczPsiNorm α X P := by
  rw [psiOrliczNorm_def, orliczPsiNorm_def, eOrliczPsiNorm_eq_eLuxemburgNorm_expPowerYoung]

/-- Characterization of `ProbabilityTheory.MemOrliczPsi` via finiteness of the extended
`expPowerYoung` Luxemburg norm. -/
theorem memOrliczPsi_iff_eLuxemburgNorm_ne_top (α : ℝ) (X : Ω → ℝ) (P : Measure Ω) :
    MemOrliczPsi α X P ↔ MeasureTheory.eLuxemburgNorm (expPowerYoung α) X P ≠ ⊤ := by
  rw [memOrliczPsi_iff, eOrliczPsiNorm_eq_eLuxemburgNorm_expPowerYoung]

/-- Extended sub-Gaussian product inequality: $\|X Y\|_{\psi_1}^{\mathrm{ext}} \le
\|X\|_{\psi_2}^{\mathrm{ext}} \|Y\|_{\psi_2}^{\mathrm{ext}}$ for a.e.-strongly-measurable real
random variables. -/
theorem eOrliczPsiNorm_one_mul_le {X Y : Ω → ℝ} {P : Measure Ω}
    (hX : AEStronglyMeasurable X P) (hY : AEStronglyMeasurable Y P) :
    eOrliczPsiNorm 1 (fun ω ↦ X ω * Y ω) P ≤ eOrliczPsiNorm 2 X P * eOrliczPsiNorm 2 Y P := by
  simp_rw [eOrliczPsiNorm_eq_eLuxemburgNorm_expPowerYoung]
  exact eLuxemburgNorm_expPowerYoung_one_mul_le hX hY

/-- Membership closure of $L^{\psi_2} \times L^{\psi_2} \to L^{\psi_1}$ under pointwise
multiplication. -/
theorem memOrliczPsi_one_mul {X Y : Ω → ℝ} {P : Measure Ω}
    (hX : AEStronglyMeasurable X P) (hY : AEStronglyMeasurable Y P)
    (hXmem : MemOrliczPsi 2 X P) (hYmem : MemOrliczPsi 2 Y P) :
    MemOrliczPsi 1 (fun ω ↦ X ω * Y ω) P :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top hXmem hYmem) (eOrliczPsiNorm_one_mul_le hX hY)

/-- Real-valued Cauchy--Schwarz Orlicz bound $\|X Y\|_{\psi_1} \le \|X\|_{\psi_2} \|Y\|_{\psi_2}$
for $X, Y \in L^{\psi_2}(P)$. -/
theorem psiOrliczNorm_one_mul_le {X Y : Ω → ℝ} {P : Measure Ω}
    (hX : AEStronglyMeasurable X P) (hY : AEStronglyMeasurable Y P)
    (hXmem : MemOrliczPsi 2 X P) (hYmem : MemOrliczPsi 2 Y P) :
    psiOrliczNorm 1 (fun ω ↦ X ω * Y ω) P ≤ psiOrliczNorm 2 X P * psiOrliczNorm 2 Y P := by
  simp_rw [psiOrliczNorm_eq_orliczPsiNorm]
  exact orliczPsiNorm_one_mul_le hX hY
    ((memOrliczPsi_iff_eLuxemburgNorm_ne_top 2 X P).mp hXmem)
    ((memOrliczPsi_iff_eLuxemburgNorm_ne_top 2 Y P).mp hYmem)

/-- Every a.e.-strongly-measurable $X \in L^{\psi_2}(P)$ has $X^2 \in L^{\psi_1}(P)$. -/
theorem memOrliczPsi_one_sq {X : Ω → ℝ} {P : Measure Ω}
    (hX : AEStronglyMeasurable X P) (hXmem : MemOrliczPsi 2 X P) :
    MemOrliczPsi 1 (fun ω ↦ (X ω) ^ 2) P := by
  simpa only [sq] using memOrliczPsi_one_mul hX hX hXmem hXmem

/-- Square Orlicz bound $\|X^2\|_{\psi_1} \le \|X\|_{\psi_2}^2$ for $X \in L^{\psi_2}(P)$. -/
theorem psiOrliczNorm_one_sq_le {X : Ω → ℝ} {P : Measure Ω}
    (hX : AEStronglyMeasurable X P) (hXmem : MemOrliczPsi 2 X P) :
    psiOrliczNorm 1 (fun ω ↦ (X ω) ^ 2) P ≤ (psiOrliczNorm 2 X P) ^ 2 := by
  simpa only [sq] using psiOrliczNorm_one_mul_le hX hX hXmem hXmem

private lemma exp_integral_le_integral_exp {P : Measure Ω} [IsProbabilityMeasure P]
    {u : Ω → ℝ} (hu : Integrable u P) (hexp : Integrable (fun ω ↦ Real.exp (u ω)) P) :
    Real.exp (∫ ω, u ω ∂P) ≤ ∫ ω, Real.exp (u ω) ∂P := by
  set m : ℝ := ∫ ω, u ω ∂P
  have hpt : ∀ ω, Real.exp m * (1 + (u ω - m)) ≤ Real.exp (u ω) := fun ω ↦ calc
    Real.exp m * (1 + (u ω - m))
        ≤ Real.exp m * Real.exp (u ω - m) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (u ω - m)])
            (Real.exp_nonneg m)
    _ = Real.exp (u ω) := by rw [← Real.exp_add]; congr 1; ring
  have hint_sub : Integrable (fun ω ↦ u ω - m) P := hu.sub (integrable_const m)
  have hmono := integral_mono (((integrable_const (1 : ℝ)).add hint_sub).const_mul (Real.exp m))
    hexp hpt
  simpa [integral_const_mul, integral_add (integrable_const (1 : ℝ)) hint_sub,
    integral_sub hu (integrable_const m), integral_const, probReal_univ, m] using hmono

private lemma integrable_and_integral_exp_sq_div_le_two {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEStronglyMeasurable X P) (hmem : MemOrliczPsi 2 X P)
    {s : ℝ} (hs : 0 < s) (hle : psiOrliczNorm 2 X P ≤ s) :
    Integrable (fun ω ↦ Real.exp ((X ω) ^ 2 / s ^ 2)) P ∧
      ∫ ω, Real.exp ((X ω) ^ 2 / s ^ 2) ∂P ≤ 2 := by
  have hnorm : MeasureTheory.eLuxemburgNorm (expPowerYoung 2) X P ≤ ENNReal.ofReal s :=
    (eLuxemburgNorm_expPowerYoung_le_ofReal_iff hs.le).mpr
      ⟨(memOrliczPsi_iff_eLuxemburgNorm_ne_top 2 X P).mp hmem,
        (psiOrliczNorm_eq_orliczPsiNorm 2 X P).symm.trans_le hle⟩
  set c : ℝ≥0 := Real.toNNReal s
  have hc_coe : (c : ℝ) = s := Real.coe_toNNReal s hs.le
  have hint1 : ∫⁻ ω, expPowerYoung 2 (‖X ω‖₊ / c) ∂P ≤ 1 :=
    (MeasureTheory.eLuxemburgNorm_le_coe_iff (isYoungFunction_expPowerYoung one_le_two) hX
      (Real.toNNReal_pos.mpr hs)).mp (by rwa [← ENNReal.ofReal_coe_nnreal, hc_coe])
  have hl : ∫⁻ ω, ENNReal.ofReal (Real.exp ((X ω) ^ 2 / s ^ 2)) ∂P ≤ 2 := by
    have hadd : (∫⁻ ω, expPowerYoung 2 (‖X ω‖₊ / c) ∂P) + ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P =
        ∫⁻ ω, ENNReal.ofReal (Real.exp ((X ω) ^ 2 / s ^ 2)) ∂P := by
      rw [← lintegral_add_right _ measurable_const]
      refine lintegral_congr fun ω ↦ ?_
      have hsq_eq : (|X ω| / s) ^ (2 : ℝ) = (X ω) ^ 2 / s ^ 2 := by
        rw [Real.rpow_two, div_pow, sq_abs]
      have hge1 : 1 ≤ Real.exp ((X ω) ^ 2 / s ^ 2) := Real.one_le_exp (by positivity)
      rw [expPowerYoung_apply, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, hc_coe, hsq_eq,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hge1) zero_le_one,
        sub_add_cancel]
    rw [← hadd, lintegral_const, measure_univ, mul_one]
    exact (add_le_add_left hint1 1).trans_eq one_add_one_eq_two
  have hm : AEStronglyMeasurable (fun ω ↦ Real.exp ((X ω) ^ 2 / s ^ 2)) P :=
    Real.continuous_exp.comp_aestronglyMeasurable
      (((continuous_pow 2).div_const (s ^ 2)).comp_aestronglyMeasurable hX)
  have hint : Integrable (fun ω ↦ Real.exp ((X ω) ^ 2 / s ^ 2)) P :=
    (lintegral_ofReal_ne_top_iff_integrable hm (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).mp
      (hl.trans_lt ENNReal.ofNat_lt_top).ne
  have hreal := ENNReal.toReal_mono ENNReal.ofNat_ne_top
    ((ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).trans_le hl)
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.exp_nonneg _),
    ENNReal.toReal_ofNat] at hreal
  exact ⟨hint, hreal⟩

/-- On any probability space, if $\mathbb{E}[Y^2] = 1$, the unshifted exponential moment set
$\{t > 0 : \mathbb{E}[\exp(|Y|^2 / t)] \le 1\}$ is empty because $\exp(u) \ge 1 + u$ forces
$\mathbb{E}[\exp(|Y|^2 / t)] \ge 1 + 1 / t > 1$. -/
theorem empty_literal_orliczSet_of_second_moment_one {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hsq : ∫ ω, (Y ω) ^ 2 ∂P = 1) :
    {t : ℝ | 0 < t ∧ Integrable (fun ω ↦ Real.exp (|Y ω| ^ (2 : ℝ) / t)) P ∧
      ∫ ω, Real.exp (|Y ω| ^ (2 : ℝ) / t) ∂P ≤ 1} = ∅ := by
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro ht hint hle
  set f : Ω → ℝ := fun ω ↦ Real.exp (|Y ω| ^ (2 : ℝ) / t)
  have hf_eq : ∀ ω, |Y ω| ^ (2 : ℝ) = (Y ω) ^ 2 := fun ω ↦ by rw [Real.rpow_two, sq_abs]
  have hY2_meas : AEStronglyMeasurable (fun ω ↦ (Y ω) ^ 2) P :=
    (((Real.measurable_log.const_mul t).comp_aemeasurable
      hint.aestronglyMeasurable.aemeasurable).aestronglyMeasurable).congr
      (ae_of_all _ fun ω ↦ by
        dsimp only [Function.comp_def, f]; rw [Real.log_exp, hf_eq, mul_div_cancel₀ _ ht.ne'])
  have hY2_int : Integrable (fun ω ↦ (Y ω) ^ 2) P :=
    (hint.const_mul t).mono' hY2_meas (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [f]; rw [hf_eq]
      exact ((div_le_iff₀ ht).mp
        (by linarith [Real.add_one_le_exp ((Y ω) ^ 2 / t)])).trans_eq (mul_comm _ _))
  have hpt : ∀ ω, 1 + (1 / t) * (Y ω) ^ 2 ≤ f ω := fun ω ↦ by
    dsimp only [f]; rw [hf_eq, one_div_mul_eq_div]
    linarith [Real.add_one_le_exp ((Y ω) ^ 2 / t)]
  have hmono := integral_mono ((integrable_const (1 : ℝ)).add (hY2_int.const_mul (1 / t))) hint hpt
  simp only [Pi.add_apply] at hmono
  rw [integral_add (integrable_const (1 : ℝ)) (hY2_int.const_mul (1 / t)),
    integral_const, probReal_univ, one_smul, integral_const_mul, hsq, mul_one] at hmono
  linarith [one_div_pos.mpr ht]

/-- On any probability space, every a.e.-strongly-measurable $Y \in L^{\psi_2}(P)$ with
$\mathbb{E}[Y^2] = 1$ satisfies $(\log 2)^{-1/2} \le \|Y\|_{\psi_2}$ and $1 < \|Y\|_{\psi_2}$. -/
theorem one_lt_psiOrliczNorm_two_of_second_moment_one {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : AEStronglyMeasurable Y P) (hmem : MemOrliczPsi 2 Y P)
    (hsq : ∫ ω, (Y ω) ^ 2 ∂P = 1) :
    1 / Real.sqrt (Real.log 2) ≤ psiOrliczNorm 2 Y P ∧ 1 < psiOrliczNorm 2 Y P := by
  set s : ℝ := psiOrliczNorm 2 Y P
  have hs_pos : 0 < s := by
    rcases eq_or_lt_of_le (psiOrliczNorm_nonneg 2 Y P) with h0 | hpos
    · exfalso
      have he0 : eOrliczPsiNorm 2 Y P = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp h0.symm |>.resolve_right hmem
      have hae0 : (fun ω ↦ (Y ω) ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
        ((eOrliczPsiNorm_eq_zero_iff two_pos hY).mp he0).mono fun _ hω ↦ by simp [hω]
      have h0int : ∫ ω, (Y ω) ^ 2 ∂P = 0 := by rw [integral_congr_ae hae0, integral_zero]
      linarith
    · exact hpos
  obtain ⟨hexp_int, hexp_le⟩ := integrable_and_integral_exp_sq_div_le_two hY hmem hs_pos le_rfl
  have hu_int : Integrable (fun ω ↦ (Y ω) ^ 2 / s ^ 2) P :=
    ((hmem.memLp two_pos hY 2).integrable_sq).div_const (s ^ 2)
  have hjensen : Real.exp (1 / s ^ 2) ≤ 2 := by
    have hmean : ∫ ω, (Y ω) ^ 2 / s ^ 2 ∂P = 1 / s ^ 2 := by rw [integral_div, hsq]
    exact (hmean ▸ exp_integral_le_integral_exp hu_int hexp_int).trans hexp_le
  have hlog_le : 1 / s ^ 2 ≤ Real.log 2 := (Real.le_log_iff_exp_le zero_lt_two).mpr hjensen
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsqrt_pos : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2_pos
  have hge : 1 / Real.sqrt (Real.log 2) ≤ s := by
    rw [div_le_iff₀ hsqrt_pos]
    refine (sq_le_sq₀ zero_le_one (by positivity)).mp ?_
    rw [one_pow, mul_pow, Real.sq_sqrt hlog2_pos.le]
    exact ((div_le_iff₀ (sq_pos_of_pos hs_pos)).mp hlog_le).trans_eq (mul_comm _ _)
  have hsqrt_lt1 : Real.sqrt (Real.log 2) < 1 := by
    have hlog2_lt1 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp zero_lt_two).mpr
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
    simpa using Real.sqrt_lt_sqrt hlog2_pos.le hlog2_lt1
  exact ⟨hge, ((one_lt_div hsqrt_pos).mpr hsqrt_lt1).trans_le hge⟩

/-- Under `ProbabilityTheory.gaussianReal 0 1`, the coordinate map `id : ℝ → ℝ` has mean $0$,
second moment $1$, and finite $\psi_2$ Orlicz quasi-norm strictly between $1$ and $2$. -/
theorem gaussianReal_zero_one_psiOrliczNorm_two :
    ∫ x, x ∂(gaussianReal 0 1) = 0 ∧
      ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 ∧
      MemOrliczPsi 2 (id : ℝ → ℝ) (gaussianReal 0 1) ∧
      1 < psiOrliczNorm 2 (id : ℝ → ℝ) (gaussianReal 0 1) ∧
      psiOrliczNorm 2 (id : ℝ → ℝ) (gaussianReal 0 1) ≤ 2 := by
  set P : Measure ℝ := gaussianReal 0 1
  have hmean : ∫ x, x ∂P = 0 := integral_id_gaussianReal
  have hsq : ∫ x, x ^ 2 ∂P = 1 := by
    have hvar : Var[fun x ↦ x; P] = (1 : ℝ≥0) := variance_fun_id_gaussianReal
    rw [variance_eq_integral measurable_id'.aemeasurable, hmean] at hvar
    simpa using hvar
  have he_le2 : eOrliczPsiNorm 2 (id : ℝ → ℝ) P ≤ (2 : ℝ≥0) := by
    rw [eOrliczPsiNorm_le_coe_iff two_pos aestronglyMeasurable_id (by norm_num : (0 : ℝ≥0) < 2)]
    have hint1 : Integrable (fun x : ℝ ↦ Real.exp (1 * ((1 / 4 : ℝ) * x ^ 2))) P :=
      (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff (1 / 4 : ℝ) 1).mpr
        (by norm_num)
    have hint_g : Integrable (fun x : ℝ ↦ Real.exp ((1 / 4 : ℝ) * x ^ 2)) P := by
      simpa only [one_mul] using hint1
    have hmgf_g : ∫ x : ℝ, Real.exp ((1 / 4 : ℝ) * x ^ 2) ∂P = (1 / 2 : ℝ) ^ (-1 / 2 : ℝ) := by
      have hm := TauCeti.Probability.mgf_mul_sq_gaussianReal (w := (1 / 4 : ℝ)) (t := 1)
        (by norm_num)
      rw [mgf] at hm
      simpa only [one_mul, show (1 : ℝ) - 2 * 1 * (1 / 4 : ℝ) = 1 / 2 by norm_num] using hm
    have hval_le2 : ∫ x : ℝ, Real.exp ((1 / 4 : ℝ) * x ^ 2) ∂P ≤ 2 := by
      rw [hmgf_g, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (by norm_num),
        ← Real.sqrt_eq_rpow]
      have hsq2 : (1 / 2 : ℝ) ≤ Real.sqrt (1 / 2 : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      exact (inv_le_iff_one_le_mul₀' (Real.sqrt_pos.mpr (by norm_num))).mpr (by linarith)
    have hpsi_eq : ∀ x : ℝ, psiOrlicz 2 (|x| / ((2 : ℝ≥0) : ℝ)) =
        Real.exp ((1 / 4 : ℝ) * x ^ 2) - 1 := fun x ↦ by
      rw [psiOrlicz_def, NNReal.coe_ofNat, Real.rpow_two, div_pow, sq_abs]; ring_nf
    simp_rw [id_eq, hpsi_eq]
    have hint_sub : Integrable (fun x : ℝ ↦ Real.exp ((1 / 4 : ℝ) * x ^ 2) - 1) P :=
      hint_g.sub (integrable_const 1)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sub
      (ae_of_all _ fun x ↦ sub_nonneg.mpr (Real.one_le_exp (by positivity))),
      integral_sub hint_g (integrable_const 1), integral_const, probReal_univ, one_smul]
    exact ENNReal.ofReal_le_one.mpr (by linarith)
  have hmem : MemOrliczPsi 2 (id : ℝ → ℝ) P := ne_top_of_le_ne_top ENNReal.coe_ne_top he_le2
  have hle2 : psiOrliczNorm 2 (id : ℝ → ℝ) P ≤ 2 :=
    (ENNReal.toReal_mono ENNReal.coe_ne_top he_le2).trans_eq (by norm_num)
  exact ⟨hmean, hsq, hmem,
    (one_lt_psiOrliczNorm_two_of_second_moment_one aestronglyMeasurable_id hmem hsq).2, hle2⟩

end OrliczCalculusAndErrata

/-! ### 2. Sub-Gaussian MGF Bridge, Generalized Bernstein, and Hanson--Wright -/

section SubgaussianBridgeAndConcentration

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma exp_sub_one_sub_le_half_sq_mul_exp_abs_aux (u : ℝ) :
    Real.exp u - 1 - u ≤ (1 / 2) * u ^ 2 * Real.exp |u| := by
  have hs (x : ℝ) : HasSum (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
  have ht : HasSum (fun k : ℕ ↦ u ^ (k + 2) / ((k + 2).factorial : ℝ))
      (Real.exp u - (1 + u)) := by
    simpa [Finset.sum_range_succ, Nat.factorial, add_comm] using (hasSum_nat_add_iff' 2).mpr (hs u)
  suffices Real.exp u - (1 + u) ≤ (1 / 2) * u ^ 2 * Real.exp |u| by linarith
  rw [← ht.tsum_eq, ← ((hs |u|).mul_left ((1 / 2) * u ^ 2)).tsum_eq]
  refine ht.summable.tsum_le_tsum (fun k ↦ (le_abs_self _).trans ?_) ((hs |u|).mul_left _).summable
  have hfac : (2 : ℝ) * (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
    exact_mod_cast (by simpa [Nat.factorial_succ, mul_assoc] using
      Nat.mul_le_mul_right k.factorial (show 2 ≤ (k + 2) * (k + 1) by nlinarith))
  rw [abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (k + 2).factorial), pow_add, sq_abs,
    show (1 / 2) * u ^ 2 * (|u| ^ k / (k.factorial : ℝ)) =
      |u| ^ k * u ^ 2 / (2 * (k.factorial : ℝ)) by ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have hmul := mul_le_mul_of_nonneg_right
    (show (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)])
    (mul_nonneg zero_le_two (Real.exp_nonneg (1 / 2 : ℝ)))
  have hprod : Real.exp (-1 / 2 : ℝ) * (2 * Real.exp (1 / 2 : ℝ)) = 2 := by
    rw [mul_left_comm, ← Real.exp_add, show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring, Real.exp_zero,
      mul_one]
  linarith

private lemma mul_le_half_sq_add_div_sq {K : ℝ} (hK : 0 < K) (t x : ℝ) :
    t * x ≤ K ^ 2 * t ^ 2 / 2 + x ^ 2 / K ^ 2 := by
  have h0 : 0 ≤ (K * t - x / K) ^ 2 := sq_nonneg _
  have h1 : (K * t - x / K) ^ 2 = K ^ 2 * t ^ 2 - 2 * (t * x) + x ^ 2 / K ^ 2 := by
    field_simp [hK.ne']; ring
  have h2 : 0 ≤ x ^ 2 / K ^ 2 := by positivity
  linarith

/-- **Centered $\psi_2$ to `HasSubgaussianMGF` bridge**: if $X$ is centered on a probability space
and $\|X\|_{\psi_2} \le K$ ($K > 0$), then $X$ satisfies `ProbabilityTheory.HasSubgaussianMGF` with
variance parameter $8 K^2$. -/
theorem hasSubgaussianMGF_of_psiOrliczNorm_two_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {K : ℝ} (hX : AEStronglyMeasurable X P) (hmem : MemOrliczPsi 2 X P)
    (hmean : ∫ ω, X ω ∂P = 0) (hK : 0 < K) (hle : psiOrliczNorm 2 X P ≤ K) :
    HasSubgaussianMGF X (Real.toNNReal (8 * K ^ 2)) P := by
  obtain ⟨hexp_int, hexp_le2⟩ := integrable_and_integral_exp_sq_div_le_two hX hmem hK hle
  have hX_int : Integrable X P := hmem.integrable two_pos hX
  have hint_all : ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * X ω)) P := fun t ↦
    (hexp_int.const_mul (Real.exp (K ^ 2 * t ^ 2 / 2))).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable (hX.const_mul t))
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
        exact Real.exp_le_exp.mpr (mul_le_half_sq_add_div_sq hK t (X ω)))
  refine ⟨hint_all, fun t ↦ ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), show 8 * K ^ 2 * t ^ 2 / 2 = 4 * K ^ 2 * t ^ 2 by ring,
    mgf]
  rcases le_total (|t| * K) 1 with hsmall | hlarge
  · set s : ℝ := |t| * K
    have hs_sq : s ^ 2 = K ^ 2 * t ^ 2 := by dsimp only [s]; rw [mul_pow, sq_abs]; ring
    have hpt : ∀ ω, Real.exp (t * X ω) ≤
        1 + t * X ω + 2 * s ^ 2 * Real.exp ((X ω) ^ 2 / K ^ 2) := fun ω ↦ by
      set u : ℝ := |X ω| / K
      have hu0 : 0 ≤ u := div_nonneg (abs_nonneg _) hK.le
      have hbase := exp_sub_one_sub_le_half_sq_mul_exp_abs_aux (t * X ω)
      have habs_eq : |t * X ω| = s * u := by
        rw [abs_mul]; dsimp only [s, u]; field_simp [hK.ne']
      have hsq_eq : (t * X ω) ^ 2 = s ^ 2 * u ^ 2 := by rw [← sq_abs, habs_eq, mul_pow]
      have hsu : s * u ≤ 1 / 2 + u ^ 2 / 2 := by
        have h1 : s * u ≤ u := mul_le_of_le_one_left hu0 hsmall
        nlinarith [sq_nonneg (u - 1)]
      have hu_exp : (1 / 2) * u ^ 2 * Real.exp (s * u) ≤ 2 * Real.exp (u ^ 2) := calc
        (1 / 2) * u ^ 2 * Real.exp (s * u)
            ≤ Real.exp (u ^ 2 / 2) * Real.exp (1 / 2 + u ^ 2 / 2) :=
              mul_le_mul (by linarith [Real.add_one_le_exp (u ^ 2 / 2)])
                (Real.exp_le_exp.mpr hsu) (Real.exp_nonneg _) (Real.exp_nonneg _)
        _ = Real.exp (1 / 2) * Real.exp (u ^ 2) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ 2 * Real.exp (u ^ 2) :=
              mul_le_mul_of_nonneg_right exp_half_le_two (Real.exp_nonneg _)
      have hu2 : u ^ 2 = (X ω) ^ 2 / K ^ 2 := by dsimp only [u]; rw [div_pow, sq_abs]
      have hstep : (1 / 2) * (t * X ω) ^ 2 * Real.exp |t * X ω| ≤
          2 * s ^ 2 * Real.exp ((X ω) ^ 2 / K ^ 2) := by
        rw [hsq_eq, habs_eq, ← hu2,
          show (1 / 2) * (s ^ 2 * u ^ 2) * Real.exp (s * u) =
            s ^ 2 * ((1 / 2) * u ^ 2 * Real.exp (s * u)) by ring,
          show 2 * s ^ 2 * Real.exp (u ^ 2) = s ^ 2 * (2 * Real.exp (u ^ 2)) by ring]
        exact mul_le_mul_of_nonneg_left hu_exp (sq_nonneg s)
      linarith
    have hint_1t : Integrable (fun ω ↦ 1 + t * X ω) P :=
      (integrable_const (1 : ℝ)).add (hX_int.const_mul t)
    have hmono := integral_mono (hint_all t) (hint_1t.add (hexp_int.const_mul (2 * s ^ 2))) hpt
    simp only [Pi.add_apply] at hmono
    rw [integral_add hint_1t (hexp_int.const_mul (2 * s ^ 2)),
      integral_add (integrable_const (1 : ℝ)) (hX_int.const_mul t),
      integral_const, probReal_univ, one_smul, integral_const_mul, hmean, mul_zero, add_zero,
      integral_const_mul] at hmono
    have hle_lin : ∫ ω, Real.exp (t * X ω) ∂P ≤ 1 + 4 * K ^ 2 * t ^ 2 := by
      have := mul_le_mul_of_nonneg_left hexp_le2 (by positivity : 0 ≤ 2 * s ^ 2)
      linarith
    exact hle_lin.trans (by linarith [Real.add_one_le_exp (4 * K ^ 2 * t ^ 2)])
  · have h1_le : 1 ≤ K ^ 2 * t ^ 2 := by
      have hsq_le : (1 : ℝ) ^ 2 ≤ (|t| * K) ^ 2 := pow_le_pow_left₀ zero_le_one hlarge 2
      rw [one_pow, mul_pow, sq_abs] at hsq_le; linarith
    have hpt : ∀ ω, Real.exp (t * X ω) ≤
        Real.exp (K ^ 2 * t ^ 2 / 2) * Real.exp ((X ω) ^ 2 / K ^ 2) := fun ω ↦ by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (mul_le_half_sq_add_div_sq hK t (X ω))
    have hmono := integral_mono (hint_all t)
      (hexp_int.const_mul (Real.exp (K ^ 2 * t ^ 2 / 2))) hpt
    rw [integral_const_mul] at hmono
    calc ∫ ω, Real.exp (t * X ω) ∂P
        ≤ Real.exp (K ^ 2 * t ^ 2 / 2) * 2 :=
          hmono.trans (mul_le_mul_of_nonneg_left hexp_le2 (Real.exp_nonneg _))
      _ ≤ Real.exp (K ^ 2 * t ^ 2 / 2) * Real.exp 1 :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (1 : ℝ)])
            (Real.exp_nonneg _)
      _ = Real.exp (K ^ 2 * t ^ 2 / 2 + 1) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (4 * K ^ 2 * t ^ 2) := Real.exp_le_exp.mpr (by linarith)

private lemma hasTwoSidedSubGammaMGF_of_psiOrliczNorm_one_le {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {K : ℝ} (hX : AEStronglyMeasurable X P)
    (hmem : MemOrliczPsi 1 X P) (hmean : ∫ ω, X ω ∂P = 0) (hK : 0 < K)
    (hle : psiOrliczNorm 1 X P ≤ K) :
    HasTwoSidedSubGammaMGF X (Real.toNNReal (18 * K ^ 2)) (Real.toNNReal (3 * K)) P := by
  have hnorm : MeasureTheory.eLuxemburgNorm (expPowerYoung 1) X P ≤ ENNReal.ofReal K :=
    (eLuxemburgNorm_expPowerYoung_le_ofReal_iff hK.le).mpr
      ⟨(memOrliczPsi_iff_eLuxemburgNorm_ne_top 1 X P).mp hmem,
        (psiOrliczNorm_eq_orliczPsiNorm 1 X P).symm.trans_le hle⟩
  have hsub := hasSubexponentialMGF_of_eLuxemburgNorm_expPowerYoung_one hK hX hmean hnorm
  rw [hasTwoSidedSubGammaMGF_iff_abs]
  have hc_coe : ((Real.toNNReal (3 * K) : ℝ≥0) : ℝ) = 3 * K := Real.coe_toNNReal _ (by positivity)
  have hv_coe : ((Real.toNNReal (18 * K ^ 2) : ℝ≥0) : ℝ) = 18 * K ^ 2 :=
    Real.coe_toNNReal _ (by positivity)
  have ht_inv : ∀ {t : ℝ}, 3 * K * |t| < 1 → |t| ≤ (3 * K)⁻¹ := fun hlt ↦ by
    rw [← one_div, le_div_iff₀' (by positivity : 0 < 3 * K)]; exact hlt.le
  refine ⟨fun t hct ↦ ?_, fun t hct ↦ ?_⟩
  · rw [hc_coe] at hct
    simpa [hmean] using hsub.integrable_exp_mul_centered t (ht_inv hct)
  · rw [hc_coe] at hct
    rw [hc_coe, hv_coe]
    have hm := hsub.centered_mgf_le t (ht_inv hct)
    simp only [hmean, sub_zero] at hm
    refine hm.trans (Real.exp_le_exp.mpr ?_)
    have hden : 0 < 1 - 3 * K * |t| := sub_pos.mpr hct
    rw [show 18 * K ^ 2 * t ^ 2 / (2 * (1 - 3 * K * |t|)) =
        (3 * K) ^ 2 * t ^ 2 / (1 - 3 * K * |t|) by field_simp [hden.ne']; ring,
      le_div_iff₀ hden]
    exact mul_le_of_le_one_right (by positivity)
      (by linarith [mul_nonneg (show (0 : ℝ) ≤ 3 * K by positivity) (abs_nonneg t)])

private lemma exp_neg_bernstein_le_exp_neg_min_aux {a b v c t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : b ≤ a) (hv : 0 < v) (hc : 0 < c) (ht : 0 ≤ t) :
    Real.exp (-t ^ 2 / (2 * (a * v + b * c * t))) ≤
      Real.exp (-(1 / (4 * a) : ℝ) * min (t ^ 2 / v) (t / c)) := by
  refine Real.exp_le_exp.mpr ?_; rw [neg_div, neg_mul, neg_le_neg_iff]
  rcases le_total (b * c * t) (a * v) with hcv | hvc
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans
      ((le_of_eq (show (1 / (4 * a) : ℝ) * (t ^ 2 / v) = t ^ 2 / (4 * (a * v)) by ring)).trans
        (div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)))
  · have ht_pos : 0 < t := by
      by_contra hle; push Not at hle; nlinarith [mul_pos ha hv, mul_pos hb hc]
    have hct : 0 < c * t := mul_pos hc ht_pos
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans
      ((le_of_eq (show (1 / (4 * a) : ℝ) * (t / c) = t ^ 2 / (4 * (a * c * t)) by field_simp)).trans
        (div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by nlinarith)))

/-- **Generalized sub-exponential Bernstein inequality (explicit constant $c = 1 / 128$)**: for
independent mean-zero random variables $X_1, \dots, X_N$ with $\|X_i\|_{\psi_1} \le K$ ($K > 0$),
nonzero weight vector $a \in \mathbb{R}^N$, and $t \ge 0$,
$\mathbb{P}(|\sum_i a_i X_i| \ge t) \le 2 \exp(-(1/128) \min(t^2 / (K^2 \|a\|_2^2),
t / (K \|a\|_\infty)))$. -/
theorem generalized_bernstein_orliczPsi1_le {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    {X : Fin N → Ω → ℝ} {K : ℝ} (hK : 0 < K) (hindep : iIndepFun X P)
    (hX : ∀ i, AEStronglyMeasurable (X i) P) (hmem : ∀ i, MemOrliczPsi 1 (X i) P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (hle : ∀ i, psiOrliczNorm 1 (X i) P ≤ K)
    {a : Fin N → ℝ} (ha : a ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |∑ i : Fin N, a i * X i ω|} ≤
      2 * Real.exp (-(1 / 128 : ℝ) *
        min (t ^ 2 / (K ^ 2 * ∑ i : Fin N, (a i) ^ 2))
          (t / (K * ((Finset.univ.sup fun i : Fin N ↦ ‖a i‖₊ : ℝ≥0) : ℝ)))) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha
  have ha2_pos : 0 < ∑ i : Fin N, (a i) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
  set a_sup : ℝ≥0 := Finset.univ.sup fun i : Fin N ↦ ‖a i‖₊
  have hainf_pos : 0 < (a_sup : ℝ) := by
    have hle_sup : ‖a i₀‖₊ ≤ a_sup :=
      Finset.le_sup (f := fun i : Fin N ↦ ‖a i‖₊) (Finset.mem_univ i₀)
    exact NNReal.coe_pos.mpr ((nnNorm_pos.mpr hi₀).trans_le hle_sup)
  set v₀ : ℝ≥0 := Real.toNNReal (18 * K ^ 2)
  set c₀ : ℝ≥0 := Real.toNNReal (3 * K)
  have hsum_sg : HasTwoSidedSubGammaMGF (fun ω ↦ ∑ i : Fin N, a i * X i ω)
      (∑ i : Fin N, ‖a i‖₊ ^ 2 * v₀) (c₀ * a_sup) P := by
    have hraw := HasTwoSidedSubGammaMGF.sum_of_iIndepFun
      (hindep.comp (fun i x ↦ a i * x) fun _ ↦ by fun_prop) (s := Finset.univ)
      (fun i _ ↦ (hasTwoSidedSubGammaMGF_of_psiOrliczNorm_one_le (hX i) (hmem i) (hmean i) hK
        (hle i)).const_mul (a i))
    refine hraw.mono le_rfl (Finset.sup_le fun i _ ↦ ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup (f := fun j : Fin N ↦ ‖a j‖₊) (Finset.mem_univ i)) (by positivity)
  have htail := hsum_sg.measureReal_abs_ge_le ht
  have hv_eq : ((∑ i : Fin N, ‖a i‖₊ ^ 2 * v₀ : ℝ≥0) : ℝ) =
      18 * (K ^ 2 * ∑ i : Fin N, (a i) ^ 2) := by
    push_cast; rw [Real.coe_toNNReal _ (by positivity), ← Finset.sum_mul]
    simp only [Real.norm_eq_abs, sq_abs]; ring
  have hc_eq : ((c₀ * a_sup : ℝ≥0) : ℝ) = 3 * (K * (a_sup : ℝ)) := by
    push_cast; rw [Real.coe_toNNReal _ (by positivity)]; ring
  rw [hv_eq, hc_eq] at htail
  refine htail.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  have h72 := exp_neg_bernstein_le_exp_neg_min_aux (a := 18) (b := 3)
    (v := K ^ 2 * ∑ i : Fin N, (a i) ^ 2) (c := K * (a_sup : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by positivity) (by positivity) ht
  refine h72.trans (Real.exp_le_exp.mpr ?_)
  have hmin_nn : 0 ≤ min (t ^ 2 / (K ^ 2 * ∑ i : Fin N, (a i) ^ 2)) (t / (K * (a_sup : ℝ))) :=
    le_min (by positivity) (by positivity)
  nlinarith

/-- **Generalized sub-exponential Bernstein inequality**: there exists a universal constant $c > 0$
such that for any probability space, independent mean-zero $\psi_1$ random variables bounded in
$\psi_1$ norm by $K > 0$, nonzero weights $a \in \mathbb{R}^N$, and $t \ge 0$, the two-regime tail
bound holds. -/
theorem generalized_bernstein_orliczPsi1 :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {N : ℕ} {X : Fin N → Ω → ℝ} {K : ℝ}, 0 < K → iIndepFun X P →
      (∀ i, AEStronglyMeasurable (X i) P) → (∀ i, MemOrliczPsi 1 (X i) P) →
      (∀ i, ∫ ω, X i ω ∂P = 0) → (∀ i, psiOrliczNorm 1 (X i) P ≤ K) →
      ∀ {a : Fin N → ℝ}, a ≠ 0 → ∀ {t : ℝ}, 0 ≤ t →
        P.real {ω | t ≤ |∑ i : Fin N, a i * X i ω|} ≤
          2 * Real.exp (-c *
            min (t ^ 2 / (K ^ 2 * ∑ i : Fin N, (a i) ^ 2))
              (t / (K * ((Finset.univ.sup fun i : Fin N ↦ ‖a i‖₊ : ℝ≥0) : ℝ)))) :=
  ⟨1 / 128, by norm_num,
    fun {_} _ {_} _ {_} {_} {_} hK hindep hX hmem hmean hle {_} ha {_} ht ↦
      by simpa only [neg_div] using
        generalized_bernstein_orliczPsi1_le hK hindep hX hmem hmean hle ha ht⟩

/-- **Unconditional generalized sub-exponential Bernstein inequality for all weight vectors
$a \in \mathbb{R}^N$ and $t \ge 0$**, including the $a = 0$ boundary case. -/
theorem generalized_bernstein_orliczPsi1_all {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    {X : Fin N → Ω → ℝ} {K : ℝ} (hK : 0 < K) (hindep : iIndepFun X P)
    (hX : ∀ i, AEStronglyMeasurable (X i) P) (hmem : ∀ i, MemOrliczPsi 1 (X i) P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (hle : ∀ i, psiOrliczNorm 1 (X i) P ≤ K)
    (a : Fin N → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |∑ i : Fin N, a i * X i ω|} ≤
      2 * Real.exp (-(1 / 128 : ℝ) *
        min (t ^ 2 / (K ^ 2 * ∑ i : Fin N, (a i) ^ 2))
          (t / (K * ((Finset.univ.sup fun i : Fin N ↦ ‖a i‖₊ : ℝ≥0) : ℝ)))) := by
  rcases eq_or_ne a 0 with rfl | ha
  · have h1 : t ^ 2 / (K ^ 2 * ∑ i : Fin N, ((0 : Fin N → ℝ) i) ^ 2) = 0 := by
      simp only [Pi.zero_apply, sq, mul_zero, Finset.sum_const_zero, div_zero]
    rw [h1, min_eq_left (by positivity), mul_zero, Real.exp_zero, mul_one]
    exact (measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans
      (probReal_univ.trans_le (by norm_num))
  · exact generalized_bernstein_orliczPsi1_le hK hindep hX hmem hmean hle ha ht

private lemma quadForm_sub_integral_eq_sum_centered {P : Measure Ω} {N : ℕ}
    {X : Fin N → Ω → ℝ} {K_sg : ℝ≥0} (hX : ∀ i, HasSubgaussianMGF (X i) K_sg P)
    (M : Matrix (Fin N) (Fin N) ℝ) (ω : Ω) :
    quadForm M X ω - ∫ ω', quadForm M X ω' ∂P =
      ∑ k : Fin N, ∑ l : Fin N, M k l * (X k ω * X l ω - ∫ ω', X k ω' * X l ω' ∂P) := by
  have hmem2 : ∀ i : Fin N, MemLp (X i) 2 P := fun i ↦ by simpa using (hX i).memLp 2
  have hint_mkl : ∀ k l : Fin N, Integrable (fun ω' ↦ M k l * X k ω' * X l ω') P := fun k l ↦ by
    simpa only [Pi.mul_apply, mul_assoc] using
      ((hmem2 k).integrable_mul (hmem2 l)).const_mul (M k l)
  have hint_sum : ∫ ω', quadForm M X ω' ∂P =
      ∑ k : Fin N, ∑ l : Fin N, M k l * ∫ ω', X k ω' * X l ω' ∂P := by
    simp_rw [quadForm_def]
    rw [integral_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ hint_mkl k l]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun l _ ↦ hint_mkl k l]
    exact Finset.sum_congr rfl fun l _ ↦ by
      simpa only [mul_assoc] using integral_const_mul (M k l) (fun ω' ↦ X k ω' * X l ω')
  rw [quadForm_def, hint_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- **Hanson--Wright inequality in $\psi_2$ Orlicz norm (explicit constant $c = 1 / 131072$)**:
for independent mean-zero random variables $X_1, \dots, X_N$ with $\|X_i\|_{\psi_2} \le K$
($K > 0$), any nonzero matrix $M \in \mathbb{R}^{N \times N}$, and $t \ge 0$,
$\mathbb{P}(|\sum_{k,l} M_{kl}(X_k X_l - \mathbb{E}[X_k X_l])| \ge t) \le
2 \exp(-(1/131072) \min(t^2 / (K^4 \|M\|_F^2), t / (K^2 \|M\|)))$. -/
theorem hanson_wright_orliczPsi2_le {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    {X : Fin N → Ω → ℝ} {K : ℝ} (hK : 0 < K) (hindep : iIndepFun X P)
    (hX : ∀ i, AEStronglyMeasurable (X i) P) (hmem : ∀ i, MemOrliczPsi 2 (X i) P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (hle : ∀ i, psiOrliczNorm 2 (X i) P ≤ K)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤
        |∑ k : Fin N, ∑ l : Fin N, M k l * (X k ω * X l ω - ∫ ω', X k ω' * X l ω' ∂P)|} ≤
      2 * Real.exp (-(1 / 131072 : ℝ) *
        min (t ^ 2 / (K ^ 4 * ∑ k : Fin N, ∑ l : Fin N, (M k l) ^ 2))
          (t / (K ^ 2 * Matrix.spectralNorm M))) := by
  set K_sg : ℝ≥0 := Real.toNNReal (8 * K ^ 2)
  have hK_sg_coe : (K_sg : ℝ) = 8 * K ^ 2 := Real.coe_toNNReal _ (by positivity)
  have hK_sg_pos : 0 < (K_sg : ℝ) := by rw [hK_sg_coe]; positivity
  have hsubG : ∀ i, HasSubgaussianMGF (X i) K_sg P := fun i ↦
    hasSubgaussianMGF_of_psiOrliczNorm_two_le (hX i) (hmem i) (hmean i) hK (hle i)
  have hhw := hindep.measureReal_abs_quadForm_sub_integral_ge_le_of_hasSubgaussianMGF
    hsubG hK_sg_pos hM ht
  simp_rw [quadForm_sub_integral_eq_sum_centered hsubG M] at hhw
  refine hhw.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  have hspec_pos : 0 < Matrix.spectralNorm M :=
    lt_of_le_of_ne (Matrix.spectralNorm_nonneg M)
      (Ne.symm ((Matrix.spectralNorm_eq_zero_iff M).not.mpr hM))
  rw [hK_sg_coe, ← Matrix.spectralNorm_eq_l2OpNorm M]
  have h1 : (1 / 64 : ℝ) * (t ^ 2 / (K ^ 4 * ∑ k : Fin N, ∑ l : Fin N, (M k l) ^ 2)) =
      t ^ 2 / ((8 * K ^ 2) ^ 2 * ∑ k : Fin N, ∑ l : Fin N, (M k l) ^ 2) := by ring
  have h2 : (1 / 64 : ℝ) * (t / (K ^ 2 * Matrix.spectralNorm M)) ≤
      t / (8 * K ^ 2 * Matrix.spectralNorm M) := by
    rw [show (1 / 64 : ℝ) * (t / (K ^ 2 * Matrix.spectralNorm M)) =
        t / (64 * K ^ 2 * Matrix.spectralNorm M) by ring]
    exact div_le_div_of_nonneg_left ht (by positivity)
      (by nlinarith [mul_pos (sq_pos_of_pos hK) hspec_pos])
  have hmin_le : (1 / 64 : ℝ) *
      min (t ^ 2 / (K ^ 4 * ∑ k : Fin N, ∑ l : Fin N, (M k l) ^ 2))
        (t / (K ^ 2 * Matrix.spectralNorm M)) ≤
      min (t ^ 2 / ((8 * K ^ 2) ^ 2 * ∑ k : Fin N, ∑ l : Fin N, (M k l) ^ 2))
        (t / (8 * K ^ 2 * Matrix.spectralNorm M)) :=
    le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans_eq h1)
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans h2)
  nlinarith

/-- **Unconditional Hanson--Wright inequality for all matrices $M$ when $t > 0$**: extends
`hanson_wright_orliczPsi2_le` to $M = 0$ whenever $t > 0$ (where the left-hand event is empty). -/
theorem hanson_wright_orliczPsi2_of_pos {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    {X : Fin N → Ω → ℝ} {K : ℝ} (hK : 0 < K) (hindep : iIndepFun X P)
    (hX : ∀ i, AEStronglyMeasurable (X i) P) (hmem : ∀ i, MemOrliczPsi 2 (X i) P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (hle : ∀ i, psiOrliczNorm 2 (X i) P ≤ K)
    (M : Matrix (Fin N) (Fin N) ℝ) {t : ℝ} (ht : 0 < t) :
    P.real {ω | t ≤
        |∑ k : Fin N, ∑ l : Fin N, M k l * (X k ω * X l ω - ∫ ω', X k ω' * X l ω' ∂P)|} ≤
      2 * Real.exp (-(1 / 131072 : ℝ) *
        min (t ^ 2 / (K ^ 4 * ∑ k : Fin N, ∑ l : Fin N, (M k l) ^ 2))
          (t / (K ^ 2 * Matrix.spectralNorm M))) := by
  rcases eq_or_ne M 0 with rfl | hM
  · have hemp : {ω : Ω | t ≤ |∑ k : Fin N, ∑ l : Fin N,
        (0 : Matrix (Fin N) (Fin N) ℝ) k l * (X k ω * X l ω - ∫ ω', X k ω' * X l ω' ∂P)|} = ∅ := by
      ext ω; simp [ht.not_ge]
    rw [hemp, measureReal_empty]; positivity
  · exact hanson_wright_orliczPsi2_le hK hindep hX hmem hmean hle hM ht.le

/-- **Hanson--Wright inequality in $\psi_2$ Orlicz norm**: there exists a universal constant $c > 0$
such that for any probability space, independent mean-zero $\psi_2$ random variables bounded in
$\psi_2$ norm by $K > 0$, nonzero $M \in \mathbb{R}^{N \times N}$, and $t \ge 0$, the centered
quadratic form satisfies the two-regime tail bound. -/
theorem hanson_wright_orliczPsi2 :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {N : ℕ} {X : Fin N → Ω → ℝ} {K : ℝ}, 0 < K → iIndepFun X P →
      (∀ i, AEStronglyMeasurable (X i) P) → (∀ i, MemOrliczPsi 2 (X i) P) →
      (∀ i, ∫ ω, X i ω ∂P = 0) → (∀ i, psiOrliczNorm 2 (X i) P ≤ K) →
      ∀ {M : Matrix (Fin N) (Fin N) ℝ}, M ≠ 0 → ∀ {t : ℝ}, 0 ≤ t →
        P.real {ω | t ≤
            |∑ k : Fin N, ∑ l : Fin N, M k l * (X k ω * X l ω - ∫ ω', X k ω' * X l ω' ∂P)|} ≤
          2 * Real.exp (-c *
            min (t ^ 2 / (K ^ 4 * ∑ k : Fin N, ∑ l : Fin N, (M k l) ^ 2))
              (t / (K ^ 2 * Matrix.spectralNorm M))) :=
  ⟨1 / 131072, by norm_num,
    fun {_} _ {_} _ {_} {_} {_} hK hindep hX hmem hmean hle {_} hM {_} ht ↦
      by simpa only [neg_div] using
        hanson_wright_orliczPsi2_le hK hindep hX hmem hmean hle hM ht⟩

/-- **Unconditional Hanson--Wright inequality for all matrices $M \in \mathbb{R}^{N \times N}$ and
$t \ge 0$**, including the $M = 0$ boundary case. -/
theorem hanson_wright_orliczPsi2_all {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    {X : Fin N → Ω → ℝ} {K : ℝ} (hK : 0 < K) (hindep : iIndepFun X P)
    (hX : ∀ i, AEStronglyMeasurable (X i) P) (hmem : ∀ i, MemOrliczPsi 2 (X i) P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (hle : ∀ i, psiOrliczNorm 2 (X i) P ≤ K)
    (M : Matrix (Fin N) (Fin N) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤
        |∑ k : Fin N, ∑ l : Fin N, M k l * (X k ω * X l ω - ∫ ω', X k ω' * X l ω' ∂P)|} ≤
      2 * Real.exp (-(1 / 131072 : ℝ) *
        min (t ^ 2 / (K ^ 4 * ∑ k : Fin N, ∑ l : Fin N, (M k l) ^ 2))
          (t / (K ^ 2 * Matrix.spectralNorm M))) := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp only [Matrix.zero_apply, sq, mul_zero, Finset.sum_const_zero, Matrix.spectralNorm_zero,
      div_zero, min_self, Real.exp_zero, mul_one]
    exact (measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans
      (probReal_univ.trans_le (by norm_num))
  · exact hanson_wright_orliczPsi2_le hK hindep hX hmem hmean hle hM ht

end SubgaussianBridgeAndConcentration

/-! ### 3. Sub-Gaussian Noise Design, Sample-Average Bilinear Tails, and Principal Submatrix -/

section SubgaussianNoiseAndPrincipalSubmatrix

/-- Standing sub-Gaussian noise-matrix model on $n$ samples in dimension $p$: mutually independent
mean-zero, unit-variance, measurable entries $Y_{qj}$ with $\|Y_{qj}\|_{\psi_2} \le K$ ($K > 0$). -/
def IsSubgaussianNoiseMatrix {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n p : ℕ}
    (K : ℝ) (Y : Fin n → Fin p → Ω → ℝ) : Prop :=
  0 < K ∧
    iIndepFun (fun idx : Fin n × Fin p ↦ Y idx.1 idx.2) P ∧
    (∀ q j, Measurable (Y q j)) ∧
    (∀ q j, ∫ ω, Y q j ω ∂P = 0) ∧
    (∀ q j, ∫ ω, (Y q j ω) ^ 2 ∂P = 1) ∧
    (∀ q j, MemOrliczPsi 2 (Y q j) P ∧ psiOrliczNorm 2 (Y q j) P ≤ K)

/-- Definitional expansion of `IsSubgaussianNoiseMatrix`. -/
lemma isSubgaussianNoiseMatrix_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n p : ℕ}
    (K : ℝ) (Y : Fin n → Fin p → Ω → ℝ) :
    IsSubgaussianNoiseMatrix P K Y =
      (0 < K ∧ iIndepFun (fun idx : Fin n × Fin p ↦ Y idx.1 idx.2) P ∧
        (∀ q j, Measurable (Y q j)) ∧ (∀ q j, ∫ ω, Y q j ω ∂P = 0) ∧
        (∀ q j, ∫ ω, (Y q j ω) ^ 2 ∂P = 1) ∧
        (∀ q j, MemOrliczPsi 2 (Y q j) P ∧ psiOrliczNorm 2 (Y q j) P ≤ K)) := rfl

/-- Logical characterization of `IsSubgaussianNoiseMatrix`. -/
@[simp, grind =]
theorem isSubgaussianNoiseMatrix_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n p : ℕ}
    {K : ℝ} {Y : Fin n → Fin p → Ω → ℝ} :
    IsSubgaussianNoiseMatrix P K Y ↔
      0 < K ∧ iIndepFun (fun idx : Fin n × Fin p ↦ Y idx.1 idx.2) P ∧
        (∀ q j, Measurable (Y q j)) ∧ (∀ q j, ∫ ω, Y q j ω ∂P = 0) ∧
        (∀ q j, ∫ ω, (Y q j ω) ^ 2 ∂P = 1) ∧
        (∀ q j, MemOrliczPsi 2 (Y q j) P ∧ psiOrliczNorm 2 (Y q j) P ≤ K) := Iff.rfl

/-- Any measure supporting `IsSubgaussianNoiseMatrix` is automatically a probability measure. -/
theorem IsSubgaussianNoiseMatrix.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n p : ℕ} {K : ℝ} {Y : Fin n → Fin p → Ω → ℝ}
    (hY : IsSubgaussianNoiseMatrix P K Y) : IsProbabilityMeasure P :=
  hY.2.1.isProbabilityMeasure

/-- Joint non-vacuity witness: i.i.d. standard Gaussian coordinates on the product probability space
`Measure.pi (fun _ : Fin n × Fin p ↦ gaussianReal 0 1)` satisfy `IsSubgaussianNoiseMatrix` with
$K = 2$. -/
theorem isSubgaussianNoiseMatrix_pi_gaussianReal (n p : ℕ) :
    IsSubgaussianNoiseMatrix (Measure.pi fun _ : Fin n × Fin p ↦ gaussianReal 0 1) 2
      (fun q j ω ↦ ω (q, j)) := by
  set P : Measure (Fin n × Fin p → ℝ) := Measure.pi fun _ : Fin n × Fin p ↦ gaussianReal 0 1
  obtain ⟨hmean0, hsq0, hmem0, _, hle2⟩ := gaussianReal_zero_one_psiOrliczNorm_two
  refine ⟨two_pos,
    iIndepFun_pi (X := fun _ : Fin n × Fin p ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id,
    fun q j ↦ measurable_pi_apply (q, j), fun q j ↦ ?_, fun q j ↦ ?_, fun q j ↦ ?_⟩
  · have hmp := measurePreserving_eval (fun _ : Fin n × Fin p ↦ gaussianReal 0 1) (q, j)
    have hmap := integral_map (μ := P) (measurable_pi_apply (q, j)).aemeasurable
      (f := fun x : ℝ ↦ x) aestronglyMeasurable_id
    rw [hmp.map_eq] at hmap
    exact hmap.symm.trans hmean0
  · have hmp := measurePreserving_eval (fun _ : Fin n × Fin p ↦ gaussianReal 0 1) (q, j)
    have hmap := integral_map (μ := P) (measurable_pi_apply (q, j)).aemeasurable
      (f := fun x : ℝ ↦ x ^ 2) ((continuous_pow 2).aestronglyMeasurable)
    rw [hmp.map_eq] at hmap
    exact hmap.symm.trans hsq0
  · have hmp := measurePreserving_eval (fun _ : Fin n × Fin p ↦ gaussianReal 0 1) (q, j)
    have he_eq : eOrliczPsiNorm 2 (fun ω : Fin n × Fin p → ℝ ↦ ω (q, j)) P =
        eOrliczPsiNorm 2 (id : ℝ → ℝ) (gaussianReal 0 1) := by
      rw [eOrliczPsiNorm_def, eOrliczPsiNorm_def]
      congr 1; funext c; congr 1; funext _
      have hm_psi : Measurable (fun x : ℝ ↦ ENNReal.ofReal (psiOrlicz 2 (|x| / (c : ℝ)))) := by
        simp_rw [psiOrlicz_def]; fun_prop
      have hl : (∫⁻ ω : Fin n × Fin p → ℝ,
          ENNReal.ofReal (psiOrlicz 2 (|ω (q, j)| / (c : ℝ))) ∂P) =
          ∫⁻ x : ℝ, ENNReal.ofReal (psiOrlicz 2 (|x| / (c : ℝ))) ∂(gaussianReal 0 1) := by
        simpa [Function.comp_def] using hmp.lintegral_comp hm_psi
      simp_rw [id_eq, hl]
    exact ⟨by rw [memOrliczPsi_iff, he_eq]; exact hmem0,
      by rw [psiOrliczNorm_def, he_eq, ← psiOrliczNorm_def]; exact hle2⟩

/-- Empirical noise Gram matrix $n^{-1} Y(\omega)^\top Y(\omega) \in \mathbb{R}^{p \times p}$. -/
def noiseSampleGram {n p : ℕ} {Ω : Type*} (Y : Fin n → Fin p → Ω → ℝ) (ω : Ω) :
    Matrix (Fin p) (Fin p) ℝ :=
  (n : ℝ)⁻¹ • ((Matrix.of fun q j ↦ Y q j ω)ᵀ * Matrix.of fun q j ↦ Y q j ω)

/-- Definitional expansion of `noiseSampleGram`. -/
lemma noiseSampleGram_def {n p : ℕ} {Ω : Type*} (Y : Fin n → Fin p → Ω → ℝ) (ω : Ω) :
    noiseSampleGram Y ω =
      (n : ℝ)⁻¹ • ((Matrix.of fun q j ↦ Y q j ω)ᵀ * Matrix.of fun q j ↦ Y q j ω) := rfl

/-- Entrywise evaluation of `noiseSampleGram`. -/
@[simp, grind =]
theorem noiseSampleGram_apply {n p : ℕ} {Ω : Type*} (Y : Fin n → Fin p → Ω → ℝ) (ω : Ω)
    (u v : Fin p) :
    noiseSampleGram Y ω u v = (n : ℝ)⁻¹ * ∑ q : Fin n, Y q u ω * Y q v ω := by
  simp [noiseSampleGram_def, Matrix.mul_apply]

/-- Symmetry of `noiseSampleGram`. -/
@[simp]
theorem noiseSampleGram_transpose {n p : ℕ} {Ω : Type*} (Y : Fin n → Fin p → Ω → ℝ) (ω : Ω) :
    (noiseSampleGram Y ω)ᵀ = noiseSampleGram Y ω := by
  ext u v; simp [Matrix.transpose_apply, noiseSampleGram_apply, mul_comm]

/-- Universal constant $384$ for the master sample-average bilinear concentration bound. -/
def bilinConcConst : ℝ := 384

/-- Definitional expansion of `bilinConcConst`. -/
lemma bilinConcConst_def : bilinConcConst = 384 := rfl

/-- Strict positivity of `bilinConcConst`. -/
theorem bilinConcConst_pos : 0 < bilinConcConst := by rw [bilinConcConst_def]; norm_num

private def blockBilinMat (n : ℕ) {p : ℕ} (a b : Fin p → ℝ) :
    Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ :=
  Matrix.of fun idx₁ idx₂ ↦ if idx₁.1 = idx₂.1 then (n : ℝ)⁻¹ * a idx₁.2 * b idx₂.2 else 0

private lemma blockBilinMat_sum_sq_le {n p : ℕ} (hn : 1 ≤ n) {a b : Fin p → ℝ} {α β : ℝ}
    (_hα : 0 ≤ α) (_hβ : 0 ≤ β) (ha : ∑ u : Fin p, (a u) ^ 2 ≤ α ^ 2)
    (hb : ∑ v : Fin p, (b v) ^ 2 ≤ β ^ 2) :
    ∑ idx₁ : Fin n × Fin p, ∑ idx₂ : Fin n × Fin p, (blockBilinMat n a b idx₁ idx₂) ^ 2 ≤
      α ^ 2 * β ^ 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have heq : (∑ idx₁ : Fin n × Fin p, ∑ idx₂ : Fin n × Fin p,
      (blockBilinMat n a b idx₁ idx₂) ^ 2) =
      (n : ℝ)⁻¹ * (∑ u : Fin p, (a u) ^ 2) * (∑ v : Fin p, (b v) ^ 2) := by
    simp_rw [Fintype.sum_prod_type]
    have hrow : ∀ q₁ : Fin n, ∀ u : Fin p,
        (∑ q₂ : Fin n, ∑ v : Fin p, (blockBilinMat n a b (q₁, u) (q₂, v)) ^ 2) =
          ((n : ℝ)⁻¹) ^ 2 * (a u) ^ 2 * ∑ v : Fin p, (b v) ^ 2 := fun q₁ u ↦ by
      rw [Finset.sum_eq_single q₁
        (fun q₂ _ hne ↦ Finset.sum_eq_zero fun v _ ↦ by simp [blockBilinMat, hne.symm])
        (fun h ↦ absurd (Finset.mem_univ q₁) h), Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by
        simp only [blockBilinMat, Matrix.of_apply, ↓reduceIte]; ring
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_u : (∑ u : Fin p, ((n : ℝ)⁻¹) ^ 2 * (a u) ^ 2 * ∑ v : Fin p, (b v) ^ 2) =
        ((n : ℝ)⁻¹) ^ 2 * (∑ u : Fin p, (a u) ^ 2) * ∑ v : Fin p, (b v) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hsum_u]; field_simp [hn_pos.ne']
  rw [heq, div_eq_inv_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul ha hb (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg α)) (by positivity)

private lemma blockBilinMat_l2OpNorm_le {n p : ℕ} (hn : 1 ≤ n) {a b : Fin p → ℝ} {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (ha : ∑ u : Fin p, (a u) ^ 2 ≤ α ^ 2)
    (hb : ∑ v : Fin p, (b v) ^ 2 ≤ β ^ 2) :
    ‖blockBilinMat n a b‖ ≤ α * β / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← Matrix.spectralNorm_eq_l2OpNorm, Matrix.spectralNorm_le_iff (by positivity)]
  intro x
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  have hcoord : ∀ u : Fin p, ((blockBilinMat n a b).toEuclideanLin x).ofLp (q, u) =
      (n : ℝ)⁻¹ * a u * ∑ v : Fin p, b v * x.ofLp (q, v) := fun u ↦ by
    change (blockBilinMat n a b *ᵥ x.ofLp) (q, u) = _
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single q
      (fun q' _ hne ↦ Finset.sum_eq_zero fun v _ ↦ by simp [blockBilinMat, hne.symm])
      (fun h ↦ absurd (Finset.mem_univ q) h), Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by
      simp only [blockBilinMat, Matrix.of_apply, ↓reduceIte]; ring
  simp_rw [hcoord]
  set Sx : ℝ := ∑ v : Fin p, (x.ofLp (q, v)) ^ 2
  have hSx : 0 ≤ Sx := Finset.sum_nonneg fun v _ ↦ sq_nonneg (x.ofLp (q, v))
  calc ∑ u : Fin p, ((n : ℝ)⁻¹ * a u * ∑ v : Fin p, b v * x.ofLp (q, v)) ^ 2
      = ((n : ℝ)⁻¹) ^ 2 * (∑ u : Fin p, (a u) ^ 2) *
          (∑ v : Fin p, b v * x.ofLp (q, v)) ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun u _ ↦ by ring
    _ ≤ ((n : ℝ)⁻¹) ^ 2 * α ^ 2 * ((∑ v : Fin p, (b v) ^ 2) * Sx) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ha (by positivity))
          (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b (fun v ↦ x.ofLp (q, v)))
          (sq_nonneg _) (by positivity)
    _ ≤ (α * β / (n : ℝ)) ^ 2 * Sx := by
        have h1 : (∑ v : Fin p, (b v) ^ 2) * Sx ≤ β ^ 2 * Sx :=
          mul_le_mul_of_nonneg_right hb hSx
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ((n : ℝ)⁻¹) ^ 2 * α ^ 2)
        refine h2.trans_eq ?_; field_simp [hn_pos.ne']

private lemma single_bilin_noiseSampleGram_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n p : ℕ} (hn : 1 ≤ n) {K : ℝ} {Y : Fin n → Fin p → Ω → ℝ}
    (hY : IsSubgaussianNoiseMatrix P K Y) {a b : Fin p → ℝ} {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (ha : ∑ u : Fin p, (a u) ^ 2 ≤ α ^ 2)
    (hb : ∑ v : Fin p, (b v) ^ 2 ≤ β ^ 2) {L : ℝ} (hL : 0 ≤ L) :
    P.real {ω | K ^ 2 * α * β * (256 * Real.sqrt (L / (n : ℝ)) + 64 * (L / (n : ℝ))) <
        |∑ u : Fin p, ∑ v : Fin p, a u * (noiseSampleGram Y ω - 1) u v * b v|} ≤
      2 * Real.exp (-L) := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  obtain ⟨hK, hindep, hmeas, hmean, hsq, horlicz⟩ := hY
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set Z : Fin n × Fin p → Ω → ℝ := fun idx ↦ Y idx.1 idx.2
  set K_sg : ℝ≥0 := Real.toNNReal (8 * K ^ 2)
  have hK_sg_coe : (K_sg : ℝ) = 8 * K ^ 2 := Real.coe_toNNReal _ (by positivity)
  have hZ_sg : ∀ idx, HasSubgaussianMGF (Z idx) K_sg P := fun idx ↦
    hasSubgaussianMGF_of_psiOrliczNorm_two_le (hmeas idx.1 idx.2).aestronglyMeasurable
      (horlicz idx.1 idx.2).1 (hmean idx.1 idx.2) hK (horlicz idx.1 idx.2).2
  let M : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ := blockBilinMat n a b
  have hmgf := hindep.hasTwoSidedSubGammaMGF_quadForm_sub_integral hZ_sg M
  set v' : ℝ≥0 := Real.toNNReal (32768 * K ^ 4 * α ^ 2 * β ^ 2 / (n : ℝ))
  set c' : ℝ≥0 := Real.toNNReal (64 * K ^ 2 * α * β / (n : ℝ))
  set S_M : ℝ := ∑ idx₁ : Fin n × Fin p, ∑ idx₂ : Fin n × Fin p, (M idx₁ idx₂) ^ 2
  have hS_M : 0 ≤ S_M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hv_le : 512 * K_sg ^ 2 * Real.toNNReal S_M ≤ v' := by
    change ((512 * K_sg ^ 2 * Real.toNNReal S_M : ℝ≥0) : ℝ) ≤ (v' : ℝ)
    rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_pow, hK_sg_coe,
      Real.coe_toNNReal S_M hS_M, Real.coe_toNNReal _ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (blockBilinMat_sum_sq_le hn hα hβ ha hb)
      (by positivity)).trans_eq (by ring)
  have hc_le : 8 * K_sg * ‖M‖₊ ≤ c' := by
    change ((8 * K_sg * ‖M‖₊ : ℝ≥0) : ℝ) ≤ (c' : ℝ)
    rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_ofNat, hK_sg_coe, coe_nnNorm,
      Real.coe_toNNReal _ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (blockBilinMat_l2OpNorm_le hn hα hβ ha hb)
      (by positivity)).trans_eq (by ring)
  have htail := (hmgf.mono hv_le hc_le).measureReal_abs_gt_quantile_le hL
  have hquant_eq : √(2 * (v' : ℝ) * L) + (c' : ℝ) * L =
      K ^ 2 * α * β * (256 * Real.sqrt (L / (n : ℝ)) + 64 * (L / (n : ℝ))) := by
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
    have hsq_term : 2 * (32768 * K ^ 4 * α ^ 2 * β ^ 2 / (n : ℝ)) * L =
        (256 * K ^ 2 * α * β * Real.sqrt (L / (n : ℝ))) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hn_pos.ne']; ring
    rw [hsq_term, Real.sqrt_sq (by positivity)]; ring
  have hquad_eq : ∀ ω, quadForm M Z ω - ∫ ω', quadForm M Z ω' ∂P =
      ∑ u : Fin p, ∑ v : Fin p, a u * (noiseSampleGram Y ω - 1) u v * b v := fun ω ↦ by
    have hint_exp : ∫ ω', quadForm M Z ω' ∂P = ∑ u : Fin p, a u * b u := by
      rw [integral_quadForm_eq_sum_diag M hindep (fun idx ↦ (hZ_sg idx).integrable)
        (fun idx ↦ ((hZ_sg idx).memLp 2).integrable_sq) (fun idx ↦ hmean idx.1 idx.2),
        Fintype.sum_prod_type]
      have hdiag : ∀ q : Fin n, ∑ u : Fin p, M (q, u) (q, u) * ∫ ω', (Z (q, u) ω') ^ 2 ∂P =
          (n : ℝ)⁻¹ * ∑ u : Fin p, a u * b u := fun q ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ ↦ by
          simp only [M, blockBilinMat, Matrix.of_apply, ↓reduceIte, Z, hsq q u, mul_one, mul_assoc]
      simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
    have hqf : quadForm M Z ω =
        ∑ u : Fin p, ∑ v : Fin p, a u * noiseSampleGram Y ω u v * b v := by
      rw [quadForm_def, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have h1 : ∀ q₁ : Fin n, ∀ u : Fin p,
          (∑ q₂ : Fin n, ∑ v : Fin p, M (q₁, u) (q₂, v) * Z (q₁, u) ω * Z (q₂, v) ω) =
            ∑ v : Fin p, (n : ℝ)⁻¹ * a u * b v * Y q₁ u ω * Y q₁ v ω := fun q₁ u ↦ by
        rw [Finset.sum_eq_single q₁
          (fun q₂ _ hne ↦ Finset.sum_eq_zero fun v _ ↦ by simp [M, blockBilinMat, hne.symm])
          (fun h ↦ absurd (Finset.mem_univ q₁) h)]
        exact Finset.sum_congr rfl fun v _ ↦ by simp [M, blockBilinMat, Z]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [noiseSampleGram_apply]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hqf, hint_exp]
    have h1_mat : (∑ u : Fin p, a u * b u) =
        ∑ u : Fin p, ∑ v : Fin p, a u * (1 : Matrix (Fin p) (Fin p) ℝ) u v * b v :=
      Finset.sum_congr rfl fun u _ ↦ by
        rw [Finset.sum_eq_single u (fun v _ hne ↦ by simp [Matrix.one_apply_ne' hne])
          (fun h ↦ absurd (Finset.mem_univ u) h)]; simp
    rw [h1_mat, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by simp only [Matrix.sub_apply]; ring
  simpa only [hquant_eq, hquad_eq] using htail

private lemma measureReal_biUnion_finset_le_aux {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ι) (E : ι → Set Ω) :
    P.real (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, P.real (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)

private lemma matrix_mul_noiseSampleGram_sub_one_mul_apply {n p : ℕ} {Ω r₁ r₂ : Type*}
    (A : Matrix r₁ (Fin p) ℝ) (Y : Fin n → Fin p → Ω → ℝ) (B : Matrix (Fin p) r₂ ℝ)
    (ω : Ω) (i : r₁) (j : r₂) :
    (A * (noiseSampleGram Y ω - 1) * B : Matrix r₁ r₂ ℝ) i j =
      ∑ u : Fin p, ∑ v : Fin p, A i u * (noiseSampleGram Y ω - 1) u v * B v j := by
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_mul _ _ _

private lemma measurable_noiseSampleGram_entry {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}
    {Y : Fin n → Fin p → Ω → ℝ} (hmeas : ∀ q j, Measurable (Y q j)) (u v : Fin p) :
    Measurable (fun ω ↦ noiseSampleGram Y ω u v) := by
  simp_rw [noiseSampleGram_apply]
  exact (Finset.measurable_sum Finset.univ fun q _ ↦ (hmeas q u).mul (hmeas q v)).const_mul _

/-- Measurability of the general sub-gamma uniform max-entry bilinear deviation event for
$A (\text{noiseSampleGram } Y - I_p) B$ at any threshold $L \in \mathbb{R}$. -/
theorem measurableSet_exists_bilin_noiseSampleGram_gt_general {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n p : ℕ} {K : ℝ} {Y : Fin n → Fin p → Ω → ℝ}
    (hY : IsSubgaussianNoiseMatrix P K Y) {r₁ r₂ : Type*} [Countable r₁] [Countable r₂]
    (A : Matrix r₁ (Fin p) ℝ) (B : Matrix (Fin p) r₂ ℝ) (α β L : ℝ) :
    MeasurableSet {ω | ∃ i j,
      K ^ 2 * α * β * (256 * Real.sqrt (L / (n : ℝ)) + 64 * (L / (n : ℝ))) <
        |(A * (noiseSampleGram Y ω - 1) * B : Matrix r₁ r₂ ℝ) i j|} := by
  have h_eq : {ω | ∃ i j,
      K ^ 2 * α * β * (256 * Real.sqrt (L / (n : ℝ)) + 64 * (L / (n : ℝ))) <
        |(A * (noiseSampleGram Y ω - 1) * B : Matrix r₁ r₂ ℝ) i j|} =
      ⋃ i : r₁, ⋃ j : r₂, {ω |
        K ^ 2 * α * β * (256 * Real.sqrt (L / (n : ℝ)) + 64 * (L / (n : ℝ))) <
          |(A * (noiseSampleGram Y ω - 1) * B : Matrix r₁ r₂ ℝ) i j|} := by
    ext ω; simp [Set.mem_iUnion]
  rw [h_eq]
  refine MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦ ?_
  have hm_entry : Measurable (fun ω ↦
      |(A * (noiseSampleGram Y ω - 1) * B : Matrix r₁ r₂ ℝ) i j|) := by
    simp_rw [matrix_mul_noiseSampleGram_sub_one_mul_apply]
    refine continuous_abs.measurable.comp (Finset.measurable_sum Finset.univ fun u _ ↦
      Finset.measurable_sum Finset.univ fun v _ ↦ ?_)
    simp only [Matrix.sub_apply]
    exact (((measurable_noiseSampleGram_entry hY.2.2.1 u v).sub measurable_const).const_mul
      (A i u)).mul_const (B v j)
  exact measurableSet_lt measurable_const hm_entry

/-- Measurability of the uniform max-entry bilinear deviation event for
$A (\text{noiseSampleGram } Y - I_p) B$. -/
theorem measurableSet_exists_bilin_noiseSampleGram_gt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n p : ℕ} {K : ℝ} {Y : Fin n → Fin p → Ω → ℝ}
    (hY : IsSubgaussianNoiseMatrix P K Y) {r₁ r₂ : Type*} [Countable r₁] [Countable r₂]
    (A : Matrix r₁ (Fin p) ℝ) (B : Matrix (Fin p) r₂ ℝ) (α β L : ℝ) :
    MeasurableSet {ω | ∃ i j, bilinConcConst * K ^ 2 * α * β * Real.sqrt (L / (n : ℝ)) <
      |(A * (noiseSampleGram Y ω - 1) * B : Matrix r₁ r₂ ℝ) i j|} := by
  have h_eq : {ω | ∃ i j, bilinConcConst * K ^ 2 * α * β * Real.sqrt (L / (n : ℝ)) <
      |(A * (noiseSampleGram Y ω - 1) * B : Matrix r₁ r₂ ℝ) i j|} =
      ⋃ i : r₁, ⋃ j : r₂, {ω | bilinConcConst * K ^ 2 * α * β * Real.sqrt (L / (n : ℝ)) <
        |(A * (noiseSampleGram Y ω - 1) * B : Matrix r₁ r₂ ℝ) i j|} := by
    ext ω; simp [Set.mem_iUnion]
  rw [h_eq]
  refine MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦ ?_
  have hm_entry : Measurable (fun ω ↦
      |(A * (noiseSampleGram Y ω - 1) * B : Matrix r₁ r₂ ℝ) i j|) := by
    simp_rw [matrix_mul_noiseSampleGram_sub_one_mul_apply]
    refine continuous_abs.measurable.comp (Finset.measurable_sum Finset.univ fun u _ ↦
      Finset.measurable_sum Finset.univ fun v _ ↦ ?_)
    simp only [Matrix.sub_apply]
    exact (((measurable_noiseSampleGram_entry hY.2.2.1 u v).sub measurable_const).const_mul
      (A i u)).mul_const (B v j)
  exact measurableSet_lt measurable_const hm_entry

/-- **General sub-gamma sample-average bilinear max-entry concentration bound** valid for every
$L \ge 0$ (including the sub-exponential tail regime $L > 4 n$): for $n \ge 1$,
`IsSubgaussianNoiseMatrix P K Y`, deterministic matrices $A \in \mathbb{R}^{r_1 \times p}$ with row
$\ell_2$ norms $\le \alpha$ and $B \in \mathbb{R}^{p \times r_2}$ with column $\ell_2$ norms
$\le \beta$, the maximum entry of $A (n^{-1} Y^\top Y - I_p) B$ exceeds
$K^2 \alpha \beta (256 \sqrt{L/n} + 64 (L/n))$ with probability at most
$2 |r_1| |r_2| \exp(-L)$. -/
theorem measureReal_exists_bilin_noiseSampleGram_gt_le_general {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {n p : ℕ} (hn : 1 ≤ n) {K : ℝ}
    {Y : Fin n → Fin p → Ω → ℝ} (hY : IsSubgaussianNoiseMatrix P K Y)
    {r₁ r₂ : Type*} [Fintype r₁] [Fintype r₂]
    (A : Matrix r₁ (Fin p) ℝ) (B : Matrix (Fin p) r₂ ℝ) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hA : ∀ i, ∑ u : Fin p, (A i u) ^ 2 ≤ α ^ 2)
    (hB : ∀ j, ∑ v : Fin p, (B v j) ^ 2 ≤ β ^ 2) {L : ℝ} (hL : 0 ≤ L) :
    P.real {ω | ∃ i j,
        K ^ 2 * α * β * (256 * Real.sqrt (L / (n : ℝ)) + 64 * (L / (n : ℝ))) <
          |(A * (noiseSampleGram Y ω - 1) * B : Matrix r₁ r₂ ℝ) i j|} ≤
      2 * (Fintype.card r₁ : ℝ) * (Fintype.card r₂ : ℝ) * Real.exp (-L) := by
  set thr : ℝ := K ^ 2 * α * β * (256 * Real.sqrt (L / (n : ℝ)) + 64 * (L / (n : ℝ)))
  set E : r₁ × r₂ → Set Ω :=
    fun q ↦ {ω | thr < |(A * (noiseSampleGram Y ω - 1) * B : Matrix r₁ r₂ ℝ) q.1 q.2|}
  have hunion : {ω | ∃ i j, thr < |(A * (noiseSampleGram Y ω - 1) * B : Matrix r₁ r₂ ℝ) i j|} =
      ⋃ idx ∈ (Finset.univ : Finset (r₁ × r₂)), E idx := by
    ext ω; simp [E]
  rw [hunion]
  calc P.real (⋃ idx ∈ (Finset.univ : Finset (r₁ × r₂)), E idx)
      ≤ ∑ idx ∈ (Finset.univ : Finset (r₁ × r₂)), P.real (E idx) :=
        measureReal_biUnion_finset_le_aux P Finset.univ E
    _ ≤ ∑ _idx ∈ (Finset.univ : Finset (r₁ × r₂)), 2 * Real.exp (-L) :=
        Finset.sum_le_sum fun idx _ ↦ by
          simpa only [E, thr, matrix_mul_noiseSampleGram_sub_one_mul_apply] using
            single_bilin_noiseSampleGram_tail hn hY hα hβ (hA idx.1) (hB idx.2) hL
    _ = 2 * (Fintype.card r₁ : ℝ) * (Fintype.card r₂ : ℝ) * Real.exp (-L) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
        ring

/-- **Master sample-average bilinear max-entry concentration bound**: for $n \ge 1$,
`IsSubgaussianNoiseMatrix P K Y`, deterministic matrices $A \in \mathbb{R}^{r_1 \times p}$ with row
$\ell_2$ norms $\le \alpha$ and $B \in \mathbb{R}^{p \times r_2}$ with column $\ell_2$ norms
$\le \beta$, and $0 \le L \le 4 n$, the maximum entry of $A (n^{-1} Y^\top Y - I_p) B$ exceeds
`bilinConcConst * K ^ 2 * α * β * √(L / n)` with probability at most
$2 |r_1| |r_2| \exp(-L)$. -/
theorem measureReal_exists_bilin_noiseSampleGram_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n p : ℕ} (hn : 1 ≤ n) {K : ℝ} {Y : Fin n → Fin p → Ω → ℝ}
    (hY : IsSubgaussianNoiseMatrix P K Y) {r₁ r₂ : Type*} [Fintype r₁] [Fintype r₂]
    (A : Matrix r₁ (Fin p) ℝ) (B : Matrix (Fin p) r₂ ℝ) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hA : ∀ i, ∑ u : Fin p, (A i u) ^ 2 ≤ α ^ 2)
    (hB : ∀ j, ∑ v : Fin p, (B v j) ^ 2 ≤ β ^ 2) {L : ℝ} (hL0 : 0 ≤ L) (hLn : L ≤ 4 * (n : ℝ)) :
    P.real {ω | ∃ i j, bilinConcConst * K ^ 2 * α * β * Real.sqrt (L / (n : ℝ)) <
        |(A * (noiseSampleGram Y ω - 1) * B : Matrix r₁ r₂ ℝ) i j|} ≤
      2 * (Fintype.card r₁ : ℝ) * (Fintype.card r₂ : ℝ) * Real.exp (-L) := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr_le4 : L / (n : ℝ) ≤ 4 := (div_le_iff₀ hn_pos).mpr hLn
  have hr_le_2sqrt : L / (n : ℝ) ≤ 2 * Real.sqrt (L / (n : ℝ)) := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith [div_nonneg hL0 hn_pos.le]
  have hthr : K ^ 2 * α * β * (256 * Real.sqrt (L / (n : ℝ)) + 64 * (L / (n : ℝ))) ≤
      bilinConcConst * K ^ 2 * α * β * Real.sqrt (L / (n : ℝ)) := by
    rw [bilinConcConst_def]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg K) hα) hβ]
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans
    (measureReal_exists_bilin_noiseSampleGram_gt_le_general hn hY A B hα hβ hA hB hL0)
  obtain ⟨i, j, hij⟩ := Set.mem_ofPred_eq.mp hω
  exact Set.mem_ofPred_eq.mpr ⟨i, j, hthr.trans_lt hij⟩

/-- Combined measurability and high-probability max-entry bound for
$A (\text{noiseSampleGram } Y - I_p) B$ over finite index types $r_1, r_2$ when
$0 \le L \le 4 n$. -/
theorem bilin_noiseSampleGram_concentration {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n p : ℕ} (hn : 1 ≤ n) {K : ℝ} {Y : Fin n → Fin p → Ω → ℝ}
    (hY : IsSubgaussianNoiseMatrix P K Y) {r₁ r₂ : Type*} [Fintype r₁] [Fintype r₂]
    (A : Matrix r₁ (Fin p) ℝ) (B : Matrix (Fin p) r₂ ℝ) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hA : ∀ i, ∑ u : Fin p, (A i u) ^ 2 ≤ α ^ 2)
    (hB : ∀ j, ∑ v : Fin p, (B v j) ^ 2 ≤ β ^ 2) {L : ℝ} (hL0 : 0 ≤ L) (hLn : L ≤ 4 * (n : ℝ)) :
    MeasurableSet {ω | ∃ i j, bilinConcConst * K ^ 2 * α * β * Real.sqrt (L / (n : ℝ)) <
        |(A * (noiseSampleGram Y ω - 1) * B : Matrix r₁ r₂ ℝ) i j|} ∧
      P.real {ω | ∃ i j, bilinConcConst * K ^ 2 * α * β * Real.sqrt (L / (n : ℝ)) <
          |(A * (noiseSampleGram Y ω - 1) * B : Matrix r₁ r₂ ℝ) i j|} ≤
        2 * (Fintype.card r₁ : ℝ) * (Fintype.card r₂ : ℝ) * Real.exp (-L) :=
  ⟨measurableSet_exists_bilin_noiseSampleGram_gt hY A B α β L,
    measureReal_exists_bilin_noiseSampleGram_gt_le hn hY A B hα hβ hA hB hL0 hLn⟩

/-- Closed-form prefactor $2688 K^2$ for finite-sample principal submatrix spectral
concentration. -/
def specConcConst (K : ℝ) : ℝ := 2688 * K ^ 2

/-- Definitional expansion of `specConcConst`. -/
lemma specConcConst_def (K : ℝ) : specConcConst K = 2688 * K ^ 2 := rfl

/-- Strict positivity of `specConcConst K` whenever $K > 0$. -/
theorem specConcConst_pos {K : ℝ} (hK : 0 < K) : 0 < specConcConst K := by
  rw [specConcConst_def]; positivity

private lemma toEuclideanLin_coord_aux {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (i : m) :
    (A.toEuclideanLin x).ofLp i = (A *ᵥ x.ofLp) i := rfl

private lemma spectralNorm_submatrix_equiv_le {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (f : a ≃ b) (A : Matrix b b ℝ) :
    Matrix.spectralNorm (A.submatrix f f) ≤ Matrix.spectralNorm A := by
  rw [Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg A)]
  intro x
  let y : EuclideanSpace ℝ b := WithLp.toLp 2 (fun j ↦ x.ofLp (f.symm j))
  have hy_norm : ‖y‖ = ‖x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact f.symm.sum_comp (fun i ↦ ‖x.ofLp i‖ ^ 2)
  have hAy : ‖(A.submatrix f f).toEuclideanLin x‖ = ‖A.toEuclideanLin y‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← f.sum_comp (fun j ↦ ‖(A.toEuclideanLin y).ofLp j‖ ^ 2)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [toEuclideanLin_coord_aux, toEuclideanLin_coord_aux]
    refine congrArg (fun z : ℝ ↦ ‖z‖ ^ 2) ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, y]
    have hk : ∀ k : a, A (f i) (f k) * x.ofLp k = A (f i) (f k) * x.ofLp (f.symm (f k)) :=
      fun k ↦ congrArg (fun u ↦ A (f i) (f k) * x.ofLp u) (f.symm_apply_apply k).symm
    exact (Finset.sum_congr rfl fun k _ ↦ hk k).trans
      (f.sum_comp (fun j ↦ A (f i) j * x.ofLp (f.symm j)))
  rw [hAy, ← hy_norm]
  exact Matrix.norm_toEuclideanLin_le_spectralNorm A y

private lemma spectralNorm_submatrix_equiv {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] (e : m₁ ≃ m₂) (M : Matrix m₂ m₂ ℝ) :
    Matrix.spectralNorm (M.submatrix e e) = Matrix.spectralNorm M := by
  refine le_antisymm (spectralNorm_submatrix_equiv_le e M) ?_
  have hsymm : (M.submatrix e e).submatrix e.symm e.symm = M := by ext i j; simp
  have h2 := spectralNorm_submatrix_equiv_le e.symm (M.submatrix e e)
  rwa [hsymm] at h2

private lemma cfc_sqrt_props {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    CFC.sqrt S * CFC.sqrt S = S ∧
      (CFC.sqrt S)ᵀ = CFC.sqrt S ∧
      Matrix.spectralNorm (CFC.sqrt S) ^ 2 = Matrix.spectralNorm S := by
  have hmul : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  have htr : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
  exact ⟨hmul, htr, by rw [← Matrix.spectralNorm_transpose_mul_self (CFC.sqrt S), htr, hmul]⟩

private lemma eighty_one_le_exp_five : (81 : ℝ) ≤ Real.exp 5 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5) 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h; linarith

/-- Measurability of the principal submatrix spectral-norm deviation event for
$\hat{\Sigma} = S^{1/2} (n^{-1} Y^\top Y) S^{1/2}$. -/
theorem measurableSet_principal_submatrix_spectralNorm_gt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n p : ℕ} {K : ℝ} {Y : Fin n → Fin p → Ω → ℝ}
    (hY : IsSubgaussianNoiseMatrix P K Y) (S : Matrix (Fin p) (Fin p) ℝ) (J : Finset (Fin p)) :
    let hatSigma : Ω → Matrix (Fin p) (Fin p) ℝ :=
      fun ω ↦ CFC.sqrt S * noiseSampleGram Y ω * CFC.sqrt S
    MeasurableSet {ω |
      specConcConst K * Matrix.spectralNorm S *
          (Real.sqrt ((J.card : ℝ) / (n : ℝ)) + Real.sqrt (Real.log (p : ℝ) / (n : ℝ))) <
        Matrix.spectralNorm
          ((hatSigma ω - S).submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p))} := by
  intro hatSigma
  have hm_gram : Measurable (noiseSampleGram Y) :=
    Matrix.measurable_iff.mpr fun u v ↦ measurable_noiseSampleGram_entry hY.2.2.1 u v
  have hm_sub : Measurable (fun ω ↦
      (hatSigma ω - S).submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p)) := by
    refine Matrix.measurable_iff.mpr fun i j ↦ ?_
    simp only [hatSigma, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.mul_apply]
    refine (Finset.measurable_sum Finset.univ fun l _ ↦ ?_).sub measurable_const
    exact (Finset.measurable_sum Finset.univ fun u _ ↦
      measurable_const.mul (hm_gram.eval_matrix)).mul_const _
  have hcont_spec : Continuous (Matrix.spectralNorm : Matrix J J ℝ → ℝ) := by
    let φ : Matrix J J ℝ →ₗ[ℝ] (EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ J) :=
      LinearMap.toContinuousLinearMap.comp
        (Matrix.toEuclideanLin (𝕜 := ℝ) (m := J) (n := J)).toLinearMap
    exact continuous_norm.comp φ.continuous_of_finiteDimensional
  exact measurableSet_lt measurable_const (hcont_spec.measurable.comp hm_sub)

/-- **Finite-sample principal submatrix spectral concentration**: under
`IsSubgaussianNoiseMatrix P K Y`, for any positive semidefinite
$S \in \mathbb{R}^{p \times p}$ and support $J \subseteq \{1, \dots, p\}$ with $1 \le n$,
$2 \le p$, $|J| \le n$, and $4 \log p \le n$, the empirical covariance submatrix
$\hat{\Sigma}_{J, J}$ concentrates around $S_{J, J}$ in spectral norm at rate
`specConcConst K * Matrix.spectralNorm S * (√(|J| / n) + √(log p / n))` with failure probability
at most $2 p^{-4}$. -/
theorem measureReal_principal_submatrix_spectralNorm_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n p : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p) {K : ℝ} {Y : Fin n → Fin p → Ω → ℝ}
    (hY : IsSubgaussianNoiseMatrix P K Y) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    {J : Finset (Fin p)} (hJn : J.card ≤ n) (hlogn : 4 * Real.log (p : ℝ) ≤ (n : ℝ)) :
    let hatSigma : Ω → Matrix (Fin p) (Fin p) ℝ :=
      fun ω ↦ CFC.sqrt S * noiseSampleGram Y ω * CFC.sqrt S
    P.real {ω |
      specConcConst K * Matrix.spectralNorm S *
          (Real.sqrt ((J.card : ℝ) / (n : ℝ)) + Real.sqrt (Real.log (p : ℝ) / (n : ℝ))) <
        Matrix.spectralNorm
          ((hatSigma ω - S).submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p))} ≤
      2 * ((p : ℝ) ^ 4)⁻¹ := by
  intro hatSigma
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  set d : ℕ := J.card
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hp)
  have hlog_pos : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast lt_of_lt_of_le one_lt_two hp)
  rcases Nat.eq_zero_or_pos d with hd0 | _hd_pos
  · have hemp : {ω | specConcConst K * Matrix.spectralNorm S *
        (Real.sqrt ((J.card : ℝ) / (n : ℝ)) + Real.sqrt (Real.log (p : ℝ) / (n : ℝ))) <
        Matrix.spectralNorm
          ((hatSigma ω - S).submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p))} =
        ∅ := by
      have hJ_emp : IsEmpty J := by
        rw [← Fintype.card_eq_zero_iff, Fintype.card_coe]; exact hd0
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hmat0 : (hatSigma ω - S).submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p) =
          0 := Subsingleton.elim _ _
      rw [hmat0, Matrix.spectralNorm_zero]
      have hK_pos := specConcConst_pos hY.1
      have hS_nn := Matrix.spectralNorm_nonneg S
      positivity
    rw [hemp, measureReal_empty]; positivity
  obtain ⟨hsqrt_mul, hsqrt_tr, hsqrt_spec⟩ := cfc_sqrt_props hS
  let e : Fin d ≃ J := J.equivFin.symm
  let ι : Fin d → Fin p := fun k ↦ (e k).1
  have hι_inj : Function.Injective ι := Subtype.coe_injective.comp e.injective
  obtain ⟨N, hN_sph, hN_cov, hN_card⟩ :=
    exists_finset_isCover_sphere_euclideanSpace d (η := (1 / 4 : ℝ≥0)) (by norm_num)
  have hN_ball : (N : Set (EuclideanSpace ℝ (Fin d))) ⊆ closedBall 0 1 :=
    hN_sph.trans sphere_subset_closedBall
  let PJ : Matrix (Fin d) (Fin p) ℝ := Matrix.of fun k j ↦ if ι k = j then 1 else 0
  let Umat : Matrix N (Fin d) ℝ := Matrix.of fun u k ↦ u.1.ofLp k
  let A : Matrix N (Fin p) ℝ := Umat * PJ * CFC.sqrt S
  let α : ℝ := Real.sqrt (Matrix.spectralNorm S)
  have hα_nn : 0 ≤ α := Real.sqrt_nonneg _
  have hα_sq : α ^ 2 = Matrix.spectralNorm S := Real.sq_sqrt (Matrix.spectralNorm_nonneg S)
  have hA_rows : ∀ u : N, ∑ j : Fin p, (A u j) ^ 2 ≤ α ^ 2 := fun u ↦ by
    let w : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (fun j ↦ (Umat * PJ : Matrix N (Fin p) ℝ) u j)
    have hw_sq : ‖w‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [w, Real.norm_eq_abs, sq_abs, Umat, PJ, Matrix.mul_apply, Matrix.of_apply, mul_ite,
        mul_one, mul_zero]
      have hsum_j : ∀ j : Fin p, (∑ k : Fin d, if ι k = j then u.1.ofLp k else 0) ^ 2 =
          ∑ k : Fin d, if ι k = j then (u.1.ofLp k) ^ 2 else 0 := fun j ↦ by
        by_cases hj : ∃ k : Fin d, ι k = j
        · obtain ⟨k₀, rfl⟩ := hj
          rw [Finset.sum_eq_single k₀ (fun k _ hne ↦ by simp [hι_inj.ne hne])
            (fun h ↦ absurd (Finset.mem_univ k₀) h),
            Finset.sum_eq_single k₀ (fun k _ hne ↦ by simp [hι_inj.ne hne])
            (fun h ↦ absurd (Finset.mem_univ k₀) h)]; simp
        · push Not at hj; simp [hj]
      simp_rw [hsum_j]; rw [Finset.sum_comm]
      have hk_sum : (∑ k : Fin d, ∑ j : Fin p, if ι k = j then (u.1.ofLp k) ^ 2 else 0) =
          ∑ k : Fin d, (u.1.ofLp k) ^ 2 := Finset.sum_congr rfl fun _ _ ↦ by simp
      rw [hk_sum]
      have hu_norm : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp (hN_sph u.2)
      simpa only [Real.norm_eq_abs, sq_abs, hu_norm, one_pow] using
        (EuclideanSpace.norm_sq_eq u.1).symm
    have hrow_eq : ∀ j : Fin p, A u j = ((CFC.sqrt S).toEuclideanLin w).ofLp j := fun j ↦ by
      change ((Umat * PJ : Matrix N (Fin p) ℝ) * CFC.sqrt S : Matrix N (Fin p) ℝ) u j =
        ((CFC.sqrt S) *ᵥ w.ofLp) j
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, w]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hsym : CFC.sqrt S l j = CFC.sqrt S j l := by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsqrt_tr j) l
      rw [hsym, mul_comm]
    simp_rw [hrow_eq]
    have hnorm_eq : (∑ j : Fin p, (((CFC.sqrt S).toEuclideanLin w).ofLp j) ^ 2) =
        ‖(CFC.sqrt S).toEuclideanLin w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
    rw [hnorm_eq, hα_sq, ← hsqrt_spec]
    have hle_op := Matrix.norm_toEuclideanLin_le_spectralNorm (CFC.sqrt S) w
    have hw1 : ‖w‖ = 1 := (sq_eq_sq₀ (norm_nonneg w) zero_le_one).mp (by rw [hw_sq, one_pow])
    rw [hw1, mul_one] at hle_op
    exact pow_le_pow_left₀ (norm_nonneg _) hle_op 2
  have hAt_cols : ∀ v : N, ∑ j : Fin p, (Aᵀ j v) ^ 2 ≤ α ^ 2 := fun v ↦ by
    simpa [Matrix.transpose_apply] using hA_rows v
  set L : ℝ := 5 * (d : ℝ) + 4 * Real.log (p : ℝ)
  have hL0 : 0 ≤ L := by positivity
  have hLn_le : L / (n : ℝ) ≤ 6 := by
    have hd_le : (d : ℝ) ≤ n := by exact_mod_cast hJn
    rw [div_le_iff₀ hn_pos]; dsimp only [L]; linarith
  have hLn_sqrt : L / (n : ℝ) ≤ 3 * Real.sqrt (L / (n : ℝ)) := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith [div_nonneg hL0 hn_pos.le]
  have hsqrt_L : Real.sqrt (L / (n : ℝ)) ≤
      3 * (Real.sqrt ((d : ℝ) / (n : ℝ)) + Real.sqrt (Real.log (p : ℝ) / (n : ℝ))) := by
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
    rw [Real.sq_sqrt (by positivity), mul_pow, add_sq, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity),
      show L / (n : ℝ) = 5 * ((d : ℝ) / (n : ℝ)) + 4 * (Real.log (p : ℝ) / (n : ℝ)) by
        dsimp only [L]; ring]
    nlinarith [div_nonneg (Nat.cast_nonneg d) hn_pos.le, div_nonneg hlog_pos.le hn_pos.le,
      mul_nonneg (Real.sqrt_nonneg ((d : ℝ) / (n : ℝ)))
        (Real.sqrt_nonneg (Real.log (p : ℝ) / (n : ℝ)))]
  set M_quant : ℝ := K ^ 2 * α * α * (256 * Real.sqrt (L / (n : ℝ)) + 64 * (L / (n : ℝ)))
  have hM_nn : 0 ≤ M_quant := by dsimp only [M_quant]; positivity
  have h2M_le : 2 * M_quant ≤ specConcConst K * Matrix.spectralNorm S *
      (Real.sqrt ((d : ℝ) / (n : ℝ)) + Real.sqrt (Real.log (p : ℝ) / (n : ℝ))) := by
    have hαα : K ^ 2 * α * α = K ^ 2 * Matrix.spectralNorm S := by rw [mul_assoc, ← sq, hα_sq]
    rw [show M_quant = (K ^ 2 * Matrix.spectralNorm S) *
        (256 * Real.sqrt (L / (n : ℝ)) + 64 * (L / (n : ℝ))) by
          dsimp only [M_quant]; rw [← hαα], specConcConst_def]
    have hKS_nn : 0 ≤ K ^ 2 * Matrix.spectralNorm S :=
      mul_nonneg (sq_nonneg K) (Matrix.spectralNorm_nonneg S)
    have hlin : 2 * (256 * Real.sqrt (L / (n : ℝ)) + 64 * (L / (n : ℝ))) ≤
        2688 * (Real.sqrt ((d : ℝ) / (n : ℝ)) + Real.sqrt (Real.log (p : ℝ) / (n : ℝ))) := by
      linarith
    nlinarith
  have hbilin_id : ∀ (ω : Ω) (u v : N),
      dotProduct u.1.ofLp (((hatSigma ω - S).submatrix ι ι) *ᵥ v.1.ofLp) =
        (A * (noiseSampleGram Y ω - 1) * Aᵀ : Matrix N N ℝ) u v := fun ω u v ↦ by
    have hdiff : hatSigma ω - S = CFC.sqrt S * (noiseSampleGram Y ω - 1) * CFC.sqrt S := by
      dsimp only [hatSigma]; rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hsqrt_mul]
    have hsub_eq : (hatSigma ω - S).submatrix ι ι = PJ * (hatSigma ω - S) * PJᵀ := by
      ext k₁ k₂
      simp only [Matrix.submatrix_apply, PJ, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, mul_ite, mul_one, mul_zero]
    have hquad_mat : dotProduct u.1.ofLp (((hatSigma ω - S).submatrix ι ι) *ᵥ v.1.ofLp) =
        (Umat * ((hatSigma ω - S).submatrix ι ι) * Umatᵀ : Matrix N N ℝ) u v := by
      simp only [dotProduct, Matrix.mulVec, Umat, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k₁ _ ↦ by ring
    have hA_tr : Aᵀ = CFC.sqrt S * PJᵀ * Umatᵀ := by
      dsimp only [A]; rw [Matrix.transpose_mul, Matrix.transpose_mul, hsqrt_tr, Matrix.mul_assoc]
    have hmat_eq : (Umat * ((hatSigma ω - S).submatrix ι ι) * Umatᵀ : Matrix N N ℝ) =
        (A * (noiseSampleGram Y ω - 1) * Aᵀ : Matrix N N ℝ) := by
      rw [hsub_eq, hdiff, hA_tr]; dsimp only [A]; simp only [Matrix.mul_assoc]
    rw [hquad_mat, hmat_eq]
  have hsub_event : {ω | specConcConst K * Matrix.spectralNorm S *
      (Real.sqrt ((J.card : ℝ) / (n : ℝ)) + Real.sqrt (Real.log (p : ℝ) / (n : ℝ))) <
      Matrix.spectralNorm
        ((hatSigma ω - S).submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p))} ⊆
      {ω | ∃ u v : N, M_quant < |(A * (noiseSampleGram Y ω - 1) * Aᵀ : Matrix N N ℝ) u v|} :=
    fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hspec_eq : Matrix.spectralNorm ((hatSigma ω - S).submatrix ι ι) =
          Matrix.spectralNorm
            ((hatSigma ω - S).submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p)) :=
        spectralNorm_submatrix_equiv e
          ((hatSigma ω - S).submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p))
      have hlt_spec : 2 * M_quant < Matrix.spectralNorm ((hatSigma ω - S).submatrix ι ι) :=
        h2M_le.trans_lt (hspec_eq.symm ▸ hω)
      by_contra hnot; push Not at hnot
      have hle_net := spectralNorm_le_of_isCover_sphere ((hatSigma ω - S).submatrix ι ι)
        (by norm_num : (1 / 4 : ℝ≥0) < 1 / 2) hM_nn hN_ball hN_cov hN_cov
        fun u hu v hv ↦ by rw [hbilin_id ω ⟨u, hu⟩ ⟨v, hv⟩]; exact hnot ⟨u, hu⟩ ⟨v, hv⟩
      have hinv2 : (1 - 2 * ((1 / 4 : ℝ≥0) : ℝ))⁻¹ = 2 := by norm_num
      rw [hinv2] at hle_net; linarith
  refine (measureReal_mono hsub_event (measure_ne_top P _)).trans
    ((measureReal_exists_bilin_noiseSampleGram_gt_le_general hn hY A Aᵀ hα_nn hα_nn hA_rows
      hAt_cols hL0).trans ?_)
  have hcard_N : (Fintype.card N : ℝ) ≤ 9 ^ d := by
    rw [Fintype.card_coe]; exact hN_card.trans_eq (by norm_num)
  have hcard_sq : (Fintype.card N : ℝ) * (Fintype.card N : ℝ) ≤ Real.exp (5 * (d : ℝ)) := calc
    (Fintype.card N : ℝ) * (Fintype.card N : ℝ)
        ≤ (9 : ℝ) ^ d * (9 : ℝ) ^ d :=
          mul_le_mul hcard_N hcard_N (Nat.cast_nonneg _) (by positivity)
    _ = (81 : ℝ) ^ d := by rw [← mul_pow]; norm_num
    _ ≤ (Real.exp 5) ^ d := pow_le_pow_left₀ (by norm_num) eighty_one_le_exp_five d
    _ = Real.exp (5 * (d : ℝ)) := by rw [← Real.exp_nat_mul, mul_comm]
  calc 2 * (Fintype.card N : ℝ) * (Fintype.card N : ℝ) * Real.exp (-L)
      = 2 * ((Fintype.card N : ℝ) * (Fintype.card N : ℝ)) * Real.exp (-L) := by ring
    _ ≤ 2 * Real.exp (5 * (d : ℝ)) * Real.exp (-L) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard_sq zero_le_two)
          (Real.exp_nonneg _)
    _ = 2 * Real.exp (-(4 * Real.log (p : ℝ))) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [L]; ring
    _ = 2 * ((p : ℝ) ^ 4)⁻¹ := by
        rw [Real.exp_neg, show (4 : ℝ) * Real.log (p : ℝ) = ((4 : ℕ) : ℝ) * Real.log (p : ℝ) by
          norm_num, Real.exp_nat_mul, Real.exp_log hp_pos]

/-- Combined measurability and high-probability spectral-norm bound for principal submatrices of
the empirical covariance $\hat{\Sigma} = S^{1/2} (n^{-1} Y^\top Y) S^{1/2}$. -/
theorem principal_submatrix_spectral_concentration {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n p : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p) {K : ℝ} {Y : Fin n → Fin p → Ω → ℝ}
    (hY : IsSubgaussianNoiseMatrix P K Y) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    {J : Finset (Fin p)} (hJn : J.card ≤ n) (hlogn : 4 * Real.log (p : ℝ) ≤ (n : ℝ)) :
    let hatSigma : Ω → Matrix (Fin p) (Fin p) ℝ :=
      fun ω ↦ CFC.sqrt S * noiseSampleGram Y ω * CFC.sqrt S
    MeasurableSet {ω |
      specConcConst K * Matrix.spectralNorm S *
          (Real.sqrt ((J.card : ℝ) / (n : ℝ)) + Real.sqrt (Real.log (p : ℝ) / (n : ℝ))) <
        Matrix.spectralNorm
          ((hatSigma ω - S).submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p))} ∧
    P.real {ω |
      specConcConst K * Matrix.spectralNorm S *
          (Real.sqrt ((J.card : ℝ) / (n : ℝ)) + Real.sqrt (Real.log (p : ℝ) / (n : ℝ))) <
        Matrix.spectralNorm
          ((hatSigma ω - S).submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p))} ≤
      2 * ((p : ℝ) ^ 4)⁻¹ :=
  ⟨measurableSet_principal_submatrix_spectralNorm_gt hY S J,
    measureReal_principal_submatrix_spectralNorm_gt_le hn hp hY hS hJn hlogn⟩

end SubgaussianNoiseAndPrincipalSubmatrix

end Papers.arxiv_2202_04061

end
