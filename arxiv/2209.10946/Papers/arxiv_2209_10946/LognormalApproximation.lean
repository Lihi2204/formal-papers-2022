module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Haichuan Ding, Shaodan Ma,
   Kam-Weng Tam, Su Pan, "Inverse Moment Matching Based Analysis of Cooperative HARQ-IR over
   Time-Correlated Nakagami Fading Channels", arXiv:2209.10946 (v2),
   https://arxiv.org/abs/2209.10946. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10946.ChannelModel
public import Papers.arxiv_2209_10946.InverseMomentMatching
public import PaperLib.Analysis.SpecialFunctions.MeijerG.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.LogNormal.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Algebra.Monoid
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Lognormal Base Approximation, Log-Shifted-SNR Moments, and Truncated CDF

Formalizes the lognormal base density and inverse moments, Meijer-$G$ mean and bivariate
Lauricella $\Psi_2^{(2)}$ variance quadrature of $\ln(Y_K^D)$, closed-form lognormal Hankel
orthonormal coefficients, the truncated inverse-moment matching PDF $\tilde f_N$ and CDF
$\tilde F_N$, and additive log-moment decomposition for cooperative HARQ-IR (`arXiv:2209.10946v2`),
under standard Lean axioms.

## Source correspondence (`TVT_round2.tex`, `arXiv:2209.10946v2`)

* §III-A Eq. (31) (`\label{eqn_lognormal_den}`), Eq. (34) (`\label{eqn_mom}`):
  `logNormalBasePDF_eq`, `logNormalInvMoment_eq_integral`.
* §III-A Eq. (32) (`\label{eqn_miu}`), App. F Eqs. (91)–(93) (`\label{eqn_mean_def}`–
  `\label{eqn_inte_f_text_1}`): `logShiftedSNRMean`, `integrable_log_shiftedSNRProd`,
  `memLp_log_shiftedSNRProd_two`, `logShiftedSNRMean_eq_sum_meijerG`.
* §III-A Eq. (33) (`\label{eqn_sigma}`), App. F Eqs. (94)–(98) (`\label{eqn_def_sig}`–
  `\label{eqn_exp_log_log_fur}`): `logShiftedSNRVar`, `logShiftedSNRVar_eq_sum_var_add_two_cov`,
  `integral_sq_log_one_add_gammaMeasure`, `integral_log_one_add_mul_bealieuGammaMeasure`,
  `bivariateLogQuadApprox`, `bivariateLogQuadApprox_eq_integral`,
  `bivariateLogQuadApprox_eq_humbertPsi2`, `logShiftedSNRVar_pos`.
* §III-A Eq. (35) (`\label{eqn_orth_coeff}`), App. G Eqs. (99)–(108):
  `logNormalHankelDet_eq`, `logNormalHankelSchur_eq`, `logNormalOrthoCoeff_eq`.
* §III-A Eqs. (36)–(42) (`\label{eqn_f_N_Y}`–`\label{eqn_cdf_I_K_k}`):
  `logNormalApproxPDF`, `logNormalApproxWeight`, `logNormalApproxCDF`,
  `logNormalApproxPDF_eq_double_sum`, `integral_logNormalApproxPDF_Ioc_eq_cdf`,
  `sum_logNormalApproxWeight_eq_one`, `tendsto_logNormalApproxCDF_atTop`,
  `logNormalApproxCDF_zero`, `logNormalApproxCDF_two_rpow`, `mean_log_coopShiftedSNRProd_eq_add`,
  `var_log_coopShiftedSNRProd_eq_add`, `coopLogNormalApproxCDF_eq`.

## Formalization notes

* App. F Eq. (95) (`\label{eqn_exp_log_xl}`, line 1045) & §III-A Eq. (33) (`\label{eqn_sigma}`,
  line 394): omit the spurious $\exp(m/\Omega'_{SD,l})$ factor in
  `integral_sq_log_one_add_gammaMeasure`.
* App. F Eq. (98) (`\label{eqn_exp_log_log_fur}`, line 1069) & §III-A Eq. (33) (line 396):
  repaired prefactor $\Gamma^2(m)$ (from $\Gamma(m)/\Gamma^3(m)$) in `bivariateLogQuadApprox`.
-/

public section
noncomputable section
namespace Papers.arxiv_2209_10946

open Filter Function MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators Matrix Topology

/-! ### Private Helpers -/

private def finFilterLt (M K : ℕ) : Finset (Fin M) :=
  Finset.univ.filter fun l : Fin M ↦ (l : ℕ) < K

private def finFilterIco (M r K : ℕ) : Finset (Fin M) :=
  Finset.univ.filter fun l : Fin M ↦ r ≤ (l : ℕ) ∧ (l : ℕ) < K

private lemma one_sub_sq_pos {lam : ℝ} (h : |lam| < 1) : 0 < 1 - lam ^ 2 := by
  nlinarith [sq_abs lam, abs_nonneg lam]

private lemma filter_Ico_eq_map_shiftEmb {M K r : ℕ} (hrK : r ≤ K) (hKM : K ≤ M) :
    finFilterIco M r K = Finset.univ.map (shiftEmb hrK hKM) := by
  ext l; simp only [finFilterIco, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨l.1 - r, by omega⟩, Fin.ext (by simp; omega)⟩,
    fun ⟨i, hi⟩ ↦ by subst hi; simp; omega⟩

private lemma integral_eq_setIntegral_Ioi_of_neg_zero {f : ℝ → ℝ} (hn : ∀ x < 0, f x = 0) :
    ∫ x : ℝ, f x = ∫ x in Set.Ioi (0 : ℝ), f x := by
  rw [← setIntegral_univ, ← integral_indicator MeasurableSet.univ,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ((volume : Measure ℝ).ae_ne 0 |>.mono fun x hx0 ↦ ?_)
  rcases lt_or_gt_of_ne hx0 with hx | hx
  · simp [Set.indicator_of_notMem (Set.notMem_Ioi.mpr hx.le), hn x hx]
  · simp [Set.indicator_of_mem (Set.mem_Ioi.mpr hx)]

private lemma ae_pos_prod_bealieuGamma {M : ℕ} (m : ℝ) (Ω₁ lam₁ Ω₂ lam₂ : Fin M → ℝ) :
    ∀ᵐ p ∂((bealieuGammaMeasure m Ω₁ lam₁).prod (bealieuGammaMeasure m Ω₂ lam₂)),
      (∀ l, 0 < p.1 l) ∧ (∀ l, 0 < p.2 l) := by
  rw [ae_iff]; refine measure_mono_null (t := ({γ | ¬ ∀ l, 0 < γ l} ×ˢ Set.univ) ∪
      (Set.univ ×ˢ {γ | ¬ ∀ l, 0 < γ l})) (fun p hp ↦ (not_and_or.mp hp).imp (⟨·, trivial⟩)
        (⟨trivial, ·⟩)) (measure_union_null ?_ ?_)
  · rw [Measure.prod_prod, ae_iff.mp (bealieuGammaMeasure_ae_pos m Ω₁ lam₁), zero_mul]
  · rw [Measure.prod_prod, ae_iff.mp (bealieuGammaMeasure_ae_pos m Ω₂ lam₂), mul_zero]

private lemma integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma memLp_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (∑ i ∈ s, f i) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma memLp_log_one_add_eval {M : ℕ} {m : ℝ} {Ω lam : Fin M → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) (l : Fin M) :
    MemLp (fun γ : Fin M → ℝ ↦ Real.log (1 + γ l)) 2 (bealieuGammaMeasure m Ω lam) := by
  refine (memLp_eval_bealieuGammaMeasure hm hΩ hlam l).mono'
    ((Real.measurable_log.comp (measurable_const.add (measurable_pi_apply l))).aestronglyMeasurable)
    ((bealieuGammaMeasure_ae_pos m Ω lam).mono fun γ hγ ↦ ?_)
  have hgl := hγ l
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + γ l))]
  have hle := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + γ l)
  linarith

private lemma variance_comp_of_map_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure α} {μ : Measure β} {proj : α → β} (hm : Measurable proj) (hmap : P.map proj = μ)
    {X : β → ℝ} (hX : AEMeasurable X μ) :
    Var[X ∘ proj; P] = Var[X; μ] := by
  have hX' : AEMeasurable X (P.map proj) := by rwa [hmap]
  rw [variance_eq_integral (hX'.comp_measurable hm), variance_eq_integral hX]
  have h1 : ∫ x, (X ∘ proj) x ∂P = ∫ y, X y ∂μ := by
    rw [← hmap]; exact (integral_map hm.aemeasurable hX'.aestronglyMeasurable).symm
  rw [h1, ← hmap]
  exact (integral_map hm.aemeasurable ((hX'.sub_const _).pow_const 2).aestronglyMeasurable).symm

/-! ### Section 1: Lognormal Base Density and Inverse Moments (Eqs. (31), (34)) -/

/-- Explicit lognormal base PDF formula on `(0, ∞)` (Eq. (31)). -/
theorem logNormalBasePDF_eq {μ σ y : ℝ} (hy : 0 < y) :
    TauCeti.Probability.logNormalPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ y =
      (y * Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
        Real.exp (-((Real.log y - μ) ^ 2 / (2 * σ ^ 2))) := by
  rw [TauCeti.Probability.logNormalPDFReal_of_pos hy (v := ⟨σ ^ 2, sq_nonneg σ⟩)]
  simp only [neg_div, mul_inv]; rfl

/-- Exact `k`-th inverse moment of `logNormalMeasure μ (σ²)` (Eq. (34)). -/
theorem logNormalInvMoment_eq_integral (μ σ : ℝ) (k : ℕ) :
    ∫ y : ℝ, y⁻¹ ^ k ∂TauCeti.Probability.logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ =
      Real.exp ((k : ℝ) ^ 2 * σ ^ 2 / 2 - (k : ℝ) * μ) := by
  rw [integral_inv_pow_logNormalMeasure_sq μ σ k, logNormalInvMoment_def]

/-! ### Section 2: Appendix F — Mean of `ln(Y_K^D)` (Eq. (32), Eqs. (91)–(93)) -/

/-- Mean `μ = E[ln(Y_K^D)]` of the log-shifted-SNR product under `bealieuGammaMeasure`. -/
def logShiftedSNRMean {M : ℕ} (m : ℝ) (Ω lam : Fin M → ℝ) (K : ℕ) : ℝ :=
  ∫ γ, Real.log (shiftedSNRProd K γ) ∂bealieuGammaMeasure m Ω lam

/-- Unfolding formula for `logShiftedSNRMean`. -/
theorem logShiftedSNRMean_def {M : ℕ} (m : ℝ) (Ω lam : Fin M → ℝ) (K : ℕ) :
    logShiftedSNRMean m Ω lam K =
      ∫ γ, Real.log (shiftedSNRProd K γ) ∂bealieuGammaMeasure m Ω lam := (rfl)

/-- `γ ↦ Real.log (shiftedSNRProd K γ)` lies in `L²` of `bealieuGammaMeasure m Ω lam`. -/
theorem memLp_log_shiftedSNRProd_two {M : ℕ} {m : ℝ} {Ω lam : Fin M → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) (K : ℕ) :
    MemLp (fun γ : Fin M → ℝ ↦ Real.log (shiftedSNRProd K γ)) 2 (bealieuGammaMeasure m Ω lam) := by
  refine (memLp_finset_sum_aux (finFilterLt M K) fun l _ ↦
      memLp_log_one_add_eval hm hΩ hlam l).ae_eq ?_
  filter_upwards [bealieuGammaMeasure_ae_pos m Ω lam] with γ hγ
  simp only [Finset.sum_apply, shiftedSNRProd_def]
  exact (Real.log_prod fun l _ ↦ by linarith [hγ l]).symm

/-- `γ ↦ Real.log (shiftedSNRProd K γ)` is integrable under `bealieuGammaMeasure m Ω lam`. -/
theorem integrable_log_shiftedSNRProd {M : ℕ} {m : ℝ} {Ω lam : Fin M → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) (K : ℕ) :
    Integrable (fun γ : Fin M → ℝ ↦ Real.log (shiftedSNRProd K γ)) (bealieuGammaMeasure m Ω lam) :=
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm hΩ hlam
  (memLp_log_shiftedSNRProd_two hm hΩ hlam K).integrable one_le_two

private lemma integral_log_one_add_gammaMeasure_eq_meijerG {m Ω : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) :
    ∫ x : ℝ, Real.log (1 + x) ∂gammaMeasure m (m / Ω) =
      (Real.Gamma m)⁻¹ *
        (SpecialFunctions.meijerG 3 1 2 3 ![0, 1] ![0, 0, (m : ℂ)] (-1 / 2)
          ((m / Ω : ℝ) : ℂ)).re := by
  set r : ℝ := m / Ω
  have hr : 0 < r := div_pos hm hΩ
  have hc : 0 < Ω / m := div_pos hΩ hm
  have hmeijer := SpecialFunctions.integral_rpow_mul_exp_neg_mul_log_one_add_eq_meijerG
    hm hc (by norm_num : (-1 : ℝ) < -1 / 2) (by norm_num : (-1 / 2 : ℝ) < 0)
  rw [inv_div] at hmeijer
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hm hr, ← hmeijer]
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ u ^ (m - 1) * Real.exp (-u) * Real.log (1 + Ω / m * u)) 0 hr
  rw [mul_zero] at hsub
  have hsub' : ∫ u in Set.Ioi (0 : ℝ), u ^ (m - 1) * Real.exp (-u) * Real.log (1 + Ω / m * u) =
      r * ∫ t in Set.Ioi (0 : ℝ),
        (r * t) ^ (m - 1) * Real.exp (-(r * t)) * Real.log (1 + Ω / m * (r * t)) := by
    rw [hsub, smul_eq_mul, mul_inv_cancel_left₀ hr.ne']
  rw [hsub', ← mul_assoc, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht_pos : 0 < t := ht
  have hrm : r ^ m = r * r ^ (m - 1) := by
    rw [← Real.rpow_one_add' hr.le (by linarith)]
    ring_nf
  have hrt : (r * t) ^ (m - 1) = r ^ (m - 1) * t ^ (m - 1) :=
    Real.mul_rpow hr.le ht_pos.le
  have hcr : Ω / m * (r * t) = t := by
    dsimp only [r]
    field_simp [hm.ne', hΩ.ne']
  simp only [smul_eq_mul]
  rw [hrt, hcr, hrm]
  ring

/-- Meijer-$G$ representation of `μ = E[ln(Y_K^D)]` (Eq. (32) / App. F Eq. (93)). -/
theorem logShiftedSNRMean_eq_sum_meijerG {M : ℕ} {m : ℝ} {Ω lam : Fin M → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) (K : ℕ) :
    logShiftedSNRMean m Ω lam K =
      ∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ (l : ℕ) < K),
        (Real.Gamma m)⁻¹ *
          (SpecialFunctions.meijerG 3 1 2 3 ![0, 1] ![0, 0, (m : ℂ)] (-1 / 2)
            ((m / Ω l : ℝ) : ℂ)).re := by
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm hΩ hlam
  rw [logShiftedSNRMean_def, integral_congr_ae ((bealieuGammaMeasure_ae_pos m Ω lam).mono
      fun γ hγ ↦ by rw [shiftedSNRProd_def, Real.log_prod fun l _ ↦ by linarith [hγ l]]),
    integral_finset_sum_aux _ fun l _ ↦
      (memLp_log_one_add_eval hm hΩ hlam l).integrable one_le_two]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hlaw : HasLaw (fun γ : Fin M → ℝ ↦ γ l) (gammaMeasure m (m / Ω l))
      (bealieuGammaMeasure m Ω lam) :=
    ⟨(measurable_pi_apply l).aemeasurable, bealieuGammaMeasure_map_eval hm hΩ hlam l⟩
  exact (hlaw.integral_comp (f := fun x : ℝ ↦ Real.log (1 + x))
      (Real.measurable_log.comp (measurable_const.add measurable_id)).aestronglyMeasurable).trans
    (integral_log_one_add_gammaMeasure_eq_meijerG hm (hΩ l))

/-! ### Section 3: Appendix F — Variance of `ln(Y_K^D)` (Eq. (33), Eqs. (94)–(98)) -/

/-- Variance `σ² = Var[ln(Y_K^D)]` of the log-shifted-SNR product under `bealieuGammaMeasure`. -/
def logShiftedSNRVar {M : ℕ} (m : ℝ) (Ω lam : Fin M → ℝ) (K : ℕ) : ℝ :=
  Var[fun γ ↦ Real.log (shiftedSNRProd K γ); bealieuGammaMeasure m Ω lam]

/-- Unfolding formula for `logShiftedSNRVar`. -/
theorem logShiftedSNRVar_def {M : ℕ} (m : ℝ) (Ω lam : Fin M → ℝ) (K : ℕ) :
    logShiftedSNRVar m Ω lam K =
      Var[fun γ ↦ Real.log (shiftedSNRProd K γ); bealieuGammaMeasure m Ω lam] := (rfl)

/-- Decomposition of `Var[ln(Y_K^D)]` into marginal variances and pairwise covariances
(Eq. (94)). -/
theorem logShiftedSNRVar_eq_sum_var_add_two_cov {M : ℕ} {m : ℝ} {Ω lam : Fin M → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) (K : ℕ) :
    let S := Finset.univ.filter (fun l : Fin M ↦ (l : ℕ) < K)
    let μ := bealieuGammaMeasure m Ω lam
    logShiftedSNRVar m Ω lam K =
      (∑ l ∈ S, Var[fun γ ↦ Real.log (1 + γ l); μ]) +
        2 * ∑ i ∈ S, ∑ j ∈ S.filter (fun j : Fin M ↦ (i : ℕ) < (j : ℕ)),
          cov[fun γ ↦ Real.log (1 + γ i), fun γ ↦ Real.log (1 + γ j); μ] := by
  intro S μ
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm hΩ hlam
  let X : Fin M → (Fin M → ℝ) → ℝ := fun l γ ↦ Real.log (1 + γ l)
  have hX (l : Fin M) : MemLp (X l) 2 μ := memLp_log_one_add_eval hm hΩ hlam l
  have hcongr : Var[fun γ ↦ Real.log (shiftedSNRProd K γ); μ] = Var[∑ l ∈ S, X l; μ] :=
    variance_congr ((bealieuGammaMeasure_ae_pos m Ω lam).mono fun γ hγ ↦ by
      simp only [Finset.sum_apply, X, shiftedSNRProd_def]
      exact Real.log_prod fun l _ ↦ by linarith [hγ l])
  rw [logShiftedSNRVar_def, hcongr,
    ← covariance_self (memLp_finset_sum_aux S fun l _ ↦ hX l).aemeasurable]
  have hsum_eq : (∑ i ∈ S, X i) = fun ω ↦ ∑ i : S, X i.1 ω := by
    ext ω; rw [Finset.sum_apply, ← Finset.sum_coe_sort S (fun x ↦ X x ω)]
  rw [hsum_eq, covariance_fun_sum_fun_sum (fun i : S ↦ hX i.1) (fun j : S ↦ hX j.1),
    Finset.sum_coe_sort S (fun i ↦ ∑ j : S, cov[X i, X j.1; μ])]
  have hinner : (∑ i ∈ S, ∑ j : S, cov[X i, X j.1; μ]) = ∑ i ∈ S, ∑ j ∈ S, cov[X i, X j; μ] :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_coe_sort S (fun j ↦ cov[X i, X j; μ])
  rw [hinner]
  have hsplit {i : Fin M} (hi : i ∈ S) : (∑ j ∈ S, cov[X i, X j; μ]) =
      cov[X i, X i; μ] +
        (∑ j ∈ S.filter (fun j : Fin M ↦ (i : ℕ) < (j : ℕ)), cov[X i, X j; μ]) +
        (∑ j ∈ S.filter (fun j : Fin M ↦ (j : ℕ) < (i : ℕ)), cov[X i, X j; μ]) := by
    rw [← Finset.add_sum_erase S _ hi]
    have herase : S.erase i =
        S.filter (fun j : Fin M ↦ (i : ℕ) < (j : ℕ)) ∪
          S.filter (fun j : Fin M ↦ (j : ℕ) < (i : ℕ)) := by
      ext j
      by_cases hj : j ∈ S
      · simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter, hj, and_true, true_and,
          ne_eq, Fin.ext_iff]
        omega
      · simp [hj]
    rw [herase, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega), add_assoc]
  have hswap : (∑ i ∈ S, ∑ j ∈ S.filter (fun j : Fin M ↦ (j : ℕ) < (i : ℕ)), cov[X i, X j; μ]) =
      ∑ i ∈ S, ∑ j ∈ S.filter (fun j : Fin M ↦ (i : ℕ) < (j : ℕ)), cov[X i, X j; μ] := by
    have hlhs : (∑ i ∈ S, ∑ j ∈ S.filter (fun j : Fin M ↦ (j : ℕ) < (i : ℕ)), cov[X i, X j; μ]) =
        ∑ i ∈ S, ∑ j ∈ S, if (j : ℕ) < (i : ℕ) then cov[X i, X j; μ] else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_filter]
    have hrhs : (∑ i ∈ S, ∑ j ∈ S.filter (fun j : Fin M ↦ (i : ℕ) < (j : ℕ)), cov[X i, X j; μ]) =
        ∑ i ∈ S, ∑ j ∈ S, if (i : ℕ) < (j : ℕ) then cov[X i, X j; μ] else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_filter]
    rw [hlhs, hrhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · exact covariance_comm _ _
    · rfl
  rw [Finset.sum_congr rfl fun i hi ↦ hsplit hi]
  simp_rw [Finset.sum_add_distrib, covariance_self (hX _).aemeasurable, hswap]
  ring

/-- Repaired Eq. (95): second moment of `ln(1 + γ)` under `Gamma(m, m / Ω)` without the paper's
spurious `exp (m / Ω)` prefactor. -/
theorem integral_sq_log_one_add_gammaMeasure {m Ω : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) :
    ∫ γ : ℝ, (Real.log (1 + γ)) ^ 2 ∂gammaMeasure m (m / Ω) =
      (Real.Gamma m)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), t ^ (m - 1) * Real.exp (-t) * (Real.log (1 + Ω / m * t)) ^ 2 := by
  have hr : 0 < m / Ω := div_pos hm hΩ
  have hc : 0 < Ω / m := div_pos hΩ hm
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hm hr]
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
    (fun γ : ℝ ↦ ((m / Ω) ^ m / Real.Gamma m * γ ^ (m - 1) * Real.exp (-(m / Ω * γ))) •
      (Real.log (1 + γ)) ^ 2) 0 hc
  rw [mul_zero, smul_eq_mul] at hcomp
  have hscale : (∫ x in Set.Ioi (0 : ℝ),
      ((m / Ω) ^ m / Real.Gamma m * x ^ (m - 1) * Real.exp (-(m / Ω * x))) •
        (Real.log (1 + x)) ^ 2) =
      (Ω / m) * ∫ t in Set.Ioi (0 : ℝ),
        ((m / Ω) ^ m / Real.Gamma m * (Ω / m * t) ^ (m - 1) *
          Real.exp (-(m / Ω * (Ω / m * t)))) • (Real.log (1 + Ω / m * t)) ^ 2 := by
    rw [hcomp]; field_simp [hc.ne']
  rw [hscale, ← integral_const_mul (r := Ω / m), ← integral_const_mul (r := (Real.Gamma m)⁻¹)
    (f := fun t : ℝ ↦ t ^ (m - 1) * Real.exp (-t) * (Real.log (1 + Ω / m * t)) ^ 2)]
  refine setIntegral_congr_fun (E := ℝ) measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  simp only [smul_eq_mul]
  have hrm : (m / Ω) ^ m * (Ω / m) ^ (m - 1) * (Ω / m) = 1 := by
    have hpow : (Ω / m) ^ (m - 1) * (Ω / m) = (Ω / m) ^ m := by
      calc (Ω / m) ^ (m - 1) * (Ω / m)
          = (Ω / m) ^ (m - 1) * (Ω / m) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (Ω / m) ^ (m - 1 + 1) := (Real.rpow_add hc (m - 1) 1).symm
        _ = (Ω / m) ^ m := by congr 1; ring
    rw [mul_assoc, hpow, ← Real.mul_rpow hr.le hc.le, div_mul_div_cancel₀ hΩ.ne', div_self hm.ne',
      Real.one_rpow]
  rw [Real.mul_rpow hc.le ht.le,
    show m / Ω * (Ω / m * t) = t by field_simp [hm.ne', hΩ.ne']]
  calc Ω / m * ((m / Ω) ^ m / Real.Gamma m * ((Ω / m) ^ (m - 1) * t ^ (m - 1)) * Real.exp (-t) *
        (Real.log (1 + Ω / m * t)) ^ 2)
      = ((m / Ω) ^ m * (Ω / m) ^ (m - 1) * (Ω / m)) *
          ((Real.Gamma m)⁻¹ * (t ^ (m - 1) * Real.exp (-t) * (Real.log (1 + Ω / m * t)) ^ 2)) := by
        field_simp [(Real.Gamma_pos_of_pos hm).ne']
    _ = (Real.Gamma m)⁻¹ * (t ^ (m - 1) * Real.exp (-t) * (Real.log (1 + Ω / m * t)) ^ 2) := by
        rw [hrm, one_mul]

private lemma integral_log_one_add_mix_eq {m Ω₀ lam₀ t : ℝ} (hm : 0 < m) (hΩ₀ : 0 < Ω₀)
    (hlam₀ : |lam₀| < 1) (ht : 0 ≤ t) :
    ∫ x : ℝ, Real.log (1 + x) ∂bealieuGammaMixMeasure m Ω₀ lam₀ t =
      (Real.Gamma m)⁻¹ * Real.exp (-(lam₀ ^ 2 * t / (1 - lam₀ ^ 2))) *
        ∫ y in Set.Ioi (0 : ℝ), y ^ (m - 1) * Real.exp (-y) *
          (Complex.hypergeometric0F1 (m : ℂ)
            (((lam₀ ^ 2 / (1 - lam₀ ^ 2) * y * t : ℝ) : ℂ))).re *
          Real.log (1 + Ω₀ * (1 - lam₀ ^ 2) / m * y) := by
  have h1 := one_sub_sq_pos hlam₀; set a : ℝ := Ω₀ * (1 - lam₀ ^ 2) / m
  have ha : 0 < a := div_pos (mul_pos hΩ₀ h1) hm
  rw [bealieuGammaMixMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
    (measurable_bealieuGammaMixPDFReal m Ω₀ lam₀ t).aemeasurable
    (.of_forall (bealieuGammaMixPDFReal_nonneg m Ω₀ lam₀ t))]
  simp only [smul_eq_mul]
  rw [integral_eq_setIntegral_Ioi_of_neg_zero fun x hx ↦ by rw [bealieuGammaMixPDFReal_of_neg hx,
    zero_mul], show ∫ x in Set.Ioi (0 : ℝ), bealieuGammaMixPDFReal m Ω₀ lam₀ t x * Real.log (1 +
      x) =
      a * ∫ y in Set.Ioi (0 : ℝ), bealieuGammaMixPDFReal m Ω₀ lam₀ t (a * y) *
        Real.log (1 + a * y) by
      have h := MeasureTheory.integral_comp_mul_left_Ioi
        (fun x : ℝ ↦ bealieuGammaMixPDFReal m Ω₀ lam₀ t x * Real.log (1 + x)) 0 ha
      rw [mul_zero, smul_eq_mul] at h; rw [h, mul_inv_cancel_left₀ ha.ne'],
    ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
  rw [bealieuGammaMixPDFReal_of_pos hm hΩ₀ hlam₀ ht (mul_pos ha hy).le]; dsimp only
  have ham : a * a ^ (m - 1) = a ^ m := by simpa using (Real.rpow_add ha 1 (m - 1)).symm
  rw [Real.mul_rpow ha.le hy.le,
    show a * y * lam₀ ^ 2 * t / (Ω₀ * (1 - lam₀ ^ 2) / m * (1 - lam₀ ^ 2)) =
      lam₀ ^ 2 / (1 - lam₀ ^ 2) * y * t by
        change a * y * lam₀ ^ 2 * t / (a * (1 - lam₀ ^ 2)) = _; field_simp [ha.ne', h1.ne'],
    show a * y / (Ω₀ * (1 - lam₀ ^ 2) / m) = y by change a * y / a = y; field_simp [ha.ne'],
    show a * y = Ω₀ * (1 - lam₀ ^ 2) / m * y from rfl]
  set L := Real.log (1 + Ω₀ * (1 - lam₀ ^ 2) / m * y)
  set H := (Complex.hypergeometric0F1 (m : ℂ)
    (((lam₀ ^ 2 / (1 - lam₀ ^ 2) * y * t : ℝ) : ℂ))).re
  change a * (a ^ (m - 1) * y ^ (m - 1) / (Real.Gamma m * a ^ m) * Real.exp (-y) *
    Real.exp (-(lam₀ ^ 2 * t / (1 - lam₀ ^ 2))) * H * L) = _
  rw [show a * (a ^ (m - 1) * y ^ (m - 1) / (Real.Gamma m * a ^ m) * Real.exp (-y) *
      Real.exp (-(lam₀ ^ 2 * t / (1 - lam₀ ^ 2))) * H * L) = (a * a ^ (m - 1) / a ^ m) *
      ((Real.Gamma m)⁻¹ * Real.exp (-(lam₀ ^ 2 * t / (1 - lam₀ ^ 2))) *
      (y ^ (m - 1) * Real.exp (-y) * H * L)) by
    field_simp [(Real.Gamma_pos_of_pos hm).ne', (Real.rpow_pos_of_pos ha m).ne'],
    ham, div_self (Real.rpow_pos_of_pos ha m).ne', one_mul]

/-- Bivariate cross-moment `E[ln(1 + γ_i) ln(1 + γ_j)]` under `bealieuGammaMeasure` (Eq. (97)). -/
theorem integral_log_one_add_mul_bealieuGammaMeasure {M : ℕ} {m : ℝ} {Ω lam : Fin M → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) {i j : Fin M} (hij : i ≠ j) :
    ∫ γ : Fin M → ℝ, Real.log (1 + γ i) * Real.log (1 + γ j) ∂bealieuGammaMeasure m Ω lam =
      (Real.Gamma m ^ 3)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), t ^ (m - 1) *
          Real.exp (-(1 + (lam i ^ 2 / (1 - lam i ^ 2) + lam j ^ 2 / (1 - lam j ^ 2))) * t) *
          (∫ y in Set.Ioi (0 : ℝ), y ^ (m - 1) * Real.exp (-y) *
            (Complex.hypergeometric0F1 (m : ℂ)
              (((lam i ^ 2 / (1 - lam i ^ 2) * y * t : ℝ) : ℂ))).re *
            Real.log (1 + Ω i * (1 - lam i ^ 2) / m * y)) *
          (∫ y in Set.Ioi (0 : ℝ), y ^ (m - 1) * Real.exp (-y) *
            (Complex.hypergeometric0F1 (m : ℂ)
              (((lam j ^ 2 / (1 - lam j ^ 2) * y * t : ℝ) : ℂ))).re *
            Real.log (1 + Ω j * (1 - lam j ^ 2) / m * y)) := by
  have hint : Integrable (fun γ : Fin M → ℝ ↦ Real.log (1 + γ i) * Real.log (1 + γ j))
      (bealieuGammaMeasure m Ω lam) :=
    (memLp_log_one_add_eval hm hΩ hlam i).integrable_mul (memLp_log_one_add_eval hm hΩ hlam j)
  rw [bealieuGammaMeasure_eq_bind hm hΩ hlam] at hint ⊢
  set I_i : ℝ → ℝ := fun t ↦ ∫ y in Set.Ioi (0 : ℝ), y ^ (m - 1) * Real.exp (-y) *
    (Complex.hypergeometric0F1 (m : ℂ) (((lam i ^ 2 / (1 - lam i ^ 2) * y * t : ℝ) : ℂ))).re *
    Real.log (1 + Ω i * (1 - lam i ^ 2) / m * y)
  set I_j : ℝ → ℝ := fun t ↦ ∫ y in Set.Ioi (0 : ℝ), y ^ (m - 1) * Real.exp (-y) *
    (Complex.hypergeometric0F1 (m : ℂ) (((lam j ^ 2 / (1 - lam j ^ 2) * y * t : ℝ) : ℂ))).re *
    Real.log (1 + Ω j * (1 - lam j ^ 2) / m * y)
  have hinner : (fun t : ℝ ↦ ∫ x : Fin M → ℝ, Real.log (1 + x i) * Real.log (1 + x j)
        ∂Measure.pi fun l ↦ bealieuGammaMixMeasure m (Ω l) (lam l) t) =ᵐ[gammaMeasure m 1]
      fun t : ℝ ↦ ((Real.Gamma m)⁻¹ * Real.exp (-(lam i ^ 2 * t / (1 - lam i ^ 2))) * I_i t) *
        ((Real.Gamma m)⁻¹ * Real.exp (-(lam j ^ 2 * t / (1 - lam j ^ 2))) * I_j t) := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure m 1] with t ht
    have _ (l : Fin M) := isProbabilityMeasure_bealieuGammaMixMeasure hm (hΩ l) (hlam l) ht.le
    have hmap := integral_map (μ := Measure.pi fun l ↦ bealieuGammaMixMeasure m (Ω l) (lam l) t)
      (Measurable.prodMk (measurable_pi_apply i) (measurable_pi_apply j)).aemeasurable
      (f := fun y : ℝ × ℝ ↦ Real.log (1 + y.1) * Real.log (1 + y.2))
      ((Real.measurable_log.comp (measurable_const.add measurable_fst)).mul
        (Real.measurable_log.comp (measurable_const.add measurable_snd))).aestronglyMeasurable
    rw [(TauCeti.measurePreserving_eval_pair
          (fun l ↦ bealieuGammaMixMeasure m (Ω l) (lam l) t) hij).map_eq,
      MeasureTheory.integral_prod_mul (f := fun y : ℝ ↦ Real.log (1 + y))
        (g := fun y : ℝ ↦ Real.log (1 + y)),
      integral_log_one_add_mix_eq hm (hΩ i) (hlam i) ht.le,
      integral_log_one_add_mix_eq hm (hΩ j) (hlam j) ht.le] at hmap
    exact hmap.symm
  rw [Measure.integral_bind (measurable_pi_bealieuGammaMixMeasure m Ω lam).aemeasurable hint,
    integral_congr_ae hinner, TauCeti.Probability.integral_gammaMeasure_eq hm one_pos,
    integral_eq_setIntegral_Ioi_of_neg_zero fun t ht ↦ by
      simp [gammaPDFReal, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)],
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [smul_eq_mul, TauCeti.Probability.gammaPDFReal_of_nonneg ht.le, Real.one_rpow, one_mul,
    one_div]
  have hexp : Real.exp (-t) *
      (Real.exp (-(lam i ^ 2 * t / (1 - lam i ^ 2))) *
        Real.exp (-(lam j ^ 2 * t / (1 - lam j ^ 2)))) =
      Real.exp (-(1 + (lam i ^ 2 / (1 - lam i ^ 2) + lam j ^ 2 / (1 - lam j ^ 2))) * t) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc (Real.Gamma m)⁻¹ * t ^ (m - 1) * Real.exp (-t) *
        ((Real.Gamma m)⁻¹ * Real.exp (-(lam i ^ 2 * t / (1 - lam i ^ 2))) * I_i t *
          ((Real.Gamma m)⁻¹ * Real.exp (-(lam j ^ 2 * t / (1 - lam j ^ 2))) * I_j t))
      = (Real.Gamma m ^ 3)⁻¹ * (t ^ (m - 1) *
          (Real.exp (-t) * (Real.exp (-(lam i ^ 2 * t / (1 - lam i ^ 2))) *
            Real.exp (-(lam j ^ 2 * t / (1 - lam j ^ 2))))) * I_i t * I_j t) := by ring
    _ = (Real.Gamma m ^ 3)⁻¹ * (t ^ (m - 1) *
          Real.exp (-(1 + (lam i ^ 2 / (1 - lam i ^ 2) + lam j ^ 2 / (1 - lam j ^ 2))) * t) *
          I_i t * I_j t) := by rw [hexp]

/-- Bivariate generalized Gaussian quadrature approximation to `E[ln(1 + γ_i) ln(1 + γ_j)]` with
repaired `Γ(m)^2` denominator (Eq. (98) / Eq. (33)). -/
def bivariateLogQuadApprox {N_Q : ℕ} (m Ω_i Ω_j lam_i lam_j : ℝ) (w ζ : Fin N_Q → ℝ) : ℝ :=
  let Ω₂ : Fin 2 → ℝ := ![Ω_i, Ω_j]
  let lam₂ : Fin 2 → ℝ := ![lam_i, lam_j]
  ∑ p : Fin 2 → Fin N_Q,
    (∏ l : Fin 2, w (p l) * Real.log (1 + Ω₂ l * (1 - lam₂ l ^ 2) / m * ζ (p l))) /
      (Real.Gamma m ^ 2 * (1 + ∑ l : Fin 2, lam₂ l ^ 2 / (1 - lam₂ l ^ 2)) ^ m) *
      lauricellaPsi2 m (fun _ : Fin 2 ↦ m) (fun l ↦ varpi lam₂ l * ζ (p l))

/-- Unfolding formula for `bivariateLogQuadApprox`. -/
theorem bivariateLogQuadApprox_def {N_Q : ℕ} (m Ω_i Ω_j lam_i lam_j : ℝ) (w ζ : Fin N_Q → ℝ) :
    bivariateLogQuadApprox m Ω_i Ω_j lam_i lam_j w ζ =
      let Ω₂ : Fin 2 → ℝ := ![Ω_i, Ω_j]
      let lam₂ : Fin 2 → ℝ := ![lam_i, lam_j]
      ∑ p : Fin 2 → Fin N_Q,
        (∏ l : Fin 2, w (p l) * Real.log (1 + Ω₂ l * (1 - lam₂ l ^ 2) / m * ζ (p l))) /
          (Real.Gamma m ^ 2 * (1 + ∑ l : Fin 2, lam₂ l ^ 2 / (1 - lam₂ l ^ 2)) ^ m) *
          lauricellaPsi2 m (fun _ : Fin 2 ↦ m) (fun l ↦ varpi lam₂ l * ζ (p l)) :=
  (rfl)

private lemma abs_0F1_re_le_exp_aux {m w ε u : ℝ} (hm : 0 < m) (hε : 0 < ε) (hu : 0 ≤ u) :
    |(Complex.hypergeometric0F1 (m : ℂ) (((w * u : ℝ) : ℂ))).re| ≤
      Real.exp (|w| / (min 1 m * ε)) * Real.exp (ε * u) := by
  have hc : 0 < min 1 m := lt_min zero_lt_one hm
  have hsum := Complex.hasSum_hypergeometric0F1_ofReal (fun _ ↦ by positivity) (w * u)
  have hmaj := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (ε * u)).mul_left
    (Real.exp (|w| / (min 1 m * ε))); rw [← Real.exp_eq_exp_ℝ] at hmaj
  have hterm (k : ℕ) : ‖(w * u) ^ k / ((ascPochhammer ℝ k).eval m * (k.factorial : ℝ))‖ ≤
      Real.exp (|w| / (min 1 m * ε)) * ((ε * u) ^ k / (k.factorial : ℝ)) := by
    have hpoch : (min 1 m) ^ k * (k.factorial : ℝ) ≤ (ascPochhammer ℝ k).eval m := by
      induction k with
      | zero => simp
      | succ j ih =>
          have hpos : 0 < (ascPochhammer ℝ j).eval m := lt_of_lt_of_le (by positivity) ih
          have hstep : min 1 m * ((j : ℝ) + 1) ≤ m + (j : ℝ) := by
            rcases le_total m 1 with h | h <;>
              [rw [min_eq_right h]; rw [min_eq_left h]] <;> nlinarith
          rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, ascPochhammer_succ_eval]
          nlinarith [mul_le_mul ih hstep (by positivity) hpos.le]
    have hkf : 0 < (k.factorial : ℝ) := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_mul,
      abs_of_pos (lt_of_lt_of_le (by positivity) hpoch), abs_of_pos hkf, abs_of_nonneg hu]
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hpoch hkf.le)).trans ?_
    rw [show (|w| * u) ^ k / ((min 1 m) ^ k * (k.factorial : ℝ) * (k.factorial : ℝ)) =
      ((|w| / (min 1 m * ε)) ^ k / (k.factorial : ℝ)) * ((ε * u) ^ k / (k.factorial : ℝ)) by
      rw [mul_pow, mul_pow, div_pow, mul_pow]; field_simp [hc.ne', hε.ne', hkf.ne']]
    exact mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp _ (by positivity) k)
      (by positivity)
  have hns := hmaj.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  rw [← hsum.tsum_eq, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hns).trans ((hns.tsum_le_tsum hterm hmaj.summable).trans_eq
    hmaj.tsum_eq)

private lemma integrableOn_rpow_exp_prod_0F1_finTwo {m : ℝ} (hm : 0 < m) (w : Fin 2 → ℝ) :
    IntegrableOn (fun u : ℝ ↦ u ^ (m - 1) * Real.exp (-u) *
      ∏ l : Fin 2, (Complex.hypergeometric0F1 (m : ℂ) (((w l * u : ℝ) : ℂ))).re) (Set.Ioi 0) := by
  let ε : ℝ := 1 / 6; have hε : 0 < ε := by positivity
  let C : ℝ := ∏ l : Fin 2, Real.exp (|w l| / (min 1 m * ε))
  have hker : IntegrableOn (fun u : ℝ ↦ u ^ (m - 1) * Real.exp (-(1 / 2 * u))) (Set.Ioi 0) := by
    simpa only [Real.rpow_one, neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := (1 : ℝ)) (s := m - 1) (b := 1 / 2) (by linarith) one_pos (by norm_num)
  have hhg : Continuous (Complex.hypergeometric0F1 (m : ℂ)) :=
    (Complex.analyticOnNhd_hypergeometric0F1 (fun _ ↦ by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.ofReal_ne_zero]; positivity
      )).continuousOn.comp_continuous continuous_id fun _ ↦ Set.mem_univ _
  refine Integrable.mono' (hker.const_mul C) (((measurable_id.pow_const (m - 1)).mul
    (Real.measurable_exp.comp measurable_id.neg)).mul (Finset.measurable_prod _ fun l _ ↦
      Complex.continuous_re.measurable.comp (hhg.measurable.comp
        (Complex.continuous_ofReal.measurable.comp
          (measurable_const.mul measurable_id))))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu _),
    abs_of_pos (Real.exp_pos _), Finset.abs_prod]
  have hprod := (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
    (fun l _ ↦ abs_0F1_re_le_exp_aux (w := w l) hm hε hu.le)).trans_eq (by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_nat_mul])
  exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans (by
    rw [show u ^ (m - 1) * Real.exp (-u) * (C * Real.exp ((2 : ℕ) * (ε * u))) =
      C * (u ^ (m - 1) * Real.exp (-u + 2 * ε * u)) by
      rw [Real.exp_add]; push_cast; rw [mul_assoc]; ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by dsimp [ε]; nlinarith))
      (Real.rpow_nonneg hu.le _)) (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le))

/-- Bivariate quadrature mixture integral equals `bivariateLogQuadApprox` (Eq. (98)). -/
theorem bivariateLogQuadApprox_eq_integral {N_Q : ℕ} {m Ω_i Ω_j lam_i lam_j : ℝ}
    (hm : 0 < m) (hlam_i : |lam_i| < 1) (hlam_j : |lam_j| < 1) (w ζ : Fin N_Q → ℝ) :
    (Real.Gamma m ^ 3)⁻¹ *
      ∫ t in Set.Ioi (0 : ℝ), t ^ (m - 1) *
        Real.exp (-(1 + (lam_i ^ 2 / (1 - lam_i ^ 2) + lam_j ^ 2 / (1 - lam_j ^ 2))) * t) *
        (∑ p : Fin N_Q, w p *
          (Complex.hypergeometric0F1 (m : ℂ)
            (((lam_i ^ 2 / (1 - lam_i ^ 2) * ζ p * t : ℝ) : ℂ))).re *
          Real.log (1 + Ω_i * (1 - lam_i ^ 2) / m * ζ p)) *
        (∑ p : Fin N_Q, w p *
          (Complex.hypergeometric0F1 (m : ℂ)
            (((lam_j ^ 2 / (1 - lam_j ^ 2) * ζ p * t : ℝ) : ℂ))).re *
          Real.log (1 + Ω_j * (1 - lam_j ^ 2) / m * ζ p)) =
      bivariateLogQuadApprox m Ω_i Ω_j lam_i lam_j w ζ := by
  let Ω₂ : Fin 2 → ℝ := ![Ω_i, Ω_j]
  let lam₂ : Fin 2 → ℝ := ![lam_i, lam_j]
  have hlam₂ : ∀ l : Fin 2, |lam₂ l| < 1 := fun l ↦ by fin_cases l <;> assumption
  set S : ℝ := 1 + ∑ l : Fin 2, lam₂ l ^ 2 / (1 - lam₂ l ^ 2)
  have hS_eq : S = 1 + (lam_i ^ 2 / (1 - lam_i ^ 2) + lam_j ^ 2 / (1 - lam_j ^ 2)) := by
    simp [S, lam₂, Fin.sum_univ_two]
  have hS : 0 < S := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun k _ ↦
    div_nonneg (sq_nonneg _) (one_sub_sq_pos (hlam₂ k)).le)
  have hSm : S ^ (m - 1) * S = S ^ m := by
    have h1 := (Real.rpow_add hS (m - 1) 1).symm
    rw [Real.rpow_one] at h1
    conv_rhs => rw [show m = m - 1 + 1 by ring]
    exact h1
  let C (p : Fin 2 → Fin N_Q) := (∏ l : Fin 2, w (p l) *
    Real.log (1 + Ω₂ l * (1 - lam₂ l ^ 2) / m * ζ (p l))) / (Real.Gamma m ^ 3 * S ^ m)
  let G (u : ℝ) := ∑ p : Fin 2 → Fin N_Q, C p * (u ^ (m - 1) * Real.exp (-u) *
    ∏ l : Fin 2, (Complex.hypergeometric0F1 (m : ℂ) (((varpi lam₂ l * ζ (p l) * u : ℝ) : ℂ))).re)
  have hsub : (Real.Gamma m ^ 3)⁻¹ *
      ∫ t in Set.Ioi (0 : ℝ), t ^ (m - 1) * Real.exp (-S * t) *
        (∏ l : Fin 2, ∑ p : Fin N_Q, w p *
          (Complex.hypergeometric0F1 (m : ℂ)
            (((lam₂ l ^ 2 / (1 - lam₂ l ^ 2) * ζ p * t : ℝ) : ℂ))).re *
          Real.log (1 + Ω₂ l * (1 - lam₂ l ^ 2) / m * ζ p)) =
      S * ∫ t in Set.Ioi (0 : ℝ), G (S * t) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    dsimp only [G]
    rw [Fintype.prod_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr (M := ℝ) rfl fun p _ ↦ ?_
    have hprod (l : Fin 2) : varpi lam₂ l * ζ (p l) * (S * t) =
        lam₂ l ^ 2 / (1 - lam₂ l ^ 2) * ζ (p l) * t := by
      rw [varpi_apply]; change S⁻¹ * _ * _ * _ = _; field_simp [hS.ne']
    simp only [C, Finset.prod_mul_distrib, Real.mul_rpow hS.le ht.le, neg_mul, hprod]
    set A := (∏ l : Fin 2, w (p l)) *
      ∏ l : Fin 2, Real.log (1 + Ω₂ l * (1 - lam₂ l ^ 2) / m * ζ (p l))
    set H := ∏ l : Fin 2, (Complex.hypergeometric0F1 (m : ℂ)
      (((lam₂ l ^ 2 / (1 - lam₂ l ^ 2) * ζ (p l) * t : ℝ) : ℂ))).re
    have hSm1 : (S ^ (m - 1) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hS (m - 1)).ne'
    rw [← hSm]
    dsimp only [A]
    field_simp [(Real.Gamma_pos_of_pos hm).ne', hS.ne', hSm1]
  have hcomp : ∫ (x : ℝ) in Set.Ioi 0, G (S * x) = S⁻¹ * ∫ (x : ℝ) in Set.Ioi 0, G x := by
    simpa [mul_zero, smul_eq_mul] using MeasureTheory.integral_comp_mul_left_Ioi G 0 hS
  rw [show ∫ t in Set.Ioi (0 : ℝ), t ^ (m - 1) *
        Real.exp (-(1 + (lam_i ^ 2 / (1 - lam_i ^ 2) + lam_j ^ 2 / (1 - lam_j ^ 2))) * t) *
        (∑ p : Fin N_Q, w p *
          (Complex.hypergeometric0F1 (m : ℂ)
            (((lam_i ^ 2 / (1 - lam_i ^ 2) * ζ p * t : ℝ) : ℂ))).re *
          Real.log (1 + Ω_i * (1 - lam_i ^ 2) / m * ζ p)) *
        (∑ p : Fin N_Q, w p *
          (Complex.hypergeometric0F1 (m : ℂ)
            (((lam_j ^ 2 / (1 - lam_j ^ 2) * ζ p * t : ℝ) : ℂ))).re *
          Real.log (1 + Ω_j * (1 - lam_j ^ 2) / m * ζ p)) =
      ∫ t in Set.Ioi (0 : ℝ), t ^ (m - 1) * Real.exp (-S * t) *
        (∏ l : Fin 2, ∑ p : Fin N_Q, w p *
          (Complex.hypergeometric0F1 (m : ℂ)
            (((lam₂ l ^ 2 / (1 - lam₂ l ^ 2) * ζ p * t : ℝ) : ℂ))).re *
          Real.log (1 + Ω₂ l * (1 - lam₂ l ^ 2) / m * ζ p)) from
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      simp only [Fin.prod_univ_two, Ω₂, lam₂, Matrix.cons_val_zero, Matrix.cons_val_one, hS_eq]
      ring,
    hsub, hcomp, mul_inv_cancel_left₀ hS.ne', bivariateLogQuadApprox_def]
  have hsum_int : (∫ u : ℝ in Set.Ioi (0 : ℝ), G u) =
      ∑ p ∈ (Finset.univ : Finset (Fin 2 → Fin N_Q)),
        ∫ u : ℝ in Set.Ioi (0 : ℝ), C p * (u ^ (m - 1) * Real.exp (-u) *
          ∏ l : Fin 2, (Complex.hypergeometric0F1 (m : ℂ)
            (((varpi lam₂ l * ζ (p l) * u : ℝ) : ℂ))).re) :=
    integral_finset_sum_aux (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (Finset.univ : Finset (Fin 2 → Fin N_Q)) fun p _ ↦
      (integrableOn_rpow_exp_prod_0F1_finTwo hm _).const_mul (C p)
  rw [hsum_int]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_const_mul, show (∫ u in Set.Ioi (0 : ℝ), u ^ (m - 1) * Real.exp (-u) * ∏ l : Fin 2,
      (Complex.hypergeometric0F1 (m : ℂ) (((varpi lam₂ l * ζ (p l) * u : ℝ) : ℂ))).re) =
      ∫ u in Set.Ioi (0 : ℝ), u ^ (m - 1) * Real.exp (-u) * ∏ l : Fin 2,
        (Complex.hypergeometric0F1 (m : ℂ) (((varpi lam₂ l * ζ (p l) : ℝ) : ℂ) * (u : ℂ))).re from
    setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by simp only [Complex.ofReal_mul],
    integral_rpow_exp_prod_hypergeometric0F1 hm (fun _ k ↦ by positivity)]
  simp only [C, pow_succ]
  set A := ∏ l : Fin 2, w (p l) * Real.log (1 + Ω₂ l * (1 - lam₂ l ^ 2) / m * ζ (p l))
  set Ψ := lauricellaPsi2 m (fun _ : Fin 2 ↦ m) (fun l ↦ varpi lam₂ l * ζ (p l))
  change A / (Real.Gamma m ^ 2 * Real.Gamma m * S ^ m) * (Real.Gamma m * Ψ) =
    A / (Real.Gamma m ^ 2 * S ^ m) * Ψ
  field_simp [(Real.Gamma_pos_of_pos hm).ne', (Real.rpow_pos_of_pos hS m).ne']

/-- Humbert $\Psi_2$ double-sum form of `bivariateLogQuadApprox` (Eq. (33)). -/
theorem bivariateLogQuadApprox_eq_humbertPsi2 {N_Q : ℕ} (m Ω_i Ω_j lam_i lam_j : ℝ)
    (w ζ : Fin N_Q → ℝ) :
    let lam₂ : Fin 2 → ℝ := ![lam_i, lam_j]
    bivariateLogQuadApprox m Ω_i Ω_j lam_i lam_j w ζ =
      ∑ p_i : Fin N_Q, ∑ p_j : Fin N_Q,
        (w p_i * Real.log (1 + Ω_i * (1 - lam_i ^ 2) / m * ζ p_i) *
          (w p_j * Real.log (1 + Ω_j * (1 - lam_j ^ 2) / m * ζ p_j))) /
          (Real.Gamma m ^ 2 *
            (1 + (lam_i ^ 2 / (1 - lam_i ^ 2) + lam_j ^ 2 / (1 - lam_j ^ 2))) ^ m) *
          Hypergeometric.humbertPsi2 m m m (varpi lam₂ 0 * ζ p_i) (varpi lam₂ 1 * ζ p_j) := by
  intro lam₂
  rw [bivariateLogQuadApprox_def, ← (finTwoArrowEquiv (Fin N_Q)).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p_i _ ↦ Finset.sum_congr rfl fun p_j _ ↦ ?_
  have hΨ : lauricellaPsi2 m (fun _ : Fin 2 ↦ m)
      (fun l ↦ varpi lam₂ l * ζ ((finTwoArrowEquiv (Fin N_Q)).symm (p_i, p_j) l)) =
      Hypergeometric.humbertPsi2 m m m (varpi lam₂ 0 * ζ p_i) (varpi lam₂ 1 * ζ p_j) := by
    rw [← lauricellaPsi2_finTwo_eq_humbertPsi2]
    congr 1 <;> ext l <;> fin_cases l <;> rfl
  rw [hΨ]
  simp [finTwoArrowEquiv_symm_apply, Fin.prod_univ_two, Fin.sum_univ_two, lam₂]

/-- Strict positivity of `Var[ln(Y_K^D)]` for `1 ≤ K ≤ M` under valid channel parameters. -/
theorem logShiftedSNRVar_pos {M K : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M) {m : ℝ} {Ω lam : Fin M → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) :
    0 < logShiftedSNRVar m Ω lam K := by
  let μ := bealieuGammaMeasure m Ω lam
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm hΩ hlam
  rw [logShiftedSNRVar_def]
  refine lt_of_le_of_ne (variance_nonneg _ μ) (Ne.symm fun h0 ↦ ?_)
  have hae := ProbabilityTheory.ae_eq_integral_of_variance_eq_zero
    (memLp_log_shiftedSNRProd_two hm hΩ hlam K) h0
  set c := μ[fun γ ↦ Real.log (shiftedSNRProd K γ)]
  have hnull₁ : μ {γ | shiftedSNRProd K γ ≠ Real.exp c} = 0 := by
    rw [← ae_iff]; filter_upwards [bealieuGammaMeasure_ae_pos m Ω lam, hae] with γ hγ hc
    have hpos : 0 < shiftedSNRProd K γ := by
      rw [shiftedSNRProd_def]; exact Finset.prod_pos fun l _ ↦ by linarith [hγ l]
    rw [← Real.exp_log hpos, hc]
  have hnull₂ : μ {γ | shiftedSNRProd K γ = Real.exp c} = 0 :=
    measure_shiftedSNRProd_eq_zero m Ω lam hK hKM (Real.exp c)
  have huniv : μ Set.univ = 0 :=
    measure_mono_null (fun γ _ ↦ by
      by_cases h : shiftedSNRProd K γ = Real.exp c; exacts [Or.inr h, Or.inl h])
      (measure_union_null hnull₁ hnull₂)
  simp [measure_univ] at huniv

/-! ### Section 4: Appendix G — Closed-Form Lognormal Orthogonal Coefficients (Eq. (35)) -/

/-- Determinant of the lognormal inverse-moment Hankel matrix `A_N` (App. G Eq. (106)). -/
theorem logNormalHankelDet_eq (μ σ : ℝ) (N : ℕ) :
    (hankelInvMomentMatrix (logNormalInvMoment μ σ) N).det =
      (∏ i : Fin (N + 1), Real.exp ((i : ℝ) ^ 2 * σ ^ 2 - 2 * (i : ℝ) * μ)) *
        ∏ i : Fin (N + 1), ∏ j ∈ Finset.Ioi i,
          (Real.exp (σ ^ 2) ^ (j : ℕ) - Real.exp (σ ^ 2) ^ (i : ℕ)) := by
  rw [hankelInvMomentMatrix_def, det_hankelMatrix_logNormalInvMoment μ σ (N + 1)]

/-- Closed-form recursive Schur complement of the lognormal inverse-moment Hankel matrix. -/
theorem logNormalHankelSchur_eq (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (l : ℕ) :
    hankelSchur (logNormalInvMoment μ σ) l =
      Real.exp (-2 * (l : ℝ) * μ) * Real.exp (σ ^ 2) ^ (2 * l ^ 2) *
        ∏ t ∈ Finset.range l, (1 - Real.exp (σ ^ 2) ^ ((t : ℝ) - (l : ℝ))) :=
  hankelSchur_logNormalInvMoment μ hσ l

/-- Closed-form orthonormal polynomial coefficient `c_{l,k}` for the lognormal base density
(Eq. (35), App. G Eq. (108)). -/
theorem logNormalOrthoCoeff_eq (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (l : ℕ) (k : Fin (l + 1)) :
    hankelOrthoVec (logNormalInvMoment μ σ) l k =
      (-1 : ℝ) ^ (l + (k : ℕ)) * Real.exp ((k : ℝ) * μ) *
        Real.exp (σ ^ 2) ^ (((k : ℝ) - (l : ℝ) - 2 * (k : ℝ) ^ 2) / 2) *
        Real.sqrt (∏ t ∈ Finset.range l, (1 - Real.exp (σ ^ 2) ^ ((t : ℝ) - (l : ℝ)))) /
        ∏ t ∈ (Finset.range (l + 1)).erase (k : ℕ),
          (1 - Real.exp (σ ^ 2) ^ (-|(t : ℝ) - (k : ℝ)|)) :=
  hankelOrthoVec_logNormalInvMoment_apply μ hσ l k

/-! ### Section 5: Approximated PDF, CDF, Weights, and Cooperative Extension (Eqs. (36)–(42)) -/

/-- Truncated inverse-moment matching PDF approximation `f̃_N(y)` with lognormal base density
`N(μ, σ²)` (Eq. (36)). -/
def logNormalApproxPDF (μ σ : ℝ) (α : ℕ → ℝ) (N : ℕ) (y : ℝ) : ℝ :=
  approxPDF (TauCeti.Probability.logNormalPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩)
    (logNormalInvMoment μ σ) α N y

/-- Unfolding formula for `logNormalApproxPDF`. -/
theorem logNormalApproxPDF_def (μ σ : ℝ) (α : ℕ → ℝ) (N : ℕ) (y : ℝ) :
    logNormalApproxPDF μ σ α N y =
      approxPDF (TauCeti.Probability.logNormalPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩)
        (logNormalInvMoment μ σ) α N y := (rfl)

/-- Lognormal mixture weight `κ_k = (∑_{l=k}^N η_l c_{l,k}) ν_k` in the approximated CDF
(Eq. (37)). -/
def logNormalApproxWeight (μ σ : ℝ) (α : ℕ → ℝ) (N : ℕ) (k : Fin (N + 1)) : ℝ :=
  (∑ l ∈ (Finset.univ.filter (fun l : Fin (N + 1) ↦ k.1 ≤ l.1)).attach,
      orthoCoord (logNormalInvMoment μ σ) α l.1.1 *
        hankelOrthoVec (logNormalInvMoment μ σ) l.1.1
          ⟨k.1, Nat.lt_succ_of_le (Finset.mem_filter.mp l.2).2⟩) *
    logNormalInvMoment μ σ k.1

/-- Unfolding formula for `logNormalApproxWeight`. -/
theorem logNormalApproxWeight_def (μ σ : ℝ) (α : ℕ → ℝ) (N : ℕ) (k : Fin (N + 1)) :
    logNormalApproxWeight μ σ α N k =
      (∑ l ∈ (Finset.univ.filter (fun l : Fin (N + 1) ↦ k.1 ≤ l.1)).attach,
          orthoCoord (logNormalInvMoment μ σ) α l.1.1 *
            hankelOrthoVec (logNormalInvMoment μ σ) l.1.1
              ⟨k.1, Nat.lt_succ_of_le (Finset.mem_filter.mp l.2).2⟩) *
        logNormalInvMoment μ σ k.1 := (rfl)

/-- Truncated inverse-moment matching CDF approximation `F̃_N(y)` as a weighted sum of shifted
lognormal CDFs (Eq. (37)). -/
def logNormalApproxCDF (μ σ : ℝ) (α : ℕ → ℝ) (N : ℕ) (y : ℝ) : ℝ :=
  ∑ k : Fin (N + 1), logNormalApproxWeight μ σ α N k *
    cdf (gaussianReal 0 1) ((Real.log y + (k : ℕ) * σ ^ 2 - μ) / σ)

/-- Unfolding formula for `logNormalApproxCDF`. -/
theorem logNormalApproxCDF_def (μ σ : ℝ) (α : ℕ → ℝ) (N : ℕ) (y : ℝ) :
    logNormalApproxCDF μ σ α N y =
      ∑ k : Fin (N + 1), logNormalApproxWeight μ σ α N k *
        cdf (gaussianReal 0 1) ((Real.log y + (k : ℕ) * σ ^ 2 - μ) / σ) := (rfl)

private lemma sum_upper_triangle_eq (N : ℕ) (f : (l : ℕ) → (k : ℕ) → k ≤ l → ℝ) :
    (∑ l : Fin (N + 1), ∑ k : Fin (l.1 + 1), f l.1 k.1 (Nat.lt_succ_iff.mp k.2)) =
      ∑ k : Fin (N + 1),
        ∑ l ∈ (Finset.univ.filter (fun l : Fin (N + 1) ↦ k.1 ≤ l.1)).attach,
          f l.1.1 k.1 (Finset.mem_filter.mp l.2).2 := by
  have h1 : (∑ l : Fin (N + 1), ∑ k : Fin (l.1 + 1), f l.1 k.1 (Nat.lt_succ_iff.mp k.2)) =
      ∑ p ∈ Finset.univ.sigma
          (fun l : Fin (N + 1) ↦ (Finset.univ : Finset (Fin (l.1 + 1)))),
        f p.1.1 p.2.1 (Nat.lt_succ_iff.mp p.2.2) := by
    rw [Finset.sum_sigma]
  have h2 : (∑ k : Fin (N + 1),
        ∑ l ∈ (Finset.univ.filter (fun l : Fin (N + 1) ↦ k.1 ≤ l.1)).attach,
          f l.1.1 k.1 (Finset.mem_filter.mp l.2).2) =
      ∑ q ∈ Finset.univ.sigma
          (fun k : Fin (N + 1) ↦ (Finset.univ.filter (fun l : Fin (N + 1) ↦ k.1 ≤ l.1)).attach),
        f q.2.1.1 q.1.1 (Finset.mem_filter.mp q.2.2).2 := by
    rw [Finset.sum_sigma]
  rw [h1, h2]
  refine Finset.sum_bij
    (fun p _ ↦ ⟨⟨p.2.1, by omega⟩, ⟨p.1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp p.2.2⟩⟩⟩)
    (fun _ _ ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_attach _ _⟩)
    (fun a _ b _ h ↦ by
      have hk := congrArg (fun x ↦ x.1.1) h
      have hl := congrArg (fun x ↦ x.2.1.1) h
      obtain ⟨l₁, k₁⟩ := a; obtain ⟨l₂, k₂⟩ := b
      obtain rfl : l₁ = l₂ := Fin.ext hl
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hk)))
    (fun q _ ↦ ⟨⟨q.2.1, ⟨q.1.1, Nat.lt_succ_of_le (Finset.mem_filter.mp q.2.2).2⟩⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Double-sum expansion of `logNormalApproxPDF` (Eq. (36)). -/
theorem logNormalApproxPDF_eq_double_sum (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (α : ℕ → ℝ) (N : ℕ) (y : ℝ) :
    logNormalApproxPDF μ σ α N y =
      ∑ k : Fin (N + 1),
        (∑ l ∈ (Finset.univ.filter (fun l : Fin (N + 1) ↦ k.1 ≤ l.1)).attach,
            orthoCoord (logNormalInvMoment μ σ) α l.1.1 *
              hankelOrthoVec (logNormalInvMoment μ σ) l.1.1
                ⟨k.1, Nat.lt_succ_of_le (Finset.mem_filter.mp l.2).2⟩) *
          (y⁻¹ ^ k.1 * TauCeti.Probability.logNormalPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ y) := by
  have hpos : (hankelInvMomentMatrix (logNormalInvMoment μ σ) N).PosDef := by
    rw [hankelInvMomentMatrix_def]; exact posDef_hankelMatrix_logNormalInvMoment μ hσ (N + 1)
  rw [logNormalApproxPDF_def, approxPDF_eq_sum_ortho _ hpos y, Finset.mul_sum]
  simp_rw [dotProduct, invPowVec_apply, Finset.mul_sum]
  rw [sum_upper_triangle_eq N fun l k hkl ↦
    TauCeti.Probability.logNormalPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ y *
      (orthoCoord (logNormalInvMoment μ σ) α l *
        (hankelOrthoVec (logNormalInvMoment μ σ) l ⟨k, Nat.lt_succ_of_le hkl⟩ * y⁻¹ ^ k))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

private lemma inv_pow_mul_logNormalPDFReal_eq {μ σ y : ℝ} (hσ : 0 < σ) (hy : 0 < y) (k : ℕ) :
    y⁻¹ ^ k * TauCeti.Probability.logNormalPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ y =
      logNormalInvMoment μ σ k *
        TauCeti.Probability.logNormalPDFReal (μ - (k : ℝ) * σ ^ 2) ⟨σ ^ 2, sq_nonneg σ⟩ y := by
  rw [TauCeti.Probability.logNormalPDFReal_of_pos hy (v := ⟨σ ^ 2, sq_nonneg σ⟩),
    TauCeti.Probability.logNormalPDFReal_of_pos hy (v := ⟨σ ^ 2, sq_nonneg σ⟩),
    logNormalInvMoment_def]
  change y⁻¹ ^ k * ((y * Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
      Real.exp (-(Real.log y - μ) ^ 2 / (2 * σ ^ 2))) =
    Real.exp ((k : ℝ) ^ 2 * σ ^ 2 / 2 - (k : ℝ) * μ) *
      ((y * Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
        Real.exp (-(Real.log y - (μ - (k : ℝ) * σ ^ 2)) ^ 2 / (2 * σ ^ 2)))
  have hyk : y⁻¹ ^ k = Real.exp (-(k : ℝ) * Real.log y) := by
    rw [inv_pow, ← Real.rpow_natCast y k, Real.rpow_def_of_pos hy, ← Real.exp_neg]
    congr 1; ring
  simp only [neg_div] at hyk ⊢
  rw [hyk]
  have hexp : Real.exp (-(k : ℝ) * Real.log y) *
      Real.exp (-((Real.log y - μ) ^ 2 / (2 * σ ^ 2))) =
      Real.exp ((k : ℝ) ^ 2 * σ ^ 2 / 2 - (k : ℝ) * μ) *
        Real.exp (-((Real.log y - (μ - (k : ℝ) * σ ^ 2)) ^ 2 / (2 * σ ^ 2))) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [hσ.ne']; ring
  rw [mul_left_comm (Real.exp (-(k : ℝ) * Real.log y)), hexp]; ring

private lemma integrable_logNormalPDFReal_aux (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (TauCeti.Probability.logNormalPDFReal m v) volume := by
  have _ := TauCeti.Probability.isProbabilityMeasure_logNormalMeasure m v
  refine ⟨(TauCeti.Probability.measurable_logNormalPDFReal m v).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have h1 : (∫⁻ x : ℝ, ‖TauCeti.Probability.logNormalPDFReal m v x‖ₑ) =
      (TauCeti.Probability.logNormalMeasure m v) Set.univ := by
    rw [TauCeti.Probability.logNormalMeasure_eq_withDensity m hv,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine lintegral_congr fun x ↦ ?_
    rw [TauCeti.Probability.logNormalPDF_eq_ofReal,
      Real.eNorm_eq_ofReal (TauCeti.Probability.logNormalPDFReal_nonneg m v x)]
  rw [h1, measure_univ]; exact ENNReal.one_lt_top

private lemma setIntegral_Iic_logNormalPDFReal_eq_cdf (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (y : ℝ) :
    ∫ t in Set.Iic y, TauCeti.Probability.logNormalPDFReal m v t =
      cdf (TauCeti.Probability.logNormalMeasure m v) y := by
  rw [cdf_eq_real, measureReal_def, TauCeti.Probability.logNormalMeasure_eq_withDensity m hv,
    withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr_fun measurableSet_Iic fun x _ ↦
      TauCeti.Probability.logNormalPDF_eq_ofReal m v x,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_logNormalPDFReal_aux m hv).integrableOn
      (.of_forall (TauCeti.Probability.logNormalPDFReal_nonneg m v)),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun x _ ↦
      TauCeti.Probability.logNormalPDFReal_nonneg m v x)]

/-- **Exact integration theorem** (Eq. (37)): integrating `logNormalApproxPDF` over `(0, y]`
yields `logNormalApproxCDF`. -/
theorem integral_logNormalApproxPDF_Ioc_eq_cdf {μ σ y : ℝ} (hσ : 0 < σ) (hy : 0 < y)
    (α : ℕ → ℝ) (N : ℕ) :
    ∫ t in Set.Ioc 0 y, logNormalApproxPDF μ σ α N t = logNormalApproxCDF μ σ α N y := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := fun h ↦ hσ.ne' (sq_eq_zero_iff.mp (congrArg NNReal.toReal h))
  have hcongr : ∫ t in Set.Ioc 0 y, logNormalApproxPDF μ σ α N t =
      ∫ t in Set.Ioc 0 y, ∑ k : Fin (N + 1),
        logNormalApproxWeight μ σ α N k *
          TauCeti.Probability.logNormalPDFReal (μ - (k.1 : ℝ) * σ ^ 2) v t := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [logNormalApproxPDF_eq_double_sum μ hσ.ne']
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inv_pow_mul_logNormalPDFReal_eq hσ ht.1 k.1, ← mul_assoc, ← logNormalApproxWeight_def]
  have hint_k (k : Fin (N + 1)) :
      IntegrableOn (TauCeti.Probability.logNormalPDFReal (μ - (k.1 : ℝ) * σ ^ 2) v) (Set.Ioc 0 y) :=
    (integrable_logNormalPDFReal_aux (μ - (k.1 : ℝ) * σ ^ 2) hv).integrableOn
  rw [hcongr, integral_finset_sum_aux (μ := volume.restrict (Set.Ioc 0 y)) Finset.univ
    fun k _ ↦ (hint_k k).const_mul _, logNormalApproxCDF_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul]; congr 1
  have hIic : ∫ t in Set.Ioc 0 y, TauCeti.Probability.logNormalPDFReal (μ - (k.1 : ℝ) * σ ^ 2) v t =
      ∫ t in Set.Iic y, TauCeti.Probability.logNormalPDFReal (μ - (k.1 : ℝ) * σ ^ 2) v t := by
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Iic]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    by_cases ht0 : t ≤ 0
    · simp [Set.indicator_apply, not_lt.mpr ht0,
        TauCeti.Probability.logNormalPDFReal_of_nonpos ht0]
    · push Not at ht0
      simp only [Set.indicator_apply, Set.mem_Ioc, ht0, true_and, Set.mem_Iic]
  rw [hIic, setIntegral_Iic_logNormalPDFReal_eq_cdf _ hv y,
    TauCeti.Probability.cdf_logNormalMeasure_eq _ hv y, ite_eq_right (not_le.mpr hy),
    TauCeti.Probability.cdf_gaussianReal_zero_one]
  congr 2
  have hsqrt : Real.sqrt (2 * (v : ℝ)) = Real.sqrt 2 * σ := by
    change Real.sqrt (2 * σ ^ 2) = _; rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hσ.le]
  rw [hsqrt]; congr 1; field_simp [hσ.ne', Real.sqrt_pos.mpr zero_lt_two |>.ne']; ring

/-- Normalization `∑_{k=0}^N κ_k = 1` when `σ ≠ 0` and `α 0 = 1` (Eq. (37)). -/
theorem sum_logNormalApproxWeight_eq_one (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) {α : ℕ → ℝ}
    (hα0 : α 0 = 1) (N : ℕ) :
    ∑ k : Fin (N + 1), logNormalApproxWeight μ σ α N k = 1 := by
  let ν := logNormalInvMoment μ σ
  have hpos : (hankelInvMomentMatrix ν N).PosDef := by
    rw [hankelInvMomentMatrix_def]; exact posDef_hankelMatrix_logNormalInvMoment μ hσ (N + 1)
  have hsum : ∑ k : Fin (N + 1), logNormalApproxWeight μ σ α N k =
      ∑ k : Fin (N + 1), directMatchCoeff ν α N k * ν k.1 := by
    simp_rw [logNormalApproxWeight_def, Finset.sum_mul]
    rw [← sum_upper_triangle_eq N fun l k hkl ↦
      orthoCoord ν α l * hankelOrthoVec ν l ⟨k, Nat.lt_succ_of_le hkl⟩ * ν k]
    rw [directMatchCoeff_eq_sum_ortho hpos]
    simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image
        (Fin.castLE (Nat.succ_le_succ (Nat.lt_succ_iff.mp l.2))))) fun k _ hk ↦ by
        rw [hankelPadVec_apply_of_le _ (Nat.le_of_not_lt fun h ↦
          hk (Finset.mem_image.mpr ⟨⟨k.1, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)),
          mul_zero, zero_mul],
      Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective _ h]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [hankelPadVec_castLE, Fin.val_castLE]
  rw [hsum]
  simp_rw [mul_comm (directMatchCoeff ν α N _)]
  have hrow0 := congrFun (hankelInvMomentMatrix_mulVec_directMatchCoeff (α :=
    α) hpos) (0 : Fin (N + 1))
  simpa [Matrix.mulVec, dotProduct, hankelInvMomentMatrix_apply, hα0] using hrow0

/-- Asymptotic limit `F̃_N(y) → 1` as `y → ∞` for `0 < σ` and `α 0 = 1`. -/
theorem tendsto_logNormalApproxCDF_atTop (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {α : ℕ → ℝ}
    (hα0 : α 0 = 1) (N : ℕ) :
    Tendsto (logNormalApproxCDF μ σ α N) atTop (𝓝 1) := by
  rw [← sum_logNormalApproxWeight_eq_one μ hσ.ne' hα0 N, funext (logNormalApproxCDF_def μ σ α N)]
  have hterm (k : Fin (N + 1)) :
      Tendsto (fun y : ℝ ↦ logNormalApproxWeight μ σ α N k *
        cdf (gaussianReal 0 1) ((Real.log y + (k : ℕ) * σ ^ 2 - μ) / σ))
        atTop (𝓝 (logNormalApproxWeight μ σ α N k)) := by
    have harg : Tendsto (fun y : ℝ ↦ (Real.log y + (k : ℕ) * σ ^ 2 - μ) / σ) atTop atTop := by
      have h1 := tendsto_atTop_add_const_right atTop ((k : ℕ) * σ ^ 2) Real.tendsto_log_atTop
      have h2 := tendsto_atTop_add_const_right atTop (-μ) h1
      exact (h2.atTop_div_const hσ).congr fun y ↦ by ring
    have hlim := ((tendsto_cdf_atTop (gaussianReal 0 1)).comp harg).const_mul
      (logNormalApproxWeight μ σ α N k)
    simpa only [mul_one, Function.comp_apply] using hlim
  suffices h : ∀ s : Finset (Fin (N + 1)),
      Tendsto (fun y : ℝ ↦ ∑ k ∈ s, logNormalApproxWeight μ σ α N k *
        cdf (gaussianReal 0 1) ((Real.log y + (k : ℕ) * σ ^ 2 - μ) / σ))
        atTop (𝓝 (∑ k ∈ s, logNormalApproxWeight μ σ α N k)) from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hterm a).add ih

/-- At `N = 0`, `logNormalApproxCDF` reduces to the base lognormal CDF on `(0, ∞)`. -/
theorem logNormalApproxCDF_zero (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {α : ℕ → ℝ} (hα0 : α 0 = 1)
    {y : ℝ} (hy : 0 < y) :
    logNormalApproxCDF μ σ α 0 y =
      cdf (TauCeti.Probability.logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩) y := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := fun h ↦ hσ.ne' (sq_eq_zero_iff.mp (congrArg NNReal.toReal h))
  have hw0 : logNormalApproxWeight μ σ α 0 0 = 1 := by
    simpa using sum_logNormalApproxWeight_eq_one μ hσ.ne' hα0 0
  rw [logNormalApproxCDF_def, Fin.sum_univ_one, hw0,
    TauCeti.Probability.cdf_logNormalMeasure_eq _ hv y, ite_eq_right (not_le.mpr hy),
    TauCeti.Probability.cdf_gaussianReal_zero_one]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero, one_mul]
  congr 2
  have hsqrt : Real.sqrt (2 * (v : ℝ)) = Real.sqrt 2 * σ := by
    change Real.sqrt (2 * σ ^ 2) = _; rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hσ.le]
  rw [hsqrt]; congr 1; field_simp [hσ.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']

/-- Conditional outage probability approximation at threshold `y = 2 ^ R` (Eq. (38)). -/
theorem logNormalApproxCDF_two_rpow (μ σ : ℝ) (α : ℕ → ℝ) (N : ℕ) (R : ℝ) :
    logNormalApproxCDF μ σ α N ((2 : ℝ) ^ R) =
      ∑ k : Fin (N + 1), logNormalApproxWeight μ σ α N k *
        cdf (gaussianReal 0 1) ((Real.log 2 * R + (k : ℕ) * σ ^ 2 - μ) / σ) := by
  simp only [logNormalApproxCDF_def, Real.log_rpow zero_lt_two, mul_comm R (Real.log 2)]

/-- Mean of `ln(Y_{K,r}^D)` decomposes additively across the `SD` and `RD` phases (Eq. (40)). -/
theorem mean_log_coopShiftedSNRProd_eq_add {M K r : ℕ} (hrK : r ≤ K) (hKM : K ≤ M)
    {m : ℝ} {Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ}
    (hm : 0 < m) (hΩ_SD : ∀ l, 0 < Ω_SD l) (hlam_SD : ∀ l, |lam_SD l| < 1)
    (hΩ_RD : ∀ l, 0 < Ω_RD l) (hlam_RD : ∀ l, |lam_RD l| < 1) :
    ∫ p : (Fin M → ℝ) × (Fin M → ℝ), Real.log (coopShiftedSNRProd K r p.1 p.2)
        ∂((bealieuGammaMeasure m Ω_SD lam_SD).prod (bealieuGammaMeasure m Ω_RD lam_RD)) =
      logShiftedSNRMean m Ω_SD lam_SD r +
        logShiftedSNRMean m (Ω_RD ∘ shiftEmb hrK hKM) (lam_RD ∘ shiftEmb hrK hKM) (K - r) := by
  let μ₁ := bealieuGammaMeasure m Ω_SD lam_SD
  let μ₂ := bealieuGammaMeasure m Ω_RD lam_RD
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm hΩ_SD hlam_SD
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm hΩ_RD hlam_RD
  have hlaw₂ : HasLaw (fun γ_RD : Fin M → ℝ ↦ γ_RD ∘ shiftEmb hrK hKM)
      (bealieuGammaMeasure m (Ω_RD ∘ shiftEmb hrK hKM) (lam_RD ∘ shiftEmb hrK hKM)) μ₂ :=
    ⟨(measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).aemeasurable,
      bealieuGammaMeasure_map_precomp hm hΩ_RD hlam_RD (shiftEmb hrK hKM)⟩
  let f₁ : (Fin M → ℝ) → ℝ := fun γ_SD ↦ Real.log (shiftedSNRProd r γ_SD)
  let f₂ : (Fin M → ℝ) → ℝ := fun γ_RD ↦ Real.log (shiftedSNRProd (K - r) (γ_RD ∘ shiftEmb hrK hKM))
  have hf₁_int : Integrable f₁ μ₁ := integrable_log_shiftedSNRProd hm hΩ_SD hlam_SD r
  have hf₂_sub : Integrable (fun u ↦ Real.log (shiftedSNRProd (K - r) u))
      (μ₂.map fun γ_RD : Fin M → ℝ ↦ γ_RD ∘ shiftEmb hrK hKM) := by
    rw [hlaw₂.map_eq]
    exact integrable_log_shiftedSNRProd hm (fun i ↦ hΩ_RD _) (fun i ↦ hlam_RD _) (K - r)
  have hf₂_int : Integrable f₂ μ₂ :=
    (integrable_map_measure (Real.measurable_log.comp
      (measurable_shiftedSNRProd (K - r))).aestronglyMeasurable hlaw₂.aemeasurable).mp hf₂_sub
  have hcongr : ∫ p : (Fin M → ℝ) × (Fin M → ℝ), Real.log (coopShiftedSNRProd K r p.1 p.2)
        ∂(μ₁.prod μ₂) =
      ∫ p : (Fin M → ℝ) × (Fin M → ℝ), (f₁ p.1 + f₂ p.2) ∂(μ₁.prod μ₂) := by
    refine integral_congr_ae ((ae_pos_prod_bealieuGamma m Ω_SD lam_SD Ω_RD lam_RD).mono
      fun p ⟨h1, h2⟩ ↦ ?_)
    have hfilt : (Finset.univ.filter fun l : Fin M ↦ r ≤ (l : ℕ) ∧ (l : ℕ) < K) =
        Finset.univ.map (shiftEmb hrK hKM) := filter_Ico_eq_map_shiftEmb hrK hKM
    have hprod_eq : coopShiftedSNRProd K r p.1 p.2 =
        shiftedSNRProd r p.1 * shiftedSNRProd (K - r) (p.2 ∘ shiftEmb hrK hKM) := by
      rw [coopShiftedSNRProd_eq_mul_prod, shiftedSNRProd_def, hfilt]; simp [shiftedSNRProd_def]
    have hp1 : 0 < shiftedSNRProd r p.1 := by
      rw [shiftedSNRProd_def]; exact Finset.prod_pos fun l _ ↦ by linarith [h1 l]
    have hp2 : 0 < shiftedSNRProd (K - r) (p.2 ∘ shiftEmb hrK hKM) := by
      rw [shiftedSNRProd_def]
      exact Finset.prod_pos fun l _ ↦ by simp; linarith [h2 (shiftEmb hrK hKM l)]
    dsimp only [f₁, f₂]
    rw [hprod_eq, Real.log_mul hp1.ne' hp2.ne']
  have hint1 : Integrable (fun p : (Fin M → ℝ) × (Fin M → ℝ) ↦ f₁ p.1) (μ₁.prod μ₂) := by
    have h := hf₁_int.mul_prod (integrable_const (1 : ℝ) (μ := μ₂))
    simpa only [mul_one] using h
  have hint2 : Integrable (fun p : (Fin M → ℝ) × (Fin M → ℝ) ↦ f₂ p.2) (μ₁.prod μ₂) := by
    have h := (integrable_const (1 : ℝ) (μ := μ₁)).mul_prod hf₂_int
    simpa only [one_mul] using h
  rw [hcongr, integral_add hint1 hint2,
    MeasureTheory.integral_prod _ hint1, MeasureTheory.integral_prod _ hint2,
    logShiftedSNRMean_def, logShiftedSNRMean_def]
  simp only [integral_const, probReal_univ, one_smul]
  congr 1
  exact hlaw₂.integral_comp (f := fun u ↦ Real.log (shiftedSNRProd (K - r) u))
    (Real.measurable_log.comp (measurable_shiftedSNRProd (K - r))).aestronglyMeasurable

/-- Variance of `ln(Y_{K,r}^D)` decomposes additively across the `SD` and `RD` phases
(Eq. (41)). -/
theorem var_log_coopShiftedSNRProd_eq_add {M K r : ℕ} (hrK : r ≤ K) (hKM : K ≤ M)
    {m : ℝ} {Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ}
    (hm : 0 < m) (hΩ_SD : ∀ l, 0 < Ω_SD l) (hlam_SD : ∀ l, |lam_SD l| < 1)
    (hΩ_RD : ∀ l, 0 < Ω_RD l) (hlam_RD : ∀ l, |lam_RD l| < 1) :
    Var[fun p : (Fin M → ℝ) × (Fin M → ℝ) ↦ Real.log (coopShiftedSNRProd K r p.1 p.2);
        (bealieuGammaMeasure m Ω_SD lam_SD).prod (bealieuGammaMeasure m Ω_RD lam_RD)] =
      logShiftedSNRVar m Ω_SD lam_SD r +
        logShiftedSNRVar m (Ω_RD ∘ shiftEmb hrK hKM) (lam_RD ∘ shiftEmb hrK hKM) (K - r) := by
  let μ₁ := bealieuGammaMeasure m Ω_SD lam_SD
  let μ₂ := bealieuGammaMeasure m Ω_RD lam_RD
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm hΩ_SD hlam_SD
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm hΩ_RD hlam_RD
  have hlaw₂ : HasLaw (fun γ_RD : Fin M → ℝ ↦ γ_RD ∘ shiftEmb hrK hKM)
      (bealieuGammaMeasure m (Ω_RD ∘ shiftEmb hrK hKM) (lam_RD ∘ shiftEmb hrK hKM)) μ₂ :=
    ⟨(measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).aemeasurable,
      bealieuGammaMeasure_map_precomp hm hΩ_RD hlam_RD (shiftEmb hrK hKM)⟩
  let f₁ : (Fin M → ℝ) → ℝ := fun γ_SD ↦ Real.log (shiftedSNRProd r γ_SD)
  let f₂ : (Fin M → ℝ) → ℝ := fun γ_RD ↦ Real.log (shiftedSNRProd (K - r) (γ_RD ∘ shiftEmb hrK hKM))
  have hf₁_lp : MemLp f₁ 2 μ₁ := memLp_log_shiftedSNRProd_two hm hΩ_SD hlam_SD r
  have hf₂_sub : MemLp (fun u ↦ Real.log (shiftedSNRProd (K - r) u)) 2
      (μ₂.map fun γ_RD : Fin M → ℝ ↦ γ_RD ∘ shiftEmb hrK hKM) := by
    rw [hlaw₂.map_eq]
    exact memLp_log_shiftedSNRProd_two hm (fun i ↦ hΩ_RD _) (fun i ↦ hlam_RD _) (K - r)
  have hf₂_lp : MemLp f₂ 2 μ₂ :=
    (memLp_map_measure_iff (Real.measurable_log.comp
      (measurable_shiftedSNRProd (K - r))).aestronglyMeasurable hlaw₂.aemeasurable).mp hf₂_sub
  let g₁ : (Fin M → ℝ) × (Fin M → ℝ) → ℝ := fun p ↦ f₁ p.1
  let g₂ : (Fin M → ℝ) × (Fin M → ℝ) → ℝ := fun p ↦ f₂ p.2
  have hfst : (μ₁.prod μ₂).map Prod.fst = μ₁ := by rw [Measure.map_fst_prod]; simp
  have hsnd : (μ₁.prod μ₂).map Prod.snd = μ₂ := by rw [Measure.map_snd_prod]; simp
  have hg₁_lp : MemLp g₁ 2 (μ₁.prod μ₂) :=
    (memLp_map_measure_iff (by rw [hfst]; exact hf₁_lp.aestronglyMeasurable)
      measurable_fst.aemeasurable).mp (by rwa [hfst])
  have hg₂_lp : MemLp g₂ 2 (μ₁.prod μ₂) :=
    (memLp_map_measure_iff (by rw [hsnd]; exact hf₂_lp.aestronglyMeasurable)
      measurable_snd.aemeasurable).mp (by rwa [hsnd])
  have hcongr : Var[fun p : (Fin M → ℝ) × (Fin M → ℝ) ↦ Real.log (coopShiftedSNRProd K r p.1 p.2);
        μ₁.prod μ₂] = Var[g₁ + g₂; μ₁.prod μ₂] :=
    variance_congr ((ae_pos_prod_bealieuGamma m Ω_SD lam_SD Ω_RD lam_RD).mono fun p ⟨h1, h2⟩ ↦ by
      have hfilt : (Finset.univ.filter fun l : Fin M ↦ r ≤ (l : ℕ) ∧ (l : ℕ) < K) =
          Finset.univ.map (shiftEmb hrK hKM) := filter_Ico_eq_map_shiftEmb hrK hKM
      have hprod_eq : coopShiftedSNRProd K r p.1 p.2 =
          shiftedSNRProd r p.1 * shiftedSNRProd (K - r) (p.2 ∘ shiftEmb hrK hKM) := by
        rw [coopShiftedSNRProd_eq_mul_prod, shiftedSNRProd_def, hfilt]; simp [shiftedSNRProd_def]
      have hp1 : 0 < shiftedSNRProd r p.1 := by
        rw [shiftedSNRProd_def]; exact Finset.prod_pos fun l _ ↦ by linarith [h1 l]
      have hp2 : 0 < shiftedSNRProd (K - r) (p.2 ∘ shiftEmb hrK hKM) := by
        rw [shiftedSNRProd_def]
        exact Finset.prod_pos fun l _ ↦ by simp; linarith [h2 (shiftEmb hrK hKM l)]
      simp only [Pi.add_apply, g₁, g₂, f₁, f₂]
      rw [hprod_eq, Real.log_mul hp1.ne' hp2.ne'])
  have hcov0 : cov[g₁, g₂; μ₁.prod μ₂] = 0 := by
    rw [covariance_eq_sub hg₁_lp hg₂_lp]
    have h1 := hf₁_lp.integrable one_le_two
    have h2 := hf₂_lp.integrable one_le_two
    have _ : Integrable (fun p : (Fin M → ℝ) × (Fin M → ℝ) ↦ f₁ p.1 * f₂ p.2) (μ₁.prod μ₂) :=
      h1.mul_prod h2
    have h1p : Integrable g₁ (μ₁.prod μ₂) := hg₁_lp.integrable one_le_two
    have h2p : Integrable g₂ (μ₁.prod μ₂) := hg₂_lp.integrable one_le_two
    change (∫ p, f₁ p.1 * f₂ p.2 ∂(μ₁.prod μ₂)) -
      (∫ p, f₁ p.1 ∂(μ₁.prod μ₂)) * (∫ p, f₂ p.2 ∂(μ₁.prod μ₂)) = 0
    rw [MeasureTheory.integral_prod_mul f₁ f₂,
      MeasureTheory.integral_prod (fun p : (Fin M → ℝ) × (Fin M → ℝ) ↦ f₁ p.1) h1p,
      MeasureTheory.integral_prod (fun p : (Fin M → ℝ) × (Fin M → ℝ) ↦ f₂ p.2) h2p]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  have hvar2 : Var[f₂; μ₂] =
      logShiftedSNRVar m (Ω_RD ∘ shiftEmb hrK hKM) (lam_RD ∘ shiftEmb hrK hKM) (K - r) := by
    rw [logShiftedSNRVar_def]
    exact variance_comp_of_map_eq (X := fun u ↦ Real.log (shiftedSNRProd (K - r) u))
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _) hlaw₂.map_eq
      (Real.measurable_log.comp (measurable_shiftedSNRProd (K - r))).aemeasurable
  rw [hcongr, ← covariance_self (hg₁_lp.add hg₂_lp).aemeasurable,
    covariance_add_left hg₁_lp hg₂_lp (hg₁_lp.add hg₂_lp),
    covariance_add_right hg₁_lp hg₁_lp hg₂_lp,
    covariance_add_right hg₂_lp hg₁_lp hg₂_lp,
    covariance_comm g₂ g₁, hcov0, covariance_self hg₁_lp.aemeasurable,
    covariance_self hg₂_lp.aemeasurable]
  change Var[f₁ ∘ Prod.fst; μ₁.prod μ₂] + 0 + (0 + Var[f₂ ∘ Prod.snd; μ₁.prod μ₂]) = _
  rw [variance_comp_of_map_eq measurable_fst hfst hf₁_lp.aemeasurable,
    variance_comp_of_map_eq measurable_snd hsnd hf₂_lp.aemeasurable,
    logShiftedSNRVar_def, hvar2]
  ring

/-- Approximated CDF of `Y_{K,r}^D` with composite log-mean `μ₁ + μ₂` and log-variance
`σ₁² + σ₂²` (Eq. (42)). -/
theorem coopLogNormalApproxCDF_eq (μ₁ μ₂ σ₁ σ₂ : ℝ) (α : ℕ → ℝ) (N : ℕ) (y : ℝ) :
    logNormalApproxCDF (μ₁ + μ₂) (Real.sqrt (σ₁ ^ 2 + σ₂ ^ 2)) α N y =
      ∑ k : Fin (N + 1), logNormalApproxWeight (μ₁ + μ₂) (Real.sqrt (σ₁ ^ 2 + σ₂ ^ 2)) α N k *
        cdf (gaussianReal 0 1)
          ((Real.log y + (k : ℕ) * (σ₁ ^ 2 + σ₂ ^ 2) - (μ₁ + μ₂)) /
            Real.sqrt (σ₁ ^ 2 + σ₂ ^ 2)) := by
  rw [logNormalApproxCDF_def, Real.sq_sqrt (by positivity)]

end Papers.arxiv_2209_10946
end
