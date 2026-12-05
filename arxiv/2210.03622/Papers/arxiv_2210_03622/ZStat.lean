/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Lambardi di San Miniato,
   "Bias-reduced estimation of mean absolute deviation around the median", arXiv:2210.03622
   (v1), https://arxiv.org/abs/2210.03622, DOI: https://doi.org/10.2139/ssrn.4308385. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2210_03622.Defs

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.CentralLimitTheorem

/-!
# Asymptotic Normality of Standardized MAD Statistics and Concrete Linear-Model Witness

This module formalizes the asymptotic normality of the standardized statistics
$Z = (G / \gamma - 1) / \sqrt{v / n}$ from Sections 2–3 (`main.tex:111, 154`) of Michele
Lambardi di San Miniato, *"Bias-reduced estimation of mean absolute deviation around the median"*
(`arXiv:2210.03622v1`), for the oracle estimator $\bar{\gamma}$, the plug-in estimator
$\hat{\gamma}$, the exact bias-reduced estimator $\tilde{\gamma}$, and the empirical bias-reduced
estimator $\check{\gamma}$, together with a non-degenerate two-dimensional
$\mathrm{Laplace}(0, 1)$ linear-model joint-satisfiability witness with an explicit measurable
global $\ell_1$-minimizer, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2210.03622».madZStat_oracleMad_tendstoInDistribution`: central limit theorem
  for the standardized oracle MAD estimator $\bar{\gamma}_n$.
- `Papers.«arxiv-2210.03622».madZStat_tendstoInDistribution_of_sub_oracleMad`: Slutsky transfer
  of asymptotic normality for `madZStat` under an $o_p(n^{-1/2})$ perturbation.
- `Papers.«arxiv-2210.03622».isLittleOInProb_neg_half_of_tight_div_n`: any discrepancy of order
  $O_p(n^{-1})$ is $o_p(n^{-1/2})$.
- `Papers.«arxiv-2210.03622».madZStat_of_degfreed_tendstoInDistribution`,
  `Papers.«arxiv-2210.03622».madZStat_biasReducedMad_tendstoInDistribution_of_expansion`,
  `Papers.«arxiv-2210.03622».madZStat_empiricalBiasReducedMad_tendstoInDistribution_of_expansion`:
  asymptotic standard normality of `madZStat` for $\hat{\gamma}_n$, $\tilde{\gamma}_n$, and
  $\check{\gamma}_n$.
- `Papers.«arxiv-2210.03622».exists_linearModel_mad_witness`: concrete non-degenerate
  two-dimensional $\mathrm{Laplace}(0, 1)$ witness ($p = 2$, $\gamma = 2$, $\beta = (1, -1)$,
  $D_0 = I_2$) with an explicit measurable global $\ell_1$-minimizer and a non-constant
  consistent density estimator $\hat{f}(0)$.
-/

public section

namespace Papers.arxiv_2210_03622

open scoped Real InnerProductSpace NNReal ENNReal Topology
open Filter MeasureTheory ProbabilityTheory

/-! ### Private helper lemmas for stochastic orders and measurability -/

private lemma rpow_neg_half_eq_inv_sqrt {n : ℕ} :
    (n : ℝ) ^ (-1 / 2 : ℝ) = (Real.sqrt (n : ℝ))⁻¹ := by
  rw [neg_div, Real.rpow_neg (Nat.cast_nonneg n), ← Real.sqrt_eq_rpow]

private lemma isLittleOInProb_of_tendsto_div_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} {a : ℕ → ℝ} (ha : Tendsto (fun n : ℕ ↦ a n / (n : ℝ) ^ α) atTop (𝓝 0)) :
    IsLittleOInProb P α (fun n _ ↦ a n) := by
  rw [isLittleOInProb_def]
  intro ε hε
  have hlt : ∀ᶠ n : ℕ in atTop, |a n / (n : ℝ) ^ α| < ε := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha ε hε
    rw [eventually_atTop]
    exact ⟨N, fun n hn ↦ by simpa only [Real.dist_eq, sub_zero] using hN n hn⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hlt] with n hn
  have hempty : {ω : Ω | ε < |a n / (n : ℝ) ^ α|} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h ↦ not_lt_of_ge hn.le h
  rw [hempty, measureReal_empty]

private lemma isLittleOInProb_neg_half_of_neg_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → ℝ}
    (hX : IsLittleOInProb P (-1) X) :
    IsLittleOInProb P (-1 / 2) X := by
  rw [isLittleOInProb_def] at hX ⊢
  intro ε hε
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (hX ε hε)
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    simpa using Real.sqrt_le_sqrt hn1
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := lt_of_lt_of_le one_pos hsq1
  have hle : |X n ω / (n : ℝ) ^ (-1 / 2 : ℝ)| ≤ |X n ω / (n : ℝ) ^ (-1 : ℝ)| := by
    rw [rpow_neg_half_eq_inv_sqrt, Real.rpow_neg_one, div_inv_eq_mul, div_inv_eq_mul,
      abs_mul, abs_mul, abs_of_pos hsq_pos, abs_of_pos (lt_of_lt_of_le one_pos hn1)]
    have hsq_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg n)
      nlinarith
    exact mul_le_mul_of_nonneg_left hsq_le_n (abs_nonneg _)
  exact lt_of_lt_of_le hω hle

private lemma isTightInProb_const_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Q : ℕ → Ω → ℝ} (c : ℝ) (hQ : IsTightInProb P Q) :
    IsTightInProb P (fun n ω ↦ c - Q n ω) := by
  rw [isTightInProb_def] at hQ ⊢
  intro ε hε
  obtain ⟨M, hM_pos, hMQ⟩ := hQ ε hε
  refine ⟨|c| + M, by positivity, ?_⟩
  filter_upwards [hMQ] with n hn
  refine (measureReal_mono fun ω hω ↦ ?_).trans hn
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  have htri : |c - Q n ω| ≤ |c| + |Q n ω| := abs_sub c (Q n ω)
  linarith

private lemma aemeasurable_madZStat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (n : ℕ) (γ v : ℝ) {G : Ω → ℝ} (hG : AEMeasurable G P) :
    AEMeasurable (fun ω ↦ madZStat n γ v (G ω)) P := by
  have hcont : Continuous (fun g : ℝ ↦ madZStat n γ v g) := by
    have hfun : (fun g : ℝ ↦ madZStat n γ v g) =
        fun g ↦ (g / γ - 1) / Real.sqrt (v / (n : ℝ)) := by
      ext g; exact madZStat_def n γ v g
    rw [hfun]
    fun_prop
  exact hcont.measurable.comp_aemeasurable hG

/-! ### Part 1: Asymptotic normality of `madZStat` (`main.tex:111, 154`) -/

/-- Central limit theorem for the standardized oracle MAD estimator:
under the linear model `Y_i = ⟪x_i, β⟫ + γ ε_i` with `γ > 0` and i.i.d. errors satisfying
`E|ε_0| = 1` and `V|ε_0| = v > 0`, `madZStat n γ v (oracleMad ...)` converges in distribution
to `N(0, 1)`. -/
theorem madZStat_oracleMad_tendstoInDistribution
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {p : ℕ}
    (x : ℕ → EuclideanSpace ℝ (Fin p)) (β : EuclideanSpace ℝ (Fin p))
    {γ v : ℝ} (hγ : 0 < γ) (hv : 0 < v)
    {ε : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hε_meas : ∀ i, Measurable (ε i))
    (hindep : iIndepFun ε P)
    (hident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hmean : ∫ ω, |ε 0 ω| ∂P = 1)
    (hmem2 : MemLp (fun ω ↦ |ε 0 ω|) 2 P)
    (hvar : variance (fun ω ↦ |ε 0 ω|) P = v)
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n ω ↦ madZStat n γ v (oracleMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') β ω))
      atTop Z (fun _ ↦ P) P' := by
  let X : ℕ → Ω → ℝ := fun i ω ↦ (|ε i ω| - 1) / Real.sqrt v
  have hφ : Measurable (fun y : ℝ ↦ (|y| - 1) / Real.sqrt v) := by fun_prop
  have hX_indep : iIndepFun X P := hindep.comp (fun _ y ↦ (|y| - 1) / Real.sqrt v) (fun _ ↦ hφ)
  have hX_ident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦ (hident i).comp hφ
  have habs_int : Integrable (fun ω ↦ |ε 0 ω|) P :=
    memLp_one_iff_integrable.mp (hmem2.mono_exponent (by norm_num))
  have hX_mean : ∫ ω, X 0 ω ∂P = 0 := by
    change ∫ ω, (|ε 0 ω| - 1) / Real.sqrt v ∂P = 0
    rw [integral_div, integral_sub habs_int (integrable_const 1), hmean]
    simp
  have hX_sq : ∫ ω, (X 0 ^ 2) ω ∂P = 1 := by
    have hfun : (X 0 ^ 2 : Ω → ℝ) = fun ω ↦ (|ε 0 ω| - ∫ ω', |ε 0 ω'| ∂P) ^ 2 / v := by
      ext ω
      simp only [Pi.pow_apply, X, hmean, div_pow, Real.sq_sqrt hv.le]
    have habs0 : AEMeasurable (fun ω ↦ |ε 0 ω|) P :=
      (continuous_abs.measurable.comp (hε_meas 0)).aemeasurable
    rw [hfun, integral_div, ← variance_eq_integral habs0, hvar, div_self hv.ne']
  have hclt : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, X k ω)
      atTop Z (fun _ ↦ P) P' :=
    ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum hZ hX_mean hX_sq hX_indep hX_ident
  have hY_meas : ∀ n : ℕ, AEMeasurable
      (fun ω ↦ madZStat n γ v (oracleMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') β ω)) P := by
    intro n
    refine aemeasurable_madZStat n γ v ?_
    have hfun : (fun ω ↦ oracleMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') β ω) =
        fun ω ↦ γ * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |ε i ω|) := by
      ext ω
      exact oracleMad_eq_linearModel n x β hγ.le ε ω
    change AEMeasurable (fun ω ↦ oracleMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') β ω) P
    rw [hfun]
    exact (((Finset.measurable_sum _ fun i _ ↦
      continuous_abs.measurable.comp (hε_meas i)).const_mul _).const_mul γ).aemeasurable
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hclt hY_meas ?_
  intro δ hδ
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn |> Nat.pos_of_ne_zero)
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hv_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have heq : ∀ ω, madZStat n γ v (oracleMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') β ω) =
      (Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, X k ω := by
    intro ω
    rw [oracleMad_eq_linearModel n x β hγ.le ε ω, madZStat_def,
      mul_div_cancel_left₀ _ hγ.ne', Real.sqrt_div hv.le]
    have hsum : (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |ε k ω| - 1 =
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (|ε k ω| - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        mul_sub, inv_mul_cancel₀ hn_pos.ne']
    rw [hsum]
    have hXsum : ∑ k ∈ Finset.range n, X k ω =
        (∑ k ∈ Finset.range n, (|ε k ω| - 1)) / Real.sqrt v := by
      simp only [X, ← Finset.sum_div]
    rw [hXsum]
    field_simp [hn_pos.ne', hsq_pos.ne', hv_pos.ne']
    rw [Real.sq_sqrt hn_pos.le]
    ring
  have hempty : {ω | δ ≤ dist
      (madZStat n γ v (oracleMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') β ω))
      ((Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, X k ω)} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, heq ω, dist_self] at hω
    linarith
  rw [hempty, measureReal_empty]

/-- Slutsky transfer for `madZStat`: if `madZStat n γ v (G₀ n)` converges in distribution to `Z`
and `G n - G₀ n = o_p(n^{-1/2})`, then `madZStat n γ v (G n)` also converges in distribution
to `Z`. -/
theorem madZStat_tendstoInDistribution_of_sub_oracleMad
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {γ v : ℝ} (hγ : 0 < γ) (hv : 0 < v)
    {G G₀ : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hG₀ : TendstoInDistribution (fun n ω ↦ madZStat n γ v (G₀ n ω)) atTop Z (fun _ ↦ P) P')
    (hG_meas : ∀ n, AEMeasurable (G n) P)
    (hdiff : IsLittleOInProb P (-1 / 2) (fun n ω ↦ G n ω - G₀ n ω)) :
    TendstoInDistribution (fun n ω ↦ madZStat n γ v (G n ω)) atTop Z (fun _ ↦ P) P' := by
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hG₀
    (fun n ↦ aemeasurable_madZStat n γ v (hG_meas n)) ?_
  intro ε hε
  have hc_pos : 0 < γ * Real.sqrt v := mul_pos hγ (Real.sqrt_pos.mpr hv)
  have hge := (isLittleOInProb_iff_ge.mp hdiff) (ε * (γ * Real.sqrt v)) (mul_pos hε hc_pos)
  refine hge.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn |> Nat.pos_of_ne_zero)
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hv_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, Real.dist_eq]
  have hsub : madZStat n γ v (G n ω) - madZStat n γ v (G₀ n ω) =
      ((G n ω - G₀ n ω) / (n : ℝ) ^ (-1 / 2 : ℝ)) / (γ * Real.sqrt v) := by
    rw [madZStat_def, madZStat_def, rpow_neg_half_eq_inv_sqrt, div_inv_eq_mul,
      Real.sqrt_div hv.le]
    field_simp [hγ.ne', hv_pos.ne', hsq_pos.ne']
    ring
  rw [hsub, abs_div (a := (G n ω - G₀ n ω) / (n : ℝ) ^ (-1 / 2 : ℝ)), abs_of_pos hc_pos,
    le_div_iff₀ hc_pos]

/-- Any sequence `D_n` satisfying `D_n - c * (Q_n / n) = o_p(n⁻¹)` with `Q_n` tight is
automatically `o_p(n^{-1/2})`. -/
theorem isLittleOInProb_neg_half_of_tight_div_n
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {D Q : ℕ → Ω → ℝ} {c : ℝ}
    (hQ : IsTightInProb P Q)
    (hD : IsLittleOInProb P (-1) (fun n ω ↦ D n ω - c * (Q n ω / (n : ℝ)))) :
    IsLittleOInProb P (-1 / 2) D := by
  have hD_half : IsLittleOInProb P (-1 / 2) (fun n ω ↦ D n ω - c * (Q n ω / (n : ℝ))) :=
    isLittleOInProb_neg_half_of_neg_one hD
  have hinv_half : IsLittleOInProb P (-1 / 2) (fun n (_ : Ω) ↦ (n : ℝ)⁻¹) := by
    refine isLittleOInProb_of_tendsto_div_rpow ?_
    have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    refine (tendsto_inv_atTop_zero.comp hsq).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn |> Nat.pos_of_ne_zero)
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    simp only [Function.comp_apply, rpow_neg_half_eq_inv_sqrt, div_inv_eq_mul]
    field_simp [hn_pos.ne', hsq_pos.ne']
    rw [Real.sq_sqrt hn_pos.le]
  have hQ_div : IsLittleOInProb P (-1 / 2) (fun n ω ↦ c * (Q n ω / (n : ℝ))) := by
    have h1 := (hQ.mul_isLittleOInProb hinv_half).const_mul c
    have hfun : (fun n ω ↦ c * (Q n ω * (n : ℝ)⁻¹)) = fun n ω ↦ c * (Q n ω / (n : ℝ)) := by
      ext n ω; rw [div_eq_mul_inv]
    rwa [hfun] at h1
  have hsum := hD_half.add hQ_div
  have hfun : (fun n ω ↦ (D n ω - c * (Q n ω / (n : ℝ))) + c * (Q n ω / (n : ℝ))) = D := by
    ext n ω; ring
  rwa [hfun] at hsum

/-- Asymptotic normality of `madZStat` for the plug-in MAD estimator `γ̂_n` from the
degrees-of-freedom expansion. -/
theorem madZStat_of_degfreed_tendstoInDistribution
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {γ v f0 : ℝ} (hγ : 0 < γ) (hv : 0 < v)
    {γHat γBar Q : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hγBar : TendstoInDistribution (fun n ω ↦ madZStat n γ v (γBar n ω)) atTop Z (fun _ ↦ P) P')
    (hQ : IsTightInProb P Q)
    (hγHat_meas : ∀ n, AEMeasurable (γHat n) P)
    (hdeg : IsLittleOInProb P (-1) (fun n ω ↦
      (γHat n ω - γBar n ω) + γ * ((Q n ω / (n : ℝ)) / (4 * f0)))) :
    TendstoInDistribution (fun n ω ↦ madZStat n γ v (γHat n ω)) atTop Z (fun _ ↦ P) P' := by
  have hdiff : IsLittleOInProb P (-1 / 2) (fun n ω ↦ γHat n ω - γBar n ω) := by
    refine isLittleOInProb_neg_half_of_tight_div_n (c := -(γ / (4 * f0))) hQ ?_
    have hfun : (fun n ω ↦ (γHat n ω - γBar n ω) - -(γ / (4 * f0)) * (Q n ω / (n : ℝ))) =
        fun n ω ↦ (γHat n ω - γBar n ω) + γ * ((Q n ω / (n : ℝ)) / (4 * f0)) := by
      ext n ω; ring
    rwa [hfun]
  exact madZStat_tendstoInDistribution_of_sub_oracleMad hγ hv hγBar hγHat_meas hdiff

/-- Asymptotic normality of `madZStat` for the exact bias-reduced MAD estimator `γ̃_n` from its
`o_p(n⁻¹)` stochastic expansion. -/
theorem madZStat_biasReducedMad_tendstoInDistribution_of_expansion
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {p : ℕ}
    {γ v f0 : ℝ} (hγ : 0 < γ) (hv : 0 < v)
    {γHat γBar Q : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hγBar : TendstoInDistribution (fun n ω ↦ madZStat n γ v (γBar n ω)) atTop Z (fun _ ↦ P) P')
    (hQ : IsTightInProb P Q)
    (hγHat_meas : ∀ n, AEMeasurable (γHat n) P)
    (hexp : IsLittleOInProb P (-1) (fun n ω ↦
      (biasReducedMad p n f0 (γHat n ω) - γBar n ω) -
        (γ / (4 * (n : ℝ) * f0)) * ((p : ℝ) - Q n ω))) :
    TendstoInDistribution (fun n ω ↦ madZStat n γ v (biasReducedMad p n f0 (γHat n ω)))
      atTop Z (fun _ ↦ P) P' := by
  have hmeas : ∀ n, AEMeasurable (fun ω ↦ biasReducedMad p n f0 (γHat n ω)) P := fun n ↦ by
    have hfun : (fun ω ↦ biasReducedMad p n f0 (γHat n ω)) =
        fun ω ↦ γHat n ω / (1 - biasCorrection p n f0) := by
      ext ω; exact biasReducedMad_def p n f0 (γHat n ω)
    rw [hfun]
    exact (hγHat_meas n).div_const _
  have hdiff : IsLittleOInProb P (-1 / 2)
      (fun n ω ↦ biasReducedMad p n f0 (γHat n ω) - γBar n ω) := by
    refine isLittleOInProb_neg_half_of_tight_div_n (c := γ / (4 * f0))
      (isTightInProb_const_sub (p : ℝ) hQ) ?_
    have hfun : (fun n ω ↦ (biasReducedMad p n f0 (γHat n ω) - γBar n ω) -
          (γ / (4 * f0)) * (((p : ℝ) - Q n ω) / (n : ℝ))) =
        fun n ω ↦ (biasReducedMad p n f0 (γHat n ω) - γBar n ω) -
          (γ / (4 * (n : ℝ) * f0)) * ((p : ℝ) - Q n ω) := by
      ext n ω
      have halg : (γ / (4 * f0)) * (((p : ℝ) - Q n ω) / (n : ℝ)) =
          (γ / (4 * (n : ℝ) * f0)) * ((p : ℝ) - Q n ω) := by
        simp only [div_eq_mul_inv, mul_inv]
        ring
      rw [halg]
    rwa [hfun]
  exact madZStat_tendstoInDistribution_of_sub_oracleMad hγ hv hγBar hmeas hdiff

/-- Asymptotic normality of `madZStat` for the empirical bias-reduced MAD estimator `γ̌_n` from
its `o_p(n⁻¹)` stochastic expansion. -/
theorem madZStat_empiricalBiasReducedMad_tendstoInDistribution_of_expansion
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {p : ℕ}
    {γ v f0 : ℝ} (hγ : 0 < γ) (hv : 0 < v)
    {γHat γBar Q fHat0 : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hγBar : TendstoInDistribution (fun n ω ↦ madZStat n γ v (γBar n ω)) atTop Z (fun _ ↦ P) P')
    (hQ : IsTightInProb P Q)
    (hγHat_meas : ∀ n, AEMeasurable (γHat n) P)
    (hfHat_meas : ∀ n, AEMeasurable (fHat0 n) P)
    (hexp : IsLittleOInProb P (-1) (fun n ω ↦
      (empiricalBiasReducedMad p n (fHat0 n ω) (γHat n ω) - γBar n ω) -
        (γ / (4 * (n : ℝ) * f0)) * ((p : ℝ) - Q n ω))) :
    TendstoInDistribution
      (fun n ω ↦ madZStat n γ v (empiricalBiasReducedMad p n (fHat0 n ω) (γHat n ω)))
      atTop Z (fun _ ↦ P) P' := by
  have hmeas : ∀ n, AEMeasurable
      (fun ω ↦ empiricalBiasReducedMad p n (fHat0 n ω) (γHat n ω)) P := fun n ↦ by
    have hfun : (fun ω ↦ empiricalBiasReducedMad p n (fHat0 n ω) (γHat n ω)) =
        fun ω ↦ γHat n ω / (1 - ((p : ℝ) / (n : ℝ)) / (4 * fHat0 n ω)) := by
      ext ω
      rw [empiricalBiasReducedMad_def, empiricalBiasCorrection_def]
    rw [hfun]
    have hden : AEMeasurable (fun ω ↦ 1 - ((p : ℝ) / (n : ℝ)) / (4 * fHat0 n ω)) P :=
      aemeasurable_const.sub (aemeasurable_const.div ((hfHat_meas n).const_mul 4))
    exact (hγHat_meas n).div hden
  have hdiff : IsLittleOInProb P (-1 / 2)
      (fun n ω ↦ empiricalBiasReducedMad p n (fHat0 n ω) (γHat n ω) - γBar n ω) := by
    refine isLittleOInProb_neg_half_of_tight_div_n (c := γ / (4 * f0))
      (isTightInProb_const_sub (p : ℝ) hQ) ?_
    have hfun : (fun n ω ↦
          (empiricalBiasReducedMad p n (fHat0 n ω) (γHat n ω) - γBar n ω) -
            (γ / (4 * f0)) * (((p : ℝ) - Q n ω) / (n : ℝ))) =
        fun n ω ↦ (empiricalBiasReducedMad p n (fHat0 n ω) (γHat n ω) - γBar n ω) -
          (γ / (4 * (n : ℝ) * f0)) * ((p : ℝ) - Q n ω) := by
      ext n ω
      have halg : (γ / (4 * f0)) * (((p : ℝ) - Q n ω) / (n : ℝ)) =
          (γ / (4 * (n : ℝ) * f0)) * ((p : ℝ) - Q n ω) := by
        simp only [div_eq_mul_inv, mul_inv]
        ring
      rw [halg]
    rwa [hfun]
  exact madZStat_tendstoInDistribution_of_sub_oracleMad hγ hv hγBar hmeas hdiff

/-! ### Part 2: Explicit measurable 1D `ℓ₁`-minimizer and concrete joint-satisfiability witness -/

private noncomputable def chooseMinList (g : ℝ → ℝ) : List ℝ → ℝ
  | [] => 0
  | [x] => x
  | x :: xs =>
    let m := chooseMinList g xs
    if g x ≤ g m then x else m

private lemma chooseMinList_le (g : ℝ → ℝ) :
    ∀ (l : List ℝ) (x : ℝ), x ∈ l → g (chooseMinList g l) ≤ g x
  | [], _, hx => by cases hx
  | [y], x, hx => by
    simp only [List.mem_singleton] at hx
    subst hx
    exact le_rfl
  | y :: z :: zs, x, hx => by
    have ih := chooseMinList_le g (z :: zs)
    simp only [chooseMinList]
    set m := chooseMinList g (z :: zs)
    split_ifs with h
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_rfl
      · exact h.trans (ih x hx')
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact (lt_of_not_ge h).le
      · exact ih x hx'

private lemma measurable_chooseMinList {Ω : Type*} [MeasurableSpace Ω]
    (g : Ω → ℝ → ℝ)
    (hg : ∀ f : Ω → ℝ, Measurable f → Measurable (fun ω ↦ g ω (f ω))) :
    ∀ (l : List (Ω → ℝ)), (∀ f ∈ l, Measurable f) →
      Measurable (fun ω ↦ chooseMinList (g ω) (l.map fun f ↦ f ω))
  | [], _ => by
    simp [chooseMinList]
  | [f], hl => by
    simpa [chooseMinList] using hl f (List.mem_singleton_self f)
  | f :: f' :: fs, hl => by
    have hf : Measurable f := hl f (List.mem_cons_self ..)
    have hm : Measurable (fun ω ↦ chooseMinList (g ω) ((f' :: fs).map fun h ↦ h ω)) :=
      measurable_chooseMinList g hg (f' :: fs) fun h hh ↦ hl h (List.mem_cons_of_mem f hh)
    have hset : MeasurableSet
        {ω | g ω (f ω) ≤ g ω (chooseMinList (g ω) ((f' :: fs).map fun h ↦ h ω))} :=
      measurableSet_le (hg f hf) (hg _ hm)
    have hfun : (fun ω ↦ chooseMinList (g ω) ((f :: f' :: fs).map fun h ↦ h ω)) =
        fun ω ↦ if g ω (f ω) ≤ g ω (chooseMinList (g ω) ((f' :: fs).map fun h ↦ h ω)) then
          f ω else chooseMinList (g ω) ((f' :: fs).map fun h ↦ h ω) := by
      ext ω; rfl
    rw [hfun]
    exact Measurable.ite hset hf hm

private lemma exists_l1_min_in_finset (s : Finset ℕ) (hs : s.Nonempty) (a : ℕ → ℝ) (t : ℝ) :
    ∃ j ∈ s, ∑ i ∈ s, |a i - a j| ≤ ∑ i ∈ s, |a i - t| := by
  let sLe : Finset ℕ := s.filter (fun i ↦ a i ≤ t)
  let sGt : Finset ℕ := s.filter (fun i ↦ t < a i)
  have hdisj : Disjoint sLe sGt := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [sLe, sGt, Finset.mem_filter] at hi1 hi2
    linarith
  have hunion : sLe ∪ sGt = s := by
    ext i
    simp only [sLe, sGt, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    · intro hi
      rcases le_or_gt (a i) t with h | h
      · exact Or.inl ⟨hi, h⟩
      · exact Or.inr ⟨hi, h⟩
  by_cases hcard : sGt.card ≤ sLe.card
  · have hsLe_ne : sLe.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hcard0 : sGt.card = 0 := Nat.eq_zero_of_le_zero (by simpa [hempty] using hcard)
      have hsGt_e : sGt = ∅ := Finset.card_eq_zero.mp hcard0
      have hs_e : s = ∅ := by rw [← hunion, hempty, hsGt_e]; simp
      exact hs.ne_empty hs_e
    obtain ⟨j, hj_mem, hj_max⟩ := Finset.exists_max_image sLe a hsLe_ne
    have hj_s : j ∈ s := (Finset.mem_filter.mp hj_mem).1
    have hj_le : a j ≤ t := (Finset.mem_filter.mp hj_mem).2
    refine ⟨j, hj_s, ?_⟩
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_union hdisj]
    have hsum_le : ∑ i ∈ sLe, |a i - a j| =
        (∑ i ∈ sLe, |a i - t|) - (sLe.card : ℝ) * (t - a j) := by
      have hpt : ∀ i ∈ sLe, |a i - a j| = |a i - t| - (t - a j) := by
        intro i hi
        have hai_le_j : a i ≤ a j := hj_max i hi
        have hai_le_t : a i ≤ t := (Finset.mem_filter.mp hi).2
        rw [abs_of_nonpos (sub_nonpos.mpr hai_le_j), abs_of_nonpos (sub_nonpos.mpr hai_le_t)]
        ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hsum_gt : ∑ i ∈ sGt, |a i - a j| =
        (∑ i ∈ sGt, |a i - t|) + (sGt.card : ℝ) * (t - a j) := by
      have hpt : ∀ i ∈ sGt, |a i - a j| = |a i - t| + (t - a j) := by
        intro i hi
        have ht_lt : t < a i := (Finset.mem_filter.mp hi).2
        have hj_lt : a j < a i := lt_of_le_of_lt hj_le ht_lt
        rw [abs_of_pos (sub_pos.mpr hj_lt), abs_of_pos (sub_pos.mpr ht_lt)]
        ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcard_r : (sGt.card : ℝ) ≤ (sLe.card : ℝ) := by exact_mod_cast hcard
    rw [hsum_le, hsum_gt]
    nlinarith
  · push Not at hcard
    have hsGt_ne : sGt.Nonempty := Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hcard)
    obtain ⟨j, hj_mem, hj_min⟩ := Finset.exists_min_image sGt a hsGt_ne
    have hj_s : j ∈ s := (Finset.mem_filter.mp hj_mem).1
    have hj_gt : t < a j := (Finset.mem_filter.mp hj_mem).2
    refine ⟨j, hj_s, ?_⟩
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_union hdisj]
    have hsum_le : ∑ i ∈ sLe, |a i - a j| =
        (∑ i ∈ sLe, |a i - t|) + (sLe.card : ℝ) * (a j - t) := by
      have hpt : ∀ i ∈ sLe, |a i - a j| = |a i - t| + (a j - t) := by
        intro i hi
        have hai_le_t : a i ≤ t := (Finset.mem_filter.mp hi).2
        have hai_lt_j : a i < a j := lt_of_le_of_lt hai_le_t hj_gt
        rw [abs_of_neg (sub_neg.mpr hai_lt_j), abs_of_nonpos (sub_nonpos.mpr hai_le_t)]
        ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hsum_gt : ∑ i ∈ sGt, |a i - a j| =
        (∑ i ∈ sGt, |a i - t|) - (sGt.card : ℝ) * (a j - t) := by
      have hpt : ∀ i ∈ sGt, |a i - a j| = |a i - t| - (a j - t) := by
        intro i hi
        have ht_lt : t < a i := (Finset.mem_filter.mp hi).2
        have hj_le_i : a j ≤ a i := hj_min i hi
        rw [abs_of_nonneg (sub_nonneg.mpr hj_le_i), abs_of_pos (sub_pos.mpr ht_lt)]
        ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcard_r : (sLe.card : ℝ) ≤ (sGt.card : ℝ) := by exact_mod_cast hcard.le
    rw [hsum_le, hsum_gt]
    nlinarith

private noncomputable def l1Argmin1D {Ω : Type*} (s : Finset ℕ) (y : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  chooseMinList (fun t ↦ ∑ i ∈ s, |y i ω - t|) ((s.toList.map fun i ↦ y i).map fun f ↦ f ω)

private lemma measurable_l1Argmin1D {Ω : Type*} [MeasurableSpace Ω]
    (s : Finset ℕ) {y : ℕ → Ω → ℝ} (hy : ∀ i, Measurable (y i)) :
    Measurable (l1Argmin1D s y) := by
  refine measurable_chooseMinList (fun ω t ↦ ∑ i ∈ s, |y i ω - t|) ?_ _ ?_
  · intro f hf
    exact Finset.measurable_sum s fun i _ ↦ continuous_abs.measurable.comp ((hy i).sub hf)
  · intro f hf
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
    exact hy i

private lemma l1Argmin1D_min {Ω : Type*} (s : Finset ℕ) (y : ℕ → Ω → ℝ) (ω : Ω) (t : ℝ) :
    ∑ i ∈ s, |y i ω - l1Argmin1D s y ω| ≤ ∑ i ∈ s, |y i ω - t| := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · obtain ⟨j, hj, hmin⟩ := exists_l1_min_in_finset s hs (fun i ↦ y i ω) t
    have hmem : y j ω ∈ (s.toList.map fun i ↦ y i).map fun f ↦ f ω := by
      refine List.mem_map.mpr ⟨y j, List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hj, rfl⟩, rfl⟩
    exact (chooseMinList_le (fun u ↦ ∑ i ∈ s, |y i ω - u|) _ _ hmem).trans hmin

private lemma hasDerivAt_laplace_cdf_zero :
    HasDerivAt (fun s : ℝ ↦ (TauCeti.Probability.laplaceMeasure 0 1).real (Set.Iic s))
      (1 / 2) 0 := by
  have : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos 0
  have heq : (fun s : ℝ ↦ (TauCeti.Probability.laplaceMeasure 0 1).real (Set.Iic s)) =
      fun s ↦ if s ≤ 0 then Real.exp s / 2 else 1 - Real.exp (-s) / 2 := by
    ext s
    by_cases hs : s ≤ 0
    · simp only [hs, ↓reduceIte]
      simpa using TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le
        (μ := 0) (b := 1) one_pos hs
    · push Not at hs
      simp only [not_le_of_gt hs, ↓reduceIte]
      have hcompl : Set.Ioi s = (Set.Iic s)ᶜ := by ext x; simp
      have h1 : (TauCeti.Probability.laplaceMeasure 0 1).real (Set.Iic s) =
          1 - (TauCeti.Probability.laplaceMeasure 0 1).real (Set.Ioi s) := by
        rw [hcompl, probReal_compl_eq_one_sub measurableSet_Iic]
        ring
      rw [h1, TauCeti.Probability.measureReal_Ioi_laplaceMeasure one_pos hs.le]
      simp
  rw [heq, hasDerivAt_iff_tendsto_slope]
  have hleft : Tendsto (fun s : ℝ ↦ (Real.exp s / 2 - 1 / 2) / s) (𝓝[<] 0) (𝓝 (1 / 2)) := by
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp s / 2) (1 / 2) 0 := by
      simpa using (Real.hasDerivAt_exp (0 : ℝ)).div_const 2
    have h0 := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono (0 : ℝ)
        (show Set.Iio (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) from fun _ hx ↦ ne_of_lt hx))
    refine h0.congr fun s ↦ ?_
    simp [slope_def_field]
  have hright : Tendsto (fun s : ℝ ↦ ((1 - Real.exp (-s) / 2) - 1 / 2) / s)
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have hd : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s) / 2) (1 / 2) 0 := by
      have hexp0 : HasDerivAt Real.exp 1 (-(0 : ℝ)) := by
        simpa using Real.hasDerivAt_exp (0 : ℝ)
      have h1 := (hexp0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).div_const 2
      have h2 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1
      convert h2 using 1
      · rfl
      · norm_num
    have h0 := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono (0 : ℝ)
        (show Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) from fun _ hx ↦ ne_of_gt hx))
    refine h0.congr fun s ↦ ?_
    simp only [slope_def_field, neg_zero, Real.exp_zero]
    ring
  rw [show (𝓝[≠] (0 : ℝ)) = 𝓝[<] 0 ⊔ 𝓝[>] 0 by rw [← Set.Iio_union_Ioi, nhdsWithin_union]]
  refine Tendsto.sup ?_ ?_
  · refine hleft.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
    simp [slope_def_field, hs.le]
  · refine hright.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    simp [slope_def_field, not_le_of_gt hs]

/-- Non-degenerate joint-satisfiability witness on `Ω = ℕ → ℝ` with i.i.d. `Laplace(0, 1)` errors,
`p = 2`, `γ = 2 ≠ 1`, `β = (1, -1) ≠ 0`, `f0 = 1 / 2`, `v = 1`, `D₀ = I₂`, alternating orthogonal
covariates, an explicit measurable global `ℓ₁`-minimizer `βHat`, and a non-constant consistent
density estimator `fHat0`. -/
theorem exists_linearModel_mad_witness :
    let μ : Measure ℝ := TauCeti.Probability.laplaceMeasure 0 1
    let _ : IsProbabilityMeasure μ :=
      TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos 0
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ)
    let ε : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    ∃ (x : ℕ → EuclideanSpace ℝ (Fin 2)) (β : EuclideanSpace ℝ (Fin 2))
      (D₀ : Matrix (Fin 2) (Fin 2) ℝ) (γ f0 v : ℝ)
      (βHat : ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 2)) (fHat0 : ℕ → (ℕ → ℝ) → ℝ),
      0 < γ ∧ γ ≠ 1 ∧ β ≠ 0 ∧ 0 < f0 ∧ 0 < v ∧ D₀.PosDef ∧
      (∀ i, Measurable (ε i)) ∧
      iIndepFun ε P ∧
      (∀ i, IdentDistrib (ε i) (ε 0) P P) ∧
      P.real {ω | ε 0 ω ≤ 0} = 1 / 2 ∧
      (∫ ω, |ε 0 ω| ∂P = 1) ∧
      MemLp (fun ω ↦ |ε 0 ω|) 2 P ∧
      variance (fun ω ↦ |ε 0 ω|) P = v ∧
      HasDerivAt (fun s : ℝ ↦ P.real {ω | ε 0 ω ≤ s}) f0 0 ∧
      Tendsto (fun n : ℕ ↦
        (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp)
        atTop (𝓝 D₀) ∧
      (∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ i < n, ‖x i‖ / Real.sqrt (n : ℝ) ≤ η) ∧
      (∀ n, Measurable (βHat n)) ∧
      (∀ n ω b,
        ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, βHat n ω⟫_ℝ| ≤
          ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, b⟫_ℝ|) ∧
      (∀ n, Measurable (fHat0 n)) ∧
      (∀ n ω, fHat0 n ω ≠ f0) ∧
      IsLittleOInProb P 0 (fun n ω ↦ fHat0 n ω - f0) := by
  let μ : Measure ℝ := TauCeti.Probability.laplaceMeasure 0 1
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos 0
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let ε : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  let e0 : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.sqrt 2, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, Real.sqrt 2]
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun i ↦ if Even i then e0 else e1
  let β : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, -1]
  let Y : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ⟪x i, β⟫_ℝ + 2 * ε i ω
  let t0 : ℕ → (ℕ → ℝ) → ℝ := fun n ↦ l1Argmin1D ((Finset.range n).filter Even) Y
  let t1 : ℕ → (ℕ → ℝ) → ℝ := fun n ↦ l1Argmin1D ((Finset.range n).filter fun i ↦ ¬ Even i) Y
  let βHat : ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 2) := fun n ω ↦
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![t0 n ω / Real.sqrt 2, t1 n ω / Real.sqrt 2]
  let fHat0 : ℕ → (ℕ → ℝ) → ℝ := fun n _ ↦ 1 / 2 + ((n : ℝ) + 1)⁻¹
  have hβ_ne : β ≠ 0 := by
    intro h
    have h0 : β 0 = 0 := by rw [h]; rfl
    simp [β] at h0
  have hmap0 : P.map (ε 0) = μ := Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) 0
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦
    measurable_const.add ((measurable_pi_apply i).const_mul 2)
  refine ⟨x, β, (1 : Matrix (Fin 2) (Fin 2) ℝ), 2, 1 / 2, 1, βHat, fHat0,
    by norm_num, by norm_num, hβ_ne, by norm_num, by norm_num, Matrix.PosDef.one,
    fun i ↦ measurable_pi_apply i, iIndepFun_infinitePi fun _ ↦ measurable_id,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable, ?_⟩
    rw [Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) i,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) 0]
  · have hmap : P.real {ω : ℕ → ℝ | ε 0 ω ≤ 0} = μ.real (Set.Iic 0) := by
      rw [← hmap0, Measure.real, Measure.real, Measure.map_apply (measurable_pi_apply 0)
        measurableSet_Iic]
      rfl
    rw [hmap]
    exact laplace_mad_error_properties.1
  · have h1 : ∫ ω, |ε 0 ω| ∂P = ∫ y, |y| ∂(P.map (ε 0)) :=
      (integral_map (φ := fun ω : ℕ → ℝ ↦ ω 0) (f := fun y : ℝ ↦ |y|)
        (measurable_pi_apply 0).aemeasurable continuous_abs.aestronglyMeasurable).symm
    rw [h1, hmap0]
    exact laplace_mad_error_properties.2.1
  · rw [memLp_two_iff_integrable_sq
      (continuous_abs.measurable.comp (measurable_pi_apply 0)).aestronglyMeasurable]
    have hint_μ : Integrable (fun y : ℝ ↦ |y| ^ 2) (P.map (ε 0)) := by
      rw [hmap0]
      simpa using TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := 1) 0 2
    exact (integrable_map_measure hint_μ.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mp hint_μ
  · have h1 : variance (fun ω ↦ |ε 0 ω|) P = variance (fun y : ℝ ↦ |y|) (P.map (ε 0)) :=
      (variance_map continuous_abs.aemeasurable (measurable_pi_apply 0).aemeasurable).symm
    rw [h1, hmap0]
    exact laplace_mad_error_properties.2.2.2
  · have heq : (fun s : ℝ ↦ P.real {ω : ℕ → ℝ | ε 0 ω ≤ s}) = fun s ↦ μ.real (Set.Iic s) := by
      ext s
      rw [← hmap0, Measure.real, Measure.real, Measure.map_apply (measurable_pi_apply 0)
        measurableSet_Iic]
      rfl
    rw [heq]
    exact hasDerivAt_laplace_cdf_zero
  · refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
    have hdiag0 : ∀ n : ℕ,
        ((∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp) 0 0) =
          (n : ℝ) + (if Odd n then 1 else 0) := by
      intro n; induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Matrix.add_apply, ih]
        by_cases hk : Even k
        · have hodd : Odd (k + 1) := hk.add_one
          have hnot : ¬ Odd k := Nat.not_odd_iff_even.mpr hk
          simp [x, e0, hk, hodd, hnot, Matrix.vecMulVec_apply]; ring
        · have hev : Even (k + 1) := (Nat.not_even_iff_odd.mp hk).add_one
          have hodd : Odd k := Nat.not_even_iff_odd.mp hk
          have hnot : ¬ Odd (k + 1) := Nat.not_odd_iff_even.mpr hev
          simp [x, e1, hk, hodd, hnot, Matrix.vecMulVec_apply]
    have hdiag1 : ∀ n : ℕ,
        ((∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp) 1 1) =
          (n : ℝ) - (if Odd n then 1 else 0) := by
      intro n; induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Matrix.add_apply, ih]
        by_cases hk : Even k
        · have hodd : Odd (k + 1) := hk.add_one
          have hnot : ¬ Odd k := Nat.not_odd_iff_even.mpr hk
          simp [x, e0, hk, hodd, hnot, Matrix.vecMulVec_apply]
        · have hev : Even (k + 1) := (Nat.not_even_iff_odd.mp hk).add_one
          have hodd : Odd k := Nat.not_even_iff_odd.mp hk
          have hnot : ¬ Odd (k + 1) := Nat.not_odd_iff_even.mpr hev
          simp [x, e1, hk, hodd, hnot, Matrix.vecMulVec_apply]; ring
    have hoff : ∀ n : ℕ, ∀ a' b' : Fin 2, a' ≠ b' →
        ((∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp) a' b') = 0 := by
      intro n a' b' hab
      rw [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      fin_cases a' <;> fin_cases b' <;> simp [x, e0, e1, Matrix.vecMulVec_apply] at hab ⊢ <;>
        split_ifs <;> simp
    have hinv_zero : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    fin_cases a <;> fin_cases b
    · have hfn : ∀ᶠ n : ℕ in atTop,
          (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp) 0 0) =
            1 + (if Odd n then (1 : ℝ) else 0) * (n : ℝ)⁻¹ := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [Matrix.smul_apply, smul_eq_mul, hdiag0 n]
        field_simp [hn0]
      refine Tendsto.congr' (hfn.mono fun _ h ↦ h.symm) ?_
      have h1 : Tendsto (fun n : ℕ ↦ (if Odd n then (1 : ℝ) else 0) * (n : ℝ)⁻¹) atTop (𝓝 0) :=
        squeeze_zero (fun n ↦ by split_ifs <;> positivity)
          (fun n ↦ by split_ifs <;> simp [Nat.cast_nonneg]) hinv_zero
      simpa using tendsto_const_nhds.add h1
    · change Tendsto (fun n : ℕ ↦
          ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp) 0 1)
        atTop (𝓝 ((1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1))
      simp only [Matrix.smul_apply, smul_eq_mul, hoff _ 0 1 (by decide), mul_zero,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
      exact tendsto_const_nhds
    · change Tendsto (fun n : ℕ ↦
          ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp) 1 0)
        atTop (𝓝 ((1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0))
      simp only [Matrix.smul_apply, smul_eq_mul, hoff _ 1 0 (by decide), mul_zero,
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
      exact tendsto_const_nhds
    · have hfn : ∀ᶠ n : ℕ in atTop,
          (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp) 1 1) =
            1 - (if Odd n then (1 : ℝ) else 0) * (n : ℝ)⁻¹ := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [Matrix.smul_apply, smul_eq_mul, hdiag1 n]
        field_simp [hn0]
      refine Tendsto.congr' (hfn.mono fun _ h ↦ h.symm) ?_
      have h1 : Tendsto (fun n : ℕ ↦ (if Odd n then (1 : ℝ) else 0) * (n : ℝ)⁻¹) atTop (𝓝 0) :=
        squeeze_zero (fun n ↦ by split_ifs <;> positivity)
          (fun n ↦ by split_ifs <;> simp [Nat.cast_nonneg]) hinv_zero
      simpa using tendsto_const_nhds.sub h1
  · intro η hη
    have hnorm : ∀ i, ‖x i‖ = Real.sqrt 2 := fun i ↦ by
      have hsq : ‖x i‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [x, Fin.sum_univ_two, Real.norm_eq_abs]
        split_ifs <;> simp [e0, e1]
      nlinarith [norm_nonneg (x i), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_nonneg 2]
    have hlim : Tendsto (fun n : ℕ ↦ Real.sqrt 2 / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsq).const_mul (Real.sqrt 2)
    filter_upwards [(tendsto_order.mp hlim).2 η hη] with n hn i _
    rw [hnorm i]
    exact hn.le
  · intro n
    have ht0 : Measurable (t0 n) := measurable_l1Argmin1D _ hY_meas
    have ht1 : Measurable (t1 n) := measurable_l1Argmin1D _ hY_meas
    have hvec : Measurable (fun ω ↦ ![t0 n ω / Real.sqrt 2, t1 n ω / Real.sqrt 2]) := by
      refine measurable_pi_iff.mpr fun j ↦ ?_
      fin_cases j
      · exact ht0.div_const _
      · exact ht1.div_const _
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.measurable.comp hvec
  · intro n ω b
    have hinner_even : ∀ i, Even i → ∀ v : EuclideanSpace ℝ (Fin 2),
        ⟪x i, v⟫_ℝ = Real.sqrt 2 * v 0 := by
      intro i hi v
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [x, e0, hi, dotProduct, Fin.sum_univ_two, mul_comm]
    have hinner_odd : ∀ i, ¬ Even i → ∀ v : EuclideanSpace ℝ (Fin 2),
        ⟪x i, v⟫_ℝ = Real.sqrt 2 * v 1 := by
      intro i hi v
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [x, e1, hi, dotProduct, Fin.sum_univ_two, mul_comm]
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hdecomp : ∀ v : EuclideanSpace ℝ (Fin 2),
        ∑ i ∈ Finset.range n, |Y i ω - ⟪x i, v⟫_ℝ| =
          (∑ i ∈ (Finset.range n).filter Even, |Y i ω - Real.sqrt 2 * v 0|) +
            (∑ i ∈ (Finset.range n).filter (fun i ↦ ¬ Even i), |Y i ω - Real.sqrt 2 * v 1|) := by
      intro v
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) Even]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hinner_even i (Finset.mem_filter.mp hi).2 v]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hinner_odd i (Finset.mem_filter.mp hi).2 v]
    change ∑ i ∈ Finset.range n, |Y i ω - ⟪x i, βHat n ω⟫_ℝ| ≤
      ∑ i ∈ Finset.range n, |Y i ω - ⟪x i, b⟫_ℝ|
    rw [hdecomp (βHat n ω), hdecomp b]
    have h0 : Real.sqrt 2 * (βHat n ω 0) = t0 n ω := by
      simp [βHat, mul_div_cancel₀ _ hsqrt2_ne]
    have h1 : Real.sqrt 2 * (βHat n ω 1) = t1 n ω := by
      simp [βHat, mul_div_cancel₀ _ hsqrt2_ne]
    rw [h0, h1]
    exact add_le_add (l1Argmin1D_min _ Y ω _) (l1Argmin1D_min _ Y ω _)
  · intro n
    exact measurable_const
  · intro n ω
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    dsimp only [fHat0]
    linarith
  · have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ / (n : ℝ) ^ (0 : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp h1
      simpa [Real.rpow_zero] using h2
    have hfun : (fun (n : ℕ) (ω : ℕ → ℝ) ↦ fHat0 n ω - 1 / 2) =
        fun (n : ℕ) (_ : ℕ → ℝ) ↦ ((n : ℝ) + 1)⁻¹ := by
      ext n _; simp [fHat0]
    rw [hfun]
    exact isLittleOInProb_of_tendsto_div_rpow hlim

end Papers.arxiv_2210_03622
