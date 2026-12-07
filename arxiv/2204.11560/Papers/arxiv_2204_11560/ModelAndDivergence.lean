module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Narayanaswamy Balakrishnan, Elena Castilla,
   María Jaenada, Leandro Pardo, "Robust inference for non-destructive one-shot device testing
   under step-stress model with exponential lifetimes", arXiv:2204.11560 (v1),
   https://arxiv.org/abs/2204.11560v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Divergence.Bregman.Scalar
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2204_11560.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cumulative Exposure Exponential Model and Density Power Divergence

Analytic, probabilistic, and information-theoretic properties of the multiple step-stress
accelerated life test (SSALT) cumulative exposure model under exponential lifetimes and its
discrete density power divergence (DPD) objective:

1. **Cumulative exposure CDF, PDF, identifiability, conditional-binomial likelihood, and
   KL–likelihood relation**: stagewise agreement with `ProbabilityTheory.expMeasure` and
   `ProbabilityTheory.exponentialPDFReal`, continuity on $\mathbb{R}$, strict monotonicity on
   $[0, \infty)$, tail limit $1$, interior differentiability, jump discontinuity at interior stress
   changes when $\theta_1 \neq 0$, global identifiability for $k \ge 2$, sequential
   conditional-binomial likelihood factorization, and the exact Kullback–Leibler to log-likelihood
   identity (together with a concrete counterexample documenting the multinomial coefficient term).
2. **Discrete density power divergence properties**: representation via
   `InformationTheory.scalarBregmanDivReal`, nonnegativity and zero characterization for all
   $\beta \ge 0$, right-hand continuity $\beta \to 0^+$ recovering
   `InformationTheory.discreteKLDiv`, and minimizer equivalence with the reduced objective omitting
   the $\boldsymbol{\theta}$-independent term.

## Main declarations

- `Papers.arxiv_2204_11560.cumExpCdf_eq_cdf_expMeasure`, `continuous_cumExpCdf`,
  `strictMonoOn_cumExpCdf`, `tendsto_cumExpCdf_atTop`: Cumulative exposure CDF properties.
- `Papers.arxiv_2204_11560.cumExpPdf_eq_exponentialPDFReal`, `hasDerivAt_cumExpCdf`,
  `not_continuousAt_cumExpPdf_stressChange`: Stagewise exponential density, interior derivative,
  and jump discontinuity at interior stress-change times.
- `Papers.arxiv_2204_11560.cellProb_injective`, `not_cellProb_injective_one`: Global
  identifiability of $\boldsymbol{\theta}$ from cell probabilities when $k \ge 2$, and
  non-identifiability counterexample when $k = 1$.
- `Papers.arxiv_2204_11560.remainingCount`, `condFailureProb`,
  `condBinomialLikelihood_eq_multinomialLikelihood`: Sequential conditional-binomial factorization
  of the multinomial likelihood.
- `Papers.arxiv_2204_11560.discreteKLDiv_empProb_cellProb_eq`,
  `discreteKLDiv_le_iff_multinomialLikelihood_le`,
  `isMinOn_discreteKLDiv_iff_isMaxOn_multinomialLikelihood`,
  `isMinOn_discreteKLDiv_iff_isMaxOn_multinomialLikelihood_subtype`,
  `counterexample_kl_constant_omits_multinomial`: Exact KL–log-likelihood relation and MLE
  minimizer equivalence.
- `Papers.arxiv_2204_11560.dpdLoss_eq_sum_scalarBregmanDivReal`, `dpdLoss_nonneg`,
  `dpdLoss_eq_zero_iff`, `tendsto_dpdLoss_nhdsWithin_zero`,
  `isMinOn_dpdLoss_iff_isMinOn_reduced`: Bregman divergence structure, $\beta \to 0^+$ KL limit,
  and reduced DPD objective equivalence.

## Source correspondence

Formalizes `arXiv:2204.11560v1` (`ssalt_exponential_paper.tex`):
- Section 2 (`sec:modelformulation`, eqs. `eq:distributionT`, `eq:ai`, `eq:densityT`,
  `eq:loglinear`, `eq:th.prob`, Remark 1, eqs. `eq:KL`, `eq:MLE`);
- Section 3 (`sec:MDPDE`, eq. `eq:DPDloss` and reduced minimization objective).

## Formalization Notes

See `README.md#formalization-notes`.
-/

open scoped Matrix RealInnerProductSpace Topology
open Filter Real Set

namespace Papers.arxiv_2204_11560

/-! ### Private Helpers -/

private lemma shift_nonneg {k L : ℕ} (plan : StepStressPlan k L) {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : 0 < θ 0) (i : Fin k) : 0 ≤ shift plan θ i := by
  rw [shift_def]
  exact div_nonneg (Finset.sum_nonneg fun l _ ↦
    mul_nonneg (plan.stageDuration_pos l).le (stageRate_pos plan hθ l).le)
    (stageRate_pos plan hθ i).le

private lemma exists_stage_of_nonneg {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ i : Fin k, plan.stressChange i.castSucc ≤ t ∧
      (i.val + 1 = k ∨ t < plan.stressChange i.succ) := by
  classical
  let s := Finset.univ.filter (fun i : Fin k ↦ plan.stressChange i.castSucc ≤ t)
  have hs : s.Nonempty := ⟨⟨0, hk⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by
      simpa [show (⟨0, hk⟩ : Fin k).castSucc = 0 by rfl, plan.stressChange_zero]⟩⟩
  refine ⟨s.max' hs, (Finset.mem_filter.mp (Finset.max'_mem s hs)).2, ?_⟩
  by_cases hlast : (s.max' hs).val + 1 = k
  · exact Or.inl hlast
  · right
    set i' : Fin k := ⟨(s.max' hs).val + 1,
      Nat.lt_of_le_of_ne (Nat.succ_le_of_lt (s.max' hs).isLt) hlast⟩
    have hnot : i' ∉ s := fun hm ↦ Nat.not_succ_le_self _ (Finset.le_max' s i' hm)
    rw [← show i'.castSucc = (s.max' hs).succ from Fin.ext rfl]
    by_contra hle
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩)

private lemma stageExposure_monotone {k L : ℕ} (plan : StepStressPlan k L) (i : Fin k) :
    Monotone (stageExposure plan i) := fun _ _ hst ↦ by
  rw [stageExposure_def, stageExposure_def]
  split_ifs
  · exact max_le_max_left 0 (sub_le_sub_right hst _)
  · exact max_le_max_left 0 (sub_le_sub_right (min_le_min_right _ hst) _)

private lemma continuous_stageExposure {k L : ℕ} (plan : StepStressPlan k L) (i : Fin k) :
    Continuous (stageExposure plan i) := by
  have hfun : stageExposure plan i =
      if i.val + 1 = k then fun t ↦ max 0 (t - plan.stressChange i.castSucc)
      else fun t ↦ max 0 (min t (plan.stressChange i.succ) - plan.stressChange i.castSucc) := by
    ext t; rw [stageExposure_def]; split_ifs <;> rfl
  rw [hfun]; split_ifs
  · exact continuous_const.max (continuous_id.sub continuous_const)
  · exact continuous_const.max ((continuous_id.min continuous_const).sub continuous_const)

private lemma continuous_cumHazard_time {k L : ℕ} (plan : StepStressPlan k L)
    (θ : EuclideanSpace ℝ (Fin 2)) : Continuous (cumHazard plan θ) := by
  rw [show cumHazard plan θ = fun t ↦ ∑ i : Fin k, stageExposure plan i t * stageRate plan θ i
    from funext (cumHazard_def plan θ)]
  exact continuous_finsetSum _ fun i _ ↦ (continuous_stageExposure plan i).mul continuous_const

private lemma exponentialPDFReal_eq_of_nonneg {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    ProbabilityTheory.exponentialPDFReal r x = r * Real.exp (-(r * x)) := by
  have h := ProbabilityTheory.exponentialPDF_of_nonneg (r := r) hx
  rw [ProbabilityTheory.exponentialPDF] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (ProbabilityTheory.exponentialPDFReal_nonneg hr x)
    (by positivity)).mp h

private lemma prod_fin_div :
    ∀ {n : ℕ} (f : Fin (n + 1) → ℝ), (∀ i, f i ≠ 0) →
      ∏ j : Fin n, (f j.succ / f j.castSucc) = f (Fin.last n) / f 0
  | 0, f, hf => by simp [div_self (hf 0)]
  | n + 1, f, hf => by
    rw [Fin.prod_univ_castSucc]
    have ih := prod_fin_div (fun i : Fin (n + 1) ↦ f i.castSucc) (fun i ↦ hf i.castSucc)
    simp only [Fin.castSucc_succ, Fin.castSucc_zero] at ih ⊢
    rw [ih]
    have hne := hf (Fin.last n).castSucc
    change (f (Fin.last n).castSucc / f 0) * (f (Fin.last (n + 1)) / f (Fin.last n).castSucc) =
      f (Fin.last (n + 1)) / f 0
    field_simp [hne, hf 0]

private lemma prod_fin_div_rev {n : ℕ} (f : Fin (n + 1) → ℝ) (hf : ∀ i, f i ≠ 0) :
    ∏ j : Fin n, (f j.castSucc / f j.succ) = f 0 / f (Fin.last n) := by
  simpa [div_eq_mul_inv, mul_comm] using
    prod_fin_div (fun i ↦ (f i)⁻¹) (fun i ↦ inv_ne_zero (hf i))

private lemma isStrictBregmanGenerator_dpd {β : ℝ} (hβ : 0 < β) :
    PaperLib.InformationTheory.IsStrictBregmanGenerator (fun u : ℝ ↦ u ^ (1 + β) / β) := by
  have hbase : PaperLib.InformationTheory.IsStrictBregmanGenerator (fun u : ℝ ↦ u ^ (1 + β)) :=
    ⟨strictConvexOn_rpow (by linarith),
      (Real.continuous_rpow_const (by linarith)).continuousOn,
      contDiffOn_id.rpow_const_of_ne fun _ hx ↦ ne_of_gt hx⟩
  have hmul := hbase.const_mul (inv_pos.mpr hβ)
  have hfun : (fun u : ℝ ↦ β⁻¹ * u ^ (1 + β)) = fun u ↦ u ^ (1 + β) / β :=
    funext fun _ ↦ by ring
  rwa [hfun] at hmul

public section

/-! ### Section 1: Cumulative Exposure CDF, PDF, Identifiability, Remark 1, and KL–Likelihood -/

/-- On any stress stage $i$ ($\tau_i \le t$ and either $i + 1 = k$ or $t \le \tau_{i+1}$), the
cumulative exposure CDF `cumExpCdf` equals the shifted exponential CDF of
`ProbabilityTheory.expMeasure (stageRate plan θ i)`. -/
theorem cumExpCdf_eq_cdf_expMeasure {k L : ℕ} (plan : StepStressPlan k L)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) {i : Fin k} {t : ℝ}
    (hlo : plan.stressChange i.castSucc ≤ t)
    (hhi : i.val + 1 = k ∨ t ≤ plan.stressChange i.succ) :
    cumExpCdf plan θ t =
      ProbabilityTheory.cdf (ProbabilityTheory.expMeasure (stageRate plan θ i))
        (t + shift plan θ i - plan.stressChange i.castSucc) := by
  rw [cumExpCdf_def, cumHazard_eq_stageRate_mul_shifted plan hθ hlo hhi,
    ProbabilityTheory.cdf_expMeasure_eq (stageRate_pos plan hθ i),
    ite_eq_left (by linarith [shift_nonneg plan hθ i])]

/-- The cumulative exposure distribution function `cumExpCdf plan θ` is continuous on
$\mathbb{R}$. -/
theorem continuous_cumExpCdf {k L : ℕ} (plan : StepStressPlan k L)
    (θ : EuclideanSpace ℝ (Fin 2)) : Continuous (cumExpCdf plan θ) := by
  rw [show cumExpCdf plan θ = fun t ↦ 1 - Real.exp (-cumHazard plan θ t) from
    funext (cumExpCdf_def plan θ)]
  exact continuous_const.sub (Real.continuous_exp.comp (continuous_cumHazard_time plan θ).neg)

/-- For $k > 0$ and $\theta_0 > 0$, `cumExpCdf plan θ` is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_cumExpCdf {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) :
    StrictMonoOn (cumExpCdf plan θ) (Ici 0) := by
  intro s hs t _ hst
  rw [cumExpCdf_def, cumExpCdf_def]
  suffices hlt : cumHazard plan θ s < cumHazard plan θ t by
    linarith [Real.exp_strictMono (neg_lt_neg hlt)]
  obtain ⟨i, hlo, hhi⟩ := exists_stage_of_nonneg plan hk hs
  rw [cumHazard_def, cumHazard_def]
  refine Finset.sum_lt_sum (fun r _ ↦ mul_le_mul_of_nonneg_right
    (stageExposure_monotone plan r hst.le) (stageRate_pos plan hθ r).le)
    ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_right ?_ (stageRate_pos plan hθ i)⟩
  rw [stageExposure_eq_sub_of_mem plan hlo (hhi.imp id le_of_lt), stageExposure_def]
  split_ifs with hlast
  · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  · have hmin : s < min t (plan.stressChange i.succ) := lt_min hst (hhi.resolve_left hlast)
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)

/-- For $k > 0$ and $\theta_0 > 0$, `cumExpCdf plan θ t` tends to $1$ as $t \to \infty$. -/
theorem tendsto_cumExpCdf_atTop {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) :
    Tendsto (cumExpCdf plan θ) atTop (𝓝 1) := by
  rw [show cumExpCdf plan θ = fun t ↦ 1 - Real.exp (-cumHazard plan θ t) from
    funext (cumExpCdf_def plan θ)]
  suffices hH : Tendsto (cumHazard plan θ) atTop atTop by
    simpa only [sub_zero, Function.comp_def] using
      tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hH))
  set iLast : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  have hlin := (tendsto_id.atTop_add
    (tendsto_const_nhds (x := -plan.stressChange iLast.castSucc))).atTop_mul_const
    (stageRate_pos plan hθ iLast)
  refine Filter.tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [Filter.eventually_ge_atTop (plan.stressChange iLast.castSucc)] with t ht
  rw [cumHazard_def, id_eq, ← sub_eq_add_neg,
    ← stageExposure_eq_sub_of_mem plan ht (Or.inl (Nat.sub_add_cancel hk))]
  exact Finset.single_le_sum (f := fun r ↦ stageExposure plan r t * stageRate plan θ r)
    (fun r _ ↦ mul_nonneg (stageExposure_nonneg plan r t) (stageRate_pos plan hθ r).le)
    (Finset.mem_univ iLast)

/-- On any stress stage $i$ ($t > 0$, $\tau_i \le t$, and either $i + 1 = k$ or $t < \tau_{i+1}$),
`cumExpPdf plan hk θ t` equals `ProbabilityTheory.exponentialPDFReal` at the shifted exposure
time. -/
theorem cumExpPdf_eq_exponentialPDFReal {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) {i : Fin k} {t : ℝ}
    (ht : 0 < t) (hlo : plan.stressChange i.castSucc ≤ t)
    (hhi : i.val + 1 = k ∨ t < plan.stressChange i.succ) :
    cumExpPdf plan hk θ t =
      ProbabilityTheory.exponentialPDFReal (stageRate plan θ i)
        (t + shift plan θ i - plan.stressChange i.castSucc) := by
  have hidx : plan.stageIndex hk t = i := hhi.elim
    (fun hlast ↦ plan.stageIndex_eq_last_of_ge hk hlast hlo)
    (fun hlt ↦ plan.stageIndex_eq_of_Ico hk hlo hlt)
  rw [cumExpPdf_def, ite_eq_right (not_le.mpr ht), hidx,
    cumHazard_eq_stageRate_mul_shifted plan hθ hlo (hhi.imp id le_of_lt),
    exponentialPDFReal_eq_of_nonneg (stageRate_pos plan hθ i)
      (by linarith [shift_nonneg plan hθ i])]

/-- At any time $t$ strictly inside stress stage $i$ ($\tau_i < t$ and either $i + 1 = k$ or
$t < \tau_{i+1}$), `cumExpCdf plan θ` has derivative `cumExpPdf plan hk θ t`. -/
theorem hasDerivAt_cumExpCdf {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) {i : Fin k} {t : ℝ}
    (hlo : plan.stressChange i.castSucc < t)
    (hhi : i.val + 1 = k ∨ t < plan.stressChange i.succ) :
    HasDerivAt (cumExpCdf plan θ) (cumExpPdf plan hk θ t) t := by
  have ht : 0 < t := lt_of_le_of_lt (plan.stressChange_nonneg i.castSucc) hlo
  set r := stageRate plan θ i
  set c := shift plan θ i - plan.stressChange i.castSucc
  have h1 : HasDerivAt (fun u : ℝ ↦ -(r * (u + c))) (-r) t := by
    simpa using (((hasDerivAt_id t).add_const c).const_mul r).fun_neg
  have hderiv : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-(r * (u + c))))
      (r * Real.exp (-(r * (t + c)))) t := by
    simpa [mul_neg, neg_neg, mul_comm] using h1.exp.const_sub 1
  have heq : cumExpCdf plan θ =ᶠ[𝓝 t] fun u ↦ 1 - Real.exp (-(r * (u + c))) := by
    rcases hhi with hlast | hlt
    · filter_upwards [Ioi_mem_nhds hlo] with u hu
      rw [cumExpCdf_def, cumHazard_eq_stageRate_mul_shifted plan hθ hu.le (Or.inl hlast)]
      congr 3; dsimp only [r, c]; ring
    · filter_upwards [Ioo_mem_nhds hlo hlt] with u hu
      rw [cumExpCdf_def, cumHazard_eq_stageRate_mul_shifted plan hθ hu.1.le (Or.inr hu.2.le)]
      congr 3; dsimp only [r, c]; ring
  have hval : r * Real.exp (-(r * (t + c))) = cumExpPdf plan hk θ t := by
    rw [cumExpPdf_eq_exponentialPDFReal plan hk hθ ht hlo.le hhi,
      exponentialPDFReal_eq_of_nonneg (stageRate_pos plan hθ i)
        (by linarith [shift_nonneg plan hθ i])]
    congr 1; congr 2; dsimp only [r, c]; ring
  exact (hval ▸ hderiv).congr_of_eventuallyEq heq

/-- When $\theta_0 > 0$ and $\theta_1 \neq 0$, the cumulative exposure density `cumExpPdf` is
discontinuous at every interior stress-change time $\tau_{i+1}$ ($i + 1 < k$). -/
theorem not_continuousAt_cumExpPdf_stressChange {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) (hθ1 : θ 1 ≠ 0)
    {i : Fin k} (hi : i.val + 1 < k) :
    ¬ ContinuousAt (cumExpPdf plan hk θ) (plan.stressChange i.succ) := by
  intro hcont
  set t₀ := plan.stressChange i.succ
  set i' : Fin k := ⟨i.val + 1, hi⟩
  have hi'_cast : i'.castSucc = i.succ := Fin.ext rfl
  have hi'_idx : plan.stageIndex hk t₀ = i' := by
    by_cases hlast : i'.val + 1 = k
    · exact plan.stageIndex_eq_last_of_ge hk hlast (by rw [hi'_cast])
    · exact plan.stageIndex_eq_of_Ico hk (by rw [hi'_cast])
        (plan.stressChange_strictMono (Fin.lt_def.mpr (by simp [i'])))
  have hval : cumExpPdf plan hk θ t₀ = stageRate plan θ i' * Real.exp (-cumHazard plan θ t₀) := by
    rw [cumExpPdf_def, ite_eq_right (not_le.mpr (plan.stressChange_succ_pos i)), hi'_idx]
  have heq : cumExpPdf plan hk θ =ᶠ[𝓝[<] t₀]
      fun t ↦ stageRate plan θ i * Real.exp (-cumHazard plan θ t) := by
    filter_upwards [Ioo_mem_nhdsLT (plan.stressChange_strictMono Fin.castSucc_lt_succ)] with t ht
    rw [cumExpPdf_def, ite_eq_right (not_le.mpr (lt_of_le_of_lt (plan.stressChange_nonneg _) ht.1)),
      plan.stageIndex_eq_of_Ico hk ht.1.le ht.2]
  have hc : Continuous (fun t ↦ stageRate plan θ i * Real.exp (-cumHazard plan θ t)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_cumHazard_time plan θ).neg)
  have heq_lim := tendsto_nhds_unique ((hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    heq.symm) (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  rw [hval] at heq_lim
  have hrate := mul_right_cancel₀ (Real.exp_pos _).ne' heq_lim
  rw [stageRate_def, stageRate_def] at hrate
  exact (plan.stress_strictMono (Fin.lt_def.mpr (Nat.lt_succ_self i.val))).ne
    (mul_left_cancel₀ hθ1 (Real.exp_injective (mul_left_cancel₀ hθ.ne' hrate)))

/-- **Global identifiability**: for any plan with $k \ge 2$ stress stages, the cell probability map
$\boldsymbol{\theta} \mapsto \boldsymbol{\pi}(\boldsymbol{\theta})$ is injective on
$\{\boldsymbol{\theta} \mid \theta_0 > 0\}$. -/
theorem cellProb_injective {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k)
    {θ θ' : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) (hθ' : 0 < θ' 0)
    (heq : cellProb plan θ = cellProb plan θ') : θ = θ' := by
  have hcdf : ∀ j : Fin (L + 1),
      cumExpCdf plan θ (plan.inspect j) = cumExpCdf plan θ' (plan.inspect j) := by
    suffices ∀ m (hm : m ≤ L),
        cumExpCdf plan θ (plan.inspect ⟨m, Nat.lt_succ_of_le hm⟩) =
          cumExpCdf plan θ' (plan.inspect ⟨m, Nat.lt_succ_of_le hm⟩) from
      fun j ↦ this j.val (Nat.le_of_lt_succ j.isLt)
    intro m; induction m with
    | zero =>
      intro hm
      rw [show (⟨0, Nat.lt_succ_of_le hm⟩ : Fin (L + 1)) = 0 from rfl,
        plan.inspect_zero, cumExpCdf_zero, cumExpCdf_zero]
    | succ m ih =>
      intro hm; let j : Fin L := ⟨m, hm⟩
      have hcell := congrFun heq j.castSucc
      rw [cellProb_castSucc, cellProb_castSucc] at hcell
      have hprev := ih (Nat.le_of_lt hm)
      change cumExpCdf plan θ (plan.inspect j.castSucc) =
        cumExpCdf plan θ' (plan.inspect j.castSucc) at hprev
      change cumExpCdf plan θ (plan.inspect j.succ) = cumExpCdf plan θ' (plan.inspect j.succ)
      linarith
  have hH : ∀ j : Fin (L + 1),
      cumHazard plan θ (plan.inspect j) = cumHazard plan θ' (plan.inspect j) := fun j ↦ by
    have hj := hcdf j; rw [cumExpCdf_def, cumExpCdf_def] at hj
    exact neg_injective (Real.exp_injective (by linarith))
  let i₀ : Fin k := ⟨0, by omega⟩; let i₁ : Fin k := ⟨1, by omega⟩
  obtain ⟨j₀, hj₀⟩ := plan.stressChange_mem_inspect i₀
  obtain ⟨j₁, hj₁⟩ := plan.stressChange_mem_inspect i₁
  have hH0 : cumHazard plan θ (plan.stressChange i₀.succ) =
      cumHazard plan θ' (plan.stressChange i₀.succ) := by rw [← hj₀]; exact hH j₀.succ
  have hH1 : cumHazard plan θ (plan.stressChange i₁.succ) =
      cumHazard plan θ' (plan.stressChange i₁.succ) := by rw [← hj₁]; exact hH j₁.succ
  have hshift0 : ∀ φ : EuclideanSpace ℝ (Fin 2), shift plan φ i₀ = 0 := fun φ ↦ by
    have he : Finset.univ.filter (fun l : Fin k ↦ l < i₀) = ∅ := by ext l; simp [i₀, Fin.lt_def]
    rw [shift_def, he, Finset.sum_empty, zero_div]
  have hi0_cast : plan.stressChange i₀.castSucc = 0 := plan.stressChange_zero
  have hrate0 : stageRate plan θ i₀ = stageRate plan θ' i₀ := by
    have h1 := cumHazard_eq_stageRate_mul_shifted plan hθ (i := i₀)
      (by rw [hi0_cast]; exact (plan.stressChange_succ_pos i₀).le) (Or.inr le_rfl)
    have h2 := cumHazard_eq_stageRate_mul_shifted plan hθ' (i := i₀)
      (by rw [hi0_cast]; exact (plan.stressChange_succ_pos i₀).le) (Or.inr le_rfl)
    rw [h1, h2, hshift0 θ, hshift0 θ', hi0_cast, add_zero, sub_zero] at hH0
    exact mul_right_cancel₀ (plan.stressChange_succ_pos i₀).ne' hH0
  have hrate1 : stageRate plan θ i₁ = stageRate plan θ' i₁ := by
    have hcast : i₁.castSucc = i₀.succ := Fin.ext rfl
    have h1a := cumHazard_eq_stageRate_mul_shifted plan hθ (i := i₁) le_rfl
      (Or.inr (plan.stressChange_strictMono Fin.castSucc_lt_succ).le)
    have h1b := cumHazard_eq_stageRate_mul_shifted plan hθ (i := i₁)
      (plan.stressChange_strictMono Fin.castSucc_lt_succ).le (Or.inr le_rfl)
    have h2a := cumHazard_eq_stageRate_mul_shifted plan hθ' (i := i₁) le_rfl
      (Or.inr (plan.stressChange_strictMono Fin.castSucc_lt_succ).le)
    have h2b := cumHazard_eq_stageRate_mul_shifted plan hθ' (i := i₁)
      (plan.stressChange_strictMono Fin.castSucc_lt_succ).le (Or.inr le_rfl)
    rw [hcast] at h1a h2a
    exact mul_right_cancel₀ (plan.stageDuration_pos i₁).ne' (by linarith)
  have hlog : ∀ r, stageRate plan θ r = stageRate plan θ' r →
      Real.log (θ 0) + θ 1 * plan.stress r = Real.log (θ' 0) + θ' 1 * plan.stress r := fun r h ↦ by
    have := congrArg Real.log h
    rwa [stageRate_def, stageRate_def, Real.log_mul hθ.ne' (Real.exp_pos _).ne',
      Real.log_mul hθ'.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at this
  have hlog0 := hlog i₀ hrate0; have hlog1 := hlog i₁ hrate1
  have hx : plan.stress i₁ - plan.stress i₀ ≠ 0 :=
    sub_ne_zero.mpr (plan.stress_strictMono (Fin.lt_def.mpr (by simp [i₀, i₁]))).ne'
  have hθ1_eq : θ 1 = θ' 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : (θ 1 - θ' 1) * _ = 0)).resolve_right hx)
  have hθ0_eq : θ 0 = θ' 0 := by
    rw [stageRate_def, stageRate_def, hθ1_eq] at hrate0
    exact mul_right_cancel₀ (Real.exp_pos _).ne' hrate0
  ext r; fin_cases r <;> assumption

/-- **Failure of identifiability for $k = 1$**: for every single-stage plan (`k = 1`), the cell
probability map $\boldsymbol{\theta} \mapsto \boldsymbol{\pi}(\boldsymbol{\theta})$ fails to
be injective on $\{\boldsymbol{\theta} \mid \theta_0 > 0\}$. -/
theorem not_cellProb_injective_one {L : ℕ} (plan : StepStressPlan 1 L) :
    ¬ Set.InjOn (cellProb plan) {θ : EuclideanSpace ℝ (Fin 2) | 0 < θ 0} := by
  intro hinj
  let x₀ : ℝ := plan.stress 0
  let θ₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let θ₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.exp (-x₀), 1]
  have hθ₁ : 0 < θ₁ 0 := by norm_num [θ₁]
  have hθ₂ : 0 < θ₂ 0 := by simpa [θ₂] using Real.exp_pos (-x₀)
  have hrate : ∀ i : Fin 1, stageRate plan θ₁ i = stageRate plan θ₂ i := fun i ↦ by
    fin_cases i
    simp [stageRate_def, θ₁, θ₂, x₀, ← Real.exp_add]
  have hH : ∀ t, cumHazard plan θ₁ t = cumHazard plan θ₂ t := fun t ↦ by
    simp only [cumHazard_def, hrate]
  have hcell : cellProb plan θ₁ = cellProb plan θ₂ := by
    ext j
    refine Fin.lastCases ?_ (fun r ↦ ?_) j <;> simp [cumExpCdf_def, hH]
  have heq := hinj hθ₁ hθ₂ hcell
  have h1 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp) heq) 1
  simp [θ₁, θ₂] at h1

/-- Number of surviving devices entering the $j$-th inspection interval $(t_j, t_{j+1}]$, given
total sample size `N` and observed failure counts `n`. -/
@[expose] def remainingCount {L : ℕ} (N : ℕ) (n : Fin (L + 1) → ℕ) (j : Fin L) : ℕ :=
  N - ∑ r ∈ Finset.univ.filter (fun r : Fin L ↦ r < j), n r.castSucc

/-- Definitional unfolding of `remainingCount`. -/
lemma remainingCount_def {L : ℕ} (N : ℕ) (n : Fin (L + 1) → ℕ) (j : Fin L) :
    remainingCount N n j = N - ∑ r ∈ Finset.univ.filter (fun r : Fin L ↦ r < j), n r.castSucc :=
  rfl

/-- Conditional probability of failure in the $j$-th inspection interval $(t_j, t_{j+1}]$ given
survival past $t_j$. -/
@[expose] noncomputable def condFailureProb {k L : ℕ} (plan : StepStressPlan k L)
    (θ : EuclideanSpace ℝ (Fin 2)) (j : Fin L) : ℝ :=
  cellProb plan θ j.castSucc / (1 - cumExpCdf plan θ (plan.inspect j.castSucc))

/-- Definitional unfolding of `condFailureProb`. -/
lemma condFailureProb_def {k L : ℕ} (plan : StepStressPlan k L)
    (θ : EuclideanSpace ℝ (Fin 2)) (j : Fin L) :
    condFailureProb plan θ j =
      cellProb plan θ j.castSucc / (1 - cumExpCdf plan θ (plan.inspect j.castSucc)) := rfl

/-- Sequential conditional-binomial likelihood factorization coincides identically with
`multinomialLikelihood`. -/
theorem condBinomialLikelihood_eq_multinomialLikelihood {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0)
    {N : ℕ} {n : Fin (L + 1) → ℕ} (hn : ∑ j : Fin (L + 1), n j = N) :
    ∏ j : Fin L,
      ((remainingCount N n j).choose (n j.castSucc) : ℝ) *
        condFailureProb plan θ j ^ n j.castSucc *
        (1 - condFailureProb plan θ j) ^ (remainingCount N n j - n j.castSucc) =
      multinomialLikelihood plan hk hθ n := by
  let S : Fin (L + 1) → ℕ := fun i ↦ ∑ r ∈ Finset.univ.filter (fun r : Fin (L + 1) ↦ i ≤ r), n r
  have hS_zero : S 0 = N := by simp only [S, Fin.zero_le, Finset.filter_true, hn]
  have hS_last : S (Fin.last L) = n (Fin.last L) := by
    have hfilt : Finset.univ.filter (fun r : Fin (L + 1) ↦ Fin.last L ≤ r) = {Fin.last L} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ le_antisymm (Fin.le_last r) h, fun h ↦ h ▸ le_rfl⟩
    dsimp only [S]; rw [hfilt, Finset.sum_singleton]
  have hS_cast : ∀ j : Fin L, S j.castSucc = remainingCount N n j := fun j ↦ by
    rw [remainingCount_def]
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun r : Fin (L + 1) ↦ r < j.castSucc) n).trans hn
    have hlt_eq : ∑ r ∈ Finset.univ.filter (fun r : Fin (L + 1) ↦ r < j.castSucc), n r =
        ∑ r ∈ Finset.univ.filter (fun r : Fin L ↦ r < j), n r.castSucc := by
      rw [Finset.sum_filter, Fin.sum_univ_castSucc, Finset.sum_filter]
      simp [not_lt.mpr (Fin.le_last j.castSucc), Fin.castSucc_lt_castSucc_iff]
    have hge_eq : ∑ r ∈ Finset.univ.filter (fun r : Fin (L + 1) ↦ ¬ r < j.castSucc), n r =
        S j.castSucc := Finset.sum_congr (by ext r; simp [not_lt]) fun _ _ ↦ rfl
    rw [hlt_eq, hge_eq] at hsplit; omega
  have hS_step : ∀ j : Fin L, S j.castSucc = n j.castSucc + S j.succ := fun j ↦ by
    have hdisj : Disjoint ({j.castSucc} : Finset (Fin (L + 1)))
        (Finset.univ.filter (fun r : Fin (L + 1) ↦ j.succ ≤ r)) :=
      Finset.disjoint_singleton_left.mpr fun h ↦
        absurd (Finset.mem_filter.mp h).2 (not_le.mpr Fin.castSucc_lt_succ)
    have hunion : Finset.univ.filter (fun r : Fin (L + 1) ↦ j.castSucc ≤ r) =
        {j.castSucc} ∪ Finset.univ.filter (fun r : Fin (L + 1) ↦ j.succ ≤ r) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton, Fin.le_def, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]; omega
    simp only [S, hunion, Finset.sum_union hdisj, Finset.sum_singleton]
  have hS_succ : ∀ j : Fin L, remainingCount N n j - n j.castSucc = S j.succ := fun j ↦ by
    rw [← hS_cast j, hS_step j, Nat.add_sub_cancel_left]
  have hcomb : ∏ j : Fin L, ((remainingCount N n j).choose (n j.castSucc) : ℝ) =
      (Nat.multinomial Finset.univ n : ℝ) := by
    have hterm : ∀ j : Fin L, ((remainingCount N n j).choose (n j.castSucc) : ℝ) =
        ((S j.castSucc).factorial : ℝ) / ((S j.succ).factorial : ℝ) *
          (((n j.castSucc).factorial : ℝ))⁻¹ := fun j ↦ by
      have hfac := Nat.choose_mul_factorial_mul_factorial
        (show n j.castSucc ≤ remainingCount N n j by rw [← hS_cast j, hS_step j]; omega)
      rw [hS_succ j, ← hS_cast j] at hfac
      have hfac' : ((remainingCount N n j).choose (n j.castSucc) : ℝ) *
          ((n j.castSucc).factorial : ℝ) * ((S j.succ).factorial : ℝ) =
          ((S j.castSucc).factorial : ℝ) := by
        simpa [hS_cast j] using congrArg ((↑) : ℕ → ℝ) hfac
      rw [← hfac']; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
    simp_rw [hterm]
    rw [Finset.prod_mul_distrib, prod_fin_div_rev (fun i ↦ ((S i).factorial : ℝ))
      (fun i ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), hS_zero, hS_last]
    have hspec : (∏ j : Fin (L + 1), ((n j).factorial : ℝ)) *
        (Nat.multinomial Finset.univ n : ℝ) = (N.factorial : ℝ) := by
      have h := Nat.multinomial_spec Finset.univ n; rw [hn] at h; exact_mod_cast h
    rw [Fin.prod_univ_castSucc] at hspec
    have hne_prod : (∏ j : Fin L, ((n j.castSucc).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Finset.prod_inv_distrib, ← hspec]
    field_simp [hne_prod, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n (Fin.last L)))]
  let surv : Fin (L + 1) → ℝ := fun i ↦ 1 - cumExpCdf plan θ (plan.inspect i)
  have hsurv_pos : ∀ i : Fin (L + 1), 0 < surv i := fun i ↦ by
    simp only [surv, cumExpCdf_def, sub_sub_cancel]; exact Real.exp_pos _
  have hprob : ∏ j : Fin L, condFailureProb plan θ j ^ n j.castSucc *
      (1 - condFailureProb plan θ j) ^ (remainingCount N n j - n j.castSucc) =
      ∏ j : Fin (L + 1), cellProb plan θ j ^ n j := by
    have h1sub : ∀ j : Fin L, 1 - condFailureProb plan θ j = surv j.succ / surv j.castSucc :=
      fun j ↦ by
        rw [condFailureProb_def, cellProb_castSucc]
        change 1 - (cumExpCdf plan θ (plan.inspect j.succ) -
          cumExpCdf plan θ (plan.inspect j.castSucc)) / surv j.castSucc =
          surv j.succ / surv j.castSucc
        field_simp [(hsurv_pos j.castSucc).ne']; simp only [surv]; ring
    have hterm : ∀ j : Fin L, condFailureProb plan θ j ^ n j.castSucc *
        (1 - condFailureProb plan θ j) ^ (remainingCount N n j - n j.castSucc) =
        cellProb plan θ j.castSucc ^ n j.castSucc *
          (surv j.succ ^ S j.succ / surv j.castSucc ^ S j.castSucc) := fun j ↦ by
      rw [h1sub j, condFailureProb_def, hS_succ j]
      change (cellProb plan θ j.castSucc / surv j.castSucc) ^ n j.castSucc *
        (surv j.succ / surv j.castSucc) ^ S j.succ = _
      rw [div_pow, div_pow, hS_step j, pow_add]; field_simp [(hsurv_pos j.castSucc).ne']
    simp_rw [hterm]
    rw [Finset.prod_mul_distrib,
      prod_fin_div (fun i ↦ surv i ^ S i) (fun i ↦ pow_ne_zero _ (hsurv_pos i).ne'),
      Fin.prod_univ_castSucc, hS_last]
    have h0 : surv 0 = 1 := by simp [surv, plan.inspect_zero]
    have hlast : surv (Fin.last L) = cellProb plan θ (Fin.last L) := by simp [surv, cellProb_last]
    rw [h0, one_pow, div_one, hlast]
  rw [multinomialLikelihood_eq, ← hcomb, ← hprob, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by ring

/-- Exact Kullback–Leibler divergence to log-likelihood identity, including the
$\boldsymbol{\theta}$-independent multinomial coefficient term
$N^{-1} \log \binom{N}{n_1, \dots, n_{L+1}}$. -/
theorem discreteKLDiv_empProb_cellProb_eq {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) {N : ℕ} (hN : 0 < N)
    (n : Fin (L + 1) → ℕ) :
    InformationTheory.discreteKLDiv (empProb N n) (cellProb plan θ) =
      ((∑ j : Fin (L + 1), empProb N n j * Real.log (empProb N n j)) +
        (N : ℝ)⁻¹ * Real.log (Nat.multinomial Finset.univ n : ℝ)) -
      (N : ℝ)⁻¹ * Real.log (multinomialLikelihood plan hk hθ n) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hlogL : Real.log (multinomialLikelihood plan hk hθ n) =
      Real.log (Nat.multinomial Finset.univ n : ℝ) +
        ∑ j : Fin (L + 1), (n j : ℝ) * Real.log (cellProb plan θ j) := by
    rw [multinomialLikelihood_eq, Real.log_mul
        (Nat.cast_pos.mpr (Nat.multinomial_pos Finset.univ n)).ne'
        (Finset.prod_pos fun j _ ↦ pow_pos (cellProb_pos plan hk hθ j) _).ne',
      Real.log_prod fun j _ ↦ (pow_pos (cellProb_pos plan hk hθ j) _).ne']
    simp [Real.log_pow]
  have hkl : InformationTheory.discreteKLDiv (empProb N n) (cellProb plan θ) =
      (∑ j : Fin (L + 1), empProb N n j * Real.log (empProb N n j)) -
        ∑ j : Fin (L + 1), empProb N n j * Real.log (cellProb plan θ j) := by
    rw [InformationTheory.discreteKLDiv_eq_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hp : empProb N n j = 0
    · simp [hp]
    · rw [Real.log_div hp (cellProb_pos plan hk hθ j).ne']; ring
  have hscale : ∑ j : Fin (L + 1), (n j : ℝ) * Real.log (cellProb plan θ j) =
      (N : ℝ) * ∑ j : Fin (L + 1), empProb N n j * Real.log (cellProb plan θ j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [empProb_def, ← mul_assoc, mul_div_cancel₀ _ hN_ne]
  rw [hkl, hlogL, hscale, mul_add, inv_mul_cancel_left₀ hN_ne]; ring

/-- Pointwise order equivalence between minimizing `discreteKLDiv` and maximizing
`multinomialLikelihood` on $\{\boldsymbol{\theta} \mid \theta_0 > 0\}$. -/
theorem discreteKLDiv_le_iff_multinomialLikelihood_le {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) {θ θ' : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) (hθ' : 0 < θ' 0)
    {N : ℕ} (hN : 0 < N) (n : Fin (L + 1) → ℕ) :
    InformationTheory.discreteKLDiv (empProb N n) (cellProb plan θ) ≤
        InformationTheory.discreteKLDiv (empProb N n) (cellProb plan θ') ↔
      multinomialLikelihood plan hk hθ' n ≤ multinomialLikelihood plan hk hθ n := by
  rw [discreteKLDiv_empProb_cellProb_eq plan hk hθ hN n,
    discreteKLDiv_empProb_cellProb_eq plan hk hθ' hN n]
  have hNinv : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
  have hLpos : ∀ {φ : EuclideanSpace ℝ (Fin 2)} (hφ : 0 < φ 0),
      0 < multinomialLikelihood plan hk hφ n := fun hφ ↦ by
    rw [multinomialLikelihood_eq]
    exact mul_pos (Nat.cast_pos.mpr (Nat.multinomial_pos Finset.univ n))
      (Finset.prod_pos fun j _ ↦ pow_pos (cellProb_pos plan hk hφ j) _)
  refine ⟨fun h ↦ (Real.log_le_log_iff (hLpos hθ') (hLpos hθ)).mp (le_of_mul_le_mul_left
      (by linarith : (N : ℝ)⁻¹ * Real.log (multinomialLikelihood plan hk hθ' n) ≤
        (N : ℝ)⁻¹ * Real.log (multinomialLikelihood plan hk hθ n)) hNinv), fun h ↦ ?_⟩
  have hmul := mul_le_mul_of_nonneg_left ((Real.log_le_log_iff (hLpos hθ') (hLpos hθ)).mpr h)
    hNinv.le
  linarith

/-- Minimizers of `discreteKLDiv (empProb N n) (cellProb plan ·)` on any subset $S \subseteq
\{\boldsymbol{\theta} \mid \theta_0 > 0\}$ coincide with maximizers of the multinomial
likelihood on $S$. -/
theorem isMinOn_discreteKLDiv_iff_isMaxOn_multinomialLikelihood {k L : ℕ}
    (plan : StepStressPlan k L) (hk : 0 < k) {N : ℕ} (hN : 0 < N)
    (n : Fin (L + 1) → ℕ) {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : S ⊆ {θ | 0 < θ 0}) {θStar : EuclideanSpace ℝ (Fin 2)} (hθStar : θStar ∈ S) :
    IsMinOn (fun θ ↦ InformationTheory.discreteKLDiv (empProb N n) (cellProb plan θ)) S θStar ↔
      IsMaxOn (fun θ ↦ (Nat.multinomial Finset.univ n : ℝ) *
        ∏ j : Fin (L + 1), cellProb plan θ j ^ n j) S θStar := by
  refine ⟨fun hmin θ hθS ↦ ?_, fun hmax θ hθS ↦ ?_⟩
  · change _ ≤ _
    simpa only [multinomialLikelihood_eq] using
      (discreteKLDiv_le_iff_multinomialLikelihood_le plan hk (hS hθStar) (hS hθS) hN n).mp
        (hmin hθS)
  · refine (discreteKLDiv_le_iff_multinomialLikelihood_le plan hk (hS hθStar) (hS hθS) hN n).mpr ?_
    rw [multinomialLikelihood_eq, multinomialLikelihood_eq]; exact hmax hθS

/-- Subtype form of the equivalence between minimizing `discreteKLDiv` and maximizing
`multinomialLikelihood` directly on $\{\boldsymbol{\theta} \mid \theta_0 > 0\}$. -/
theorem isMinOn_discreteKLDiv_iff_isMaxOn_multinomialLikelihood_subtype {k L : ℕ}
    (plan : StepStressPlan k L) (hk : 0 < k) {N : ℕ} (hN : 0 < N)
    (n : Fin (L + 1) → ℕ) {S : Set {θ : EuclideanSpace ℝ (Fin 2) // 0 < θ 0}}
    {θStar : {θ : EuclideanSpace ℝ (Fin 2) // 0 < θ 0}} :
    IsMinOn (fun θ ↦ InformationTheory.discreteKLDiv (empProb N n) (cellProb plan θ.1)) S θStar ↔
      IsMaxOn (fun θ ↦ multinomialLikelihood plan hk θ.2 n) S θStar :=
  ⟨fun hmin θ hθS ↦
    (discreteKLDiv_le_iff_multinomialLikelihood_le plan hk θStar.2 θ.2 hN n).mp (hmin hθS),
   fun hmax θ hθS ↦
    (discreteKLDiv_le_iff_multinomialLikelihood_le plan hk θStar.2 θ.2 hN n).mpr (hmax hθS)⟩

/-- Concrete counterexample on `simpleStepStressPlan` ($N = 2$, $n = (1, 1, 0)$, $\theta = (1, 0)$)
showing that the constant in the KL–log-likelihood relation cannot omit the multinomial coefficient
term $N^{-1} \log \binom{N}{n_1, \dots, n_{L+1}}$. -/
theorem counterexample_kl_constant_omits_multinomial :
    let n : Fin 3 → ℕ := ![1, 1, 0]
    let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    (∑ j : Fin 3, n j = 2) ∧
      InformationTheory.discreteKLDiv (empProb 2 n) (cellProb simpleStepStressPlan θ) ≠
        (∑ j : Fin 3, empProb 2 n j * Real.log (empProb 2 n j)) -
          (2 : ℝ)⁻¹ * Real.log (multinomialLikelihood simpleStepStressPlan (by decide)
            (show (0 : ℝ) < (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) 0 by norm_num)
            n) := by
  dsimp only
  let n : Fin 3 → ℕ := ![1, 1, 0]
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hθ : (0 : ℝ) < θ 0 := by norm_num [θ]
  have hsum : ∑ j : Fin 3, n j = 2 := by decide
  refine ⟨hsum, fun heq ↦ ?_⟩
  have hkl := discreteKLDiv_empProb_cellProb_eq simpleStepStressPlan (by decide) hθ (N := 2)
    (by decide) n
  have hmult : Nat.multinomial Finset.univ n = 2 := by
    have hspec := Nat.multinomial_spec Finset.univ n
    have hprod : ∏ j : Fin 3, (n j).factorial = 1 := by decide
    rw [hprod, one_mul, hsum] at hspec; exact hspec
  dsimp only [n, θ] at hkl
  have hlog : (2 : ℝ)⁻¹ * Real.log (Nat.multinomial Finset.univ n : ℝ) = 0 := by linarith
  rw [hmult] at hlog
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ * Real.log (2 : ℝ) :=
    mul_pos (by norm_num) (Real.log_pos one_lt_two)
  linarith

/-! ### Section 2: Discrete Density Power Divergence Properties -/

/-- For $\beta > 0$ and strictly positive $q$, the discrete density power divergence `dpdLoss`
equals the coordinatewise sum of scalar Bregman divergences generated by
$\phi_\beta(u) = u^{1+\beta} / \beta$. -/
theorem dpdLoss_eq_sum_scalarBregmanDivReal {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (p : ι → ℝ) {q : ι → ℝ} (hq : ∀ j, 0 < q j) :
    dpdLoss β p q =
      ∑ j : ι, PaperLib.InformationTheory.scalarBregmanDivReal
        (fun u ↦ u ^ (1 + β) / β) (p j) (q j) := by
  rw [dpdLoss_of_ne_zero hβ.ne']
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PaperLib.InformationTheory.scalarBregmanDivReal_of_pos _ _ (hq j)]
  have hderiv : deriv (fun u : ℝ ↦ u ^ (1 + β) / β) (q j) = (1 + β) * q j ^ β / β := by
    simpa [add_sub_cancel_left] using
      ((Real.hasDerivAt_rpow_const (p := 1 + β) (Or.inl (hq j).ne')).div_const β).deriv
  have hpow : q j ^ (1 + β) = q j ^ β * q j := by rw [add_comm, Real.rpow_add_one (hq j).ne']
  rw [hderiv, hpow]; field_simp [hβ.ne']; ring

/-- Nonnegativity of the discrete density power divergence $d_\beta(p, q) \ge 0$ for all
$\beta \ge 0$ on probability vectors $p \ge 0$ and $q > 0$. -/
theorem dpdLoss_nonneg {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 ≤ β) {p q : ι → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 < q j) (hp1 : ∑ j, p j = 1) (hq1 : ∑ j, q j = 1) :
    0 ≤ dpdLoss β p q := by
  rcases eq_or_lt_of_le hβ with rfl | hβpos
  · rw [dpdLoss_zero]
    exact InformationTheory.discreteKLDiv_nonneg hp (fun j ↦ (hq j).le) hp1 hq1
      fun j h0 ↦ absurd h0 (hq j).ne'
  · rw [dpdLoss_eq_sum_scalarBregmanDivReal hβpos p hq]
    exact Finset.sum_nonneg fun j _ ↦ PaperLib.InformationTheory.scalarBregmanDivReal_nonneg
      (isStrictBregmanGenerator_dpd hβpos).isBregmanGenerator (hp j) (hq j).le (Or.inl (hq j))

/-- Zero characterization of the discrete density power divergence: for $\beta \ge 0$,
$p \ge 0$, $q > 0$ with $\sum p = \sum q = 1$, $d_\beta(p, q) = 0$ if and only if $p = q$. -/
theorem dpdLoss_eq_zero_iff {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 ≤ β) {p q : ι → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 < q j) (hp1 : ∑ j, p j = 1) (hq1 : ∑ j, q j = 1) :
    dpdLoss β p q = 0 ↔ p = q := by
  rcases eq_or_lt_of_le hβ with rfl | hβpos
  · rw [dpdLoss_zero]
    refine ⟨fun hzero ↦ funext fun j ↦ ?_, fun h ↦ h ▸ InformationTheory.discreteKLDiv_self p⟩
    have hsum_eq : ∑ i : ι, (p i * Real.log (p i / q i) - (p i - q i)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← InformationTheory.discreteKLDiv_eq_sum,
        hzero, hp1, hq1]; ring
    have hnn : ∀ i : ι, 0 ≤ p i * Real.log (p i / q i) - (p i - q i) := fun i ↦ by
      rcases eq_or_lt_of_le (hp i) with hpi0 | hpipos
      · rw [← hpi0]; linarith [hq i]
      · have hlog := Real.log_le_sub_one_of_pos (div_pos (hq i) hpipos)
        rw [← inv_div, Real.log_inv] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hpipos.le
        have hsimp : p i * (q i / p i - 1) = q i - p i := by field_simp [hpipos.ne']
        have hbd : -(p i * Real.log (p i / q i)) ≤ q i - p i := by
          simpa [mul_neg, hsimp] using hmul
        linarith
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn i).mp hsum_eq j (Finset.mem_univ j)
    rcases eq_or_lt_of_le (hp j) with hpj0 | hpjpos
    · rw [← hpj0] at hj0; linarith [hq j]
    · by_contra hne
      have hlog := Real.log_lt_sub_one_of_pos (div_pos (hq j) hpjpos)
        (fun h1 ↦ hne ((div_eq_one_iff_eq hpjpos.ne').mp h1).symm)
      rw [← inv_div, Real.log_inv] at hlog
      have hmul := mul_lt_mul_of_pos_left hlog hpjpos
      have hsimp : p j * (q j / p j - 1) = q j - p j := by field_simp [hpjpos.ne']
      have hbd : -(p j * Real.log (p j / q j)) < q j - p j := by
        simpa [mul_neg, hsimp] using hmul
      linarith
  · rw [dpdLoss_eq_sum_scalarBregmanDivReal hβpos p hq]
    have hgen := isStrictBregmanGenerator_dpd hβpos
    refine ⟨fun hzero ↦ funext fun j ↦ ?_, fun h ↦ by
      subst h
      exact Finset.sum_eq_zero fun j _ ↦
        PaperLib.InformationTheory.scalarBregmanDivReal_self _ (hp j)⟩
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      PaperLib.InformationTheory.scalarBregmanDivReal_nonneg
        hgen.isBregmanGenerator (hp i) (hq i).le
        (Or.inl (hq i))).mp hzero j (Finset.mem_univ j)
    by_contra hne
    linarith [PaperLib.InformationTheory.scalarBregmanDivReal_pos_of_ne hgen (hp j) (hq j).le hne
      (Or.inl (hq j))]

/-- Continuity of the DPD family at $\beta = 0$: as $\beta \to 0^+$, `dpdLoss β p q` converges to
`InformationTheory.discreteKLDiv p q`. -/
theorem tendsto_dpdLoss_nhdsWithin_zero {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 < q j) (hp1 : ∑ j, p j = 1) (hq1 : ∑ j, q j = 1) :
    Tendsto (fun β ↦ dpdLoss β p q) (𝓝[>] 0) (𝓝 (InformationTheory.discreteKLDiv p q)) := by
  have heq : (fun β ↦ dpdLoss β p q) =ᶠ[𝓝[>] 0]
      fun β ↦ ∑ j : ι,
        (q j ^ (1 + β) - (1 + 1 / β) * p j * q j ^ β + (1 / β) * p j ^ (1 + β)) := by
    filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β); exact dpdLoss_of_ne_zero hβ.ne' p q
  rw [tendsto_congr' heq]
  have htarget : ∑ j : ι, (q j - p j + p j * Real.log (p j / q j)) =
      InformationTheory.discreteKLDiv p q := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hq1, hp1, sub_self, zero_add,
      InformationTheory.discreteKLDiv_eq_sum]
  rw [← htarget]; refine tendsto_finsetSum _ fun j _ ↦ ?_
  have hq1_lim : Tendsto (fun β : ℝ ↦ q j ^ (1 + β)) (𝓝[>] 0) (𝓝 (q j)) := by
    have hc : ContinuousAt (fun β : ℝ ↦ q j ^ (1 + β)) 0 :=
      continuousAt_const.rpow (continuousAt_const.add continuousAt_id) (Or.inl (hq j).ne')
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  rcases eq_or_lt_of_le (hp j) with hpj0 | hpjpos
  · have hterm_eq : (fun β : ℝ ↦ q j ^ (1 + β) - (1 + 1 / β) * p j * q j ^ β +
        (1 / β) * p j ^ (1 + β)) =ᶠ[𝓝[>] 0] fun β ↦ q j ^ (1 + β) := by
      filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
      rw [← hpj0, Real.zero_rpow (by linarith : (1 : ℝ) + β ≠ 0)]; ring
    have h0 : q j - p j + p j * Real.log (p j / q j) = q j := by rw [← hpj0]; ring
    rw [h0]; exact hq1_lim.congr' hterm_eq.symm
  · have hslope : ∀ {a : ℝ}, 0 < a →
        Tendsto (fun β : ℝ ↦ (a ^ β - 1) / β) (𝓝[>] 0) (𝓝 (Real.log a)) := fun {a} ha ↦ by
      have hd : HasDerivAt (fun β : ℝ ↦ a ^ β) (Real.log a) 0 := by
        simpa [Real.rpow_zero, one_mul] using (hasDerivAt_id (0 : ℝ)).const_rpow ha
      refine ((hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
        (nhdsWithin_mono 0 fun x (hx : x ∈ Ioi 0) ↦ hx.ne')).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with β _
      simp [Real.rpow_zero, smul_eq_mul, div_eq_inv_mul]
    have hq0_lim : Tendsto (fun β : ℝ ↦ p j * q j ^ β) (𝓝[>] 0) (𝓝 (p j)) := by
      have hc : ContinuousAt (fun β : ℝ ↦ p j * q j ^ β) 0 :=
        continuousAt_const.mul (continuousAt_const.rpow continuousAt_id (Or.inl (hq j).ne'))
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hlog_lim : Tendsto (fun β : ℝ ↦ p j * ((p j ^ β - 1) / β - (q j ^ β - 1) / β))
        (𝓝[>] 0) (𝓝 (p j * Real.log (p j / q j))) := by
      rw [Real.log_div hpjpos.ne' (hq j).ne']
      exact tendsto_const_nhds.mul ((hslope hpjpos).sub (hslope (hq j)))
    refine ((hq1_lim.sub hq0_lim).add hlog_lim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
    have hpow : p j ^ (1 + β) = p j * p j ^ β := by
      rw [add_comm, Real.rpow_add_one hpjpos.ne', mul_comm]
    rw [hpow]; field_simp [hβ.ne']; ring

/-- For $\beta \neq 0$, minimizing `dpdLoss β p (cellProb plan ·)` over any parameter set $S$ is
equivalent to minimizing the reduced objective obtained by omitting the
$\boldsymbol{\theta}$-independent sum $\sum_{j=1}^{L+1} \frac{1}{\beta} p_j^{1+\beta}$. -/
theorem isMinOn_dpdLoss_iff_isMinOn_reduced {k L : ℕ} (plan : StepStressPlan k L)
    {β : ℝ} (hβ : β ≠ 0) (p : Fin (L + 1) → ℝ)
    {S : Set (EuclideanSpace ℝ (Fin 2))} {θStar : EuclideanSpace ℝ (Fin 2)} :
    IsMinOn (fun θ ↦ dpdLoss β p (cellProb plan θ)) S θStar ↔
      IsMinOn (fun θ ↦ ∑ j : Fin (L + 1),
        (cellProb plan θ j ^ (1 + β) - (1 + 1 / β) * p j * cellProb plan θ j ^ β)) S θStar := by
  have hdecomp : ∀ θ, dpdLoss β p (cellProb plan θ) =
      (∑ j : Fin (L + 1),
        (cellProb plan θ j ^ (1 + β) - (1 + 1 / β) * p j * cellProb plan θ j ^ β)) +
      ∑ j : Fin (L + 1), (1 / β) * p j ^ (1 + β) := fun θ ↦ by
    rw [dpdLoss_of_ne_zero hβ, Finset.sum_add_distrib]
  refine ⟨fun hmin θ hθS ↦ ?_, fun hmin θ hθS ↦ ?_⟩
  · have h : dpdLoss β p (cellProb plan θStar) ≤ dpdLoss β p (cellProb plan θ) := hmin hθS
    rw [hdecomp θStar, hdecomp θ] at h
    change ∑ j : Fin (L + 1),
        (cellProb plan θStar j ^ (1 + β) - (1 + 1 / β) * p j * cellProb plan θStar j ^ β) ≤
      ∑ j : Fin (L + 1),
        (cellProb plan θ j ^ (1 + β) - (1 + 1 / β) * p j * cellProb plan θ j ^ β)
    linarith
  · have h : ∑ j : Fin (L + 1),
        (cellProb plan θStar j ^ (1 + β) - (1 + 1 / β) * p j * cellProb plan θStar j ^ β) ≤
      ∑ j : Fin (L + 1),
        (cellProb plan θ j ^ (1 + β) - (1 + 1 / β) * p j * cellProb plan θ j ^ β) := hmin hθS
    change dpdLoss β p (cellProb plan θStar) ≤ dpdLoss β p (cellProb plan θ)
    rw [hdecomp θStar, hdecomp θ]
    linarith

end

end Papers.arxiv_2204_11560
