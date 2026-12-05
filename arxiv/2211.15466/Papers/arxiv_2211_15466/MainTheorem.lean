module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Hutter, Thomas Allard, Helmut
   Bölcskei, "Metric entropy of causal, discrete-time LTI systems", arXiv:2211.15466,
   https://arxiv.org/abs/2211.15466. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_15466.CoveringBound
public import Papers.arxiv_2211_15466.HardyOperatorNorm

import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Metric Entropy Scaling of Causal, Discrete-Time LTI Systems (`Theorem 2.4`)

This module combines the $(2\epsilon)$-packing lower bound (`PackingBound.lean`), the
$\epsilon$-covering upper bound (`CoveringBound.lean`), and the covering-packing sandwich
(`MetricEntropySetup.lean`) to prove the main asymptotic scaling theorems of Clemens Hutter,
Thomas Allard, and Helmut Bölcskei,
*Metric entropy of causal, discrete-time LTI systems* (`arXiv:2211.15466`).

## Main declarations

* `Papers.«arxiv-2211.15466».CausalLTISystem.memℓp_apply_two`,
  `Papers.«arxiv-2211.15466».CausalLTISystem.dist_eq_sSup_hardyTwo_ratio`,
  `Papers.«arxiv-2211.15466».CausalLTISystem.dist_eq_sSup_real_lpTwo_unit`,
  `Papers.«arxiv-2211.15466».CausalLTISystem.dist_eq_sSup_apply_sub`,
  `Papers.«arxiv-2211.15466».CausalLTISystem.norm_equivalence`: four-way operator-norm
  characterization of the metric $\rho(\mathcal{L}, \mathcal{L}')$ (`Remark 2.3`, `Theorem B.3`).
* `Papers.«arxiv-2211.15466».exists_two_mul_packing_ltiDecayClass`: asymptotic $(2\epsilon)$-packing
  bound (`Lemma 3.1`, `\label{lem:packing}`).
* `Papers.«arxiv-2211.15466».exists_covering_ltiDecayClass`: asymptotic $\epsilon$-covering
  bound (`Lemma 3.3`, `\label{lem:covering}`).
* `Papers.«arxiv-2211.15466».metricEntropy_ltiDecayClass_sub_isBigO`: refined $\mathcal{O}$-error
  asymptotic expansion (`Corollary 3.4`, `\eqref{eq:our_rate_big_O}`).
* `Papers.«arxiv-2211.15466».metricEntropy_ltiDecayClass_isEquivalent`,
  `Papers.«arxiv-2211.15466».tendsto_abs_metricEntropy_div`: main metric entropy scaling theorem
  $\mathcal{E}(\epsilon; \mathcal{C}(a, b), \rho) \sim \frac{\gamma}{2b}(\log(a/\epsilon))^2$
  (`Theorem 2.4`, `\label{thm:my_entropy}`, `\eqref{eq:our_rate}`).

## Source correspondence

* `main.tex` (`arXiv:2211.15466`):
  - `Remark 2.3`, `Theorem B.3` (`\label{thm:norm_equivalence}`),
    `\eqref{teq:aa1}`–`\eqref{teq:aa3}`:
    `CausalLTISystem.dist_eq_sSup_hardyTwo_ratio`, `CausalLTISystem.dist_eq_sSup_real_lpTwo_unit`,
    `CausalLTISystem.dist_eq_sSup_apply_sub`, `CausalLTISystem.norm_equivalence`.
  - `\label{lem:packing}`: `exists_two_mul_packing_ltiDecayClass`.
  - `\label{lem:covering}`: `exists_covering_ltiDecayClass`.
  - `\eqref{eq:our_rate_big_O}`: `metricEntropy_ltiDecayClass_sub_isBigO`.
  - `\label{thm:my_entropy}`, `\eqref{eq:our_rate}`: `metricEntropy_ltiDecayClass_isEquivalent`,
    `tendsto_abs_metricEntropy_div`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_15466

open Asymptotics Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal BigOperators

/-! ### Operator-Norm Metric Equivalence (`Remark 2.3`) -/

/-- A causal LTI system with $\mathcal{H}^\infty$ transfer function maps $\ell^2(\mathbb{R})$
into $\ell^2(\mathbb{R})$. -/
theorem CausalLTISystem.memℓp_apply_two (L : CausalLTISystem) {x : ℕ → ℝ} (hx : Memℓp x 2) :
    Memℓp (L.apply x) 2 :=
  memℓp_causalConvReal_two L.impulse.2 L.isInHardyInfty hx

/-- **Remark 2.3** (`\eqref{teq:aa1}`, `Theorem B.3`): $\rho(\mathcal{L}, \mathcal{L}')$ equals
the $\mathcal{H}^2 \to \mathcal{H}^2$ multiplication operator norm
$\sup_{X \in \mathcal{H}^2,\, X \neq 0} \|(K - K') X\|_{\mathcal{H}^2} / \|X\|_{\mathcal{H}^2}$. -/
theorem CausalLTISystem.dist_eq_sSup_hardyTwo_ratio (L L' : CausalLTISystem) :
    dist L L' =
      sSup ((fun X : ℂ → ℂ ↦
        hardyTwoNorm ((L.transfer - L'.transfer) * X) / hardyTwoNorm X) ''
        { X | IsInHardyTwo X ∧ hardyTwoNorm X ≠ 0 }) :=
  hardyInftyNorm_eq_sSup_hardyTwo_ratio (L.isInHardyInfty.sub L'.isInHardyInfty)

/-- **Remark 2.3** (`\eqref{teq:aa2}`, `Theorem B.3`): the $\mathcal{H}^\infty$ metric
$\rho(\mathcal{L}, \mathcal{L}') = \|K - K'\|_{\mathcal{H}^\infty}$ coincides with the induced
$\ell^2(\mathbb{R}) \to \ell^2(\mathbb{R})$ convolution operator norm
$\sup_{\|x\|_{\ell^2(\mathbb{R})} = 1} \|(k - k') * x\|_{\ell^2(\mathbb{R})}$. -/
theorem CausalLTISystem.dist_eq_sSup_real_lpTwo_unit (L L' : CausalLTISystem) :
    dist L L' =
      sSup ((fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦
        ‖toLpR (causalConvReal (L.impulse - L'.impulse) x)
          (memℓp_causalConvReal_two (L.impulse - L'.impulse).2
            ((L.isInHardyInfty.sub L'.isInHardyInfty).congr_ball fun z hz ↦ by
              rw [Pi.sub_apply, ← zTransform_sub L.impulse_complex_memℓp_infty
                L'.impulse_complex_memℓp_infty hz]
              congr 1; ext t; simp [Pi.sub_apply, Complex.ofReal_sub])
            x.2)‖) '' { x | ‖x‖ = 1 }) := by
  simp only [CausalLTISystem.dist_eq_hardyInftyNorm]
  exact hardyInftyNorm_sub_eq_sSup_real_lpTwo_unit L.impulse.2 L'.impulse.2
    L.isInHardyInfty L'.isInHardyInfty

/-- **Remark 2.3** (`\eqref{teq:aa3}`, `Theorem B.3`): $\rho(\mathcal{L}, \mathcal{L}')$ equals
the induced $\ell^2(\mathbb{R}) \to \ell^2(\mathbb{R})$ system operator norm
$\sup_{\|x\|_{\ell^2(\mathbb{R})} = 1} \|\mathcal{L} x - \mathcal{L}' x\|_{\ell^2(\mathbb{R})}$. -/
theorem CausalLTISystem.dist_eq_sSup_apply_sub (L L' : CausalLTISystem) :
    dist L L' =
      sSup ((fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦
        ‖toLpR (L.apply x) (L.memℓp_apply_two x.2) -
          toLpR (L'.apply x) (L'.memℓp_apply_two x.2)‖) '' { x | ‖x‖ = 1 }) := by
  rw [L.dist_eq_sSup_real_lpTwo_unit L']
  congr 1
  ext y
  simp only [Set.mem_image]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  have hdiff : toLpR (causalConvReal (L.impulse - L'.impulse) x)
      (memℓp_causalConvReal_two (L.impulse - L'.impulse).2
        ((L.isInHardyInfty.sub L'.isInHardyInfty).congr_ball fun z hz ↦ by
          rw [Pi.sub_apply, ← zTransform_sub L.impulse_complex_memℓp_infty
            L'.impulse_complex_memℓp_infty hz]
          congr 1; ext t; simp [Pi.sub_apply, Complex.ofReal_sub])
        x.2) =
      toLpR (L.apply x) (L.memℓp_apply_two x.2) -
        toLpR (L'.apply x) (L'.memℓp_apply_two x.2) := by
    ext t
    change causalConvReal (L.impulse - L'.impulse) x t = L.apply x t - L'.apply x t
    simp only [CausalLTISystem.apply_def, causalConvReal_def, Pi.sub_apply, sub_mul,
      Finset.sum_sub_distrib]
  rw [hdiff]

/-- **Remark 2.3** (`Theorem B.3`, `\label{thm:norm_equivalence}`,
`\eqref{teq:aa1}`–`\eqref{teq:aa3}`): four-way equivalence between
$\rho(\mathcal{L}, \mathcal{L}')$, $\|K - K'\|_{\mathcal{H}^\infty}$, the $\mathcal{H}^2$
multiplication operator norm, the $\ell^2(\mathbb{R})$ convolution norm of $k - k'$, and the
$\ell^2(\mathbb{R})$ operator norm of $\mathcal{L} - \mathcal{L}'$. -/
theorem CausalLTISystem.norm_equivalence (L L' : CausalLTISystem) :
    dist L L' = hardyInftyNorm (L.transfer - L'.transfer) ∧
    dist L L' =
      sSup ((fun X : ℂ → ℂ ↦
        hardyTwoNorm ((L.transfer - L'.transfer) * X) / hardyTwoNorm X) ''
        { X | IsInHardyTwo X ∧ hardyTwoNorm X ≠ 0 }) ∧
    dist L L' =
      sSup ((fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦
        ‖toLpR (causalConvReal (L.impulse - L'.impulse) x)
          (memℓp_causalConvReal_two (L.impulse - L'.impulse).2
            ((L.isInHardyInfty.sub L'.isInHardyInfty).congr_ball fun z hz ↦ by
              rw [Pi.sub_apply, ← zTransform_sub L.impulse_complex_memℓp_infty
                L'.impulse_complex_memℓp_infty hz]
              congr 1; ext t; simp [Pi.sub_apply, Complex.ofReal_sub])
            x.2)‖) '' { x | ‖x‖ = 1 }) ∧
    dist L L' =
      sSup ((fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦
        ‖toLpR (L.apply x) (L.memℓp_apply_two x.2) -
          toLpR (L'.apply x) (L'.memℓp_apply_two x.2)‖) '' { x | ‖x‖ = 1 }) :=
  ⟨L.dist_eq_hardyInftyNorm L', L.dist_eq_sSup_hardyTwo_ratio L',
    L.dist_eq_sSup_real_lpTwo_unit L', L.dist_eq_sSup_apply_sub L'⟩

/-! ### Asymptotic Helpers as $\epsilon \to 0^+$ -/

private lemma tendsto_one_div_atTop_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ (1 : ℝ) / ε) (𝓝[>] 0) atTop := by
  refine Filter.tendsto_atTop.mpr fun B ↦ ?_
  set M : ℝ := max B 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr hM_pos)] with ε hε
  have h1 : M < 1 / ε := (lt_one_div hε.1 hM_pos).mp hε.2
  exact (le_max_left B 1).trans h1.le

private lemma tendsto_log_one_div_atTop_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ Real.log (1 / ε)) (𝓝[>] 0) atTop :=
  Real.tendsto_log_atTop.comp tendsto_one_div_atTop_nhdsGT_zero

private lemma tendsto_log_log_one_div_atTop_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ Real.log (Real.log (1 / ε))) (𝓝[>] 0) atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_one_div_atTop_nhdsGT_zero

private lemma isLittleO_log_mul_log_log_sq {a : ℝ} (ha : 0 < a) :
    (fun ε : ℝ ↦ Real.log (1 / ε) * Real.log (Real.log (1 / ε))) =o[𝓝[>] 0]
      (fun ε : ℝ ↦ (Real.log (a / ε)) ^ 2) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set L₀ : ℝ := max (Real.exp 1) (max (2 * |Real.log a|) ((8 / c) ^ 2))
  filter_upwards [Ioo_mem_nhdsGT ha,
    tendsto_log_one_div_atTop_nhdsGT_zero.eventually_ge_atTop L₀] with ε hε hL
  have hL_ge_e : Real.exp 1 ≤ Real.log (1 / ε) := (le_max_left _ _).trans hL
  have hL_ge_a : 2 * |Real.log a| ≤ Real.log (1 / ε) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hL_ge_c : (8 / c) ^ 2 ≤ Real.log (1 / ε) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hL_pos : 0 < Real.log (1 / ε) := lt_of_lt_of_le (Real.exp_pos 1) hL_ge_e
  have hLL_ge1 : 1 ≤ Real.log (Real.log (1 / ε)) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.log (1 / ε)) := Real.log_le_log (Real.exp_pos 1) hL_ge_e
  have hLL_sq_le : (Real.log (Real.log (1 / ε))) ^ 2 ≤ 2 * Real.log (1 / ε) := by
    set u : ℝ := Real.log (Real.log (1 / ε))
    have hu_nonneg : 0 ≤ u := by linarith
    have hexp := Real.sum_le_exp_of_nonneg hu_nonneg 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      pow_zero, div_one, pow_one] at hexp
    have hexp_u : Real.exp u = Real.log (1 / ε) := Real.exp_log hL_pos
    nlinarith
  have hLL_le_c : Real.log (Real.log (1 / ε)) ≤ (c / 4) * Real.log (1 / ε) := by
    have hprod_sq : ((8 / c) * Real.log (Real.log (1 / ε))) ^ 2 ≤ (2 * Real.log (1 / ε)) ^ 2 := by
      have hmul : (8 / c) ^ 2 * (Real.log (Real.log (1 / ε))) ^ 2 ≤
          Real.log (1 / ε) * (2 * Real.log (1 / ε)) :=
        mul_le_mul hL_ge_c hLL_sq_le (sq_nonneg _) hL_pos.le
      nlinarith
    have h8c_nonneg : 0 ≤ (8 / c) * Real.log (Real.log (1 / ε)) := by positivity
    have h3 : (8 / c) * Real.log (Real.log (1 / ε)) ≤ 2 * Real.log (1 / ε) := by
      nlinarith
    have h4 : 8 * Real.log (Real.log (1 / ε)) ≤ 2 * c * Real.log (1 / ε) := by
      have := mul_le_mul_of_nonneg_left h3 hc.le
      have hcancel : c * ((8 / c) * Real.log (Real.log (1 / ε))) =
          8 * Real.log (Real.log (1 / ε)) := by
        field_simp [hc.ne']
      linarith
    linarith
  have hlog_ae_ge : (1 / 2) * Real.log (1 / ε) ≤ Real.log (a / ε) := by
    rw [div_eq_mul_one_div (a := a), Real.log_mul ha.ne' (one_div_pos.mpr hε.1).ne']
    have := neg_abs_le (Real.log a)
    linarith
  have hlog_ae_sq : (1 / 4) * (Real.log (1 / ε)) ^ 2 ≤ (Real.log (a / ε)) ^ 2 := by
    nlinarith
  rw [Real.norm_of_nonneg (mul_nonneg hL_pos.le (by linarith)),
    Real.norm_of_nonneg (sq_nonneg _)]
  calc Real.log (1 / ε) * Real.log (Real.log (1 / ε))
      ≤ Real.log (1 / ε) * ((c / 4) * Real.log (1 / ε)) :=
        mul_le_mul_of_nonneg_left hLL_le_c hL_pos.le
    _ = c * ((1 / 4) * (Real.log (1 / ε)) ^ 2) := by ring
    _ ≤ c * (Real.log (a / ε)) ^ 2 := mul_le_mul_of_nonneg_left hlog_ae_sq hc.le

private lemma isLittleO_log_sq {a : ℝ} (ha : 0 < a) :
    (fun ε : ℝ ↦ Real.log (1 / ε)) =o[𝓝[>] 0] (fun ε : ℝ ↦ (Real.log (a / ε)) ^ 2) := by
  refine Asymptotics.IsLittleO.trans_isBigO ?_
    (Asymptotics.IsLittleO.isBigO (isLittleO_log_mul_log_log_sq ha))
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [tendsto_log_one_div_atTop_nhdsGT_zero.eventually_ge_atTop (Real.exp 1),
    tendsto_log_log_one_div_atTop_nhdsGT_zero.eventually_ge_atTop (1 / c)] with ε hL hLL
  have hL_pos : 0 < Real.log (1 / ε) := lt_of_lt_of_le (Real.exp_pos 1) hL
  have hLL_pos : 0 < Real.log (Real.log (1 / ε)) := lt_of_lt_of_le (one_div_pos.mpr hc) hLL
  rw [Real.norm_of_nonneg hL_pos.le, Real.norm_of_nonneg (mul_nonneg hL_pos.le hLL_pos.le)]
  have hmul : (1 / c) * Real.log (1 / ε) ≤
      Real.log (Real.log (1 / ε)) * Real.log (1 / ε) :=
    mul_le_mul_of_nonneg_right hLL hL_pos.le
  have hcancel : c * ((1 / c) * Real.log (1 / ε)) = Real.log (1 / ε) := by
    field_simp [hc.ne']
  nlinarith

/-! ### Asymptotic Packing and Covering Lemmas (`Lemma 3.1` & `Lemma 3.3`) -/

private lemma packingRemainder_isBigO {a b : ℝ} (ha : 0 < a) :
    (fun ε : ℝ ↦ (gammaConst / 2) * Real.log (a / ε) + (b * gammaConst) / 2) =O[𝓝[>] 0]
      (fun ε : ℝ ↦ Real.log (1 / ε) * Real.log (Real.log (1 / ε))) := by
  rw [Asymptotics.isBigO_iff]
  set C₀ : ℝ := gammaConst / 2 + |(gammaConst / 2) * Real.log a + (b * gammaConst) / 2|
  refine ⟨max C₀ 1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT ha,
    tendsto_log_one_div_atTop_nhdsGT_zero.eventually_ge_atTop (Real.exp 1)] with ε hε hL
  have hL_pos : 0 < Real.log (1 / ε) := lt_of_lt_of_le (Real.exp_pos 1) hL
  have hLL_ge1 : 1 ≤ Real.log (Real.log (1 / ε)) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.log (1 / ε)) := Real.log_le_log (Real.exp_pos 1) hL
  set B : ℝ := Real.log (1 / ε) * Real.log (Real.log (1 / ε))
  have hB_pos : 0 < B := mul_pos hL_pos (by linarith)
  have hL_le_B : Real.log (1 / ε) ≤ B := by dsimp [B]; nlinarith
  have hexp1 : 1 < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
  have h1_le_B : 1 ≤ B := by
    dsimp [B]
    nlinarith
  have hsplit : (gammaConst / 2) * Real.log (a / ε) + (b * gammaConst) / 2 =
      (gammaConst / 2) * Real.log (1 / ε) +
        ((gammaConst / 2) * Real.log a + (b * gammaConst) / 2) := by
    rw [div_eq_mul_one_div (a := a), Real.log_mul ha.ne' (one_div_pos.mpr hε.1).ne']
    ring
  rw [hsplit, Real.norm_eq_abs, Real.norm_of_nonneg hB_pos.le]
  calc |(gammaConst / 2) * Real.log (1 / ε) +
          ((gammaConst / 2) * Real.log a + (b * gammaConst) / 2)|
      ≤ |(gammaConst / 2) * Real.log (1 / ε)| +
          |(gammaConst / 2) * Real.log a + (b * gammaConst) / 2| := abs_add_le _ _
    _ = (gammaConst / 2) * Real.log (1 / ε) +
          |(gammaConst / 2) * Real.log a + (b * gammaConst) / 2| := by
        rw [abs_mul, abs_of_pos (div_pos gammaConst_pos (by norm_num)), abs_of_pos hL_pos]
    _ ≤ (gammaConst / 2) * B +
          |(gammaConst / 2) * Real.log a + (b * gammaConst) / 2| * B := by
        refine add_le_add (mul_le_mul_of_nonneg_left hL_le_B
          (div_pos gammaConst_pos (by norm_num)).le) ?_
        nlinarith [abs_nonneg ((gammaConst / 2) * Real.log a + (b * gammaConst) / 2)]
    _ = C₀ * B := by dsimp [C₀]; ring
    _ ≤ max C₀ 1 * B := mul_le_mul_of_nonneg_right (le_max_left C₀ 1) hB_pos.le

private lemma coveringRemainder_isBigO {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (fun ε : ℝ ↦ (gammaConst / b) * Real.log (1 / ε) * Real.log ((coveringCutoff a b ε : ℝ) + 1) +
      coverConstK4 b * Real.log (1 / ε) +
      coverConstK5 a b * Real.log ((coveringCutoff a b ε : ℝ) + 1) +
      coverConstK6 a b) =O[𝓝[>] 0]
      (fun ε : ℝ ↦ Real.log (1 / ε) * Real.log (Real.log (1 / ε))) := by
  rw [Asymptotics.isBigO_iff]
  set C₁ : ℝ :=
    2 * (gammaConst / b) + |coverConstK4 b| + 2 * |coverConstK5 a b| + |coverConstK6 a b|
  refine ⟨max C₁ 1, ?_⟩
  set L₁ : ℝ := max (Real.exp 1) (max (2 * |Real.log a|)
    (max (2 / b + 1) (max (2 * |coverConstK3 b| + 1) 2)))
  filter_upwards [Ioo_mem_nhdsGT ha,
    tendsto_log_one_div_atTop_nhdsGT_zero.eventually_ge_atTop L₁] with ε hε hL
  have hL_ge_e : Real.exp 1 ≤ Real.log (1 / ε) := (le_max_left _ _).trans hL
  have hL_ge_a : 2 * |Real.log a| ≤ Real.log (1 / ε) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hL_ge_b : 2 / b + 1 ≤ Real.log (1 / ε) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  have hL_ge_K3 : 2 * |coverConstK3 b| + 1 ≤ Real.log (1 / ε) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hL)))
  have hL_pos : 0 < Real.log (1 / ε) := lt_of_lt_of_le (Real.exp_pos 1) hL_ge_e
  have hLL_ge1 : 1 ≤ Real.log (Real.log (1 / ε)) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.log (1 / ε)) := Real.log_le_log (Real.exp_pos 1) hL_ge_e
  have hC2_ge1 : (1 : ℝ) ≤ (coveringCutoff a b ε : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (coveringCutoff a b ε : ℝ) := Nat.cast_nonneg _
    linarith
  have hC2_le_sq : (coveringCutoff a b ε : ℝ) + 1 ≤ (Real.log (1 / ε)) ^ 2 := by
    have h1 : (coveringCutoff a b ε : ℝ) ≤
        (1 / b) * Real.log ((2 * a) / (ε * (1 - Real.exp (-b)))) := by
      rw [coveringCutoff_cast_real_eq hb hε.1 hε.2]
      exact Int.floor_le _
    have hlog_split : (1 / b) * Real.log ((2 * a) / (ε * (1 - Real.exp (-b)))) =
        (1 / b) * Real.log (a / ε) + coverConstK1 b := by
      have h1eb : 0 < 1 - Real.exp (-b) := by
        have : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb)
        linarith
      have harg : (2 * a) / (ε * (1 - Real.exp (-b))) = (a / ε) * (2 / (1 - Real.exp (-b))) := by
        field_simp [hε.1.ne', h1eb.ne']
      rw [harg, Real.log_mul (div_pos ha hε.1).ne' (by positivity), coverConstK1_def]
      ring
    have hlog_ae_le : Real.log (a / ε) ≤ 2 * Real.log (1 / ε) := by
      rw [div_eq_mul_one_div (a := a), Real.log_mul ha.ne' (one_div_pos.mpr hε.1).ne']
      have := le_abs_self (Real.log a)
      linarith
    have hupper : (coveringCutoff a b ε : ℝ) + 1 ≤
        (2 / b) * Real.log (1 / ε) + coverConstK3 b := by
      have h1' : (coveringCutoff a b ε : ℝ) ≤ (1 / b) * Real.log (a / ε) + coverConstK1 b :=
        h1.trans_eq hlog_split
      rw [coverConstK3_def]
      have hmul_b : (1 / b) * Real.log (a / ε) ≤ (1 / b) * (2 * Real.log (1 / ε)) :=
        mul_le_mul_of_nonneg_left hlog_ae_le (one_div_nonneg.mpr hb.le)
      have hdiv : (1 / b) * (2 * Real.log (1 / ε)) = (2 / b) * Real.log (1 / ε) := by ring
      linarith
    have hk3_le : coverConstK3 b ≤ Real.log (1 / ε) :=
      (le_abs_self _).trans (by linarith [abs_nonneg (coverConstK3 b)])
    have hlin : (coveringCutoff a b ε : ℝ) + 1 ≤ (2 / b + 1) * Real.log (1 / ε) := by
      nlinarith
    nlinarith
  have hlogC2_nonneg : 0 ≤ Real.log ((coveringCutoff a b ε : ℝ) + 1) := Real.log_nonneg hC2_ge1
  have hlogC2_le : Real.log ((coveringCutoff a b ε : ℝ) + 1) ≤ 2 * Real.log (Real.log (1 / ε)) := by
    calc Real.log ((coveringCutoff a b ε : ℝ) + 1)
        ≤ Real.log ((Real.log (1 / ε)) ^ 2) := Real.log_le_log (by positivity) hC2_le_sq
      _ = 2 * Real.log (Real.log (1 / ε)) := by rw [Real.log_pow]; norm_num
  set B : ℝ := Real.log (1 / ε) * Real.log (Real.log (1 / ε))
  have hB_pos : 0 < B := mul_pos hL_pos (by linarith)
  have hL_le_B : Real.log (1 / ε) ≤ B := by
    dsimp [B]; nlinarith
  have hexp1 : 1 < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
  have hLL_le_B : Real.log (Real.log (1 / ε)) ≤ B := by
    dsimp [B]
    nlinarith
  have h1_le_B : 1 ≤ B := by linarith
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hB_pos.le]
  have habs_le : |(gammaConst / b) * Real.log (1 / ε) * Real.log ((coveringCutoff a b ε : ℝ) + 1) +
      coverConstK4 b * Real.log (1 / ε) +
      coverConstK5 a b * Real.log ((coveringCutoff a b ε : ℝ) + 1) +
      coverConstK6 a b| ≤ C₁ * B := by
    calc |(gammaConst / b) * Real.log (1 / ε) * Real.log ((coveringCutoff a b ε : ℝ) + 1) +
            coverConstK4 b * Real.log (1 / ε) +
            coverConstK5 a b * Real.log ((coveringCutoff a b ε : ℝ) + 1) +
            coverConstK6 a b|
        ≤ |(gammaConst / b) * Real.log (1 / ε) * Real.log ((coveringCutoff a b ε : ℝ) + 1)| +
            |coverConstK4 b * Real.log (1 / ε)| +
            |coverConstK5 a b * Real.log ((coveringCutoff a b ε : ℝ) + 1)| +
            |coverConstK6 a b| := by
          have t1 := abs_add_le
            ((gammaConst / b) * Real.log (1 / ε) * Real.log ((coveringCutoff a b ε : ℝ) + 1) +
              coverConstK4 b * Real.log (1 / ε) +
              coverConstK5 a b * Real.log ((coveringCutoff a b ε : ℝ) + 1)) (coverConstK6 a b)
          have t2 := abs_add_le
            ((gammaConst / b) * Real.log (1 / ε) * Real.log ((coveringCutoff a b ε : ℝ) + 1) +
              coverConstK4 b * Real.log (1 / ε))
            (coverConstK5 a b * Real.log ((coveringCutoff a b ε : ℝ) + 1))
          have t3 := abs_add_le
            ((gammaConst / b) * Real.log (1 / ε) * Real.log ((coveringCutoff a b ε : ℝ) + 1))
            (coverConstK4 b * Real.log (1 / ε))
          linarith
      _ = (gammaConst / b) * Real.log (1 / ε) * Real.log ((coveringCutoff a b ε : ℝ) + 1) +
            |coverConstK4 b| * Real.log (1 / ε) +
            |coverConstK5 a b| * Real.log ((coveringCutoff a b ε : ℝ) + 1) +
            |coverConstK6 a b| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_pos (div_pos gammaConst_pos hb), abs_of_pos hL_pos, abs_of_nonneg hlogC2_nonneg]
      _ ≤ (gammaConst / b) * Real.log (1 / ε) * (2 * Real.log (Real.log (1 / ε))) +
            |coverConstK4 b| * B +
            |coverConstK5 a b| * (2 * Real.log (Real.log (1 / ε))) +
            |coverConstK6 a b| * B := by
          have g1 :
              (gammaConst / b) * Real.log (1 / ε) * Real.log ((coveringCutoff a b ε : ℝ) + 1) ≤
                (gammaConst / b) * Real.log (1 / ε) * (2 * Real.log (Real.log (1 / ε))) :=
            mul_le_mul_of_nonneg_left hlogC2_le
              (mul_nonneg (div_pos gammaConst_pos hb).le hL_pos.le)
          have g2 : |coverConstK4 b| * Real.log (1 / ε) ≤ |coverConstK4 b| * B :=
            mul_le_mul_of_nonneg_left hL_le_B (abs_nonneg _)
          have g3 : |coverConstK5 a b| * Real.log ((coveringCutoff a b ε : ℝ) + 1) ≤
              |coverConstK5 a b| * (2 * Real.log (Real.log (1 / ε))) :=
            mul_le_mul_of_nonneg_left hlogC2_le (abs_nonneg _)
          have g4 : |coverConstK6 a b| ≤ |coverConstK6 a b| * B := by
            nlinarith [abs_nonneg (coverConstK6 a b)]
          linarith
      _ ≤ (2 * (gammaConst / b)) * B + |coverConstK4 b| * B +
            (2 * |coverConstK5 a b|) * B + |coverConstK6 a b| * B := by
          have e1 : (gammaConst / b) * Real.log (1 / ε) * (2 * Real.log (Real.log (1 / ε))) =
              (2 * (gammaConst / b)) * B := by dsimp [B]; ring
          have e3 : |coverConstK5 a b| * (2 * Real.log (Real.log (1 / ε))) ≤
              (2 * |coverConstK5 a b|) * B := by
            have : |coverConstK5 a b| * (2 * Real.log (Real.log (1 / ε))) =
                (2 * |coverConstK5 a b|) * Real.log (Real.log (1 / ε)) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_left hLL_le_B (by positivity)
          linarith
      _ = C₁ * B := by dsimp [C₁]; ring
  exact habs_le.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 1) hB_pos.le)

/-- **Lemma 3.1** (`\label{lem:packing}`, asymptotic form): for every $a, b > 0$, there exists a
family of finite $(2\epsilon)$-packings $\mathcal{P}_\epsilon \subset \mathcal{C}(a, b)$ of
cardinality $M_{2\epsilon}$ satisfying
$$\log_2 M_{2\epsilon} \ge \frac{\gamma}{2b} \left(\log\left(\frac{a}{\epsilon}\right)\right)^2
- o\left(\left(\log\left(\frac{a}{\epsilon}\right)\right)^2\right) \quad (\epsilon \to 0^+).$$ -/
theorem exists_two_mul_packing_ltiDecayClass {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ (P : ℝ → Set CausalLTISystem) (M : ℝ → ℕ) (rem : ℝ → ℝ),
      (∀ ε ∈ Set.Ioo 0 a,
        P ε ⊆ ltiDecayClass a b ∧
        Metric.IsSeparated (2 * Real.toNNReal ε) (P ε) ∧
        (P ε).encard = M ε ∧
        1 ≤ M ε ∧
        (gammaConst / (2 * b)) * (Real.log (a / ε)) ^ 2 - rem ε ≤ Real.logb 2 (M ε : ℝ)) ∧
      rem =o[𝓝[>] 0] (fun ε : ℝ ↦ (Real.log (a / ε)) ^ 2) := by
  refine ⟨packingSet a b,
    fun ε ↦ ∏ t ∈ Finset.range (packingCutoff a b ε + 1), (1 + packingSteps a b ε t),
    fun ε ↦ (gammaConst / 2) * Real.log (a / ε) + (b * gammaConst) / 2, ?_,
    (packingRemainder_isBigO ha).trans_isLittleO (isLittleO_log_mul_log_log_sq ha)⟩
  intro ε hε
  refine ⟨packingSet_subset_ltiDecayClass ha hb hε.1 hε.2,
    isSeparated_packingSet ha hb hε.1 hε.2,
    encard_packingSet ha hb hε.1 hε.2, ?_, ?_⟩
  · exact Finset.one_le_prod fun _ _ ↦ by omega
  · have hge := logb_card_packingSet_ge ha hb hε.1 hε.2
    linarith

/-- **Lemma 3.3** (`\label{lem:covering}`, asymptotic form): for every $a, b > 0$, there exists a
family of finite internal $\epsilon$-coverings $\mathcal{M}_\epsilon \subseteq \mathcal{C}(a, b)$
of cardinality $N_\epsilon$ satisfying
$$\log_2 N_\epsilon \le \frac{\gamma}{2b} \left(\log\left(\frac{a}{\epsilon}\right)\right)^2
+ o\left(\left(\log\left(\frac{a}{\epsilon}\right)\right)^2\right) \quad (\epsilon \to 0^+).$$ -/
theorem exists_covering_ltiDecayClass {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ (Cov : ℝ → Set CausalLTISystem) (N : ℝ → ℕ) (rem : ℝ → ℝ),
      (∀ ε ∈ Set.Ioo 0 a,
        Cov ε ⊆ ltiDecayClass a b ∧
        Metric.IsCover (Real.toNNReal ε) (ltiDecayClass a b) (Cov ε) ∧
        (Cov ε).encard = N ε ∧
        1 ≤ N ε ∧
        Real.logb 2 (N ε : ℝ) ≤ (gammaConst / (2 * b)) * (Real.log (a / ε)) ^ 2 + rem ε) ∧
      rem =o[𝓝[>] 0] (fun ε : ℝ ↦ (Real.log (a / ε)) ^ 2) := by
  refine ⟨coveringSet a b,
    fun ε ↦ ∏ t ∈ Finset.range (coveringCutoff a b ε + 1), coveringGridCount a b ε t,
    fun ε ↦ (gammaConst / b) * Real.log (1 / ε) * Real.log ((coveringCutoff a b ε : ℝ) + 1) +
      coverConstK4 b * Real.log (1 / ε) +
      coverConstK5 a b * Real.log ((coveringCutoff a b ε : ℝ) + 1) +
      coverConstK6 a b, ?_,
    (coveringRemainder_isBigO ha hb).trans_isLittleO (isLittleO_log_mul_log_log_sq ha)⟩
  intro ε hε
  refine ⟨coveringSet_subset_ltiDecayClass ha hε.1,
    isCover_coveringSet ha hb hε.1 hε.2,
    encard_coveringSet ha hε.1, ?_, ?_⟩
  · exact Finset.one_le_prod fun t _ ↦ coveringGridCount_pos ha hε.1 t
  · dsimp only
    linarith [logb_card_coveringSet_le ha hb hε.1 hε.2]

/-! ### Main Metric Entropy Scaling Theorems (`Corollary 3.4` & `Theorem 2.4`) -/

/-- **Corollary 3.4** (`\eqref{eq:our_rate_big_O}`): for every $a, b > 0$, as $\epsilon \to 0^+$,
$$\mathcal{E}(\epsilon; \mathcal{C}(a, b), \rho) =
\frac{\gamma}{2b} \left(\log\left(\frac{a}{\epsilon}\right)\right)^2 +
\mathcal{O}\!\left(\log\left(\frac{1}{\epsilon}\right)
\log\left(\log\left(\frac{1}{\epsilon}\right)\right)\right).$$ -/
theorem metricEntropy_ltiDecayClass_sub_isBigO {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (fun ε : ℝ ↦ metricEntropyReal ε (ltiDecayClass a b) -
      (gammaConst / (2 * b)) * (Real.log (a / ε)) ^ 2) =O[𝓝[>] 0]
      (fun ε : ℝ ↦ Real.log (1 / ε) * Real.log (Real.log (1 / ε))) := by
  obtain ⟨Cp, hCp⟩ := Asymptotics.isBigO_iff.mp (packingRemainder_isBigO ha)
  obtain ⟨Cc, hCc⟩ := Asymptotics.isBigO_iff.mp (coveringRemainder_isBigO ha hb)
  rw [Asymptotics.isBigO_iff]
  refine ⟨max Cp Cc, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT ha, hCp, hCc] with ε hε hremP hremC
  set M : ℕ := ∏ t ∈ Finset.range (packingCutoff a b ε + 1), (1 + packingSteps a b ε t)
  set N : ℕ := ∏ t ∈ Finset.range (coveringCutoff a b ε + 1), coveringGridCount a b ε t
  have hM1 : 1 ≤ M := Finset.one_le_prod fun _ _ ↦ by omega
  have hsand := metricEntropy_sandwiched_of_packing_covering (ε := Real.toNNReal ε) hM1
    (packingSet_subset_ltiDecayClass ha hb hε.1 hε.2)
    (isSeparated_packingSet ha hb hε.1 hε.2)
    (encard_packingSet ha hb hε.1 hε.2)
    (coveringSet_subset_ltiDecayClass ha hε.1)
    (isCover_coveringSet ha hb hε.1 hε.2)
    (encard_coveringSet_le a b ε)
  have hlow := (logb_card_packingSet_ge ha hb hε.1 hε.2).trans hsand.1
  have hhigh := hsand.2.trans (logb_card_coveringSet_le ha hb hε.1 hε.2)
  rw [← metricEntropyReal_def] at hlow hhigh
  set mainRate : ℝ := (gammaConst / (2 * b)) * (Real.log (a / ε)) ^ 2
  set remP : ℝ := (gammaConst / 2) * Real.log (a / ε) + (b * gammaConst) / 2
  set remC : ℝ := (gammaConst / b) * Real.log (1 / ε) * Real.log ((coveringCutoff a b ε : ℝ) + 1) +
    coverConstK4 b * Real.log (1 / ε) +
    coverConstK5 a b * Real.log ((coveringCutoff a b ε : ℝ) + 1) +
    coverConstK6 a b
  have hdiff_bounds : -|remP| ≤ metricEntropyReal ε (ltiDecayClass a b) - mainRate ∧
      metricEntropyReal ε (ltiDecayClass a b) - mainRate ≤ |remC| := by
    dsimp only [mainRate, remP, remC] at *
    refine ⟨?_, ?_⟩
    · have hlow' : -((gammaConst / 2) * Real.log (a / ε) + (b * gammaConst) / 2) ≤
          metricEntropyReal ε (ltiDecayClass a b) -
            (gammaConst / (2 * b)) * (Real.log (a / ε)) ^ 2 := by
        rw [le_sub_iff_add_le]
        linarith
      exact (neg_le_neg (le_abs_self _)).trans hlow'
    · have hpos := le_abs_self ((gammaConst / b) * Real.log (1 / ε) *
        Real.log ((coveringCutoff a b ε : ℝ) + 1) +
        coverConstK4 b * Real.log (1 / ε) +
        coverConstK5 a b * Real.log ((coveringCutoff a b ε : ℝ) + 1) +
        coverConstK6 a b)
      linarith
  have habs_le : |metricEntropyReal ε (ltiDecayClass a b) - mainRate| ≤ max |remP| |remC| :=
    abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans hdiff_bounds.1,
      hdiff_bounds.2.trans (le_max_right _ _)⟩
  rw [Real.norm_eq_abs] at hremP hremC ⊢
  have hmax_le :
      max |remP| |remC| ≤ max Cp Cc * ‖Real.log (1 / ε) * Real.log (Real.log (1 / ε))‖ := by
    refine max_le ?_ ?_
    · exact hremP.trans (mul_le_mul_of_nonneg_right (le_max_left Cp Cc) (norm_nonneg _))
    · exact hremC.trans (mul_le_mul_of_nonneg_right (le_max_right Cp Cc) (norm_nonneg _))
  exact habs_le.trans hmax_le

/-- **Theorem 2.4** (`\label{thm:my_entropy}`, `\eqref{eq:our_rate}`, asymptotic equivalence):
for every $a, b > 0$,
$$\mathcal{E}(\epsilon; \mathcal{C}(a, b), \rho) \sim
\frac{\gamma}{2b}\left(\log\left(\frac{a}{\epsilon}\right)\right)^2 \quad (\epsilon \to 0^+).$$ -/
theorem metricEntropy_ltiDecayClass_isEquivalent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (fun ε : ℝ ↦ metricEntropyReal ε (ltiDecayClass a b)) ~[𝓝[>] 0]
      (fun ε : ℝ ↦ (gammaConst / (2 * b)) * (Real.log (a / ε)) ^ 2) := by
  have h1 := (metricEntropy_ltiDecayClass_sub_isBigO ha hb).trans_isLittleO
    (isLittleO_log_mul_log_log_sq ha)
  have hc : gammaConst / (2 * b) ≠ 0 := (div_pos gammaConst_pos (by positivity)).ne'
  exact h1.const_mul_right hc

/-- **Theorem 2.4** (`\label{thm:my_entropy}`, `\eqref{eq:our_rate}`, limit form):
for every $a, b > 0$,
$$\lim_{\epsilon \to 0^+} \left|
\frac{\mathcal{E}(\epsilon; \mathcal{C}(a, b), \rho)}
{\frac{\gamma}{2b}\left(\log\left(\frac{a}{\epsilon}\right)\right)^2}
\right| = 1.$$ -/
theorem tendsto_abs_metricEntropy_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun ε : ℝ ↦
      |metricEntropyReal ε (ltiDecayClass a b) /
        ((gammaConst / (2 * b)) * (Real.log (a / ε)) ^ 2)|)
      (𝓝[>] 0) (𝓝 1) := by
  have hsub_o := metricEntropy_ltiDecayClass_isEquivalent ha hb
  have hzero : Tendsto (fun ε : ℝ ↦
      (metricEntropyReal ε (ltiDecayClass a b) -
        (gammaConst / (2 * b)) * (Real.log (a / ε)) ^ 2) /
        ((gammaConst / (2 * b)) * (Real.log (a / ε)) ^ 2)) (𝓝[>] 0) (𝓝 0) :=
    hsub_o.tendsto_div_nhds_zero
  have h1 : Tendsto (fun ε : ℝ ↦
      metricEntropyReal ε (ltiDecayClass a b) /
        ((gammaConst / (2 * b)) * (Real.log (a / ε)) ^ 2)) (𝓝[>] 0) (𝓝 1) := by
    have hadd : Tendsto (fun ε : ℝ ↦ 1 +
        (metricEntropyReal ε (ltiDecayClass a b) -
          (gammaConst / (2 * b)) * (Real.log (a / ε)) ^ 2) /
          ((gammaConst / (2 * b)) * (Real.log (a / ε)) ^ 2)) (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_const_nhds.add hzero
    refine hadd.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ha] with ε hε
    have hlog_pos : 0 < Real.log (a / ε) := Real.log_pos ((one_lt_div hε.1).mpr hε.2)
    have hrate_ne : (gammaConst / (2 * b)) * (Real.log (a / ε)) ^ 2 ≠ 0 :=
      (mul_pos (div_pos gammaConst_pos (by positivity)) (sq_pos_of_pos hlog_pos)).ne'
    field_simp [hrate_ne, gammaConst_pos.ne']
    ring
  have habs := (continuous_abs.tendsto 1).comp h1
  rw [abs_one] at habs
  exact habs

/-! ### Non-Vacuity on Concrete Intended-Domain LTI Systems -/

/-- Non-vacuity witness: for $a = 2, b = 1, \epsilon = 1/4$, the class $\mathcal{C}(2, 1)$ is
compact, contains both $0$ and the non-zero exponentially decaying LTI system $k[t] = 2 e^{-t}$,
their metric distance satisfies $\rho(\mathcal{L}, 0) \ge 2 > 1/2$, and
$\mathcal{E}(1/4; \mathcal{C}(2, 1), \rho) \ge 1 > 0$. -/
theorem nonvacuity_ltiDecayClass_and_entropy :
    let L₀ : CausalLTISystem := expDecaySystem 2 1 (by norm_num) (by norm_num)
    IsCompact (ltiDecayClass 2 1) ∧
      L₀ ∈ ltiDecayClass 2 1 ∧
      L₀ ≠ 0 ∧
      (2 : ℝ) ≤ dist L₀ 0 ∧
      0 < metricEntropyReal (1 / 4) (ltiDecayClass 2 1) := by
  intro L₀
  have hdist : (2 : ℝ) ≤ dist L₀ 0 := by
    have h0 : L₀.transfer 0 - (0 : CausalLTISystem).transfer 0 = 2 := by
      simp only [CausalLTISystem.transfer_def, zTransform_def]
      rw [tsum_eq_single 0]
      · simp [L₀, expDecaySystem_impulse]
      · intro t ht; simp [ht]
    calc (2 : ℝ) = ‖L₀.transfer 0 - (0 : CausalLTISystem).transfer 0‖ := by
          rw [h0, Complex.norm_ofNat]
      _ ≤ dist L₀ 0 := norm_apply_le_hardyInftyNorm
          (L₀.isInHardyInfty.sub (0 : CausalLTISystem).isInHardyInfty)
          (mem_ball_self zero_lt_one)
  refine ⟨isCompact_ltiDecayClass (by norm_num) (by norm_num),
    expDecaySystem_mem_ltiDecayClass 2 1 (by norm_num) (by norm_num),
    expDecaySystem_ne_zero 2 1 (by norm_num) (by norm_num), hdist, ?_⟩
  have hdist_gt : (2 : ℝ) * (1 / 4) < dist L₀ 0 := by linarith
  have hP_sub : ({0, L₀} : Set CausalLTISystem) ⊆ ltiDecayClass 2 1 := by
    intro x hx
    rcases hx with rfl | rfl
    · exact zero_mem_ltiDecayClass (by norm_num)
    · exact expDecaySystem_mem_ltiDecayClass 2 1 (by norm_num) (by norm_num)
  have hP_sep :
      Metric.IsSeparated (2 * Real.toNNReal (1 / 4)) ({0, L₀} : Set CausalLTISystem) := by
    intro x hx y hy hne
    have hcoe : (2 : ℝ≥0∞) * (Real.toNNReal (1 / 4) : ℝ≥0∞) = ENNReal.ofReal (2 * (1 / 4)) := by
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by norm_num),
        ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    rw [edist_dist, hcoe]
    refine (ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hne)).mpr ?_
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hne
    · rwa [dist_comm]
    · exact hdist_gt
    · exact absurd rfl hne
  have hP_card : ({0, L₀} : Set CausalLTISystem).encard = (2 : ℕ) := by
    rw [Set.encard_pair (expDecaySystem_ne_zero 2 1 (by norm_num) (by norm_num)).symm]
    rfl
  have hsand := metricEntropy_sandwiched_of_packing_covering (ε := Real.toNNReal (1 / 4))
    (by norm_num : 1 ≤ 2) hP_sub hP_sep hP_card
    (coveringSet_subset_ltiDecayClass (by norm_num) (by norm_num))
    (isCover_coveringSet (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (encard_coveringSet_le 2 1 (1 / 4))
  have hlogb2 : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by
    simp
  rw [← metricEntropyReal_def, hlogb2] at hsand
  linarith [hsand.1]

end Papers.arxiv_2211_15466
