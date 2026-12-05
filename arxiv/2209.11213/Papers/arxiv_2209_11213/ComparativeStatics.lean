module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Karim Banawan, Ahmed Arafa, and Karim G. Seddik, "Timely Multi-Process Estimation with Erasures",
arXiv:2209.11213 (v1), https://arxiv.org/abs/2209.11213. Original paper copyright (c) 2022 Karim
Banawan, Ahmed Arafa, and Karim G. Seddik, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_11213.OptimalThreshold
public import Papers.arxiv_2209_11213.StochasticDominance

/-!
# Comparative Statics of Optimal Thresholds and Minimum Sum MSE in $\epsilon$, $K$, and $f_{\max}$

This module formalizes the parameter comparative statics from Section V of Banawan, Arafa, and
Seddik, *"Timely Multi-Process Estimation with Erasures"* (`arXiv:2209.11213v1`), proving genuine
monotonicity of the Theorem 1 optimal threshold $\tau^*$ and optimal sum MSE $\beta^*$ with respect
to the erasure probability $\epsilon$, number of processes $K$, and sampling frequency budget
$f_{\max}$:

1. **Sampling Constraint Regimes and Binding Threshold Comparative Statics**:
   `samplingConstraintArg`, inactive regime ($f_{\max} \ge \mu$) where
   `optimalThreshold θ σ μ ε fmax = unconstrainedOptThreshold θ σ μ ε`, active regime
   ($0 < f_{\max} < \mu$), strict monotonicity of `constrainedThreshold` in $\epsilon \in [0, 1)$
   and $K \ge 1$, strict antitonicity of `constrainedThreshold` in $f_{\max} \in (0, \mu]$,
   antitonicity of `optimalThreshold` and `optimalSumMSE` in $f_{\max} \in (0, \infty)$, and
   binding-regime invariance in $(\boldsymbol{\theta}, \boldsymbol{\sigma})$.
2. **True Monotonicity of $\tau^*$ and $\beta^*$ in $\epsilon \in [0, 1)$**:
   Using `StochasticDominance`, proves `strictAntiOn_unconstrainedThresholdGap_eps`,
   `strictMonoOn_unconstrainedOptThreshold_eps`, `strictMonoOn_optimalThreshold_eps`, and
   `strictMonoOn_optimalSumMSE_eps` for every $f_{\max} > 0$.
3. **Symmetric $K$-Process Specialization and True Monotonicity in $K \ge 1$**:
   Closed-form symmetric formulas (`totalStationaryVar_const`, `marginalMSEG_const`,
   `marginalMSEGInv_const_eq_log`) and strict monotonicity in $K$
   (`unconstrainedOptThreshold_sym_lt_succ`, `optimalThreshold_sym_lt_succ`,
   `optimalSumMSE_per_process_sym_lt_succ`, `optimalSumMSE_sym_lt_succ`).

## Main declarations

* `Papers.arxiv_2209_11213.samplingConstraintArg`,
  `Papers.arxiv_2209_11213.optimalThreshold_eq_unconstrained_of_mu_le_fmax`,
  `Papers.arxiv_2209_11213.strictMonoOn_constrainedThreshold_eps`,
  `Papers.arxiv_2209_11213.constrainedThreshold_lt_succ`,
  `Papers.arxiv_2209_11213.strictAntiOn_constrainedThreshold_fmax`,
  `Papers.arxiv_2209_11213.antitoneOn_optimalThreshold_fmax`,
  `Papers.arxiv_2209_11213.antitoneOn_optimalSumMSE_fmax`:
  sampling-constraint comparative statics in $\epsilon$, $K$, and $f_{\max}$.
* `Papers.arxiv_2209_11213.strictMonoOn_unconstrainedOptThreshold_eps`,
  `Papers.arxiv_2209_11213.strictMonoOn_optimalThreshold_eps`,
  `Papers.arxiv_2209_11213.strictMonoOn_optimalSumMSE_eps`:
  strict increase of the Theorem 1 optimal threshold and optimal sum MSE in $\epsilon \in [0, 1)$.
* `Papers.arxiv_2209_11213.marginalMSEGInv_const_eq_log`,
  `Papers.arxiv_2209_11213.optimalThreshold_sym_lt_succ`,
  `Papers.arxiv_2209_11213.optimalSumMSE_sym_lt_succ`:
  symmetric $K$-process specialization and strict increase in $K$.

## Source correspondence

* Section V, Fig. 2 discussion (lines 281–289):
  `optimalThreshold_eq_unconstrained_of_mu_le_fmax`, `strictMonoOn_constrainedThreshold_eps`,
  `strictMonoOn_optimalThreshold_eps`, `strictMonoOn_optimalSumMSE_eps`,
  `antitoneOn_optimalThreshold_fmax`, `antitoneOn_optimalSumMSE_fmax`.
* Section V, Fig. 3 discussion (lines 290–299):
  `samplingConstraintArg_mul_K`, `strictMono_samplingConstraintArg_K`,
  `constrainedThreshold_lt_succ`, `marginalMSEGInv_const_eq_log`,
  `unconstrainedOptThreshold_sym_lt_succ`, `optimalThreshold_sym_lt_succ`,
  `optimalSumMSE_per_process_sym_lt_succ`, `optimalSumMSE_sym_lt_succ`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_11213

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Sampling Constraint Regimes and Binding Threshold Comparative Statics -/

/-- The positive-part sampling constraint argument
$\frac{1}{1 - \epsilon}\left[\frac{K}{f_{\max}} - \frac{K}{\mu}\right]^+$ appearing inside
$H^{-1}(\cdot)$ in Theorem 1. -/
def samplingConstraintArg (K : ℕ) (μ ε fmax : ℝ) : ℝ :=
  (1 / (1 - ε)) * max ((K : ℝ) / fmax - (K : ℝ) / μ) 0

/-- Unfolding lemma for `samplingConstraintArg`. -/
theorem samplingConstraintArg_def (K : ℕ) (μ ε fmax : ℝ) :
    samplingConstraintArg K μ ε fmax =
      (1 / (1 - ε)) * max ((K : ℝ) / fmax - (K : ℝ) / μ) 0 := by rfl

/-- `constrainedThreshold` expressed directly via `samplingConstraintArg`. -/
theorem constrainedThreshold_eq_epochWaitHInv_samplingConstraintArg (K : ℕ) (μ ε fmax : ℝ) :
    constrainedThreshold K μ ε fmax = epochWaitHInv K μ ε (samplingConstraintArg K μ ε fmax) := by
  rw [constrainedThreshold_def, samplingConstraintArg_def]

/-- For $\epsilon < 1$, `samplingConstraintArg` is nonnegative. -/
theorem samplingConstraintArg_nonneg (K : ℕ) (μ : ℝ) {ε : ℝ} (hε : ε < 1) (fmax : ℝ) :
    0 ≤ samplingConstraintArg K μ ε fmax := by
  rw [samplingConstraintArg_def]
  exact mul_nonneg (one_div_nonneg.mpr (sub_pos.mpr hε).le) (le_max_right _ 0)

/-- For $\epsilon < 1$, `samplingConstraintArg` equals `max (bindingAvgWait K μ ε fmax) 0`. -/
theorem samplingConstraintArg_eq_max_bindingAvgWait (K : ℕ) (μ : ℝ) {ε : ℝ}
    (hε : ε < 1) (fmax : ℝ) :
    samplingConstraintArg K μ ε fmax = max (bindingAvgWait K μ ε fmax) 0 := by
  rw [samplingConstraintArg_def, bindingAvgWait_def]
  have h1 : 0 ≤ 1 / (1 - ε) := one_div_nonneg.mpr (sub_pos.mpr hε).le
  rw [mul_max_of_nonneg _ _ h1, mul_zero]

/-- Inactive constraint regime ($0 < \mu \le f_{\max}$): `samplingConstraintArg` vanishes. -/
theorem samplingConstraintArg_eq_zero_of_mu_le_fmax (K : ℕ) {μ : ℝ} (hμ : 0 < μ)
    (ε : ℝ) {fmax : ℝ} (hμf : μ ≤ fmax) :
    samplingConstraintArg K μ ε fmax = 0 := by
  rw [samplingConstraintArg_def]
  have hdiv : (K : ℝ) / fmax ≤ (K : ℝ) / μ :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg K) hμ hμf
  rw [max_eq_right (sub_nonpos.mpr hdiv), mul_zero]

/-- Inactive constraint regime ($0 < \mu \le f_{\max}$): `constrainedThreshold` vanishes. -/
theorem constrainedThreshold_eq_zero_of_mu_le_fmax {K : ℕ} (hK : 1 ≤ K)
    {μ ε fmax : ℝ} (hμ : 0 < μ) (hμf : μ ≤ fmax) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    constrainedThreshold K μ ε fmax = 0 := by
  rw [constrainedThreshold_eq_epochWaitHInv_samplingConstraintArg,
    samplingConstraintArg_eq_zero_of_mu_le_fmax K hμ ε hμf,
    epochWaitHInv_zero hK hμ hε₀ hε₁]

/-- Inactive constraint regime ($0 < \mu \le f_{\max}$): the Theorem 1 optimal threshold reduces
identically to `unconstrainedOptThreshold θ σ μ ε`. -/
theorem optimalThreshold_eq_unconstrained_of_mu_le_fmax {K : ℕ} {θ σ : Fin K → ℝ}
    {μ ε fmax : ℝ} (hK : 1 ≤ K) (hμ : 0 < μ) (hμf : μ ≤ fmax) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) :
    optimalThreshold θ σ μ ε fmax = unconstrainedOptThreshold θ σ μ ε := by
  rw [optimalThreshold_def, constrainedThreshold_eq_zero_of_mu_le_fmax hK hμ hμf hε₀ hε₁,
    max_eq_left (unconstrainedOptThreshold_nonneg hK hμ hε₀ hε₁ hθ hσ)]

/-- Active constraint regime ($0 < f_{\max} \le \mu$): `samplingConstraintArg` coincides with
`bindingAvgWait`. -/
theorem samplingConstraintArg_eq_bindingAvgWait_of_fmax_le_mu (K : ℕ) {μ : ℝ}
    (ε : ℝ) {fmax : ℝ} (hf : 0 < fmax) (hfμ : fmax ≤ μ) :
    samplingConstraintArg K μ ε fmax = bindingAvgWait K μ ε fmax := by
  rw [samplingConstraintArg_def, bindingAvgWait_def]
  have hdiv : (K : ℝ) / μ ≤ (K : ℝ) / fmax :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg K) hf hfμ
  rw [max_eq_left (sub_nonneg.mpr hdiv)]

/-- Active constraint regime ($0 < f_{\max} < \mu$): `samplingConstraintArg` is strictly
positive. -/
theorem samplingConstraintArg_pos_of_fmax_lt_mu {K : ℕ} (hK : 1 ≤ K)
    {μ ε fmax : ℝ} (hf : 0 < fmax) (hfμ : fmax < μ) (hε : ε < 1) :
    0 < samplingConstraintArg K μ ε fmax := by
  rw [samplingConstraintArg_eq_bindingAvgWait_of_fmax_le_mu K ε hf hfμ.le]
  exact remark1_bindingAvgWait_pos hK hf hfμ hε

/-- Active constraint regime ($0 < f_{\max} < \mu$): `constrainedThreshold` is strictly positive. -/
theorem constrainedThreshold_pos_of_fmax_lt_mu {K : ℕ} (hK : 1 ≤ K)
    {μ ε fmax : ℝ} (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hf : 0 < fmax) (hfμ : fmax < μ) :
    0 < constrainedThreshold K μ ε fmax := by
  rw [constrainedThreshold_eq_epochWaitHInv_samplingConstraintArg]
  exact epochWaitHInv_pos hK hμ hε₀ hε₁ (samplingConstraintArg_pos_of_fmax_lt_mu hK hf hfμ hε₁)

/-- Strict monotonicity of `samplingConstraintArg` in $\epsilon \in [0, 1)$ when
$0 < f_{\max} < \mu$. -/
theorem strictMonoOn_samplingConstraintArg_eps {K : ℕ} (hK : 1 ≤ K)
    {μ fmax : ℝ} (hf : 0 < fmax) (hfμ : fmax < μ) :
    StrictMonoOn (fun ε ↦ samplingConstraintArg K μ ε fmax) (Set.Ico 0 1) := by
  have heq : (fun ε ↦ samplingConstraintArg K μ ε fmax) =
      (fun ε ↦ bindingAvgWait K μ ε fmax) := by
    ext ε; exact samplingConstraintArg_eq_bindingAvgWait_of_fmax_le_mu K ε hf hfμ.le
  rw [heq]; exact remark1_strictMonoOn_bindingAvgWait_eps hK hf hfμ

/-- True strict monotonicity of the constrained threshold
$\epsilon \mapsto H_\epsilon^{-1}\!\left(\frac{1}{1-\epsilon}\left[\frac{K}{f_{\max}} -
\frac{K}{\mu}\right]^+\right)$ on $[0, 1)$ when $0 < f_{\max} < \mu$ (both $H_\epsilon^{-1}$
and its argument vary jointly with $\epsilon$). -/
theorem strictMonoOn_constrainedThreshold_eps {K : ℕ} (hK : 1 ≤ K)
    {μ fmax : ℝ} (hμ : 0 < μ) (hf : 0 < fmax) (hfμ : fmax < μ) :
    StrictMonoOn (fun ε ↦ constrainedThreshold K μ ε fmax) (Set.Ico 0 1) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  simp only [constrainedThreshold_eq_epochWaitHInv_samplingConstraintArg]
  have hy₁ : 0 < samplingConstraintArg K μ ε₁ fmax :=
    samplingConstraintArg_pos_of_fmax_lt_mu hK hf hfμ hε₁.2
  have harg_lt : samplingConstraintArg K μ ε₁ fmax < samplingConstraintArg K μ ε₂ fmax :=
    strictMonoOn_samplingConstraintArg_eps hK hf hfμ hε₁ hε₂ hlt
  calc epochWaitHInv K μ ε₁ (samplingConstraintArg K μ ε₁ fmax)
      < epochWaitHInv K μ ε₂ (samplingConstraintArg K μ ε₁ fmax) :=
        strictMonoOn_epochWaitHInv_eps hK hμ hy₁ hε₁ hε₂ hlt
    _ < epochWaitHInv K μ ε₂ (samplingConstraintArg K μ ε₂ fmax) :=
        strictMonoOn_epochWaitHInv hK hμ hε₂.1 hε₂.2
          (Set.mem_Ici.mpr hy₁.le) (Set.mem_Ici.mpr (hy₁.trans harg_lt).le) harg_lt

/-- Exact linearity of `samplingConstraintArg` in $K$. -/
theorem samplingConstraintArg_mul_K (K : ℕ) (μ ε fmax : ℝ) :
    samplingConstraintArg K μ ε fmax =
      (K : ℝ) * samplingConstraintArg 1 μ ε fmax := by
  rw [samplingConstraintArg_def, samplingConstraintArg_def]
  have hrew : (K : ℝ) / fmax - (K : ℝ) / μ =
      (K : ℝ) * (((1 : ℕ) : ℝ) / fmax - ((1 : ℕ) : ℝ) / μ) := by push_cast; ring
  have hmax : max ((K : ℝ) * (((1 : ℕ) : ℝ) / fmax - ((1 : ℕ) : ℝ) / μ)) 0 =
      (K : ℝ) * max (((1 : ℕ) : ℝ) / fmax - ((1 : ℕ) : ℝ) / μ) 0 := by
    have h := (mul_max_of_nonneg (((1 : ℕ) : ℝ) / fmax - ((1 : ℕ) : ℝ) / μ) 0
      (Nat.cast_nonneg K)).symm
    rwa [mul_zero] at h
  rw [hrew, hmax]; ring

/-- Strict monotonicity of `samplingConstraintArg` in $K \in \mathbb{N}$ when
$0 < f_{\max} < \mu$. -/
theorem strictMono_samplingConstraintArg_K {μ ε fmax : ℝ}
    (hf : 0 < fmax) (hfμ : fmax < μ) (hε : ε < 1) :
    StrictMono (fun K : ℕ ↦ samplingConstraintArg K μ ε fmax) := by
  intro K₁ K₂ hlt
  dsimp only
  rw [samplingConstraintArg_mul_K K₁, samplingConstraintArg_mul_K K₂]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt)
    (samplingConstraintArg_pos_of_fmax_lt_mu le_rfl hf hfμ hε)

/-- True strict monotonicity of `constrainedThreshold` in $K \ge 1$ when $0 < f_{\max} < \mu$
(both $H_K^{-1}$ and its argument vary jointly with $K$). -/
theorem constrainedThreshold_lt_succ {K : ℕ} (hK : 1 ≤ K) {μ ε fmax : ℝ}
    (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hf : 0 < fmax) (hfμ : fmax < μ) :
    constrainedThreshold K μ ε fmax < constrainedThreshold (K + 1) μ ε fmax := by
  rw [constrainedThreshold_eq_epochWaitHInv_samplingConstraintArg,
    constrainedThreshold_eq_epochWaitHInv_samplingConstraintArg]
  have hyK : 0 < samplingConstraintArg K μ ε fmax :=
    samplingConstraintArg_pos_of_fmax_lt_mu hK hf hfμ hε₁
  have harg_lt : samplingConstraintArg K μ ε fmax < samplingConstraintArg (K + 1) μ ε fmax :=
    strictMono_samplingConstraintArg_K hf hfμ hε₁ (Nat.lt_succ_self K)
  calc epochWaitHInv K μ ε (samplingConstraintArg K μ ε fmax)
      < epochWaitHInv (K + 1) μ ε (samplingConstraintArg K μ ε fmax) :=
        epochWaitHInv_lt_succ hK hμ hε₀ hε₁ hyK
    _ < epochWaitHInv (K + 1) μ ε (samplingConstraintArg (K + 1) μ ε fmax) :=
        strictMonoOn_epochWaitHInv (Nat.le_add_right_of_le hK) hμ hε₀ hε₁
          (Set.mem_Ici.mpr hyK.le) (Set.mem_Ici.mpr (hyK.trans harg_lt).le) harg_lt

/-- Strict antitonicity of `samplingConstraintArg` in $f_{\max} \in (0, \mu]$. -/
theorem strictAntiOn_samplingConstraintArg_fmax {K : ℕ} (hK : 1 ≤ K)
    {μ ε : ℝ} (hε : ε < 1) :
    StrictAntiOn (fun fmax ↦ samplingConstraintArg K μ ε fmax) (Set.Ioc 0 μ) := by
  intro f₁ hf₁ f₂ hf₂ hlt
  dsimp only
  rw [samplingConstraintArg_eq_bindingAvgWait_of_fmax_le_mu K ε hf₁.1 hf₁.2,
    samplingConstraintArg_eq_bindingAvgWait_of_fmax_le_mu K ε hf₂.1 hf₂.2,
    bindingAvgWait_def, bindingAvgWait_def]
  have hdiv : (K : ℝ) / f₂ < (K : ℝ) / f₁ :=
    div_lt_div_of_pos_left (Nat.cast_pos.mpr hK) hf₁.1 hlt
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right hdiv ((K : ℝ) / μ))
    (one_div_pos.mpr (sub_pos.mpr hε))

/-- Strict antitonicity of `constrainedThreshold` in $f_{\max} \in (0, \mu]$. -/
theorem strictAntiOn_constrainedThreshold_fmax {K : ℕ} (hK : 1 ≤ K)
    {μ ε : ℝ} (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    StrictAntiOn (fun fmax ↦ constrainedThreshold K μ ε fmax) (Set.Ioc 0 μ) := by
  intro f₁ hf₁ f₂ hf₂ hlt
  simp only [constrainedThreshold_eq_epochWaitHInv_samplingConstraintArg]
  exact strictMonoOn_epochWaitHInv hK hμ hε₀ hε₁
    (Set.mem_Ici.mpr (samplingConstraintArg_nonneg K μ hε₁ f₂))
    (Set.mem_Ici.mpr (samplingConstraintArg_nonneg K μ hε₁ f₁))
    (strictAntiOn_samplingConstraintArg_fmax hK hε₁ hf₁ hf₂ hlt)

/-- Antitonicity of the Theorem 1 optimal threshold $\tau^*$ in $f_{\max} \in (0, \infty)$. -/
theorem antitoneOn_optimalThreshold_fmax {K : ℕ} {θ σ : Fin K → ℝ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    AntitoneOn (fun fmax ↦ optimalThreshold θ σ μ ε fmax) (Set.Ioi 0) := by
  intro f₁ hf₁ f₂ hf₂ hle
  simp only [optimalThreshold_def, constrainedThreshold_eq_epochWaitHInv_samplingConstraintArg]
  refine max_le_max_left _ ?_
  have hdiv : (K : ℝ) / f₂ ≤ (K : ℝ) / f₁ :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg K) hf₁ hle
  have harg : samplingConstraintArg K μ ε f₂ ≤ samplingConstraintArg K μ ε f₁ := by
    rw [samplingConstraintArg_def, samplingConstraintArg_def]
    exact mul_le_mul_of_nonneg_left (max_le_max_right 0 (sub_le_sub_right hdiv _))
      (one_div_nonneg.mpr (sub_pos.mpr hε₁).le)
  exact (strictMonoOn_epochWaitHInv hK hμ hε₀ hε₁).monotoneOn
    (Set.mem_Ici.mpr (samplingConstraintArg_nonneg K μ hε₁ f₂))
    (Set.mem_Ici.mpr (samplingConstraintArg_nonneg K μ hε₁ f₁)) harg

/-- Antitonicity of the Theorem 1 optimal sum MSE $\beta^*$ in $f_{\max} \in (0, \infty)$:
relaxing the sampling frequency constraint can only lower or maintain the optimal sum MSE. -/
theorem antitoneOn_optimalSumMSE_fmax {K : ℕ} {θ σ : Fin K → ℝ} {μ ε : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) :
    AntitoneOn (fun fmax ↦ optimalSumMSE θ σ μ ε fmax) (Set.Ioi 0) := by
  intro f₁ hf₁ f₂ hf₂ hle
  dsimp only
  have hmem₁ := (thm1_optimalWaitPolicy_minimizes_sumMSE hK hμ hε₀ hε₁ hθ hσ hf₁).1
  rw [mem_feasibleWaitPolicies_iff] at hmem₁
  have hval₁ := (thm1_optimalWaitPolicy_minimizes_sumMSE hK hμ hε₀ hε₁ hθ hσ hf₁).2.1
  have hmin₂ := (thm1_optimalWaitPolicy_minimizes_sumMSE hK hμ hε₀ hε₁ hθ hσ hf₂).2.2
  have hval₂ := (thm1_optimalWaitPolicy_minimizes_sumMSE hK hμ hε₀ hε₁ hθ hσ hf₂).2.1
  have hmem₂ : optimalWaitPolicy θ σ μ ε f₁ ∈ feasibleWaitPolicies K μ ε f₂ := by
    rw [mem_feasibleWaitPolicies_iff]
    refine ⟨hmem₁.1, hmem₁.2.1, ?_⟩
    have hdiv : (K : ℝ) / f₂ ≤ (K : ℝ) / f₁ :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg K) hf₁ hle
    have hbound : (1 / (1 - ε)) * ((K : ℝ) / f₂ - (K : ℝ) / μ) ≤
        (1 / (1 - ε)) * ((K : ℝ) / f₁ - (K : ℝ) / μ) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hdiv _)
        (one_div_nonneg.mpr (sub_pos.mpr hε₁).le)
    exact hbound.trans hmem₁.2.2
  have hle_mse : policySumMSE θ σ μ ε (optimalWaitPolicy θ σ μ ε f₂) ≤
      policySumMSE θ σ μ ε (optimalWaitPolicy θ σ μ ε f₁) := hmin₂ hmem₂
  rwa [hval₁, hval₂] at hle_mse

/-- When the sampling constraint binds (`unconstrainedOptThreshold ≤ constrainedThreshold`),
`optimalThreshold` equals `constrainedThreshold`, which is independent of
$(\boldsymbol{\theta}, \boldsymbol{\sigma})$. -/
theorem optimalThreshold_eq_constrained_of_le {K : ℕ} (θ σ : Fin K → ℝ) (μ ε fmax : ℝ)
    (hbind : unconstrainedOptThreshold θ σ μ ε ≤ constrainedThreshold K μ ε fmax) :
    optimalThreshold θ σ μ ε fmax = constrainedThreshold K μ ε fmax := by
  rw [optimalThreshold_def, max_eq_right hbind]

/-- Process-parameter invariance of `optimalThreshold` in the binding regime. -/
theorem optimalThreshold_eq_of_binding {K : ℕ} (θ₁ σ₁ θ₂ σ₂ : Fin K → ℝ) (μ ε fmax : ℝ)
    (h₁ : unconstrainedOptThreshold θ₁ σ₁ μ ε ≤ constrainedThreshold K μ ε fmax)
    (h₂ : unconstrainedOptThreshold θ₂ σ₂ μ ε ≤ constrainedThreshold K μ ε fmax) :
    optimalThreshold θ₁ σ₁ μ ε fmax = optimalThreshold θ₂ σ₂ μ ε fmax := by
  rw [optimalThreshold_eq_constrained_of_le θ₁ σ₁ μ ε fmax h₁,
    optimalThreshold_eq_constrained_of_le θ₂ σ₂ μ ε fmax h₂]

/-! ### 2. True Monotonicity of $\tau^*$ and $\beta^*$ in $\epsilon \in [0, 1)$ -/

/-- Closed form of the normalized incomplete Gamma function at $\rho = 1$:
$\gamma(x, 1) = 1 - e^{-x}$ for $x \ge 0$. -/
private theorem normIncompleteGamma_one_eq {x : ℝ} (hx : 0 ≤ x) :
    normIncompleteGamma x 1 = 1 - Real.exp (-x) := by
  rw [normIncompleteGamma_eq_integral le_rfl hx]
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, one_mul]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ -Real.exp (-t))
    (f' := fun t : ℝ ↦ Real.exp (-t))
    (fun t _ ↦ by
      have h := (hasDerivAt_id t).fun_neg.exp.fun_neg
      simpa using h)
    ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 x)
  rw [hftc, neg_zero, Real.exp_zero]; ring

/-- Exact Poisson-tail identity for the upper regularized incomplete Gamma function:
$1 - \gamma(x, \rho + 1) = e^{-x} \sum_{j = 0}^{\rho} \frac{x^j}{j!}$ for all $x \ge 0$ and
$\rho \in \mathbb{N}$. -/
private theorem one_sub_normIncompleteGamma_succ_eq_exp_mul_sum {x : ℝ} (hx : 0 ≤ x) (ρ : ℕ) :
    1 - normIncompleteGamma x (ρ + 1) =
      Real.exp (-x) * ∑ j ∈ Finset.range (ρ + 1), x ^ j / (j.factorial : ℝ) := by
  induction ρ with
  | zero =>
    rw [normIncompleteGamma_one_eq hx, Finset.sum_range_one, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, mul_one]
    ring
  | succ m ih =>
    rw [normIncompleteGamma_succ (Nat.succ_pos m) hx, Finset.sum_range_succ, mul_add]
    have hsub : 1 - (normIncompleteGamma x (m + 1) -
        x ^ (m + 1) * Real.exp (-x) / ((m + 1).factorial : ℝ)) =
        (1 - normIncompleteGamma x (m + 1)) +
          Real.exp (-x) * (x ^ (m + 1) / ((m + 1).factorial : ℝ)) := by ring
    rw [hsub, ih]

/-- Per-mode expected epoch duration $\mathbb{E}[\max(\tau, Z_\rho)] = \mathrm{erlangWaitTerm} +
\rho / \mu$. -/
private def erlangDurationTerm (μ τ : ℝ) (ρ : ℕ) : ℝ :=
  erlangWaitTerm μ τ ρ + (ρ : ℝ) / μ

/-- Exact increment of `erlangDurationTerm` from $\rho$ to $\rho + 1$:
$A(\rho + 1) - A(\rho) = \frac{1}{\mu}(1 - \gamma(\mu\tau, \rho + 1)) > 0$. -/
private theorem erlangDurationTerm_succ_sub {μ τ : ℝ} {ρ : ℕ}
    (hρ : 1 ≤ ρ) (hμ : 0 < μ) (hτ : 0 ≤ τ) :
    erlangDurationTerm μ τ (ρ + 1) - erlangDurationTerm μ τ ρ =
      (1 / μ) * (1 - normIncompleteGamma (μ * τ) (ρ + 1)) := by
  unfold erlangDurationTerm
  rw [erlangWaitTerm_def, erlangWaitTerm_def]
  have h1 := normIncompleteGamma_succ hρ (mul_nonneg hμ.le hτ)
  have h2 := normIncompleteGamma_succ (Nat.succ_pos ρ) (mul_nonneg hμ.le hτ)
  have hcancel :
      (((ρ + 1 : ℕ) : ℝ) / μ) *
          ((μ * τ) ^ (ρ + 1) * Real.exp (-(μ * τ)) / ((ρ + 1).factorial : ℝ)) =
        τ * ((μ * τ) ^ ρ * Real.exp (-(μ * τ)) / (ρ.factorial : ℝ)) := by
    rw [pow_succ, Nat.factorial_succ]
    have hρ1 : ((ρ + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero ρ)
    have hfac : (ρ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ρ)
    push_cast
    field_simp [hμ.ne', hρ1, hfac]
  have hμ0 : μ ≠ 0 := hμ.ne'
  rw [h2]
  have hstep1 : τ * normIncompleteGamma (μ * τ) (ρ + 1) -
      τ * normIncompleteGamma (μ * τ) ρ =
      -(τ * ((μ * τ) ^ ρ * Real.exp (-(μ * τ)) / (ρ.factorial : ℝ))) := by
    rw [h1]; ring
  have hcast : ((ρ + 1 : ℕ) : ℝ) = (ρ : ℝ) + 1 := by push_cast; rfl
  rw [hcast] at hcancel ⊢
  have halg :
      (τ * normIncompleteGamma (μ * τ) (ρ + 1) -
          ((ρ : ℝ) + 1) / μ *
            (normIncompleteGamma (μ * τ) (ρ + 1) -
              (μ * τ) ^ (ρ + 1) * Real.exp (-(μ * τ)) / ((ρ + 1).factorial : ℝ)) +
          ((ρ : ℝ) + 1) / μ) -
        (τ * normIncompleteGamma (μ * τ) ρ -
          (ρ : ℝ) / μ * normIncompleteGamma (μ * τ) (ρ + 1) + (ρ : ℝ) / μ) =
      (1 / μ) * (1 - normIncompleteGamma (μ * τ) (ρ + 1)) +
        ((τ * normIncompleteGamma (μ * τ) (ρ + 1) - τ * normIncompleteGamma (μ * τ) ρ) +
          (((ρ : ℝ) + 1) / μ) *
            ((μ * τ) ^ (ρ + 1) * Real.exp (-(μ * τ)) / ((ρ + 1).factorial : ℝ))) := by
    field_simp [hμ0]; ring
  rw [halg, hstep1, hcancel, neg_add_cancel, add_zero]

/-- Exact decrement of `erlangLaplaceTerm` from $\rho$ to $\rho + 1$:
$B_k(\rho) - B_k(\rho + 1) = \left(\frac{\mu}{2\theta_k + \mu}\right)^\rho
\left(1 - \frac{\mu}{2\theta_k + \mu}\right)
\bigl(1 - \gamma((2\theta_k + \mu)\tau, \rho + 1)\bigr)$. -/
private theorem erlangLaplaceTerm_sub_succ {μ θ_k τ : ℝ} {ρ : ℕ}
    (hρ : 1 ≤ ρ) (hμ : 0 < μ) (hθ : 0 < θ_k) (hτ : 0 ≤ τ) :
    erlangLaplaceTerm μ θ_k τ ρ - erlangLaplaceTerm μ θ_k τ (ρ + 1) =
      (μ / (2 * θ_k + μ)) ^ ρ * (1 - μ / (2 * θ_k + μ)) *
        (1 - normIncompleteGamma ((2 * θ_k + μ) * τ) (ρ + 1)) := by
  have h2θμ : 0 < 2 * θ_k + μ := by linarith
  rw [erlangLaplaceTerm_def, erlangLaplaceTerm_def,
    normIncompleteGamma_succ hρ (mul_nonneg hμ.le hτ),
    normIncompleteGamma_succ hρ (mul_nonneg h2θμ.le hτ),
    pow_succ (μ / (2 * θ_k + μ)) ρ]
  have hcancel :
      Real.exp (-2 * θ_k * τ) *
          ((μ * τ) ^ ρ * Real.exp (-(μ * τ)) / (ρ.factorial : ℝ)) =
        (μ / (2 * θ_k + μ)) ^ ρ *
          (((2 * θ_k + μ) * τ) ^ ρ * Real.exp (-((2 * θ_k + μ) * τ)) / (ρ.factorial : ℝ)) := by
    have hexp : Real.exp (-((2 * θ_k + μ) * τ)) =
        Real.exp (-2 * θ_k * τ) * Real.exp (-(μ * τ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp, mul_pow, mul_pow, div_pow]
    have hpow_ne : (2 * θ_k + μ) ^ ρ ≠ 0 := (pow_pos h2θμ ρ).ne'
    have hfac_ne : (ρ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ρ)
    field_simp [hpow_ne, hfac_ne]
  have htail :
      1 - (normIncompleteGamma ((2 * θ_k + μ) * τ) ρ -
          ((2 * θ_k + μ) * τ) ^ ρ * Real.exp (-((2 * θ_k + μ) * τ)) / (ρ.factorial : ℝ)) =
        1 - normIncompleteGamma ((2 * θ_k + μ) * τ) ρ +
          ((2 * θ_k + μ) * τ) ^ ρ * Real.exp (-((2 * θ_k + μ) * τ)) / (ρ.factorial : ℝ) := by ring
  linarith [hcancel, htail]

/-- Per-mode gap summand $I_k(\rho) = \frac{1}{2\theta_k}(1 - B_k(\rho)) - e^{-2\theta_k \tau}
A(\rho)$ appearing in `unconstrainedThresholdGap`. -/
private def erlangGapTerm (μ θ_k τ : ℝ) (ρ : ℕ) : ℝ :=
  (1 / (2 * θ_k)) * (1 - erlangLaplaceTerm μ θ_k τ ρ) -
    Real.exp (-2 * θ_k * τ) * erlangDurationTerm μ τ ρ

/-- Strict decrease of `erlangGapTerm μ θ_k τ ρ` in $\rho \ge 1$ for all $\mu > 0$, $\theta_k > 0$,
and $\tau \ge 0$. -/
private theorem erlangGapTerm_succ_lt {μ θ_k τ : ℝ} {ρ : ℕ}
    (hρ : 1 ≤ ρ) (hμ : 0 < μ) (hθ : 0 < θ_k) (hτ : 0 ≤ τ) :
    erlangGapTerm μ θ_k τ (ρ + 1) < erlangGapTerm μ θ_k τ ρ := by
  have h2θμ : 0 < 2 * θ_k + μ := by linarith
  have h2θ : 0 < 2 * θ_k := by linarith
  set r : ℝ := μ / (2 * θ_k + μ)
  have hr_pos : 0 < r := div_pos hμ h2θμ
  have hr_lt1 : r < 1 := (div_lt_one h2θμ).mpr (by linarith)
  have hdiff : erlangGapTerm μ θ_k τ (ρ + 1) - erlangGapTerm μ θ_k τ ρ =
      (1 / (2 * θ_k + μ)) * r ^ ρ * (1 - normIncompleteGamma ((2 * θ_k + μ) * τ) (ρ + 1)) -
        Real.exp (-2 * θ_k * τ) * ((1 / μ) * (1 - normIncompleteGamma (μ * τ) (ρ + 1))) := by
    have hB := erlangLaplaceTerm_sub_succ hρ hμ hθ hτ
    have hA := erlangDurationTerm_succ_sub hρ hμ hτ
    have hcoef : (1 / (2 * θ_k)) * (1 - r) = 1 / (2 * θ_k + μ) := by
      dsimp [r]; field_simp [h2θ.ne', h2θμ.ne']; ring
    unfold erlangGapTerm
    calc ((1 / (2 * θ_k)) * (1 - erlangLaplaceTerm μ θ_k τ (ρ + 1)) -
            Real.exp (-2 * θ_k * τ) * erlangDurationTerm μ τ (ρ + 1)) -
          ((1 / (2 * θ_k)) * (1 - erlangLaplaceTerm μ θ_k τ ρ) -
            Real.exp (-2 * θ_k * τ) * erlangDurationTerm μ τ ρ)
        = (1 / (2 * θ_k)) * (erlangLaplaceTerm μ θ_k τ ρ - erlangLaplaceTerm μ θ_k τ (ρ + 1)) -
            Real.exp (-2 * θ_k * τ) *
              (erlangDurationTerm μ τ (ρ + 1) - erlangDurationTerm μ τ ρ) := by ring
      _ = (1 / (2 * θ_k)) * (r ^ ρ * (1 - r) *
            (1 - normIncompleteGamma ((2 * θ_k + μ) * τ) (ρ + 1))) -
            Real.exp (-2 * θ_k * τ) * ((1 / μ) * (1 - normIncompleteGamma (μ * τ) (ρ + 1))) := by
          rw [hB, hA]
      _ = (1 / (2 * θ_k + μ)) * r ^ ρ *
            (1 - normIncompleteGamma ((2 * θ_k + μ) * τ) (ρ + 1)) -
            Real.exp (-2 * θ_k * τ) * ((1 / μ) * (1 - normIncompleteGamma (μ * τ) (ρ + 1))) := by
          rw [← hcoef]; ring
  rw [← sub_neg, hdiff,
    one_sub_normIncompleteGamma_succ_eq_exp_mul_sum (mul_nonneg h2θμ.le hτ) ρ,
    one_sub_normIncompleteGamma_succ_eq_exp_mul_sum (mul_nonneg hμ.le hτ) ρ]
  have hexp : Real.exp (-((2 * θ_k + μ) * τ)) = Real.exp (-2 * θ_k * τ) * Real.exp (-(μ * τ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hlhs_eq :
      (1 / (2 * θ_k + μ)) * r ^ ρ *
          (Real.exp (-((2 * θ_k + μ) * τ)) *
            ∑ j ∈ Finset.range (ρ + 1), ((2 * θ_k + μ) * τ) ^ j / (j.factorial : ℝ)) =
        (Real.exp (-2 * θ_k * τ) * Real.exp (-(μ * τ)) / μ) *
          ∑ j ∈ Finset.range (ρ + 1), r ^ (ρ + 1 - j) * ((μ * τ) ^ j / (j.factorial : ℝ)) := by
    rw [hexp, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ ρ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow_split : r ^ (ρ + 1) = r ^ (ρ + 1 - j) * r ^ j := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hmul_r : r * ((2 * θ_k + μ) * τ) = μ * τ := by
      dsimp [r]; field_simp [h2θμ.ne']
    have hpow_r : r ^ j * ((2 * θ_k + μ) * τ) ^ j = (μ * τ) ^ j := by
      rw [← mul_pow, hmul_r]
    have hr1 : (1 / (2 * θ_k + μ)) * r ^ ρ = r ^ (ρ + 1) / μ := by
      rw [pow_succ]; dsimp [r]; field_simp [hμ.ne', h2θμ.ne']
    calc (1 / (2 * θ_k + μ)) * r ^ ρ *
            (Real.exp (-2 * θ_k * τ) * Real.exp (-(μ * τ))) *
              (((2 * θ_k + μ) * τ) ^ j / (j.factorial : ℝ))
        = (Real.exp (-2 * θ_k * τ) * Real.exp (-(μ * τ)) / μ) *
            (r ^ (ρ + 1 - j) * ((r ^ j * ((2 * θ_k + μ) * τ) ^ j) / (j.factorial : ℝ))) := by
          rw [hr1, hpow_split]; ring
      _ = (Real.exp (-2 * θ_k * τ) * Real.exp (-(μ * τ)) / μ) *
            (r ^ (ρ + 1 - j) * ((μ * τ) ^ j / (j.factorial : ℝ))) := by rw [hpow_r]
  have hrhs_eq :
      Real.exp (-2 * θ_k * τ) *
          ((1 / μ) * (Real.exp (-(μ * τ)) *
            ∑ j ∈ Finset.range (ρ + 1), (μ * τ) ^ j / (j.factorial : ℝ))) =
        (Real.exp (-2 * θ_k * τ) * Real.exp (-(μ * τ)) / μ) *
          ∑ j ∈ Finset.range (ρ + 1), (μ * τ) ^ j / (j.factorial : ℝ) := by ring
  rw [hlhs_eq, hrhs_eq, sub_neg]
  have hpref : 0 < Real.exp (-2 * θ_k * τ) * Real.exp (-(μ * τ)) / μ := by positivity
  refine mul_lt_mul_of_pos_left ?_ hpref
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos ρ), ?_⟩
  · have hterm_nn : 0 ≤ (μ * τ) ^ j / (j.factorial : ℝ) := by positivity
    have hrpow_le : r ^ (ρ + 1 - j) ≤ 1 := pow_le_one₀ hr_pos.le hr_lt1.le
    calc r ^ (ρ + 1 - j) * ((μ * τ) ^ j / (j.factorial : ℝ))
        ≤ 1 * ((μ * τ) ^ j / (j.factorial : ℝ)) := mul_le_mul_of_nonneg_right hrpow_le hterm_nn
      _ = (μ * τ) ^ j / (j.factorial : ℝ) := one_mul _
  · simp only [Nat.sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    exact pow_lt_one₀ hr_pos.le hr_lt1 (Nat.succ_ne_zero ρ)

/-- Linear bound on `|erlangDurationTerm μ τ ρ|` for `StochasticDominance` series applications. -/
private theorem abs_erlangDurationTerm_le {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 ≤ τ) (ρ : ℕ) :
    |erlangDurationTerm μ τ ρ| ≤ (τ + 1 / μ) * ((ρ + 1 : ℕ) : ℝ) := by
  unfold erlangDurationTerm
  have h1 : (1 : ℝ) ≤ ((ρ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos ρ
  have hρ_le : (ρ : ℝ) ≤ ((ρ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ ρ
  have hnn : 0 ≤ erlangWaitTerm μ τ ρ + (ρ : ℝ) / μ := by
    cases ρ with
    | zero =>
      rw [erlangWaitTerm_def, Nat.cast_zero, zero_div, zero_mul, sub_zero, add_zero]
      exact mul_nonneg hτ (normIncompleteGamma_nonneg _ _)
    | succ m =>
      exact add_nonneg (erlangWaitTerm_nonneg (Nat.succ_pos m) hμ hτ) (by positivity)
  have hwait_le : erlangWaitTerm μ τ ρ ≤ τ := by
    cases ρ with
    | zero =>
      rw [erlangWaitTerm_def, Nat.cast_zero, zero_div, zero_mul, sub_zero]
      calc τ * normIncompleteGamma (μ * τ) 0 ≤ τ * 1 :=
            mul_le_mul_of_nonneg_left (normIncompleteGamma_le_one _ _) hτ
        _ = τ := mul_one τ
    | succ m => exact erlangWaitTerm_le hμ hτ
  have hdiv_eq : (ρ : ℝ) / μ = (1 / μ) * (ρ : ℝ) := by ring
  rw [abs_of_nonneg hnn]
  calc erlangWaitTerm μ τ ρ + (ρ : ℝ) / μ
      ≤ τ * 1 + (1 / μ) * (ρ : ℝ) := by linarith [hwait_le, hdiv_eq]
    _ ≤ τ * ((ρ + 1 : ℕ) : ℝ) + (1 / μ) * ((ρ + 1 : ℕ) : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hτ)
          (mul_le_mul_of_nonneg_left hρ_le (one_div_nonneg.mpr hμ.le))
    _ = (τ + 1 / μ) * ((ρ + 1 : ℕ) : ℝ) := by ring

/-- Linear bound on `|erlangGapTerm μ θ_k τ ρ|`. -/
private theorem abs_erlangGapTerm_le {μ θ_k τ : ℝ} (hμ : 0 < μ) (hθ : 0 < θ_k) (hτ : 0 ≤ τ)
    (ρ : ℕ) :
    |erlangGapTerm μ θ_k τ ρ| ≤
      (2 / (2 * θ_k) + (τ + 1 / μ)) * ((ρ + 1 : ℕ) : ℝ) := by
  unfold erlangGapTerm
  have h1 : (1 : ℝ) ≤ ((ρ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos ρ
  have hB : |1 - erlangLaplaceTerm μ θ_k τ ρ| ≤ 2 := by
    cases ρ with
    | zero =>
      rw [erlangLaplaceTerm_def, pow_zero, one_mul]
      have hB0_nn : 0 ≤ Real.exp (-2 * θ_k * τ) * normIncompleteGamma (μ * τ) 0 +
          (1 - normIncompleteGamma ((2 * θ_k + μ) * τ) 0) :=
        add_nonneg (mul_nonneg (Real.exp_pos _).le (normIncompleteGamma_nonneg _ _))
          (sub_nonneg.mpr (normIncompleteGamma_le_one _ _))
      have hexp1 : Real.exp (-2 * θ_k * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hB0_le2 : Real.exp (-2 * θ_k * τ) * normIncompleteGamma (μ * τ) 0 +
          (1 - normIncompleteGamma ((2 * θ_k + μ) * τ) 0) ≤ 2 := by
        have h1' : Real.exp (-2 * θ_k * τ) * normIncompleteGamma (μ * τ) 0 ≤ 1 := by
          calc Real.exp (-2 * θ_k * τ) * normIncompleteGamma (μ * τ) 0
              ≤ 1 * 1 := mul_le_mul hexp1 (normIncompleteGamma_le_one _ _)
                (normIncompleteGamma_nonneg _ _) zero_le_one
            _ = 1 := one_mul 1
        linarith [normIncompleteGamma_nonneg ((2 * θ_k + μ) * τ) 0]
      rw [abs_le]; constructor <;> linarith
    | succ m =>
      have hpos := erlangLaplaceTerm_pos (τ := τ) (Nat.succ_pos m) hμ hθ
      have hle := erlangLaplaceTerm_le_one (Nat.succ_pos m) hμ hθ hτ
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
  have hexp_le : Real.exp (-2 * θ_k * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hA := abs_erlangDurationTerm_le hμ hτ ρ
  have hc_nn : 0 ≤ 2 / (2 * θ_k) := by positivity
  calc |(1 / (2 * θ_k)) * (1 - erlangLaplaceTerm μ θ_k τ ρ) -
          Real.exp (-2 * θ_k * τ) * erlangDurationTerm μ τ ρ|
      ≤ |(1 / (2 * θ_k)) * (1 - erlangLaplaceTerm μ θ_k τ ρ)| +
          |Real.exp (-2 * θ_k * τ) * erlangDurationTerm μ τ ρ| := abs_sub _ _
    _ = (1 / (2 * θ_k)) * |1 - erlangLaplaceTerm μ θ_k τ ρ| +
          Real.exp (-2 * θ_k * τ) * |erlangDurationTerm μ τ ρ| := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * θ_k)),
          abs_of_pos (Real.exp_pos _)]
    _ ≤ (1 / (2 * θ_k)) * 2 + 1 * ((τ + 1 / μ) * ((ρ + 1 : ℕ) : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hB (by positivity))
          (mul_le_mul hexp_le hA (abs_nonneg _) zero_le_one)
    _ ≤ (2 / (2 * θ_k)) * ((ρ + 1 : ℕ) : ℝ) + (τ + 1 / μ) * ((ρ + 1 : ℕ) : ℝ) := by
        have h2 : (1 / (2 * θ_k)) * 2 = 2 / (2 * θ_k) := by ring
        rw [h2, one_mul]
        exact add_le_add (le_mul_of_one_le_right hc_nn h1) le_rfl
    _ = (2 / (2 * θ_k) + (τ + 1 / μ)) * ((ρ + 1 : ℕ) : ℝ) := by ring

/-- Negative-binomial series representation of `thresholdEpochDuration`. -/
private theorem thresholdEpochDuration_eq_tsum {K : ℕ} {μ ε τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hτ : 0 ≤ τ) :
    thresholdEpochDuration K μ ε τ =
      ∑' n : ℕ, negBinomWeight K ε n * erlangDurationTerm μ τ (n + K) := by
  rw [thresholdEpochDuration_def, epochWaitH_def]
  have hs1 : Summable (fun n : ℕ ↦ negBinomWeight K ε n * erlangWaitTerm μ τ (n + K)) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ negBinomWeight K ε n * τ)
      ((summable_negBinomWeight hK hε₀ hε₁).mul_right τ) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (negBinomWeight_nonneg hε₀ hε₁ n),
      abs_of_nonneg (erlangWaitTerm_nonneg (Nat.le_add_left_of_le hK) hμ hτ)]
    exact mul_le_mul_of_nonneg_left (erlangWaitTerm_le hμ hτ) (negBinomWeight_nonneg hε₀ hε₁ n)
  have hs2 : Summable (fun n : ℕ ↦ negBinomWeight K ε n * (((n + K : ℕ) : ℝ) / μ)) :=
    ((summable_mul_negBinomWeight hK hε₀ hε₁).div_const μ).congr fun n ↦ by ring
  have hmean : ∑' n : ℕ, negBinomWeight K ε n * (((n + K : ℕ) : ℝ) / μ) =
      (K : ℝ) / (μ * (1 - ε)) := by
    have hfun : (fun n : ℕ ↦ negBinomWeight K ε n * (((n + K : ℕ) : ℝ) / μ)) =
        fun n ↦ (((n + K : ℕ) : ℝ) * negBinomWeight K ε n) / μ := funext fun n ↦ by ring
    rw [hfun, tsum_div_const, tsum_mul_negBinomWeight hK hε₀ hε₁, div_div, mul_comm (1 - ε) μ]
  rw [← hmean, ← hs1.tsum_add hs2]
  refine tsum_congr fun n ↦ ?_
  unfold erlangDurationTerm; ring

/-- Negative-binomial series representation of the per-process gap component in
`unconstrainedThresholdGap`. -/
private theorem perProcessGap_eq_tsum {K : ℕ} {μ ε θ_k τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hθ : 0 < θ_k) (hτ : 0 ≤ τ) :
    (1 / (2 * θ_k)) * (1 - epochLaplaceF K μ ε θ_k τ) -
        Real.exp (-2 * θ_k * τ) * thresholdEpochDuration K μ ε τ =
      ∑' n : ℕ, negBinomWeight K ε n * erlangGapTerm μ θ_k τ (n + K) := by
  rw [epochLaplaceF_def, thresholdEpochDuration_eq_tsum hK hμ hε₀ hε₁ hτ]
  have hs_w : Summable (fun n : ℕ ↦ negBinomWeight K ε n) := summable_negBinomWeight hK hε₀ hε₁
  have hs_F : Summable (fun n : ℕ ↦ negBinomWeight K ε n * erlangLaplaceTerm μ θ_k τ (n + K)) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ negBinomWeight K ε n) hs_w fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (negBinomWeight_nonneg hε₀ hε₁ n),
      abs_of_nonneg (erlangLaplaceTerm_pos (τ := τ) (Nat.le_add_left_of_le hK) hμ hθ).le]
    exact mul_le_of_le_one_right (negBinomWeight_nonneg hε₀ hε₁ n)
      (erlangLaplaceTerm_le_one (Nat.le_add_left_of_le hK) hμ hθ hτ)
  have hs_1F : Summable (fun n : ℕ ↦
      negBinomWeight K ε n * ((1 / (2 * θ_k)) * (1 - erlangLaplaceTerm μ θ_k τ (n + K)))) := by
    have h := (hs_w.sub hs_F).mul_left (1 / (2 * θ_k))
    exact h.congr fun n ↦ by ring
  have hs_D : Summable (fun n : ℕ ↦
      negBinomWeight K ε n * (Real.exp (-2 * θ_k * τ) * erlangDurationTerm μ τ (n + K))) := by
    have h1 : Summable (fun n : ℕ ↦ negBinomWeight K ε n * erlangWaitTerm μ τ (n + K)) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ ↦ negBinomWeight K ε n * τ)
        (hs_w.mul_right τ) fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (negBinomWeight_nonneg hε₀ hε₁ n),
        abs_of_nonneg (erlangWaitTerm_nonneg (Nat.le_add_left_of_le hK) hμ hτ)]
      exact mul_le_mul_of_nonneg_left (erlangWaitTerm_le hμ hτ) (negBinomWeight_nonneg hε₀ hε₁ n)
    have h2 : Summable (fun n : ℕ ↦ negBinomWeight K ε n * (((n + K : ℕ) : ℝ) / μ)) :=
      ((summable_mul_negBinomWeight hK hε₀ hε₁).div_const μ).congr fun n ↦ by ring
    have h := (h1.add h2).mul_left (Real.exp (-2 * θ_k * τ))
    exact h.congr fun n ↦ by unfold erlangDurationTerm; ring
  have h1F_eq : (1 / (2 * θ_k)) * (1 - ∑' n : ℕ, negBinomWeight K ε n *
        erlangLaplaceTerm μ θ_k τ (n + K)) =
      ∑' n : ℕ, negBinomWeight K ε n *
        ((1 / (2 * θ_k)) * (1 - erlangLaplaceTerm μ θ_k τ (n + K))) := by
    nth_rw 2 [← tsum_negBinomWeight hK hε₀ hε₁]
    rw [← hs_w.tsum_sub hs_F, ← tsum_mul_left]
    exact tsum_congr fun n ↦ by ring
  have hD_eq : Real.exp (-2 * θ_k * τ) *
        (∑' n : ℕ, negBinomWeight K ε n * erlangDurationTerm μ τ (n + K)) =
      ∑' n : ℕ, negBinomWeight K ε n *
        (Real.exp (-2 * θ_k * τ) * erlangDurationTerm μ τ (n + K)) := by
    rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by ring
  rw [h1F_eq, hD_eq, ← hs_1F.tsum_sub hs_D]
  refine tsum_congr fun n ↦ ?_
  unfold erlangGapTerm; ring

/-- Strict decrease of the unconstrained Dinkelbach gap $\epsilon \mapsto \psi_\epsilon(\tau)$
on $[0, 1)$ for every fixed $\tau \ge 0$. -/
theorem strictAntiOn_unconstrainedThresholdGap_eps {K : ℕ} {θ σ : Fin K → ℝ} {μ τ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (hτ : 0 ≤ τ) :
    StrictAntiOn (fun ε : ℝ ↦ unconstrainedThresholdGap θ σ μ ε τ) (Set.Ico 0 1) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  dsimp only
  rw [unconstrainedThresholdGap_eq_sum, unconstrainedThresholdGap_eq_sum]
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ ?_
  have hθk := hθ k
  have hpref : 0 < (σ k ^ 2 / (2 * θ k)) * (μ / (2 * θ k + μ)) :=
    mul_pos (div_pos (sq_pos_of_pos (hσ k)) (by linarith)) (div_pos hμ (by linarith))
  refine mul_lt_mul_of_pos_left ?_ hpref
  rw [perProcessGap_eq_tsum hK hμ hε₁.1 hε₁.2 hθk hτ,
    perProcessGap_eq_tsum hK hμ hε₂.1 hε₂.2 hθk hτ]
  refine strictAntiOn_tsum_negBinomWeight_eps hK
    (fun n ↦ by
      simpa only [add_right_comm] using
        erlangGapTerm_succ_lt (Nat.le_add_left_of_le hK) hμ hθk hτ)
    ⟨(2 / (2 * θ k) + (τ + 1 / μ)) * (K + 1 : ℕ), by positivity, fun n ↦ ?_⟩ hε₁ hε₂ hlt
  calc |erlangGapTerm μ (θ k) τ (n + K)|
      ≤ (2 / (2 * θ k) + (τ + 1 / μ)) * ((n + K + 1 : ℕ) : ℝ) :=
        abs_erlangGapTerm_le hμ hθk hτ (n + K)
    _ ≤ (2 / (2 * θ k) + (τ + 1 / μ)) * ((K + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hnat : n + K + 1 ≤ (K + 1) * (n + 1) := by nlinarith
        exact_mod_cast hnat

/-- Strict monotonicity of the unconstrained optimal threshold $\epsilon \mapsto \tau_0(\epsilon)$
on $[0, 1)$. -/
theorem strictMonoOn_unconstrainedOptThreshold_eps {K : ℕ} {θ σ : Fin K → ℝ} {μ : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) :
    StrictMonoOn (fun ε : ℝ ↦ unconstrainedOptThreshold θ σ μ ε) (Set.Ico 0 1) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  dsimp only
  have hτ₁_nn := unconstrainedOptThreshold_nonneg hK hμ hε₁.1 hε₁.2 hθ hσ
  have hgap_neg : unconstrainedThresholdGap θ σ μ ε₂ (unconstrainedOptThreshold θ σ μ ε₁) < 0 := by
    calc unconstrainedThresholdGap θ σ μ ε₂ (unconstrainedOptThreshold θ σ μ ε₁)
        < unconstrainedThresholdGap θ σ μ ε₁ (unconstrainedOptThreshold θ σ μ ε₁) :=
          strictAntiOn_unconstrainedThresholdGap_eps hK hμ hθ hσ hτ₁_nn hε₁ hε₂ hlt
      _ = 0 := unconstrainedThresholdGap_unconstrainedOptThreshold hK hμ hε₁.1 hε₁.2 hθ hσ
  exact (unconstrainedThresholdGap_neg_iff hK hμ hε₂.1 hε₂.2 hθ hσ hτ₁_nn).mp hgap_neg

/-- True strict monotonicity of the Theorem 1 optimal threshold
$\epsilon \mapsto \tau^*(K, f_{\max}, \epsilon, \boldsymbol{\theta}, \boldsymbol{\sigma})$ on
$[0, 1)$ for every sampling budget $f_{\max} > 0$ (covering both active and inactive regimes). -/
theorem strictMonoOn_optimalThreshold_eps {K : ℕ} {θ σ : Fin K → ℝ} {μ fmax : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (hfmax : 0 < fmax) :
    StrictMonoOn (fun ε : ℝ ↦ optimalThreshold θ σ μ ε fmax) (Set.Ico 0 1) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  dsimp only
  rcases lt_or_ge fmax μ with hfμ | hμf
  · rw [optimalThreshold_def, optimalThreshold_def]
    exact max_lt_max
      (strictMonoOn_unconstrainedOptThreshold_eps hK hμ hθ hσ hε₁ hε₂ hlt)
      (strictMonoOn_constrainedThreshold_eps hK hμ hfmax hfμ hε₁ hε₂ hlt)
  · rw [optimalThreshold_eq_unconstrained_of_mu_le_fmax hK hμ hμf hε₁.1 hε₁.2 hθ hσ,
      optimalThreshold_eq_unconstrained_of_mu_le_fmax hK hμ hμf hε₂.1 hε₂.2 hθ hσ]
    exact strictMonoOn_unconstrainedOptThreshold_eps hK hμ hθ hσ hε₁ hε₂ hlt

/-- True strict monotonicity of the Theorem 1 minimum sum MSE
$\epsilon \mapsto \beta^*(K, f_{\max}, \epsilon, \boldsymbol{\theta}, \boldsymbol{\sigma})$ on
$[0, 1)$ for every sampling budget $f_{\max} > 0$. -/
theorem strictMonoOn_optimalSumMSE_eps {K : ℕ} {θ σ : Fin K → ℝ} {μ fmax : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (hfmax : 0 < fmax) :
    StrictMonoOn (fun ε : ℝ ↦ optimalSumMSE θ σ μ ε fmax) (Set.Ico 0 1) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  dsimp only
  set τ₂ := optimalThreshold θ σ μ ε₂ fmax
  set β₂ := optimalSumMSE θ σ μ ε₂ fmax
  have hτ₂_pos : 0 < τ₂ := optimalThreshold_pos hK hμ hε₂.1 hε₂.2 hθ hσ fmax
  have hβ₂_le : β₂ ≤ marginalMSEG θ σ μ τ₂ :=
    optimalSumMSE_le_marginalMSEG_optimalThreshold hK hμ hε₂.1 hε₂.2 hθ hσ fmax
  have hfeas₁ : thresholdWaitPolicy τ₂ ∈ feasibleWaitPolicies K μ ε₁ fmax := by
    rw [mem_feasibleWaitPolicies_iff]
    refine ⟨ae_of_all _ (thresholdWaitPolicy_nonneg τ₂),
      integrable_thresholdWaitPolicy_epochServiceMeasure hK hμ hε₁.1 hε₁.2 hτ₂_pos.le, ?_⟩
    rw [policyExpectedWait_thresholdWaitPolicy hK hμ hε₁.1 hε₁.2 hτ₂_pos.le]
    have hH_gt : epochWaitH K μ ε₂ τ₂ < epochWaitH K μ ε₁ τ₂ :=
      strictAntiOn_epochWaitH_eps hK hμ hτ₂_pos hε₁ hε₂ hlt
    have hH₂_ge : (1 / (1 - ε₂)) * max ((K : ℝ) / fmax - (K : ℝ) / μ) 0 ≤
        epochWaitH K μ ε₂ τ₂ := by
      have hle_τ : constrainedThreshold K μ ε₂ fmax ≤ τ₂ := by
        dsimp [τ₂]; rw [optimalThreshold_def]; exact le_max_right _ _
      have hmono := (strictMonoOn_epochWaitH hK hμ hε₂.1 hε₂.2).monotoneOn
        (constrainedThreshold_nonneg hK hμ hε₂.1 hε₂.2 fmax) hτ₂_pos.le hle_τ
      rwa [epochWaitH_constrainedThreshold hK hμ hε₂.1 hε₂.2 fmax] at hmono
    have harg_le : (1 / (1 - ε₁)) * ((K : ℝ) / fmax - (K : ℝ) / μ) ≤
        (1 / (1 - ε₂)) * max ((K : ℝ) / fmax - (K : ℝ) / μ) 0 := by
      have h1 : 1 / (1 - ε₁) ≤ 1 / (1 - ε₂) :=
        one_div_le_one_div_of_le (sub_pos.mpr hε₂.2) (by linarith)
      calc (1 / (1 - ε₁)) * ((K : ℝ) / fmax - (K : ℝ) / μ)
          ≤ (1 / (1 - ε₁)) * max ((K : ℝ) / fmax - (K : ℝ) / μ) 0 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (one_div_nonneg.mpr (sub_pos.mpr hε₁.2).le)
        _ ≤ (1 / (1 - ε₂)) * max ((K : ℝ) / fmax - (K : ℝ) / μ) 0 :=
            mul_le_mul_of_nonneg_right h1 (le_max_right _ _)
    linarith
  have hD₁_pos : 0 < thresholdEpochDuration K μ ε₁ τ₂ :=
    thresholdEpochDuration_pos hK hμ hε₁.1 hε₁.2 hτ₂_pos.le
  have hD_le : thresholdEpochDuration K μ ε₁ τ₂ ≤ thresholdEpochDuration K μ ε₂ τ₂ := by
    rw [thresholdEpochDuration_eq_tsum hK hμ hε₁.1 hε₁.2 hτ₂_pos.le,
      thresholdEpochDuration_eq_tsum hK hμ hε₂.1 hε₂.2 hτ₂_pos.le]
    have hstrict := strictMonoOn_tsum_negBinomWeight_eps hK
      (a := fun n ↦ erlangDurationTerm μ τ₂ (n + K))
      (fun n ↦ by
        have hinc :=
          erlangDurationTerm_succ_sub (ρ := n + K) (Nat.le_add_left_of_le hK) hμ hτ₂_pos.le
        have hpos : 0 < (1 / μ) * (1 - normIncompleteGamma (μ * τ₂) (n + K + 1)) :=
          mul_pos (one_div_pos.mpr hμ) (sub_pos.mpr (normIncompleteGamma_lt_one (Nat.succ_pos _)))
        have hlt' : erlangDurationTerm μ τ₂ (n + K) < erlangDurationTerm μ τ₂ (n + K + 1) := by
          linarith
        rwa [add_right_comm n K 1] at hlt')
      ⟨(τ₂ + 1 / μ) * (K + 1 : ℕ), by positivity, fun n ↦ by
        calc |erlangDurationTerm μ τ₂ (n + K)|
            ≤ (τ₂ + 1 / μ) * ((n + K + 1 : ℕ) : ℝ) := abs_erlangDurationTerm_le hμ hτ₂_pos.le _
          _ ≤ (τ₂ + 1 / μ) * ((K + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
              rw [mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hnat : n + K + 1 ≤ (K + 1) * (n + 1) := by nlinarith
              exact_mod_cast hnat⟩ hε₁ hε₂ hlt
    exact hstrict.le
  have hgap_gt : unconstrainedThresholdGap θ σ μ ε₂ τ₂ <
      unconstrainedThresholdGap θ σ μ ε₁ τ₂ :=
    strictAntiOn_unconstrainedThresholdGap_eps hK hμ hθ hσ hτ₂_pos.le hε₁ hε₂ hlt
  have hbal₂ : thresholdSumMSENum θ σ μ ε₂ τ₂ - β₂ * thresholdEpochDuration K μ ε₂ τ₂ = 0 :=
    thm1_beta_star_eq hK hμ hε₂.1 hε₂.2 hθ hσ hfmax
  have hND_lt : thresholdSumMSENum θ σ μ ε₁ τ₂ - β₂ * thresholdEpochDuration K μ ε₁ τ₂ < 0 := by
    rw [unconstrainedThresholdGap_def, unconstrainedThresholdGap_def] at hgap_gt
    have hmul : (marginalMSEG θ σ μ τ₂ - β₂) * thresholdEpochDuration K μ ε₁ τ₂ ≤
        (marginalMSEG θ σ μ τ₂ - β₂) * thresholdEpochDuration K μ ε₂ τ₂ :=
      mul_le_mul_of_nonneg_left hD_le (sub_nonneg.mpr hβ₂_le)
    linarith
  have hmse₁_lt : thresholdSumMSE θ σ μ ε₁ τ₂ < β₂ := by
    rw [thresholdSumMSE_def, div_lt_iff₀ hD₁_pos]; linarith
  have hopt₁ := thm1_optimalWaitPolicy_minimizes_sumMSE hK hμ hε₁.1 hε₁.2 hθ hσ hfmax
  have hle_opt : optimalSumMSE θ σ μ ε₁ fmax ≤ thresholdSumMSE θ σ μ ε₁ τ₂ := by
    rw [← hopt₁.2.1, ← policySumMSE_thresholdWaitPolicy hK hμ hε₁.1 hε₁.2 hθ hτ₂_pos.le]
    exact hopt₁.2.2 hfeas₁
  exact lt_of_le_of_lt hle_opt hmse₁_lt

/-! ### 3. Symmetric $K$-Process Specialization and Monotonicity in $K$ -/

/-- Total stationary variance of a symmetric $K$-process system:
$K \frac{\sigma_0^2}{2\theta_0}$. -/
theorem totalStationaryVar_const (K : ℕ) (θ₀ σ₀ : ℝ) :
    totalStationaryVar (fun _ : Fin K ↦ θ₀) (fun _ : Fin K ↦ σ₀) =
      (K : ℝ) * (σ₀ ^ 2 / (2 * θ₀)) := by
  rw [totalStationaryVar_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Marginal sum-MSE function of a symmetric $K$-process system. -/
theorem marginalMSEG_const (K : ℕ) (θ₀ σ₀ μ τ : ℝ) :
    marginalMSEG (fun _ : Fin K ↦ θ₀) (fun _ : Fin K ↦ σ₀) μ τ =
      (K : ℝ) * (σ₀ ^ 2 / (2 * θ₀)) *
        (1 - (μ / (2 * θ₀ + μ)) * Real.exp (-2 * θ₀ * τ)) := by
  rw [marginalMSEG_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc]

/-- Zero-threshold marginal sum-MSE of a symmetric $K$-process system:
$K \frac{\sigma_0^2}{2\theta_0 + \mu}$. -/
theorem marginalMSEG_const_zero (K : ℕ) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (σ₀ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    marginalMSEG (fun _ : Fin K ↦ θ₀) (fun _ : Fin K ↦ σ₀) μ 0 =
      (K : ℝ) * (σ₀ ^ 2 / (2 * θ₀ + μ)) := by
  rw [marginalMSEG_zero (fun _ ↦ hθ₀) hμ, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- Direct evaluation of `marginalMSEG` at the explicit logarithmic inverse for a symmetric
$K$-process system. -/
theorem marginalMSEG_const_eval_log {K : ℕ} (hK : 1 ≤ K) {θ₀ σ₀ μ β : ℝ}
    (hθ₀ : 0 < θ₀) (hσ₀ : 0 < σ₀) (hμ : 0 < μ)
    (hβ : β < (K : ℝ) * (σ₀ ^ 2 / (2 * θ₀))) :
    marginalMSEG (fun _ : Fin K ↦ θ₀) (fun _ : Fin K ↦ σ₀) μ
      (-(1 / (2 * θ₀)) *
        Real.log (((2 * θ₀ + μ) / μ) * (1 - 2 * θ₀ * β / ((K : ℝ) * σ₀ ^ 2)))) = β := by
  rw [marginalMSEG_const]
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have h2θ₀ : 0 < 2 * θ₀ := by linarith
  have hσ₀_sq : 0 < σ₀ ^ 2 := sq_pos_of_pos hσ₀
  have hKσ_pos : 0 < (K : ℝ) * σ₀ ^ 2 := mul_pos hK_pos hσ₀_sq
  have h2θμ_pos : 0 < 2 * θ₀ + μ := by linarith
  have hβ_lt : 2 * θ₀ * β < (K : ℝ) * σ₀ ^ 2 := by
    have hmul := mul_lt_mul_of_pos_left hβ h2θ₀
    have hrhs : 2 * θ₀ * ((K : ℝ) * (σ₀ ^ 2 / (2 * θ₀))) = (K : ℝ) * σ₀ ^ 2 := by
      field_simp [h2θ₀.ne']
    linarith
  have h1_sub_pos : 0 < 1 - 2 * θ₀ * β / ((K : ℝ) * σ₀ ^ 2) := by
    rw [sub_pos, div_lt_one hKσ_pos]; exact hβ_lt
  have hlog_arg_pos : 0 < ((2 * θ₀ + μ) / μ) * (1 - 2 * θ₀ * β / ((K : ℝ) * σ₀ ^ 2)) :=
    mul_pos (div_pos h2θμ_pos hμ) h1_sub_pos
  have hexp_arg : -2 * θ₀ * (-(1 / (2 * θ₀)) *
      Real.log (((2 * θ₀ + μ) / μ) * (1 - 2 * θ₀ * β / ((K : ℝ) * σ₀ ^ 2)))) =
      Real.log (((2 * θ₀ + μ) / μ) * (1 - 2 * θ₀ * β / ((K : ℝ) * σ₀ ^ 2))) := by
    field_simp [h2θ₀.ne']
  rw [hexp_arg, Real.exp_log hlog_arg_pos]
  field_simp [h2θ₀.ne', hμ.ne', h2θμ_pos.ne', hK_pos.ne', hσ₀_sq.ne']; ring

/-- Closed-form logarithmic expression for `marginalMSEGInv` of a symmetric $K$-process system. -/
theorem marginalMSEGInv_const_eq_log {K : ℕ} (hK : 1 ≤ K) {θ₀ σ₀ μ β : ℝ}
    (hθ₀ : 0 < θ₀) (hσ₀ : 0 < σ₀) (hμ : 0 < μ)
    (hβ : β < (K : ℝ) * (σ₀ ^ 2 / (2 * θ₀))) :
    marginalMSEGInv (fun _ : Fin K ↦ θ₀) (fun _ : Fin K ↦ σ₀) μ β =
      -(1 / (2 * θ₀)) *
        Real.log (((2 * θ₀ + μ) / μ) * (1 - 2 * θ₀ * β / ((K : ℝ) * σ₀ ^ 2))) := by
  have hEq := marginalMSEG_const_eval_log hK hθ₀ hσ₀ hμ hβ
  nth_rw 1 [← hEq]
  exact marginalMSEGInv_marginalMSEG hK (fun _ ↦ hθ₀) (fun _ ↦ hσ₀) hμ _

/-- Strict increase of the unconstrained optimal threshold $\tau_0(K)$ in $K \ge 1$ for a
symmetric $K$-process system. -/
theorem unconstrainedOptThreshold_sym_lt_succ {K : ℕ} {θ₀ σ₀ μ ε : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hθ₀ : 0 < θ₀) (hσ₀ : 0 < σ₀) :
    unconstrainedOptThreshold (fun _ : Fin K ↦ θ₀) (fun _ : Fin K ↦ σ₀) μ ε <
      unconstrainedOptThreshold (fun _ : Fin (K + 1) ↦ θ₀) (fun _ : Fin (K + 1) ↦ σ₀) μ ε := by
  have hK1 : 1 ≤ K + 1 := Nat.le_add_right_of_le hK
  set τK := unconstrainedOptThreshold (fun _ : Fin K ↦ θ₀) (fun _ : Fin K ↦ σ₀) μ ε
  have hτK_nn : 0 ≤ τK :=
    unconstrainedOptThreshold_nonneg hK hμ hε₀ hε₁ (fun _ ↦ hθ₀) (fun _ ↦ hσ₀)
  have hgapK : unconstrainedThresholdGap (fun _ : Fin K ↦ θ₀) (fun _ : Fin K ↦ σ₀) μ ε τK = 0 :=
    unconstrainedThresholdGap_unconstrainedOptThreshold hK hμ hε₀ hε₁ (fun _ ↦ hθ₀) (fun _ ↦ hσ₀)
  have hpref : 0 < (σ₀ ^ 2 / (2 * θ₀)) * (μ / (2 * θ₀ + μ)) :=
    mul_pos (div_pos (sq_pos_of_pos hσ₀) (by linarith)) (div_pos hμ (by linarith))
  have hsumK_zero : ∑' n : ℕ, negBinomWeight K ε n * erlangGapTerm μ θ₀ τK (n + K) = 0 := by
    rw [unconstrainedThresholdGap_eq_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, perProcessGap_eq_tsum hK hμ hε₀ hε₁ hθ₀ hτK_nn] at hgapK
    have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
    have hmul_ne : (K : ℝ) * ((σ₀ ^ 2 / (2 * θ₀)) * (μ / (2 * θ₀ + μ))) ≠ 0 :=
      (mul_pos hK_pos hpref).ne'
    have hprod : (K : ℝ) * ((σ₀ ^ 2 / (2 * θ₀)) * (μ / (2 * θ₀ + μ))) *
        (∑' n : ℕ, negBinomWeight K ε n * erlangGapTerm μ θ₀ τK (n + K)) = 0 := by
      linarith
    exact (mul_eq_zero.mp hprod).resolve_left hmul_ne
  have hsumK1_lt :
      ∑' n : ℕ, negBinomWeight (K + 1) ε n * erlangGapTerm μ θ₀ τK (n + (K + 1)) < 0 := by
    rw [← hsumK_zero]
    exact tsum_negBinomWeight_succ_lt hK hε₀ hε₁
      (fun ρ hρ ↦ erlangGapTerm_succ_lt (le_trans hK hρ) hμ hθ₀ hτK_nn)
      ⟨2 / (2 * θ₀) + (τK + 1 / μ), by positivity, fun ρ ↦ abs_erlangGapTerm_le hμ hθ₀ hτK_nn ρ⟩
  have hgapK1_neg :
      unconstrainedThresholdGap (fun _ : Fin (K + 1) ↦ θ₀)
        (fun _ : Fin (K + 1) ↦ σ₀) μ ε τK < 0 := by
    rw [unconstrainedThresholdGap_eq_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, perProcessGap_eq_tsum hK1 hμ hε₀ hε₁ hθ₀ hτK_nn]
    have hK1_pos : 0 < ((K + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hK1
    exact mul_neg_of_pos_of_neg hK1_pos (mul_neg_of_pos_of_neg hpref hsumK1_lt)
  exact (unconstrainedThresholdGap_neg_iff hK1 hμ hε₀ hε₁ (fun _ ↦ hθ₀) (fun _ ↦ hσ₀) hτK_nn).mp
    hgapK1_neg

/-- True strict monotonicity of the Theorem 1 optimal threshold $\tau^*(K)$ in $K \ge 1$ for a
symmetric $K$-process system and every sampling budget $f_{\max} > 0$. -/
theorem optimalThreshold_sym_lt_succ {K : ℕ} {θ₀ σ₀ μ ε fmax : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ₀ : 0 < θ₀) (hσ₀ : 0 < σ₀) (hfmax : 0 < fmax) :
    optimalThreshold (fun _ : Fin K ↦ θ₀) (fun _ : Fin K ↦ σ₀) μ ε fmax <
      optimalThreshold (fun _ : Fin (K + 1) ↦ θ₀) (fun _ : Fin (K + 1) ↦ σ₀) μ ε fmax := by
  have hK1 : 1 ≤ K + 1 := Nat.le_add_right_of_le hK
  rcases lt_or_ge fmax μ with hfμ | hμf
  · rw [optimalThreshold_def, optimalThreshold_def]
    exact max_lt_max
      (unconstrainedOptThreshold_sym_lt_succ hK hμ hε₀ hε₁ hθ₀ hσ₀)
      (constrainedThreshold_lt_succ hK hμ hε₀ hε₁ hfmax hfμ)
  · rw [optimalThreshold_eq_unconstrained_of_mu_le_fmax hK hμ hμf hε₀ hε₁
        (fun _ ↦ hθ₀) (fun _ ↦ hσ₀),
      optimalThreshold_eq_unconstrained_of_mu_le_fmax hK1 hμ hμf hε₀ hε₁
        (fun _ ↦ hθ₀) (fun _ ↦ hσ₀)]
    exact unconstrainedOptThreshold_sym_lt_succ hK hμ hε₀ hε₁ hθ₀ hσ₀

/-- Strict increase of the per-process optimal MSE $\beta^*(K) / K$ in $K \ge 1$ for a symmetric
$K$-process system and every sampling budget $f_{\max} > 0$. -/
theorem optimalSumMSE_per_process_sym_lt_succ {K : ℕ} {θ₀ σ₀ μ ε fmax : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ₀ : 0 < θ₀) (hσ₀ : 0 < σ₀) (hfmax : 0 < fmax) :
    optimalSumMSE (fun _ : Fin K ↦ θ₀) (fun _ : Fin K ↦ σ₀) μ ε fmax / (K : ℝ) <
      optimalSumMSE (fun _ : Fin (K + 1) ↦ θ₀) (fun _ : Fin (K + 1) ↦ σ₀) μ ε fmax /
        ((K + 1 : ℕ) : ℝ) := by
  have hK1 : 1 ≤ K + 1 := Nat.le_add_right_of_le hK
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK1_pos : 0 < ((K + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hK1
  set τ₂ := optimalThreshold (fun _ : Fin (K + 1) ↦ θ₀) (fun _ : Fin (K + 1) ↦ σ₀) μ ε fmax
  set β₂ := optimalSumMSE (fun _ : Fin (K + 1) ↦ θ₀) (fun _ : Fin (K + 1) ↦ σ₀) μ ε fmax
  set b₂ := β₂ / ((K + 1 : ℕ) : ℝ)
  have hτ₂_pos : 0 < τ₂ :=
    optimalThreshold_pos hK1 hμ hε₀ hε₁ (fun _ ↦ hθ₀) (fun _ ↦ hσ₀) fmax
  have hfeasK : thresholdWaitPolicy τ₂ ∈ feasibleWaitPolicies K μ ε fmax := by
    rw [mem_feasibleWaitPolicies_iff]
    refine ⟨ae_of_all _ (thresholdWaitPolicy_nonneg τ₂),
      integrable_thresholdWaitPolicy_epochServiceMeasure hK hμ hε₀ hε₁ hτ₂_pos.le, ?_⟩
    rw [policyExpectedWait_thresholdWaitPolicy hK hμ hε₀ hε₁ hτ₂_pos.le]
    have hH_gt : epochWaitH (K + 1) μ ε τ₂ < epochWaitH K μ ε τ₂ :=
      epochWaitH_succ_lt hK hμ hε₀ hε₁ hτ₂_pos
    have hH₂_ge : (1 / (1 - ε)) * max (((K + 1 : ℕ) : ℝ) / fmax - ((K + 1 : ℕ) : ℝ) / μ) 0 ≤
        epochWaitH (K + 1) μ ε τ₂ := by
      have hle_τ : constrainedThreshold (K + 1) μ ε fmax ≤ τ₂ := by
        dsimp [τ₂]; rw [optimalThreshold_def]; exact le_max_right _ _
      have hmono := (strictMonoOn_epochWaitH hK1 hμ hε₀ hε₁).monotoneOn
        (constrainedThreshold_nonneg hK1 hμ hε₀ hε₁ fmax) hτ₂_pos.le hle_τ
      rwa [epochWaitH_constrainedThreshold hK1 hμ hε₀ hε₁ fmax] at hmono
    have harg_le : (1 / (1 - ε)) * ((K : ℝ) / fmax - (K : ℝ) / μ) ≤
        (1 / (1 - ε)) * max (((K + 1 : ℕ) : ℝ) / fmax - ((K + 1 : ℕ) : ℝ) / μ) 0 := by
      rw [← samplingConstraintArg_def]
      have harg_K_le :
          samplingConstraintArg K μ ε fmax ≤ samplingConstraintArg (K + 1) μ ε fmax := by
        rw [samplingConstraintArg_mul_K K, samplingConstraintArg_mul_K (K + 1)]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ K)
          (samplingConstraintArg_nonneg 1 μ hε₁ fmax)
      have hle_max : (1 / (1 - ε)) * ((K : ℝ) / fmax - (K : ℝ) / μ) ≤
          samplingConstraintArg K μ ε fmax := by
        rw [samplingConstraintArg_def]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (one_div_nonneg.mpr (sub_pos.mpr hε₁).le)
      exact hle_max.trans harg_K_le
    linarith
  set g_s := (σ₀ ^ 2 / (2 * θ₀)) * (1 - (μ / (2 * θ₀ + μ)) * Real.exp (-2 * θ₀ * τ₂))
  have hb₂_le : b₂ ≤ g_s := by
    have hle := optimalSumMSE_le_marginalMSEG_optimalThreshold hK1 hμ hε₀ hε₁
      (fun _ ↦ hθ₀) (fun _ ↦ hσ₀) fmax
    change β₂ ≤ marginalMSEG (fun _ : Fin (K + 1) ↦ θ₀) (fun _ : Fin (K + 1) ↦ σ₀) μ τ₂ at hle
    rw [marginalMSEG_const] at hle
    dsimp [b₂]; rw [div_le_iff₀ hK1_pos]; linarith
  have hD_le : thresholdEpochDuration K μ ε τ₂ ≤ thresholdEpochDuration (K + 1) μ ε τ₂ := by
    rw [thresholdEpochDuration_eq_tsum hK hμ hε₀ hε₁ hτ₂_pos.le,
      thresholdEpochDuration_eq_tsum hK1 hμ hε₀ hε₁ hτ₂_pos.le]
    exact (tsum_negBinomWeight_lt_succ hK hε₀ hε₁
      (fun ρ hρ ↦ by
        have hinc := erlangDurationTerm_succ_sub (le_trans hK hρ) hμ hτ₂_pos.le
        have hpos : 0 < (1 / μ) * (1 - normIncompleteGamma (μ * τ₂) (ρ + 1)) :=
          mul_pos (one_div_pos.mpr hμ) (sub_pos.mpr (normIncompleteGamma_lt_one (Nat.succ_pos _)))
        linarith)
      ⟨τ₂ + 1 / μ, by positivity, fun ρ ↦ abs_erlangDurationTerm_le hμ hτ₂_pos.le ρ⟩).le
  have hpref : 0 < (σ₀ ^ 2 / (2 * θ₀)) * (μ / (2 * θ₀ + μ)) :=
    mul_pos (div_pos (sq_pos_of_pos hσ₀) (by linarith)) (div_pos hμ (by linarith))
  have hgap_gt :
      (1 / (2 * θ₀)) * (1 - epochLaplaceF (K + 1) μ ε θ₀ τ₂) -
          Real.exp (-2 * θ₀ * τ₂) * thresholdEpochDuration (K + 1) μ ε τ₂ <
        (1 / (2 * θ₀)) * (1 - epochLaplaceF K μ ε θ₀ τ₂) -
          Real.exp (-2 * θ₀ * τ₂) * thresholdEpochDuration K μ ε τ₂ := by
    rw [perProcessGap_eq_tsum hK1 hμ hε₀ hε₁ hθ₀ hτ₂_pos.le,
      perProcessGap_eq_tsum hK hμ hε₀ hε₁ hθ₀ hτ₂_pos.le]
    exact tsum_negBinomWeight_succ_lt hK hε₀ hε₁
      (fun ρ hρ ↦ erlangGapTerm_succ_lt (le_trans hK hρ) hμ hθ₀ hτ₂_pos.le)
      ⟨2 / (2 * θ₀) + (τ₂ + 1 / μ), by positivity, fun ρ ↦ abs_erlangGapTerm_le hμ hθ₀ hτ₂_pos.le ρ⟩
  have hbal₂ : thresholdProcessMSENum (K + 1) μ ε θ₀ σ₀ τ₂ -
      b₂ * thresholdEpochDuration (K + 1) μ ε τ₂ = 0 := by
    have hbal := thm1_beta_star_eq hK1 hμ hε₀ hε₁ (fun _ ↦ hθ₀) (fun _ ↦ hσ₀) hfmax
    change thresholdSumMSENum (fun _ : Fin (K + 1) ↦ θ₀) (fun _ : Fin (K + 1) ↦ σ₀) μ ε τ₂ -
      β₂ * thresholdEpochDuration (K + 1) μ ε τ₂ = 0 at hbal
    rw [thresholdSumMSENum_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hbal
    dsimp [b₂]; field_simp [hK1_pos.ne'] at hbal ⊢; linarith
  have hrelK : g_s * thresholdEpochDuration K μ ε τ₂ - thresholdProcessMSENum K μ ε θ₀ σ₀ τ₂ =
      (σ₀ ^ 2 / (2 * θ₀)) * (μ / (2 * θ₀ + μ)) *
        ((1 / (2 * θ₀)) * (1 - epochLaplaceF K μ ε θ₀ τ₂) -
          Real.exp (-2 * θ₀ * τ₂) * thresholdEpochDuration K μ ε τ₂) := by
    rw [thresholdProcessMSENum_def]; dsimp [g_s]; ring
  have hrelK1 : g_s * thresholdEpochDuration (K + 1) μ ε τ₂ -
      thresholdProcessMSENum (K + 1) μ ε θ₀ σ₀ τ₂ =
      (σ₀ ^ 2 / (2 * θ₀)) * (μ / (2 * θ₀ + μ)) *
        ((1 / (2 * θ₀)) * (1 - epochLaplaceF (K + 1) μ ε θ₀ τ₂) -
          Real.exp (-2 * θ₀ * τ₂) * thresholdEpochDuration (K + 1) μ ε τ₂) := by
    rw [thresholdProcessMSENum_def]; dsimp [g_s]; ring
  have hgap_scaled := mul_lt_mul_of_pos_left hgap_gt hpref
  have hmul_D := mul_le_mul_of_nonneg_left hD_le (sub_nonneg.mpr hb₂_le)
  have hNDK_lt :
      thresholdProcessMSENum K μ ε θ₀ σ₀ τ₂ - b₂ * thresholdEpochDuration K μ ε τ₂ < 0 := by
    linarith
  have hDK_pos : 0 < thresholdEpochDuration K μ ε τ₂ :=
    thresholdEpochDuration_pos hK hμ hε₀ hε₁ hτ₂_pos.le
  have hmseK_div_lt :
      thresholdSumMSE (fun _ : Fin K ↦ θ₀) (fun _ : Fin K ↦ σ₀) μ ε τ₂ / (K : ℝ) < b₂ := by
    rw [thresholdSumMSE_def, thresholdSumMSENum_def, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_div_assoc, mul_div_cancel_left₀ _ hK_pos.ne',
      div_lt_iff₀ hDK_pos]
    linarith
  have hoptK :=
    thm1_optimalWaitPolicy_minimizes_sumMSE hK hμ hε₀ hε₁ (fun _ ↦ hθ₀) (fun _ ↦ hσ₀) hfmax
  have hle_opt : optimalSumMSE (fun _ : Fin K ↦ θ₀) (fun _ : Fin K ↦ σ₀) μ ε fmax ≤
      thresholdSumMSE (fun _ : Fin K ↦ θ₀) (fun _ : Fin K ↦ σ₀) μ ε τ₂ := by
    rw [← hoptK.2.1, ← policySumMSE_thresholdWaitPolicy hK hμ hε₀ hε₁ (fun _ ↦ hθ₀) hτ₂_pos.le]
    exact hoptK.2.2 hfeasK
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right hle_opt hK_pos.le) hmseK_div_lt

/-- True strict monotonicity of the Theorem 1 total optimal sum MSE $\beta^*(K)$ in $K \ge 1$ for
a symmetric $K$-process system and every sampling budget $f_{\max} > 0$. -/
theorem optimalSumMSE_sym_lt_succ {K : ℕ} {θ₀ σ₀ μ ε fmax : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ₀ : 0 < θ₀) (hσ₀ : 0 < σ₀) (hfmax : 0 < fmax) :
    optimalSumMSE (fun _ : Fin K ↦ θ₀) (fun _ : Fin K ↦ σ₀) μ ε fmax <
      optimalSumMSE (fun _ : Fin (K + 1) ↦ θ₀) (fun _ : Fin (K + 1) ↦ σ₀) μ ε fmax := by
  have hK1 : 1 ≤ K + 1 := Nat.le_add_right_of_le hK
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK1_pos : 0 < ((K + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hK1
  have hper := optimalSumMSE_per_process_sym_lt_succ hK hμ hε₀ hε₁ hθ₀ hσ₀ hfmax
  have hG0_pos : 0 < marginalMSEG (fun _ : Fin (K + 1) ↦ θ₀) (fun _ : Fin (K + 1) ↦ σ₀) μ 0 := by
    rw [marginalMSEG_const_zero (K + 1) hθ₀ σ₀ hμ]
    exact mul_pos hK1_pos (div_pos (sq_pos_of_pos hσ₀) (by linarith))
  have hβ1_pos :
      0 < optimalSumMSE (fun _ : Fin (K + 1) ↦ θ₀) (fun _ : Fin (K + 1) ↦ σ₀) μ ε fmax :=
    hG0_pos.trans (marginalMSEG_zero_lt_optimalSumMSE hK1 hμ hε₀ hε₁
      (fun _ ↦ hθ₀) (fun _ ↦ hσ₀) fmax)
  have hlt1 : optimalSumMSE (fun _ : Fin K ↦ θ₀) (fun _ : Fin K ↦ σ₀) μ ε fmax <
      (K : ℝ) * (optimalSumMSE (fun _ : Fin (K + 1) ↦ θ₀) (fun _ : Fin (K + 1) ↦ σ₀) μ ε fmax /
        ((K + 1 : ℕ) : ℝ)) := by
    rw [mul_comm]; exact (div_lt_iff₀ hK_pos).mp hper
  have hlt2 : (K : ℝ) / ((K + 1 : ℕ) : ℝ) < 1 := by
    rw [div_lt_one hK1_pos]; exact_mod_cast Nat.lt_succ_self K
  have hmul : (K : ℝ) * (optimalSumMSE (fun _ : Fin (K + 1) ↦ θ₀)
      (fun _ : Fin (K + 1) ↦ σ₀) μ ε fmax / ((K + 1 : ℕ) : ℝ)) <
      optimalSumMSE (fun _ : Fin (K + 1) ↦ θ₀) (fun _ : Fin (K + 1) ↦ σ₀) μ ε fmax := by
    calc (K : ℝ) * (optimalSumMSE (fun _ : Fin (K + 1) ↦ θ₀)
          (fun _ : Fin (K + 1) ↦ σ₀) μ ε fmax / ((K + 1 : ℕ) : ℝ))
        = ((K : ℝ) / ((K + 1 : ℕ) : ℝ)) *
            optimalSumMSE (fun _ : Fin (K + 1) ↦ θ₀) (fun _ : Fin (K + 1) ↦ σ₀) μ ε fmax := by ring
      _ < 1 * optimalSumMSE (fun _ : Fin (K + 1) ↦ θ₀) (fun _ : Fin (K + 1) ↦ σ₀) μ ε fmax :=
          mul_lt_mul_of_pos_right hlt2 hβ1_pos
      _ = _ := one_mul _
  exact hlt1.trans hmul

end Papers.arxiv_2209_11213

end
