module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Pitera, Łukasz Stettner,
   "Discrete-time risk sensitive portfolio optimization with proportional transaction costs",
   arXiv:2201.02828 (v1), https://arxiv.org/abs/2201.02828. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.RiskMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Integration
public import Papers.arxiv_2201_02828.Dynamics

import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Order.Compact

/-!
# Entropic Utility, Long-Run Objective, Bellman Equations, and Verification

This module formalizes the entropic utility functional $\mu^\gamma$, standing assumption
(A.1), Remark 2.2, adapted portfolio strategies, the long-run risk-sensitive objective
$J(\pi)$ (Eqs. (2.4)–(2.5)), and the stationary and recursive Bellman equations
(Eq. (2.6), Eq. (2.7), Eq. (4.8)) from Section 2 and Section 4 of Marcin Pitera and Łukasz
Stettner, *"Discrete-time risk sensitive portfolio optimization with proportional transaction
costs"* (`arXiv:2201.02828v1`).

## Main declarations

- `Papers.arxiv_2201_02828.entropicUtility`: entropic utility $\mu^\gamma(X) = \gamma^{-1}
  \ln \mathbb{E}[e^{\gamma X}]$ ($\gamma \ne 0$) and $\mu^0(X) = \mathbb{E}[X]$.
- `Papers.arxiv_2201_02828.IsValidLogReturnModel`: standing assumption (A.1) that
  log-returns $(r(t))_{t \in \mathbb{N}}$ are i.i.d. with finite mean and exponential moment at
  $\gamma$.
- `Papers.arxiv_2201_02828.longRunObjective`: long-run risk-sensitive growth objective $J(\pi)$
  from Eqs. (2.4)–(2.5).
- `Papers.arxiv_2201_02828.SatisfiesBellman0`,
  `Papers.arxiv_2201_02828.SatisfiesBellman02`,
  `Papers.arxiv_2201_02828.SatisfiesRecursiveBellman`: stationary and recursive Bellman
  equations.
- `Papers.arxiv_2201_02828.exists_maxOn_portfolioSimplex`: attainment of continuous maxima on
  the compact simplex $\mathcal{S}$.

## Source correspondence

- Eqs. (2.4)–(2.5): `entropicUtility`, `preWeight`, `stepLogWealth`,
  `longRunObjective`
- Assumption (A.1): `IsValidLogReturnModel`
- Remark 2.2 (`main.tex:223-225`): `integrable_exp_mul_of_mem_Icc`,
  `entropicUtility_mono_param_of_neg`, `entropicUtility_mono_param_of_pos`
- Eqs. (2.6)–(2.7): `SatisfiesBellman0`, `SatisfiesBellman02`,
  `satisfiesBellman0_of_satisfiesBellman02`
- Eq. (4.8): `SatisfiesRecursiveBellman`, `exists_maxOn_portfolioSimplex`

## Implementation notes

- In `main.tex:150` and `main.tex:210-214`, the display formulas for Eq. (1.1) and Eq. (2.4)
  omit $\ln$ before $\mathbb{E}[W_\pi(n-)^\gamma]$ and $\mathbb{E}[e^{\gamma X}]$;
  throughout the rest of the paper (`main.tex:254-260`, `main.tex:312`, `main.tex:725`), the
  entropic utility is $\mu^\gamma(X) = \gamma^{-1} \ln \mathbb{E}[e^{\gamma X}]$
  (`ProbabilityTheory.entropicRisk P γ X`), which satisfies cash-translation equivariance
  $\mu^\gamma(X + c) = \mu^\gamma(X) + c$ and
  $\mu^\gamma(\ln W) = \gamma^{-1} \ln \mathbb{E}[W^\gamma]$.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2201_02828

/-! ### 1. Entropic utility $\mu^\gamma$ and Remark 2.2 -/

section EntropicUtility

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The entropic utility functional $\mu^\gamma(X) = \gamma^{-1} \ln \mathbb{E}[e^{\gamma X}]$
for $\gamma \ne 0$ (via `ProbabilityTheory.entropicRisk`) and $\mu^0(X) = \mathbb{E}[X]$. -/
noncomputable def entropicUtility (P : Measure Ω) (γ : ℝ) (X : Ω → ℝ) : ℝ :=
  if γ = 0 then ∫ ω, X ω ∂P else ProbabilityTheory.entropicRisk P γ X

@[simp]
lemma entropicUtility_of_ne_zero (P : Measure Ω) {γ : ℝ} (hγ : γ ≠ 0) (X : Ω → ℝ) :
    entropicUtility P γ X = ProbabilityTheory.entropicRisk P γ X :=
  ite_eq_right (fun h ↦ (hγ h).elim)

@[simp]
lemma entropicUtility_zero_param (P : Measure Ω) (X : Ω → ℝ) :
    entropicUtility P 0 X = ∫ ω, X ω ∂P := by
  simp [entropicUtility]

lemma entropicUtility_eq_inv_mul_log (P : Measure Ω) {γ : ℝ} (hγ : γ ≠ 0) (X : Ω → ℝ) :
    entropicUtility P γ X = γ⁻¹ * Real.log (∫ ω, Real.exp (γ * X ω) ∂P) := by
  rw [entropicUtility_of_ne_zero P hγ, ProbabilityTheory.entropicRisk_apply]

/-- For $\gamma \ne 0$ on a probability space, $\mu^\gamma(c) = c$. -/
lemma entropicUtility_const (P : Measure Ω) [IsProbabilityMeasure P] {γ : ℝ} (hγ : γ ≠ 0)
    (c : ℝ) : entropicUtility P γ (fun _ ↦ c) = c := by
  rw [entropicUtility_of_ne_zero P hγ, ProbabilityTheory.entropicRisk_const P hγ c]

/-- Cash-translation equivariance $\mu^\gamma(X + c) = \mu^\gamma(X) + c$ for $\gamma \ne 0$. -/
lemma entropicUtility_add_const (P : Measure Ω) [IsProbabilityMeasure P] {γ : ℝ} (hγ : γ ≠ 0)
    {X : Ω → ℝ} (hexp : Integrable (fun ω ↦ Real.exp (γ * X ω)) P) (c : ℝ) :
    entropicUtility P γ (fun ω ↦ X ω + c) = entropicUtility P γ X + c := by
  rw [entropicUtility_of_ne_zero P hγ, entropicUtility_of_ne_zero P hγ]
  exact ProbabilityTheory.entropicRisk_add_const_of_integrable_exp hγ hexp c

/-- Monotonicity of $\mu^\gamma$ in $X$ for all $\gamma \ne 0$ (both risk-seeking $\gamma > 0$ and
risk-averse $\gamma < 0$). -/
lemma entropicUtility_mono (P : Measure Ω) [IsProbabilityMeasure P] {γ : ℝ} (hγ : γ ≠ 0)
    {X Y : Ω → ℝ}
    (hX : Integrable (fun ω ↦ Real.exp (γ * X ω)) P)
    (hY : Integrable (fun ω ↦ Real.exp (γ * Y ω)) P)
    (hXY : ∀ ω, X ω ≤ Y ω) :
    entropicUtility P γ X ≤ entropicUtility P γ Y := by
  rw [entropicUtility_eq_inv_mul_log P hγ, entropicUtility_eq_inv_mul_log P hγ]
  have hX_pos : 0 < ∫ ω, Real.exp (γ * X ω) ∂P := integral_exp_pos hX
  have hY_pos : 0 < ∫ ω, Real.exp (γ * Y ω) ∂P := integral_exp_pos hY
  rcases lt_or_gt_of_ne hγ with hγ_neg | hγ_pos
  · have h_int : ∫ ω, Real.exp (γ * Y ω) ∂P ≤ ∫ ω, Real.exp (γ * X ω) ∂P :=
      integral_mono hY hX fun ω ↦
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hXY ω) (le_of_lt hγ_neg))
    have h_log : Real.log (∫ ω, Real.exp (γ * Y ω) ∂P) ≤ Real.log (∫ ω, Real.exp (γ * X ω) ∂P) :=
      Real.log_le_log hY_pos h_int
    exact mul_le_mul_of_nonpos_left h_log (inv_nonpos.mpr (le_of_lt hγ_neg))
  · have h_int : ∫ ω, Real.exp (γ * X ω) ∂P ≤ ∫ ω, Real.exp (γ * Y ω) ∂P :=
      integral_mono hX hY fun ω ↦
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hXY ω) (le_of_lt hγ_pos))
    have h_log : Real.log (∫ ω, Real.exp (γ * X ω) ∂P) ≤ Real.log (∫ ω, Real.exp (γ * Y ω) ∂P) :=
      Real.log_le_log hX_pos h_int
    exact mul_le_mul_of_nonneg_left h_log (inv_nonneg.mpr (le_of_lt hγ_pos))

/-- Additivity of $\mu^\gamma$ for independent random variables $X \perp\!\!\!\perp Y$. -/
lemma entropicUtility_add_of_indepFun (P : Measure Ω) [IsProbabilityMeasure P] {γ : ℝ}
    (hγ : γ ≠ 0) {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : Integrable (fun ω ↦ Real.exp (γ * X ω)) P)
    (hY : Integrable (fun ω ↦ Real.exp (γ * Y ω)) P) :
    entropicUtility P γ (fun ω ↦ X ω + Y ω) = entropicUtility P γ X + entropicUtility P γ Y := by
  have h_indep_exp : IndepFun (fun ω ↦ Real.exp (γ * X ω)) (fun ω ↦ Real.exp (γ * Y ω)) P :=
    hXY.comp (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  have h_prod : (fun ω ↦ Real.exp (γ * (X ω + Y ω))) =
      fun ω ↦ Real.exp (γ * X ω) * Real.exp (γ * Y ω) := by
    ext ω
    rw [mul_add, Real.exp_add]
  rw [entropicUtility_eq_inv_mul_log P hγ, entropicUtility_eq_inv_mul_log P hγ,
    entropicUtility_eq_inv_mul_log P hγ, h_prod,
    h_indep_exp.integral_fun_mul_eq_mul_integral hX.aestronglyMeasurable hY.aestronglyMeasurable,
    Real.log_mul (ne_of_gt (integral_exp_pos hX)) (ne_of_gt (integral_exp_pos hY)), mul_add]

/-- Pointwise bound $e^{\delta x} \le 1 + e^{\gamma x}$ whenever $\delta$ lies between $0$ and
$\gamma$. -/
private lemma exp_mul_le_one_add_exp_mul {γ δ x : ℝ}
    (hδ : δ ∈ Set.Icc (min 0 γ) (max 0 γ)) :
    Real.exp (δ * x) ≤ 1 + Real.exp (γ * x) := by
  rcases le_total γ 0 with hγ | hγ
  · have hδ_ge : γ ≤ δ := by simpa [min_eq_right hγ] using hδ.1
    have hδ_le : δ ≤ 0 := by simpa [max_eq_left hγ] using hδ.2
    rcases le_total x 0 with hx | hx
    · have : δ * x ≤ γ * x := mul_le_mul_of_nonpos_right hδ_ge hx
      linarith [Real.exp_le_exp.mpr this]
    · have : δ * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hδ_le hx
      have h1 : Real.exp (δ * x) ≤ 1 := Real.exp_le_one_iff.mpr this
      linarith [Real.exp_pos (γ * x)]
  · have hδ_ge : 0 ≤ δ := by simpa [min_eq_left hγ] using hδ.1
    have hδ_le : δ ≤ γ := by simpa [max_eq_right hγ] using hδ.2
    rcases le_total x 0 with hx | hx
    · have : δ * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hδ_ge hx
      have h1 : Real.exp (δ * x) ≤ 1 := Real.exp_le_one_iff.mpr this
      linarith [Real.exp_pos (γ * x)]
    · have : δ * x ≤ γ * x := mul_le_mul_of_nonneg_right hδ_le hx
      linarith [Real.exp_le_exp.mpr this]

/-- **Remark 2.2 (exponential moment interpolation)**: if $\mathbb{E}[e^{\gamma X}] < \infty$,
then $\mathbb{E}[e^{\delta X}] < \infty$ for every $\delta$ between $0$ and $\gamma$. -/
lemma integrable_exp_mul_of_mem_Icc (P : Measure Ω) [IsFiniteMeasure P] {γ δ : ℝ} {X : Ω → ℝ}
    (hX_meas : AEStronglyMeasurable X P)
    (hexp : Integrable (fun ω ↦ Real.exp (γ * X ω)) P)
    (hδ : δ ∈ Set.Icc (min 0 γ) (max 0 γ)) :
    Integrable (fun ω ↦ Real.exp (δ * X ω)) P := by
  refine ((integrable_const (1 : ℝ)).add hexp).mono'
    (Real.continuous_exp.comp_aestronglyMeasurable (hX_meas.const_mul δ)) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact exp_mul_le_one_add_exp_mul hδ

/-- Convexity of $\delta \mapsto \ln \mathbb{E}[e^{\delta X}]$ on any convex set where
$\mathbb{E}[e^{\delta X}] < \infty$ (via Young's weighted AM–GM inequality; used in Remark 2.2
and Theorem 4.3, `main.tex:520`). -/
lemma convexOn_log_integral_exp (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ}
    {S : Set ℝ} (hS : Convex ℝ S)
    (hint : ∀ δ ∈ S, Integrable (fun ω ↦ Real.exp (δ * X ω)) P) :
    ConvexOn ℝ S (fun δ ↦ Real.log (∫ ω, Real.exp (δ * X ω) ∂P)) := by
  refine ⟨hS, fun δ₁ hδ₁ δ₂ hδ₂ a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [show b = 1 by linarith]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [show a = 1 by linarith]
  set I₁ := ∫ ω, Real.exp (δ₁ * X ω) ∂P
  set I₂ := ∫ ω, Real.exp (δ₂ * X ω) ∂P
  have hI₁ : 0 < I₁ := integral_exp_pos (hint δ₁ hδ₁)
  have hI₂ : 0 < I₂ := integral_exp_pos (hint δ₂ hδ₂)
  have h_pt : ∀ ω, Real.exp ((a * δ₁ + b * δ₂) * X ω) / (I₁ ^ a * I₂ ^ b) ≤
      a * (Real.exp (δ₁ * X ω) / I₁) + b * (Real.exp (δ₂ * X ω) / I₂) := by
    intro ω
    have hu : 0 ≤ Real.exp (δ₁ * X ω) / I₁ := div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hI₁)
    have hv : 0 ≤ Real.exp (δ₂ * X ω) / I₂ := div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hI₂)
    have h_amgm := Real.geom_mean_le_arith_mean2_weighted (le_of_lt ha_pos) (le_of_lt hb_pos)
      hu hv hab
    have h_pow : (Real.exp (δ₁ * X ω) / I₁) ^ a * (Real.exp (δ₂ * X ω) / I₂) ^ b =
        Real.exp ((a * δ₁ + b * δ₂) * X ω) / (I₁ ^ a * I₂ ^ b) := by
      rw [Real.div_rpow (le_of_lt (Real.exp_pos _)) (le_of_lt hI₁),
        Real.div_rpow (le_of_lt (Real.exp_pos _)) (le_of_lt hI₂), div_mul_div_comm,
        ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
      congr 2
      ring
    linarith
  have hint_comb : Integrable (fun ω ↦ Real.exp ((a * δ₁ + b * δ₂) * X ω)) P :=
    hint _ (hS hδ₁ hδ₂ ha hb hab)
  have h_int_le :
      (∫ ω, Real.exp ((a * δ₁ + b * δ₂) * X ω) ∂P) / (I₁ ^ a * I₂ ^ b) ≤ 1 := by
    have h_lhs :
        ∫ ω, Real.exp ((a * δ₁ + b * δ₂) * X ω) / (I₁ ^ a * I₂ ^ b) ∂P =
          (∫ ω, Real.exp ((a * δ₁ + b * δ₂) * X ω) ∂P) / (I₁ ^ a * I₂ ^ b) :=
      integral_div (I₁ ^ a * I₂ ^ b) _
    have h_rhs :
        ∫ ω, (a * (Real.exp (δ₁ * X ω) / I₁) + b * (Real.exp (δ₂ * X ω) / I₂)) ∂P = 1 := by
      rw [integral_add ((hint δ₁ hδ₁).div_const I₁ |>.const_mul a)
        ((hint δ₂ hδ₂).div_const I₂ |>.const_mul b),
        integral_const_mul, integral_const_mul, integral_div, integral_div]
      change a * (I₁ / I₁) + b * (I₂ / I₂) = 1
      rw [div_self (ne_of_gt hI₁), div_self (ne_of_gt hI₂)]
      linarith
    rw [← h_lhs, ← h_rhs]
    exact integral_mono (hint_comb.div_const _)
      (((hint δ₁ hδ₁).div_const I₁ |>.const_mul a).add
        ((hint δ₂ hδ₂).div_const I₂ |>.const_mul b)) h_pt
  have h_le_prod :
      ∫ ω, Real.exp ((a * δ₁ + b * δ₂) * X ω) ∂P ≤ I₁ ^ a * I₂ ^ b :=
    (div_le_one (mul_pos (Real.rpow_pos_of_pos hI₁ a) (Real.rpow_pos_of_pos hI₂ b))).mp h_int_le
  have hlog := Real.log_le_log (integral_exp_pos hint_comb) h_le_prod
  rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hI₁ a))
    (ne_of_gt (Real.rpow_pos_of_pos hI₂ b)), Real.log_rpow hI₁, Real.log_rpow hI₂] at hlog
  simpa only [smul_eq_mul] using hlog

/-- Jensen bound $\mu^0(X) \le \mu^\delta(X)$ for $\delta > 0$. -/
lemma integral_le_entropicUtility_of_pos (P : Measure Ω) [IsProbabilityMeasure P] {δ : ℝ}
    (hδ : 0 < δ) {X : Ω → ℝ} (hX : Integrable X P)
    (hexp : Integrable (fun ω ↦ Real.exp (δ * X ω)) P) :
    ∫ ω, X ω ∂P ≤ entropicUtility P δ X := by
  have hlog := Real.log_le_log (Real.exp_pos _) (convexOn_exp.map_integral_le
    Real.continuous_exp.continuousOn isClosed_univ (ae_of_all _ fun _ ↦ Set.mem_univ _)
    (hX.const_mul δ) hexp)
  rw [Real.log_exp, integral_const_mul] at hlog
  rw [entropicUtility_eq_inv_mul_log P (ne_of_gt hδ)]
  have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr (le_of_lt hδ))
  rwa [inv_mul_cancel_left₀ (ne_of_gt hδ)] at hmul

/-- Jensen bound $\mu^\delta(X) \le \mu^0(X)$ for $\delta < 0$. -/
lemma entropicUtility_le_integral_of_neg (P : Measure Ω) [IsProbabilityMeasure P] {δ : ℝ}
    (hδ : δ < 0) {X : Ω → ℝ} (hX : Integrable X P)
    (hexp : Integrable (fun ω ↦ Real.exp (δ * X ω)) P) :
    entropicUtility P δ X ≤ ∫ ω, X ω ∂P := by
  have hlog := Real.log_le_log (Real.exp_pos _) (convexOn_exp.map_integral_le
    Real.continuous_exp.continuousOn isClosed_univ (ae_of_all _ fun _ ↦ Set.mem_univ _)
    (hX.const_mul δ) hexp)
  rw [Real.log_exp, integral_const_mul] at hlog
  rw [entropicUtility_eq_inv_mul_log P (ne_of_lt hδ)]
  have hmul := mul_le_mul_of_nonpos_left hlog (inv_nonpos.mpr (le_of_lt hδ))
  rwa [inv_mul_cancel_left₀ (ne_of_lt hδ)] at hmul

/-- **Remark 2.2 (monotonicity in risk-sensitivity parameter for $\gamma < 0$)**:
for $\gamma \le \delta < 0$, $\mu^\gamma(X) \le \mu^\delta(X)$. -/
lemma entropicUtility_mono_param_of_neg (P : Measure Ω) [IsProbabilityMeasure P] {γ δ : ℝ}
    (hγ : γ ≤ δ) (hδ : δ < 0) {X : Ω → ℝ}
    (hX_meas : AEStronglyMeasurable X P)
    (hexp : Integrable (fun ω ↦ Real.exp (γ * X ω)) P) :
    entropicUtility P γ X ≤ entropicUtility P δ X := by
  have hγ_neg : γ < 0 := lt_of_le_of_lt hγ hδ
  have hconv := convexOn_log_integral_exp P (convex_Icc (min 0 γ) (max 0 γ))
    fun t ht ↦ integrable_exp_mul_of_mem_Icc P hX_meas hexp ht
  set s := δ / γ
  have hs_pos : 0 < s := div_pos_of_neg_of_neg hδ hγ_neg
  have hs_le_one : s ≤ 1 := by
    dsimp [s]
    rw [div_le_iff_of_neg hγ_neg]
    linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (min 0 γ) (max 0 γ) :=
    ⟨min_le_left 0 γ, le_max_left 0 γ⟩
  have hγ_mem : γ ∈ Set.Icc (min 0 γ) (max 0 γ) :=
    ⟨min_le_right 0 γ, le_max_right 0 γ⟩
  have h_ineq := hconv.2 h0_mem hγ_mem (sub_nonneg.mpr hs_le_one) (le_of_lt hs_pos) (by ring)
  dsimp only [smul_eq_mul] at h_ineq
  have h_comb : (1 - s) * (0 : ℝ) + s * γ = δ := by
    dsimp [s]
    rw [mul_zero, zero_add, div_mul_cancel₀ _ (ne_of_lt hγ_neg)]
  have h_phi0 : Real.log (∫ ω, Real.exp ((0 : ℝ) * X ω) ∂P) = 0 := by simp
  rw [h_comb, h_phi0, mul_zero, zero_add] at h_ineq
  rw [entropicUtility_eq_inv_mul_log P (ne_of_lt hγ_neg),
    entropicUtility_eq_inv_mul_log P (ne_of_lt hδ)]
  have h_mul := mul_le_mul_of_nonpos_left h_ineq (inv_nonpos.mpr (le_of_lt hδ))
  have h_cancel : δ⁻¹ * (s * Real.log (∫ ω, Real.exp (γ * X ω) ∂P)) =
      γ⁻¹ * Real.log (∫ ω, Real.exp (γ * X ω) ∂P) := by
    dsimp [s]
    field_simp [ne_of_lt hγ_neg, ne_of_lt hδ]
  linarith

/-- **Remark 2.2 (monotonicity in risk-sensitivity parameter for $\gamma > 0$)**:
for $0 < \delta \le \gamma$, $\mu^\delta(X) \le \mu^\gamma(X)$. -/
lemma entropicUtility_mono_param_of_pos (P : Measure Ω) [IsProbabilityMeasure P] {γ δ : ℝ}
    (hδ_pos : 0 < δ) (hδγ : δ ≤ γ) {X : Ω → ℝ}
    (hX_meas : AEStronglyMeasurable X P)
    (hexp : Integrable (fun ω ↦ Real.exp (γ * X ω)) P) :
    entropicUtility P δ X ≤ entropicUtility P γ X := by
  have hγ_pos : 0 < γ := lt_of_lt_of_le hδ_pos hδγ
  have hconv := convexOn_log_integral_exp P (convex_Icc (min 0 γ) (max 0 γ))
    fun t ht ↦ integrable_exp_mul_of_mem_Icc P hX_meas hexp ht
  set s := δ / γ
  have hs_pos : 0 < s := div_pos hδ_pos hγ_pos
  have hs_le_one : s ≤ 1 := (div_le_one hγ_pos).mpr hδγ
  have h0_mem : (0 : ℝ) ∈ Set.Icc (min 0 γ) (max 0 γ) :=
    ⟨min_le_left 0 γ, le_max_left 0 γ⟩
  have hγ_mem : γ ∈ Set.Icc (min 0 γ) (max 0 γ) :=
    ⟨min_le_right 0 γ, le_max_right 0 γ⟩
  have h_ineq := hconv.2 h0_mem hγ_mem (sub_nonneg.mpr hs_le_one) (le_of_lt hs_pos) (by ring)
  dsimp only [smul_eq_mul] at h_ineq
  have h_comb : (1 - s) * (0 : ℝ) + s * γ = δ := by
    dsimp [s]
    rw [mul_zero, zero_add, div_mul_cancel₀ _ (ne_of_gt hγ_pos)]
  have h_phi0 : Real.log (∫ ω, Real.exp ((0 : ℝ) * X ω) ∂P) = 0 := by simp
  rw [h_comb, h_phi0, mul_zero, zero_add] at h_ineq
  rw [entropicUtility_eq_inv_mul_log P (ne_of_gt hδ_pos),
    entropicUtility_eq_inv_mul_log P (ne_of_gt hγ_pos)]
  have h_mul := mul_le_mul_of_nonneg_left h_ineq (inv_nonneg.mpr (le_of_lt hδ_pos))
  have h_cancel : δ⁻¹ * (s * Real.log (∫ ω, Real.exp (γ * X ω) ∂P)) =
      γ⁻¹ * Real.log (∫ ω, Real.exp (γ * X ω) ∂P) := by
    dsimp [s]
    field_simp [ne_of_gt hγ_pos, ne_of_gt hδ_pos]
  linarith

end EntropicUtility

/-! ### 2. Standing assumption `\eqref{A.1}` and moment bounds -/

section AssumptionA1

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Standing assumption `\eqref{A.1}`: the asset log-return sequence $(r(t))_{t \in \mathbb{N}}$ is
i.i.d. with finite mean $\mathbb{E}[r_i(t)] \in \mathbb{R}$ and finite exponential moment
$\mathbb{E}[e^{\gamma r_i(t)}] \in \mathbb{R}$ for every asset $i \in \{1, \dots, d\}$. -/
structure IsValidLogReturnModel (P : Measure Ω) [IsProbabilityMeasure P] (d : ℕ) (γ : ℝ)
    (r : ℕ → Ω → Fin d → ℝ) : Prop where
  measurable : ∀ t, Measurable (r t)
  indep : iIndepFun r P
  identDistrib : ∀ t, IdentDistrib (r t) (r 0) P P
  integrable_return : ∀ i, Integrable (fun ω ↦ r 0 ω i) P
  integrable_exp_return : ∀ i, Integrable (fun ω ↦ Real.exp (γ * r 0 ω i)) P

private lemma integrable_finset_sum_univ {α : Type*} [Fintype α] {P : Measure Ω}
    {f : α → Ω → ℝ} (hf : ∀ i, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i : α, f i ω) P := by
  classical
  have h_sub : ∀ s : Finset α, Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a).add ih
  exact h_sub Finset.univ

lemma IsValidLogReturnModel.integrable_return_at {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {γ : ℝ} {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    (t : ℕ) (i : Fin d) : Integrable (fun ω ↦ r t ω i) P :=
  ((hr.identDistrib t).comp (measurable_pi_apply i)).integrable_iff.mpr (hr.integrable_return i)

lemma IsValidLogReturnModel.integrable_exp_return_at {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {γ : ℝ} {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    (t : ℕ) (i : Fin d) : Integrable (fun ω ↦ Real.exp (γ * r t ω i)) P :=
  ((hr.identDistrib t).comp
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_pi_apply i)))).integrable_iff.mpr
    (hr.integrable_exp_return i)

lemma IsValidLogReturnModel.integrable_exp_maxLogReturn {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {γ δ : ℝ} {r : ℕ → Ω → Fin d → ℝ}
    (hr : IsValidLogReturnModel P d γ r) (hδ : δ ∈ Set.Icc (min 0 γ) (max 0 γ)) :
    Integrable (fun ω ↦ Real.exp (δ * maxLogReturn (r 0 ω))) P := by
  have h_sum : Integrable (fun ω ↦ ∑ i : Fin d, Real.exp (δ * r 0 ω i)) P :=
    integrable_finset_sum_univ fun i ↦
      integrable_exp_mul_of_mem_Icc P
        ((measurable_pi_apply i).comp (hr.measurable 0)).aestronglyMeasurable
        (hr.integrable_exp_return i) hδ
  refine h_sum.mono'
    ((Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_maxLogReturn.comp
      (hr.measurable 0)))).aestronglyMeasurable) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty (r 0 ω) with ⟨i₀, _, hi₀⟩
  rw [maxLogReturn_def, hi₀]
  exact Finset.single_le_sum (f := fun i : Fin d ↦ Real.exp (δ * r 0 ω i))
    (fun _ _ ↦ le_of_lt (Real.exp_pos _)) (Finset.mem_univ i₀)

lemma IsValidLogReturnModel.integrable_exp_minLogReturn {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {γ δ : ℝ} {r : ℕ → Ω → Fin d → ℝ}
    (hr : IsValidLogReturnModel P d γ r) (hδ : δ ∈ Set.Icc (min 0 γ) (max 0 γ)) :
    Integrable (fun ω ↦ Real.exp (δ * minLogReturn (r 0 ω))) P := by
  have h_sum : Integrable (fun ω ↦ ∑ i : Fin d, Real.exp (δ * r 0 ω i)) P :=
    integrable_finset_sum_univ fun i ↦
      integrable_exp_mul_of_mem_Icc P
        ((measurable_pi_apply i).comp (hr.measurable 0)).aestronglyMeasurable
        (hr.integrable_exp_return i) hδ
  refine h_sum.mono'
    ((Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_minLogReturn.comp
      (hr.measurable 0)))).aestronglyMeasurable) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty (r 0 ω) with ⟨i₀, _, hi₀⟩
  rw [minLogReturn_def, hi₀]
  exact Finset.single_le_sum (f := fun i : Fin d ↦ Real.exp (δ * r 0 ω i))
    (fun _ _ ↦ le_of_lt (Real.exp_pos _)) (Finset.mem_univ i₀)

lemma IsValidLogReturnModel.integrable_maxLogReturn {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {γ : ℝ} {r : ℕ → Ω → Fin d → ℝ}
    (hr : IsValidLogReturnModel P d γ r) :
    Integrable (fun ω ↦ maxLogReturn (r 0 ω)) P := by
  have h_sum : Integrable (fun ω ↦ ∑ i : Fin d, ‖r 0 ω i‖) P :=
    integrable_finset_sum_univ fun i ↦ (hr.integrable_return i).norm
  refine h_sum.mono' (measurable_maxLogReturn.comp (hr.measurable 0)).aestronglyMeasurable ?_
  filter_upwards with ω
  rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty (r 0 ω) with ⟨i₀, _, hi₀⟩
  rw [maxLogReturn_def, hi₀]
  exact Finset.single_le_sum (f := fun i : Fin d ↦ ‖r 0 ω i‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i₀)

lemma IsValidLogReturnModel.integrable_minLogReturn {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {γ : ℝ} {r : ℕ → Ω → Fin d → ℝ}
    (hr : IsValidLogReturnModel P d γ r) :
    Integrable (fun ω ↦ minLogReturn (r 0 ω)) P := by
  have h_sum : Integrable (fun ω ↦ ∑ i : Fin d, ‖r 0 ω i‖) P :=
    integrable_finset_sum_univ fun i ↦ (hr.integrable_return i).norm
  refine h_sum.mono' (measurable_minLogReturn.comp (hr.measurable 0)).aestronglyMeasurable ?_
  filter_upwards with ω
  rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty (r 0 ω) with ⟨i₀, _, hi₀⟩
  rw [minLogReturn_def, hi₀]
  exact Finset.single_le_sum (f := fun i : Fin d ↦ ‖r 0 ω i‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i₀)

end AssumptionA1

/-! ### 3. Admissible trading strategies, long-run objective, and Bellman equations -/

section StrategiesAndBellman

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An adapted $\mathcal{S}$-valued portfolio trading strategy $\pi = (\pi(t))_{t \in \mathbb{N}}$
with respect to the filtration generated by $(r(t))_{t \in \mathbb{N}}$, represented via measurable
feedback maps $\pi_t$ of the observed log-return history $(r(0), \dots, r(t))$. -/
structure AdmissibleStrategy (d : ℕ) where
  /-- Feedback policy mapping log-return history $(r(0), \dots, r(t))$ to portfolio weights. -/
  policy : ∀ t : ℕ, (Fin (t + 1) → Fin d → ℝ) → Fin d → ℝ
  /-- Borel measurability of the feedback map at every time $t$. -/
  measurable_policy : ∀ t : ℕ, Measurable (policy t)
  /-- Portfolio weights lie in the simplex $\mathcal{S}$ at every time $t$. -/
  mem_simplex : ∀ (t : ℕ) (hist : Fin (t + 1) → Fin d → ℝ),
    policy t hist ∈ PortfolioSimplex d

/-- Evaluates an admissible strategy $\pi$ at time $t$ on sample path $\omega$. -/
def AdmissibleStrategy.eval {d : ℕ} (π : AdmissibleStrategy d) (r : ℕ → Ω → Fin d → ℝ)
    (t : ℕ) (ω : Ω) : Fin d → ℝ :=
  π.policy t (fun k ↦ r k.val ω)

/-- Pre-rebalancing portfolio weight process $\pi(t-)$ driven by $\pi(0-) = \pi_0$ and
$\pi((t+1)-) = G(\pi(t), w(t+1))$ (`main.tex:232`). -/
noncomputable def preWeight {d : ℕ} (π₀ : Fin d → ℝ) (π : AdmissibleStrategy d)
    (r : ℕ → Ω → Fin d → ℝ) : ℕ → Ω → Fin d → ℝ
  | 0, _ => π₀
  | t + 1, ω => relativeShift (π.eval r t ω) (expVec (r (t + 1) ω))

omit [MeasurableSpace Ω] in
lemma preWeight_mem_portfolioSimplex {d : ℕ} {π₀ : Fin d → ℝ} (hπ₀ : π₀ ∈ PortfolioSimplex d)
    (π : AdmissibleStrategy d) (r : ℕ → Ω → Fin d → ℝ) (t : ℕ) (ω : Ω) :
    preWeight π₀ π r t ω ∈ PortfolioSimplex d := by
  cases t with
  | zero => exact hπ₀
  | succ t => exact relativeShift_expVec_mem_portfolioSimplex (π.mem_simplex t _) _

/-- Single-step controlled log-wealth increment
$Z_t(\pi) = \ln \langle \pi(t), w(t+1)\rangle + \ln s(\pi(t-), \pi(t))$ from `\eqref{eq:obj2}`. -/
noncomputable def stepLogWealth {d : ℕ} (c h : Fin d → ℝ) (π₀ : Fin d → ℝ)
    (π : AdmissibleStrategy d) (r : ℕ → Ω → Fin d → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  Real.log (π.eval r t ω ⬝ᵥ expVec (r (t + 1) ω)) +
    Real.log (capitalDecay c h (preWeight π₀ π r t ω) (π.eval r t ω))

omit [MeasurableSpace Ω] in
lemma stepLogWealth_def {d : ℕ} (c h : Fin d → ℝ) (π₀ : Fin d → ℝ)
    (π : AdmissibleStrategy d) (r : ℕ → Ω → Fin d → ℝ) (t : ℕ) (ω : Ω) :
    stepLogWealth c h π₀ π r t ω =
      Real.log (π.eval r t ω ⬝ᵥ expVec (r (t + 1) ω)) +
        Real.log (capitalDecay c h (preWeight π₀ π r t ω) (π.eval r t ω)) := rfl

/-- Long-run risk-sensitive portfolio growth objective
$J(\pi) = \liminf_{n \to \infty} \frac{1}{n} \mu^\gamma\left(\sum_{t=0}^{n-1} Z_t(\pi)\right)$
from `\eqref{eq:obj1}` and `\eqref{eq:obj2}`. -/
noncomputable def longRunObjective (P : Measure Ω) {d : ℕ} (c h : Fin d → ℝ) (γ : ℝ)
    (π₀ : Fin d → ℝ) (r : ℕ → Ω → Fin d → ℝ) (π : AdmissibleStrategy d) : ℝ :=
  liminf (fun n : ℕ ↦ (n : ℝ)⁻¹ *
    entropicUtility P γ (fun ω ↦ ∑ t ∈ Finset.range n, stepLogWealth c h π₀ π r t ω)) atTop

/-- Stationary Bellman equation `\eqref{eq:Bellman0}`:
$\lambda + v(\pi) = \sup_{\pi' \in \mathcal{S}} \mu^\gamma(\ln \langle \pi', w(1)\rangle +
\ln s(\pi, \pi') + v(G(\pi', w(1))))$. -/
def SatisfiesBellman0 (P : Measure Ω) {d : ℕ} (c h : Fin d → ℝ) (γ : ℝ)
    (r₁ : Ω → Fin d → ℝ) (lam : ℝ) (v : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ π ∈ PortfolioSimplex d,
    lam + v π = sSup ((fun π' ↦ entropicUtility P γ (fun ω ↦
      Real.log (π' ⬝ᵥ expVec (r₁ ω)) + Real.log (capitalDecay c h π π') +
        v (relativeShift π' (expVec (r₁ ω))))) '' PortfolioSimplex d)

/-- Scaled stationary Bellman equation `\eqref{eq:Bellman0.2}`:
$\lambda + v(\pi) = \gamma \sup_{\pi' \in \mathcal{S}} \mu^\gamma(\ln \langle \pi', w(1)\rangle +
\ln s(\pi, \pi') + \gamma^{-1} v(G(\pi', w(1))))$. -/
def SatisfiesBellman02 (P : Measure Ω) {d : ℕ} (c h : Fin d → ℝ) (γ : ℝ)
    (r₁ : Ω → Fin d → ℝ) (lam : ℝ) (v : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ π ∈ PortfolioSimplex d,
    v π + lam = γ * sSup ((fun π' ↦ entropicUtility P γ (fun ω ↦
      Real.log (π' ⬝ᵥ expVec (r₁ ω)) + Real.log (capitalDecay c h π π') +
        γ⁻¹ * v (relativeShift π' (expVec (r₁ ω))))) '' PortfolioSimplex d)

/-- Time-inhomogeneous recursive Bellman equation `\eqref{eq:iteration}` from Theorem 4.2:
$v^{(n)}(\pi) + \lambda^{(n)} = \gamma \sup_{\pi' \in \mathcal{S}} \mu^\gamma(\ln \langle \pi',
w(1)\rangle + \ln s(\pi, \pi') + \gamma^{-1} v^{(n+1)}(G(\pi', w(1))))$. -/
def SatisfiesRecursiveBellman (P : Measure Ω) {d : ℕ} (c h : Fin d → ℝ) (γ : ℝ)
    (r₁ : Ω → Fin d → ℝ) (lam : ℕ → ℝ) (v : ℕ → (Fin d → ℝ) → ℝ) : Prop :=
  ∀ (n : ℕ) (π : Fin d → ℝ), π ∈ PortfolioSimplex d →
    v n π + lam n = γ * sSup ((fun π' ↦ entropicUtility P γ (fun ω ↦
      Real.log (π' ⬝ᵥ expVec (r₁ ω)) + Real.log (capitalDecay c h π π') +
        γ⁻¹ * v (n + 1) (relativeShift π' (expVec (r₁ ω))))) '' PortfolioSimplex d)

/-- Scaling equivalence (`main.tex:253`): if $(v, \lambda)$ solves `\eqref{eq:Bellman0.2}` for
$\gamma \ne 0$, then $(\gamma^{-1} v, \gamma^{-1} \lambda)$ solves `\eqref{eq:Bellman0}`. -/
theorem satisfiesBellman0_of_satisfiesBellman02 (P : Measure Ω) {d : ℕ} (c h : Fin d → ℝ)
    {γ : ℝ} (hγ : γ ≠ 0) (r₁ : Ω → Fin d → ℝ) (lam : ℝ) (v : (Fin d → ℝ) → ℝ)
    (hsol : SatisfiesBellman02 P c h γ r₁ lam v) :
    SatisfiesBellman0 P c h γ r₁ (γ⁻¹ * lam) (fun π ↦ γ⁻¹ * v π) := by
  intro π hπ
  have h1 := hsol π hπ
  calc γ⁻¹ * lam + γ⁻¹ * v π
      = γ⁻¹ * (v π + lam) := by ring
    _ = γ⁻¹ * (γ * sSup ((fun π' ↦ entropicUtility P γ (fun ω ↦
          Real.log (π' ⬝ᵥ expVec (r₁ ω)) + Real.log (capitalDecay c h π π') +
            γ⁻¹ * v (relativeShift π' (expVec (r₁ ω))))) '' PortfolioSimplex d)) := by
          rw [h1]
    _ = sSup ((fun π' ↦ entropicUtility P γ (fun ω ↦
          Real.log (π' ⬝ᵥ expVec (r₁ ω)) + Real.log (capitalDecay c h π π') +
            γ⁻¹ * v (relativeShift π' (expVec (r₁ ω))))) '' PortfolioSimplex d) := by
          rw [← mul_assoc, inv_mul_cancel₀ hγ, one_mul]

/-- Any stationary solution $(v, \lambda)$ to `\eqref{eq:Bellman0.2}` defines a constant sequence
solution $v^{(n)} = v$, $\lambda^{(n)} = \lambda$ to `\eqref{eq:iteration}`. -/
lemma SatisfiesBellman02.to_satisfiesRecursiveBellman {P : Measure Ω} {d : ℕ} {c h : Fin d → ℝ}
    {γ : ℝ} {r₁ : Ω → Fin d → ℝ} {lam : ℝ} {v : (Fin d → ℝ) → ℝ}
    (hsol : SatisfiesBellman02 P c h γ r₁ lam v) :
    SatisfiesRecursiveBellman P c h γ r₁ (fun _ ↦ lam) (fun _ ↦ v) :=
  fun _ π hπ ↦ hsol π hπ

/-- On the compact simplex $\mathcal{S}$ ($d \ge 1$), every function
$f : \mathbb{R}^d \to \mathbb{R}$ continuous on $\mathcal{S}$ attains its maximum on
$\mathcal{S}$. -/
lemma exists_maxOn_portfolioSimplex {d : ℕ} [NeZero d] {f : (Fin d → ℝ) → ℝ}
    (hf : ContinuousOn f (PortfolioSimplex d)) :
    ∃ π_star ∈ PortfolioSimplex d,
      (∀ π' ∈ PortfolioSimplex d, f π' ≤ f π_star) ∧
      f π_star = sSup (f '' PortfolioSimplex d) := by
  rcases (isCompact_portfolioSimplex d).exists_isMaxOn (portfolioSimplex_nonempty d) hf with
    ⟨π_star, hπ_mem, hπ_max⟩
  refine ⟨π_star, hπ_mem, fun π' hπ' ↦ hπ_max hπ', ?_⟩
  refine le_antisymm
    (le_csSup (((isCompact_portfolioSimplex d).image_of_continuousOn hf).bddAbove)
      (Set.mem_image_of_mem f hπ_mem))
    (csSup_le ((portfolioSimplex_nonempty d).image f) ?_)
  rintro _ ⟨π', hπ', rfl⟩
  exact hπ_max hπ'

end StrategiesAndBellman

end Papers.arxiv_2201_02828
