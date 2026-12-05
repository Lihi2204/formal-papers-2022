module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Yang, Xinqiao Liu, Haoyu Wei,
   "Concentration inequalities of MLE and robust MLE", arXiv:2210.09398,
   https://arxiv.org/abs/2210.09398. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2210_09398.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Concentration Inequalities for Catoni's Log-Truncated M-Estimator

Formalizes the robust $Z$-estimator theory of Yang, Liu, and Wei (`arXiv:2210.09398`, Section 2.2
and Section 3): properties and moment-generating function bounds for Catoni's log-truncated
influence function $\psi(x) = \mathrm{sign}(x)\log(1 + |x| + |x|^2 / 2)$, and non-asymptotic
confidence intervals and optimal tuning $\beta$ for the robust $Z$-estimator under a two-sided
score envelope. Counterexamples, Remark 2 parametric examples, and Corollary 3 are placed in
`Papers/arxiv-2210.09398/RobustMleExamples.lean`.

## Main declarations

* `Papers.«arxiv-2210.09398».catoniInfluence_zero`,
  `Papers.«arxiv-2210.09398».catoniInfluence_neg`,
  `Papers.«arxiv-2210.09398».strictMono_catoniInfluence`,
  `Papers.«arxiv-2210.09398».catoniInfluence_le_log_quad`,
  `Papers.«arxiv-2210.09398».neg_catoniInfluence_le_log_quad`,
  `Papers.«arxiv-2210.09398».exp_catoniInfluence_le_exp_quad`,
  `Papers.«arxiv-2210.09398».mgf_catoniScoreAvg_le`: antisymmetry, strict monotonicity, quadratic
  logarithmic envelope, and i.i.d. MGF bound for Catoni's influence function and estimating score.
* `Papers.«arxiv-2210.09398».catoniConfidenceRadius`,
  `Papers.«arxiv-2210.09398».catoniZEstimator_confidenceInterval`,
  `Papers.«arxiv-2210.09398».catoniOptimalBeta`,
  `Papers.«arxiv-2210.09398».catoniConfidenceRadius_optimalBeta_eq`,
  `Papers.«arxiv-2210.09398».catoniConfidenceRadius_optimalBeta_le`,
  `Papers.«arxiv-2210.09398».catoniZEstimator_optimalRate`,
  `Papers.«arxiv-2210.09398».catoniZEstimator_constLip_confidenceInterval`,
  `Papers.«arxiv-2210.09398».catoniZEstimator_constLip_optimalRate`: non-asymptotic confidence
  intervals and radius-minimizing $\beta$ for Catoni's $Z$-estimator in both variable and
  constant score-envelope regimes.

## Source correspondence

* `main.tex` Section 2.2 (`\label{eq1}`, `\label{eq:CANTONZ}`,
  `\label{eq:cantoniG}`, `\label{equ9}`, `\label{eq:T1}`) and Section 3 (`\label{equ2}`,
  `\label{equ3}`, `\label{eq2}`, `\label{equ8}`, `\label{equ4}`, `\label{equ5}`, `\label{equ6}`).

## Formalization notes

* In `main.tex` (`\label{eq:cantoniG}`, `\label{equ9}`), the
  confidence bound is stated using only the upper score-Lipschitz bound
  $|\dot{l}(x,\theta) - \dot{l}(x,\theta^*)| \le c(x)|\theta - \theta^*|$ without lower curvature
  or score monotonicity (and `\label{equ8}` displays $+n\beta\mathrm{E}[c(X_1)]t$ in place of
  $-n\beta\mathrm{E}[c(X_1)]t$, while line 463 states strictly decreasing instead of increasing).
  `catoniZEstimator_confidenceInterval` repairs the bound with a two-sided score envelope and
  monotonicity, while `exists_counterexample_literal_catoni_upper_lipschitz` in
  `RobustMleExamples.lean` refutes the literal upper-only statement.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Pointwise

namespace Papers.arxiv_2210_09398

/-! ### 1. Catoni's Influence Function and Moment-Generating Function Bound -/

section CatoniInfluence

private lemma one_add_quad_pos (x : ℝ) : 0 < 1 + x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x + 1)]

private lemma one_sub_quad_pos (x : ℝ) : 0 < 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]

private lemma catoniInfluence_nonneg_eq {x : ℝ} (hx : 0 ≤ x) :
    catoniInfluence x = Real.log (1 + x + x ^ 2 / 2) := by rw [catoniInfluence_def]; simp [hx]

private lemma catoniInfluence_neg_eq {x : ℝ} (hx : ¬ 0 ≤ x) :
    catoniInfluence x = -Real.log (1 - x + x ^ 2 / 2) := by rw [catoniInfluence_def]; simp [hx]

/-- Catoni's log-truncated influence function vanishes at zero: $\psi(0) = 0$. -/
@[simp]
theorem catoniInfluence_zero : catoniInfluence 0 = 0 := by
  rw [catoniInfluence_nonneg_eq le_rfl]; norm_num

/-- Catoni's log-truncated influence function is odd: $\psi(-x) = -\psi(x)$. -/
@[simp]
theorem catoniInfluence_neg (x : ℝ) : catoniInfluence (-x) = -catoniInfluence x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [catoniInfluence_nonneg_eq (by linarith), catoniInfluence_neg_eq (not_le.mpr hx)]; ring_nf
  · simp
  · rw [catoniInfluence_neg_eq (by linarith), catoniInfluence_nonneg_eq hx.le]; ring_nf

/-- Sign characterization for `catoniInfluence`: $\psi(x) \ge 0 \iff x \ge 0$. -/
theorem catoniInfluence_nonneg_iff {x : ℝ} : 0 ≤ catoniInfluence x ↔ 0 ≤ x := by
  constructor
  · intro h; by_contra hlt; push Not at hlt
    rw [catoniInfluence_neg_eq (not_le.mpr hlt)] at h
    linarith [Real.log_pos (by nlinarith [sq_nonneg x] : 1 < 1 - x + x ^ 2 / 2)]
  · intro hx; rw [catoniInfluence_nonneg_eq hx]; exact Real.log_nonneg (by nlinarith [sq_nonneg x])

/-- Catoni's log-truncated influence function $\psi(x)$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_catoniInfluence : StrictMono catoniInfluence := by
  have hpos_mono : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a < b → catoniInfluence a < catoniInfluence b := by
    intro a b ha hab
    rw [catoniInfluence_nonneg_eq ha, catoniInfluence_nonneg_eq (ha.trans hab.le)]
    exact Real.log_lt_log (one_add_quad_pos a) (by nlinarith)
  intro a b hab
  rcases le_total 0 a with ha | ha
  · exact hpos_mono ha hab
  · rcases le_total 0 b with hb | hb
    · rcases lt_or_eq_of_le ha with ha_lt | rfl
      · have ha_neg : catoniInfluence a < 0 := by
          by_contra hge; push Not at hge; linarith [catoniInfluence_nonneg_iff.mp hge]
        exact ha_neg.trans_le (catoniInfluence_nonneg_iff.mpr hb)
      · exact hpos_mono le_rfl hab
    · have h3 := hpos_mono (neg_nonneg.mpr hb) (neg_lt_neg hab)
      rw [catoniInfluence_neg, catoniInfluence_neg] at h3; linarith

/-- Upper logarithmic quadratic bound $\psi(x) \le \log(1 + x + x^2 / 2)$ for all
$x \in \mathbb{R}$ (`arXiv:2210.09398` Section 3, L424). -/
theorem catoniInfluence_le_log_quad (x : ℝ) :
    catoniInfluence x ≤ Real.log (1 + x + x ^ 2 / 2) := by
  by_cases hx : 0 ≤ x
  · rw [catoniInfluence_nonneg_eq hx]
  · rw [catoniInfluence_neg_eq hx]
    have hprod : 1 ≤ (1 + x + x ^ 2 / 2) * (1 - x + x ^ 2 / 2) := by
      rw [show (1 + x + x ^ 2 / 2) * (1 - x + x ^ 2 / 2) = 1 + x ^ 4 / 4 by ring]
      nlinarith [sq_nonneg (x ^ 2)]
    have hlog := Real.log_nonneg hprod
    rw [Real.log_mul (one_add_quad_pos x).ne' (one_sub_quad_pos x).ne'] at hlog; linarith

/-- Lower logarithmic quadratic bound $-\psi(x) \le \log(1 - x + x^2 / 2)$ for all
$x \in \mathbb{R}$. -/
theorem neg_catoniInfluence_le_log_quad (x : ℝ) :
    -catoniInfluence x ≤ Real.log (1 - x + x ^ 2 / 2) := by
  have h := catoniInfluence_le_log_quad (-x)
  rw [catoniInfluence_neg] at h; convert h using 2; ring

/-- Quadratic polynomial upper bound $\exp(\psi(x)) \le 1 + x + x^2 / 2$ for all
$x \in \mathbb{R}$. -/
theorem exp_catoniInfluence_le_quad (x : ℝ) :
    Real.exp (catoniInfluence x) ≤ 1 + x + x ^ 2 / 2 :=
  (Real.exp_le_exp.mpr (catoniInfluence_le_log_quad x)).trans_eq
    (Real.exp_log (one_add_quad_pos x))

/-- Exponential quadratic upper bound $\exp(\psi(x)) \le \exp(x + x^2 / 2)$ for all
$x \in \mathbb{R}$. -/
theorem exp_catoniInfluence_le_exp_quad (x : ℝ) :
    Real.exp (catoniInfluence x) ≤ Real.exp (x + x ^ 2 / 2) :=
  (exp_catoniInfluence_le_quad x).trans (by
    rw [show 1 + x + x ^ 2 / 2 = (x + x ^ 2 / 2) + 1 by ring]
    exact Real.add_one_le_exp (x + x ^ 2 / 2))

private lemma measurable_catoniInfluence : Measurable catoniInfluence := by
  rw [show catoniInfluence = fun x ↦ if 0 ≤ x then Real.log (1 + x + x ^ 2 / 2)
      else -Real.log (1 - x + x ^ 2 / 2) from funext catoniInfluence_def]
  exact Measurable.ite measurableSet_Ici (Real.measurable_log.comp (by fun_prop))
    (Real.measurable_log.comp (by fun_prop)).neg

private lemma integrable_exp_catoniScoreAvg {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {P : Measure Ω} [IsProbabilityMeasure P] {l : 𝒳 → ℝ → ℝ} {n : ℕ} [NeZero n]
    {X : Fin n → Ω → 𝒳} {β θ : ℝ}
    (hX_meas : ∀ i, Measurable (X i))
    (hl_meas : Measurable (fun x ↦ deriv (l x) θ))
    (hX_indep : iIndepFun X P)
    (hX_ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hint1 : Integrable (fun ω ↦ deriv (l (X 0 ω)) θ) P)
    (hint2 : Integrable (fun ω ↦ deriv (l (X 0 ω)) θ ^ 2) P) :
    Integrable (fun ω ↦ Real.exp ((n : ℝ) * β * catoniScoreAvg l n β (fun i ↦ X i ω) θ)) P := by
  by_cases hβ0 : β = 0
  · subst hβ0; simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hnb_ne : (n : ℝ) * β ≠ 0 := mul_ne_zero hn_pos.ne' hβ0
  let Z : Fin n → Ω → ℝ := fun i ω ↦ catoniInfluence (β * deriv (l (X i ω)) θ)
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦
    measurable_catoniInfluence.comp (measurable_const.mul (hl_meas.comp (hX_meas i)))
  have hZ_indep : iIndepFun Z P :=
    hX_indep.comp (fun _ x ↦ catoniInfluence (β * deriv (l x) θ)) fun _ ↦
      measurable_catoniInfluence.comp (measurable_const.mul hl_meas)
  have hZ_int : ∀ i, Integrable (fun ω ↦ Real.exp (1 * Z i ω)) P := by
    intro i; simp_rw [one_mul]
    have hint1_i : Integrable (fun ω ↦ deriv (l (X i ω)) θ) P :=
      ((hX_ident i).comp hl_meas).integrable_iff.mpr hint1
    have hint2_i : Integrable (fun ω ↦ deriv (l (X i ω)) θ ^ 2) P :=
      ((hX_ident i).comp (hl_meas.pow_const 2)).integrable_iff.mpr hint2
    have hdom : Integrable (fun ω ↦ 1 + β * deriv (l (X i ω)) θ +
        β ^ 2 / 2 * deriv (l (X i ω)) θ ^ 2) P :=
      ((integrable_const (1 : ℝ)).add (hint1_i.const_mul β)).add (hint2_i.const_mul (β ^ 2 / 2))
    refine hdom.mono' (Real.measurable_exp.comp (hZ_meas i)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact (exp_catoniInfluence_le_quad _).trans_eq (by ring)
  have hsum := hZ_indep.integrable_exp_mul_sum hZ_meas (s := Finset.univ) (fun i _ ↦ hZ_int i)
  have hexp_eq : (fun ω ↦ Real.exp (1 * (∑ i : Fin n, Z i) ω)) =
      fun ω ↦ Real.exp ((n : ℝ) * β * catoniScoreAvg l n β (fun i ↦ X i ω) θ) := by
    ext ω
    rw [one_mul, Finset.sum_apply, catoniScoreAvg_def, ← mul_assoc,
      mul_one_div_cancel hnb_ne, one_mul]
  rwa [← hexp_eq]

/-- Moment-generating function bound for Catoni's estimating function on i.i.d. observations:
$\mathrm{E}[\exp(n\beta \widehat{Z}_\beta(\theta))] \le
\exp(n\beta \mathrm{E}[\dot{l}(X_0,\theta)] + \frac{n\beta^2}{2}\mathrm{E}[\dot{l}(X_0,\theta)^2])$
(`arXiv:2210.09398` Section 3, eq. `\label{equ2}`, L428). -/
theorem mgf_catoniScoreAvg_le {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {P : Measure Ω} [IsProbabilityMeasure P] {l : 𝒳 → ℝ → ℝ} {n : ℕ} [NeZero n]
    {X : Fin n → Ω → 𝒳} {β θ : ℝ} (hβ : 0 < β)
    (hX_meas : ∀ i, Measurable (X i))
    (hl_meas : Measurable (fun x ↦ deriv (l x) θ))
    (hX_indep : iIndepFun X P)
    (hX_ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hint1 : Integrable (fun ω ↦ deriv (l (X 0 ω)) θ) P)
    (hint2 : Integrable (fun ω ↦ deriv (l (X 0 ω)) θ ^ 2) P) :
    ∫ ω, Real.exp ((n : ℝ) * β * catoniScoreAvg l n β (fun i ↦ X i ω) θ) ∂P ≤
      Real.exp ((n : ℝ) * β * (∫ ω, deriv (l (X 0 ω)) θ ∂P) +
        (n : ℝ) * β ^ 2 / 2 * (∫ ω, deriv (l (X 0 ω)) θ ^ 2 ∂P)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hnb_ne : (n : ℝ) * β ≠ 0 := mul_ne_zero hn_pos.ne' hβ.ne'
  let Y : Fin n → Ω → ℝ := fun i ω ↦ Real.exp (catoniInfluence (β * deriv (l (X i ω)) θ))
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦
    Real.measurable_exp.comp
      (measurable_catoniInfluence.comp (measurable_const.mul (hl_meas.comp (hX_meas i))))
  have hY_indep : iIndepFun Y P :=
    hX_indep.comp (fun _ x ↦ Real.exp (catoniInfluence (β * deriv (l x) θ))) fun _ ↦
      Real.measurable_exp.comp (measurable_catoniInfluence.comp (measurable_const.mul hl_meas))
  have hexp_eq : ∀ ω, Real.exp ((n : ℝ) * β * catoniScoreAvg l n β (fun i ↦ X i ω) θ) =
      (∏ i : Fin n, Y i) ω := fun ω ↦ by
    rw [Finset.prod_apply, catoniScoreAvg_def, ← mul_assoc, mul_one_div_cancel hnb_ne,
      one_mul, Real.exp_sum]
  simp_rw [hexp_eq]
  rw [hY_indep.integral_prod_eq_prod_integral (fun i ↦ (hY_meas i).aestronglyMeasurable)]
  let A : ℝ := 1 + β * (∫ ω, deriv (l (X 0 ω)) θ ∂P) +
    β ^ 2 / 2 * (∫ ω, deriv (l (X 0 ω)) θ ^ 2 ∂P)
  have hfactor : ∀ i : Fin n, ∫ ω, Y i ω ∂P ≤ A := by
    intro i
    have hcomp_meas : Measurable (fun x ↦ Real.exp (catoniInfluence (β * deriv (l x) θ))) :=
      Real.measurable_exp.comp (measurable_catoniInfluence.comp (measurable_const.mul hl_meas))
    change ∫ ω, ((fun x ↦ Real.exp (catoniInfluence (β * deriv (l x) θ))) ∘ X i) ω ∂P ≤ A
    rw [((hX_ident i).comp hcomp_meas).integral_eq]
    have hdom :=
      ((integrable_const (1 : ℝ)).add (hint1.const_mul β)).add (hint2.const_mul (β ^ 2 / 2))
    have hpt : ∀ ω, Y 0 ω ≤ 1 + β * deriv (l (X 0 ω)) θ +
        β ^ 2 / 2 * deriv (l (X 0 ω)) θ ^ 2 := fun ω ↦
      (exp_catoniInfluence_le_quad _).trans_eq (by ring)
    have hY0_int : Integrable (Y 0) P :=
      hdom.mono' (hY_meas 0).aestronglyMeasurable (ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hpt ω)
    have hdom_eq : ∫ ω, (1 + β * deriv (l (X 0 ω)) θ +
        β ^ 2 / 2 * deriv (l (X 0 ω)) θ ^ 2) ∂P = A := by
      have ha : ∫ ω, (1 + β * deriv (l (X 0 ω)) θ) ∂P =
          (∫ _ : Ω, (1 : ℝ) ∂P) + ∫ ω, β * deriv (l (X 0 ω)) θ ∂P :=
        integral_add (f := fun _ : Ω ↦ (1 : ℝ)) (g := fun ω ↦ β * deriv (l (X 0 ω)) θ)
          (integrable_const (1 : ℝ)) (hint1.const_mul β)
      have hb : ∫ ω, (1 + β * deriv (l (X 0 ω)) θ +
          β ^ 2 / 2 * deriv (l (X 0 ω)) θ ^ 2) ∂P =
          (∫ ω, (1 + β * deriv (l (X 0 ω)) θ) ∂P) +
            ∫ ω, β ^ 2 / 2 * deriv (l (X 0 ω)) θ ^ 2 ∂P :=
        integral_add (f := fun ω ↦ 1 + β * deriv (l (X 0 ω)) θ)
          (g := fun ω ↦ β ^ 2 / 2 * deriv (l (X 0 ω)) θ ^ 2)
          ((integrable_const (1 : ℝ)).add (hint1.const_mul β))
          (hint2.const_mul (β ^ 2 / 2))
      rw [hb, ha, integral_const, probReal_univ, smul_eq_mul, one_mul,
        integral_const_mul, integral_const_mul]
    exact (integral_mono hY0_int hdom hpt).trans_eq hdom_eq
  have hA_nonneg : 0 ≤ A := (integral_nonneg fun _ ↦ Real.exp_nonneg _).trans (hfactor 0)
  calc
    ∏ i : Fin n, ∫ ω, Y i ω ∂P ≤ ∏ _i : Fin n, A :=
      Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _)
        (fun i _ ↦ hfactor i)
    _ = A ^ n := by simp
    _ ≤ (Real.exp (β * (∫ ω, deriv (l (X 0 ω)) θ ∂P) +
        β ^ 2 / 2 * (∫ ω, deriv (l (X 0 ω)) θ ^ 2 ∂P))) ^ n := by
      refine pow_le_pow_left₀ hA_nonneg ?_ n
      rw [show A = (β * (∫ ω, deriv (l (X 0 ω)) θ ∂P) +
          β ^ 2 / 2 * (∫ ω, deriv (l (X 0 ω)) θ ^ 2 ∂P)) + 1 by dsimp [A]; ring]
      exact Real.add_one_le_exp _
    _ = Real.exp ((n : ℝ) * β * (∫ ω, deriv (l (X 0 ω)) θ ∂P) +
        (n : ℝ) * β ^ 2 / 2 * (∫ ω, deriv (l (X 0 ω)) θ ^ 2 ∂P)) := by
      rw [← Real.exp_nat_mul]; ring_nf

end CatoniInfluence

/-! ### 2. Non-Asymptotic Confidence Intervals and Optimal Tuning for Catoni's Z-Estimator -/

section CatoniConfidence

/-- Confidence radius $r_1(\beta)$ for Catoni's log-truncated $Z$-estimator
(`arXiv:2210.09398` Section 2.2, `\label{equ4}`–`\label{equ5}`). -/
@[expose] noncomputable def catoniConfidenceRadius (n : ℕ) (β I E_cmin E_cmaxSq δ : ℝ) : ℝ :=
  (β * I + Real.log (δ⁻¹) / ((n : ℝ) * β)) /
    ((1 / 2) * E_cmin *
      (1 + Real.sqrt (1 - 4 * β ^ 2 * E_cmaxSq * I / E_cmin ^ 2 -
        4 * E_cmaxSq * Real.log (δ⁻¹) / ((n : ℝ) * E_cmin ^ 2))))

/-- Unfolding lemma for `catoniConfidenceRadius`. -/
lemma catoniConfidenceRadius_def (n : ℕ) (β I E_cmin E_cmaxSq δ : ℝ) :
    catoniConfidenceRadius n β I E_cmin E_cmaxSq δ =
      (β * I + Real.log (δ⁻¹) / ((n : ℝ) * β)) /
        ((1 / 2) * E_cmin *
          (1 + Real.sqrt (1 - 4 * β ^ 2 * E_cmaxSq * I / E_cmin ^ 2 -
            4 * E_cmaxSq * Real.log (δ⁻¹) / ((n : ℝ) * E_cmin ^ 2)))) := rfl

private lemma log_inv_pos_of_mem_Ioo {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < Real.log (δ⁻¹) := by
  refine Real.log_pos (lt_trans (by norm_num : (1 : ℝ) < 2) ?_)
  rw [lt_inv_comm₀ (by norm_num) hδ.1]; linarith [hδ.2]

private lemma catoniDiscriminant_nonneg {n : ℕ} [NeZero n] {β I E_cmin E_cmaxSq δ : ℝ}
    (hE_cmin : 0 < E_cmin) (hE_cmaxSq : 0 < E_cmaxSq)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hn_low : 4 * E_cmaxSq * Real.log (δ⁻¹) / (E_cmin ^ 2 - 4 * β ^ 2 * E_cmaxSq * I) ≤ (n : ℝ))
    (hn_pos_rhs : 0 < 4 * E_cmaxSq * Real.log (δ⁻¹) / (E_cmin ^ 2 - 4 * β ^ 2 * E_cmaxSq * I)) :
    0 ≤ 1 - 4 * β ^ 2 * E_cmaxSq * I / E_cmin ^ 2 -
      4 * E_cmaxSq * Real.log (δ⁻¹) / ((n : ℝ) * E_cmin ^ 2) := by
  have hL : 0 < Real.log (δ⁻¹) := log_inv_pos_of_mem_Ioo hδ
  have hden : 0 < E_cmin ^ 2 - 4 * β ^ 2 * E_cmaxSq * I := by
    by_contra hle; push Not at hle
    linarith [div_nonpos_of_nonneg_of_nonpos
      (by positivity : 0 ≤ 4 * E_cmaxSq * Real.log (δ⁻¹)) hle]
  have hn_cast : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hdiv := div_le_div_of_nonneg_right ((div_le_iff₀ hden).mp hn_low)
    (by positivity : 0 ≤ (n : ℝ) * E_cmin ^ 2)
  have heq : ((n : ℝ) * (E_cmin ^ 2 - 4 * β ^ 2 * E_cmaxSq * I)) / ((n : ℝ) * E_cmin ^ 2) =
      1 - 4 * β ^ 2 * E_cmaxSq * I / E_cmin ^ 2 := by
    field_simp [hn_cast.ne', hE_cmin.ne']
  linarith

private lemma catoniConfidenceRadius_pos {n : ℕ} [NeZero n] {β I E_cmin E_cmaxSq δ : ℝ}
    (hβ : 0 < β) (hE_cmin : 0 < E_cmin) (hI : 0 ≤ I)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < catoniConfidenceRadius n β I E_cmin E_cmaxSq δ := by
  rw [catoniConfidenceRadius_def]
  have hn_cast : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hL : 0 < Real.log (δ⁻¹) := log_inv_pos_of_mem_Ioo hδ
  have hs : 0 ≤ Real.sqrt (1 - 4 * β ^ 2 * E_cmaxSq * I / E_cmin ^ 2 -
      4 * E_cmaxSq * Real.log (δ⁻¹) / ((n : ℝ) * E_cmin ^ 2)) := Real.sqrt_nonneg _
  positivity

private lemma catoniConfidenceRadius_quad_eq {n : ℕ} [NeZero n] {β I E_cmin E_cmaxSq δ : ℝ}
    (hβ : 0 < β) (hE_cmin : 0 < E_cmin)
    (hdisc : 0 ≤ 1 - 4 * β ^ 2 * E_cmaxSq * I / E_cmin ^ 2 -
      4 * E_cmaxSq * Real.log (δ⁻¹) / ((n : ℝ) * E_cmin ^ 2)) :
    -(n : ℝ) * β * E_cmin * catoniConfidenceRadius n β I E_cmin E_cmaxSq δ +
      (n : ℝ) * β ^ 2 * E_cmaxSq * (catoniConfidenceRadius n β I E_cmin E_cmaxSq δ) ^ 2 +
      (n : ℝ) * β ^ 2 * I + Real.log (δ⁻¹) = 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  set D := 1 - 4 * β ^ 2 * E_cmaxSq * I / E_cmin ^ 2 -
    4 * E_cmaxSq * Real.log (δ⁻¹) / ((n : ℝ) * E_cmin ^ 2)
  set S := Real.sqrt D
  have h1S : 1 + S ≠ 0 := by have := Real.sqrt_nonneg D; linarith
  rw [catoniConfidenceRadius_def]
  change -(n : ℝ) * β * E_cmin * ((β * I + Real.log (δ⁻¹) / ((n : ℝ) * β)) /
      ((1 / 2) * E_cmin * (1 + S))) +
    (n : ℝ) * β ^ 2 * E_cmaxSq * ((β * I + Real.log (δ⁻¹) / ((n : ℝ) * β)) /
      ((1 / 2) * E_cmin * (1 + S))) ^ 2 +
    (n : ℝ) * β ^ 2 * I + Real.log (δ⁻¹) = 0
  have hS_quad : S ^ 2 * ((n : ℝ) * E_cmin ^ 2) =
      (n : ℝ) * E_cmin ^ 2 - 4 * β ^ 2 * E_cmaxSq * I * (n : ℝ) -
        4 * E_cmaxSq * Real.log (δ⁻¹) := by
    rw [Real.sq_sqrt hdisc]; dsimp [D]; field_simp [hn, hE_cmin.ne']
  have hfactor : E_cmin ^ 2 * (n : ℝ) * (1 + S) ^ 2 - 2 * E_cmin ^ 2 * (n : ℝ) * (1 + S) +
      4 * E_cmaxSq * (β ^ 2 * I * (n : ℝ) + Real.log (δ⁻¹)) = 0 := by
    rw [show E_cmin ^ 2 * (n : ℝ) * (1 + S) ^ 2 - 2 * E_cmin ^ 2 * (n : ℝ) * (1 + S) =
        E_cmin ^ 2 * (n : ℝ) * (S ^ 2 - 1) by ring]
    linear_combination hS_quad
  set r := (β * I + Real.log (δ⁻¹) / ((n : ℝ) * β)) / ((1 / 2) * E_cmin * (1 + S))
  have hquad_mul : E_cmin ^ 2 * (1 + S) ^ 2 * (n : ℝ) *
      (-(n : ℝ) * β * E_cmin * r + (n : ℝ) * β ^ 2 * E_cmaxSq * r ^ 2 +
        (n : ℝ) * β ^ 2 * I + Real.log (δ⁻¹)) =
      (β ^ 2 * I * (n : ℝ) + Real.log (δ⁻¹)) *
        (E_cmin ^ 2 * (n : ℝ) * (1 + S) ^ 2 - 2 * E_cmin ^ 2 * (n : ℝ) * (1 + S) +
          4 * E_cmaxSq * (β ^ 2 * I * (n : ℝ) + Real.log (δ⁻¹))) := by
    dsimp [r]; field_simp [hn, hβ.ne', hE_cmin.ne', h1S]; ring
  rw [hfactor, mul_zero] at hquad_mul
  exact (mul_eq_zero.mp hquad_mul).resolve_left (by positivity)

private lemma markov_exp_le_delta {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ_int : Integrable (fun ω ↦ Real.exp (Z ω)) P)
    {δ : ℝ} (hδ : 0 < δ)
    (hmgf : ∫ ω, Real.exp (Z ω) ∂P ≤ Real.exp (Real.log δ)) :
    P.real {ω | 0 ≤ Z ω} ≤ δ := by
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (ae_of_all P fun _ ↦ Real.exp_nonneg _) hZ_int 1
  rw [one_mul] at hmarkov; rw [Real.exp_log hδ] at hmgf
  exact (measureReal_mono fun _ hω ↦ Real.one_le_exp hω).trans (hmarkov.trans hmgf)

private lemma catoni_two_sided_confidence_core {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] {P : Measure Ω} [IsProbabilityMeasure P] {l : 𝒳 → ℝ → ℝ}
    {n : ℕ} [NeZero n] {X : Fin n → Ω → 𝒳} {θ_hat : (Fin n → 𝒳) → ℝ}
    {cmin : 𝒳 → ℝ} {β θStar I E_cmin E_cmaxSq δ : ℝ}
    (hβ : 0 < β) (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hX_ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hmono : ∀ x, Monotone (deriv (l x)))
    (hlip_low : ∀ x θ, cmin x * |θ - θStar| ≤ |deriv (l x) θ - deriv (l x) θStar|)
    (hscore_zero : ∫ ω, deriv (l (X 0 ω)) θStar ∂P = 0)
    (hEcmin_eq : E_cmin = ∫ ω, cmin (X 0 ω) ∂P)
    (hcmin_int : Integrable (fun ω ↦ cmin (X 0 ω)) P)
    (hl_meas : ∀ θ, Measurable (fun x ↦ deriv (l x) θ))
    (hl_int1 : ∀ θ, Integrable (fun ω ↦ deriv (l (X 0 ω)) θ) P)
    (hl_int2 : ∀ θ, Integrable (fun ω ↦ deriv (l (X 0 ω)) θ ^ 2) P)
    (hsq_bound : ∀ θ, ∫ ω, deriv (l (X 0 ω)) θ ^ 2 ∂P ≤
      2 * ((θ - θStar) ^ 2 * E_cmaxSq + I))
    (hEcmin_pos : 0 < E_cmin) (hEcmaxSq_pos : 0 < E_cmaxSq) (hI_nonneg : 0 ≤ I)
    (hn_low : 4 * E_cmaxSq * Real.log (δ⁻¹) / (E_cmin ^ 2 - 4 * β ^ 2 * E_cmaxSq * I) ≤ (n : ℝ))
    (hn_pos_rhs : 0 < 4 * E_cmaxSq * Real.log (δ⁻¹) / (E_cmin ^ 2 - 4 * β ^ 2 * E_cmaxSq * I))
    (hest : IsCatoniZEstimator l n β θ_hat) :
    let r₁ := catoniConfidenceRadius n β I E_cmin E_cmaxSq δ
    1 - 2 * δ ≤ P.real {ω | θStar - r₁ < θ_hat (fun i ↦ X i ω) ∧
      θ_hat (fun i ↦ X i ω) < θStar + r₁} := by
  intro r₁
  have hdisc := catoniDiscriminant_nonneg hEcmin_pos hEcmaxSq_pos hδ hn_low hn_pos_rhs
  have hr_pos : 0 < r₁ := catoniConfidenceRadius_pos hβ hEcmin_pos hI_nonneg hδ
  have hquad := catoniConfidenceRadius_quad_eq hβ hEcmin_pos hdisc
  have hnb_pos : 0 < (n : ℝ) * β := mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) hβ
  have hZ_mono : ∀ x, Monotone (catoniScoreAvg l n β x) := fun x _ _ hθ ↦ by
    rw [catoniScoreAvg_def, catoniScoreAvg_def]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      strictMono_catoniInfluence.monotone
        (mul_le_mul_of_nonneg_left (hmono (x i) hθ) hβ.le)) (by positivity)
  let θ_plus := θStar + r₁; let θ_minus := θStar - r₁
  have hderiv_neg_l : ∀ (x : 𝒳) (θ : ℝ), deriv ((-l) x) θ = -deriv (l x) θ := fun x θ ↦
    deriv.neg (f := l x) (x := θ)
  have hscore_neg_l : ∀ (x : Fin n → 𝒳) (θ : ℝ),
      catoniScoreAvg (-l) n β x θ = -catoniScoreAvg l n β x θ := fun x θ ↦ by
    rw [catoniScoreAvg_def, catoniScoreAvg_def]
    simp_rw [hderiv_neg_l, mul_neg, catoniInfluence_neg, Finset.sum_neg_distrib, mul_neg]
  have hright_tail : P.real {ω | ¬ (θ_hat (fun i ↦ X i ω) < θ_plus)} ≤ δ := by
    have hmean_plus : E_cmin * r₁ ≤ ∫ ω, deriv (l (X 0 ω)) θ_plus ∂P := by
      have hpt : ∀ ω, cmin (X 0 ω) * r₁ ≤
          deriv (l (X 0 ω)) θ_plus - deriv (l (X 0 ω)) θStar := fun ω ↦ by
        have h1 := hlip_low (X 0 ω) θ_plus
        rwa [(by dsimp [θ_plus]; ring : θ_plus - θStar = r₁), abs_of_pos hr_pos,
          abs_of_nonneg (sub_nonneg.mpr (hmono (X 0 ω) (by dsimp [θ_plus]; linarith)))] at h1
      calc
        E_cmin * r₁ = ∫ ω, cmin (X 0 ω) * r₁ ∂P := by rw [integral_mul_const, ← hEcmin_eq]
        _ ≤ ∫ ω, (deriv (l (X 0 ω)) θ_plus - deriv (l (X 0 ω)) θStar) ∂P :=
          integral_mono (hcmin_int.mul_const r₁) ((hl_int1 θ_plus).sub (hl_int1 θStar)) hpt
        _ = ∫ ω, deriv (l (X 0 ω)) θ_plus ∂P := by
          rw [integral_sub (hl_int1 θ_plus) (hl_int1 θStar), hscore_zero, sub_zero]
    have hmgf_plus := mgf_catoniScoreAvg_le (l := -l) hβ hX_meas
      (by simp_rw [hderiv_neg_l]; exact (hl_meas θ_plus).neg) hX_indep hX_ident
      (by simp_rw [hderiv_neg_l]; exact (hl_int1 θ_plus).neg)
      (by simp_rw [hderiv_neg_l, neg_sq]; exact hl_int2 θ_plus)
    simp_rw [hscore_neg_l, hderiv_neg_l, neg_sq, mul_neg] at hmgf_plus
    rw [integral_neg] at hmgf_plus
    have hint_plus := integrable_exp_catoniScoreAvg (l := -l) (β := β) hX_meas
      (by simp_rw [hderiv_neg_l]; exact (hl_meas θ_plus).neg) hX_indep hX_ident
      (by simp_rw [hderiv_neg_l]; exact (hl_int1 θ_plus).neg)
      (by simp_rw [hderiv_neg_l, neg_sq]; exact hl_int2 θ_plus)
    simp_rw [hscore_neg_l, mul_neg] at hint_plus
    have hexp_le : Real.exp ((n : ℝ) * β * -∫ ω, deriv (l (X 0 ω)) θ_plus ∂P +
        (n : ℝ) * β ^ 2 / 2 * ∫ ω, deriv (l (X 0 ω)) θ_plus ^ 2 ∂P) ≤ Real.exp (Real.log δ) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq_p := hsq_bound θ_plus
      rw [(by dsimp [θ_plus]; ring : (θ_plus - θStar) ^ 2 = r₁ ^ 2)] at hsq_p
      rw [Real.log_inv] at hquad
      nlinarith [mul_le_mul_of_nonneg_left hmean_plus hnb_pos.le,
        mul_le_mul_of_nonneg_left hsq_p (by positivity : 0 ≤ (n : ℝ) * β ^ 2 / 2)]
    have hsub : {ω | ¬ (θ_hat (fun i ↦ X i ω) < θ_plus)} ⊆
        {ω | 0 ≤ -((n : ℝ) * β * catoniScoreAvg l n β (fun i ↦ X i ω) θ_plus)} := by
      intro ω hω; simp only [mem_ofPred_eq, not_lt] at hω ⊢
      have hZ_le := hZ_mono (fun i ↦ X i ω) hω
      rw [(isCatoniZEstimator_iff l n β θ_hat).mp hest (fun i ↦ X i ω)] at hZ_le; nlinarith
    exact (measureReal_mono hsub).trans
      (markov_exp_le_delta hint_plus hδ.1 (hmgf_plus.trans hexp_le))
  have hleft_tail : P.real {ω | ¬ (θ_minus < θ_hat (fun i ↦ X i ω))} ≤ δ := by
    have hmean_minus : ∫ ω, deriv (l (X 0 ω)) θ_minus ∂P ≤ -(E_cmin * r₁) := by
      have hpt : ∀ ω, deriv (l (X 0 ω)) θ_minus - deriv (l (X 0 ω)) θStar ≤
          -(cmin (X 0 ω) * r₁) := fun ω ↦ by
        have h1 := hlip_low (X 0 ω) θ_minus
        rw [(by dsimp [θ_minus]; ring : θ_minus - θStar = -r₁), abs_neg, abs_of_pos hr_pos,
          abs_of_nonpos (sub_nonpos.mpr (hmono (X 0 ω) (by dsimp [θ_minus]; linarith)))] at h1
        linarith
      calc
        ∫ ω, deriv (l (X 0 ω)) θ_minus ∂P =
            ∫ ω, (deriv (l (X 0 ω)) θ_minus - deriv (l (X 0 ω)) θStar) ∂P := by
          rw [integral_sub (hl_int1 θ_minus) (hl_int1 θStar), hscore_zero, sub_zero]
        _ ≤ ∫ ω, -(cmin (X 0 ω) * r₁) ∂P :=
          integral_mono ((hl_int1 θ_minus).sub (hl_int1 θStar))
            ((hcmin_int.mul_const r₁).neg) hpt
        _ = -(E_cmin * r₁) := by rw [integral_neg, integral_mul_const, ← hEcmin_eq]
    have hmgf_minus := mgf_catoniScoreAvg_le (l := l) hβ hX_meas (hl_meas θ_minus)
      hX_indep hX_ident (hl_int1 θ_minus) (hl_int2 θ_minus)
    have hint_minus := integrable_exp_catoniScoreAvg (l := l) (β := β) hX_meas (hl_meas θ_minus)
      hX_indep hX_ident (hl_int1 θ_minus) (hl_int2 θ_minus)
    have hexp_le : Real.exp ((n : ℝ) * β * ∫ ω, deriv (l (X 0 ω)) θ_minus ∂P +
        (n : ℝ) * β ^ 2 / 2 * ∫ ω, deriv (l (X 0 ω)) θ_minus ^ 2 ∂P) ≤ Real.exp (Real.log δ) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq_m := hsq_bound θ_minus
      rw [(by dsimp [θ_minus]; ring : (θ_minus - θStar) ^ 2 = r₁ ^ 2)] at hsq_m
      rw [Real.log_inv] at hquad
      nlinarith [mul_le_mul_of_nonneg_left hmean_minus hnb_pos.le,
        mul_le_mul_of_nonneg_left hsq_m (by positivity : 0 ≤ (n : ℝ) * β ^ 2 / 2)]
    have hsub : {ω | ¬ (θ_minus < θ_hat (fun i ↦ X i ω))} ⊆
        {ω | 0 ≤ (n : ℝ) * β * catoniScoreAvg l n β (fun i ↦ X i ω) θ_minus} := by
      intro ω hω; simp only [mem_ofPred_eq, not_lt] at hω ⊢
      have hZ_ge := hZ_mono (fun i ↦ X i ω) hω
      rw [(isCatoniZEstimator_iff l n β θ_hat).mp hest (fun i ↦ X i ω)] at hZ_ge; nlinarith
    exact (measureReal_mono hsub).trans
      (markov_exp_le_delta hint_minus hδ.1 (hmgf_minus.trans hexp_le))
  let E := {ω | θ_minus < θ_hat (fun i ↦ X i ω) ∧ θ_hat (fun i ↦ X i ω) < θ_plus}
  have hcompl_le : P.real Eᶜ ≤ 2 * δ := by
    have hsub : Eᶜ ⊆ {ω | ¬ (θ_minus < θ_hat (fun i ↦ X i ω))} ∪
        {ω | ¬ (θ_hat (fun i ↦ X i ω) < θ_plus)} := fun ω hω ↦ by
      simp only [E, mem_compl_iff, mem_ofPred_eq, not_and_or] at hω; exact hω
    calc
      P.real Eᶜ ≤ P.real ({ω | ¬ (θ_minus < θ_hat (fun i ↦ X i ω))} ∪
          {ω | ¬ (θ_hat (fun i ↦ X i ω) < θ_plus)}) := measureReal_mono hsub
      _ ≤ P.real {ω | ¬ (θ_minus < θ_hat (fun i ↦ X i ω))} +
          P.real {ω | ¬ (θ_hat (fun i ↦ X i ω) < θ_plus)} := measureReal_union_le _ _
      _ ≤ 2 * δ := by linarith
  have h1 : 1 ≤ P.real E + P.real Eᶜ := by
    have hle := measureReal_union_le (μ := P) E Eᶜ
    rwa [union_compl_self E, probReal_univ] at hle
  change 1 - 2 * δ ≤ P.real E; linarith

private lemma integral_cmin_pos {Ω 𝒳 : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → 𝒳} {cmin : 𝒳 → ℝ}
    (hcmin_pos : ∀ x, 0 < cmin x) (hcmin_int : Integrable (fun ω ↦ cmin (X ω)) P) :
    0 < ∫ ω, cmin (X ω) ∂P := by
  rw [integral_pos_iff_support_of_nonneg (fun ω ↦ (hcmin_pos (X ω)).le) hcmin_int]
  have hsupp : Function.support (fun ω ↦ cmin (X ω)) = Set.univ := by
    ext ω; simp [(hcmin_pos (X ω)).ne']
  rw [hsupp, measure_univ]; exact one_pos

private lemma integral_cmax_sq_pos {Ω 𝒳 : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {l : 𝒳 → ℝ → ℝ} {X : Ω → 𝒳} {cmin cmax : 𝒳 → ℝ} {θStar : ℝ}
    (hcmin_pos : ∀ x, 0 < cmin x)
    (hlip_low : ∀ x θ, cmin x * |θ - θStar| ≤ |deriv (l x) θ - deriv (l x) θStar|)
    (hlip_high : ∀ x θ, |deriv (l x) θ - deriv (l x) θStar| ≤ cmax x * |θ - θStar|)
    (hcmaxSq_int : Integrable (fun ω ↦ cmax (X ω) ^ 2) P) :
    0 < ∫ ω, cmax (X ω) ^ 2 ∂P := by
  have hcmax_pos : ∀ x, 0 < cmax x := fun x ↦ by
    have h1 := (hlip_low x (θStar + 1)).trans (hlip_high x (θStar + 1))
    simp only [add_sub_cancel_left, abs_one, mul_one] at h1
    exact (hcmin_pos x).trans_le h1
  rw [integral_pos_iff_support_of_nonneg (fun ω ↦ sq_nonneg _) hcmaxSq_int]
  have hsupp : Function.support (fun ω ↦ cmax (X ω) ^ 2) = Set.univ := by
    ext ω; simp [(hcmax_pos (X ω)).ne']
  rw [hsupp, measure_univ]; exact one_pos

/-- Repaired confidence interval bound for Catoni's log-truncated $Z$-estimator under a
two-sided score envelope and score monotonicity
(`arXiv:2210.09398` Section 2.2, Theorem `\label{eq:cantoniG}`(i)). -/
theorem catoniZEstimator_confidenceInterval {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] {P : Measure Ω} [IsProbabilityMeasure P] {l : 𝒳 → ℝ → ℝ}
    {n : ℕ} [NeZero n] {X : Fin n → Ω → 𝒳} {θ_hat : (Fin n → 𝒳) → ℝ}
    {cmin cmax : 𝒳 → ℝ} {β θStar I E_cmin E_cmaxSq δ : ℝ}
    (hβ : 0 < β) (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hX_ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hcmin_pos : ∀ x, 0 < cmin x) (hmono : ∀ x, Monotone (deriv (l x)))
    (hlip_low : ∀ x θ, cmin x * |θ - θStar| ≤ |deriv (l x) θ - deriv (l x) θStar|)
    (hlip_high : ∀ x θ, |deriv (l x) θ - deriv (l x) θStar| ≤ cmax x * |θ - θStar|)
    (hscore_zero : ∫ ω, deriv (l (X 0 ω)) θStar ∂P = 0)
    (hI_eq : I = ∫ ω, deriv (l (X 0 ω)) θStar ^ 2 ∂P)
    (hEcmin_eq : E_cmin = ∫ ω, cmin (X 0 ω) ∂P)
    (hEcmaxSq_eq : E_cmaxSq = ∫ ω, cmax (X 0 ω) ^ 2 ∂P)
    (hcmin_int : Integrable (fun ω ↦ cmin (X 0 ω)) P)
    (hcmaxSq_int : Integrable (fun ω ↦ cmax (X 0 ω) ^ 2) P)
    (hscoreSq_int : Integrable (fun ω ↦ deriv (l (X 0 ω)) θStar ^ 2) P)
    (hl_meas : ∀ θ, Measurable (fun x ↦ deriv (l x) θ))
    (hl_int1 : ∀ θ, Integrable (fun ω ↦ deriv (l (X 0 ω)) θ) P)
    (hl_int2 : ∀ θ, Integrable (fun ω ↦ deriv (l (X 0 ω)) θ ^ 2) P)
    (hn_low : 4 * E_cmaxSq * Real.log (δ⁻¹) / (E_cmin ^ 2 - 4 * β ^ 2 * E_cmaxSq * I) ≤ (n : ℝ))
    (hn_pos_rhs : 0 < 4 * E_cmaxSq * Real.log (δ⁻¹) / (E_cmin ^ 2 - 4 * β ^ 2 * E_cmaxSq * I))
    (hest : IsCatoniZEstimator l n β θ_hat) :
    let r₁ := catoniConfidenceRadius n β I E_cmin E_cmaxSq δ
    1 - 2 * δ ≤ P.real {ω | θStar - r₁ ≤ θ_hat (fun i ↦ X i ω) ∧
      θ_hat (fun i ↦ X i ω) ≤ θStar + r₁} := by
  have hEcmin_pos : 0 < E_cmin := hEcmin_eq ▸ integral_cmin_pos hcmin_pos hcmin_int
  have hEcmaxSq_pos : 0 < E_cmaxSq :=
    hEcmaxSq_eq ▸ integral_cmax_sq_pos hcmin_pos hlip_low hlip_high hcmaxSq_int
  have hI_nonneg : 0 ≤ I := hI_eq ▸ integral_nonneg fun _ ↦ sq_nonneg _
  have hsq_bound : ∀ θ, ∫ ω, deriv (l (X 0 ω)) θ ^ 2 ∂P ≤
      2 * ((θ - θStar) ^ 2 * E_cmaxSq + I) := fun θ ↦ by
    have hpt : ∀ ω, deriv (l (X 0 ω)) θ ^ 2 ≤
        2 * ((θ - θStar) ^ 2 * cmax (X 0 ω) ^ 2 + deriv (l (X 0 ω)) θStar ^ 2) := fun ω ↦ by
      have hsq1 : (deriv (l (X 0 ω)) θ - deriv (l (X 0 ω)) θStar) ^ 2 ≤
          (cmax (X 0 ω) * |θ - θStar|) ^ 2 := by
        rw [← sq_abs (deriv (l (X 0 ω)) θ - deriv (l (X 0 ω)) θStar)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hlip_high (X 0 ω) θ) 2
      have hsq2 : (cmax (X 0 ω) * |θ - θStar|) ^ 2 = (θ - θStar) ^ 2 * cmax (X 0 ω) ^ 2 := by
        rw [mul_pow, sq_abs]; ring
      nlinarith [sq_nonneg ((deriv (l (X 0 ω)) θ - deriv (l (X 0 ω)) θStar) -
        deriv (l (X 0 ω)) θStar)]
    calc
      ∫ ω, deriv (l (X 0 ω)) θ ^ 2 ∂P ≤
          ∫ ω, 2 * ((θ - θStar) ^ 2 * cmax (X 0 ω) ^ 2 + deriv (l (X 0 ω)) θStar ^ 2) ∂P :=
        integral_mono (hl_int2 θ)
          (((hcmaxSq_int.const_mul ((θ - θStar) ^ 2)).add hscoreSq_int).const_mul 2) hpt
      _ = 2 * ((θ - θStar) ^ 2 * E_cmaxSq + I) := by
        rw [integral_const_mul, integral_add (hcmaxSq_int.const_mul _) hscoreSq_int,
          integral_const_mul, ← hEcmaxSq_eq, ← hI_eq]
  have hcore := catoni_two_sided_confidence_core hβ hδ hX_meas hX_indep hX_ident hmono hlip_low
    hscore_zero hEcmin_eq hcmin_int hl_meas hl_int1 hl_int2 hsq_bound
    hEcmin_pos hEcmaxSq_pos hI_nonneg hn_low hn_pos_rhs hest
  dsimp only at hcore ⊢
  exact hcore.trans (measureReal_mono fun _ ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩)

/-- Optimal tuning parameter $\beta_{\mathrm{opt},1}$ minimizing the confidence radius $r_1(\beta)$
(`arXiv:2210.09398` Section 2.2, Theorem `\label{eq:cantoniG}`(ii)). -/
@[expose] noncomputable def catoniOptimalBeta (n : ℕ) (I E_cmin E_cmaxSq δ : ℝ) : ℝ :=
  Real.sqrt (Real.log (δ⁻¹) / ((n : ℝ) * I *
    (1 + 4 * E_cmaxSq * Real.log (δ⁻¹) /
      ((n : ℝ) * E_cmin ^ 2 - 4 * E_cmaxSq * Real.log (δ⁻¹)))))

/-- Unfolding lemma for `catoniOptimalBeta`. -/
lemma catoniOptimalBeta_def (n : ℕ) (I E_cmin E_cmaxSq δ : ℝ) :
    catoniOptimalBeta n I E_cmin E_cmaxSq δ =
      Real.sqrt (Real.log (δ⁻¹) / ((n : ℝ) * I *
        (1 + 4 * E_cmaxSq * Real.log (δ⁻¹) /
          ((n : ℝ) * E_cmin ^ 2 - 4 * E_cmaxSq * Real.log (δ⁻¹))))) := rfl

private lemma catoniOptimalBeta_sq {n : ℕ} [NeZero n] {I E_cmin E_cmaxSq δ : ℝ}
    (hI : 0 < I) (hEcmin : 0 < E_cmin) (hEcmaxSq : 0 < E_cmaxSq)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hn : 4 * E_cmaxSq * Real.log (δ⁻¹) < (n : ℝ) * E_cmin ^ 2) :
    0 < catoniOptimalBeta n I E_cmin E_cmaxSq δ ∧
      (catoniOptimalBeta n I E_cmin E_cmaxSq δ) ^ 2 =
        Real.log (δ⁻¹) * ((n : ℝ) * E_cmin ^ 2 - 4 * E_cmaxSq * Real.log (δ⁻¹)) /
          ((n : ℝ) ^ 2 * E_cmin ^ 2 * I) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hL : 0 < Real.log (δ⁻¹) := log_inv_pos_of_mem_Ioo hδ
  set L := Real.log (δ⁻¹)
  have hden1 : 0 < (n : ℝ) * E_cmin ^ 2 - 4 * E_cmaxSq * L := sub_pos.mpr hn
  have harg_pos : 0 < L / ((n : ℝ) * I *
      (1 + 4 * E_cmaxSq * L / ((n : ℝ) * E_cmin ^ 2 - 4 * E_cmaxSq * L))) := by positivity
  refine ⟨Real.sqrt_pos.mpr harg_pos, ?_⟩
  rw [catoniOptimalBeta_def]
  change (Real.sqrt (L / ((n : ℝ) * I *
    (1 + 4 * E_cmaxSq * L / ((n : ℝ) * E_cmin ^ 2 - 4 * E_cmaxSq * L))))) ^ 2 = _
  rw [Real.sq_sqrt harg_pos.le,
    show 1 + 4 * E_cmaxSq * L / ((n : ℝ) * E_cmin ^ 2 - 4 * E_cmaxSq * L) =
      ((n : ℝ) * E_cmin ^ 2) / ((n : ℝ) * E_cmin ^ 2 - 4 * E_cmaxSq * L) by
      rw [one_add_div hden1.ne']; ring]
  field_simp [hden1.ne', hn_pos.ne', hEcmin.ne', hI.ne']

/-- Sample-size admissibility of `catoniOptimalBeta` whenever $n E[c_{\min}]^2 >
4 E[c_{\max}^2] \log(\delta^{-1})$. -/
theorem catoniOptimalBeta_admissible {n : ℕ} [NeZero n] {I E_cmin E_cmaxSq δ : ℝ}
    (hI : 0 < I) (hEcmin : 0 < E_cmin) (hEcmaxSq : 0 < E_cmaxSq)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hn : 4 * E_cmaxSq * Real.log (δ⁻¹) < (n : ℝ) * E_cmin ^ 2) :
    let β := catoniOptimalBeta n I E_cmin E_cmaxSq δ
    0 < β ∧
      4 * E_cmaxSq * Real.log (δ⁻¹) / (E_cmin ^ 2 - 4 * β ^ 2 * E_cmaxSq * I) ≤ (n : ℝ) ∧
      0 < 4 * E_cmaxSq * Real.log (δ⁻¹) / (E_cmin ^ 2 - 4 * β ^ 2 * E_cmaxSq * I) := by
  intro β
  obtain ⟨hβ_pos, hβ_sq⟩ := catoniOptimalBeta_sq hI hEcmin hEcmaxSq hδ hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hL : 0 < Real.log (δ⁻¹) := log_inv_pos_of_mem_Ioo hδ
  have hden_eq : E_cmin ^ 2 - 4 * β ^ 2 * E_cmaxSq * I =
      (((n : ℝ) * E_cmin ^ 2 - 2 * E_cmaxSq * Real.log (δ⁻¹)) ^ 2 +
        12 * (E_cmaxSq * Real.log (δ⁻¹)) ^ 2) / ((n : ℝ) ^ 2 * E_cmin ^ 2) := by
    change E_cmin ^ 2 - 4 * (catoniOptimalBeta n I E_cmin E_cmaxSq δ) ^ 2 * E_cmaxSq * I = _
    rw [hβ_sq]; field_simp [hn_pos.ne', hEcmin.ne', hI.ne']; ring
  have hden_pos : 0 < E_cmin ^ 2 - 4 * β ^ 2 * E_cmaxSq * I := by rw [hden_eq]; positivity
  refine ⟨hβ_pos, ?_, by positivity⟩
  rw [div_le_iff₀ hden_pos, hden_eq,
    show (n : ℝ) * ((((n : ℝ) * E_cmin ^ 2 - 2 * E_cmaxSq * Real.log (δ⁻¹)) ^ 2 +
        12 * (E_cmaxSq * Real.log (δ⁻¹)) ^ 2) / ((n : ℝ) ^ 2 * E_cmin ^ 2)) =
      (((n : ℝ) * E_cmin ^ 2 - 2 * E_cmaxSq * Real.log (δ⁻¹)) ^ 2 +
        12 * (E_cmaxSq * Real.log (δ⁻¹)) ^ 2) / ((n : ℝ) * E_cmin ^ 2) by
      field_simp [hn_pos.ne', hEcmin.ne'],
    le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg ((n : ℝ) * E_cmin ^ 2 - 4 * E_cmaxSq * Real.log (δ⁻¹))]

/-- Closed-form radius achieved at the optimal tuning parameter $\beta_{\mathrm{opt},1}$
(`arXiv:2210.09398` Section 3, L472–473). -/
theorem catoniConfidenceRadius_optimalBeta_eq {n : ℕ} [NeZero n] {I E_cmin E_cmaxSq δ : ℝ}
    (hI : 0 < I) (hEcmin : 0 < E_cmin) (hEcmaxSq : 0 < E_cmaxSq)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hn : 4 * E_cmaxSq * Real.log (δ⁻¹) < (n : ℝ) * E_cmin ^ 2) :
    catoniConfidenceRadius n (catoniOptimalBeta n I E_cmin E_cmaxSq δ) I E_cmin E_cmaxSq δ =
      2 * Real.sqrt (I * Real.log (δ⁻¹) /
        ((n : ℝ) * E_cmin ^ 2 - 4 * E_cmaxSq * Real.log (δ⁻¹))) := by
  set β := catoniOptimalBeta n I E_cmin E_cmaxSq δ
  obtain ⟨hβ_pos, hβ_sq⟩ := catoniOptimalBeta_sq hI hEcmin hEcmaxSq hδ hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hL : 0 < Real.log (δ⁻¹) := log_inv_pos_of_mem_Ioo hδ
  set L := Real.log (δ⁻¹)
  have hsub_pos : 0 < (n : ℝ) * E_cmin ^ 2 - 4 * E_cmaxSq * L := sub_pos.mpr hn
  have hsqrt_eq : Real.sqrt (1 - 4 * β ^ 2 * E_cmaxSq * I / E_cmin ^ 2 -
      4 * E_cmaxSq * L / ((n : ℝ) * E_cmin ^ 2)) =
      ((n : ℝ) * E_cmin ^ 2 - 4 * E_cmaxSq * L) / ((n : ℝ) * E_cmin ^ 2) := by
    rw [show 1 - 4 * β ^ 2 * E_cmaxSq * I / E_cmin ^ 2 -
        4 * E_cmaxSq * L / ((n : ℝ) * E_cmin ^ 2) =
        (((n : ℝ) * E_cmin ^ 2 - 4 * E_cmaxSq * L) / ((n : ℝ) * E_cmin ^ 2)) ^ 2 by
      rw [hβ_sq]; field_simp [hn_pos.ne', hEcmin.ne', hI.ne']; ring, Real.sqrt_sq (by positivity)]
  have hr_pos : 0 < catoniConfidenceRadius n β I E_cmin E_cmaxSq δ :=
    catoniConfidenceRadius_pos hβ_pos hEcmin hI.le hδ
  have hrhs_pos : 0 < 2 * Real.sqrt (I * L /
      ((n : ℝ) * E_cmin ^ 2 - 4 * E_cmaxSq * L)) := by positivity
  have h6 : (n : ℝ) * E_cmin ^ 2 - 2 * E_cmaxSq * L ≠ 0 := by
    have : 0 < E_cmaxSq * L := mul_pos hEcmaxSq hL; linarith
  have hnum_eq : β * I + L / ((n : ℝ) * β) =
      (2 * L * ((n : ℝ) * E_cmin ^ 2 - 2 * E_cmaxSq * L) / ((n : ℝ) * E_cmin ^ 2)) /
        ((n : ℝ) * β) := by
    have htop : β ^ 2 * I * (n : ℝ) + L =
        2 * L * ((n : ℝ) * E_cmin ^ 2 - 2 * E_cmaxSq * L) / ((n : ℝ) * E_cmin ^ 2) := by
      rw [hβ_sq]; field_simp [hn_pos.ne', hEcmin.ne', hI.ne']; ring
    rw [← htop]; field_simp [hn_pos.ne', hβ_pos.ne']
  have hden_eq : (1 / 2) * E_cmin *
      (1 + ((n : ℝ) * E_cmin ^ 2 - 4 * E_cmaxSq * L) / ((n : ℝ) * E_cmin ^ 2)) =
      E_cmin * ((n : ℝ) * E_cmin ^ 2 - 2 * E_cmaxSq * L) / ((n : ℝ) * E_cmin ^ 2) := by
    field_simp [hn_pos.ne', hEcmin.ne']; ring
  have hr_simp : catoniConfidenceRadius n β I E_cmin E_cmaxSq δ =
      2 * L / ((n : ℝ) * β * E_cmin) := by
    rw [catoniConfidenceRadius_def]
    change (β * I + L / ((n : ℝ) * β)) /
      ((1 / 2) * E_cmin * (1 + Real.sqrt (1 - 4 * β ^ 2 * E_cmaxSq * I / E_cmin ^ 2 -
        4 * E_cmaxSq * L / ((n : ℝ) * E_cmin ^ 2)))) = _
    rw [hsqrt_eq, hnum_eq, hden_eq]
    have h6' : (n : ℝ) * E_cmin ^ 2 - 2 * L * E_cmaxSq ≠ 0 := by rw [mul_right_comm]; exact h6
    field_simp [hn_pos.ne', hEcmin.ne', h6', hβ_pos.ne']
  suffices hsq : (catoniConfidenceRadius n β I E_cmin E_cmaxSq δ) ^ 2 =
      (2 * Real.sqrt (I * L / ((n : ℝ) * E_cmin ^ 2 - 4 * E_cmaxSq * L))) ^ 2 by nlinarith
  rw [hr_simp, mul_pow, Real.sq_sqrt (by positivity), div_pow, mul_pow, mul_pow, mul_pow, hβ_sq]
  field_simp [hn_pos.ne', hEcmin.ne', hI.ne', hsub_pos.ne', hL.ne']

/-- Global optimality of $\beta_{\mathrm{opt},1}$: for every admissible $\beta > 0$,
$r_1(\beta_{\mathrm{opt},1}) \le r_1(\beta)$ (`arXiv:2210.09398` Section 3, L470–473). -/
theorem catoniConfidenceRadius_optimalBeta_le {n : ℕ} [NeZero n] {β I E_cmin E_cmaxSq δ : ℝ}
    (hβ : 0 < β) (hI : 0 < I) (hEcmin : 0 < E_cmin) (hEcmaxSq : 0 < E_cmaxSq)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hn_low : 4 * E_cmaxSq * Real.log (δ⁻¹) / (E_cmin ^ 2 - 4 * β ^ 2 * E_cmaxSq * I) ≤ (n : ℝ))
    (hn_pos_rhs : 0 < 4 * E_cmaxSq * Real.log (δ⁻¹) / (E_cmin ^ 2 - 4 * β ^ 2 * E_cmaxSq * I)) :
    catoniConfidenceRadius n (catoniOptimalBeta n I E_cmin E_cmaxSq δ) I E_cmin E_cmaxSq δ ≤
      catoniConfidenceRadius n β I E_cmin E_cmaxSq δ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hL : 0 < Real.log (δ⁻¹) := log_inv_pos_of_mem_Ioo hδ
  have hdisc := catoniDiscriminant_nonneg hEcmin hEcmaxSq hδ hn_low hn_pos_rhs
  have hn_strict : 4 * E_cmaxSq * Real.log (δ⁻¹) < (n : ℝ) * E_cmin ^ 2 := by
    have hden : 0 < E_cmin ^ 2 - 4 * β ^ 2 * E_cmaxSq * I := by
      by_contra hle; push Not at hle
      linarith [div_nonpos_of_nonneg_of_nonpos
        (by positivity : 0 ≤ 4 * E_cmaxSq * Real.log (δ⁻¹)) hle]
    have h4 : 0 < (n : ℝ) * (4 * β ^ 2 * E_cmaxSq * I) := by positivity
    linarith [(div_le_iff₀ hden).mp hn_low]
  rw [catoniConfidenceRadius_optimalBeta_eq hI hEcmin hEcmaxSq hδ hn_strict]
  set L := Real.log (δ⁻¹)
  have hr_pos : 0 < catoniConfidenceRadius n β I E_cmin E_cmaxSq δ :=
    catoniConfidenceRadius_pos hβ hEcmin hI.le hδ
  have hlhs_pos : 0 < 2 * Real.sqrt (I * L /
      ((n : ℝ) * E_cmin ^ 2 - 4 * E_cmaxSq * L)) := by positivity
  suffices hsq : (2 * Real.sqrt (I * L /
      ((n : ℝ) * E_cmin ^ 2 - 4 * E_cmaxSq * L))) ^ 2 ≤
      (catoniConfidenceRadius n β I E_cmin E_cmaxSq δ) ^ 2 by nlinarith
  set s := Real.sqrt (1 - 4 * β ^ 2 * E_cmaxSq * I / E_cmin ^ 2 -
    4 * E_cmaxSq * L / ((n : ℝ) * E_cmin ^ 2))
  have hs_sq : s ^ 2 = 1 - 4 * β ^ 2 * E_cmaxSq * I / E_cmin ^ 2 -
      4 * E_cmaxSq * L / ((n : ℝ) * E_cmin ^ 2) := Real.sq_sqrt hdisc
  set pSq := 1 - 4 * E_cmaxSq * L / ((n : ℝ) * E_cmin ^ 2)
  have hpSq_pos : 0 < pSq := by
    dsimp [pSq]; rw [sub_pos, div_lt_one (by positivity)]; exact hn_strict
  have hps_diff : pSq - s ^ 2 = 4 * β ^ 2 * E_cmaxSq * I / E_cmin ^ 2 := by dsimp [pSq]; linarith
  have hps_pos : 0 < pSq - s ^ 2 := by rw [hps_diff]; positivity
  have h1s_ne : 1 + s ≠ 0 := by have := Real.sqrt_nonneg (1 - 4 * β ^ 2 * E_cmaxSq * I /
    E_cmin ^ 2 - 4 * E_cmaxSq * L / ((n : ℝ) * E_cmin ^ 2)); linarith
  have hr_simp : catoniConfidenceRadius n β I E_cmin E_cmaxSq δ =
      E_cmin * (1 - s) / (2 * E_cmaxSq * β) := by
    rw [catoniConfidenceRadius_def]
    change (β * I + L / ((n : ℝ) * β)) / ((1 / 2) * E_cmin * (1 + s)) = _
    have h1ms_clear : (1 - s ^ 2) * E_cmin ^ 2 * (n : ℝ) =
        4 * E_cmaxSq * (β ^ 2 * I * (n : ℝ) + L) := by
      rw [hs_sq]; field_simp [hn_pos.ne', hEcmin.ne']; ring
    field_simp [hn_pos.ne', hEcmin.ne', hEcmaxSq.ne', hβ.ne', h1s_ne]
    linear_combination -h1ms_clear
  rw [mul_pow, Real.sq_sqrt (by positivity), hr_simp, div_pow,
    show (2 * E_cmaxSq * β) ^ 2 = 4 * E_cmaxSq ^ 2 * β ^ 2 by ring,
    show β ^ 2 = E_cmin ^ 2 * (pSq - s ^ 2) / (4 * E_cmaxSq * I) by
      rw [hps_diff]; field_simp [hEcmin.ne', hEcmaxSq.ne', hI.ne'],
    show (2 : ℝ) ^ 2 * (I * L / ((n : ℝ) * E_cmin ^ 2 - 4 * E_cmaxSq * L)) =
      4 * (I * L) / ((n : ℝ) * E_cmin ^ 2 - 4 * E_cmaxSq * L) by ring,
    div_le_div_iff₀ (sub_pos.mpr hn_strict) (by positivity)]
  have hlog_eq : 4 * E_cmaxSq * L = (n : ℝ) * E_cmin ^ 2 * (1 - pSq) := by
    dsimp [pSq]; field_simp [hn_pos.ne', hEcmin.ne']; ring
  have hdiff_id : (E_cmin * (1 - s)) ^ 2 * ((n : ℝ) * E_cmin ^ 2 - 4 * E_cmaxSq * L) *
        (4 * E_cmaxSq * I) -
      4 * (I * L) * (4 * E_cmaxSq ^ 2 * (E_cmin ^ 2 * (pSq - s ^ 2))) =
      4 * E_cmaxSq * I * (n : ℝ) * E_cmin ^ 4 * (s - pSq) ^ 2 := by
    rw [show (n : ℝ) * E_cmin ^ 2 - 4 * E_cmaxSq * L = (n : ℝ) * E_cmin ^ 2 * pSq by
        rw [hlog_eq]; ring,
      show 4 * (I * L) * (4 * E_cmaxSq ^ 2 * (E_cmin ^ 2 * (pSq - s ^ 2))) =
        4 * I * E_cmaxSq * (4 * E_cmaxSq * L) * E_cmin ^ 2 * (pSq - s ^ 2) by ring, hlog_eq]
    ring
  have hdiff_nn : 0 ≤ 4 * E_cmaxSq * I * (n : ℝ) * E_cmin ^ 4 * (s - pSq) ^ 2 := by positivity
  rw [show 4 * (I * L) * (4 * E_cmaxSq ^ 2 * (E_cmin ^ 2 * (pSq - s ^ 2) / (4 * E_cmaxSq * I))) =
      (4 * (I * L) * (4 * E_cmaxSq ^ 2 * (E_cmin ^ 2 * (pSq - s ^ 2)))) /
        (4 * E_cmaxSq * I) by ring, div_le_iff₀ (by positivity)]
  linarith

/-- Optimal convergence rate at $\beta = \beta_{\mathrm{opt},1}$
(`arXiv:2210.09398` Section 2.2, Theorem `\label{eq:cantoniG}`(ii), `\label{eq:T1}`). -/
theorem catoniZEstimator_optimalRate {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] {P : Measure Ω} [IsProbabilityMeasure P] {l : 𝒳 → ℝ → ℝ}
    {n : ℕ} [NeZero n] {X : Fin n → Ω → 𝒳} {θ_hat : (Fin n → 𝒳) → ℝ}
    {cmin cmax : 𝒳 → ℝ} {θStar I E_cmin E_cmaxSq δ : ℝ}
    (hI : 0 < I) (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hX_ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hcmin_pos : ∀ x, 0 < cmin x) (hmono : ∀ x, Monotone (deriv (l x)))
    (hlip_low : ∀ x θ, cmin x * |θ - θStar| ≤ |deriv (l x) θ - deriv (l x) θStar|)
    (hlip_high : ∀ x θ, |deriv (l x) θ - deriv (l x) θStar| ≤ cmax x * |θ - θStar|)
    (hscore_zero : ∫ ω, deriv (l (X 0 ω)) θStar ∂P = 0)
    (hI_eq : I = ∫ ω, deriv (l (X 0 ω)) θStar ^ 2 ∂P)
    (hEcmin_eq : E_cmin = ∫ ω, cmin (X 0 ω) ∂P)
    (hEcmaxSq_eq : E_cmaxSq = ∫ ω, cmax (X 0 ω) ^ 2 ∂P)
    (hcmin_int : Integrable (fun ω ↦ cmin (X 0 ω)) P)
    (hcmaxSq_int : Integrable (fun ω ↦ cmax (X 0 ω) ^ 2) P)
    (hscoreSq_int : Integrable (fun ω ↦ deriv (l (X 0 ω)) θStar ^ 2) P)
    (hl_meas : ∀ θ, Measurable (fun x ↦ deriv (l x) θ))
    (hl_int1 : ∀ θ, Integrable (fun ω ↦ deriv (l (X 0 ω)) θ) P)
    (hl_int2 : ∀ θ, Integrable (fun ω ↦ deriv (l (X 0 ω)) θ ^ 2) P)
    (hn : 4 * E_cmaxSq * Real.log (δ⁻¹) < (n : ℝ) * E_cmin ^ 2)
    (hest : IsCatoniZEstimator l n (catoniOptimalBeta n I E_cmin E_cmaxSq δ) θ_hat) :
    1 - 2 * δ ≤ P.real {ω | |θ_hat (fun i ↦ X i ω) - θStar| <
      2 * Real.sqrt (I * Real.log (δ⁻¹) /
        ((n : ℝ) * E_cmin ^ 2 - 4 * E_cmaxSq * Real.log (δ⁻¹)))} := by
  have hEcmin_pos : 0 < E_cmin := hEcmin_eq ▸ integral_cmin_pos hcmin_pos hcmin_int
  have hEcmaxSq_pos : 0 < E_cmaxSq :=
    hEcmaxSq_eq ▸ integral_cmax_sq_pos hcmin_pos hlip_low hlip_high hcmaxSq_int
  obtain ⟨hβ_pos, hn_low, hn_pos_rhs⟩ :=
    catoniOptimalBeta_admissible hI hEcmin_pos hEcmaxSq_pos hδ hn
  have hsq_bound : ∀ θ, ∫ ω, deriv (l (X 0 ω)) θ ^ 2 ∂P ≤
      2 * ((θ - θStar) ^ 2 * E_cmaxSq + I) := fun θ ↦ by
    have hpt : ∀ ω, deriv (l (X 0 ω)) θ ^ 2 ≤
        2 * ((θ - θStar) ^ 2 * cmax (X 0 ω) ^ 2 + deriv (l (X 0 ω)) θStar ^ 2) := fun ω ↦ by
      have hsq1 : (deriv (l (X 0 ω)) θ - deriv (l (X 0 ω)) θStar) ^ 2 ≤
          (cmax (X 0 ω) * |θ - θStar|) ^ 2 := by
        rw [← sq_abs (deriv (l (X 0 ω)) θ - deriv (l (X 0 ω)) θStar)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hlip_high (X 0 ω) θ) 2
      have hsq2 : (cmax (X 0 ω) * |θ - θStar|) ^ 2 = (θ - θStar) ^ 2 * cmax (X 0 ω) ^ 2 := by
        rw [mul_pow, sq_abs]; ring
      nlinarith [sq_nonneg ((deriv (l (X 0 ω)) θ - deriv (l (X 0 ω)) θStar) -
        deriv (l (X 0 ω)) θStar)]
    calc
      ∫ ω, deriv (l (X 0 ω)) θ ^ 2 ∂P ≤
          ∫ ω, 2 * ((θ - θStar) ^ 2 * cmax (X 0 ω) ^ 2 + deriv (l (X 0 ω)) θStar ^ 2) ∂P :=
        integral_mono (hl_int2 θ)
          (((hcmaxSq_int.const_mul ((θ - θStar) ^ 2)).add hscoreSq_int).const_mul 2) hpt
      _ = 2 * ((θ - θStar) ^ 2 * E_cmaxSq + I) := by
        rw [integral_const_mul, integral_add (hcmaxSq_int.const_mul _) hscoreSq_int,
          integral_const_mul, ← hEcmaxSq_eq, ← hI_eq]
  have hci := catoni_two_sided_confidence_core hβ_pos hδ hX_meas hX_indep hX_ident hmono hlip_low
    hscore_zero hEcmin_eq hcmin_int hl_meas hl_int1 hl_int2 hsq_bound
    hEcmin_pos hEcmaxSq_pos hI.le hn_low hn_pos_rhs hest
  dsimp only at hci
  rw [catoniConfidenceRadius_optimalBeta_eq hI hEcmin_pos hEcmaxSq_pos hδ hn] at hci
  convert hci using 2; ext ω; simp only [mem_ofPred_eq, abs_lt]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Optimal tuning parameter $\beta_{\mathrm{opt},2}$ in the constant-curvature regime
$c_{\min}(x) = c_{\max}(x) \equiv c > 0$
(`arXiv:2210.09398` Section 2.2, Theorem `\label{eq:cantoniG}`(iii)). -/
@[expose] noncomputable def catoniConstLipOptimalBeta (n : ℕ) (I δ : ℝ) : ℝ :=
  Real.sqrt (2 * Real.log (δ⁻¹) / ((n : ℝ) * I *
    (1 + 2 * Real.log (δ⁻¹) / ((n : ℝ) - 2 * Real.log (δ⁻¹)))))

/-- Unfolding lemma for `catoniConstLipOptimalBeta`. -/
lemma catoniConstLipOptimalBeta_def (n : ℕ) (I δ : ℝ) :
    catoniConstLipOptimalBeta n I δ =
      Real.sqrt (2 * Real.log (δ⁻¹) / ((n : ℝ) * I *
        (1 + 2 * Real.log (δ⁻¹) / ((n : ℝ) - 2 * Real.log (δ⁻¹))))) := rfl

private lemma const_lip_score_sq_eq {Ω 𝒳 : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {l : 𝒳 → ℝ → ℝ} {X : Ω → 𝒳} {θStar I c : ℝ}
    (hmono : ∀ x, Monotone (deriv (l x)))
    (hlip_low : ∀ x θ, c * |θ - θStar| ≤ |deriv (l x) θ - deriv (l x) θStar|)
    (hlip_high : ∀ x θ, |deriv (l x) θ - deriv (l x) θStar| ≤ c * |θ - θStar|)
    (hscore_zero : ∫ ω, deriv (l (X ω)) θStar ∂P = 0)
    (hI_eq : I = ∫ ω, deriv (l (X ω)) θStar ^ 2 ∂P)
    (hscoreSq_int : Integrable (fun ω ↦ deriv (l (X ω)) θStar ^ 2) P)
    (hl_int1 : Integrable (fun ω ↦ deriv (l (X ω)) θStar) P) (θ : ℝ) :
    ∫ ω, deriv (l (X ω)) θ ^ 2 ∂P = c ^ 2 * (θ - θStar) ^ 2 + I := by
  have hpt : ∀ ω, deriv (l (X ω)) θ ^ 2 =
      c ^ 2 * (θ - θStar) ^ 2 + 2 * (c * (θ - θStar)) * deriv (l (X ω)) θStar +
        deriv (l (X ω)) θStar ^ 2 := fun ω ↦ by
    have habs_eq := le_antisymm (hlip_high (X ω) θ) (hlip_low (X ω) θ)
    have hdiff_eq : deriv (l (X ω)) θ - deriv (l (X ω)) θStar = c * (θ - θStar) := by
      rcases le_total θStar θ with hθ | hθ
      · rw [abs_of_nonneg (sub_nonneg.mpr (hmono (X ω) hθ)),
          abs_of_nonneg (sub_nonneg.mpr hθ)] at habs_eq; exact habs_eq
      · rw [abs_of_nonpos (sub_nonpos.mpr (hmono (X ω) hθ)),
          abs_of_nonpos (sub_nonpos.mpr hθ)] at habs_eq; linarith
    linear_combination (deriv (l (X ω)) θ + deriv (l (X ω)) θStar + c * (θ - θStar)) * hdiff_eq
  have hint_a : Integrable (fun _ : Ω ↦ c ^ 2 * (θ - θStar) ^ 2) P := integrable_const _
  have hint_b : Integrable (fun ω ↦ 2 * (c * (θ - θStar)) * deriv (l (X ω)) θStar) P :=
    hl_int1.const_mul _
  calc
    ∫ ω, deriv (l (X ω)) θ ^ 2 ∂P =
        ∫ ω, (c ^ 2 * (θ - θStar) ^ 2 + 2 * (c * (θ - θStar)) * deriv (l (X ω)) θStar +
          deriv (l (X ω)) θStar ^ 2) ∂P := integral_congr_ae (ae_of_all P hpt)
    _ = (∫ ω : Ω, (c ^ 2 * (θ - θStar) ^ 2 +
          2 * (c * (θ - θStar)) * deriv (l (X ω)) θStar) ∂P) +
        ∫ ω, deriv (l (X ω)) θStar ^ 2 ∂P := integral_add (hint_a.add hint_b) hscoreSq_int
    _ = c ^ 2 * (θ - θStar) ^ 2 + I := by
      rw [integral_add hint_a hint_b, integral_const, probReal_univ, smul_eq_mul, one_mul,
        integral_const_mul, hscore_zero, mul_zero, add_zero, ← hI_eq]

/-- Sharper confidence interval in the constant-curvature regime
$c_{\min}(x) = c_{\max}(x) \equiv c > 0$, where the cross term vanishes
(`arXiv:2210.09398` Section 2.2, Theorem `\label{eq:cantoniG}`(iii), `\label{equ6}`). -/
theorem catoniZEstimator_constLip_confidenceInterval {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] {P : Measure Ω} [IsProbabilityMeasure P] {l : 𝒳 → ℝ → ℝ}
    {n : ℕ} [NeZero n] {X : Fin n → Ω → 𝒳} {θ_hat : (Fin n → 𝒳) → ℝ}
    {β θStar I c δ : ℝ}
    (hβ : 0 < β) (hc : 0 < c) (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hX_ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hmono : ∀ x, Monotone (deriv (l x)))
    (hlip_low : ∀ x θ, c * |θ - θStar| ≤ |deriv (l x) θ - deriv (l x) θStar|)
    (hlip_high : ∀ x θ, |deriv (l x) θ - deriv (l x) θStar| ≤ c * |θ - θStar|)
    (hscore_zero : ∫ ω, deriv (l (X 0 ω)) θStar ∂P = 0)
    (hI_eq : I = ∫ ω, deriv (l (X 0 ω)) θStar ^ 2 ∂P)
    (hscoreSq_int : Integrable (fun ω ↦ deriv (l (X 0 ω)) θStar ^ 2) P)
    (hl_meas : ∀ θ, Measurable (fun x ↦ deriv (l x) θ))
    (hl_int1 : ∀ θ, Integrable (fun ω ↦ deriv (l (X 0 ω)) θ) P)
    (hl_int2 : ∀ θ, Integrable (fun ω ↦ deriv (l (X 0 ω)) θ ^ 2) P)
    (hn_low : 2 * Real.log (δ⁻¹) / (1 - β ^ 2 * I) ≤ (n : ℝ))
    (hn_pos_rhs : 0 < 2 * Real.log (δ⁻¹) / (1 - β ^ 2 * I))
    (hest : IsCatoniZEstimator l n β θ_hat) :
    let r₂ := (β * I / 2 + Real.log (δ⁻¹) / ((n : ℝ) * β)) /
      ((1 / 2) * c * (1 + Real.sqrt (1 - β ^ 2 * I - 2 * Real.log (δ⁻¹) / (n : ℝ))))
    1 - 2 * δ ≤ P.real {ω | θStar - r₂ ≤ θ_hat (fun i ↦ X i ω) ∧
      θ_hat (fun i ↦ X i ω) ≤ θStar + r₂} := by
  have hI_nonneg : 0 ≤ I := hI_eq ▸ integral_nonneg fun _ ↦ sq_nonneg _
  have hr_eq : (β * I / 2 + Real.log (δ⁻¹) / ((n : ℝ) * β)) /
      ((1 / 2) * c * (1 + Real.sqrt (1 - β ^ 2 * I - 2 * Real.log (δ⁻¹) / (n : ℝ)))) =
      catoniConfidenceRadius n β (I / 2) c (c ^ 2 / 2) δ := by
    rw [catoniConfidenceRadius_def]; congr 2; · ring
    · congr 2; field_simp [hc.ne']; ring
  have hsq_bound : ∀ θ, ∫ ω, deriv (l (X 0 ω)) θ ^ 2 ∂P ≤
      2 * ((θ - θStar) ^ 2 * (c ^ 2 / 2) + I / 2) := fun θ ↦ by
    rw [const_lip_score_sq_eq hmono hlip_low hlip_high hscore_zero hI_eq
      hscoreSq_int (hl_int1 θStar) θ]; ring_nf; exact le_rfl
  have hden1 : 1 - β ^ 2 * I ≠ 0 := fun h0 ↦ by
    rw [h0, div_zero] at hn_pos_rhs; exact lt_irrefl 0 hn_pos_rhs
  have hratio_eq : 4 * (c ^ 2 / 2) * Real.log (δ⁻¹) /
      (c ^ 2 - 4 * β ^ 2 * (c ^ 2 / 2) * (I / 2)) =
      2 * Real.log (δ⁻¹) / (1 - β ^ 2 * I) := by
    rw [show c ^ 2 - 4 * β ^ 2 * (c ^ 2 / 2) * (I / 2) = c ^ 2 * (1 - β ^ 2 * I) by ring]
    field_simp [hc.ne', hden1]; ring
  have hcore := catoni_two_sided_confidence_core (cmin := fun _ ↦ c) hβ hδ hX_meas hX_indep hX_ident
    hmono hlip_low hscore_zero (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
    (integrable_const c) hl_meas hl_int1 hl_int2 hsq_bound
    hc (by positivity) (by positivity) (hratio_eq ▸ hn_low) (hratio_eq ▸ hn_pos_rhs) hest
  dsimp only at hcore ⊢; rw [hr_eq]
  exact hcore.trans (measureReal_mono fun _ ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩)

/-- Optimal convergence rate in the constant-curvature regime
$c_{\min}(x) = c_{\max}(x) \equiv c > 0$ at $\beta = \beta_{\mathrm{opt},2}$
(`arXiv:2210.09398` Section 2.2, Theorem `\label{eq:cantoniG}`(iii), `\label{eq:T1}`). -/
theorem catoniZEstimator_constLip_optimalRate {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] {P : Measure Ω} [IsProbabilityMeasure P] {l : 𝒳 → ℝ → ℝ}
    {n : ℕ} [NeZero n] {X : Fin n → Ω → 𝒳} {θ_hat : (Fin n → 𝒳) → ℝ}
    {θStar I c δ : ℝ}
    (hI : 0 < I) (hc : 0 < c) (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hX_ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hmono : ∀ x, Monotone (deriv (l x)))
    (hlip_low : ∀ x θ, c * |θ - θStar| ≤ |deriv (l x) θ - deriv (l x) θStar|)
    (hlip_high : ∀ x θ, |deriv (l x) θ - deriv (l x) θStar| ≤ c * |θ - θStar|)
    (hscore_zero : ∫ ω, deriv (l (X 0 ω)) θStar ∂P = 0)
    (hI_eq : I = ∫ ω, deriv (l (X 0 ω)) θStar ^ 2 ∂P)
    (hscoreSq_int : Integrable (fun ω ↦ deriv (l (X 0 ω)) θStar ^ 2) P)
    (hl_meas : ∀ θ, Measurable (fun x ↦ deriv (l x) θ))
    (hl_int1 : ∀ θ, Integrable (fun ω ↦ deriv (l (X 0 ω)) θ) P)
    (hl_int2 : ∀ θ, Integrable (fun ω ↦ deriv (l (X 0 ω)) θ ^ 2) P)
    (hn : 2 * Real.log (δ⁻¹) < (n : ℝ))
    (hest : IsCatoniZEstimator l n (catoniConstLipOptimalBeta n I δ) θ_hat) :
    1 - 2 * δ ≤ P.real {ω | |θ_hat (fun i ↦ X i ω) - θStar| <
      Real.sqrt (2 * I * Real.log (δ⁻¹) /
        ((n : ℝ) * c ^ 2 - 2 * c ^ 2 * Real.log (δ⁻¹)))} := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hL : 0 < Real.log (δ⁻¹) := log_inv_pos_of_mem_Ioo hδ
  set L := Real.log (δ⁻¹)
  have hsub_n : 0 < (n : ℝ) - 2 * L := sub_pos.mpr hn
  have hβ_eq : catoniConstLipOptimalBeta n I δ =
      catoniOptimalBeta n (I / 2) c (c ^ 2 / 2) δ := by
    rw [catoniConstLipOptimalBeta_def, catoniOptimalBeta_def]
    change Real.sqrt (2 * L / ((n : ℝ) * I * (1 + 2 * L / ((n : ℝ) - 2 * L)))) =
      Real.sqrt (L / ((n : ℝ) * (I / 2) *
        (1 + 4 * (c ^ 2 / 2) * L / ((n : ℝ) * c ^ 2 - 4 * (c ^ 2 / 2) * L))))
    congr 1
    have hd2 : c ^ 2 * ((n : ℝ) - 2 * L) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hc.ne') hsub_n.ne'
    rw [show (n : ℝ) * c ^ 2 - 4 * (c ^ 2 / 2) * L = c ^ 2 * ((n : ℝ) - 2 * L) by ring,
      one_add_div hsub_n.ne', one_add_div hd2]
    field_simp [hn_pos.ne', hc.ne', hI.ne', hsub_n.ne']
    rw [show L = Real.log (δ⁻¹) from rfl]; ring
  have hn' : 4 * (c ^ 2 / 2) * Real.log (δ⁻¹) < (n : ℝ) * c ^ 2 := by
    rw [show 4 * (c ^ 2 / 2) * Real.log (δ⁻¹) = c ^ 2 * (2 * Real.log (δ⁻¹)) by ring]
    nlinarith [sq_pos_of_pos hc]
  obtain ⟨hβ_pos, hn_low', hn_pos_rhs'⟩ :=
    catoniOptimalBeta_admissible (by positivity : 0 < I / 2) hc (by positivity) hδ hn'
  rw [← hβ_eq] at hβ_pos
  have hsq_bound : ∀ θ, ∫ ω, deriv (l (X 0 ω)) θ ^ 2 ∂P ≤
      2 * ((θ - θStar) ^ 2 * (c ^ 2 / 2) + I / 2) := fun θ ↦ by
    rw [const_lip_score_sq_eq hmono hlip_low hlip_high hscore_zero hI_eq
      hscoreSq_int (hl_int1 θStar) θ]; ring_nf; exact le_rfl
  have hci := catoni_two_sided_confidence_core (cmin := fun _ ↦ c) hβ_pos hδ hX_meas hX_indep
    hX_ident hmono hlip_low hscore_zero
    (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
    (integrable_const c) hl_meas hl_int1 hl_int2 hsq_bound hc (by positivity) (by positivity)
    (by rw [hβ_eq]; exact hn_low') (by rw [hβ_eq]; exact hn_pos_rhs') hest
  dsimp only at hci
  have hr₂_eq : catoniConfidenceRadius n (catoniConstLipOptimalBeta n I δ) (I / 2) c (c ^ 2 / 2) δ =
      Real.sqrt (2 * I * Real.log (δ⁻¹) /
        ((n : ℝ) * c ^ 2 - 2 * c ^ 2 * Real.log (δ⁻¹))) := by
    rw [hβ_eq, catoniConfidenceRadius_optimalBeta_eq (by positivity) hc (by positivity) hδ hn']
    have hsub : 0 < (n : ℝ) * c ^ 2 - 2 * c ^ 2 * L := by
      rw [show (n : ℝ) * c ^ 2 - 2 * c ^ 2 * L = c ^ 2 * ((n : ℝ) - 2 * L) by ring]
      exact mul_pos (sq_pos_of_pos hc) hsub_n
    rw [show (n : ℝ) * c ^ 2 - 4 * (c ^ 2 / 2) * L = (n : ℝ) * c ^ 2 - 2 * c ^ 2 * L by ring,
      show 2 * Real.sqrt (I / 2 * L / ((n : ℝ) * c ^ 2 - 2 * c ^ 2 * L)) =
        Real.sqrt (2 ^ 2) * Real.sqrt (I / 2 * L / ((n : ℝ) * c ^ 2 - 2 * c ^ 2 * L)) by
        rw [Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by norm_num)]
    congr 1; dsimp [L]
    have hsub' : (n : ℝ) * c ^ 2 - 2 * c ^ 2 * Real.log (δ⁻¹) ≠ 0 := hsub.ne'
    field_simp [hc.ne', hsub']
  rw [hr₂_eq] at hci
  convert hci using 2; ext ω; simp only [mem_ofPred_eq, abs_lt]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

end CatoniConfidence

end Papers.arxiv_2210_09398
