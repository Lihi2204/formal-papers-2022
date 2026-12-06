module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meisam Mohammady, "Randomized Privacy
   Budget Differential Privacy", arXiv:2209.01468 (v1), https://arxiv.org/abs/2209.01468. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_01468.MGFAndPrivacy

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2209_01468.UtilityAndNecessary

/-!
# Discrete Inverse-Scale Distributions for the Randomized DP Laplace Mechanism

This module formalizes Section 4.5.1 (`Discrete Probability Distributions`) of Meisam Mohammady,
*Randomized Privacy Budget Differential Privacy* (`arXiv:2209.01468v1`, `main.tex`, lines 486–536):

1. **Degenerate (Dirac) inverse-scale distribution** (Theorem 4.7, `main.tex:514–517`):
   `degenerateInvScaleMeasure`, `mgf_degenerateInvScaleMeasure`,
   `randLaplacePrivacyParam_degenerate`, `randLaplaceMechanism_degenerate_eq`,
   `degenerate_randLaplace_isPureDP`, and `degenerate_necessary_condition_eq`.
2. **Bernoulli two-point inverse-scale distribution** (Theorem 4.8, `main.tex:531–534`):
   `bernoulliInvScaleMeasure`, `mgf_bernoulliInvScaleMeasure`,
   `deriv_mgf_bernoulliInvScaleMeasure`, `randLaplacePrivacyParam_bernoulli`,
   `bernoulli_randLaplace_isPureDP`, `bernoulli_randLaplace_isPureDP_max`,
   `bernoulli_privacyRatio_sub_mgf_eq`, `randLaplacePrivacyParam_bernoulli_le_log_mgf`,
   `bernoulli_randLaplace_isPureDP_log_mgf`, `bernoulli_log_mgf_dp_counterexample`, and
   `bernoulli_log_mgf_dp_nonvacuous`.

## Formalization notes

In `main.tex` (`arXiv:2209.01468v1`), Theorem 4.8 (`main.tex:531–534`) states that the Bernoulli
inverse-scale Randomized DP Laplace
mechanism satisfies $\ln[p e^{\Delta q / b_0} + (1 - p) e^{\Delta q / b_1}]$-DP unconditionally.
By Theorem 4.3, its exact pure-DP budget is
$\ln[(p b_0^{-1} + (1 - p) b_1^{-1}) /
  (p b_0^{-1} e^{-\Delta q / b_0} + (1 - p) b_1^{-1} e^{-\Delta q / b_1})]$
(`bernoulli_randLaplace_isPureDP`), which is bounded by
$\ln[p e^{\Delta q / b_0} + (1 - p) e^{\Delta q / b_1}]$ if and only if
$b_0^{-1}(e^{\Delta q (b_1^{-1} - b_0^{-1})} - 1) +
  b_1^{-1}(e^{\Delta q (b_0^{-1} - b_1^{-1})} - 1) \ge 0$
when $0 < p < 1$ (`bernoulli_randLaplace_isPureDP_log_mgf`, non-vacuous at $b_0 = 1$,
$b_1 = 1/2$, $p = 1/2$, $\Delta q = 2$ via `bernoulli_log_mgf_dp_nonvacuous`), and fails at
$b_0 = 1$, $b_1 = 10/11$, $p = 1/2$, $\Delta q = 1/2$ (`bernoulli_log_mgf_dp_counterexample`).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace Papers.arxiv_2209_01468

/-! ### Degenerate (Dirac) inverse-scale distribution (Theorem 4.7) -/

section DegenerateDistribution

/-- Degenerate inverse-scale distribution $\delta_{b_0^{-1}}$ concentrating unit mass at
$1 / b_0$. -/
@[expose] noncomputable def degenerateInvScaleMeasure (b₀ : ℝ) : Measure ℝ :=
  Measure.dirac b₀⁻¹

/-- Unfolding formula for `degenerateInvScaleMeasure`. -/
lemma degenerateInvScaleMeasure_def (b₀ : ℝ) :
    degenerateInvScaleMeasure b₀ = Measure.dirac b₀⁻¹ := rfl

/-- Pointwise evaluation of `degenerateInvScaleMeasure`. -/
@[simp, grind =]
lemma degenerateInvScaleMeasure_apply (b₀ : ℝ) :
    degenerateInvScaleMeasure b₀ = Measure.dirac b₀⁻¹ := rfl

/-- `degenerateInvScaleMeasure b₀` is a probability measure. -/
scoped instance isProbabilityMeasure_degenerateInvScaleMeasure (b₀ : ℝ) :
    IsProbabilityMeasure (degenerateInvScaleMeasure b₀) := by
  rw [degenerateInvScaleMeasure_def]
  infer_instance

/-- For $b_0 > 0$, `degenerateInvScaleMeasure b₀` is supported on $(0, \infty)$. -/
lemma ae_pos_degenerateInvScaleMeasure {b₀ : ℝ} (hb₀ : 0 < b₀) :
    ∀ᵐ u ∂degenerateInvScaleMeasure b₀, 0 < u := by
  rw [degenerateInvScaleMeasure_def, ae_dirac_iff measurableSet_Ioi]
  exact inv_pos.mpr hb₀

/-- Moment-generating function of `degenerateInvScaleMeasure b₀`:
$M_{\delta_{1/b_0}}(t) = e^{t / b_0}$. -/
theorem mgf_degenerateInvScaleMeasure (b₀ t : ℝ) :
    mgf id (degenerateInvScaleMeasure b₀) t = Real.exp (t / b₀) := by
  rw [degenerateInvScaleMeasure_def, mgf, integral_dirac, id_eq, div_eq_mul_inv]

/-- Derivative of the MGF of `degenerateInvScaleMeasure b₀`:
$M'_{\delta_{1/b_0}}(t) = b_0^{-1} e^{t / b_0}$. -/
theorem deriv_mgf_degenerateInvScaleMeasure (b₀ t : ℝ) :
    deriv (mgf id (degenerateInvScaleMeasure b₀)) t = b₀⁻¹ * Real.exp (t / b₀) := by
  have hfn : mgf id (degenerateInvScaleMeasure b₀) = fun s : ℝ ↦ Real.exp (b₀⁻¹ * s) := by
    ext s
    rw [mgf_degenerateInvScaleMeasure, div_eq_mul_inv, mul_comm]
  rw [hfn]
  have h1 : HasDerivAt (fun s : ℝ ↦ b₀⁻¹ * s) b₀⁻¹ t := by
    simpa using (hasDerivAt_id t).const_mul b₀⁻¹
  have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (b₀⁻¹ * s)) (Real.exp (b₀⁻¹ * t) * b₀⁻¹) t :=
    (Real.hasDerivAt_exp (b₀⁻¹ * t)).comp t h1
  rw [hd.deriv, mul_comm, div_eq_mul_inv, mul_comm t b₀⁻¹]

/-- Pure-DP privacy parameter for the degenerate inverse-scale distribution ($b_0 > 0$):
$\varepsilon(\delta_{1/b_0}, \Delta q) = \Delta q / b_0$. -/
theorem randLaplacePrivacyParam_degenerate {b₀ Δq : ℝ} (hb₀ : 0 < b₀) :
    randLaplacePrivacyParam (degenerateInvScaleMeasure b₀) Δq = Δq / b₀ := by
  rw [degenerateInvScaleMeasure_def, randLaplacePrivacyParam_dirac (inv_pos.mpr hb₀) Δq,
    mul_comm, div_eq_mul_inv]

/-- Under $\nu = \delta_{1/b_0}$, the Randomized DP Laplace mechanism coincides with the classical
Laplace mechanism $\mathrm{Lap}(q(d), b_0)$. -/
theorem randLaplaceMechanism_degenerate_eq {D : Type*} (q : D → ℝ) (b₀ : ℝ) (d : D) :
    randLaplaceMechanism q (degenerateInvScaleMeasure b₀) d =
      TauCeti.Probability.laplaceMeasure (q d) b₀ := by
  rw [randLaplaceMechanism_def, degenerateInvScaleMeasure_def,
    Measure.dirac_bind (measurable_laplaceMeasure_inv (q d)), inv_inv]

/-- **Theorem 4.7** (`degenerateDP`): for $b_0 > 0$ and query $q$ with sensitivity at most
$\Delta q \ge 0$, the Randomized DP Laplace mechanism with degenerate inverse-scale distribution
$\delta_{1/b_0}$ is $(\Delta q / b_0)$-differentially private. -/
theorem degenerate_randLaplace_isPureDP {D : Type*} {Adj : D → D → Prop} {q : D → ℝ}
    {b₀ Δq : ℝ} (hb₀ : 0 < b₀) (hΔq : 0 ≤ Δq)
    (hq : ∀ ⦃d d' : D⦄, Adj d d' → |q d - q d'| ≤ Δq) :
    IsMechanismPureDP Adj (randLaplaceMechanism q (degenerateInvScaleMeasure b₀)) (Δq / b₀) := by
  have hint_univ : integrableExpSet id (degenerateInvScaleMeasure b₀) = Set.univ := by
    ext t
    simp [integrableExpSet, integrable_dirac]
  rw [← randLaplacePrivacyParam_degenerate hb₀]
  exact randLaplaceMechanism_isPureDP (ae_pos_degenerateInvScaleMeasure hb₀) hΔq
    (by rw [hint_univ]; simp) hq

/-- Equality in the necessary condition for $\nu = \delta_{1/b_0}$ ($b_0 > 0$):
$\mathbb{E}[u] / M'_{\delta_{1/b_0}}(-\Delta q) = M_{\delta_{1/b_0}}(\Delta q)$, confirming that
degenerate distributions do not strictly satisfy Theorem 4.6's improvement condition. -/
theorem degenerate_necessary_condition_eq {b₀ : ℝ} (hb₀ : 0 < b₀) (Δq : ℝ) :
    (∫ u, u ∂degenerateInvScaleMeasure b₀) /
      deriv (mgf id (degenerateInvScaleMeasure b₀)) (-Δq) =
        mgf id (degenerateInvScaleMeasure b₀) Δq := by
  rw [degenerateInvScaleMeasure_def, integral_dirac,
    ← degenerateInvScaleMeasure_def, deriv_mgf_degenerateInvScaleMeasure,
    mgf_degenerateInvScaleMeasure, div_mul_eq_div_div, div_self (inv_ne_zero hb₀.ne'),
    one_div, ← Real.exp_neg, neg_div, neg_neg]

/-- Usefulness of the degenerate Randomized DP Laplace mechanism ($b_0 > 0$, $\gamma \ge 0$):
$\mathcal{M}_q(\cdot, \delta_{1/b_0})$ is $(\gamma, e^{-\gamma / b_0})$-useful. -/
theorem degenerate_usefulness_eq_baseline {D : Type*} (q : D → ℝ) {b₀ γ : ℝ}
    (hb₀ : 0 < b₀) (hγ : 0 ≤ γ) :
    IsUseful q (randLaplaceMechanism q (degenerateInvScaleMeasure b₀)) γ (Real.exp (-γ / b₀)) := by
  have h := randLaplaceMechanism_isUseful q (ae_pos_degenerateInvScaleMeasure hb₀) hγ
  rwa [mgf_degenerateInvScaleMeasure] at h

end DegenerateDistribution

/-! ### Bernoulli two-point inverse-scale distribution (Theorem 4.8) -/

section BernoulliDistribution

/-- Bernoulli inverse-scale distribution $p\,\delta_{b_0^{-1}} + (1 - p)\,\delta_{b_1^{-1}}$
assigning probability $p$ to $1 / b_0$ and probability $1 - p$ to $1 / b_1$. -/
@[expose] noncomputable def bernoulliInvScaleMeasure (b₀ b₁ p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac b₀⁻¹ + ENNReal.ofReal (1 - p) • Measure.dirac b₁⁻¹

/-- Unfolding formula for `bernoulliInvScaleMeasure`. -/
lemma bernoulliInvScaleMeasure_def (b₀ b₁ p : ℝ) :
    bernoulliInvScaleMeasure b₀ b₁ p =
      ENNReal.ofReal p • Measure.dirac b₀⁻¹ + ENNReal.ofReal (1 - p) • Measure.dirac b₁⁻¹ := rfl

/-- Pointwise evaluation of `bernoulliInvScaleMeasure`. -/
@[simp, grind =]
lemma bernoulliInvScaleMeasure_apply (b₀ b₁ p : ℝ) :
    bernoulliInvScaleMeasure b₀ b₁ p =
      ENNReal.ofReal p • Measure.dirac b₀⁻¹ + ENNReal.ofReal (1 - p) • Measure.dirac b₁⁻¹ := rfl

/-- For $0 \le p \le 1$, `bernoulliInvScaleMeasure b₀ b₁ p` is a probability measure. -/
lemma isProbabilityMeasure_bernoulliInvScaleMeasure {b₀ b₁ p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliInvScaleMeasure b₀ b₁ p) := by
  refine ⟨?_⟩
  rw [bernoulliInvScaleMeasure_def, add_apply, smul_apply, smul_apply,
    measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]

/-- For $b_0, b_1 > 0$, `bernoulliInvScaleMeasure b₀ b₁ p` is supported on $(0, \infty)$. -/
lemma ae_pos_bernoulliInvScaleMeasure {b₀ b₁ p : ℝ} (hb₀ : 0 < b₀) (hb₁ : 0 < b₁) :
    ∀ᵐ u ∂bernoulliInvScaleMeasure b₀ b₁ p, 0 < u := by
  rw [bernoulliInvScaleMeasure_def, ae_add_measure_iff]
  refine ⟨?_, ?_⟩
  · rw [ae_iff, smul_apply, smul_eq_mul, mul_eq_zero]
    right
    rw [← ae_iff, ae_dirac_iff measurableSet_Ioi]
    exact inv_pos.mpr hb₀
  · rw [ae_iff, smul_apply, smul_eq_mul, mul_eq_zero]
    right
    rw [← ae_iff, ae_dirac_iff measurableSet_Ioi]
    exact inv_pos.mpr hb₁

/-- Every real $t$ belongs to `integrableExpSet id (bernoulliInvScaleMeasure b₀ b₁ p)`. -/
lemma integrableExpSet_bernoulliInvScaleMeasure (b₀ b₁ p : ℝ) :
    integrableExpSet id (bernoulliInvScaleMeasure b₀ b₁ p) = Set.univ := by
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true,
    bernoulliInvScaleMeasure_def]
  exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

private lemma integral_bernoulliInvScaleMeasure {b₀ b₁ p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : ℝ → ℝ) :
    ∫ u, f u ∂bernoulliInvScaleMeasure b₀ b₁ p = p * f b₀⁻¹ + (1 - p) * f b₁⁻¹ := by
  rw [bernoulliInvScaleMeasure_def,
    integral_add_measure
      ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1),
    smul_eq_mul, smul_eq_mul]

/-- Mean inverse scale under `bernoulliInvScaleMeasure b₀ b₁ p` for $0 \le p \le 1$:
$\mathbb{E}[u] = p b_0^{-1} + (1 - p) b_1^{-1}$. -/
lemma integral_id_bernoulliInvScaleMeasure {b₀ b₁ p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ u, u ∂bernoulliInvScaleMeasure b₀ b₁ p = p * b₀⁻¹ + (1 - p) * b₁⁻¹ :=
  integral_bernoulliInvScaleMeasure hp0 hp1 id

/-- Moment-generating function of `bernoulliInvScaleMeasure b₀ b₁ p` for $0 \le p \le 1$:
$M_\nu(t) = p e^{t / b_0} + (1 - p) e^{t / b_1}$. -/
theorem mgf_bernoulliInvScaleMeasure {b₀ b₁ p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    mgf id (bernoulliInvScaleMeasure b₀ b₁ p) t =
      p * Real.exp (t / b₀) + (1 - p) * Real.exp (t / b₁) := by
  rw [mgf, integral_bernoulliInvScaleMeasure hp0 hp1 (fun u ↦ Real.exp (t * id u))]
  simp only [id_eq, div_eq_mul_inv]

/-- Derivative of the MGF of `bernoulliInvScaleMeasure b₀ b₁ p` for $0 \le p \le 1$:
$M'_\nu(t) = p b_0^{-1} e^{t / b_0} + (1 - p) b_1^{-1} e^{t / b_1}$. -/
theorem deriv_mgf_bernoulliInvScaleMeasure {b₀ b₁ p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    deriv (mgf id (bernoulliInvScaleMeasure b₀ b₁ p)) t =
      p * b₀⁻¹ * Real.exp (t / b₀) + (1 - p) * b₁⁻¹ * Real.exp (t / b₁) := by
  have hfn : mgf id (bernoulliInvScaleMeasure b₀ b₁ p) =
      (fun s : ℝ ↦ p * Real.exp (b₀⁻¹ * s)) + fun s : ℝ ↦ (1 - p) * Real.exp (b₁⁻¹ * s) := by
    ext s
    rw [Pi.add_apply, mgf_bernoulliInvScaleMeasure hp0 hp1 s, div_eq_mul_inv, div_eq_mul_inv,
      mul_comm s b₀⁻¹, mul_comm s b₁⁻¹]
  rw [hfn]
  have hd0 : HasDerivAt (fun s : ℝ ↦ p * Real.exp (b₀⁻¹ * s))
      (p * (Real.exp (b₀⁻¹ * t) * b₀⁻¹)) t :=
    ((Real.hasDerivAt_exp (b₀⁻¹ * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul b₀⁻¹)).const_mul p
  have hd1 : HasDerivAt (fun s : ℝ ↦ (1 - p) * Real.exp (b₁⁻¹ * s))
      ((1 - p) * (Real.exp (b₁⁻¹ * t) * b₁⁻¹)) t :=
    ((Real.hasDerivAt_exp (b₁⁻¹ * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul b₁⁻¹)).const_mul (1 - p)
  rw [(hd0.add hd1).deriv, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- Exact pure-DP privacy parameter for the Bernoulli inverse-scale distribution:
$\varepsilon(\nu, \Delta q) =
\ln\bigl((p b_0^{-1} + (1 - p) b_1^{-1}) /
(p b_0^{-1} e^{-\Delta q / b_0} + (1 - p) b_1^{-1} e^{-\Delta q / b_1})\bigr)$. -/
theorem randLaplacePrivacyParam_bernoulli {b₀ b₁ p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Δq : ℝ) :
    randLaplacePrivacyParam (bernoulliInvScaleMeasure b₀ b₁ p) Δq =
      Real.log ((p * b₀⁻¹ + (1 - p) * b₁⁻¹) /
        (p * b₀⁻¹ * Real.exp (-Δq / b₀) + (1 - p) * b₁⁻¹ * Real.exp (-Δq / b₁))) := by
  rw [randLaplacePrivacyParam_def, integral_id_bernoulliInvScaleMeasure hp0 hp1,
    deriv_mgf_bernoulliInvScaleMeasure hp0 hp1 (-Δq)]

/-- Exact pure differential privacy of the Bernoulli Randomized DP Laplace mechanism for all
$b_0, b_1 > 0$ and $0 \le p \le 1$. -/
theorem bernoulli_randLaplace_isPureDP {D : Type*} {Adj : D → D → Prop} {q : D → ℝ}
    {b₀ b₁ p Δq : ℝ} (hb₀ : 0 < b₀) (hb₁ : 0 < b₁) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hΔq : 0 ≤ Δq) (hq : ∀ ⦃d d' : D⦄, Adj d d' → |q d - q d'| ≤ Δq) :
    IsMechanismPureDP Adj (randLaplaceMechanism q (bernoulliInvScaleMeasure b₀ b₁ p))
      (randLaplacePrivacyParam (bernoulliInvScaleMeasure b₀ b₁ p) Δq) := by
  have _ : IsProbabilityMeasure (bernoulliInvScaleMeasure b₀ b₁ p) :=
    isProbabilityMeasure_bernoulliInvScaleMeasure hp0 hp1
  have hint := integrableExpSet_bernoulliInvScaleMeasure b₀ b₁ p
  exact randLaplaceMechanism_isPureDP (ae_pos_bernoulliInvScaleMeasure hb₀ hb₁) hΔq
    (by rw [hint]; simp) hq

private lemma bernoulli_num_den_pos {b₀ b₁ p Δq : ℝ}
    (hb₀ : 0 < b₀) (hb₁ : 0 < b₁) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < p * b₀⁻¹ + (1 - p) * b₁⁻¹ ∧
      0 < p * b₀⁻¹ * Real.exp (-Δq / b₀) + (1 - p) * b₁⁻¹ * Real.exp (-Δq / b₁) := by
  have hu₀ : 0 < b₀⁻¹ := inv_pos.mpr hb₀
  have hu₁ : 0 < b₁⁻¹ := inv_pos.mpr hb₁
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · constructor <;> (norm_num; positivity)
  · exact ⟨by linarith [mul_pos hp_pos hu₀, mul_nonneg (sub_nonneg.mpr hp1) hu₁.le],
      by linarith [mul_pos (mul_pos hp_pos hu₀) (Real.exp_pos (-Δq / b₀)),
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hp1) hu₁.le) (Real.exp_nonneg (-Δq / b₁))]⟩

/-- Unconditional worst-case pure differential privacy bound $\max(\Delta q / b_0, \Delta q / b_1)$
for the Bernoulli Randomized DP Laplace mechanism. -/
theorem bernoulli_randLaplace_isPureDP_max {D : Type*} {Adj : D → D → Prop} {q : D → ℝ}
    {b₀ b₁ p Δq : ℝ} (hb₀ : 0 < b₀) (hb₁ : 0 < b₁) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hΔq : 0 ≤ Δq) (hq : ∀ ⦃d d' : D⦄, Adj d d' → |q d - q d'| ≤ Δq) :
    IsMechanismPureDP Adj (randLaplaceMechanism q (bernoulliInvScaleMeasure b₀ b₁ p))
      (max (Δq / b₀) (Δq / b₁)) := by
  refine (bernoulli_randLaplace_isPureDP hb₀ hb₁ hp0 hp1 hΔq hq).mono ?_
  rw [randLaplacePrivacyParam_bernoulli hp0 hp1 Δq]
  set ε_max : ℝ := max (Δq / b₀) (Δq / b₁)
  obtain ⟨hnum_pos, hden_pos⟩ := bernoulli_num_den_pos (Δq := Δq) hb₀ hb₁ hp0 hp1
  rw [Real.log_le_iff_le_exp (div_pos hnum_pos hden_pos), div_le_iff₀ hden_pos]
  have he0 : 1 ≤ Real.exp ε_max * Real.exp (-Δq / b₀) := by
    rw [← Real.exp_add, Real.one_le_exp_iff]
    linarith [le_max_left (Δq / b₀) (Δq / b₁), show -Δq / b₀ = -(Δq / b₀) by ring]
  have he1 : 1 ≤ Real.exp ε_max * Real.exp (-Δq / b₁) := by
    rw [← Real.exp_add, Real.one_le_exp_iff]
    linarith [le_max_right (Δq / b₀) (Δq / b₁), show -Δq / b₁ = -(Δq / b₁) by ring]
  have ht0 : p * b₀⁻¹ ≤ Real.exp ε_max * (p * b₀⁻¹ * Real.exp (-Δq / b₀)) := by
    nlinarith [mul_nonneg hp0 (inv_nonneg.mpr hb₀.le)]
  have ht1 : (1 - p) * b₁⁻¹ ≤ Real.exp ε_max * ((1 - p) * b₁⁻¹ * Real.exp (-Δq / b₁)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp1) (inv_nonneg.mpr hb₁.le)]
  linarith

/-- Exact algebraic identity comparing the denominator of the Bernoulli privacy ratio with the
mean exponentiated privacy parameter $M_\nu(\Delta q)$. -/
theorem bernoulli_privacyRatio_sub_mgf_eq (b₀ b₁ p Δq : ℝ) :
    (p * b₀⁻¹ * Real.exp (-Δq / b₀) + (1 - p) * b₁⁻¹ * Real.exp (-Δq / b₁)) *
      (p * Real.exp (Δq / b₀) + (1 - p) * Real.exp (Δq / b₁)) -
      (p * b₀⁻¹ + (1 - p) * b₁⁻¹) =
      p * (1 - p) * (b₀⁻¹ * (Real.exp (Δq * (b₁⁻¹ - b₀⁻¹)) - 1) +
        b₁⁻¹ * (Real.exp (Δq * (b₀⁻¹ - b₁⁻¹)) - 1)) := by
  have h00 : Real.exp (-Δq / b₀) * Real.exp (Δq / b₀) = 1 := by
    rw [← Real.exp_add, show -Δq / b₀ + Δq / b₀ = 0 by ring, Real.exp_zero]
  have h11 : Real.exp (-Δq / b₁) * Real.exp (Δq / b₁) = 1 := by
    rw [← Real.exp_add, show -Δq / b₁ + Δq / b₁ = 0 by ring, Real.exp_zero]
  have h01 : Real.exp (-Δq / b₀) * Real.exp (Δq / b₁) = Real.exp (Δq * (b₁⁻¹ - b₀⁻¹)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h10 : Real.exp (-Δq / b₁) * Real.exp (Δq / b₀) = Real.exp (Δq * (b₀⁻¹ - b₁⁻¹)) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination p ^ 2 * b₀⁻¹ * h00 + (1 - p) ^ 2 * b₁⁻¹ * h11 +
    p * (1 - p) * b₀⁻¹ * h01 + p * (1 - p) * b₁⁻¹ * h10

/-- Upper bound
$\varepsilon(\nu, \Delta q) \le \ln(p e^{\Delta q / b_0} + (1 - p) e^{\Delta q / b_1})$
for the Bernoulli inverse-scale distribution whenever the cross-term
$b_0^{-1}(e^{\Delta q (b_1^{-1} - b_0^{-1})} - 1) +
b_1^{-1}(e^{\Delta q (b_0^{-1} - b_1^{-1})} - 1)$
is nonnegative. -/
theorem randLaplacePrivacyParam_bernoulli_le_log_mgf {b₀ b₁ p Δq : ℝ}
    (hb₀ : 0 < b₀) (hb₁ : 0 < b₁) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hcross : 0 ≤ b₀⁻¹ * (Real.exp (Δq * (b₁⁻¹ - b₀⁻¹)) - 1) +
      b₁⁻¹ * (Real.exp (Δq * (b₀⁻¹ - b₁⁻¹)) - 1)) :
    randLaplacePrivacyParam (bernoulliInvScaleMeasure b₀ b₁ p) Δq ≤
      Real.log (p * Real.exp (Δq / b₀) + (1 - p) * Real.exp (Δq / b₁)) := by
  rw [randLaplacePrivacyParam_bernoulli hp0 hp1 Δq]
  obtain ⟨hnum_pos, hden_pos⟩ := bernoulli_num_den_pos (Δq := Δq) hb₀ hb₁ hp0 hp1
  refine Real.log_le_log (div_pos hnum_pos hden_pos) ?_
  rw [div_le_iff₀ hden_pos]
  have hid := bernoulli_privacyRatio_sub_mgf_eq b₀ b₁ p Δq
  have hprod_nonneg : 0 ≤ p * (1 - p) *
      (b₀⁻¹ * (Real.exp (Δq * (b₁⁻¹ - b₀⁻¹)) - 1) +
        b₁⁻¹ * (Real.exp (Δq * (b₀⁻¹ - b₁⁻¹)) - 1)) :=
    mul_nonneg (mul_nonneg hp0 (sub_nonneg.mpr hp1)) hcross
  linarith

/-- **Theorem 4.8** (`bernoulidp`, regime where the algebraic cross-term is nonnegative):
the Bernoulli inverse-scale Randomized DP Laplace mechanism satisfies
$\ln[p e^{\Delta q / b_0} + (1 - p) e^{\Delta q / b_1}]$-differential privacy. -/
theorem bernoulli_randLaplace_isPureDP_log_mgf {D : Type*} {Adj : D → D → Prop} {q : D → ℝ}
    {b₀ b₁ p Δq : ℝ} (hb₀ : 0 < b₀) (hb₁ : 0 < b₁) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hΔq : 0 ≤ Δq) (hq : ∀ ⦃d d' : D⦄, Adj d d' → |q d - q d'| ≤ Δq)
    (hcross : 0 ≤ b₀⁻¹ * (Real.exp (Δq * (b₁⁻¹ - b₀⁻¹)) - 1) +
      b₁⁻¹ * (Real.exp (Δq * (b₀⁻¹ - b₁⁻¹)) - 1)) :
    IsMechanismPureDP Adj (randLaplaceMechanism q (bernoulliInvScaleMeasure b₀ b₁ p))
      (Real.log (p * Real.exp (Δq / b₀) + (1 - p) * Real.exp (Δq / b₁))) :=
  (bernoulli_randLaplace_isPureDP hb₀ hb₁ hp0 hp1 hΔq hq).mono
    (randLaplacePrivacyParam_bernoulli_le_log_mgf hb₀ hb₁ hp0 hp1 hcross)

/-- Counterexample to Theorem 4.8 without the cross-term hypothesis: for $b_0 = 1$,
$b_1 = 10 / 11$, $p = 1/2$, and $\Delta q = 1/2$, the Bernoulli Randomized DP Laplace mechanism
for a sensitivity-$1/2$ indicator query on $\mathrm{Fin}\,2 \to \mathrm{Bool}$ fails
$\ln\bigl(\frac{1}{2} e^{1/2} + \frac{1}{2} e^{11/20}\bigr)$-differential privacy. -/
theorem bernoulli_log_mgf_dp_counterexample :
    let b₀ : ℝ := 1
    let b₁ : ℝ := 10 / 11
    let p : ℝ := 1 / 2
    let Δq : ℝ := 1 / 2
    let q : (Fin 2 → Bool) → ℝ := fun d ↦ if d 0 then 0 else Δq
    (∀ ⦃d d' : Fin 2 → Bool⦄, AdjacentDatasets d d' → |q d - q d'| ≤ Δq) ∧
      ¬ IsMechanismPureDP AdjacentDatasets
          (randLaplaceMechanism q (bernoulliInvScaleMeasure b₀ b₁ p))
          (Real.log (p * Real.exp (Δq / b₀) + (1 - p) * Real.exp (Δq / b₁))) := by
  intro b₀ b₁ p Δq q
  refine ⟨fun d d' _ ↦ by dsimp [q, Δq]; cases d 0 <;> cases d' 0 <;> norm_num, ?_⟩
  set ν : Measure ℝ := bernoulliInvScaleMeasure b₀ b₁ p
  set ε_claim : ℝ := Real.log (p * Real.exp (Δq / b₀) + (1 - p) * Real.exp (Δq / b₁))
  have hb₀ : 0 < b₀ := by norm_num [b₀]
  have hb₁ : 0 < b₁ := by norm_num [b₁]
  have hp0 : 0 ≤ p := by norm_num [p]
  have hp1 : p ≤ 1 := by norm_num [p]
  have _ : IsProbabilityMeasure ν := isProbabilityMeasure_bernoulliInvScaleMeasure hp0 hp1
  have hpos : ∀ᵐ u ∂ν, 0 < u := ae_pos_bernoulliInvScaleMeasure hb₀ hb₁
  have hint_id : Integrable id ν := integrable_of_mem_interior_integrableExpSet
    (by rw [integrableExpSet_bernoulliInvScaleMeasure b₀ b₁ p, interior_univ]; trivial)
  have h_exp_lt : Real.exp (1 / 20 : ℝ) < 11 / 10 := by
    by_contra! hge
    have hpow := pow_le_pow_left₀ (by norm_num) hge 20
    rw [← Real.exp_nat_mul, show (20 : ℕ) * (1 / 20 : ℝ) = 1 by norm_num] at hpow
    have hbern : (3 : ℝ) ≤ (11 / 10 : ℝ) ^ 20 := by norm_num
    linarith [Real.exp_one_lt_d9]
  set M_rhs : ℝ := p * Real.exp (Δq / b₀) + (1 - p) * Real.exp (Δq / b₁)
  set num : ℝ := p * b₀⁻¹ + (1 - p) * b₁⁻¹
  set den : ℝ := p * b₀⁻¹ * Real.exp (-Δq / b₀) + (1 - p) * b₁⁻¹ * Real.exp (-Δq / b₁)
  have hden_pos : 0 < den := by dsimp [den, b₀, b₁, p, Δq]; positivity
  have h_ratio_gt : M_rhs < num / den := by
    rw [lt_div_iff₀ hden_pos]
    have hid := bernoulli_privacyRatio_sub_mgf_eq b₀ b₁ p Δq
    have hcross_neg :
        b₀⁻¹ * (Real.exp (Δq * (b₁⁻¹ - b₀⁻¹)) - 1) +
          b₁⁻¹ * (Real.exp (Δq * (b₀⁻¹ - b₁⁻¹)) - 1) < 0 := by
      rw [show Δq * (b₁⁻¹ - b₀⁻¹) = 1 / 20 by norm_num [b₀, b₁, Δq],
        show Δq * (b₀⁻¹ - b₁⁻¹) = -(1 / 20) by norm_num [b₀, b₁, Δq], Real.exp_neg,
        show b₀⁻¹ = 1 by norm_num [b₀], show b₁⁻¹ = 11 / 10 by norm_num [b₁]]
      set y : ℝ := Real.exp (1 / 20 : ℝ)
      have hy1 : 1 < y := Real.one_lt_exp_iff.mpr (by norm_num)
      have hy0 : 0 < y := zero_lt_one.trans hy1
      rw [← mul_lt_mul_iff_of_pos_right hy0]
      have hfac : (1 * (y - 1) + (11 / 10) * (y⁻¹ - 1)) * y = (y - 1) * (y - 11 / 10) := by
        field_simp [hy0.ne']; ring
      rw [hfac, zero_mul]
      exact mul_neg_of_pos_of_neg (sub_pos.mpr hy1) (sub_neg.mpr h_exp_lt)
    have hprod_neg : p * (1 - p) *
        (b₀⁻¹ * (Real.exp (Δq * (b₁⁻¹ - b₀⁻¹)) - 1) +
          b₁⁻¹ * (Real.exp (Δq * (b₀⁻¹ - b₁⁻¹)) - 1)) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num [p]) hcross_neg
    rw [mul_comm M_rhs den]
    change den * M_rhs < num
    dsimp only [den, M_rhs, num] at *
    linarith
  intro hdp
  let d₀ : Fin 2 → Bool := fun _ ↦ true
  let d₁ : Fin 2 → Bool := Function.update d₀ 0 false
  have _ : IsProbabilityMeasure (randLaplaceMechanism q ν d₀) :=
    isProbabilityMeasure_randLaplaceMechanism q hpos d₀
  have _ : IsProbabilityMeasure (randLaplaceMechanism q ν d₁) :=
    isProbabilityMeasure_randLaplaceMechanism q hpos d₁
  have h_indist := hdp (adjacentDatasets_update d₀ 0 false)
  rw [isApproxIndistinguishable_iff_forall] at h_indist
  set C : ℝ := num / den
  have hM_pos : 0 < M_rhs := by dsimp [M_rhs, b₀, b₁, p, Δq]; positivity
  have hC_pos : 0 < C := lt_trans hM_pos h_ratio_gt
  set r : ℝ := min (1 / 4 : ℝ) (Real.log (C / M_rhs) / 8)
  have hr_pos : 0 < r := lt_min (by norm_num)
    (div_pos (Real.log_pos ((one_lt_div hM_pos).mpr h_ratio_gt)) (by norm_num))
  have hr_log : r ≤ Real.log (C / M_rhs) / 8 := min_le_right _ _
  have hE := h_indist (Set.Ioo (-r) r) measurableSet_Ioo
  rw [approxIndistinguishableReal_iff, add_zero, add_zero,
    show Real.exp ε_claim = M_rhs from Real.exp_log hM_pos] at hE
  have hdens_val : ∀ w : ℝ, randLaplaceDensity ν w =
      (1 / 2 : ℝ) * (p * b₀⁻¹ * Real.exp (-b₀⁻¹ * |w|) +
        (1 - p) * b₁⁻¹ * Real.exp (-b₁⁻¹ * |w|)) := fun w ↦ by
    rw [randLaplaceDensity_def, show ν = bernoulliInvScaleMeasure b₀ b₁ p from rfl,
      integral_bernoulliInvScaleMeasure hp0 hp1]; ring
  have hdens_int : ∀ d : Fin 2 → Bool,
      IntegrableOn (fun x ↦ randLaplaceDensity ν (x - q d)) (Set.Ioo (-r) r) := fun d ↦ by
    have hcont : Continuous (fun x ↦ randLaplaceDensity ν (x - q d)) := by
      simp_rw [hdens_val]; fun_prop
    exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hmeas_real : ∀ d : Fin 2 → Bool,
      (randLaplaceMechanism q ν d).real (Set.Ioo (-r) r) =
        ∫ x in Set.Ioo (-r) r, randLaplaceDensity ν (x - q d) := fun d ↦ by
    rw [measureReal_def, randLaplaceMechanism_eq_withDensity q hpos hint_id d,
      withDensity_apply _ measurableSet_Ioo,
      ← ofReal_integral_eq_lintegral_ofReal (hdens_int d)
        (Filter.Eventually.of_forall fun x ↦
          randLaplaceDensity_nonneg (hpos.mono fun _ hu ↦ hu.le) _),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun x _ ↦
        randLaplaceDensity_nonneg (hpos.mono fun _ hu ↦ hu.le) _)]
  have hint_const : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo (-r) r) :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have h_lb0 :
      Real.exp (-2 * r) * ((1 / 2 : ℝ) * num) * volume.real (Set.Ioo (-r) r) ≤
        (randLaplaceMechanism q ν d₀).real (Set.Ioo (-r) r) := by
    rw [hmeas_real d₀]
    have h1 := setIntegral_mono_on
      (hint_const.const_mul (Real.exp (-2 * r) * ((1 / 2 : ℝ) * num)))
      (hdens_int d₀) measurableSet_Ioo fun x hx ↦ by
        rw [show q d₀ = 0 by simp [q, d₀], sub_zero, hdens_val]
        have hx_abs : |x| ≤ r := abs_le.mpr ⟨(Set.mem_Ioo.mp hx).1.le, (Set.mem_Ioo.mp hx).2.le⟩
        have he0 : Real.exp (-2 * r) ≤ Real.exp (-1 * |x|) :=
          Real.exp_le_exp.mpr (by linarith [abs_nonneg x])
        have he1 : Real.exp (-2 * r) ≤ Real.exp (-(11 / 10) * |x|) :=
          Real.exp_le_exp.mpr (by linarith [abs_nonneg x])
        norm_num [b₀, b₁, p]; ring_nf at he0 he1 ⊢; nlinarith
    rw [setIntegral_const, smul_eq_mul, mul_one, mul_comm] at h1; exact h1
  have h_ub1 :
      (randLaplaceMechanism q ν d₁).real (Set.Ioo (-r) r) ≤
        Real.exp (2 * r) * ((1 / 2 : ℝ) * den) * volume.real (Set.Ioo (-r) r) := by
    rw [hmeas_real d₁]
    have h1 := setIntegral_mono_on (hdens_int d₁)
      (hint_const.const_mul (Real.exp (2 * r) * ((1 / 2 : ℝ) * den)))
      measurableSet_Ioo fun x hx ↦ by
        rw [show q d₁ = Δq by simp [q, d₁], hdens_val]
        have hx_abs : |x| ≤ r := abs_le.mpr ⟨(Set.mem_Ioo.mp hx).1.le, (Set.mem_Ioo.mp hx).2.le⟩
        have hsub_ge : 1 / 2 - r ≤ |x - 1 / 2| := by
          have htri : |(1 / 2 : ℝ)| ≤ |1 / 2 - x| + |x| := by simpa using abs_add_le (1 / 2 - x) x
          rw [abs_sub_comm] at htri; linarith [show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
        have he0 : Real.exp (-1 * |x - 1 / 2|) ≤ Real.exp (2 * r) * Real.exp (-(1 / 2)) := by
          rw [← Real.exp_add, Real.exp_le_exp]; linarith
        have he1 :
            Real.exp (-(11 / 10) * |x - 1 / 2|) ≤ Real.exp (2 * r) * Real.exp (-(11 / 20)) := by
          rw [← Real.exp_add, Real.exp_le_exp]; linarith
        dsimp only [den]; norm_num [b₀, b₁, p, Δq]; ring_nf at he0 he1 ⊢; nlinarith
    rw [setIntegral_const, smul_eq_mul, mul_one, mul_comm] at h1; exact h1
  have hexp4r : Real.exp (4 * r) < C / M_rhs := by
    rw [← Real.exp_log (div_pos hC_pos hM_pos)]
    exact Real.exp_lt_exp.mpr (by linarith [Real.log_pos ((one_lt_div hM_pos).mpr h_ratio_gt)])
  have hC_mul : M_rhs * Real.exp (4 * r) * den < num := by
    have hM_exp : M_rhs * Real.exp (4 * r) < C := by
      rw [mul_comm]; exact (lt_div_iff₀ hM_pos).mp hexp4r
    have hC_eq : C * den = num := div_mul_cancel₀ num hden_pos.ne'
    nlinarith
  have h_chain := h_lb0.trans (hE.1.trans (mul_le_mul_of_nonneg_left h_ub1 hM_pos.le))
  have hvol_pos : 0 < volume.real (Set.Ioo (-r) r) := by
    rw [Real.volume_real_Ioo, max_eq_left (by linarith)]; linarith
  have h_scaled := mul_le_mul_of_nonneg_left h_chain (Real.exp_pos (2 * r)).le
  have hexp_cancel : Real.exp (2 * r) * Real.exp (-2 * r) = 1 := by
    rw [← Real.exp_add, show 2 * r + -2 * r = 0 by ring, Real.exp_zero]
  have hexp_double : Real.exp (2 * r) * Real.exp (2 * r) = Real.exp (4 * r) := by
    rw [← Real.exp_add]; congr 1; ring
  have h_lhs_eq : Real.exp (2 * r) *
      (Real.exp (-2 * r) * ((1 / 2 : ℝ) * num) * volume.real (Set.Ioo (-r) r)) =
      (1 / 2 : ℝ) * volume.real (Set.Ioo (-r) r) * num := by
    linear_combination (1 / 2 : ℝ) * volume.real (Set.Ioo (-r) r) * num * hexp_cancel
  have h_rhs_eq : Real.exp (2 * r) *
      (M_rhs * (Real.exp (2 * r) * ((1 / 2 : ℝ) * den) * volume.real (Set.Ioo (-r) r))) =
      (1 / 2 : ℝ) * volume.real (Set.Ioo (-r) r) * (M_rhs * Real.exp (4 * r) * den) := by
    linear_combination (1 / 2 : ℝ) * volume.real (Set.Ioo (-r) r) * M_rhs * den * hexp_double
  rw [h_lhs_eq, h_rhs_eq] at h_scaled
  linarith [mul_lt_mul_of_pos_left hC_mul
    (by positivity : 0 < (1 / 2 : ℝ) * volume.real (Set.Ioo (-r) r))]

/-- Non-vacuity witness for `bernoulli_randLaplace_isPureDP_log_mgf` in the non-degenerate
regime ($b_0 = 1$, $b_1 = 1/2$, $p = 1/2$, $\Delta q = 2$): the cross-term condition holds
strictly, so the log-MGF DP bound applies on `Fin 2 → Bool`. -/
theorem bernoulli_log_mgf_dp_nonvacuous :
    let b₀ : ℝ := 1
    let b₁ : ℝ := 1 / 2
    let p : ℝ := 1 / 2
    let Δq : ℝ := 2
    let q : (Fin 2 → Bool) → ℝ := fun d ↦ if d 0 then 0 else Δq
    (0 < b₀⁻¹ * (Real.exp (Δq * (b₁⁻¹ - b₀⁻¹)) - 1) +
      b₁⁻¹ * (Real.exp (Δq * (b₀⁻¹ - b₁⁻¹)) - 1)) ∧
      IsMechanismPureDP AdjacentDatasets
        (randLaplaceMechanism q (bernoulliInvScaleMeasure b₀ b₁ p))
        (Real.log (p * Real.exp (Δq / b₀) + (1 - p) * Real.exp (Δq / b₁))) := by
  intro b₀ b₁ p Δq q
  have hexp2 : (7 : ℝ) < Real.exp 2 := by
    have hpow : (2.7 : ℝ) ^ (2 : ℕ) < (Real.exp 1) ^ (2 : ℕ) :=
      pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    linarith
  have hexp_neg2 : 0 < Real.exp (-2 : ℝ) := Real.exp_pos _
  have hcross : 0 < b₀⁻¹ * (Real.exp (Δq * (b₁⁻¹ - b₀⁻¹)) - 1) +
      b₁⁻¹ * (Real.exp (Δq * (b₀⁻¹ - b₁⁻¹)) - 1) := by
    rw [show Δq * (b₁⁻¹ - b₀⁻¹) = 2 by norm_num [b₀, b₁, Δq],
      show Δq * (b₀⁻¹ - b₁⁻¹) = -2 by norm_num [b₀, b₁, Δq],
      show b₀⁻¹ = 1 by norm_num [b₀], show b₁⁻¹ = 2 by norm_num [b₁]]
    linarith
  refine ⟨hcross, bernoulli_randLaplace_isPureDP_log_mgf (by norm_num [b₀]) (by norm_num [b₁])
    (by norm_num [p]) (by norm_num [p]) (by norm_num [Δq]) ?_ hcross.le⟩
  intro d d' _
  dsimp [q, Δq]
  cases d 0 <;> cases d' 0 <;> norm_num

end BernoulliDistribution

end Papers.arxiv_2209_01468
