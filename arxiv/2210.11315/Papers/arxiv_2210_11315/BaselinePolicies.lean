module

/- Source paper attribution (adapted work):
   Title: The Kind of Silence: Managing a Reputation for Voluntary Disclosure in Financial Markets
   Creators: Miles B. Gietzmann, Adam J. Ostaszewski
   Source: arXiv:2210.11315 (v2, 2023-02-23), https://arxiv.org/abs/2210.11315
   Copyright: Copyright © 2022–2023 Miles B. Gietzmann, Adam J. Ostaszewski
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work. -/

public import Papers.arxiv_2210_11315.ControlModel

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Baseline Policies and Preliminary Co-State Analysis

This module formalizes the preliminary co-state ODE characterizations, final switching conditions,
and always-candid baseline optimality results from Sections 2 and 5 of the paper:

- **Proposition 2** (`lines 1033–1057`): explicit co-state formulas, pointwise ODEs, strict
  monotonicity, $\lambda$-sensitivity $\partial \mu_t / \partial \lambda > 0$, and the
  non-constant-or-zero dichotomy on intervals where $\pi = 1$ or $\pi = 0$.
- **Corollary 1** (`lines 1095–1111`): terminal co-state formulas on the final two constancy
  intervals for $\pi = 0 \to 1$ and $\pi = 1 \to 0$.
- **Corollary 2** and **Qualitative Corollary** (`lines 470–473, 1112–1139`): explicit switching
  curve for $\pi \equiv 0$, switching-curve domination $\gamma_t^* > 1$, global optimality of
  always-candid disclosure $(\pi \equiv 0)$ for `(obj-1)` and `(obj-2)`, and the small-$\lambda$
  threshold theorem.

## Main declarations

- `Papers.arxiv_2210_11315.proposition2_sparing_eq`, `proposition2_sparing_hasDerivAt`,
  `proposition2_sparing_strictAntiOn`, `proposition2_sparing_dichotomy`,
  `proposition2_sparing_hasDerivAt_lam`, `proposition2_sparing_deriv_lam_pos`.
- `Papers.arxiv_2210_11315.proposition2_candid_eq`, `proposition2_candid_const_eq`,
  `proposition2_candid_hasDerivAt`, `proposition2_candid_strictMonoOn`,
  `proposition2_sparing_nonconstant_or_zero`, `proposition2_candid_nonconstant_or_zero`.
- `Papers.arxiv_2210_11315.corollary1_final_candid_to_sparing`,
  `corollary1_final_sparing_to_candid`, `costate_const_zero`, `switchingCurve_const_zero`,
  `one_lt_switchingCurve_const_zero`, `corollary2_candid_optimal_of_switchingCurve_ge_one`,
  `corollary2_candid_strict_optimal_of_switchingCurve_gt_one`,
  `corollary2_candid_optimal_small_lambda`, `qualitative_corollary_always_candid`.

## Source correspondence

`Kind_of_Silencev-v2-arXiv.tex` (`arXiv:2210.11315v2`):
- Section 2 (`lines 470–473`): `qualitative_corollary_always_candid`.
- Section 5 Proposition 2 (`lines 1033–1057`): `proposition2_*`.
- Section 5 Corollary 1 (`lines 1095–1111`): `corollary1_final_*`.
- Section 5 Corollary 2 (`lines 1112–1139`): `costate_const_zero`, `switchingCurve_const_zero`,
  `one_lt_switchingCurve_const_zero`, `corollary2_*`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology

namespace Papers.arxiv_2210_11315

/-! ### Private interval-integrability and `Ioo`-congruence helpers -/

private lemma costateIntegrand_intervalIntegrable {α β : ℝ → ℝ} (σ lam : ℝ) {pi : ℝ → ℝ}
    (hα : ContinuousOn α (Icc 0 1)) (hβ : ContinuousOn β (Icc 0 1))
    (hpi_int : IntervalIntegrable pi volume 0 1) :
    IntervalIntegrable
      (fun s ↦ controlState σ lam pi s * (β s - α s) * (1 - pi s)) volume 0 1 := by
  have hcont : ContinuousOn (fun s ↦ controlState σ lam pi s * (β s - α s)) (Icc 0 1) :=
    (continuousOn_controlState hpi_int).mul (hβ.sub hα)
  have h1pi : IntervalIntegrable (fun s ↦ 1 - pi s) volume 0 1 :=
    intervalIntegrable_const.sub hpi_int
  have hm := h1pi.continuousOn_mul (by rwa [uIcc_of_le zero_le_one])
  exact hm.congr fun s _ ↦ by ring

private lemma intervalIntegrable_subinterval {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume 0 1) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable f volume a b := by
  refine hf.mono_set ?_
  rw [uIcc_of_le zero_le_one]
  exact uIcc_subset_Icc ha hb

private lemma intervalIntegral_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ s ∈ Ioo a b, f s = g s) :
    ∫ s in a..b, f s = ∫ s in a..b, g s := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioo h

private lemma intervalIntegral_eq_zero_of_eqOn_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ s ∈ Ioo a b, f s = 0) :
    ∫ s in a..b, f s = 0 := by
  simpa using intervalIntegral_congr_Ioo hab h

private lemma continuous_sparingState (σ lam : ℝ) : Continuous (sparingState σ lam) := by
  have heq : sparingState σ lam = fun t ↦ Real.exp (-lam * discountG σ t) :=
    funext (sparingState_def σ lam)
  rw [heq]
  exact Real.continuous_exp.comp (continuous_const.mul (continuous_discountG σ))

/-! ### Proposition 2: Co-state behavior on constant-control intervals (`lines 1033–1057`) -/

/-- **Proposition 2(i)** explicit solution (`line 1039`): on $[\theta', \theta] \subseteq [0, 1]$
where $\pi = 1$ on $(\theta', \theta)$, $\mu_t = \mu_\theta e^{-\lambda (g(\theta) - g(t))}$. -/
theorem proposition2_sparing_eq {α β : ℝ → ℝ} {σ lam θ' θ t : ℝ} {pi : ℝ → ℝ}
    (hα : ContinuousOn α (Icc 0 1)) (hβ : ContinuousOn β (Icc 0 1))
    (hpi_int : IntervalIntegrable pi volume 0 1) (hθ' : 0 ≤ θ') (hθ : θ ≤ 1)
    (hpi : ∀ s ∈ Ioo θ' θ, pi s = 1) (ht : t ∈ Icc θ' θ) :
    costate α β σ lam pi t =
      costate α β σ lam pi θ * Real.exp (-lam * (discountG σ θ - discountG σ t)) := by
  have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨hθ'.trans ht.1, ht.2.trans hθ⟩
  have hθ01 : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ'.trans (ht.1.trans ht.2), hθ⟩
  have hf_int := costateIntegrand_intervalIntegrable σ lam hα hβ hpi_int
  have hsplit :
      ∫ s in t..1, controlState σ lam pi s * (β s - α s) * (1 - pi s) =
        (∫ s in t..θ, controlState σ lam pi s * (β s - α s) * (1 - pi s)) +
          ∫ s in θ..1, controlState σ lam pi s * (β s - α s) * (1 - pi s) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_subinterval hf_int ht01 hθ01)
      (intervalIntegrable_subinterval hf_int hθ01 ⟨zero_le_one, le_rfl⟩)).symm
  have hzero : ∫ s in t..θ, controlState σ lam pi s * (β s - α s) * (1 - pi s) = 0 := by
    refine intervalIntegral_eq_zero_of_eqOn_Ioo ht.2 fun s hs ↦ ?_
    simp [hpi s ⟨ht.1.trans_lt hs.1, hs.2⟩]
  have hdiv : controlState σ lam pi θ / controlState σ lam pi t =
      Real.exp (-lam * (discountG σ θ - discountG σ t)) := by
    rw [controlState_div_controlState σ lam hpi_int ht01 hθ01]
    have hint_eq : ∫ u in t..θ, pi u * discountH σ u = ∫ u in t..θ, discountH σ u :=
      intervalIntegral_congr_Ioo ht.2 fun u hu ↦ by rw [hpi u ⟨ht.1.trans_lt hu.1, hu.2⟩, one_mul]
    have hg_diff : ∫ u in t..θ, discountH σ u = discountG σ θ - discountG σ t := by
      rw [discountG_def, discountG_def,
        intervalIntegral.integral_interval_sub_left
          ((continuous_discountH σ).intervalIntegrable 0 θ)
          ((continuous_discountH σ).intervalIntegrable 0 t)]
    rw [hint_eq, hg_diff]
  rw [costate_def, costate_def, hsplit, hzero, zero_add, ← hdiv]
  field_simp [(controlState_pos σ lam pi t).ne', (controlState_pos σ lam pi θ).ne']

/-- **Proposition 2(i)** pointwise ODE (`line 1037`): at $t \in (\theta', \theta)$ where $\pi = 1$
on $(\theta', \theta)$, $\mu'(t) = \mu(t) \lambda h(t)$. -/
theorem proposition2_sparing_hasDerivAt {α β : ℝ → ℝ} {σ lam θ' θ t : ℝ} {pi : ℝ → ℝ}
    (hα : ContinuousOn α (Icc 0 1)) (hβ : ContinuousOn β (Icc 0 1))
    (hpi_int : IntervalIntegrable pi volume 0 1) (hθ' : 0 ≤ θ') (hθ : θ ≤ 1)
    (hpi : ∀ s ∈ Ioo θ' θ, pi s = 1) (ht : t ∈ Ioo θ' θ) :
    HasDerivAt (costate α β σ lam pi) (costate α β σ lam pi t * lam * discountH σ t) t := by
  have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨hθ'.trans_lt ht.1, ht.2.trans_le hθ⟩
  have hpi_ev : pi =ᶠ[𝓝 t] fun _ ↦ 1 := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hpi
  have hd := hasDerivAt_costate_of_continuousAt (σ := σ) (lam := lam)
    hα hβ hpi_int ht01 (continuousAt_const.congr hpi_ev.symm)
  simpa [hpi t ht] using hd

/-- **Proposition 2(i)** log-derivative ratio (`line 1037`): $\mu'(t)/\mu(t) = \lambda h(t) > 0$
when $\mu(t) \ne 0$, $\sigma > 0$, $\lambda > 0$, and $t \in (\theta', \theta)$. -/
theorem proposition2_sparing_deriv_div {α β : ℝ → ℝ} {σ lam θ' θ t : ℝ} {pi : ℝ → ℝ}
    (hσ : 0 < σ) (hlam : 0 < lam)
    (hα : ContinuousOn α (Icc 0 1)) (hβ : ContinuousOn β (Icc 0 1))
    (hpi_int : IntervalIntegrable pi volume 0 1) (hθ' : 0 ≤ θ') (hθ : θ ≤ 1)
    (hpi : ∀ s ∈ Ioo θ' θ, pi s = 1) (ht : t ∈ Ioo θ' θ)
    (hμ : costate α β σ lam pi t ≠ 0) :
    deriv (costate α β σ lam pi) t / costate α β σ lam pi t = lam * discountH σ t ∧
      0 < lam * discountH σ t := by
  rw [(proposition2_sparing_hasDerivAt hα hβ hpi_int hθ' hθ hpi ht).deriv]
  exact ⟨by field_simp [hμ], mul_pos hlam (discountH_pos hσ (ht.2.trans_le hθ))⟩

/-- **Proposition 2(i)** monotonicity (`line 1041`): when $\mu_\theta < 0$ and
$\sigma, \lambda > 0$, $\mu$ is strictly decreasing on $[\theta', \theta]$. -/
theorem proposition2_sparing_strictAntiOn {α β : ℝ → ℝ} {σ lam θ' θ : ℝ} {pi : ℝ → ℝ}
    (hσ : 0 < σ) (hlam : 0 < lam)
    (hα : ContinuousOn α (Icc 0 1)) (hβ : ContinuousOn β (Icc 0 1))
    (hpi_int : IntervalIntegrable pi volume 0 1) (hθ' : 0 ≤ θ') (hθ : θ ≤ 1)
    (hpi : ∀ s ∈ Ioo θ' θ, pi s = 1) (hK : costate α β σ lam pi θ < 0) :
    StrictAntiOn (costate α β σ lam pi) (Icc θ' θ) := by
  intro a ha b hb hab
  rw [proposition2_sparing_eq hα hβ hpi_int hθ' hθ hpi ha,
    proposition2_sparing_eq hα hβ hpi_int hθ' hθ hpi hb]
  have hg : discountG σ a < discountG σ b :=
    strictMonoOn_discountG_Iic hσ (ha.2.trans hθ) (hb.2.trans hθ) hab
  exact mul_lt_mul_of_neg_left (Real.exp_lt_exp.2 (by nlinarith)) hK

/-- **Proposition 2(i)** dichotomy (`lines 1041, 1056–1057`): for $\sigma, \lambda > 0$,
$\alpha \le \beta$, and $\pi \le 1$ on $[0, 1]$, on $[\theta', \theta] \subseteq [0, 1]$ with
$\pi = 1$ on $(\theta', \theta)$, either $\mu \equiv 0$ or $\mu$ is strictly decreasing. -/
theorem proposition2_sparing_dichotomy {α β : ℝ → ℝ} {σ lam θ' θ : ℝ} {pi : ℝ → ℝ}
    (hσ : 0 < σ) (hlam : 0 < lam)
    (hα : ContinuousOn α (Icc 0 1)) (hβ : ContinuousOn β (Icc 0 1))
    (hαβ : ∀ s ∈ Icc (0 : ℝ) 1, α s ≤ β s)
    (hpi_int : IntervalIntegrable pi volume 0 1) (hpi_rng : ∀ s ∈ Icc (0 : ℝ) 1, pi s ≤ 1)
    (hθ' : 0 ≤ θ') (hθ : θ ≤ 1) (hpi : ∀ s ∈ Ioo θ' θ, pi s = 1) :
    (∀ t ∈ Icc θ' θ, costate α β σ lam pi t = 0) ∨
      StrictAntiOn (costate α β σ lam pi) (Icc θ' θ) := by
  by_cases hθ'θ : θ' ≤ θ
  · have hμθ := proposition3_costate_nonpos (σ := σ) (lam := lam)
      hαβ hpi_rng (⟨hθ'.trans hθ'θ, hθ⟩ : θ ∈ Icc 0 1)
    rcases lt_or_eq_of_le hμθ with hneg | hzero
    · exact Or.inr (proposition2_sparing_strictAntiOn hσ hlam hα hβ hpi_int hθ' hθ hpi hneg)
    · exact Or.inl fun t ht ↦ by
        rw [proposition2_sparing_eq hα hβ hpi_int hθ' hθ hpi ht, hzero, zero_mul]
  · exact Or.inl fun t ht ↦ absurd (ht.1.trans ht.2) hθ'θ

/-- **Proposition 2(i)** exact $\lambda$-derivative formula (`line 1044`):
$\partial (K e^{-\lambda(g(\theta) - g(t))}) / \partial \lambda =
(g(\theta) - g(t))(-K e^{-\lambda(g(\theta) - g(t))})$. -/
theorem proposition2_sparing_hasDerivAt_lam (σ lam θ t K : ℝ) :
    HasDerivAt (fun r ↦ K * Real.exp (-r * (discountG σ θ - discountG σ t)))
      ((discountG σ θ - discountG σ t) *
        (-(K * Real.exp (-lam * (discountG σ θ - discountG σ t))))) lam := by
  have hlin : HasDerivAt (fun r : ℝ ↦ -r * (discountG σ θ - discountG σ t))
      (-(discountG σ θ - discountG σ t)) lam := by
    simpa using (hasDerivAt_id lam).neg.mul_const (discountG σ θ - discountG σ t)
  refine (hlin.exp.const_mul K).congr_deriv ?_
  ring

/-- **Proposition 2(i)** strict positivity of the $\lambda$-derivative (`line 1044`) for
$t \in (\theta', \theta)$ when $\theta \le 1$, $K < 0$, and $\sigma > 0$. -/
theorem proposition2_sparing_deriv_lam_pos {σ lam θ' θ t K : ℝ}
    (hσ : 0 < σ) (hθ : θ ≤ 1) (ht : t ∈ Ioo θ' θ) (hK : K < 0) :
    0 < (discountG σ θ - discountG σ t) *
      (-(K * Real.exp (-lam * (discountG σ θ - discountG σ t)))) := by
  have hg : discountG σ t < discountG σ θ :=
    strictMonoOn_discountG_Iic hσ (ht.2.le.trans hθ) hθ ht.2
  exact mul_pos (sub_pos.2 hg) (neg_pos.2 (mul_neg_of_neg_of_pos hK (Real.exp_pos _)))

/-- **Proposition 2(ii)** general explicit solution (`lines 1048–1052`): on $[\theta', \theta]
\subseteq [0, 1]$ where $\pi = 0$ on $(\theta', \theta)$,
$\mu_t = \mu_\theta - \int_t^\theta (\beta_s - \alpha_s)\,ds$. -/
theorem proposition2_candid_eq {α β : ℝ → ℝ} {σ lam θ' θ t : ℝ} {pi : ℝ → ℝ}
    (hα : ContinuousOn α (Icc 0 1)) (hβ : ContinuousOn β (Icc 0 1))
    (hpi_int : IntervalIntegrable pi volume 0 1) (hθ' : 0 ≤ θ') (hθ : θ ≤ 1)
    (hpi : ∀ s ∈ Ioo θ' θ, pi s = 0) (ht : t ∈ Icc θ' θ) :
    costate α β σ lam pi t = costate α β σ lam pi θ - ∫ s in t..θ, (β s - α s) := by
  have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨hθ'.trans ht.1, ht.2.trans hθ⟩
  have hθ01 : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ'.trans (ht.1.trans ht.2), hθ⟩
  have hγ_const : ∀ s ∈ Icc t θ, controlState σ lam pi s = controlState σ lam pi t := by
    intro s hs
    have hdiv := controlState_div_controlState σ lam hpi_int ht01
      ⟨ht01.1.trans hs.1, hs.2.trans hθ01.2⟩
    have hzero : ∫ u in t..s, pi u * discountH σ u = 0 :=
      intervalIntegral_eq_zero_of_eqOn_Ioo hs.1 fun u hu ↦ by
        simp [hpi u ⟨ht.1.trans_lt hu.1, hu.2.trans_le hs.2⟩]
    rw [hzero, mul_zero, Real.exp_zero, div_eq_one_iff_eq (controlState_pos σ lam pi t).ne']
      at hdiv
    exact hdiv
  have hγθ := hγ_const θ ⟨ht.2, le_rfl⟩
  have hf_int := costateIntegrand_intervalIntegrable σ lam hα hβ hpi_int
  have hsplit :
      ∫ s in t..1, controlState σ lam pi s * (β s - α s) * (1 - pi s) =
        (∫ s in t..θ, controlState σ lam pi s * (β s - α s) * (1 - pi s)) +
          ∫ s in θ..1, controlState σ lam pi s * (β s - α s) * (1 - pi s) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_subinterval hf_int ht01 hθ01)
      (intervalIntegrable_subinterval hf_int hθ01 ⟨zero_le_one, le_rfl⟩)).symm
  have hfirst :
      ∫ s in t..θ, controlState σ lam pi s * (β s - α s) * (1 - pi s) =
        controlState σ lam pi t * ∫ s in t..θ, (β s - α s) := by
    have hcongr :
        ∫ s in t..θ, controlState σ lam pi s * (β s - α s) * (1 - pi s) =
          ∫ s in t..θ, controlState σ lam pi t * (β s - α s) :=
      intervalIntegral_congr_Ioo ht.2 fun s hs ↦ by
        rw [hγ_const s (Ioo_subset_Icc_self hs), hpi s ⟨ht.1.trans_lt hs.1, hs.2⟩,
          sub_zero, mul_one]
    rw [hcongr, intervalIntegral.integral_const_mul]
  rw [costate_def, costate_def, hsplit, hfirst, hγθ]
  field_simp [(controlState_pos σ lam pi t).ne']
  ring

/-- **Proposition 2(ii)** constant-parameter formula (`lines 1050–1052`): for constant $\alpha$,
$\beta$ and $\pi = 0$ on $(\theta', \theta)$, $\mu_t = \mu_\theta - (\beta - \alpha)(\theta - t)$.
-/
theorem proposition2_candid_const_eq {α β σ lam θ' θ t : ℝ} {pi : ℝ → ℝ}
    (hpi_int : IntervalIntegrable pi volume 0 1) (hθ' : 0 ≤ θ') (hθ : θ ≤ 1)
    (hpi : ∀ s ∈ Ioo θ' θ, pi s = 0) (ht : t ∈ Icc θ' θ) :
    costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi t =
      costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi θ - (β - α) * (θ - t) := by
  rw [proposition2_candid_eq continuousOn_const continuousOn_const hpi_int hθ' hθ hpi ht,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **Proposition 2(ii)** pointwise ODE (`line 1050`): at $t \in (\theta', \theta)$ with $\pi = 0$
on $(\theta', \theta)$, $\mu'(t) = \beta(t) - \alpha(t)$. -/
theorem proposition2_candid_hasDerivAt {α β : ℝ → ℝ} {σ lam θ' θ t : ℝ} {pi : ℝ → ℝ}
    (hα : ContinuousOn α (Icc 0 1)) (hβ : ContinuousOn β (Icc 0 1))
    (hpi_int : IntervalIntegrable pi volume 0 1) (hθ' : 0 ≤ θ') (hθ : θ ≤ 1)
    (hpi : ∀ s ∈ Ioo θ' θ, pi s = 0) (ht : t ∈ Ioo θ' θ) :
    HasDerivAt (costate α β σ lam pi) (β t - α t) t := by
  have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨hθ'.trans_lt ht.1, ht.2.trans_le hθ⟩
  have hpi_ev : pi =ᶠ[𝓝 t] fun _ ↦ 0 := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hpi
  have hd := hasDerivAt_costate_of_continuousAt (σ := σ) (lam := lam)
    hα hβ hpi_int ht01 (continuousAt_const.congr hpi_ev.symm)
  simpa [hpi t ht] using hd

/-- **Proposition 2(ii)** strict monotonicity (`lines 1050–1054`): when $\alpha_s < \beta_s$ and
$\pi = 0$ on $(\theta', \theta)$, $\mu$ is strictly increasing on $[\theta', \theta]$. -/
theorem proposition2_candid_strictMonoOn {α β : ℝ → ℝ} {σ lam θ' θ : ℝ} {pi : ℝ → ℝ}
    (hα : ContinuousOn α (Icc 0 1)) (hβ : ContinuousOn β (Icc 0 1))
    (hαβ : ∀ s ∈ Ioo θ' θ, α s < β s)
    (hpi_int : IntervalIntegrable pi volume 0 1) (hθ' : 0 ≤ θ') (hθ : θ ≤ 1)
    (hpi : ∀ s ∈ Ioo θ' θ, pi s = 0) :
    StrictMonoOn (costate α β σ lam pi) (Icc θ' θ) := by
  by_cases hθ'θ : θ' ≤ θ
  · have hsub : Icc θ' θ ⊆ Icc (0 : ℝ) 1 := fun s hs ↦ ⟨hθ'.trans hs.1, hs.2.trans hθ⟩
    refine strictMonoOn_of_deriv_pos (convex_Icc θ' θ)
      ((continuousOn_costate hα hβ hpi_int).mono hsub) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(proposition2_candid_hasDerivAt hα hβ hpi_int hθ' hθ hpi ht).deriv]
    exact sub_pos.2 (hαβ t ht)
  · exact fun _ ha _ _ _ ↦ absurd (ha.1.trans ha.2) hθ'θ

/-- **Proposition 2(ii)** constant-parameter strict monotonicity (`lines 1050–1054`). -/
theorem proposition2_candid_const_strictMonoOn {α β σ lam θ' θ : ℝ} {pi : ℝ → ℝ}
    (hαβ : α < β) (hpi_int : IntervalIntegrable pi volume 0 1)
    (hθ' : 0 ≤ θ') (hθ : θ ≤ 1) (hpi : ∀ s ∈ Ioo θ' θ, pi s = 0) :
    StrictMonoOn (costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi) (Icc θ' θ) :=
  proposition2_candid_strictMonoOn continuousOn_const continuousOn_const (fun _ _ ↦ hαβ)
    hpi_int hθ' hθ hpi

/-- **Proposition 2** dichotomy for $\pi = 1$ (`lines 1056–1057`): on a non-degenerate interval
$[\theta', \theta] \subseteq [0, 1]$ with $\pi = 1$ on $(\theta', \theta)$, $\mu$ is either
identically zero or non-constant on $[\theta', \theta]$. -/
theorem proposition2_sparing_nonconstant_or_zero {α β : ℝ → ℝ} {σ lam θ' θ : ℝ} {pi : ℝ → ℝ}
    (hσ : 0 < σ) (hlam : 0 < lam)
    (hα : ContinuousOn α (Icc 0 1)) (hβ : ContinuousOn β (Icc 0 1))
    (hαβ : ∀ s ∈ Icc (0 : ℝ) 1, α s ≤ β s)
    (hpi_int : IntervalIntegrable pi volume 0 1) (hpi_rng : ∀ s ∈ Icc (0 : ℝ) 1, pi s ≤ 1)
    (hθ' : 0 ≤ θ') (hθ'θ : θ' < θ) (hθ : θ ≤ 1) (hpi : ∀ s ∈ Ioo θ' θ, pi s = 1) :
    (∀ t ∈ Icc θ' θ, costate α β σ lam pi t = 0) ∨
      ¬ ∃ c : ℝ, ∀ t ∈ Icc θ' θ, costate α β σ lam pi t = c := by
  rcases proposition2_sparing_dichotomy hσ hlam hα hβ hαβ hpi_int hpi_rng hθ' hθ hpi with
    hzero | hanti
  · exact Or.inl hzero
  · refine Or.inr ?_
    rintro ⟨c, hc⟩
    have hlt := hanti (left_mem_Icc.2 hθ'θ.le) (right_mem_Icc.2 hθ'θ.le) hθ'θ
    rw [hc θ' (left_mem_Icc.2 hθ'θ.le), hc θ (right_mem_Icc.2 hθ'θ.le)] at hlt
    exact lt_irrefl c hlt

/-- **Proposition 2** dichotomy for $\pi = 0$ (`lines 1056–1057`): on a non-degenerate interval
$[\theta', \theta] \subseteq [0, 1]$ with $\pi = 0$ and $\alpha < \beta$ on $(\theta', \theta)$,
$\mu$ is either identically zero or non-constant on $[\theta', \theta]$. -/
theorem proposition2_candid_nonconstant_or_zero {α β : ℝ → ℝ} {σ lam θ' θ : ℝ} {pi : ℝ → ℝ}
    (hα : ContinuousOn α (Icc 0 1)) (hβ : ContinuousOn β (Icc 0 1))
    (hαβ : ∀ s ∈ Ioo θ' θ, α s < β s)
    (hpi_int : IntervalIntegrable pi volume 0 1)
    (hθ' : 0 ≤ θ') (hθ'θ : θ' < θ) (hθ : θ ≤ 1)
    (hpi : ∀ s ∈ Ioo θ' θ, pi s = 0) :
    (∀ t ∈ Icc θ' θ, costate α β σ lam pi t = 0) ∨
      ¬ ∃ c : ℝ, ∀ t ∈ Icc θ' θ, costate α β σ lam pi t = c := by
  refine Or.inr ?_
  rintro ⟨c, hc⟩
  have hmono :=
    proposition2_candid_strictMonoOn (σ := σ) (lam := lam) hα hβ hαβ hpi_int hθ' hθ hpi
  have hlt := hmono (left_mem_Icc.2 hθ'θ.le) (right_mem_Icc.2 hθ'θ.le) hθ'θ
  rw [hc θ' (left_mem_Icc.2 hθ'θ.le), hc θ (right_mem_Icc.2 hθ'θ.le)] at hlt
  exact lt_irrefl c hlt

/-! ### Corollary 1: Final switching conditions (`lines 1095–1111`) -/

/-- **Corollary 1** (`lines 1095–1102`): if the last two constancy intervals are $\pi = 0$ on
$(\theta', \theta)$ switching at $\theta$ to $\pi = 1$ on $(\theta, 1)$, then $\mu_t = 0$ on
$[\theta, 1]$ and $\mu_t = (\beta - \alpha)(t - \theta)$ on $[\theta', \theta]$. -/
theorem corollary1_final_candid_to_sparing {α β σ lam θ' θ : ℝ} {pi : ℝ → ℝ}
    (hpi_int : IntervalIntegrable pi volume 0 1) (hθ' : 0 ≤ θ') (hθ'θ : θ' ≤ θ) (hθ : θ ≤ 1)
    (hpi₀ : ∀ s ∈ Ioo θ' θ, pi s = 0) (hpi₁ : ∀ s ∈ Ioo θ 1, pi s = 1) :
    (∀ t ∈ Icc θ 1, costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi t = 0) ∧
      (∀ t ∈ Icc θ' θ,
        costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi t = (β - α) * (t - θ)) := by
  have h_on_θ1 : ∀ t ∈ Icc θ 1, costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi t = 0 := fun t ht ↦ by
    rw [proposition2_sparing_eq continuousOn_const continuousOn_const hpi_int
      (hθ'.trans hθ'θ) le_rfl hpi₁ ht, costate_one, zero_mul]
  refine ⟨h_on_θ1, fun t ht ↦ ?_⟩
  rw [proposition2_candid_const_eq hpi_int hθ' hθ hpi₀ ht, h_on_θ1 θ (left_mem_Icc.2 hθ)]
  ring

/-- **Corollary 1** (`lines 1103–1111`): for $\pi = 1$ on $(\theta', \theta)$ switching at
$\theta$ to $\pi = 0$ on $(\theta, 1)$, $\mu_t = (\beta - \alpha)(t - 1)$ on $[\theta, 1]$,
$\mu_\theta = (\beta - \alpha)(\theta - 1)$, and
$\mu_t = (\beta - \alpha)(\theta - 1) e^{-\lambda(g(\theta) - g(t))}$ on $[\theta', \theta]$. -/
theorem corollary1_final_sparing_to_candid {α β σ lam θ' θ : ℝ} {pi : ℝ → ℝ}
    (hpi_int : IntervalIntegrable pi volume 0 1) (hθ' : 0 ≤ θ') (hθ'θ : θ' ≤ θ) (hθ : θ ≤ 1)
    (hpi₁ : ∀ s ∈ Ioo θ' θ, pi s = 1) (hpi₀ : ∀ s ∈ Ioo θ 1, pi s = 0) :
    (∀ t ∈ Icc θ 1,
        costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi t = (β - α) * (t - 1)) ∧
      costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi θ = (β - α) * (θ - 1) ∧
      (∀ t ∈ Icc θ' θ,
        costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi t =
          (β - α) * (θ - 1) * Real.exp (-lam * (discountG σ θ - discountG σ t))) := by
  have h_on_θ1 : ∀ t ∈ Icc θ 1,
      costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi t = (β - α) * (t - 1) := fun t ht ↦ by
    rw [proposition2_candid_const_eq hpi_int (hθ'.trans hθ'θ) le_rfl hpi₀ ht, costate_one]
    ring
  have hμθ := h_on_θ1 θ (left_mem_Icc.2 hθ)
  refine ⟨h_on_θ1, hμθ, fun t ht ↦ ?_⟩
  rw [proposition2_sparing_eq continuousOn_const continuousOn_const hpi_int hθ' hθ hpi₁ ht, hμθ]

/-! ### Corollary 2 and Qualitative Corollary: Optimality of always-candid disclosure -/

/-- Exact co-state for always-candid disclosure $\pi \equiv 0$ with constant parameters
(`line 1121`): $\mu_t = -(\beta - \alpha)(1 - t)$. -/
theorem costate_const_zero (α β σ lam t : ℝ) :
    costate (fun _ ↦ α) (fun _ ↦ β) σ lam (fun _ ↦ 0) t = -(β - α) * (1 - t) := by
  rw [costate_def]
  simp only [controlState_const_zero, inv_one, one_mul, sub_zero, mul_one,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Explicit switching curve for always-candid disclosure $\pi \equiv 0$ (`line 1123`):
$\gamma_t^* = e^{-\lambda g(t)} / (\kappa (1 + \lambda h(t)(1 - t)))$. -/
theorem switchingCurve_const_zero {α β κ : ℝ} (σ lam t : ℝ)
    (hβ : β ≠ 0) (hκ : κ = 1 - α / β) :
    switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam (fun _ ↦ 0) t =
      Real.exp (-lam * discountG σ t) / (κ * (1 + lam * discountH σ t * (1 - t))) := by
  rw [switchingCurve_def, sparingState_def, costate_const_zero, hκ]
  congr 1
  field_simp [hβ]
  ring

/-- Equivalence `1 < γ_t^* ↔ κ (1 + λ h(t)(1 - t)) < exp(-λ g(t))` (`lines 1123–1124`). -/
theorem one_lt_switchingCurve_const_zero_iff {α β κ σ lam t : ℝ}
    (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (hβ : 0 < β) (hκ : 0 < κ) (hκ_eq : κ = 1 - α / β)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    1 < switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam (fun _ ↦ 0) t ↔
      κ * (1 + lam * discountH σ t * (1 - t)) < Real.exp (-lam * discountG σ t) := by
  rw [switchingCurve_const_zero σ lam t hβ.ne' hκ_eq]
  have hmul : 0 ≤ lam * discountH σ t * (1 - t) :=
    mul_nonneg (mul_nonneg hlam (discountH_nonneg hσ ht.2)) (sub_nonneg.2 ht.2)
  exact one_lt_div (by nlinarith)

/-- Switching-curve domination on $[0, 1]$ (`lines 1134–1139`): when $\sigma > 0$,
$\lambda \ge 0$, $0 < \beta$, $\kappa = 1 - \alpha/\beta > 0$, and
$\kappa(1 + \lambda) < e^{-\lambda g(1)}$, we have
$\kappa(1 + \lambda h(t)(1 - t)) < e^{-\lambda g(t)}$ and $\gamma_t^* > 1$ on $[0, 1]$. -/
theorem one_lt_switchingCurve_const_zero {α β κ σ lam : ℝ}
    (hσ : 0 < σ) (hlam : 0 ≤ lam) (hβ : 0 < β) (hκ : 0 < κ) (hκ_eq : κ = 1 - α / β)
    (hlt : κ * (1 + lam) < Real.exp (-lam * discountG σ 1)) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      κ * (1 + lam * discountH σ t * (1 - t)) < Real.exp (-lam * discountG σ t) ∧
        1 < switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam (fun _ ↦ 0) t := by
  intro t ht
  have hanti : (1 - t) * discountH σ t ≤ (1 - 0) * discountH σ 0 :=
    (strictAntiOn_one_sub_mul_discountH hσ).antitoneOn
      (show (0 : ℝ) ∈ Iic 1 by norm_num) ht.2 ht.1
  have hh_lt : discountH σ t * (1 - t) < 1 := by linarith [discountH_lt_one σ 0]
  have h_rhs : κ * (1 + lam * discountH σ t * (1 - t)) ≤ κ * (1 + lam) := by
    have hmul : lam * discountH σ t * (1 - t) ≤ lam * 1 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hh_lt.le hlam
    nlinarith
  have h_exp : Real.exp (-lam * discountG σ 1) ≤ Real.exp (-lam * discountG σ t) := by
    have hg := (strictMonoOn_discountG_Iic hσ).monotoneOn ht.2
      (show (1 : ℝ) ∈ Iic 1 by norm_num) ht.2
    exact Real.exp_le_exp.2 (by nlinarith)
  have h_ineq := lt_of_le_of_lt h_rhs (lt_of_lt_of_le hlt h_exp)
  exact ⟨h_ineq, (one_lt_switchingCurve_const_zero_iff hσ.le hlam hβ hκ hκ_eq ht).2 h_ineq⟩

private lemma integral_integral_control_eq (σ : ℝ) {pi : ℝ → ℝ}
    (hpi_int : IntervalIntegrable pi volume 0 1) :
    ∫ t in (0 : ℝ)..1, (∫ u in (0 : ℝ)..t, pi u * discountH σ u) =
      ∫ u in (0 : ℝ)..1, pi u * discountH σ u * (1 - u) := by
  let g : ℝ → ℝ := fun u ↦ pi u * discountH σ u
  let f : ℝ → ℝ → ℝ := fun t u ↦ if u ≤ t then g u else 0
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hg_int : Integrable g μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (hpi_int.mul_continuousOn (continuous_discountH σ).continuousOn)
  have hbd : Integrable (fun p : ℝ × ℝ ↦ g p.2) (μ.prod μ) := hg_int.comp_snd μ
  have hf_meas : AEStronglyMeasurable (Function.uncurry f) (μ.prod μ) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      (isClosed_le continuous_snd continuous_fst).measurableSet
    have heq : Function.uncurry f = ({p : ℝ × ℝ | p.2 ≤ p.1}).indicator (fun p ↦ g p.2) := by
      ext ⟨t, u⟩; simp [f, Set.indicator]
    rw [heq]
    exact hbd.aestronglyMeasurable.indicator hset
  have hf_prod_int : Integrable (Function.uncurry f) (μ.prod μ) :=
    hbd.mono hf_meas (Filter.Eventually.of_forall fun ⟨t, u⟩ ↦ by
      simp only [Function.uncurry_apply_pair, f]; split_ifs <;> simp)
  have h_lhs : ∫ t in (0 : ℝ)..1, (∫ u in (0 : ℝ)..t, g u) = ∫ t, (∫ u, f t u ∂μ) ∂μ := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [intervalIntegral.integral_of_le ht.1.le]
    have h_eq : (Ioc 0 t).indicator g = fun u ↦ (Ioc 0 1).indicator (f t) u := by
      ext u
      simp only [Set.indicator, mem_Ioc, f]
      by_cases h1 : 0 < u ∧ u ≤ t
      · have h2 : 0 < u ∧ u ≤ 1 := ⟨h1.1, h1.2.trans ht.2⟩
        simp [h1, h2]
      · by_cases h2 : 0 < u ∧ u ≤ 1
        · have h3 : ¬ u ≤ t := fun hut ↦ h1 ⟨h2.1, hut⟩
          simp [h2, h3]
        · simp [h1, h2]
    rw [← integral_indicator measurableSet_Ioc, h_eq, integral_indicator measurableSet_Ioc]
  have h_rhs : ∫ u in (0 : ℝ)..1, g u * (1 - u) = ∫ u, (∫ t, f t u ∂μ) ∂μ := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hset : Ioc 0 1 ∩ Ici u = Icc u 1 := by
      ext t; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hu.1.trans_le h.1, h.2⟩, h.1⟩⟩
    have hind : (fun t ↦ f t u) = (Ici u).indicator (fun _ ↦ g u) := by
      ext t; simp [f, Set.indicator]
    rw [hind, setIntegral_indicator measurableSet_Ici, hset, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc, max_eq_left (sub_nonneg.2 hu.2), mul_comm]
  rw [h_lhs, h_rhs]
  exact integral_integral_swap hf_prod_int

private lemma objective2_sub_ge {β κ σ lam : ℝ} {pi : ℝ → ℝ}
    (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (hβ : 0 < β) (hκ : 0 < κ)
    (hpi_int : IntervalIntegrable pi volume 0 1)
    (hpi_rng : ∀ t ∈ Icc (0 : ℝ) 1, pi t ∈ Icc (0 : ℝ) 1) :
    β * ∫ t in (0 : ℝ)..1,
        pi t * ((sparingState σ lam t - κ) - κ * lam * discountH σ t * (1 - t)) ≤
      objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (fun _ ↦ 0) -
        objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam pi := by
  have h1_cont := continuous_sparingState σ lam
  have hint_0 : IntervalIntegrable
      (objIntegrand2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (fun _ ↦ 0)) volume 0 1 := by
    have heq : objIntegrand2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (fun _ ↦ 0) =
        fun t ↦ β * (sparingState σ lam t - κ) := by ext t; simp [objIntegrand2_def]
    rw [heq]
    exact (continuous_const.mul (h1_cont.sub continuous_const)).intervalIntegrable 0 1
  have hint_pi : IntervalIntegrable
      (objIntegrand2 (fun _ ↦ β) (fun _ ↦ κ) σ lam pi) volume 0 1 := by
    have h1pi : IntervalIntegrable (fun t ↦ 1 - pi t) volume 0 1 :=
      intervalIntegrable_const.sub hpi_int
    have hcont : ContinuousOn (fun t ↦ β * (sparingState σ lam t - κ * controlState σ lam pi t))
        (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_const.mul
        (h1_cont.continuousOn.sub (continuousOn_const.mul (continuousOn_controlState hpi_int)))
    exact (h1pi.mul_continuousOn hcont).congr fun t _ ↦ by rw [objIntegrand2_def]; ring
  rw [objective2_def, objective2_def, ← intervalIntegral.integral_sub hint_0 hint_pi]
  let lhs : ℝ → ℝ := fun t ↦
    β * (pi t * ((sparingState σ lam t - κ) - κ * lam * discountH σ t * (1 - t)))
  let rhs : ℝ → ℝ := fun t ↦
    β * (pi t * (sparingState σ lam t - κ) -
      κ * (lam * ∫ u in (0 : ℝ)..t, pi u * discountH σ u))
  have h_pi_1 : IntervalIntegrable
      (fun t ↦ pi t * (sparingState σ lam t - κ)) volume 0 1 :=
    hpi_int.mul_continuousOn (h1_cont.sub continuous_const).continuousOn
  have h_pih : IntervalIntegrable
      (fun t ↦ pi t * discountH σ t * (1 - t)) volume 0 1 := by
    have hc : Continuous (fun t : ℝ ↦ discountH σ t * (1 - t)) :=
      (continuous_discountH σ).mul (continuous_const.sub continuous_id)
    exact (hpi_int.mul_continuousOn hc.continuousOn).congr fun t _ ↦ by ring
  have h_int_u : IntervalIntegrable
      (fun t ↦ ∫ u in (0 : ℝ)..t, pi u * discountH σ u) volume 0 1 := by
    have hint_g := hpi_int.mul_continuousOn (continuous_discountH σ).continuousOn
    have hprim : ContinuousOn (fun t ↦ ∫ u in (0 : ℝ)..t, pi u * discountH σ u) (Icc 0 1) := by
      have hc := intervalIntegral.continuousOn_primitive_interval' hint_g left_mem_uIcc
      rwa [uIcc_of_le zero_le_one] at hc
    exact hprim.intervalIntegrable_of_Icc zero_le_one
  have h_swap : ∫ t in (0 : ℝ)..1, lhs t = ∫ t in (0 : ℝ)..1, rhs t := by
    have heq1 : lhs = fun t ↦ β * (pi t * (sparingState σ lam t - κ) -
        κ * lam * (pi t * discountH σ t * (1 - t))) := by ext t; simp only [lhs]; ring
    have heq2 : rhs = fun t ↦ β * (pi t * (sparingState σ lam t - κ) -
        κ * lam * ∫ u in (0 : ℝ)..t, pi u * discountH σ u) := by ext t; simp only [rhs]; ring
    rw [heq1, heq2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub h_pi_1 (h_pih.const_mul (κ * lam)),
      intervalIntegral.integral_sub h_pi_1 (h_int_u.const_mul (κ * lam)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_integral_control_eq σ hpi_int]
  have h_pt : ∫ t in (0 : ℝ)..1, rhs t ≤
      ∫ t in (0 : ℝ)..1,
        (objIntegrand2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (fun _ ↦ 0) t -
          objIntegrand2 (fun _ ↦ β) (fun _ ↦ κ) σ lam pi t) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((h_pi_1.sub ((h_int_u.const_mul lam).const_mul κ)).const_mul β)
      (hint_0.sub hint_pi) fun t ht ↦ ?_
    have hbd := sparingState_le_controlState_and_le_one hσ hlam hpi_int hpi_rng ht
    have h1 : 1 - controlState σ lam pi t ≤ lam * ∫ u in (0 : ℝ)..t, pi u * discountH σ u := by
      rw [controlState_def]
      linarith [Real.add_one_le_exp (-lam * ∫ u in (0 : ℝ)..t, pi u * discountH σ u)]
    have h2 : pi t * (sparingState σ lam t - κ) ≤
        pi t * (sparingState σ lam t - κ * controlState σ lam pi t) :=
      mul_le_mul_of_nonneg_left (by nlinarith [hbd.2]) (hpi_rng t ht).1
    have hdiff : objIntegrand2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (fun _ ↦ 0) t -
        objIntegrand2 (fun _ ↦ β) (fun _ ↦ κ) σ lam pi t =
        β * (pi t * (sparingState σ lam t - κ * controlState σ lam pi t) -
          κ * (1 - controlState σ lam pi t)) := by
      simp [objIntegrand2_def]; ring
    rw [hdiff]
    simp only [rhs]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hβ.le
  rw [← intervalIntegral.integral_const_mul]
  exact h_swap.trans_le h_pt

/-- **Corollary 2** global optimality (`lines 1112–1139`) for `(obj-2)`: if
$\kappa(1 + \lambda h(t)(1 - t)) \le e^{-\lambda g(t)}$ for all $t \in [0, 1]$, then
always-candid disclosure $\pi \equiv 0$ achieves at least as high an objective `(obj-2)` as any
integrable control $\pi : [0, 1] \to [0, 1]$. -/
theorem corollary2_candid_optimal_of_switchingCurve_ge_one {β κ σ lam : ℝ} {pi : ℝ → ℝ}
    (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (hβ : 0 < β) (hκ : 0 < κ)
    (hdom : ∀ t ∈ Icc (0 : ℝ) 1,
      κ * (1 + lam * discountH σ t * (1 - t)) ≤ Real.exp (-lam * discountG σ t))
    (hpi_int : IntervalIntegrable pi volume 0 1)
    (hpi_rng : ∀ t ∈ Icc (0 : ℝ) 1, pi t ∈ Icc (0 : ℝ) 1) :
    objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam pi ≤
      objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (fun _ ↦ 0) := by
  have hge := objective2_sub_ge (β := β) (κ := κ) hσ hlam hβ hκ hpi_int hpi_rng
  have hpos : 0 ≤ ∫ t in (0 : ℝ)..1,
      pi t * ((sparingState σ lam t - κ) - κ * lam * discountH σ t * (1 - t)) := by
    refine intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ ?_
    have hdom_t := hdom t ht
    rw [← sparingState_def] at hdom_t
    exact mul_nonneg (hpi_rng t ht).1 (by linarith)
  nlinarith

/-- **Corollary 2** strict optimality (`lines 1112–1139`) for `(obj-2)`: when the switching-curve
inequality is strict on $[0, 1]$ and $\int_0^1 \pi(t)\,dt > 0$, always-candid disclosure
$\pi \equiv 0$ strictly outperforms $\pi$. -/
theorem corollary2_candid_strict_optimal_of_switchingCurve_gt_one {β κ σ lam : ℝ} {pi : ℝ → ℝ}
    (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (hβ : 0 < β) (hκ : 0 < κ)
    (hdom : ∀ t ∈ Icc (0 : ℝ) 1,
      κ * (1 + lam * discountH σ t * (1 - t)) < Real.exp (-lam * discountG σ t))
    (hpi_int : IntervalIntegrable pi volume 0 1)
    (hpi_rng : ∀ t ∈ Icc (0 : ℝ) 1, pi t ∈ Icc (0 : ℝ) 1)
    (hpi_pos : 0 < ∫ t in (0 : ℝ)..1, pi t) :
    objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam pi <
      objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (fun _ ↦ 0) := by
  let E : ℝ → ℝ := fun t ↦ (sparingState σ lam t - κ) - κ * lam * discountH σ t * (1 - t)
  have hE_cont : Continuous E :=
    ((continuous_sparingState σ lam).sub continuous_const).sub
      ((continuous_const.mul (continuous_discountH σ)).mul (continuous_const.sub continuous_id))
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hE_cont.continuousOn
  have hm_pos : 0 < E t₀ := by
    have hdom_t := hdom t₀ ht₀_mem
    rw [← sparingState_def] at hdom_t
    dsimp [E]
    linarith
  have h_int_lb : E t₀ * (∫ t in (0 : ℝ)..1, pi t) ≤ ∫ t in (0 : ℝ)..1, pi t * E t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one (hpi_int.const_mul (E t₀))
      (hpi_int.mul_continuousOn hE_cont.continuousOn) fun t ht ↦ ?_
    rw [mul_comm (E t₀)]
    exact mul_le_mul_of_nonneg_left (ht₀_min ht) (hpi_rng t ht).1
  have hge := objective2_sub_ge (β := β) (κ := κ) hσ hlam hβ hκ hpi_int hpi_rng
  have h_strict : 0 < β * (E t₀ * ∫ t in (0 : ℝ)..1, pi t) :=
    mul_pos hβ (mul_pos hm_pos hpi_pos)
  nlinarith

/-- **Corollary 2** global optimality (`lines 1112–1139`) transferred to `(obj-1)`. -/
theorem corollary2_candid_optimal_of_switchingCurve_ge_one_obj1 {α β κ σ lam : ℝ} {pi : ℝ → ℝ}
    (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (hβ : 0 < β) (hκ : 0 < κ) (hκ_eq : κ = 1 - α / β)
    (hdom : ∀ t ∈ Icc (0 : ℝ) 1,
      κ * (1 + lam * discountH σ t * (1 - t)) ≤ Real.exp (-lam * discountG σ t))
    (hpi_int : IntervalIntegrable pi volume 0 1)
    (hpi_rng : ∀ t ∈ Icc (0 : ℝ) 1, pi t ∈ Icc (0 : ℝ) 1) :
    objective1 (fun _ ↦ α) (fun _ ↦ β) σ lam pi ≤
      objective1 (fun _ ↦ α) (fun _ ↦ β) σ lam (fun _ ↦ 0) := by
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, (fun _ : ℝ ↦ β) t ≠ 0 := fun _ _ ↦ hβ.ne'
  have hk : ∀ t ∈ Icc (0 : ℝ) 1, (fun _ : ℝ ↦ κ) t = 1 - (fun _ : ℝ ↦ α) t / β := fun _ _ ↦ hκ_eq
  rw [objective1_eq_objective2 σ lam pi hb hk, objective1_eq_objective2 σ lam (fun _ ↦ 0) hb hk]
  exact corollary2_candid_optimal_of_switchingCurve_ge_one hσ hlam hβ hκ hdom hpi_int hpi_rng

/-- **Corollary 2** strict optimality (`lines 1112–1139`) transferred to `(obj-1)`. -/
theorem corollary2_candid_strict_optimal_of_switchingCurve_gt_one_obj1
    {α β κ σ lam : ℝ} {pi : ℝ → ℝ}
    (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (hβ : 0 < β) (hκ : 0 < κ) (hκ_eq : κ = 1 - α / β)
    (hdom : ∀ t ∈ Icc (0 : ℝ) 1,
      κ * (1 + lam * discountH σ t * (1 - t)) < Real.exp (-lam * discountG σ t))
    (hpi_int : IntervalIntegrable pi volume 0 1)
    (hpi_rng : ∀ t ∈ Icc (0 : ℝ) 1, pi t ∈ Icc (0 : ℝ) 1)
    (hpi_pos : 0 < ∫ t in (0 : ℝ)..1, pi t) :
    objective1 (fun _ ↦ α) (fun _ ↦ β) σ lam pi <
      objective1 (fun _ ↦ α) (fun _ ↦ β) σ lam (fun _ ↦ 0) := by
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, (fun _ : ℝ ↦ β) t ≠ 0 := fun _ _ ↦ hβ.ne'
  have hk : ∀ t ∈ Icc (0 : ℝ) 1, (fun _ : ℝ ↦ κ) t = 1 - (fun _ : ℝ ↦ α) t / β := fun _ _ ↦ hκ_eq
  rw [objective1_eq_objective2 σ lam pi hb hk, objective1_eq_objective2 σ lam (fun _ ↦ 0) hb hk]
  exact corollary2_candid_strict_optimal_of_switchingCurve_gt_one
    hσ hlam hβ hκ hdom hpi_int hpi_rng hpi_pos

/-- **Corollary 2** threshold theorem (`lines 1112–1139`): for $\sigma > 0$ and
$0 < \alpha < \beta$ ($\kappa = 1 - \alpha/\beta \in (0, 1)$), there exists $\lambda_0 > 0$ such
that for every $\lambda \in (0, \lambda_0]$, $\gamma_t^* > 1$ on $[0, 1]$ and $\pi \equiv 0$
maximizes both `(obj-1)` and `(obj-2)` over all integrable $\pi : [0, 1] \to [0, 1]$ (strictly
whenever $\int_0^1 \pi(t)\,dt > 0$). -/
theorem corollary2_candid_optimal_small_lambda {α β σ : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (hαβ : α < β) :
    let κ : ℝ := 1 - α / β
    ∃ lam₀ > 0, ∀ lam ∈ Ioc (0 : ℝ) lam₀,
      (∀ t ∈ Icc (0 : ℝ) 1,
        1 < switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam (fun _ ↦ 0) t) ∧
      (∀ pi : ℝ → ℝ, IntervalIntegrable pi volume 0 1 →
        (∀ t ∈ Icc (0 : ℝ) 1, pi t ∈ Icc (0 : ℝ) 1) →
        objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam pi ≤
          objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (fun _ ↦ 0) ∧
        objective1 (fun _ ↦ α) (fun _ ↦ β) σ lam pi ≤
          objective1 (fun _ ↦ α) (fun _ ↦ β) σ lam (fun _ ↦ 0)) ∧
      (∀ pi : ℝ → ℝ, IntervalIntegrable pi volume 0 1 →
        (∀ t ∈ Icc (0 : ℝ) 1, pi t ∈ Icc (0 : ℝ) 1) → (0 < ∫ t in (0 : ℝ)..1, pi t) →
        objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam pi <
          objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (fun _ ↦ 0) ∧
        objective1 (fun _ ↦ α) (fun _ ↦ β) σ lam pi <
          objective1 (fun _ ↦ α) (fun _ ↦ β) σ lam (fun _ ↦ 0)) := by
  intro κ
  have hβ : 0 < β := hα.trans hαβ
  have hκ_pos : 0 < κ := sub_pos.2 ((div_lt_one hβ).2 hαβ)
  have hκ_lt : κ < 1 := sub_lt_self 1 (div_pos hα hβ)
  let f : ℝ → ℝ := fun lam ↦ Real.exp (-lam * discountG σ 1) - κ * (1 + lam)
  have hf_cont : Continuous f :=
    (Real.continuous_exp.comp (continuous_neg.mul continuous_const)).sub
      (continuous_const.mul (continuous_const.add continuous_id))
  have hf0 : 0 < f 0 := by dsimp [f]; simpa using sub_pos.2 hκ_lt
  obtain ⟨r, hr_pos, hr⟩ :=
    Metric.mem_nhds_iff.1 ((hf_cont.tendsto 0).eventually (Ioi_mem_nhds hf0))
  refine ⟨r / 2, half_pos hr_pos, fun lam hlam ↦ ?_⟩
  have h_mem : lam ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hlam.1]
    exact hlam.2.trans_lt (half_lt_self hr_pos)
  have hlt : κ * (1 + lam) < Real.exp (-lam * discountG σ 1) := sub_pos.1 (hr h_mem)
  have hdom := one_lt_switchingCurve_const_zero hσ hlam.1.le hβ hκ_pos rfl hlt
  refine ⟨fun t ht ↦ (hdom t ht).2, fun pi hi hrng ↦ ⟨?_, ?_⟩, fun pi hi hrng hpos ↦ ⟨?_, ?_⟩⟩
  · exact corollary2_candid_optimal_of_switchingCurve_ge_one hσ.le hlam.1.le hβ hκ_pos
      (fun t ht ↦ (hdom t ht).1.le) hi hrng
  · exact corollary2_candid_optimal_of_switchingCurve_ge_one_obj1 hσ.le hlam.1.le hβ hκ_pos rfl
      (fun t ht ↦ (hdom t ht).1.le) hi hrng
  · exact corollary2_candid_strict_optimal_of_switchingCurve_gt_one hσ.le hlam.1.le hβ hκ_pos
      (fun t ht ↦ (hdom t ht).1) hi hrng hpos
  · exact corollary2_candid_strict_optimal_of_switchingCurve_gt_one_obj1 hσ.le hlam.1.le hβ
      hκ_pos rfl (fun t ht ↦ (hdom t ht).1) hi hrng hpos

/-- **Qualitative Corollary** (`lines 470–473`): for small enough $\lambda > 0$, candid
(unconditional) disclosure $\pi \equiv 0$ throughout $[0, 1]$ is optimal for both `(obj-1)` and
`(obj-2)` over all admissible control policies. -/
theorem qualitative_corollary_always_candid {α β σ : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (hαβ : α < β) :
    let κ : ℝ := 1 - α / β
    ∃ lam₀ > 0, ∀ lam ∈ Ioc (0 : ℝ) lam₀, ∀ pi : ℝ → ℝ, IsAdmissibleControl pi →
      objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam pi ≤
        objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (fun _ ↦ 0) ∧
      objective1 (fun _ ↦ α) (fun _ ↦ β) σ lam pi ≤
        objective1 (fun _ ↦ α) (fun _ ↦ β) σ lam (fun _ ↦ 0) := by
  intro κ
  obtain ⟨lam₀, hlam₀, hmain⟩ := corollary2_candid_optimal_small_lambda hσ hα hαβ
  refine ⟨lam₀, hlam₀, fun lam hlam pi hpi ↦ ?_⟩
  rw [isAdmissibleControl_iff] at hpi
  exact (hmain lam hlam).2.1 pi hpi.2.1 hpi.1

end Papers.arxiv_2210_11315
