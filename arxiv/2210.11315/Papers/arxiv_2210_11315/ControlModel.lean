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

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Papers.arxiv_2210_11315.DiscountKernel

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Continuous-Time Disclosure Control Model and Co-State Bounds

This module formalizes the continuous-time optimal control formulation of Sections 3.2–3.4 and
Appendix A of the paper on top of `PaperLib.Optimization.Control.MaximumPrinciple` and
`TauCeti.IsPiecewiseC1On`:

- Post-disclosure piecewise-deterministic equilibrium valuation trajectory (`lines 735–746`),
  rescaled silent-period valuation state $\gamma^\pi(t)$, sparing-throughout baseline
  $\gamma^1(t)$, and equivalent objectives `(obj-1)` and `(obj-2)`.
- Normal Pontryagin Hamiltonian (`Dynamics.pontryaginHamiltonian`), admissible piecewise-continuous
  controls (`Dynamics.IsPiecewiseAdmissibleProcess`), integrating factor $\varphi(t)$, co-state
  variable $\mu(t)$ with $\mu(1) = 0$, and optimal switching curve $\gamma^*(t)$.
- **Proposition 3** ($\mu_t \le 0$) and **Corollary 4** ($|\mu_t| \le (\beta - \alpha)(1 - t)$).

## Main declarations

- `Papers.arxiv_2210_11315.piecewiseDisclosureState`: post-disclosure equilibrium trajectory on
  $(\tau_i, \tau_{i+1})$ solving $\gamma'(t) = -\lambda \gamma(t) h(t - \tau_i)$.
- `Papers.arxiv_2210_11315.controlState`, `Papers.arxiv_2210_11315.sparingState`,
  `Papers.arxiv_2210_11315.objIntegrand1`, `Papers.arxiv_2210_11315.objIntegrand2`,
  `Papers.arxiv_2210_11315.objective1`, `Papers.arxiv_2210_11315.objective2`.
- `Papers.arxiv_2210_11315.disclosureHamiltonian`, `Papers.arxiv_2210_11315.costate`,
  `Papers.arxiv_2210_11315.switchingCurve`, `Papers.arxiv_2210_11315.IsAdmissibleControl`.
- `Papers.arxiv_2210_11315.proposition3_costate_nonpos`,
  `Papers.arxiv_2210_11315.corollary4_costate_bound`.

## Source correspondence

`Kind_of_Silencev-v2-arXiv.tex` (`arXiv:2210.11315v2`):
- Section 3.2 (`lines 735–749`): `piecewiseDisclosureState`, `hasDerivAt_piecewiseDisclosureState`.
- Section 3.3 (`lines 751–809`): `controlState`, `sparingState`, `objIntegrand1`,
  `objIntegrand2`, `objective1`, `objective2`, `objIntegrand1_eq_objIntegrand2`,
  `objective1_eq_objective2`.
- Section 3.4 (`lines 821–867`): `disclosureHamiltonian`, `costate`, `switchingCurve`,
  `hasDerivAt_costate_of_continuousAt`, `switchingCurve_pos`.
- Appendix A (`lines 1745–1796`): `proposition3_costate_nonpos`, `corollary4_costate_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology

namespace Papers.arxiv_2210_11315

/-! ### Piecewise-deterministic trajectory and continuous-time state equation `(cont-eq-π)` -/

/-- Post-disclosure valuation curve between successive public disclosures (`lines 735–746`),
given by $\gamma(t) = \gamma_0 \exp(-\lambda g(t - \tau_0))$ for $t \in [\tau_0, \tau_1]$. -/
def piecewiseDisclosureState (σ lam τ₀ γ₀ t : ℝ) : ℝ :=
  γ₀ * Real.exp (-lam * discountG σ (t - τ₀))

/-- Unfolding lemma for `piecewiseDisclosureState`. -/
theorem piecewiseDisclosureState_def (σ lam τ₀ γ₀ t : ℝ) :
    piecewiseDisclosureState σ lam τ₀ γ₀ t = γ₀ * Real.exp (-lam * discountG σ (t - τ₀)) := by
  rfl

/-- At the disclosure time $t = \tau_0$, `piecewiseDisclosureState` equals $\gamma_0$. -/
@[simp]
theorem piecewiseDisclosureState_start (σ lam τ₀ γ₀ : ℝ) :
    piecewiseDisclosureState σ lam τ₀ γ₀ τ₀ = γ₀ := by
  simp [piecewiseDisclosureState_def]

/-- Post-disclosure ODE (`line 739`): `piecewiseDisclosureState σ lam τ₀ γ₀` satisfies
$\gamma'(t) = -\lambda \gamma(t) h(t - \tau_0)$ everywhere. -/
theorem hasDerivAt_piecewiseDisclosureState (σ lam τ₀ γ₀ t : ℝ) :
    HasDerivAt (piecewiseDisclosureState σ lam τ₀ γ₀)
      (-lam * piecewiseDisclosureState σ lam τ₀ γ₀ t * discountH σ (t - τ₀)) t := by
  have hsub : HasDerivAt (fun s : ℝ ↦ s - τ₀) 1 t := by
    simpa using (hasDerivAt_id t).fun_sub (hasDerivAt_const t τ₀)
  have hg : HasDerivAt (fun s ↦ discountG σ (s - τ₀)) (discountH σ (t - τ₀) * 1) t := by
    simpa only [Function.comp_def] using (hasDerivAt_discountG σ (t - τ₀)).comp t hsub
  have hexp : HasDerivAt (fun s ↦ Real.exp (-lam * discountG σ (s - τ₀)))
      (Real.exp (-lam * discountG σ (t - τ₀)) * (-lam * (discountH σ (t - τ₀) * 1))) t :=
    (hg.const_mul (-lam)).exp
  have hfull : HasDerivAt (fun s ↦ γ₀ * Real.exp (-lam * discountG σ (s - τ₀)))
      (-lam * piecewiseDisclosureState σ lam τ₀ γ₀ t * discountH σ (t - τ₀)) t := by
    refine (hexp.const_mul γ₀).congr_deriv ?_
    rw [piecewiseDisclosureState_def]
    ring
  have heq : piecewiseDisclosureState σ lam τ₀ γ₀ =
      fun s ↦ γ₀ * Real.exp (-lam * discountG σ (s - τ₀)) :=
    funext (piecewiseDisclosureState_def σ lam τ₀ γ₀)
  rwa [← heq] at hfull

/-- Normalized equilibrium valuation trajectory $\gamma^\pi(t) =
\exp(-\lambda \int_0^t \pi(u) h(u)\,du)$ solving `(cont-eq-π)` with $\gamma_0 = 1$
(`lines 761–767`). This coincides with the integrating factor $\varphi(t)$ in Appendix A
(`lines 1752–1755`). -/
def controlState (σ lam : ℝ) (pi : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-lam * ∫ u in (0 : ℝ)..t, pi u * discountH σ u)

/-- Unfolding lemma for `controlState`. -/
theorem controlState_def (σ lam : ℝ) (pi : ℝ → ℝ) (t : ℝ) :
    controlState σ lam pi t = Real.exp (-lam * ∫ u in (0 : ℝ)..t, pi u * discountH σ u) := by
  rfl

/-- Initial normalization $\gamma^\pi(0) = 1$ (`line 767`). -/
@[simp]
theorem controlState_zero (σ lam : ℝ) (pi : ℝ → ℝ) :
    controlState σ lam pi 0 = 1 := by
  simp [controlState_def]

/-- Strict positivity $\gamma^\pi(t) > 0$. -/
theorem controlState_pos (σ lam : ℝ) (pi : ℝ → ℝ) (t : ℝ) :
    0 < controlState σ lam pi t := by
  rw [controlState_def]
  exact Real.exp_pos _

/-- Sparing-throughout baseline valuation $\gamma^1(t) = e^{-\lambda g(t)}$ (`lines 769–775`). -/
def sparingState (σ lam t : ℝ) : ℝ :=
  Real.exp (-lam * discountG σ t)

/-- Unfolding lemma for `sparingState`. -/
theorem sparingState_def (σ lam t : ℝ) :
    sparingState σ lam t = Real.exp (-lam * discountG σ t) := by
  rfl

/-- At $t = 0$, $\gamma^1(0) = 1$. -/
@[simp]
theorem sparingState_zero (σ lam : ℝ) :
    sparingState σ lam 0 = 1 := by
  simp [sparingState_def]

/-- Strict positivity $\gamma^1(t) > 0$. -/
theorem sparingState_pos (σ lam t : ℝ) :
    0 < sparingState σ lam t := by
  rw [sparingState_def]
  exact Real.exp_pos _

/-- Equivalence between `sparingState` and `controlState` for $\pi \equiv 1$. -/
theorem sparingState_eq_controlState_one (σ lam t : ℝ) :
    sparingState σ lam t = controlState σ lam (fun _ ↦ 1) t := by
  rw [sparingState_def, controlState_def, discountG_def]
  simp only [one_mul]

/-- When $\pi \equiv 0$ (always candid), `controlState` is identically $1$. -/
@[simp]
theorem controlState_const_zero (σ lam t : ℝ) :
    controlState σ lam (fun _ ↦ 0) t = 1 := by
  simp [controlState_def]

/-- Derivative of `sparingState σ lam` everywhere: $(\gamma^1)'(t) = -\lambda \gamma^1(t) h(t)$. -/
theorem hasDerivAt_sparingState (σ lam t : ℝ) :
    HasDerivAt (sparingState σ lam) (-lam * sparingState σ lam t * discountH σ t) t := by
  have heq : sparingState σ lam = fun s ↦ Real.exp (-lam * discountG σ s) :=
    funext (sparingState_def σ lam)
  have hd : HasDerivAt (fun s ↦ Real.exp (-lam * discountG σ s))
      (-lam * sparingState σ lam t * discountH σ t) t := by
    refine ((hasDerivAt_discountG σ t).const_mul (-lam)).exp.congr_deriv ?_
    rw [sparingState_def]
    ring
  rwa [← heq] at hd

/-- Transition ratio $\gamma^\pi(s) / \gamma^\pi(t) = \exp(-\lambda \int_t^s \pi(u) h(u)\,du)$
on $[0, 1]$ (`lines 1758–1760`). -/
theorem controlState_div_controlState (σ lam : ℝ) {pi : ℝ → ℝ}
    (hpi_int : IntervalIntegrable pi volume 0 1) {t s : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    controlState σ lam pi s / controlState σ lam pi t =
      Real.exp (-lam * ∫ u in t..s, pi u * discountH σ u) := by
  have hint : IntervalIntegrable (fun u ↦ pi u * discountH σ u) volume 0 1 :=
    hpi_int.mul_continuousOn
      (by rw [uIcc_of_le zero_le_one]; exact (continuous_discountH σ).continuousOn)
  have ht_int : IntervalIntegrable (fun u ↦ pi u * discountH σ u) volume 0 t :=
    hint.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right ht.2)
  have hs_int : IntervalIntegrable (fun u ↦ pi u * discountH σ u) volume 0 s :=
    hint.mono_set (by
      rw [uIcc_of_le hs.1, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right hs.2)
  have hdiff : (∫ u in (0 : ℝ)..s, pi u * discountH σ u) -
      (∫ u in (0 : ℝ)..t, pi u * discountH σ u) = ∫ u in t..s, pi u * discountH σ u :=
    intervalIntegral.integral_interval_sub_left hs_int ht_int
  rw [controlState_def, controlState_def, ← Real.exp_sub, ← hdiff]
  congr 1
  ring

/-- Upper bound $\gamma^\pi(t) \le 1$ and lower bound $\gamma^1(t) \le \gamma^\pi(t)$ on
$[0, 1]$ (`lines 788, 1756–1761`) for any integrable control taking values in $[0, 1]$. -/
theorem sparingState_le_controlState_and_le_one {σ lam : ℝ} (hσ : 0 ≤ σ) (hlam : 0 ≤ lam)
    {pi : ℝ → ℝ} (hpi_int : IntervalIntegrable pi volume 0 1)
    (hpi_rng : ∀ u ∈ Icc (0 : ℝ) 1, pi u ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    sparingState σ lam t ≤ controlState σ lam pi t ∧ controlState σ lam pi t ≤ 1 := by
  have hint : IntervalIntegrable (fun u ↦ pi u * discountH σ u) volume 0 1 :=
    hpi_int.mul_continuousOn
      (by rw [uIcc_of_le zero_le_one]; exact (continuous_discountH σ).continuousOn)
  have hint_prod : IntervalIntegrable (fun u ↦ pi u * discountH σ u) volume 0 t :=
    hint.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right ht.2)
  have hint_h : IntervalIntegrable (discountH σ) volume 0 t :=
    (continuous_discountH σ).intervalIntegrable 0 t
  have hnonneg : 0 ≤ ∫ u in (0 : ℝ)..t, pi u * discountH σ u :=
    intervalIntegral.integral_nonneg ht.1 fun u hu ↦
      mul_nonneg (hpi_rng u ⟨hu.1, hu.2.trans ht.2⟩).1 (discountH_nonneg hσ (hu.2.trans ht.2))
  have hle_g : ∫ u in (0 : ℝ)..t, pi u * discountH σ u ≤ discountG σ t := by
    rw [discountG_def]
    exact intervalIntegral.integral_mono_on ht.1 hint_prod hint_h fun u hu ↦
      mul_le_of_le_one_left (discountH_nonneg hσ (hu.2.trans ht.2))
        (hpi_rng u ⟨hu.1, hu.2.trans ht.2⟩).2
  rw [sparingState_def, controlState_def]
  constructor
  · exact Real.exp_le_exp.2 (by nlinarith)
  · exact Real.exp_le_one_iff.2 (by nlinarith)

/-- Antitonicity of `controlState` (and the integrating factor $\varphi$) on $[0, 1]$
(`lines 1756–1761`). -/
theorem antitoneOn_controlState {σ lam : ℝ} (hσ : 0 ≤ σ) (hlam : 0 ≤ lam)
    {pi : ℝ → ℝ} (hpi_int : IntervalIntegrable pi volume 0 1)
    (hpi_nonneg : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ pi u) :
    AntitoneOn (controlState σ lam pi) (Icc 0 1) := by
  intro a ha b hb hab
  have hdiv := controlState_div_controlState σ lam hpi_int ha hb
  have hpos : 0 ≤ ∫ u in a..b, pi u * discountH σ u :=
    intervalIntegral.integral_nonneg hab fun u hu ↦
      mul_nonneg (hpi_nonneg u ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩)
        (discountH_nonneg hσ (hu.2.trans hb.2))
  have hle : controlState σ lam pi b / controlState σ lam pi a ≤ 1 := by
    rw [hdiv, Real.exp_le_one_iff]
    nlinarith
  exact (div_le_one (controlState_pos σ lam pi a)).1 hle

/-- Continuity of `controlState σ lam pi` on $[0, 1]$ for any interval-integrable $\pi$. -/
theorem continuousOn_controlState {σ lam : ℝ} {pi : ℝ → ℝ}
    (hpi_int : IntervalIntegrable pi volume 0 1) :
    ContinuousOn (controlState σ lam pi) (Icc 0 1) := by
  have hint : IntervalIntegrable (fun u ↦ pi u * discountH σ u) volume 0 1 :=
    hpi_int.mul_continuousOn
      (by rw [uIcc_of_le zero_le_one]; exact (continuous_discountH σ).continuousOn)
  have hint_cont : ContinuousOn (fun t ↦ ∫ u in (0 : ℝ)..t, pi u * discountH σ u) (Icc 0 1) := by
    have hcont : ContinuousOn (fun t ↦ ∫ u in (0 : ℝ)..t, pi u * discountH σ u) (uIcc 0 1) :=
      intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
    rwa [uIcc_of_le zero_le_one] at hcont
  have heq : controlState σ lam pi =
      fun t ↦ Real.exp (-lam * ∫ u in (0 : ℝ)..t, pi u * discountH σ u) :=
    funext (controlState_def σ lam pi)
  rw [heq]
  exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hint_cont)

private lemma stronglyMeasurableAtFilter_Icc {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    StronglyMeasurableAtFilter f (𝓝 t) volume :=
  ⟨Icc 0 1, Icc_mem_nhds ht.1 ht.2, by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    exact hf.1.aestronglyMeasurable⟩

/-- Pointwise differentiability of `controlState` at any interior point $t \in (0, 1)$ where $\pi$
is continuous (`line 762`): $(\gamma^\pi)'(t) = -\lambda \gamma^\pi(t) \pi(t) h(t)$. -/
theorem hasDerivAt_controlState_of_continuousAt {σ lam : ℝ} {pi : ℝ → ℝ}
    (hpi_int : IntervalIntegrable pi volume 0 1)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hpi_cont : ContinuousAt pi t) :
    HasDerivAt (controlState σ lam pi)
      (-lam * controlState σ lam pi t * pi t * discountH σ t) t := by
  have hint : IntervalIntegrable (fun u ↦ pi u * discountH σ u) volume 0 1 :=
    hpi_int.mul_continuousOn
      (by rw [uIcc_of_le zero_le_one]; exact (continuous_discountH σ).continuousOn)
  have hint_t : IntervalIntegrable (fun u ↦ pi u * discountH σ u) volume 0 t :=
    hint.mono_set (by
      rw [uIcc_of_le ht.1.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right ht.2.le)
  have hmeas := stronglyMeasurableAtFilter_Icc hint ht
  have hcont_t : ContinuousAt (fun u ↦ pi u * discountH σ u) t :=
    hpi_cont.mul (continuous_discountH σ).continuousAt
  have hd_int := intervalIntegral.integral_hasDerivAt_right hint_t hmeas hcont_t
  have hd_exp := (hd_int.const_mul (-lam)).exp
  have hd_full : HasDerivAt
      (fun s ↦ Real.exp (-lam * ∫ u in (0 : ℝ)..s, pi u * discountH σ u))
      (-lam * controlState σ lam pi t * pi t * discountH σ t) t := by
    refine hd_exp.congr_deriv ?_
    rw [controlState_def]
    ring
  have heq : controlState σ lam pi =
      fun s ↦ Real.exp (-lam * ∫ u in (0 : ℝ)..s, pi u * discountH σ u) :=
    funext (controlState_def σ lam pi)
  rwa [← heq] at hd_full

/-! ### Objectives `(obj-1)`, `(obj-2)`, Hamiltonian, co-state, and switching curve -/

/-- Instantaneous integrand of objective `(obj-1)` (`lines 779–780`):
$(1 - \pi_t)\bigl(\alpha_t \gamma_t - \beta_t (\gamma_t - \gamma_t^1)\bigr)$. -/
def objIntegrand1 (α β : ℝ → ℝ) (σ lam : ℝ) (pi : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 - pi t) * (α t * controlState σ lam pi t -
    β t * (controlState σ lam pi t - sparingState σ lam t))

/-- Unfolding lemma for `objIntegrand1`. -/
theorem objIntegrand1_def (α β : ℝ → ℝ) (σ lam : ℝ) (pi : ℝ → ℝ) (t : ℝ) :
    objIntegrand1 α β σ lam pi t =
      (1 - pi t) * (α t * controlState σ lam pi t -
        β t * (controlState σ lam pi t - sparingState σ lam t)) := by
  rfl

/-- Instantaneous integrand of objective `(obj-2)` (`lines 796–798`):
$(1 - \pi_t) \beta_t (\gamma_t^1 - \kappa_t \gamma_t)$. -/
def objIntegrand2 (β κ : ℝ → ℝ) (σ lam : ℝ) (pi : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 - pi t) * β t * (sparingState σ lam t - κ t * controlState σ lam pi t)

/-- Unfolding lemma for `objIntegrand2`. -/
theorem objIntegrand2_def (β κ : ℝ → ℝ) (σ lam : ℝ) (pi : ℝ → ℝ) (t : ℝ) :
    objIntegrand2 β κ σ lam pi t =
      (1 - pi t) * β t * (sparingState σ lam t - κ t * controlState σ lam pi t) := by
  rfl

/-- Objective functional `(obj-1)` (`line 779`). -/
def objective1 (α β : ℝ → ℝ) (σ lam : ℝ) (pi : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, objIntegrand1 α β σ lam pi t

/-- Unfolding lemma for `objective1`. -/
theorem objective1_def (α β : ℝ → ℝ) (σ lam : ℝ) (pi : ℝ → ℝ) :
    objective1 α β σ lam pi = ∫ t in (0 : ℝ)..1, objIntegrand1 α β σ lam pi t := by
  rfl

/-- Objective functional `(obj-2)` (`line 796`). -/
def objective2 (β κ : ℝ → ℝ) (σ lam : ℝ) (pi : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, objIntegrand2 β κ σ lam pi t

/-- Unfolding lemma for `objective2`. -/
theorem objective2_def (β κ : ℝ → ℝ) (σ lam : ℝ) (pi : ℝ → ℝ) :
    objective2 β κ σ lam pi = ∫ t in (0 : ℝ)..1, objIntegrand2 β κ σ lam pi t := by
  rfl

/-- Pointwise identity between `(obj-1)` and `(obj-2)` integrands when
$\kappa_t = 1 - \alpha_t / \beta_t$ (`lines 794–798`). -/
theorem objIntegrand1_eq_objIntegrand2 {α β κ : ℝ → ℝ} (σ lam : ℝ) (pi : ℝ → ℝ) {t : ℝ}
    (hβ : β t ≠ 0) (hκ : κ t = 1 - α t / β t) :
    objIntegrand1 α β σ lam pi t = objIntegrand2 β κ σ lam pi t := by
  rw [objIntegrand1_def, objIntegrand2_def, hκ]
  field_simp [hβ]
  ring

/-- Equality of `(obj-1)` and `(obj-2)` (`lines 779–798`). -/
theorem objective1_eq_objective2 {α β κ : ℝ → ℝ} (σ lam : ℝ) (pi : ℝ → ℝ)
    (hβ : ∀ t ∈ Icc (0 : ℝ) 1, β t ≠ 0) (hκ : ∀ t ∈ Icc (0 : ℝ) 1, κ t = 1 - α t / β t) :
    objective1 α β σ lam pi = objective2 β κ σ lam pi := by
  rw [objective1_def, objective2_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  exact objIntegrand1_eq_objIntegrand2 σ lam pi (hβ t ht) (hκ t ht)

/-- The control Hamiltonian (`lines 826–830`) expressed directly via
`Dynamics.pontryaginHamiltonian` from `PaperLib.Optimization.Control.MaximumPrinciple.Basic`. -/
def disclosureHamiltonian (β κ : ℝ → ℝ) (σ lam t γ pi μ : ℝ) : ℝ :=
  Dynamics.pontryaginHamiltonian
    (fun s x u ↦ -lam * x * u * discountH σ s)
    (fun s x u ↦ (1 - u) * β s * (sparingState σ lam s - κ s * x))
    t γ μ pi

/-- Unfolding lemma for `disclosureHamiltonian`. -/
theorem disclosureHamiltonian_def (β κ : ℝ → ℝ) (σ lam t γ pi μ : ℝ) :
    disclosureHamiltonian β κ σ lam t γ pi μ =
      (1 - pi) * β t * (sparingState σ lam t - κ t * γ) +
        μ * (-lam * γ * pi * discountH σ t) := by
  rw [disclosureHamiltonian, Dynamics.pontryaginHamiltonian_apply]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Linear-in-control decomposition of `disclosureHamiltonian` (`lines 848–850`):
$$\mathcal{H}(\gamma, \pi, \mu) = \beta_t(\gamma_t^1 - \kappa_t \gamma) -
  \pi \beta_t \bigl(\gamma_t^1 - \kappa_t \gamma + \mu \lambda \gamma h(t) / \beta_t\bigr).$$ -/
theorem disclosureHamiltonian_eq (β κ : ℝ → ℝ) (σ lam t γ pi μ : ℝ) (hβ : β t ≠ 0) :
    disclosureHamiltonian β κ σ lam t γ pi μ =
      β t * (sparingState σ lam t - κ t * γ) -
        pi * (β t * (sparingState σ lam t - κ t * γ + μ * lam * γ * discountH σ t / β t)) := by
  rw [disclosureHamiltonian_def]
  field_simp [hβ]
  ring

/-- The co-state trajectory $\mu_t = -\varphi(t)^{-1} \int_t^1 \varphi(s)(\beta_s - \alpha_s)
(1 - \pi_s)\,ds$ solving $\mu_t' = (\beta_t - \alpha_t)(1 - \pi_t) + \mu_t \pi_t \lambda h(t)$
with terminal condition $\mu_1 = 0$ (`lines 834–836, 1768–1775`). -/
def costate (α β : ℝ → ℝ) (σ lam : ℝ) (pi : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(controlState σ lam pi t)⁻¹ *
    ∫ s in t..1, controlState σ lam pi s * (β s - α s) * (1 - pi s)

/-- Unfolding lemma for `costate`. -/
theorem costate_def (α β : ℝ → ℝ) (σ lam : ℝ) (pi : ℝ → ℝ) (t : ℝ) :
    costate α β σ lam pi t =
      -(controlState σ lam pi t)⁻¹ *
        ∫ s in t..1, controlState σ lam pi s * (β s - α s) * (1 - pi s) := by
  rfl

/-- Terminal boundary condition $\mu_1 = 0$ (`line 836`). -/
@[simp]
theorem costate_one (α β : ℝ → ℝ) (σ lam : ℝ) (pi : ℝ → ℝ) :
    costate α β σ lam pi 1 = 0 := by
  simp [costate_def]

/-- Equivalent expression of `costate` in terms of $(\beta, \kappa)$ when
$\alpha_s = \beta_s(1 - \kappa_s)$. -/
theorem costate_eq_of_kappa {α β κ : ℝ → ℝ} (σ lam : ℝ) (pi : ℝ → ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hκ : ∀ s ∈ Icc (0 : ℝ) 1, β s - α s = β s * κ s) :
    costate α β σ lam pi t =
      -(controlState σ lam pi t)⁻¹ *
        ∫ s in t..1, controlState σ lam pi s * (β s * κ s) * (1 - pi s) := by
  rw [costate_def]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.2] at hs
  rw [hκ s ⟨ht.1.trans hs.1, hs.2⟩]

private lemma costate_integrand_integrable {α β : ℝ → ℝ} (σ lam : ℝ) {pi : ℝ → ℝ}
    (hα : ContinuousOn α (Icc 0 1)) (hβ : ContinuousOn β (Icc 0 1))
    (hpi_int : IntervalIntegrable pi volume 0 1) :
    IntervalIntegrable (fun s ↦ controlState σ lam pi s * (β s - α s) * (1 - pi s)) volume 0 1 := by
  have hγ_cont : ContinuousOn (controlState σ lam pi) (Icc 0 1) :=
    continuousOn_controlState hpi_int
  have hcont : ContinuousOn (fun s ↦ controlState σ lam pi s * (β s - α s)) (Icc 0 1) :=
    hγ_cont.mul (hβ.sub hα)
  have h1pi : IntervalIntegrable (fun s ↦ 1 - pi s) volume 0 1 :=
    intervalIntegrable_const.sub hpi_int
  have hm := h1pi.continuousOn_mul (by rwa [uIcc_of_le zero_le_one])
  exact hm.congr fun s _ ↦ by ring

/-- Continuity of `costate` on $[0, 1]$ (`line 831`). -/
theorem continuousOn_costate {α β : ℝ → ℝ} {σ lam : ℝ} {pi : ℝ → ℝ}
    (hα : ContinuousOn α (Icc 0 1)) (hβ : ContinuousOn β (Icc 0 1))
    (hpi_int : IntervalIntegrable pi volume 0 1) :
    ContinuousOn (costate α β σ lam pi) (Icc 0 1) := by
  have hγ_cont : ContinuousOn (controlState σ lam pi) (Icc 0 1) :=
    continuousOn_controlState hpi_int
  have hf_int := costate_integrand_integrable σ lam hα hβ hpi_int
  have hint_cont : ContinuousOn
      (fun t ↦ ∫ s in t..1, controlState σ lam pi s * (β s - α s) * (1 - pi s)) (Icc 0 1) := by
    have hcont1 : ContinuousOn
        (fun t ↦ ∫ s in (1 : ℝ)..t, controlState σ lam pi s * (β s - α s) * (1 - pi s))
        (uIcc 0 1) :=
      intervalIntegral.continuousOn_primitive_interval' hf_int right_mem_uIcc
    rw [uIcc_of_le zero_le_one] at hcont1
    refine hcont1.neg.congr fun t _ ↦ ?_
    simp only [Pi.neg_apply]
    rw [intervalIntegral.integral_symm 1 t]
  have hinv_cont : ContinuousOn (fun t ↦ -(controlState σ lam pi t)⁻¹) (Icc 0 1) :=
    (hγ_cont.inv₀ fun t _ ↦ (controlState_pos σ lam pi t).ne').neg
  have heq : costate α β σ lam pi = fun t ↦ -(controlState σ lam pi t)⁻¹ *
      ∫ s in t..1, controlState σ lam pi s * (β s - α s) * (1 - pi s) :=
    funext (costate_def α β σ lam pi)
  rw [heq]
  exact hinv_cont.mul hint_cont

/-- Pointwise differential equation for `costate` at any interior continuity point $t \in (0, 1)$
of $\pi$ (`lines 834–836`):
$$\mu'(t) = (\beta(t) - \alpha(t))(1 - \pi(t)) + \mu(t) \pi(t) \lambda h(t).$$ -/
theorem hasDerivAt_costate_of_continuousAt {α β : ℝ → ℝ} {σ lam : ℝ} {pi : ℝ → ℝ}
    (hα : ContinuousOn α (Icc 0 1)) (hβ : ContinuousOn β (Icc 0 1))
    (hpi_int : IntervalIntegrable pi volume 0 1)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hpi_cont : ContinuousAt pi t) :
    HasDerivAt (costate α β σ lam pi)
      ((β t - α t) * (1 - pi t) + costate α β σ lam pi t * pi t * lam * discountH σ t) t := by
  have hf_int := costate_integrand_integrable σ lam hα hβ hpi_int
  have hγ_deriv := hasDerivAt_controlState_of_continuousAt (σ := σ) (lam := lam) hpi_int ht hpi_cont
  have hγ_inv_deriv := (hγ_deriv.inv (controlState_pos σ lam pi t).ne').neg
  have hint_deriv : HasDerivAt
      (fun s ↦ ∫ u in s..1, controlState σ lam pi u * (β u - α u) * (1 - pi u))
      (-(controlState σ lam pi t * (β t - α t) * (1 - pi t))) t := by
    have h1 : HasDerivAt
        (fun s ↦ ∫ u in (1 : ℝ)..s, controlState σ lam pi u * (β u - α u) * (1 - pi u))
        (controlState σ lam pi t * (β t - α t) * (1 - pi t)) t := by
      have hf_1t : IntervalIntegrable
          (fun u ↦ controlState σ lam pi u * (β u - α u) * (1 - pi u)) volume 1 t :=
        (hf_int.mono_set (by
          rw [uIcc_of_le ht.2.le, uIcc_of_le zero_le_one]
          exact Icc_subset_Icc_left ht.1.le)).symm
      have hmeas := stronglyMeasurableAtFilter_Icc hf_int ht
      have hα_at : ContinuousAt α t := hα.continuousAt (Icc_mem_nhds ht.1 ht.2)
      have hβ_at : ContinuousAt β t := hβ.continuousAt (Icc_mem_nhds ht.1 ht.2)
      have hcont_at : ContinuousAt
          (fun u ↦ controlState σ lam pi u * (β u - α u) * (1 - pi u)) t :=
        ((hγ_deriv.continuousAt.mul (hβ_at.sub hα_at)).mul (continuousAt_const.sub hpi_cont))
      exact intervalIntegral.integral_hasDerivAt_right hf_1t hmeas hcont_at
    have heq : (fun s ↦ ∫ u in s..1, controlState σ lam pi u * (β u - α u) * (1 - pi u)) =
        fun s ↦ -(∫ u in (1 : ℝ)..s, controlState σ lam pi u * (β u - α u) * (1 - pi u)) := by
      ext s; exact intervalIntegral.integral_symm 1 s
    rw [heq]
    exact h1.neg
  have hprod := hγ_inv_deriv.fun_mul hint_deriv
  have hprod_full : HasDerivAt
      (fun s ↦ -(controlState σ lam pi s)⁻¹ *
        ∫ u in s..1, controlState σ lam pi u * (β u - α u) * (1 - pi u))
      ((β t - α t) * (1 - pi t) + costate α β σ lam pi t * pi t * lam * discountH σ t) t := by
    refine hprod.congr_deriv ?_
    have hγpos : controlState σ lam pi t ≠ 0 := (controlState_pos σ lam pi t).ne'
    simp only [Pi.neg_apply, Pi.inv_apply]
    rw [costate_def]
    field_simp [hγpos]
    ring
  have heq_μ : costate α β σ lam pi = fun s ↦ -(controlState σ lam pi s)⁻¹ *
      ∫ u in s..1, controlState σ lam pi u * (β u - α u) * (1 - pi u) :=
    funext (costate_def α β σ lam pi)
  rwa [← heq_μ] at hprod_full

/-- The optimal switching curve (`lines 864–867`):
$$\gamma_t^* := \frac{\gamma_t^1}{\kappa_t - \lambda h(t) \mu_t / \beta_t},$$
written directly in terms of $(\alpha, \beta)$ via $\kappa_t = 1 - \alpha_t / \beta_t$. -/
def switchingCurve (α β : ℝ → ℝ) (σ lam : ℝ) (pi : ℝ → ℝ) (t : ℝ) : ℝ :=
  sparingState σ lam t /
    ((1 - α t / β t) - lam * discountH σ t * costate α β σ lam pi t / β t)

/-- Unfolding lemma for `switchingCurve`. -/
theorem switchingCurve_def (α β : ℝ → ℝ) (σ lam : ℝ) (pi : ℝ → ℝ) (t : ℝ) :
    switchingCurve α β σ lam pi t =
      sparingState σ lam t /
        ((1 - α t / β t) - lam * discountH σ t * costate α β σ lam pi t / β t) := by
  rfl

/-- **Proposition 3** (`lines 1745–1777`): when $\alpha_s \le \beta_s$ and $\pi_s \le 1$ on
$[0, 1]$, the co-state is non-positive: $\mu_t \le 0$ for every $t \in [0, 1]$. -/
theorem proposition3_costate_nonpos {α β : ℝ → ℝ} {σ lam : ℝ} {pi : ℝ → ℝ}
    (hαβ : ∀ s ∈ Icc (0 : ℝ) 1, α s ≤ β s)
    (hpi_rng : ∀ s ∈ Icc (0 : ℝ) 1, pi s ≤ 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    costate α β σ lam pi t ≤ 0 := by
  rw [costate_def]
  have hint_nonneg :
      0 ≤ ∫ s in t..1, controlState σ lam pi s * (β s - α s) * (1 - pi s) := by
    refine intervalIntegral.integral_nonneg ht.2 fun s hs ↦ ?_
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨ht.1.trans hs.1, hs.2⟩
    exact mul_nonneg
      (mul_nonneg (controlState_pos σ lam pi s).le (sub_nonneg.2 (hαβ s hs01)))
      (sub_nonneg.2 (hpi_rng s hs01))
  have hinv_pos : 0 < (controlState σ lam pi t)⁻¹ :=
    inv_pos.2 (controlState_pos σ lam pi t)
  nlinarith

/-- Positivity of the denominator in `switchingCurve` (`lines 859–861`) and strict positivity
$\gamma_t^* > 0$ (`line 866`). -/
theorem switchingCurve_pos {α β : ℝ → ℝ} {σ lam : ℝ} {pi : ℝ → ℝ}
    (hσ : 0 ≤ σ) (hlam : 0 ≤ lam)
    (hpi_rng : ∀ s ∈ Icc (0 : ℝ) 1, pi s ≤ 1)
    (hα : ∀ s ∈ Icc (0 : ℝ) 1, α s < β s) (hβ : ∀ s ∈ Icc (0 : ℝ) 1, 0 < β s)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < (1 - α t / β t) - lam * discountH σ t * costate α β σ lam pi t / β t ∧
      0 < switchingCurve α β σ lam pi t := by
  have hμ : costate α β σ lam pi t ≤ 0 :=
    proposition3_costate_nonpos (fun s hs ↦ (hα s hs).le) hpi_rng ht
  have hκ : 0 < 1 - α t / β t := sub_pos.2 ((div_lt_one (hβ t ht)).2 (hα t ht))
  have hh : 0 ≤ discountH σ t := discountH_nonneg hσ ht.2
  have hterm : 0 ≤ -(lam * discountH σ t * costate α β σ lam pi t / β t) := by
    have hmul : lam * discountH σ t * costate α β σ lam pi t ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hlam hh) hμ
    exact neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg hmul (hβ t ht).le)
  have hden : 0 < (1 - α t / β t) - lam * discountH σ t * costate α β σ lam pi t / β t := by
    linarith
  exact ⟨hden, by rw [switchingCurve_def]; exact div_pos (sparingState_pos σ lam t) hden⟩

/-- **Corollary 4** (`lines 1779–1796`): when $\alpha \le \beta$ are constant on $[0, 1]$,
$\sigma \ge 0$, $\lambda \ge 0$, and $0 \le \pi \le 1$, we have
$0 \le -\mu_t \le (\beta - \alpha)(1 - t)$, hence
$|\mu_t| \le (\beta - \alpha)(1 - t) \le \beta - \alpha$. -/
theorem corollary4_costate_bound {α β σ lam : ℝ} {pi : ℝ → ℝ}
    (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (hαβ : α ≤ β)
    (hpi_int : IntervalIntegrable pi volume 0 1)
    (hpi_rng : ∀ s ∈ Icc (0 : ℝ) 1, pi s ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ -costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi t ∧
      |costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi t| ≤ (β - α) * (1 - t) ∧
      |costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi t| ≤ β - α := by
  have hμ : costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi t ≤ 0 :=
    proposition3_costate_nonpos (fun _ _ ↦ hαβ) (fun s hs ↦ (hpi_rng s hs).2) ht
  have hanti := antitoneOn_controlState hσ hlam hpi_int (fun s hs ↦ (hpi_rng s hs).1)
  have hγ_int : IntervalIntegrable
      (fun s ↦ controlState σ lam pi s * (β - α) * (1 - pi s)) volume t 1 := by
    have hfull := costate_integrand_integrable (α := fun _ ↦ α) (β := fun _ ↦ β)
      σ lam continuousOn_const continuousOn_const hpi_int
    exact hfull.mono_set (by
      rw [uIcc_of_le ht.2, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_left ht.1)
  have hbd : ∫ s in t..1, controlState σ lam pi s * (β - α) * (1 - pi s) ≤
      controlState σ lam pi t * ((β - α) * (1 - t)) := by
    have hrhs : controlState σ lam pi t * ((β - α) * (1 - t)) =
        ∫ _ in t..1, controlState σ lam pi t * (β - α) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hrhs]
    refine intervalIntegral.integral_mono_on ht.2 hγ_int intervalIntegrable_const fun s hs ↦ ?_
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨ht.1.trans hs.1, hs.2⟩
    have hφ : controlState σ lam pi s ≤ controlState σ lam pi t := hanti ht hs01 hs.1
    have h1pi : 1 - pi s ≤ 1 := by linarith [(hpi_rng s hs01).1]
    have hmul : controlState σ lam pi s * (β - α) ≤ controlState σ lam pi t * (β - α) :=
      mul_le_mul_of_nonneg_right hφ (sub_nonneg.2 hαβ)
    calc controlState σ lam pi s * (β - α) * (1 - pi s)
        ≤ controlState σ lam pi s * (β - α) * 1 :=
          mul_le_mul_of_nonneg_left h1pi
            (mul_nonneg (controlState_pos σ lam pi s).le (sub_nonneg.2 hαβ))
      _ = controlState σ lam pi s * (β - α) := mul_one _
      _ ≤ controlState σ lam pi t * (β - α) := hmul
  have hneg : -costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi t ≤ (β - α) * (1 - t) := by
    rw [costate_def, neg_mul, neg_neg]
    rw [inv_mul_le_iff₀ (controlState_pos σ lam pi t)]
    linarith [hbd]
  have habs : |costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi t| =
      -costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi t := abs_of_nonpos hμ
  have hle1 : (β - α) * (1 - t) ≤ β - α :=
    mul_le_of_le_one_right (sub_nonneg.2 hαβ) (by linarith [ht.1])
  exact ⟨neg_nonneg.2 hμ, habs ▸ hneg, (habs ▸ hneg).trans hle1⟩

/-! ### Admissible piecewise-continuous controls and link to `PaperLib` Optimal Control -/

/-- Admissibility of a piecewise-continuous control policy $\pi : \mathbb{R} \to [0, 1]$
on $[0, 1]$: values lie in $[0, 1]$ on $[0, 1]$, $\pi$ is interval-integrable on $0..1$, and
$\pi$ is continuous outside a finite switching set $F \subseteq \mathbb{R}$. -/
def IsAdmissibleControl (pi : ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) 1, pi t ∈ Icc (0 : ℝ) 1) ∧
    IntervalIntegrable pi volume 0 1 ∧
    ∃ F : Finset ℝ, ∀ t ∈ Ioo (0 : ℝ) 1 \ (F : Set ℝ), ContinuousAt pi t

/-- Definitional unfolding of `IsAdmissibleControl`. -/
theorem isAdmissibleControl_def (pi : ℝ → ℝ) :
    IsAdmissibleControl pi =
      ((∀ t ∈ Icc (0 : ℝ) 1, pi t ∈ Icc (0 : ℝ) 1) ∧
        IntervalIntegrable pi volume 0 1 ∧
        ∃ F : Finset ℝ, ∀ t ∈ Ioo (0 : ℝ) 1 \ (F : Set ℝ), ContinuousAt pi t) := by
  rfl

/-- Equivalence characterization of `IsAdmissibleControl`. -/
@[simp]
theorem isAdmissibleControl_iff {pi : ℝ → ℝ} :
    IsAdmissibleControl pi ↔
      (∀ t ∈ Icc (0 : ℝ) 1, pi t ∈ Icc (0 : ℝ) 1) ∧
        IntervalIntegrable pi volume 0 1 ∧
        ∃ F : Finset ℝ, ∀ t ∈ Ioo (0 : ℝ) 1 \ (F : Set ℝ), ContinuousAt pi t :=
  Iff.rfl

/-- Every admissible control `IsAdmissibleControl pi` generates a canonical
`Dynamics.IsPiecewiseAdmissibleProcess` on `Ω := Icc 0 1` in `PaperLib` optimal control. -/
theorem IsAdmissibleControl.isPiecewiseAdmissibleProcess {β κ : ℝ → ℝ} {σ lam : ℝ} {pi : ℝ → ℝ}
    (hβ : ContinuousOn β (Icc 0 1)) (hκ : ContinuousOn κ (Icc 0 1))
    (hpi : IsAdmissibleControl pi) :
    Dynamics.IsPiecewiseAdmissibleProcess
      (fun s x u ↦ -lam * x * u * discountH σ s)
      (fun s x u ↦ (1 - u) * β s * (sparingState σ lam s - κ s * x))
      (Icc (0 : ℝ) 1) 0 1 1 (controlState σ lam pi) pi := by
  rw [Dynamics.isPiecewiseAdmissibleProcess_iff]
  obtain ⟨hpi_rng, hpi_int, F, hpi_cont⟩ := hpi
  have hγ_cont : ContinuousOn (controlState σ lam pi) (Icc 0 1) :=
    continuousOn_controlState hpi_int
  have hγh_cont :
      ContinuousOn (fun t ↦ -lam * controlState σ lam pi t * discountH σ t) (Icc 0 1) :=
    ((continuousOn_const.mul hγ_cont).mul (continuous_discountH σ).continuousOn)
  have hf_int : IntervalIntegrable
      (fun t ↦ -lam * controlState σ lam pi t * pi t * discountH σ t) volume 0 1 := by
    have hm := hpi_int.continuousOn_mul (by rwa [uIcc_of_le zero_le_one])
    exact hm.congr fun t _ ↦ by ring
  have h1_cont : ContinuousOn (sparingState σ lam) (Icc 0 1) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_discountG σ))).continuousOn
  have hL_cont : ContinuousOn
      (fun t ↦ β t * (sparingState σ lam t - κ t * controlState σ lam pi t)) (Icc 0 1) :=
    hβ.mul (h1_cont.sub (hκ.mul hγ_cont))
  have h1pi_int : IntervalIntegrable (fun t ↦ 1 - pi t) volume 0 1 :=
    intervalIntegrable_const.sub hpi_int
  have hL_int : IntervalIntegrable
      (fun t ↦ (1 - pi t) * β t * (sparingState σ lam t - κ t * controlState σ lam pi t))
      volume 0 1 := by
    have hm := h1pi_int.continuousOn_mul (by rwa [uIcc_of_le zero_le_one])
    exact hm.congr fun t _ ↦ by ring
  exact ⟨controlState_zero σ lam pi, hγ_cont, hpi_rng, hf_int, hL_int, F,
    fun t ht ↦ hasDerivAt_controlState_of_continuousAt hpi_int ht.1 (hpi_cont t ht)⟩

end Papers.arxiv_2210_11315
