module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuheng Liu, Xiyue Huang, Pavlos
   Protopapas, "Evaluating Error Bound for Physics-Informed Neural Networks on Linear Dynamical
   Systems", arXiv:2207.01114 (v1), https://arxiv.org/abs/2207.01114. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2207_01114.FirstOrder

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Nonconstant Coefficients, Subinterval Partitioning, and Appendix D Bounds

Formalization of Section 4.4 (`section:nonconstant`), Section 4.5 (`section:subintervals`), and
Appendix D (`Examples of dividing domain into subintervals`) of `arXiv:2207.01114v1`, together with
compiling genuine-carrier counterexamples documented in `Papers/arxiv-2207.01114/README.md`
(`## Formalization Notes`).

## Main declarations

- `nonconstAntideriv`, `nonconst_norm_sub_le_integral`,
  `nonconst_abs_error_le_of_eventually_nonneg`, `nonconst_abs_error_isBigO`,
  `nonconstPhi`, `nonconst_phi_bound_of_t₀_zero`: Section 4.4 error bounds for first-order linear
  ODEs with time-dependent coefficients `u' + (p(t) + i q(t)) u = f(t)`.
- `IsPartitionOf`, `firstOrder_subinterval_bound`, `firstOrder_subinterval_tendsto_integral`:
  Section 4.5 domain partitioning into subintervals with local residual bounds and mesh-refinement
  convergence to the weighted residual integral.
- `secondOrderGreenKernel`, `secondOrder_fubini_error_bound`, `secondOrder_subinterval_bound`,
  `secondOrder_subinterval_tendsto_integral`: Appendix D.1 second-order Fubini kernel and
  subinterval bounds.
- `jordan3_component3_bound`, `jordan3_component2_bound`, `jordan3_component1_bound`,
  `jordanSubintervalKernel`, `jordanKernel_subinterval_bound`: Appendix D.2 length-3 Jordan chain
  and general `k`-th Jordan kernel subinterval bounds.
- `errata_nonconstant_proof_t0_nonzero_counterexample`,
  `errata_secondOrder_t0_nonzero_counterexample`,
  `errata_jordanErrHSum_typo_counterexample`: genuine-carrier counterexamples.

## Source correspondence

- `section:nonconstant` (`eq:nonconstant-1st-order` through `eq:nonconstant-bound`) in
  `main.tex`.
- `section:subintervals` (`eq:1st-order-abs` subinterval limit) in
  `main.tex`.
- Appendix D (`eq:2nd-order-without-residual` through `eq:system-single-interval`) in
  `main.tex`.

## Implementation notes

Section 4.4's intermediate proof steps (`main.tex:416-434`) implicitly assume `t₀ = 0`; we prove
the main proposition `nonconst_abs_error_isBigO` for arbitrary `t₀ : ℝ`, formalize
`main.tex:416-434` in the valid `t₀ = 0` regime (`nonconst_phi_bound_of_t₀_zero`), and exhibit
explicit counterexamples for `t₀ ≠ 0` and for the omitted `- t₀` / summation typos in
`main.tex:272, 315`. See `Papers/arxiv-2207.01114/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2207_01114

open Complex MeasureTheory Filter Asymptotics
open scoped Topology intervalIntegral

section NonconstantCoefficients

/-- Antiderivative `P(t) = ∫ τ in t₀..t, g(τ)` on `[t₀, t]`. -/
noncomputable def nonconstAntideriv (g : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  ∫ τ in t₀..t, g τ

theorem nonconstAntideriv_def (g : ℝ → ℝ) (t₀ t : ℝ) :
    nonconstAntideriv g t₀ t = ∫ τ in t₀..t, g τ := by rfl

@[simp]
theorem nonconstAntideriv_at_t₀ (g : ℝ → ℝ) (t₀ : ℝ) :
    nonconstAntideriv g t₀ t₀ = 0 := by
  simp [nonconstAntideriv_def]

/-- Fundamental theorem of calculus for `nonconstAntideriv` when `g` is continuous. -/
theorem hasDerivAt_nonconstAntideriv {g : ℝ → ℝ} (hg : Continuous g) (t₀ t : ℝ) :
    HasDerivAt (nonconstAntideriv g t₀) (g t) t := by
  have hfun : nonconstAntideriv g t₀ = fun s ↦ ∫ τ in t₀..s, g τ := rfl
  rw [hfun]
  exact intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable t₀ t)
    (hg.stronglyMeasurableAtFilter volume (𝓝 t)) hg.continuousAt

/-- Continuity of `nonconstAntideriv g t₀` when `g` is continuous. -/
theorem continuous_nonconstAntideriv {g : ℝ → ℝ} (hg : Continuous g) (t₀ : ℝ) :
    Continuous (nonconstAntideriv g t₀) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_nonconstAntideriv hg t₀ t).continuousAt

/-- Difference of `nonconstAntideriv` values is the subinterval integral. -/
theorem nonconstAntideriv_sub_eq {g : ℝ → ℝ} (hg : Continuous g) (t₀ t₁ t₂ : ℝ) :
    nonconstAntideriv g t₀ t₂ - nonconstAntideriv g t₀ t₁ = ∫ τ in t₁..t₂, g τ := by
  rw [nonconstAntideriv_def, nonconstAntideriv_def,
    ← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable t₀ t₁)
      (hg.intervalIntegrable t₁ t₂)]
  ring

/-- Monotonicity of `nonconstAntideriv g t₀` on `[t', ∞)` when `g ≥ 0` on `[t', ∞)`. -/
theorem nonconstAntideriv_monotone_of_nonneg {g : ℝ → ℝ} (hg : Continuous g) {t' : ℝ}
    (hnonneg : ∀ τ, t' ≤ τ → 0 ≤ g τ) (t₀ : ℝ) {t₁ t₂ : ℝ} (ht₁ : t' ≤ t₁) (h12 : t₁ ≤ t₂) :
    nonconstAntideriv g t₀ t₁ ≤ nonconstAntideriv g t₀ t₂ := by
  have hsub := nonconstAntideriv_sub_eq hg t₀ t₁ t₂
  have hint_nonneg : 0 ≤ ∫ τ in t₁..t₂, g τ :=
    intervalIntegral.integral_nonneg h12 fun τ hτ ↦ hnonneg τ (ht₁.trans hτ.1)
  linarith

/-- Generic integrating-factor error bound for first-order linear ODEs with nonconstant
coefficients `u' + (p(t) + i q(t)) u = f(t)`. -/
theorem nonconst_norm_sub_le_integral {t₀ t ε : ℝ} (ht : t₀ ≤ t)
    {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q)
    {u u' uStar uStar' f : ℝ → ℂ}
    (hu_cont : ContinuousOn u (Set.Icc t₀ t))
    (huStar_cont : ContinuousOn uStar (Set.Icc t₀ t))
    (hu : ∀ τ ∈ Set.Ioo t₀ t, HasDerivAt u (u' τ) τ)
    (huStar : ∀ τ ∈ Set.Ioo t₀ t, HasDerivAt uStar (uStar' τ) τ)
    (hsol : ∀ τ ∈ Set.Ioo t₀ t,
      uStar' τ + ((p τ : ℂ) + Complex.I * (q τ : ℂ)) * uStar τ = f τ)
    (hic : u t₀ = uStar t₀)
    (hres : ∀ τ ∈ Set.Ioc t₀ t,
      ‖u' τ + ((p τ : ℂ) + Complex.I * (q τ : ℂ)) * u τ - f τ‖ ≤ ε)
    (hint : IntervalIntegrable
      (fun τ ↦ Complex.exp ((nonconstAntideriv p t₀ τ : ℂ) +
          Complex.I * (nonconstAntideriv q t₀ τ : ℂ)) *
        (u' τ + ((p τ : ℂ) + Complex.I * (q τ : ℂ)) * u τ - f τ)) volume t₀ t) :
    ‖u t - uStar t‖ ≤
      ε * Real.exp (-nonconstAntideriv p t₀ t) *
        ∫ τ in t₀..t, Real.exp (nonconstAntideriv p t₀ τ) := by
  have hB_int : IntervalIntegrable
      (fun τ ↦ Real.exp (nonconstAntideriv p t₀ τ) * ε) volume t₀ t :=
    ((Real.continuous_exp.comp (continuous_nonconstAntideriv hp t₀)).mul
      continuous_const).intervalIntegrable t₀ t
  have h := norm_sub_le_integratingFactor_nonconst ht
    (continuous_nonconstAntideriv hp t₀).continuousOn
    (continuous_nonconstAntideriv hq t₀).continuousOn hu_cont huStar_cont
    (fun τ _ ↦ hasDerivAt_nonconstAntideriv hp t₀ τ)
    (fun τ _ ↦ hasDerivAt_nonconstAntideriv hq t₀ τ)
    hu huStar hsol hic hres hint hB_int
  rw [intervalIntegral.integral_mul_const] at h; linarith

/-- Key integral estimate when `p(τ) ≥ 0` for all `τ ≥ t' ≥ t₀`: for `t ≥ t'`,
`exp(-P(t)) ∫_{t₀}^t exp(P(τ)) dτ ≤ exp(-P(t')) ∫_{t₀}^{t'} exp(P(τ)) dτ + (t - t')`. -/
theorem nonconst_abs_error_le_of_eventually_nonneg {p : ℝ → ℝ} (hp : Continuous p)
    {t₀ t' t : ℝ} (ht₀' : t₀ ≤ t') (ht' : t' ≤ t)
    (hnonneg : ∀ τ, t' ≤ τ → 0 ≤ p τ) :
    Real.exp (-nonconstAntideriv p t₀ t) *
        (∫ τ in t₀..t, Real.exp (nonconstAntideriv p t₀ τ)) ≤
      Real.exp (-nonconstAntideriv p t₀ t') *
        (∫ τ in t₀..t', Real.exp (nonconstAntideriv p t₀ τ)) + (t - t') := by
  set P := nonconstAntideriv p t₀
  have hexpP : Continuous (fun τ ↦ Real.exp (P τ)) :=
    Real.continuous_exp.comp (continuous_nonconstAntideriv hp t₀)
  have hsplit : ∫ τ in t₀..t, Real.exp (P τ) =
      (∫ τ in t₀..t', Real.exp (P τ)) + ∫ τ in t'..t, Real.exp (P τ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hexpP.intervalIntegrable t₀ t') (hexpP.intervalIntegrable t' t)).symm
  have hPt' : P t' ≤ P t := nonconstAntideriv_monotone_of_nonneg hp hnonneg t₀ le_rfl ht'
  have hhead_nonneg : 0 ≤ ∫ τ in t₀..t', Real.exp (P τ) :=
    intervalIntegral.integral_nonneg ht₀' fun τ _ ↦ (Real.exp_pos _).le
  have hhead : Real.exp (-P t) * (∫ τ in t₀..t', Real.exp (P τ)) ≤
      Real.exp (-P t') * (∫ τ in t₀..t', Real.exp (P τ)) :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hPt')) hhead_nonneg
  have htail_int : ∫ τ in t'..t, Real.exp (P τ) ≤ (t - t') * Real.exp (P t) := by
    have hint := intervalIntegral.integral_mono_on ht' (hexpP.intervalIntegrable t' t)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ Real.exp (P t)) volume t' t)
      fun τ hτ ↦
        Real.exp_le_exp.mpr (nonconstAntideriv_monotone_of_nonneg hp hnonneg t₀ hτ.1 hτ.2)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hint
  have htail : Real.exp (-P t) * (∫ τ in t'..t, Real.exp (P τ)) ≤ t - t' := by
    have h1 := mul_le_mul_of_nonneg_left htail_int (Real.exp_pos (-P t)).le
    have h2 : Real.exp (-P t) * Real.exp (P t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith
  rw [hsplit, mul_add]
  exact add_le_add hhead htail

/-- Asymptotic nonconstant-coefficient first-order error bound valid for any initial time
`t₀ : ℝ`: if `p(τ) ≥ 0` for `τ ≥ t' ≥ t₀` and `‖Ru τ‖ ≤ ε` on `(t₀, ∞)`, then
`‖u(t) - u*(t)‖ = O(ε t)` as `t → ∞`. -/
theorem nonconst_abs_error_isBigO {t₀ t' ε : ℝ} (ht₀' : t₀ ≤ t') (hε : 0 ≤ ε)
    {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q)
    (hnonneg : ∀ τ, t' ≤ τ → 0 ≤ p τ)
    {u u' uStar uStar' f : ℝ → ℂ}
    (hu_cont : ContinuousOn u (Set.Ici t₀))
    (huStar_cont : ContinuousOn uStar (Set.Ici t₀))
    (hu : ∀ τ, t₀ < τ → HasDerivAt u (u' τ) τ)
    (huStar : ∀ τ, t₀ < τ → HasDerivAt uStar (uStar' τ) τ)
    (hsol : ∀ τ, t₀ < τ →
      uStar' τ + ((p τ : ℂ) + Complex.I * (q τ : ℂ)) * uStar τ = f τ)
    (hic : u t₀ = uStar t₀)
    (hres : ∀ τ, t₀ < τ →
      ‖u' τ + ((p τ : ℂ) + Complex.I * (q τ : ℂ)) * u τ - f τ‖ ≤ ε)
    (hint : ∀ t, t₀ ≤ t → IntervalIntegrable
      (fun τ ↦ Complex.exp ((nonconstAntideriv p t₀ τ : ℂ) +
          Complex.I * (nonconstAntideriv q t₀ τ : ℂ)) *
        (u' τ + ((p τ : ℂ) + Complex.I * (q τ : ℂ)) * u τ - f τ)) volume t₀ t) :
    (fun t ↦ ‖u t - uStar t‖) =O[atTop] (fun t ↦ ε * t) := by
  set C₀ : ℝ := Real.exp (-nonconstAntideriv p t₀ t') *
    ∫ τ in t₀..t', Real.exp (nonconstAntideriv p t₀ τ)
  have hC₀_nonneg : 0 ≤ C₀ := mul_nonneg (Real.exp_pos _).le
    (intervalIntegral.integral_nonneg ht₀' fun τ _ ↦ (Real.exp_pos _).le)
  refine IsBigO.of_bound (C₀ + 1 + |t'|) ?_
  filter_upwards [eventually_ge_atTop (max t' 1)] with t ht_max
  have ht' : t' ≤ t := (le_max_left t' 1).trans ht_max
  have ht1 : (1 : ℝ) ≤ t := (le_max_right t' 1).trans ht_max
  have ht0 : 0 ≤ t := by linarith
  have ht₀ : t₀ ≤ t := ht₀'.trans ht'
  have hstep1 := nonconst_norm_sub_le_integral ht₀ hp hq
    (hu_cont.mono Set.Icc_subset_Ici_self) (huStar_cont.mono Set.Icc_subset_Ici_self)
    (fun τ hτ ↦ hu τ hτ.1) (fun τ hτ ↦ huStar τ hτ.1) (fun τ hτ ↦ hsol τ hτ.1)
    hic (fun τ hτ ↦ hres τ hτ.1) (hint t ht₀)
  have hstep2 := nonconst_abs_error_le_of_eventually_nonneg hp ht₀' ht' hnonneg
  have hsub_le : t - t' ≤ (1 + |t'|) * t := by nlinarith [neg_le_abs t', abs_nonneg t']
  have hC₀_le : C₀ ≤ C₀ * t := by nlinarith
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (mul_nonneg hε ht0)]
  have h1 : ε * (Real.exp (-nonconstAntideriv p t₀ t) *
      ∫ τ in t₀..t, Real.exp (nonconstAntideriv p t₀ τ)) ≤ ε * (C₀ + (t - t')) :=
    mul_le_mul_of_nonneg_left hstep2 hε
  nlinarith

/-- Auxiliary function `φ(t) = ∫_{t₀}^t exp(P(τ)) dτ - t exp(P(t))`. -/
noncomputable def nonconstPhi (p : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  (∫ τ in t₀..t, Real.exp (nonconstAntideriv p t₀ τ)) - t * Real.exp (nonconstAntideriv p t₀ t)

theorem nonconstPhi_def (p : ℝ → ℝ) (t₀ t : ℝ) :
    nonconstPhi p t₀ t =
      (∫ τ in t₀..t, Real.exp (nonconstAntideriv p t₀ τ)) -
        t * Real.exp (nonconstAntideriv p t₀ t) := by rfl

/-- Integral representation of `φ(t)` in the `t₀ = 0` regime:
`φ(t) = ∫_0^t (exp(P(τ)) - exp(P(t))) dτ`. -/
theorem nonconstPhi_eq_integral_of_t₀_zero {p : ℝ → ℝ} (hp : Continuous p) (t : ℝ) :
    nonconstPhi p 0 t =
      ∫ τ in (0 : ℝ)..t,
        (Real.exp (nonconstAntideriv p 0 τ) - Real.exp (nonconstAntideriv p 0 t)) := by
  have hint1 : IntervalIntegrable (fun τ ↦ Real.exp (nonconstAntideriv p 0 τ)) volume 0 t :=
    (Real.continuous_exp.comp (continuous_nonconstAntideriv hp 0)).intervalIntegrable 0 t
  rw [nonconstPhi_def,
    intervalIntegral.integral_sub hint1 (continuous_const.intervalIntegrable 0 t),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- Antitonicity of `φ(t)` in the `t₀ = 0` regime: `φ(t) ≤ φ(t')` for `t ≥ t' ≥ 0` when `p ≥ 0`
on `[t', ∞)`. -/
theorem nonconstPhi_antitone_of_t₀_zero {p : ℝ → ℝ} (hp : Continuous p)
    {t' t : ℝ} (ht'0 : 0 ≤ t') (ht' : t' ≤ t) (hnonneg : ∀ τ, t' ≤ τ → 0 ≤ p τ) :
    nonconstPhi p 0 t ≤ nonconstPhi p 0 t' := by
  set P := nonconstAntideriv p 0
  have hexpP : Continuous (fun τ ↦ Real.exp (P τ)) :=
    Real.continuous_exp.comp (continuous_nonconstAntideriv hp 0)
  rw [nonconstPhi_eq_integral_of_t₀_zero hp t, nonconstPhi_eq_integral_of_t₀_zero hp t']
  have hsplit :
      ∫ τ in (0 : ℝ)..t, (Real.exp (P τ) - Real.exp (P t)) =
        (∫ τ in (0 : ℝ)..t', (Real.exp (P τ) - Real.exp (P t))) +
          ∫ τ in t'..t, (Real.exp (P τ) - Real.exp (P t)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hexpP.sub continuous_const).intervalIntegrable 0 t')
      ((hexpP.sub continuous_const).intervalIntegrable t' t)).symm
  have hPt' : Real.exp (P t') ≤ Real.exp (P t) :=
    Real.exp_le_exp.mpr (nonconstAntideriv_monotone_of_nonneg hp hnonneg 0 le_rfl ht')
  have hfirst :
      ∫ τ in (0 : ℝ)..t', (Real.exp (P τ) - Real.exp (P t)) ≤
        ∫ τ in (0 : ℝ)..t', (Real.exp (P τ) - Real.exp (P t')) :=
    intervalIntegral.integral_mono_on ht'0 ((hexpP.sub continuous_const).intervalIntegrable 0 t')
      ((hexpP.sub continuous_const).intervalIntegrable 0 t') fun _ _ ↦ sub_le_sub_left hPt' _
  have hsecond : ∫ τ in t'..t, (Real.exp (P τ) - Real.exp (P t)) ≤ 0 := by
    have h0 : ∫ _ in t'..t, (0 : ℝ) = 0 := by simp
    rw [← h0]
    refine intervalIntegral.integral_mono_on ht'
      ((hexpP.sub continuous_const).intervalIntegrable t' t)
      (continuous_const.intervalIntegrable t' t) fun τ hτ ↦ ?_
    have hPτ : Real.exp (P τ) ≤ Real.exp (P t) :=
      Real.exp_le_exp.mpr (nonconstAntideriv_monotone_of_nonneg hp hnonneg 0 hτ.1 hτ.2)
    linarith
  linarith

/-- Explicit `φ(t)` error bound in the `t₀ = 0` regime: when `t₀ = 0`, `0 < t' ≤ t`, `p ≥ 0` on
`[t', ∞)`, and `M` is the supremum of `φ(τ) / (τ exp(P(τ)))` over `[0, t']`, we have
`‖u(t) - u*(t)‖ ≤ ε t (1 + M)`. -/
theorem nonconst_phi_bound_of_t₀_zero {t' t ε : ℝ} (ht'0 : 0 < t') (ht' : t' ≤ t) (hε : 0 ≤ ε)
    {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q)
    (hnonneg : ∀ τ, t' ≤ τ → 0 ≤ p τ)
    {u u' uStar uStar' f : ℝ → ℂ}
    (hu_cont : ContinuousOn u (Set.Icc 0 t))
    (huStar_cont : ContinuousOn uStar (Set.Icc 0 t))
    (hu : ∀ τ ∈ Set.Ioo 0 t, HasDerivAt u (u' τ) τ)
    (huStar : ∀ τ ∈ Set.Ioo 0 t, HasDerivAt uStar (uStar' τ) τ)
    (hsol : ∀ τ ∈ Set.Ioo 0 t,
      uStar' τ + ((p τ : ℂ) + Complex.I * (q τ : ℂ)) * uStar τ = f τ)
    (hic : u 0 = uStar 0)
    (hres : ∀ τ ∈ Set.Ioc 0 t,
      ‖u' τ + ((p τ : ℂ) + Complex.I * (q τ : ℂ)) * u τ - f τ‖ ≤ ε)
    (hint : IntervalIntegrable
      (fun τ ↦ Complex.exp ((nonconstAntideriv p 0 τ : ℂ) +
          Complex.I * (nonconstAntideriv q 0 τ : ℂ)) *
        (u' τ + ((p τ : ℂ) + Complex.I * (q τ : ℂ)) * u τ - f τ)) volume 0 t) :
    let M : ℝ := sSup ((fun τ ↦ nonconstPhi p 0 τ / (τ * Real.exp (nonconstAntideriv p 0 τ))) ''
      Set.Icc (0 : ℝ) t')
    nonconstPhi p 0 t / (t * Real.exp (nonconstAntideriv p 0 t)) ≤ M ∧
      ‖u t - uStar t‖ ≤ ε * t * (1 + M) := by
  intro M
  set P := nonconstAntideriv p 0
  have ht0 : 0 ≤ t := ht'0.le.trans ht'
  have htpos : 0 < t := ht'0.trans_le ht'
  have hexpP : Continuous (fun s ↦ Real.exp (P s)) :=
    Real.continuous_exp.comp (continuous_nonconstAntideriv hp 0)
  obtain ⟨s_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr ht'0.le) hexpP.continuousOn
  obtain ⟨s_min, _, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr ht'0.le) hexpP.continuousOn
  have hbdd :
      BddAbove ((fun τ ↦ nonconstPhi p 0 τ / (τ * Real.exp (P τ))) '' Set.Icc (0 : ℝ) t') := by
    refine ⟨max 0 (Real.exp (P s_max) / Real.exp (P s_min)), ?_⟩
    rintro y ⟨τ, hτ, rfl⟩
    by_cases hτ0 : τ = 0
    · subst hτ0; simp
    · have hτpos : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hτ0)
      have hint_le : ∫ s in (0 : ℝ)..τ, Real.exp (P s) ≤ τ * Real.exp (P s_max) := by
        have hm := intervalIntegral.integral_mono_on hτ.1 (hexpP.intervalIntegrable 0 τ)
          (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ Real.exp (P s_max))
            volume 0 τ) fun s hs ↦ hmax ⟨hs.1, hs.2.trans hτ.2⟩
        simpa [intervalIntegral.integral_const, smul_eq_mul] using hm
      have hphi_le : nonconstPhi p 0 τ ≤ τ * Real.exp (P s_max) := by
        rw [nonconstPhi_def]; nlinarith [Real.exp_pos (P τ)]
      have hdiv_le :
          nonconstPhi p 0 τ / (τ * Real.exp (P τ)) ≤ Real.exp (P s_max) / Real.exp (P s_min) := by
        have h1 : nonconstPhi p 0 τ / (τ * Real.exp (P τ)) ≤
            (τ * Real.exp (P s_max)) / (τ * Real.exp (P τ)) :=
          div_le_div_of_nonneg_right hphi_le (mul_nonneg hτ.1 (Real.exp_pos _).le)
        have h2 : (τ * Real.exp (P s_max)) / (τ * Real.exp (P τ)) ≤
            (τ * Real.exp (P s_max)) / (τ * Real.exp (P s_min)) :=
          div_le_div_of_nonneg_left (mul_nonneg hτ.1 (Real.exp_pos _).le)
            (mul_pos hτpos (Real.exp_pos _)) (mul_le_mul_of_nonneg_left (hmin hτ) hτ.1)
        have h3 : (τ * Real.exp (P s_max)) / (τ * Real.exp (P s_min)) =
            Real.exp (P s_max) / Real.exp (P s_min) := mul_div_mul_left _ _ hτpos.ne'
        exact (h1.trans h2).trans_eq h3
      exact hdiv_le.trans (le_max_right _ _)
  have hM_nonneg : 0 ≤ M := le_csSup hbdd ⟨0, Set.left_mem_Icc.mpr ht'0.le, by simp⟩
  have hM_ge_t' : nonconstPhi p 0 t' / (t' * Real.exp (P t')) ≤ M :=
    le_csSup hbdd ⟨t', Set.right_mem_Icc.mpr ht'0.le, rfl⟩
  have hphi_le : nonconstPhi p 0 t ≤ nonconstPhi p 0 t' :=
    nonconstPhi_antitone_of_t₀_zero hp ht'0.le ht' hnonneg
  have hquot_le : nonconstPhi p 0 t / (t * Real.exp (P t)) ≤ M := by
    by_cases hphi_nonpos : nonconstPhi p 0 t ≤ 0
    · exact (div_nonpos_of_nonpos_of_nonneg hphi_nonpos
        (mul_nonneg ht0 (Real.exp_pos _).le)).trans hM_nonneg
    · push Not at hphi_nonpos
      have hPt' : Real.exp (P t') ≤ Real.exp (P t) :=
        Real.exp_le_exp.mpr (nonconstAntideriv_monotone_of_nonneg hp hnonneg 0 le_rfl ht')
      calc
        nonconstPhi p 0 t / (t * Real.exp (P t))
            ≤ nonconstPhi p 0 t' / (t * Real.exp (P t)) :=
              div_le_div_of_nonneg_right hphi_le (mul_nonneg ht0 (Real.exp_pos _).le)
        _ ≤ nonconstPhi p 0 t' / (t' * Real.exp (P t')) :=
              div_le_div_of_nonneg_left (hphi_nonpos.trans_le hphi_le).le
                (mul_pos ht'0 (Real.exp_pos _)) (mul_le_mul ht' hPt' (Real.exp_pos _).le ht0)
        _ ≤ M := hM_ge_t'
  refine ⟨hquot_le, ?_⟩
  have hbase := nonconst_norm_sub_le_integral ht0 hp hq hu_cont huStar_cont hu huStar hsol hic hres
    hint
  have hexp_ne : Real.exp (P t) ≠ 0 := (Real.exp_pos _).ne'
  have hrewrite :
      Real.exp (-P t) * (∫ τ in (0 : ℝ)..t, Real.exp (P τ)) =
        t * (1 + nonconstPhi p 0 t / (t * Real.exp (P t))) := by
    rw [nonconstPhi_def, Real.exp_neg]; field_simp [htpos.ne', hexp_ne]; ring
  have hbase' : ‖u t - uStar t‖ ≤ ε * (Real.exp (-P t) * ∫ τ in (0 : ℝ)..t, Real.exp (P τ)) := by
    change ‖u t - uStar t‖ ≤ ε * Real.exp (-P t) * ∫ τ in (0 : ℝ)..t, Real.exp (P τ) at hbase
    linarith
  rw [hrewrite] at hbase'
  have hmul_le : ε * (t * (1 + nonconstPhi p 0 t / (t * Real.exp (P t)))) ≤ ε * (t * (1 + M)) := by
    gcongr
  linarith

end NonconstantCoefficients

section SubintervalPartitioning

/-- A monotone partition `t₀ = pts 0 ≤ pts 1 ≤ ... ≤ pts n = t` of `[t₀, t]`. -/
def IsPartitionOf (t₀ t : ℝ) (n : ℕ) (pts : ℕ → ℝ) : Prop :=
  pts 0 = t₀ ∧ pts n = t ∧ Monotone pts

theorem IsPartitionOf_def (t₀ t : ℝ) (n : ℕ) (pts : ℕ → ℝ) :
    IsPartitionOf t₀ t n pts ↔ pts 0 = t₀ ∧ pts n = t ∧ Monotone pts := by rfl

theorem IsPartitionOf.le_of_le {t₀ t : ℝ} {n : ℕ} {pts : ℕ → ℝ}
    (hpart : IsPartitionOf t₀ t n pts) {i j : ℕ} (hij : i ≤ j) : pts i ≤ pts j := hpart.2.2 hij

theorem IsPartitionOf.mem_Icc {t₀ t : ℝ} {n : ℕ} {pts : ℕ → ℝ}
    (hpart : IsPartitionOf t₀ t n pts) {i : ℕ} (hi : i ≤ n) : pts i ∈ Set.Icc t₀ t :=
  ⟨hpart.1 ▸ hpart.2.2 (Nat.zero_le i), hpart.2.1 ▸ hpart.2.2 hi⟩

theorem IsPartitionOf.subset_Icc {t₀ t : ℝ} {n : ℕ} {pts : ℕ → ℝ}
    (hpart : IsPartitionOf t₀ t n pts) {i : ℕ} (hi : i < n) :
    Set.Icc (pts i) (pts (i + 1)) ⊆ Set.Icc t₀ t :=
  Set.Icc_subset_Icc (hpart.mem_Icc hi.le).1 (hpart.mem_Icc hi).2

theorem IsPartitionOf.start_le_end {t₀ t : ℝ} {n : ℕ} {pts : ℕ → ℝ}
    (hpart : IsPartitionOf t₀ t n pts) : t₀ ≤ t := by
  rw [← hpart.1, ← hpart.2.1]; exact hpart.2.2 (Nat.zero_le n)

/-- Additivity of interval integrals over a partition `IsPartitionOf t₀ t n pts`. -/
theorem IsPartitionOf.sum_integral {t₀ t : ℝ} {n : ℕ} {pts : ℕ → ℝ}
    (hpart : IsPartitionOf t₀ t n pts) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume t₀ t) :
    ∑ i ∈ Finset.range n, ∫ τ in (pts i)..(pts (i + 1)), g τ = ∫ τ in t₀..t, g τ := by
  have hrec : ∀ k ≤ n,
      ∑ i ∈ Finset.range k, ∫ τ in (pts i)..(pts (i + 1)), g τ =
        ∫ τ in (pts 0)..(pts k), g τ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hk)]
      refine intervalIntegral.integral_add_adjacent_intervals
        (hg.mono_set (by
          rw [Set.uIcc_of_le (hpart.le_of_le (Nat.zero_le k)),
            Set.uIcc_of_le hpart.start_le_end, hpart.1]
          exact Set.Icc_subset_Icc_right (hpart.mem_Icc (Nat.le_of_succ_le hk)).2))
        (hg.mono_set (by
          rw [Set.uIcc_of_le (hpart.le_of_le (Nat.le_succ k)),
            Set.uIcc_of_le hpart.start_le_end]
          exact hpart.subset_Icc hk))
  rw [hrec n le_rfl, hpart.1, hpart.2.1]

private lemma exists_unique_subinterval_of_partition {n : ℕ} {pts : ℕ → ℝ} (hmono : Monotone pts)
    {τ : ℝ} (hτ : τ ∈ Set.Ioc (pts 0) (pts n)) :
    ∃! i ∈ Finset.range n, τ ∈ Set.Ioc (pts i) (pts (i + 1)) := by
  induction n with
  | zero => exfalso; linarith [hτ.1, hτ.2]
  | succ n ih =>
    by_cases hle : τ ≤ pts n
    · obtain ⟨i, hi_mem, hi_uniq⟩ := ih ⟨hτ.1, hle⟩
      refine ⟨i, ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi_mem.1)),
        hi_mem.2⟩, ?_⟩
      rintro j ⟨hj_range, hj_mem⟩
      have hjn : j < n := by
        by_contra hge
        push Not at hge
        have hjn_eq : j = n :=
          Nat.le_antisymm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_range)) hge
        subst hjn_eq; linarith [hj_mem.1]
      exact hi_uniq j ⟨Finset.mem_range.mpr hjn, hj_mem⟩
    · push Not at hle
      refine ⟨n, ⟨Finset.mem_range.mpr (Nat.lt_succ_self n), ⟨hle, hτ.2⟩⟩, ?_⟩
      rintro j ⟨hj_range, hj_mem⟩
      by_contra hne
      have hjn : j < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_range)) hne
      linarith [hj_mem.2, hmono (Nat.succ_le_of_lt hjn)]

/-- Piecewise-constant upper bound on `[t₀, t]` associated to a partition and local bounds `B`. -/
private noncomputable def partitionStepBound (n : ℕ) (pts : ℕ → ℝ) (B : ℕ → ℝ) (τ : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, Set.indicator (Set.Ioc (pts i) (pts (i + 1))) (fun _ ↦ B i) τ

private lemma partitionStepBound_eq_of_mem {n : ℕ} {pts : ℕ → ℝ} (hmono : Monotone pts)
    (B : ℕ → ℝ) {i : ℕ} (hi : i < n) {τ : ℝ} (hτ : τ ∈ Set.Ioc (pts i) (pts (i + 1))) :
    partitionStepBound n pts B τ = B i := by
  obtain ⟨k, hk_mem, hk_uniq⟩ := exists_unique_subinterval_of_partition hmono
    ⟨lt_of_le_of_lt (hmono (Nat.zero_le i)) hτ.1, hτ.2.trans (hmono hi)⟩
  have hik : i = k := hk_uniq i ⟨Finset.mem_range.mpr hi, hτ⟩
  subst hik; unfold partitionStepBound
  rw [Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hk_mem.2 _
  · intro j hj_range hji
    exact Set.indicator_of_notMem (fun hj_mem ↦ hji (hk_uniq j ⟨hj_range, hj_mem⟩)) _
  · intro hi_not; exact False.elim (hi_not hk_mem.1)

private lemma intervalIntegrable_mul_partitionStepBound {t₀ t : ℝ} {n : ℕ} {pts : ℕ → ℝ}
    (hpart : IsPartitionOf t₀ t n pts) {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc t₀ t))
    (B : ℕ → ℝ) :
    IntervalIntegrable (fun τ ↦ w τ * partitionStepBound n pts B τ) volume t₀ t := by
  have hint_const : ∀ i, IntervalIntegrable (fun s ↦ w s * B i) volume t₀ t := fun i ↦
    (hw.mul (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ B i)
      (Set.Icc t₀ t))).intervalIntegrable_of_Icc hpart.start_le_end
  have hind : ∀ i, IntervalIntegrable
      ((Set.Ioc (pts i) (pts (i + 1))).indicator (fun s ↦ w s * B i)) volume t₀ t := fun i ↦
    ⟨(hint_const i).1.indicator measurableSet_Ioc, (hint_const i).2.indicator measurableSet_Ioc⟩
  have hsum := IntervalIntegrable.sum (Finset.range n) fun i _ ↦ hind i
  refine hsum.congr fun τ _ ↦ ?_
  simp only [Finset.sum_apply, partitionStepBound, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hτ : τ ∈ Set.Ioc (pts i) (pts (i + 1)) <;> simp [hτ]

private lemma integral_mul_partitionStepBound_eq {t₀ t : ℝ} {n : ℕ} {pts : ℕ → ℝ}
    (hpart : IsPartitionOf t₀ t n pts) {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc t₀ t))
    (B : ℕ → ℝ) :
    ∫ τ in t₀..t, w τ * partitionStepBound n pts B τ =
      ∑ i ∈ Finset.range n, B i * ∫ τ in (pts i)..(pts (i + 1)), w τ := by
  rw [← hpart.sum_integral (intervalIntegrable_mul_partitionStepBound hpart hw B)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_lt : i < n := Finset.mem_range.mp hi
  have hcongr :
      ∫ τ in (pts i)..(pts (i + 1)), w τ * partitionStepBound n pts B τ =
        ∫ τ in (pts i)..(pts (i + 1)), w τ * B i := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le (hpart.le_of_le (Nat.le_succ i))]
    refine ae_of_all (volume : Measure ℝ) fun τ hτ ↦ ?_
    rw [partitionStepBound_eq_of_mem hpart.2.2 B hi_lt hτ]
  rw [hcongr, intervalIntegral.integral_mul_const]; ring

private lemma integral_le_sum_subinterval_of_loc {t₀ t : ℝ} {n : ℕ} {pts : ℕ → ℝ}
    (hpart : IsPartitionOf t₀ t n pts) {w Rnorm : ℝ → ℝ} {M : ℕ → ℝ}
    (hw : ContinuousOn w (Set.Icc t₀ t)) (hw_nonneg : ∀ τ ∈ Set.Icc t₀ t, 0 ≤ w τ)
    (hR_cont : ContinuousOn Rnorm (Set.Icc t₀ t))
    (hR_loc : ∀ i < n, ∀ τ ∈ Set.Icc (pts i) (pts (i + 1)), Rnorm τ ≤ M i) :
    ∫ τ in t₀..t, w τ * Rnorm τ ≤
      ∑ i ∈ Finset.range n, M i * ∫ τ in (pts i)..(pts (i + 1)), w τ := by
  have ht : t₀ ≤ t := hpart.start_le_end
  rw [← integral_mul_partitionStepBound_eq hpart hw M]
  refine intervalIntegral.integral_mono_ae_restrict ht
    ((hw.mul hR_cont).intervalIntegrable_of_Icc ht)
    (intervalIntegrable_mul_partitionStepBound hpart hw M) ?_
  change ∀ᵐ τ ∂(volume.restrict (Set.Icc t₀ t)),
    w τ * Rnorm τ ≤ w τ * partitionStepBound n pts M τ
  rw [ae_restrict_iff' measurableSet_Icc]
  have hne : ∀ᵐ τ ∂volume, τ ≠ t₀ := by rw [ae_iff]; simp
  filter_upwards [hne] with τ hτne hτIcc
  have hτ_part : τ ∈ Set.Ioc (pts 0) (pts n) := by
    rw [hpart.1, hpart.2.1]; exact ⟨lt_of_le_of_ne hτIcc.1 (Ne.symm hτne), hτIcc.2⟩
  obtain ⟨i, hi_mem, _⟩ := exists_unique_subinterval_of_partition hpart.2.2 hτ_part
  have hi_lt : i < n := Finset.mem_range.mp hi_mem.1
  rw [partitionStepBound_eq_of_mem hpart.2.2 M hi_lt hi_mem.2]
  exact mul_le_mul_of_nonneg_left
    (hR_loc i hi_lt τ ⟨hi_mem.2.1.le, hi_mem.2.2⟩) (hw_nonneg τ hτIcc)

/-- General subinterval bound for any nonnegative continuous weight `w` on `[t₀, t]`. -/
theorem weighted_integral_subinterval_bound {t₀ t MGlob : ℝ} {n : ℕ} {pts : ℕ → ℝ}
    (hpart : IsPartitionOf t₀ t n pts) {w Rnorm : ℝ → ℝ} {M : ℕ → ℝ}
    (hw : ContinuousOn w (Set.Icc t₀ t)) (hw_nonneg : ∀ τ ∈ Set.Icc t₀ t, 0 ≤ w τ)
    (hR_cont : ContinuousOn Rnorm (Set.Icc t₀ t))
    (hR_nonneg : ∀ τ ∈ Set.Icc t₀ t, 0 ≤ Rnorm τ)
    (hR_loc : ∀ i < n, ∀ τ ∈ Set.Icc (pts i) (pts (i + 1)), Rnorm τ ≤ M i)
    (hM_glob : ∀ i < n, M i ≤ MGlob) :
    0 ≤ ∫ τ in t₀..t, w τ * Rnorm τ ∧
      ∫ τ in t₀..t, w τ * Rnorm τ ≤
        ∑ i ∈ Finset.range n, M i * ∫ τ in (pts i)..(pts (i + 1)), w τ ∧
      ∑ i ∈ Finset.range n, M i * ∫ τ in (pts i)..(pts (i + 1)), w τ ≤
        MGlob * ∫ τ in t₀..t, w τ := by
  have ht : t₀ ≤ t := hpart.start_le_end
  have h1 : 0 ≤ ∫ τ in t₀..t, w τ * Rnorm τ :=
    intervalIntegral.integral_nonneg ht fun τ hτ ↦ mul_nonneg (hw_nonneg τ hτ) (hR_nonneg τ hτ)
  have h2 := integral_le_sum_subinterval_of_loc hpart hw hw_nonneg hR_cont hR_loc
  have h3a :
      ∑ i ∈ Finset.range n, M i * ∫ τ in (pts i)..(pts (i + 1)), w τ ≤
        ∑ i ∈ Finset.range n, MGlob * ∫ τ in (pts i)..(pts (i + 1)), w τ := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_lt : i < n := Finset.mem_range.mp hi
    have hint_nonneg : 0 ≤ ∫ τ in (pts i)..(pts (i + 1)), w τ :=
      intervalIntegral.integral_nonneg (hpart.le_of_le (Nat.le_succ i))
        fun τ hτ ↦ hw_nonneg τ (hpart.subset_Icc hi_lt hτ)
    exact mul_le_mul_of_nonneg_right (hM_glob i hi_lt) hint_nonneg
  have h3b :
      ∑ i ∈ Finset.range n, MGlob * ∫ τ in (pts i)..(pts (i + 1)), w τ =
        MGlob * ∫ τ in t₀..t, w τ := by
    rw [← Finset.mul_sum, hpart.sum_integral (hw.intervalIntegrable_of_Icc ht)]
  exact ⟨h1, h2, h3a.trans_eq h3b⟩

/-- Mesh-refinement convergence of Riemann upper sums weighted by any nonnegative continuous
function `w` on `[t₀, t]`. -/
theorem weighted_integral_riemannUpperSum_approx {t₀ t : ℝ} (ht : t₀ ≤ t) {w Rnorm : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc t₀ t)) (hw_nonneg : ∀ τ ∈ Set.Icc t₀ t, 0 ≤ w τ)
    (hR_cont : ContinuousOn Rnorm (Set.Icc t₀ t)) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (n : ℕ) (pts : ℕ → ℝ), IsPartitionOf t₀ t n pts →
      (∀ i < n, pts (i + 1) - pts i ≤ δ) →
      0 ≤ (∑ i ∈ Finset.range n,
            sSup (Rnorm '' Set.Icc (pts i) (pts (i + 1))) *
              ∫ τ in (pts i)..(pts (i + 1)), w τ) -
          ∫ τ in t₀..t, w τ * Rnorm τ ∧
        (∑ i ∈ Finset.range n,
            sSup (Rnorm '' Set.Icc (pts i) (pts (i + 1))) *
              ∫ τ in (pts i)..(pts (i + 1)), w τ) -
          ∫ τ in t₀..t, w τ * Rnorm τ ≤ η := by
  set W : ℝ := ∫ τ in t₀..t, w τ
  have hW_nonneg : 0 ≤ W := intervalIntegral.integral_nonneg ht hw_nonneg
  set η' : ℝ := η / (W + 1)
  have hη' : 0 < η' := div_pos hη (by linarith)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hR_cont) η' hη'
  refine ⟨δ / 2, half_pos hδ_pos, fun n pts hpart hmesh ↦ ?_⟩
  set M : ℕ → ℝ := fun i ↦ sSup (Rnorm '' Set.Icc (pts i) (pts (i + 1)))
  have hsub_attained : ∀ i < n, ∃ τ_max ∈ Set.Icc (pts i) (pts (i + 1)),
      M i = Rnorm τ_max ∧ ∀ τ ∈ Set.Icc (pts i) (pts (i + 1)), Rnorm τ ≤ M i := by
    intro i hi
    have hle : pts i ≤ pts (i + 1) := hpart.le_of_le (Nat.le_succ i)
    obtain ⟨τ_max, hτ_max, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hle)
      (hR_cont.mono (hpart.subset_Icc hi))
    have hbdd_loc : BddAbove (Rnorm '' Set.Icc (pts i) (pts (i + 1))) :=
      ⟨Rnorm τ_max, by rintro y ⟨τ, hτ, rfl⟩; exact hmax hτ⟩
    have hMi_eq : M i = Rnorm τ_max :=
      le_antisymm (csSup_le ((Set.nonempty_Icc.mpr hle).image Rnorm)
        (by rintro y ⟨τ, hτ, rfl⟩; exact hmax hτ)) (le_csSup hbdd_loc ⟨τ_max, hτ_max, rfl⟩)
    exact ⟨τ_max, hτ_max, hMi_eq, fun τ hτ ↦ hMi_eq ▸ hmax hτ⟩
  have hlower := integral_le_sum_subinterval_of_loc hpart hw hw_nonneg hR_cont
    (fun i hi ↦ by obtain ⟨_, _, _, hle_M⟩ := hsub_attained i hi; exact hle_M)
  have hne : ∀ᵐ τ ∂volume, τ ≠ t₀ := by rw [ae_iff]; simp
  have hupper : ∑ i ∈ Finset.range n, M i * ∫ τ in (pts i)..(pts (i + 1)), w τ ≤
      (∫ τ in t₀..t, w τ * Rnorm τ) + η' * W := by
    have hsum_split := (integral_mul_partitionStepBound_eq hpart hw M).symm
    have hint_diff : IntervalIntegrable
        (fun τ ↦ w τ * (partitionStepBound n pts M τ - Rnorm τ)) volume t₀ t := by
      simpa [mul_sub] using (intervalIntegrable_mul_partitionStepBound hpart hw M).sub
        ((hw.mul hR_cont).intervalIntegrable_of_Icc ht)
    have hm :
        ∫ τ in t₀..t, w τ * (partitionStepBound n pts M τ - Rnorm τ) ≤
          ∫ τ in t₀..t, η' * w τ := by
      refine intervalIntegral.integral_mono_ae_restrict ht hint_diff
        (((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ η') (Set.Icc t₀ t)).mul
          hw).intervalIntegrable_of_Icc ht) ?_
      change ∀ᵐ τ ∂(volume.restrict (Set.Icc t₀ t)),
        w τ * (partitionStepBound n pts M τ - Rnorm τ) ≤ η' * w τ
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hne] with τ hτne hτIcc
      have hτ_part : τ ∈ Set.Ioc (pts 0) (pts n) := by
        rw [hpart.1, hpart.2.1]; exact ⟨lt_of_le_of_ne hτIcc.1 (Ne.symm hτne), hτIcc.2⟩
      obtain ⟨i, hi_mem, _⟩ := exists_unique_subinterval_of_partition hpart.2.2 hτ_part
      have hi_lt : i < n := Finset.mem_range.mp hi_mem.1
      obtain ⟨τ_max, hτ_max, hMi_eq, _⟩ := hsub_attained i hi_lt
      rw [partitionStepBound_eq_of_mem hpart.2.2 M hi_lt hi_mem.2, hMi_eq]
      have hdist_x : dist τ_max τ < δ := by
        rw [Real.dist_eq, abs_lt]
        have := hτ_max.1; have := hτ_max.2; have := hi_mem.2.1; have := hi_mem.2.2
        have := hmesh i hi_lt; constructor <;> linarith
      have hdist_f := hδ τ_max (hpart.subset_Icc hi_lt hτ_max) τ hτIcc hdist_x
      rw [Real.dist_eq] at hdist_f
      have hsub_le : Rnorm τ_max - Rnorm τ ≤ η' := (le_abs_self _).trans hdist_f.le
      exact (mul_le_mul_of_nonneg_left hsub_le (hw_nonneg τ hτIcc)).trans_eq (mul_comm _ _)
    rw [intervalIntegral.integral_const_mul] at hm
    have hsub_int :
        (∫ τ in t₀..t, w τ * partitionStepBound n pts M τ) - (∫ τ in t₀..t, w τ * Rnorm τ) =
          ∫ τ in t₀..t, w τ * (partitionStepBound n pts M τ - Rnorm τ) := by
      have h1 := intervalIntegral.integral_sub
        (intervalIntegrable_mul_partitionStepBound hpart hw M)
        ((hw.mul hR_cont).intervalIntegrable_of_Icc ht)
      refine h1.symm.trans (intervalIntegral.integral_congr fun τ _ ↦ ?_)
      dsimp only [Pi.sub_apply, Pi.mul_apply]; ring
    linarith
  have hη'_bound : η' * W ≤ η := by
    have hW1_pos : 0 < W + 1 := by linarith
    have hdiv : W / (W + 1) ≤ 1 := (div_le_one hW1_pos).mpr (by linarith)
    calc η' * W = η * (W / (W + 1)) := by unfold η'; ring
      _ ≤ η := mul_le_of_le_one_right hη.le hdiv
  exact ⟨sub_nonneg.mpr hlower, by linarith⟩

/-- Subinterval error bound for first-order linear ODEs with constant coefficients: given a
partition `IsPartitionOf t₀ t n pts` and local residual bounds `εLoc i` on
`(pts i, pts (i + 1)]`,
`‖u(t) - u*(t)‖ ≤ ∑_{i < n} εLoc i * exp(-lam * t) ∫_{pts i}^{pts (i+1)} exp(lam * τ) dτ`,
and when `εLoc i ≤ εGlob`, this refines the global bound. -/
theorem firstOrder_subinterval_bound {t₀ t lam omega εGlob : ℝ} {n : ℕ} {pts : ℕ → ℝ}
    (hpart : IsPartitionOf t₀ t n pts) {εLoc : ℕ → ℝ}
    (hε_glob : ∀ i < n, εLoc i ≤ εGlob)
    {u u' uStar uStar' f : ℝ → ℂ}
    (hu_cont : ContinuousOn u (Set.Icc t₀ t))
    (huStar_cont : ContinuousOn uStar (Set.Icc t₀ t))
    (hu : ∀ τ ∈ Set.Ioo t₀ t, HasDerivAt u (u' τ) τ)
    (huStar : ∀ τ ∈ Set.Ioo t₀ t, HasDerivAt uStar (uStar' τ) τ)
    (hsol : ∀ τ ∈ Set.Ioo t₀ t,
      uStar' τ + ((lam : ℂ) + Complex.I * (omega : ℂ)) * uStar τ = f τ)
    (hic : u t₀ = uStar t₀)
    (hres : ∀ i < n, ∀ τ ∈ Set.Ioc (pts i) (pts (i + 1)),
      ‖u' τ + ((lam : ℂ) + Complex.I * (omega : ℂ)) * u τ - f τ‖ ≤ εLoc i)
    (hint : IntervalIntegrable
      (fun τ ↦ Complex.exp (((lam * τ : ℝ) : ℂ) + Complex.I * ((omega * τ : ℝ) : ℂ)) *
        (u' τ + ((lam : ℂ) + Complex.I * (omega : ℂ)) * u τ - f τ)) volume t₀ t) :
    ‖u t - uStar t‖ ≤
        ∑ i ∈ Finset.range n,
          εLoc i * Real.exp (-lam * t) * ∫ τ in (pts i)..(pts (i + 1)), Real.exp (lam * τ) ∧
      ∑ i ∈ Finset.range n,
          εLoc i * Real.exp (-lam * t) * ∫ τ in (pts i)..(pts (i + 1)), Real.exp (lam * τ) ≤
        εGlob * Real.exp (-lam * t) * ∫ τ in t₀..t, Real.exp (lam * τ) := by
  have ht : t₀ ≤ t := hpart.start_le_end
  set B : ℝ → ℝ := partitionStepBound n pts εLoc
  have hw_cont : ContinuousOn (fun τ : ℝ ↦ Real.exp (lam * τ)) (Set.Icc t₀ t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hres_B : ∀ τ ∈ Set.Ioc t₀ t,
      ‖u' τ + ((lam : ℂ) + Complex.I * (omega : ℂ)) * u τ - f τ‖ ≤ B τ := by
    intro τ hτ
    have hτ_part : τ ∈ Set.Ioc (pts 0) (pts n) := by rwa [hpart.1, hpart.2.1]
    obtain ⟨i, hi_mem, _⟩ := exists_unique_subinterval_of_partition hpart.2.2 hτ_part
    have hi_lt : i < n := Finset.mem_range.mp hi_mem.1
    rw [show B τ = εLoc i from partitionStepBound_eq_of_mem hpart.2.2 εLoc hi_lt hi_mem.2]
    exact hres i hi_lt τ hi_mem.2
  have h1 := norm_sub_le_integratingFactor_const ht hu_cont huStar_cont hu huStar hsol hic hres_B
    hint (intervalIntegrable_mul_partitionStepBound hpart hw_cont εLoc)
  rw [integral_mul_partitionStepBound_eq hpart hw_cont εLoc, Finset.mul_sum] at h1
  have hsum_le :
      ∑ i ∈ Finset.range n,
          εLoc i * Real.exp (-lam * t) * ∫ τ in (pts i)..(pts (i + 1)), Real.exp (lam * τ) ≤
        ∑ i ∈ Finset.range n,
          εGlob * Real.exp (-lam * t) * ∫ τ in (pts i)..(pts (i + 1)), Real.exp (lam * τ) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hint_nonneg : 0 ≤ Real.exp (-lam * t) *
        ∫ τ in (pts i)..(pts (i + 1)), Real.exp (lam * τ) :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg
        (hpart.le_of_le (Nat.le_succ i)) fun _ _ ↦ (Real.exp_pos _).le)
    have hmul := mul_le_mul_of_nonneg_right (hε_glob i (Finset.mem_range.mp hi)) hint_nonneg
    linarith
  have hsum_eq :
      ∑ i ∈ Finset.range n,
          εGlob * Real.exp (-lam * t) * ∫ τ in (pts i)..(pts (i + 1)), Real.exp (lam * τ) =
        εGlob * Real.exp (-lam * t) * ∫ τ in t₀..t, Real.exp (lam * τ) := by
    rw [← Finset.mul_sum, hpart.sum_integral (hw_cont.intervalIntegrable_of_Icc ht)]
  exact ⟨h1.trans_eq (Finset.sum_congr rfl fun i _ ↦ by ring), hsum_le.trans_eq hsum_eq⟩

/-- Mesh-refinement convergence: as the partition mesh `max_i (pts (i + 1) - pts i) → 0`, the
first-order subinterval upper bound converges to
`exp(-lam * t) ∫_{t₀}^t exp(lam * τ) Rnorm(τ) dτ`. -/
theorem firstOrder_subinterval_tendsto_integral {t₀ t lam : ℝ} (ht : t₀ ≤ t) {Rnorm : ℝ → ℝ}
    (hR_cont : ContinuousOn Rnorm (Set.Icc t₀ t)) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (n : ℕ) (pts : ℕ → ℝ), IsPartitionOf t₀ t n pts →
      (∀ i < n, pts (i + 1) - pts i ≤ δ) →
      0 ≤ (∑ i ∈ Finset.range n,
            sSup (Rnorm '' Set.Icc (pts i) (pts (i + 1))) *
              Real.exp (-lam * t) * ∫ τ in (pts i)..(pts (i + 1)), Real.exp (lam * τ)) -
          Real.exp (-lam * t) * ∫ τ in t₀..t, Real.exp (lam * τ) * Rnorm τ ∧
        (∑ i ∈ Finset.range n,
            sSup (Rnorm '' Set.Icc (pts i) (pts (i + 1))) *
              Real.exp (-lam * t) * ∫ τ in (pts i)..(pts (i + 1)), Real.exp (lam * τ)) -
          Real.exp (-lam * t) * ∫ τ in t₀..t, Real.exp (lam * τ) * Rnorm τ ≤ η := by
  have hw_cont : ContinuousOn (fun τ : ℝ ↦ Real.exp (-lam * t) * Real.exp (lam * τ))
      (Set.Icc t₀ t) :=
    continuousOn_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  obtain ⟨δ, hδ_pos, happrox⟩ := weighted_integral_riemannUpperSum_approx ht hw_cont
    (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hR_cont hη
  refine ⟨δ, hδ_pos, fun n pts hpart hmesh ↦ ?_⟩
  have h := happrox n pts hpart hmesh
  have hsum_eq :
      ∑ i ∈ Finset.range n,
          sSup (Rnorm '' Set.Icc (pts i) (pts (i + 1))) *
            ∫ τ in (pts i)..(pts (i + 1)), Real.exp (-lam * t) * Real.exp (lam * τ) =
        ∑ i ∈ Finset.range n,
          sSup (Rnorm '' Set.Icc (pts i) (pts (i + 1))) *
            Real.exp (-lam * t) * ∫ τ in (pts i)..(pts (i + 1)), Real.exp (lam * τ) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [intervalIntegral.integral_const_mul]; ring
  have hint_eq :
      ∫ τ in t₀..t, (Real.exp (-lam * t) * Real.exp (lam * τ)) * Rnorm τ =
        Real.exp (-lam * t) * ∫ τ in t₀..t, Real.exp (lam * τ) * Rnorm τ := by
    rw [show (fun τ ↦ (Real.exp (-lam * t) * Real.exp (lam * τ)) * Rnorm τ) =
      fun τ ↦ Real.exp (-lam * t) * (Real.exp (lam * τ) * Rnorm τ) by ext τ; ring,
      intervalIntegral.integral_const_mul]
  rwa [hsum_eq, hint_eq] at h

end SubintervalPartitioning

section FubiniHelpers

private lemma continuousOn_exp_mul (c a b : ℝ) :
    ContinuousOn (fun s : ℝ ↦ Real.exp (c * s)) (Set.Icc a b) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn

private lemma continuousOn_primitive_zero {t : ℝ} (ht : 0 ≤ t) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 t) :
    ContinuousOn (fun s ↦ ∫ τ in (0 : ℝ)..s, g τ) (Set.Icc 0 t) := by
  rw [← Set.uIcc_of_le ht]
  exact intervalIntegral.continuousOn_primitive_interval' hg
    (by rw [Set.uIcc_of_le ht]; exact Set.left_mem_Icc.mpr ht)

/-- Fubini swap on the triangle `0 ≤ τ ≤ s ≤ t`:
`∫_{s=0}^t (∫_{τ=0}^s G(s, τ) dτ) ds = ∫_{τ=0}^t (∫_{s=τ}^t G(s, τ) ds) dτ`. -/
private lemma integral_triangle_swap {t : ℝ} (ht : 0 ≤ t) {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G.uncurry (Set.Icc (0 : ℝ) t ×ˢ Set.Icc (0 : ℝ) t)) :
    ∫ s in (0 : ℝ)..t, ∫ τ in (0 : ℝ)..s, G s τ =
      ∫ τ in (0 : ℝ)..t, ∫ s in τ..t, G s τ := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_snd measurable_fst
  let F : ℝ → ℝ → ℝ := fun s τ ↦ S.indicator G.uncurry (s, τ)
  have hG_int : IntegrableOn G.uncurry (Set.uIoc (0 : ℝ) t ×ˢ Set.uIoc (0 : ℝ) t) := by
    refine (hG.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set ?_
    rw [Set.uIoc_of_le ht]
    exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  have hF_int : IntegrableOn F.uncurry (Set.uIoc (0 : ℝ) t ×ˢ Set.uIoc (0 : ℝ) t) :=
    hG_int.indicator hS_meas
  have hlhs : ∫ s in (0 : ℝ)..t, ∫ τ in (0 : ℝ)..t, F s τ =
      ∫ s in (0 : ℝ)..t, ∫ τ in (0 : ℝ)..s, G s τ := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le ht]
    refine ae_of_all (volume : Measure ℝ) fun s hs ↦ ?_
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le hs.1.le]
    have h_ae' : ∀ᵐ τ ∂(volume.restrict (Set.Ioc (0 : ℝ) t)),
        F s τ = Set.indicator (Set.Ioc (0 : ℝ) s) (fun τ ↦ G s τ) τ := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hne : ∀ᵐ τ ∂volume, τ ≠ s := by rw [ae_iff]; simp
      filter_upwards [hne] with τ hτne hτI
      by_cases hτs : τ < s
      · simp [F, S, hτs, hτI.1, hτs.le]
      · have hsτ : s < τ := lt_of_le_of_ne (not_lt.mp hτs) (Ne.symm hτne)
        simp [F, S, hτs, hsτ.not_ge]
    rw [MeasureTheory.integral_congr_ae h_ae',
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc_right hs.2)]
  have hrhs : ∫ τ in (0 : ℝ)..t, ∫ s in (0 : ℝ)..t, F s τ =
      ∫ τ in (0 : ℝ)..t, ∫ s in τ..t, G s τ := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le ht]
    refine ae_of_all (volume : Measure ℝ) fun τ hτ ↦ ?_
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le hτ.2]
    have h_eq : ∀ s ∈ Set.Ioc (0 : ℝ) t,
        F s τ = Set.indicator (Set.Ioc τ t) (fun s ↦ G s τ) s := by
      intro s hs
      by_cases hτs : τ < s
      · simp [F, S, hτs, hs.2]
      · simp [F, S, hτs]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc h_eq,
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc_left hτ.1.le)]
  rw [← hlhs, ← hrhs, MeasureTheory.intervalIntegral_intervalIntegral_swap hF_int]

end FubiniHelpers

section SecondOrderSubintervals

/-- Unified Green's kernel `K(t, τ; λ₁, λ₂) = exp(-λ₁ t) ∫_τ^t exp((λ₁ - λ₂) s + λ₂ τ) ds`
covering both `λ₁ ≠ λ₂` and `λ₁ = λ₂`. -/
noncomputable def secondOrderGreenKernel (lam₁ lam₂ t τ : ℝ) : ℝ :=
  Real.exp (-lam₁ * t) * ∫ s in τ..t, Real.exp ((lam₁ - lam₂) * s + lam₂ * τ)

theorem secondOrderGreenKernel_def (lam₁ lam₂ t τ : ℝ) :
    secondOrderGreenKernel lam₁ lam₂ t τ =
      Real.exp (-lam₁ * t) * ∫ s in τ..t, Real.exp ((lam₁ - lam₂) * s + lam₂ * τ) := by rfl

/-- Closed-form Green's kernel when `lam₁ ≠ lam₂`:
`secondOrderGreenKernel lam₁ lam₂ t τ = (exp(lam₂(τ - t)) - exp(lam₁(τ - t))) / (lam₁ - lam₂)`. -/
theorem secondOrderGreenKernel_eq_of_ne {lam₁ lam₂ : ℝ} (hne : lam₁ ≠ lam₂) (t τ : ℝ) :
    secondOrderGreenKernel lam₁ lam₂ t τ =
      (Real.exp (lam₂ * (τ - t)) - Real.exp (lam₁ * (τ - t))) / (lam₁ - lam₂) := by
  have hdiff : lam₁ - lam₂ ≠ 0 := sub_ne_zero.mpr hne
  have hfactor :
      ∫ s in τ..t, Real.exp ((lam₁ - lam₂) * s + lam₂ * τ) =
        Real.exp (lam₂ * τ) * ∫ s in τ..t, Real.exp ((lam₁ - lam₂) * s) := by
    have hr : (fun s ↦ Real.exp ((lam₁ - lam₂) * s + lam₂ * τ)) =
        fun s ↦ Real.exp (lam₂ * τ) * Real.exp ((lam₁ - lam₂) * s) := by
      ext s; rw [← Real.exp_add]; ring_nf
    rw [hr, intervalIntegral.integral_const_mul]
  have hint :
      ∫ s in τ..t, Real.exp ((lam₁ - lam₂) * s) =
        (Real.exp ((lam₁ - lam₂) * t) - Real.exp ((lam₁ - lam₂) * τ)) / (lam₁ - lam₂) := by
    have hd : ∀ x ∈ Set.uIcc τ t,
        HasDerivAt (fun s ↦ Real.exp ((lam₁ - lam₂) * s) / (lam₁ - lam₂))
          (Real.exp ((lam₁ - lam₂) * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun s ↦ (lam₁ - lam₂) * s) (lam₁ - lam₂) x := by
        simpa using (hasDerivAt_id x).const_mul (lam₁ - lam₂)
      have h2 := (Real.hasDerivAt_exp ((lam₁ - lam₂) * x)).comp x h1
      simpa [mul_div_cancel_right₀ _ hdiff] using h2.div_const (lam₁ - lam₂)
    have hcont : IntervalIntegrable (fun s ↦ Real.exp ((lam₁ - lam₂) * s)) volume τ t :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable τ t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont]; ring
  rw [secondOrderGreenKernel_def, hfactor, hint]
  have he1 : Real.exp (-lam₁ * t) * (Real.exp (lam₂ * τ) * Real.exp ((lam₁ - lam₂) * t)) =
      Real.exp (lam₂ * (τ - t)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (-lam₁ * t) * (Real.exp (lam₂ * τ) * Real.exp ((lam₁ - lam₂) * τ)) =
      Real.exp (lam₁ * (τ - t)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hring :
      Real.exp (-lam₁ * t) * (Real.exp (lam₂ * τ) *
        ((Real.exp ((lam₁ - lam₂) * t) - Real.exp ((lam₁ - lam₂) * τ)) / (lam₁ - lam₂))) =
      (Real.exp (-lam₁ * t) * (Real.exp (lam₂ * τ) * Real.exp ((lam₁ - lam₂) * t)) -
        Real.exp (-lam₁ * t) * (Real.exp (lam₂ * τ) * Real.exp ((lam₁ - lam₂) * τ))) /
        (lam₁ - lam₂) := by ring
  rw [hring, he1, he2]

/-- Closed-form Green's kernel on the diagonal `lam₁ = lam₂`:
`secondOrderGreenKernel lam₁ lam₁ t τ = (t - τ) * Real.exp (lam₁ * (τ - t))`. -/
theorem secondOrderGreenKernel_eq_of_eq (lam₁ t τ : ℝ) :
    secondOrderGreenKernel lam₁ lam₁ t τ = (t - τ) * Real.exp (lam₁ * (τ - t)) := by
  rw [secondOrderGreenKernel_def]
  simp only [sub_self, zero_mul, zero_add, intervalIntegral.integral_const, smul_eq_mul]
  have hexp : Real.exp (-lam₁ * t) * Real.exp (lam₁ * τ) = Real.exp (lam₁ * (τ - t)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [show Real.exp (-lam₁ * t) * ((t - τ) * Real.exp (lam₁ * τ)) =
    (t - τ) * (Real.exp (-lam₁ * t) * Real.exp (lam₁ * τ)) by ring, hexp]

/-- Nonnegativity of `secondOrderGreenKernel lam₁ lam₂ t τ` for `τ ≤ t`. -/
theorem secondOrderGreenKernel_nonneg (lam₁ lam₂ : ℝ) {t τ : ℝ} (hτt : τ ≤ t) :
    0 ≤ secondOrderGreenKernel lam₁ lam₂ t τ := by
  rw [secondOrderGreenKernel_def]
  exact mul_nonneg (Real.exp_pos _).le
    (intervalIntegral.integral_nonneg hτt fun _ _ ↦ (Real.exp_pos _).le)

/-- Continuity of `τ ↦ secondOrderGreenKernel lam₁ lam₂ t τ`. -/
theorem continuous_secondOrderGreenKernel (lam₁ lam₂ t : ℝ) :
    Continuous (fun τ ↦ secondOrderGreenKernel lam₁ lam₂ t τ) := by
  by_cases hne : lam₁ = lam₂
  · subst hne
    have hfun : (fun τ ↦ secondOrderGreenKernel lam₁ lam₁ t τ) =
        fun τ ↦ (t - τ) * Real.exp (lam₁ * (τ - t)) := by
      ext τ; exact secondOrderGreenKernel_eq_of_eq lam₁ t τ
    rw [hfun]; fun_prop
  · have hfun : (fun τ ↦ secondOrderGreenKernel lam₁ lam₂ t τ) =
        fun τ ↦ (Real.exp (lam₂ * (τ - t)) - Real.exp (lam₁ * (τ - t))) / (lam₁ - lam₂) := by
      ext τ; exact secondOrderGreenKernel_eq_of_ne hne t τ
    rw [hfun]; fun_prop

/-- Fubini Green's-kernel error bound for a second-order constant-coefficient ODE
`u'' + (c₁ + c₂) u' + c₁ c₂ u = f + r` with `c₁ = lam₁ + i omega₁`, `c₂ = lam₂ + i omega₂`
and `u(0) = u*(0)`, `u'(0) = u*'(0)`:
`‖u(t) - u*(t)‖ ≤ ∫_0^t secondOrderGreenKernel lam₁ lam₂ t τ * ‖r(τ)‖ dτ`. -/
theorem secondOrder_fubini_error_bound {t lam₁ omega₁ lam₂ omega₂ : ℝ} (ht : 0 ≤ t)
    {u u' u'' uStar uStar' uStar'' f r : ℝ → ℂ}
    (hu_cont : ContinuousOn u (Set.Icc 0 t))
    (hu'_cont : ContinuousOn u' (Set.Icc 0 t))
    (huStar_cont : ContinuousOn uStar (Set.Icc 0 t))
    (huStar'_cont : ContinuousOn uStar' (Set.Icc 0 t))
    (hu : ∀ s ∈ Set.Ioo 0 t, HasDerivAt u (u' s) s)
    (hu' : ∀ s ∈ Set.Ioo 0 t, HasDerivAt u' (u'' s) s)
    (huStar : ∀ s ∈ Set.Ioo 0 t, HasDerivAt uStar (uStar' s) s)
    (huStar' : ∀ s ∈ Set.Ioo 0 t, HasDerivAt uStar' (uStar'' s) s)
    (hsol : ∀ s ∈ Set.Ioo 0 t,
      let c₁ : ℂ := (lam₁ : ℂ) + Complex.I * (omega₁ : ℂ)
      let c₂ : ℂ := (lam₂ : ℂ) + Complex.I * (omega₂ : ℂ)
      uStar'' s + (c₁ + c₂) * uStar' s + c₁ * c₂ * uStar s = f s)
    (happrox : ∀ s ∈ Set.Ioc 0 t,
      let c₁ : ℂ := (lam₁ : ℂ) + Complex.I * (omega₁ : ℂ)
      let c₂ : ℂ := (lam₂ : ℂ) + Complex.I * (omega₂ : ℂ)
      u'' s + (c₁ + c₂) * u' s + c₁ * c₂ * u s = f s + r s)
    (hic₀ : u 0 = uStar 0)
    (hic₁ : u' 0 = uStar' 0)
    (hr_cont : ContinuousOn r (Set.Icc 0 t))
    (hint₁ : IntervalIntegrable
      (fun s ↦ Complex.exp (((lam₁ * s : ℝ) : ℂ) + Complex.I * ((omega₁ * s : ℝ) : ℂ)) *
        ((u' s + ((lam₁ : ℂ) + Complex.I * (omega₁ : ℂ)) * u s) -
          (uStar' s + ((lam₁ : ℂ) + Complex.I * (omega₁ : ℂ)) * uStar s))) volume 0 t)
    (hint₂ : ∀ s ∈ Set.Icc 0 t, IntervalIntegrable
      (fun τ ↦ Complex.exp (((lam₂ * τ : ℝ) : ℂ) + Complex.I * ((omega₂ * τ : ℝ) : ℂ)) * r τ)
      volume 0 s) :
    ‖u t - uStar t‖ ≤
      ∫ τ in (0 : ℝ)..t, secondOrderGreenKernel lam₁ lam₂ t τ * ‖r τ‖ := by
  set c₁ : ℂ := (lam₁ : ℂ) + Complex.I * (omega₁ : ℂ)
  set c₂ : ℂ := (lam₂ : ℂ) + Complex.I * (omega₂ : ℂ)
  set v : ℝ → ℂ := fun s ↦ u' s + c₁ * u s
  set vStar : ℝ → ℂ := fun s ↦ uStar' s + c₁ * uStar s
  have hv_bound : ∀ s ∈ Set.Icc 0 t,
      ‖v s - vStar s‖ ≤ Real.exp (-lam₂ * s) * ∫ τ in (0 : ℝ)..s, Real.exp (lam₂ * τ) * ‖r τ‖ := by
    intro s hs
    have hsub : Set.Icc (0 : ℝ) s ⊆ Set.Icc 0 t := Set.Icc_subset_Icc_right hs.2
    have hv_sol : ∀ τ ∈ Set.Ioo 0 s, (uStar'' τ + c₁ * uStar' τ) + c₂ * vStar τ = f τ := by
      intro τ hτ
      have h0 := hsol τ ⟨hτ.1, hτ.2.trans_le hs.2⟩
      dsimp only [c₁, c₂] at h0; dsimp only [vStar]; linear_combination h0
    have hv_rel : ∀ τ ∈ Set.Ioc 0 s, (u'' τ + c₁ * u' τ) + c₂ * v τ - f τ = r τ := by
      intro τ hτ
      have h0 := happrox τ ⟨hτ.1, hτ.2.trans hs.2⟩
      dsimp only [c₁, c₂] at h0; dsimp only [v]; linear_combination h0
    have hv_hint : IntervalIntegrable
        (fun τ ↦ Complex.exp (((lam₂ * τ : ℝ) : ℂ) + Complex.I * ((omega₂ * τ : ℝ) : ℂ)) *
          ((u'' τ + c₁ * u' τ) + c₂ * v τ - f τ)) volume 0 s := by
      refine (hint₂ s hs).congr_ae ?_
      rw [Set.uIoc_of_le hs.1, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      exact ae_of_all (volume : Measure ℝ) fun τ hτ ↦ by rw [hv_rel τ hτ]
    exact norm_sub_le_integratingFactor_const hs.1
      ((hu'_cont.mono hsub).add (continuousOn_const.mul (hu_cont.mono hsub)))
      ((huStar'_cont.mono hsub).add (continuousOn_const.mul (huStar_cont.mono hsub)))
      (fun τ hτ ↦ (hu' τ ⟨hτ.1, hτ.2.trans_le hs.2⟩).add
        ((hu τ ⟨hτ.1, hτ.2.trans_le hs.2⟩).const_mul c₁))
      (fun τ hτ ↦ (huStar' τ ⟨hτ.1, hτ.2.trans_le hs.2⟩).add
        ((huStar τ ⟨hτ.1, hτ.2.trans_le hs.2⟩).const_mul c₁))
      hv_sol (by simp [v, vStar, hic₀, hic₁])
      (fun τ hτ ↦ by rw [hv_rel τ hτ]) hv_hint
      (((continuousOn_exp_mul lam₂ 0 s).mul (hr_cont.mono hsub).norm).intervalIntegrable_of_Icc
        hs.1)
  let B : ℝ → ℝ := fun s ↦ Real.exp (-lam₂ * s) * ∫ τ in (0 : ℝ)..s, Real.exp (lam₂ * τ) * ‖r τ‖
  have hB_cont : ContinuousOn B (Set.Icc 0 t) :=
    (continuousOn_exp_mul (-lam₂) 0 t).mul (continuousOn_primitive_zero ht
      (((continuousOn_exp_mul lam₂ 0 t).mul hr_cont.norm).intervalIntegrable_of_Icc ht))
  have hu_step := norm_sub_le_integratingFactor_const ht hu_cont huStar_cont hu huStar
    (fun s _ ↦ rfl) hic₀ (fun s hs ↦ hv_bound s ⟨hs.1.le, hs.2⟩) hint₁
    (((continuousOn_exp_mul lam₁ 0 t).mul hB_cont).intervalIntegrable_of_Icc ht)
  let G : ℝ → ℝ → ℝ := fun s τ ↦ Real.exp ((lam₁ - lam₂) * s + lam₂ * τ) * ‖r τ‖
  have hG_cont : ContinuousOn G.uncurry (Set.Icc (0 : ℝ) t ×ˢ Set.Icc (0 : ℝ) t) :=
    ((by fun_prop : ContinuousOn (fun p : ℝ × ℝ ↦ Real.exp ((lam₁ - lam₂) * p.1 + lam₂ * p.2))
      (Set.Icc (0 : ℝ) t ×ˢ Set.Icc (0 : ℝ) t)).mul
      (hr_cont.comp continuousOn_snd
        fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc (0 : ℝ) t ×ˢ Set.Icc (0 : ℝ) t) ↦ hp.2).norm)
  have houter_eq :
      ∫ s in (0 : ℝ)..t, Real.exp (lam₁ * s) * B s =
        ∫ s in (0 : ℝ)..t, ∫ τ in (0 : ℝ)..s, G s τ := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [B, G]; rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    have hexp : Real.exp (lam₁ * s) * Real.exp (-lam₂ * s) * Real.exp (lam₂ * τ) =
        Real.exp ((lam₁ - lam₂) * s + lam₂ * τ) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [show Real.exp (lam₁ * s) * Real.exp (-lam₂ * s) * (Real.exp (lam₂ * τ) * ‖r τ‖) =
      (Real.exp (lam₁ * s) * Real.exp (-lam₂ * s) * Real.exp (lam₂ * τ)) * ‖r τ‖ by ring, hexp]
  have hswapped_eq :
      Real.exp (-lam₁ * t) * (∫ τ in (0 : ℝ)..t, ∫ s in τ..t, G s τ) =
        ∫ τ in (0 : ℝ)..t, secondOrderGreenKernel lam₁ lam₂ t τ * ‖r τ‖ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    dsimp only [G]; rw [intervalIntegral.integral_mul_const, secondOrderGreenKernel_def]; ring
  change ‖u t - uStar t‖ ≤ Real.exp (-lam₁ * t) * ∫ s in (0 : ℝ)..t, Real.exp (lam₁ * s) * B s
    at hu_step
  rw [houter_eq, integral_triangle_swap ht hG_cont, hswapped_eq] at hu_step
  exact hu_step

/-- Subinterval and single-interval upper bounds for the second-order Green's kernel integral. -/
theorem secondOrder_subinterval_bound {t lam₁ lam₂ MGlob : ℝ} {n : ℕ} {pts : ℕ → ℝ}
    (hpart : IsPartitionOf 0 t n pts) {Rnorm : ℝ → ℝ} {M : ℕ → ℝ}
    (hR_cont : ContinuousOn Rnorm (Set.Icc 0 t))
    (hR_nonneg : ∀ τ ∈ Set.Icc 0 t, 0 ≤ Rnorm τ)
    (hR_loc : ∀ i < n, ∀ τ ∈ Set.Icc (pts i) (pts (i + 1)), Rnorm τ ≤ M i)
    (hM_glob : ∀ i < n, M i ≤ MGlob) :
    0 ≤ ∫ τ in (0 : ℝ)..t, secondOrderGreenKernel lam₁ lam₂ t τ * Rnorm τ ∧
      ∫ τ in (0 : ℝ)..t, secondOrderGreenKernel lam₁ lam₂ t τ * Rnorm τ ≤
        ∑ i ∈ Finset.range n,
          M i * ∫ τ in (pts i)..(pts (i + 1)), secondOrderGreenKernel lam₁ lam₂ t τ ∧
      ∑ i ∈ Finset.range n,
          M i * ∫ τ in (pts i)..(pts (i + 1)), secondOrderGreenKernel lam₁ lam₂ t τ ≤
        MGlob * ∫ τ in (0 : ℝ)..t, secondOrderGreenKernel lam₁ lam₂ t τ :=
  weighted_integral_subinterval_bound hpart
    (continuous_secondOrderGreenKernel lam₁ lam₂ t).continuousOn
    (fun _ hτ ↦ secondOrderGreenKernel_nonneg lam₁ lam₂ hτ.2)
    hR_cont hR_nonneg hR_loc hM_glob

/-- Mesh-refinement convergence of the second-order subinterval bound as
`max_i (pts (i + 1) - pts i) → 0`. -/
theorem secondOrder_subinterval_tendsto_integral {t lam₁ lam₂ : ℝ} (ht : 0 ≤ t) {Rnorm : ℝ → ℝ}
    (hR_cont : ContinuousOn Rnorm (Set.Icc 0 t)) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (n : ℕ) (pts : ℕ → ℝ), IsPartitionOf 0 t n pts →
      (∀ i < n, pts (i + 1) - pts i ≤ δ) →
      0 ≤ (∑ i ∈ Finset.range n,
            sSup (Rnorm '' Set.Icc (pts i) (pts (i + 1))) *
              ∫ τ in (pts i)..(pts (i + 1)), secondOrderGreenKernel lam₁ lam₂ t τ) -
          ∫ τ in (0 : ℝ)..t, secondOrderGreenKernel lam₁ lam₂ t τ * Rnorm τ ∧
        (∑ i ∈ Finset.range n,
            sSup (Rnorm '' Set.Icc (pts i) (pts (i + 1))) *
              ∫ τ in (pts i)..(pts (i + 1)), secondOrderGreenKernel lam₁ lam₂ t τ) -
          ∫ τ in (0 : ℝ)..t, secondOrderGreenKernel lam₁ lam₂ t τ * Rnorm τ ≤ η :=
  weighted_integral_riemannUpperSum_approx ht
    (continuous_secondOrderGreenKernel lam₁ lam₂ t).continuousOn
    (fun _ hτ ↦ secondOrderGreenKernel_nonneg lam₁ lam₂ hτ.2)
    hR_cont hη

end SecondOrderSubintervals

section JordanChainSubintervals

private lemma exp_neg_mul_integral_exp_mul (lam t : ℝ) (g : ℝ → ℝ) :
    Real.exp (-lam * t) * (∫ τ in (0 : ℝ)..t, Real.exp (lam * τ) * g τ) =
      ∫ τ in (0 : ℝ)..t, Real.exp (lam * (τ - t)) * g τ := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  have hexp : Real.exp (-lam * t) * Real.exp (lam * τ) = Real.exp (lam * (τ - t)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← mul_assoc, hexp]

private lemma exp_neg_mul_integral_mul_exp_mul (lam t : ℝ) (w g : ℝ → ℝ) :
    Real.exp (-lam * t) * (∫ τ in (0 : ℝ)..t, w τ * Real.exp (lam * τ) * g τ) =
      ∫ τ in (0 : ℝ)..t, w τ * Real.exp (lam * (τ - t)) * g τ := by
  have hr1 : (fun τ ↦ w τ * Real.exp (lam * τ) * g τ) =
      fun τ ↦ Real.exp (lam * τ) * (w τ * g τ) := by ext τ; ring
  have hr2 : (fun τ ↦ w τ * Real.exp (lam * (τ - t)) * g τ) =
      fun τ ↦ Real.exp (lam * (τ - t)) * (w τ * g τ) := by ext τ; ring
  rw [hr1, hr2, exp_neg_mul_integral_exp_mul]

private lemma integral_sub_left_eq_sq_div_two (τ t : ℝ) :
    ∫ s in τ..t, (s - τ) = (t - τ) ^ 2 / 2 := by
  have hd : ∀ x ∈ Set.uIcc τ t, HasDerivAt (fun s ↦ (s - τ) ^ 2 / 2) (x - τ) x := by
    intro x _
    have h2 : HasDerivAt (fun s ↦ (s - τ) ^ 2) (2 * (x - τ) ^ 1 * 1) x :=
      ((hasDerivAt_id x).sub_const τ).pow 2
    convert h2.div_const 2 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_id.sub continuous_const).intervalIntegrable τ t)]; ring

private lemma jordanStep_bound {t lam omega : ℝ} (ht : 0 ≤ t)
    {u u' uStar uStar' w wStar f r : ℝ → ℂ} {B_prev : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.Icc 0 t))
    (huStar_cont : ContinuousOn uStar (Set.Icc 0 t))
    (hu : ∀ s ∈ Set.Ioo 0 t, HasDerivAt u (u' s) s)
    (huStar : ∀ s ∈ Set.Ioo 0 t, HasDerivAt uStar (uStar' s) s)
    (hsol : ∀ s ∈ Set.Ioo 0 t,
      uStar' s + ((lam : ℂ) + Complex.I * (omega : ℂ)) * uStar s + wStar s = f s)
    (happrox : ∀ s ∈ Set.Ioc 0 t,
      u' s + ((lam : ℂ) + Complex.I * (omega : ℂ)) * u s + w s = f s + r s)
    (hic : u 0 = uStar 0)
    (hr_cont : ContinuousOn r (Set.Icc 0 t))
    (hB_cont : ContinuousOn B_prev (Set.Icc 0 t))
    (hw_bound : ∀ s ∈ Set.Icc 0 t, ‖w s - wStar s‖ ≤ B_prev s)
    (hint : IntervalIntegrable
      (fun s ↦ Complex.exp (((lam * s : ℝ) : ℂ) + Complex.I * ((omega * s : ℝ) : ℂ)) *
        (u' s + ((lam : ℂ) + Complex.I * (omega : ℂ)) * u s - (f s - wStar s))) volume 0 t) :
    ‖u t - uStar t‖ ≤
      Real.exp (-lam * t) * (∫ τ in (0 : ℝ)..t, Real.exp (lam * τ) * ‖r τ‖) +
        Real.exp (-lam * t) * (∫ s in (0 : ℝ)..t, Real.exp (lam * s) * B_prev s) := by
  have hexp_lam := continuousOn_exp_mul lam 0 t
  have hr_int : IntervalIntegrable (fun s ↦ Real.exp (lam * s) * ‖r s‖) volume 0 t :=
    (hexp_lam.mul hr_cont.norm).intervalIntegrable_of_Icc ht
  have hB_int : IntervalIntegrable (fun s ↦ Real.exp (lam * s) * B_prev s) volume 0 t :=
    (hexp_lam.mul hB_cont).intervalIntegrable_of_Icc ht
  have hfun : (fun s ↦ Real.exp (lam * s) * (‖r s‖ + B_prev s)) =
      fun s ↦ Real.exp (lam * s) * ‖r s‖ + Real.exp (lam * s) * B_prev s := by ext s; ring
  have hstep : ‖u t - uStar t‖ ≤
      Real.exp (-lam * t) * ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * (‖r s‖ + B_prev s) :=
    norm_sub_le_integratingFactor_const ht hu_cont huStar_cont hu huStar
      (fun s hs ↦ by have h0 := hsol s hs; linear_combination h0) hic
      (fun s hs ↦ by
        have heq : u' s + ((lam : ℂ) + Complex.I * (omega : ℂ)) * u s - (f s - wStar s) =
            r s - (w s - wStar s) := by have h0 := happrox s hs; linear_combination h0
        rw [heq]; exact (norm_sub_le _ _).trans (add_le_add le_rfl (hw_bound s ⟨hs.1.le, hs.2⟩)))
      hint (hfun ▸ hr_int.add hB_int)
  rw [hfun, intervalIntegral.integral_add hr_int hB_int, mul_add] at hstep
  exact hstep

/-- Third component bound in a length-3 Jordan chain
`u₃' + (λ + i ω) u₃ = f₃ + r₃` with `u₃(0) = u₃*(0)`. -/
theorem jordan3_component3_bound {t lam omega : ℝ} (ht : 0 ≤ t)
    {u₃ u₃' uStar₃ uStar₃' f₃ r₃ : ℝ → ℂ}
    (hu₃_cont : ContinuousOn u₃ (Set.Icc 0 t))
    (huStar₃_cont : ContinuousOn uStar₃ (Set.Icc 0 t))
    (hu₃ : ∀ s ∈ Set.Ioo 0 t, HasDerivAt u₃ (u₃' s) s)
    (huStar₃ : ∀ s ∈ Set.Ioo 0 t, HasDerivAt uStar₃ (uStar₃' s) s)
    (hsol₃ : ∀ s ∈ Set.Ioo 0 t,
      uStar₃' s + ((lam : ℂ) + Complex.I * (omega : ℂ)) * uStar₃ s = f₃ s)
    (happrox₃ : ∀ s ∈ Set.Ioc 0 t,
      u₃' s + ((lam : ℂ) + Complex.I * (omega : ℂ)) * u₃ s = f₃ s + r₃ s)
    (hic₃ : u₃ 0 = uStar₃ 0)
    (hr₃_cont : ContinuousOn r₃ (Set.Icc 0 t))
    (hint₃ : IntervalIntegrable
      (fun s ↦ Complex.exp (((lam * s : ℝ) : ℂ) + Complex.I * ((omega * s : ℝ) : ℂ)) *
        (u₃' s + ((lam : ℂ) + Complex.I * (omega : ℂ)) * u₃ s - f₃ s)) volume 0 t) :
    ‖u₃ t - uStar₃ t‖ ≤
      Real.exp (-lam * t) * ∫ τ in (0 : ℝ)..t, Real.exp (lam * τ) * ‖r₃ τ‖ :=
  norm_sub_le_integratingFactor_const ht hu₃_cont huStar₃_cont hu₃ huStar₃ hsol₃ hic₃
    (fun s hs ↦ by have h0 := happrox₃ s hs; rw [show u₃' s + ((lam : ℂ) +
      Complex.I * (omega : ℂ)) * u₃ s - f₃ s = r₃ s by linear_combination h0])
    hint₃ (((continuousOn_exp_mul lam 0 t).mul hr₃_cont.norm).intervalIntegrable_of_Icc ht)

/-- Second component bound in a length-3 Jordan chain
`u₂' + (λ + i ω) u₂ + u₃ = f₂ + r₂`, `u₃' + (λ + i ω) u₃ = f₃ + r₃`. -/
theorem jordan3_component2_bound {t lam omega : ℝ} (ht : 0 ≤ t)
    {u₂ u₂' uStar₂ uStar₂' f₂ r₂ u₃ u₃' uStar₃ uStar₃' f₃ r₃ : ℝ → ℂ}
    (hu₂_cont : ContinuousOn u₂ (Set.Icc 0 t))
    (huStar₂_cont : ContinuousOn uStar₂ (Set.Icc 0 t))
    (hu₂ : ∀ s ∈ Set.Ioo 0 t, HasDerivAt u₂ (u₂' s) s)
    (huStar₂ : ∀ s ∈ Set.Ioo 0 t, HasDerivAt uStar₂ (uStar₂' s) s)
    (hsol₂ : ∀ s ∈ Set.Ioo 0 t,
      uStar₂' s + ((lam : ℂ) + Complex.I * (omega : ℂ)) * uStar₂ s + uStar₃ s = f₂ s)
    (happrox₂ : ∀ s ∈ Set.Ioc 0 t,
      u₂' s + ((lam : ℂ) + Complex.I * (omega : ℂ)) * u₂ s + u₃ s = f₂ s + r₂ s)
    (hic₂ : u₂ 0 = uStar₂ 0)
    (hr₂_cont : ContinuousOn r₂ (Set.Icc 0 t))
    (hint₂ : IntervalIntegrable
      (fun s ↦ Complex.exp (((lam * s : ℝ) : ℂ) + Complex.I * ((omega * s : ℝ) : ℂ)) *
        (u₂' s + ((lam : ℂ) + Complex.I * (omega : ℂ)) * u₂ s - (f₂ s - uStar₃ s))) volume 0 t)
    (hu₃_cont : ContinuousOn u₃ (Set.Icc 0 t))
    (huStar₃_cont : ContinuousOn uStar₃ (Set.Icc 0 t))
    (hu₃ : ∀ s ∈ Set.Ioo 0 t, HasDerivAt u₃ (u₃' s) s)
    (huStar₃ : ∀ s ∈ Set.Ioo 0 t, HasDerivAt uStar₃ (uStar₃' s) s)
    (hsol₃ : ∀ s ∈ Set.Ioo 0 t,
      uStar₃' s + ((lam : ℂ) + Complex.I * (omega : ℂ)) * uStar₃ s = f₃ s)
    (happrox₃ : ∀ s ∈ Set.Ioc 0 t,
      u₃' s + ((lam : ℂ) + Complex.I * (omega : ℂ)) * u₃ s = f₃ s + r₃ s)
    (hic₃ : u₃ 0 = uStar₃ 0)
    (hr₃_cont : ContinuousOn r₃ (Set.Icc 0 t))
    (hint₃ : ∀ s ∈ Set.Icc 0 t, IntervalIntegrable
      (fun τ ↦ Complex.exp (((lam * τ : ℝ) : ℂ) + Complex.I * ((omega * τ : ℝ) : ℂ)) *
        (u₃' τ + ((lam : ℂ) + Complex.I * (omega : ℂ)) * u₃ τ - f₃ τ)) volume 0 s) :
    ‖u₂ t - uStar₂ t‖ ≤
      Real.exp (-lam * t) * (∫ τ in (0 : ℝ)..t, Real.exp (lam * τ) * ‖r₂ τ‖) +
        Real.exp (-lam * t) * (∫ τ in (0 : ℝ)..t, (t - τ) * Real.exp (lam * τ) * ‖r₃ τ‖) := by
  have hexp_lam := continuousOn_exp_mul lam 0 t
  let I₃ : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, Real.exp (lam * τ) * ‖r₃ τ‖
  let B_prev : ℝ → ℝ := fun s ↦ Real.exp (-lam * s) * I₃ s
  have hI₃_cont : ContinuousOn I₃ (Set.Icc 0 t) :=
    continuousOn_primitive_zero ht ((hexp_lam.mul hr₃_cont.norm).intervalIntegrable_of_Icc ht)
  have hB_prev_cont : ContinuousOn B_prev (Set.Icc 0 t) :=
    (continuousOn_exp_mul (-lam) 0 t).mul hI₃_cont
  have hstep := jordanStep_bound ht hu₂_cont huStar₂_cont hu₂ huStar₂ hsol₂ happrox₂ hic₂
    hr₂_cont hB_prev_cont
    (fun s hs ↦ by
      have hsub : Set.Icc (0 : ℝ) s ⊆ Set.Icc 0 t := Set.Icc_subset_Icc_right hs.2
      exact jordan3_component3_bound hs.1 (hu₃_cont.mono hsub) (huStar₃_cont.mono hsub)
        (fun τ hτ ↦ hu₃ τ ⟨hτ.1, hτ.2.trans_le hs.2⟩)
        (fun τ hτ ↦ huStar₃ τ ⟨hτ.1, hτ.2.trans_le hs.2⟩)
        (fun τ hτ ↦ hsol₃ τ ⟨hτ.1, hτ.2.trans_le hs.2⟩)
        (fun τ hτ ↦ happrox₃ τ ⟨hτ.1, hτ.2.trans hs.2⟩)
        hic₃ (hr₃_cont.mono hsub) (hint₃ s hs))
    hint₂
  let G : ℝ → ℝ → ℝ := fun _ τ ↦ Real.exp (lam * τ) * ‖r₃ τ‖
  have hG_cont : ContinuousOn G.uncurry (Set.Icc (0 : ℝ) t ×ˢ Set.Icc (0 : ℝ) t) :=
    (hexp_lam.mul hr₃_cont.norm).comp continuousOn_snd
      fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc (0 : ℝ) t ×ˢ Set.Icc (0 : ℝ) t) ↦ hp.2
  have hcancel : ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * B_prev s =
      ∫ τ in (0 : ℝ)..t, (t - τ) * Real.exp (lam * τ) * ‖r₃ τ‖ := by
    rw [show ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * B_prev s =
        ∫ s in (0 : ℝ)..t, ∫ τ in (0 : ℝ)..s, G s τ by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [B_prev, I₃, G]
      rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul],
      integral_triangle_swap ht hG_cont]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    dsimp only [G]; rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rwa [hcancel] at hstep

/-- First component bound in a length-3 Jordan chain
`u₁' + (λ + i ω) u₁ + u₂ = f₁ + r₁`, `u₂' + (λ + i ω) u₂ + u₃ = f₂ + r₂`,
`u₃' + (λ + i ω) u₃ = f₃ + r₃`. -/
theorem jordan3_component1_bound {t lam omega : ℝ} (ht : 0 ≤ t)
    {u₁ u₁' uStar₁ uStar₁' f₁ r₁ u₂ u₂' uStar₂ uStar₂' f₂ r₂ u₃ u₃' uStar₃ uStar₃' f₃ r₃ :
      ℝ → ℂ}
    (hu₁_cont : ContinuousOn u₁ (Set.Icc 0 t))
    (huStar₁_cont : ContinuousOn uStar₁ (Set.Icc 0 t))
    (hu₁ : ∀ s ∈ Set.Ioo 0 t, HasDerivAt u₁ (u₁' s) s)
    (huStar₁ : ∀ s ∈ Set.Ioo 0 t, HasDerivAt uStar₁ (uStar₁' s) s)
    (hsol₁ : ∀ s ∈ Set.Ioo 0 t,
      uStar₁' s + ((lam : ℂ) + Complex.I * (omega : ℂ)) * uStar₁ s + uStar₂ s = f₁ s)
    (happrox₁ : ∀ s ∈ Set.Ioc 0 t,
      u₁' s + ((lam : ℂ) + Complex.I * (omega : ℂ)) * u₁ s + u₂ s = f₁ s + r₁ s)
    (hic₁ : u₁ 0 = uStar₁ 0)
    (hr₁_cont : ContinuousOn r₁ (Set.Icc 0 t))
    (hint₁ : IntervalIntegrable
      (fun s ↦ Complex.exp (((lam * s : ℝ) : ℂ) + Complex.I * ((omega * s : ℝ) : ℂ)) *
        (u₁' s + ((lam : ℂ) + Complex.I * (omega : ℂ)) * u₁ s - (f₁ s - uStar₂ s))) volume 0 t)
    (hu₂_cont : ContinuousOn u₂ (Set.Icc 0 t))
    (huStar₂_cont : ContinuousOn uStar₂ (Set.Icc 0 t))
    (hu₂ : ∀ s ∈ Set.Ioo 0 t, HasDerivAt u₂ (u₂' s) s)
    (huStar₂ : ∀ s ∈ Set.Ioo 0 t, HasDerivAt uStar₂ (uStar₂' s) s)
    (hsol₂ : ∀ s ∈ Set.Ioo 0 t,
      uStar₂' s + ((lam : ℂ) + Complex.I * (omega : ℂ)) * uStar₂ s + uStar₃ s = f₂ s)
    (happrox₂ : ∀ s ∈ Set.Ioc 0 t,
      u₂' s + ((lam : ℂ) + Complex.I * (omega : ℂ)) * u₂ s + u₃ s = f₂ s + r₂ s)
    (hic₂ : u₂ 0 = uStar₂ 0)
    (hr₂_cont : ContinuousOn r₂ (Set.Icc 0 t))
    (hint₂ : ∀ s ∈ Set.Icc 0 t, IntervalIntegrable
      (fun τ ↦ Complex.exp (((lam * τ : ℝ) : ℂ) + Complex.I * ((omega * τ : ℝ) : ℂ)) *
        (u₂' τ + ((lam : ℂ) + Complex.I * (omega : ℂ)) * u₂ τ - (f₂ τ - uStar₃ τ))) volume 0 s)
    (hu₃_cont : ContinuousOn u₃ (Set.Icc 0 t))
    (huStar₃_cont : ContinuousOn uStar₃ (Set.Icc 0 t))
    (hu₃ : ∀ s ∈ Set.Ioo 0 t, HasDerivAt u₃ (u₃' s) s)
    (huStar₃ : ∀ s ∈ Set.Ioo 0 t, HasDerivAt uStar₃ (uStar₃' s) s)
    (hsol₃ : ∀ s ∈ Set.Ioo 0 t,
      uStar₃' s + ((lam : ℂ) + Complex.I * (omega : ℂ)) * uStar₃ s = f₃ s)
    (happrox₃ : ∀ s ∈ Set.Ioc 0 t,
      u₃' s + ((lam : ℂ) + Complex.I * (omega : ℂ)) * u₃ s = f₃ s + r₃ s)
    (hic₃ : u₃ 0 = uStar₃ 0)
    (hr₃_cont : ContinuousOn r₃ (Set.Icc 0 t))
    (hint₃ : ∀ s ∈ Set.Icc 0 t, IntervalIntegrable
      (fun τ ↦ Complex.exp (((lam * τ : ℝ) : ℂ) + Complex.I * ((omega * τ : ℝ) : ℂ)) *
        (u₃' τ + ((lam : ℂ) + Complex.I * (omega : ℂ)) * u₃ τ - f₃ τ)) volume 0 s) :
    ‖u₁ t - uStar₁ t‖ ≤
      (∫ τ in (0 : ℝ)..t, Real.exp (lam * (τ - t)) * ‖r₁ τ‖) +
        (∫ τ in (0 : ℝ)..t, (t - τ) * Real.exp (lam * (τ - t)) * ‖r₂ τ‖) +
        (∫ τ in (0 : ℝ)..t, ((t - τ) ^ 2 / 2) * Real.exp (lam * (τ - t)) * ‖r₃ τ‖) := by
  have hexp_lam := continuousOn_exp_mul lam 0 t
  have hexp_neg := continuousOn_exp_mul (-lam) 0 t
  let I₂ : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, Real.exp (lam * τ) * ‖r₂ τ‖
  let I₃ : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, (s - τ) * Real.exp (lam * τ) * ‖r₃ τ‖
  let B_prev : ℝ → ℝ := fun s ↦ Real.exp (-lam * s) * I₂ s + Real.exp (-lam * s) * I₃ s
  have hI₂_cont : ContinuousOn I₂ (Set.Icc 0 t) :=
    continuousOn_primitive_zero ht ((hexp_lam.mul hr₂_cont.norm).intervalIntegrable_of_Icc ht)
  have hI₃a_int : IntervalIntegrable (fun τ ↦ Real.exp (lam * τ) * ‖r₃ τ‖) volume 0 t :=
    (hexp_lam.mul hr₃_cont.norm).intervalIntegrable_of_Icc ht
  have hI₃b_int : IntervalIntegrable (fun τ ↦ τ * (Real.exp (lam * τ) * ‖r₃ τ‖)) volume 0 t :=
    (continuousOn_id.mul (hexp_lam.mul hr₃_cont.norm)).intervalIntegrable_of_Icc ht
  have hI₃_cont : ContinuousOn I₃ (Set.Icc 0 t) := by
    refine ((continuousOn_id.mul (continuousOn_primitive_zero ht hI₃a_int)).sub
      (continuousOn_primitive_zero ht hI₃b_int)).congr fun s hs ↦ ?_
    have hsub : Set.uIcc (0 : ℝ) s ⊆ Set.uIcc 0 t := by
      rw [Set.uIcc_of_le hs.1, Set.uIcc_of_le ht]; exact Set.Icc_subset_Icc_right hs.2
    have hfun : (fun τ ↦ (s - τ) * Real.exp (lam * τ) * ‖r₃ τ‖) =
        fun τ ↦ s * (Real.exp (lam * τ) * ‖r₃ τ‖) - τ * (Real.exp (lam * τ) * ‖r₃ τ‖) := by
      ext τ; ring
    dsimp only [I₃, Pi.sub_apply, Pi.mul_apply, id_eq]
    rw [hfun, intervalIntegral.integral_sub ((hI₃a_int.mono_set hsub).const_mul s)
      (hI₃b_int.mono_set hsub), intervalIntegral.integral_const_mul]
  have hB_prev_cont : ContinuousOn B_prev (Set.Icc 0 t) :=
    (hexp_neg.mul hI₂_cont).add (hexp_neg.mul hI₃_cont)
  have hstep := jordanStep_bound ht hu₁_cont huStar₁_cont hu₁ huStar₁ hsol₁ happrox₁ hic₁
    hr₁_cont hB_prev_cont
    (fun s hs ↦ by
      have hsub : Set.Icc (0 : ℝ) s ⊆ Set.Icc 0 t := Set.Icc_subset_Icc_right hs.2
      exact jordan3_component2_bound hs.1 (hu₂_cont.mono hsub) (huStar₂_cont.mono hsub)
        (fun τ hτ ↦ hu₂ τ ⟨hτ.1, hτ.2.trans_le hs.2⟩)
        (fun τ hτ ↦ huStar₂ τ ⟨hτ.1, hτ.2.trans_le hs.2⟩)
        (fun τ hτ ↦ hsol₂ τ ⟨hτ.1, hτ.2.trans_le hs.2⟩)
        (fun τ hτ ↦ happrox₂ τ ⟨hτ.1, hτ.2.trans hs.2⟩)
        hic₂ (hr₂_cont.mono hsub) (hint₂ s hs)
        (hu₃_cont.mono hsub) (huStar₃_cont.mono hsub)
        (fun τ hτ ↦ hu₃ τ ⟨hτ.1, hτ.2.trans_le hs.2⟩)
        (fun τ hτ ↦ huStar₃ τ ⟨hτ.1, hτ.2.trans_le hs.2⟩)
        (fun τ hτ ↦ hsol₃ τ ⟨hτ.1, hτ.2.trans_le hs.2⟩)
        (fun τ hτ ↦ happrox₃ τ ⟨hτ.1, hτ.2.trans hs.2⟩)
        hic₃ (hr₃_cont.mono hsub) (fun τ hτ ↦ hint₃ τ ⟨hτ.1, hτ.2.trans hs.2⟩))
    hint₁
  have hsplit_prev :
      ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * B_prev s =
        (∫ s in (0 : ℝ)..t, I₂ s) + ∫ s in (0 : ℝ)..t, I₃ s := by
    rw [show (fun s ↦ Real.exp (lam * s) * B_prev s) = fun s ↦ I₂ s + I₃ s by
      ext s; dsimp only [B_prev]
      rw [mul_add, ← mul_assoc, ← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel,
        Real.exp_zero, one_mul, one_mul],
      intervalIntegral.integral_add
        (hI₂_cont.intervalIntegrable_of_Icc ht) (hI₃_cont.intervalIntegrable_of_Icc ht)]
  let G₂ : ℝ → ℝ → ℝ := fun _ τ ↦ Real.exp (lam * τ) * ‖r₂ τ‖
  have hG₂_cont : ContinuousOn G₂.uncurry (Set.Icc (0 : ℝ) t ×ˢ Set.Icc (0 : ℝ) t) :=
    (hexp_lam.mul hr₂_cont.norm).comp continuousOn_snd
      fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc (0 : ℝ) t ×ˢ Set.Icc (0 : ℝ) t) ↦ hp.2
  have hswap_I₂ : ∫ s in (0 : ℝ)..t, I₂ s =
      ∫ τ in (0 : ℝ)..t, (t - τ) * Real.exp (lam * τ) * ‖r₂ τ‖ := by
    change ∫ s in (0 : ℝ)..t, ∫ τ in (0 : ℝ)..s, G₂ s τ = _
    rw [integral_triangle_swap ht hG₂_cont]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    dsimp only [G₂]; rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  let G₃ : ℝ → ℝ → ℝ := fun s τ ↦ (s - τ) * Real.exp (lam * τ) * ‖r₃ τ‖
  have hG₃_cont : ContinuousOn G₃.uncurry (Set.Icc (0 : ℝ) t ×ˢ Set.Icc (0 : ℝ) t) :=
    ((continuousOn_fst.sub continuousOn_snd).mul
      ((hexp_lam.mul hr₃_cont.norm).comp continuousOn_snd
        fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc (0 : ℝ) t ×ˢ Set.Icc (0 : ℝ) t) ↦ hp.2)).congr
      fun p _ ↦ by
        dsimp only [G₃, Function.uncurry, Function.comp_apply, Pi.mul_apply, Pi.sub_apply]
        ring
  have hswap_I₃ : ∫ s in (0 : ℝ)..t, I₃ s =
      ∫ τ in (0 : ℝ)..t, ((t - τ) ^ 2 / 2) * Real.exp (lam * τ) * ‖r₃ τ‖ := by
    change ∫ s in (0 : ℝ)..t, ∫ τ in (0 : ℝ)..s, G₃ s τ = _
    rw [integral_triangle_swap ht hG₃_cont]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [show (fun s ↦ G₃ s τ) = fun s ↦ (s - τ) * (Real.exp (lam * τ) * ‖r₃ τ‖) by
      ext s; dsimp only [G₃]; ring,
      intervalIntegral.integral_mul_const, integral_sub_left_eq_sq_div_two τ t]; ring
  rw [hsplit_prev, hswap_I₂, hswap_I₃, mul_add, exp_neg_mul_integral_exp_mul,
    exp_neg_mul_integral_mul_exp_mul, exp_neg_mul_integral_mul_exp_mul, ← add_assoc] at hstep
  exact hstep

/-- `k`-th Jordan chain subinterval kernel `((t - τ)^k / k!) exp(λ (τ - t))`. -/
noncomputable def jordanSubintervalKernel (k : ℕ) (lam t τ : ℝ) : ℝ :=
  ((t - τ) ^ k / (k.factorial : ℝ)) * Real.exp (lam * (τ - t))

theorem jordanSubintervalKernel_def (k : ℕ) (lam t τ : ℝ) :
    jordanSubintervalKernel k lam t τ =
      ((t - τ) ^ k / (k.factorial : ℝ)) * Real.exp (lam * (τ - t)) := by rfl

/-- Subinterval and single-interval bounds for the `k`-th Jordan chain kernel
`((t - τ)^k / k!) exp(λ (τ - t))`. -/
theorem jordanKernel_subinterval_bound (k : ℕ) {t lam MGlob : ℝ} {n : ℕ} {pts : ℕ → ℝ}
    (hpart : IsPartitionOf 0 t n pts) {Rnorm : ℝ → ℝ} {M : ℕ → ℝ}
    (hR_cont : ContinuousOn Rnorm (Set.Icc 0 t))
    (hR_nonneg : ∀ τ ∈ Set.Icc 0 t, 0 ≤ Rnorm τ)
    (hR_loc : ∀ i < n, ∀ τ ∈ Set.Icc (pts i) (pts (i + 1)), Rnorm τ ≤ M i)
    (hM_glob : ∀ i < n, M i ≤ MGlob) :
    0 ≤ ∫ τ in (0 : ℝ)..t, jordanSubintervalKernel k lam t τ * Rnorm τ ∧
      ∫ τ in (0 : ℝ)..t, jordanSubintervalKernel k lam t τ * Rnorm τ ≤
        ∑ i ∈ Finset.range n,
          M i * ∫ τ in (pts i)..(pts (i + 1)), jordanSubintervalKernel k lam t τ ∧
      ∑ i ∈ Finset.range n,
          M i * ∫ τ in (pts i)..(pts (i + 1)), jordanSubintervalKernel k lam t τ ≤
        MGlob * ∫ τ in (0 : ℝ)..t, jordanSubintervalKernel k lam t τ := by
  have hw_cont : ContinuousOn (fun τ ↦ jordanSubintervalKernel k lam t τ) (Set.Icc 0 t) := by
    change ContinuousOn (fun τ ↦ ((t - τ) ^ k / (k.factorial : ℝ)) * Real.exp (lam * (τ - t))) _
    fun_prop
  exact weighted_integral_subinterval_bound hpart hw_cont
    (fun τ hτ ↦ mul_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr hτ.2) k) (Nat.cast_nonneg _))
      (Real.exp_pos _).le) hR_cont hR_nonneg hR_loc hM_glob

end JordanChainSubintervals

section Counterexamples

/-- Genuine-carrier counterexample for `Papers/arxiv-2207.01114/README.md`
(`## Formalization Notes`, nonconstant-coefficient proof when `t₀ ≠ 0`):
at `t₀ = 1`, `t' = 2`, `p ≡ 0`, `q ≡ 0`, `f ≡ 0`, `u*(t) ≡ 1`, `u(t) = 1 + (t - 1)`, `ε = 1`,
all hypotheses hold, `‖u(3) - u*(3)‖ = 2`, whereas `ε * t * (1 + M)` with
`M = sup_{τ ∈ [1, 2]} φ(τ) / (τ exp(P(τ))) = -1 / 2` evaluates to `3 / 2 < 2`. -/
theorem errata_nonconstant_proof_t0_nonzero_counterexample :
    let p : ℝ → ℝ := fun _ ↦ 0
    let uStar : ℝ → ℂ := fun _ ↦ 1
    let u : ℝ → ℂ := fun t ↦ 1 + ((t - 1 : ℝ) : ℂ)
    let M : ℝ := sSup ((fun τ ↦ nonconstPhi p 1 τ / (τ * Real.exp (nonconstAntideriv p 1 τ))) ''
      Set.Icc (1 : ℝ) 2)
    u 1 = uStar 1 ∧
      (∀ τ : ℝ, ‖deriv u τ + ((p τ : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) * u τ - 0‖ ≤ 1) ∧
      (∀ τ : ℝ, (2 : ℝ) ≤ τ → 0 ≤ p τ) ∧
      ‖u 3 - uStar 3‖ = 2 ∧
      M = -1 / 2 ∧
      (1 : ℝ) * 3 * (1 + M) < ‖u 3 - uStar 3‖ := by
  intro p uStar u M
  have hu_deriv : ∀ τ : ℝ, HasDerivAt u (1 : ℂ) τ := fun τ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ ((x - 1 : ℝ) : ℂ)) (1 : ℂ) τ := by
      simpa using ((hasDerivAt_id τ).sub_const (1 : ℝ)).ofReal_comp
    convert (hasDerivAt_const τ (1 : ℂ)).add h1 using 1; simp
  have hP : ∀ τ : ℝ, nonconstAntideriv p 1 τ = 0 := fun τ ↦ by simp [nonconstAntideriv_def, p]
  have hphi : ∀ τ : ℝ, nonconstPhi p 1 τ = -1 := fun τ ↦ by simp [nonconstPhi_def, hP, p]
  have hquot : ∀ τ ∈ Set.Icc (1 : ℝ) 2,
      nonconstPhi p 1 τ / (τ * Real.exp (nonconstAntideriv p 1 τ)) = -1 / τ := fun τ _ ↦ by
    rw [hphi τ, hP τ, Real.exp_zero, mul_one]
  have hub : ∀ y ∈ (fun τ ↦ nonconstPhi p 1 τ / (τ * Real.exp (nonconstAntideriv p 1 τ))) ''
      Set.Icc (1 : ℝ) 2, y ≤ -1 / 2 := by
    rintro y ⟨τ, hτ, rfl⟩; dsimp only; rw [hquot τ hτ, neg_div, neg_div, neg_le_neg_iff]
    exact one_div_le_one_div_of_le (by linarith [hτ.1]) hτ.2
  have h2_mem : (2 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := Set.right_mem_Icc.mpr (by norm_num)
  have hM : M = -1 / 2 := le_antisymm (csSup_le ⟨_, ⟨2, h2_mem, rfl⟩⟩ hub)
    (le_csSup ⟨-1 / 2, hub⟩ ⟨2, h2_mem, by dsimp only; rw [hquot 2 h2_mem]⟩)
  have hnorm3 : ‖u 3 - uStar 3‖ = 2 := by
    rw [show u 3 - uStar 3 = (2 : ℂ) by simp only [u, uStar]; push_cast; ring]; norm_num
  refine ⟨by simp [u, uStar], fun τ ↦ ?_, fun _ _ ↦ le_rfl, hnorm3, hM, by linarith⟩
  rw [(hu_deriv τ).deriv]; simp [p]

/-- Genuine-carrier counterexample for `Papers/arxiv-2207.01114/README.md`
(`## Formalization Notes`, unshifted second-order bound when `t₀ ≠ 0`):
at `t₀ = -1`, `lam₁ = 0`, `lam₂ = 0`, `u*(t) ≡ 1` (`u₀* = 1 ≠ 0`), `u(t) = 1 + (t + 1)^2 / 2`,
`ε = 1`, `u` satisfies the initial conditions at `t₀ = -1` and residual bound `‖u''‖ = 1 ≤ 1`,
and `‖u(0) - u*(0)‖ = 1 / 2`, whereas `ε t^2 / 2` evaluated at `t = 0` yields `0`. -/
theorem errata_secondOrder_t0_nonzero_counterexample :
    let uStar : ℝ → ℂ := fun _ ↦ 1
    let u : ℝ → ℂ := fun t ↦ 1 + ((t + 1 : ℝ) : ℂ) ^ 2 / 2
    uStar (-1) ≠ 0 ∧
      (∀ τ : ℝ, iteratedDeriv 2 uStar τ = 0) ∧
      u (-1) = uStar (-1) ∧
      deriv u (-1) = deriv uStar (-1) ∧
      (∀ τ : ℝ, ‖iteratedDeriv 2 u τ‖ ≤ 1) ∧
      ‖u 0 - uStar 0‖ = 1 / 2 ∧
      (1 : ℝ) * (0 : ℝ) ^ 2 / 2 < ‖u 0 - uStar 0‖ := by
  intro uStar u
  have hu1 : ∀ τ : ℝ, HasDerivAt u ((τ + 1 : ℝ) : ℂ) τ := fun τ ↦ by
    have hbase : HasDerivAt (fun x : ℝ ↦ ((x + 1 : ℝ) : ℂ)) (1 : ℂ) τ := by
      simpa using ((hasDerivAt_id τ).add_const (1 : ℝ)).ofReal_comp
    convert (hasDerivAt_const τ (1 : ℂ)).add ((hbase.pow 2).div_const (2 : ℂ)) using 1
    push_cast; ring
  have hderiv_u : deriv u = fun τ : ℝ ↦ ((τ + 1 : ℝ) : ℂ) := funext fun τ ↦ (hu1 τ).deriv
  have hu2 : ∀ τ : ℝ, HasDerivAt (deriv u) (1 : ℂ) τ := fun τ ↦ by
    rw [hderiv_u]; simpa using ((hasDerivAt_id τ).add_const (1 : ℝ)).ofReal_comp
  have hiter2 : ∀ τ : ℝ, iteratedDeriv 2 u τ = 1 := fun τ ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hu2 τ).deriv
  have hnorm0 : ‖u 0 - uStar 0‖ = 1 / 2 := by
    rw [show u 0 - uStar 0 = (1 / 2 : ℂ) by simp only [u, uStar]; push_cast; ring]; norm_num
  refine ⟨by simp [uStar], fun τ ↦ by simp [uStar, iteratedDeriv_succ],
    by simp [u, uStar], by rw [hderiv_u]; simp [uStar],
    fun τ ↦ by rw [hiter2 τ]; norm_num, hnorm0, by linarith⟩

/-- Literal repeated-index formula `H_k^{lit}(t; λ) := ∑_{j=1}^k h_k(t; λ)` (summing `h_k`
instead of `h_j`). -/
noncomputable def jordanErrHLiteral (k : ℕ) (lam t₀ t : ℝ) : ℝ :=
  ∑ _j ∈ Finset.Icc 1 k,
    (1 / lam ^ k) *
      (1 - ∑ m ∈ Finset.range k,
        (lam ^ m * (t - t₀) ^ m / (m.factorial : ℝ)) * Real.exp (lam * (t₀ - t)))

theorem jordanErrHLiteral_def (k : ℕ) (lam t₀ t : ℝ) :
    jordanErrHLiteral k lam t₀ t =
      ∑ _j ∈ Finset.Icc 1 k,
        (1 / lam ^ k) *
          (1 - ∑ m ∈ Finset.range k,
            (lam ^ m * (t - t₀) ^ m / (m.factorial : ℝ)) * Real.exp (lam * (t₀ - t))) := by rfl

/-- Genuine-carrier counterexample for `Papers/arxiv-2207.01114/README.md`
(`## Formalization Notes`, repeated-index typo in `H_k`):
for `k = 2`, `lam = 1 / 2`, `t₀ = 0`, the literal formula `H_2^{lit}(t; 1/2) = 2 h_2(t; 1/2)`
converges to `8` as `t → ∞` (so `H_2^{lit}(t; 1/2) > 6` for sufficiently large `t`),
exceeding the upper bound `∑_{j=1}^2 (1/2)^{-j} = 2 + 4 = 6`. -/
theorem errata_jordanErrHSum_typo_counterexample :
    (∑ j ∈ Finset.Icc 1 2, (1 / ((1 / 2 : ℝ) ^ j))) = 6 ∧
      Tendsto (fun t ↦ jordanErrHLiteral 2 (1 / 2) 0 t) atTop (𝓝 8) ∧
      ∀ᶠ t in atTop, (6 : ℝ) < jordanErrHLiteral 2 (1 / 2) 0 t := by
  have hsum6 : (∑ j ∈ Finset.Icc 1 2, (1 / ((1 / 2 : ℝ) ^ j))) = 6 := by
    simp [Finset.sum_Icc_succ_top]; norm_num
  have hformula : ∀ t : ℝ, jordanErrHLiteral 2 (1 / 2) 0 t =
      8 * (1 - (1 + (1 / 2) * t) * Real.exp (-((1 / 2) * t))) := fun t ↦ by
    rw [jordanErrHLiteral_def]; simp [Finset.sum_range_succ]; ring
  have hlim_lin :
      Tendsto (fun t : ℝ ↦ (1 + (1 / 2) * t) * Real.exp (-((1 / 2) * t))) atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun y : ℝ ↦ y * Real.exp (-y)) atTop (𝓝 0) := by
      simpa [Real.exp_neg] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hscale : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * t) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) tendsto_id
    have hsum := ((Real.tendsto_exp_neg_atTop_nhds_zero).comp hscale).add (hexp0.comp hscale)
    rw [zero_add] at hsum
    exact hsum.congr fun t ↦ by dsimp only [Function.comp_apply]; ring
  have htend : Tendsto (fun t ↦ jordanErrHLiteral 2 (1 / 2) 0 t) atTop (𝓝 8) := by
    have h := (tendsto_const_nhds (x := (8 : ℝ))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim_lin)
    norm_num at h
    exact h.congr fun t ↦ (hformula t).symm
  exact ⟨hsum6, htend, htend.eventually (lt_mem_nhds (by norm_num))⟩

end Counterexamples

end Papers.arxiv_2207_01114
