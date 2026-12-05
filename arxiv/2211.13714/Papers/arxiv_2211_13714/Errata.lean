module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Mendy, Babacar M. Ndiaye,
   Diaraf Seck, and Idrissa Ly, "The Wade Formula and the oil price fluctuation: An Optimal
   Control Theory approach", arXiv:2211.13714v1 (2022-11-24), https://arxiv.org/abs/2211.13714.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2211_13714.FlowAndTimeReversal
public import Papers.arxiv_2211_13714.OptimalControl

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Counterexamples and Repaired Formulations for Section 3 and Sections 3.1–3.2

Formalizes standing-assumption-compliant counterexamples on genuine carriers paired with their
sharp repaired statements for four statement discrepancies in Pierre Mendy, Babacar M. Ndiaye,
Diaraf Seck, and Idrissa Ly, *The Wade Formula and the oil price fluctuation: An Optimal Control
Theory approach* (`arXiv:2211.13714v1`, `2022-11-24`):

1. **Section 3.2 time-reversed ODE sign (`timeReversedODE_sign_erratum`)**: under `t = T - s`,
   `Y(s) = R(T - s)` solves `Y'(s) = v(T - s) - α(T - s) Y(s)` rather than
   `-v(T - s) + α Y(s)`.
2. **Section 3 time-dependent growth rate (`timeDependentAlpha_formula_erratum`)**: when `α(t)`
   varies in time, the costate is `c₀ * exp (-∫₀ᵗ α(u) du)` (`wadeOptimalDemand`), not
   `c₀ * exp (-α(t) * t)` or `c₀ * exp (-α(0) * t)`.
3. **Section 3 power exponent `m` (`wade_evenPow_fixedEndpoint_optimal_demand`,
   `missing_exponent_two_erratum`)**: the quadratic optimal demand formula requires `m = 2`; for
   even powers `m = 2 * (k + 1)` (`k = 1`, `m = 4`), the optimal demand carries exponent
   `-(m / (m - 1)) = -4 / 3` rather than `-2`.
4. **Sections 3.1–3.2 affine endpoint parameterization (`affineCondition_endpoint_repair`,
   `interpolation_endpoint_erratum`)**: `Q₀ + (k / (t₀ + h)) * (Q* - Q₀)` fails to hit `Q₀` at
   `k = t₀` when `t₀ ≠ 0` and `Q* ≠ Q₀`, whereas `affineCondition t₀ h Q₀ Q*` hits `Q₀` at `t₀`
   and `Q*` at `t₀ + h`.

## Main declarations

- `Papers.arxiv_2211_13714.timeReversedODE_sign_erratum`
- `Papers.arxiv_2211_13714.timeDepAlphaMultiplier`,
  `Papers.arxiv_2211_13714.timeDepAlphaDemand`,
  `Papers.arxiv_2211_13714.timeDepAlphaReserves`,
  `Papers.arxiv_2211_13714.timeDependentAlpha_formula_erratum`
- `Papers.arxiv_2211_13714.wadeEvenPowOptimalDemand`,
  `Papers.arxiv_2211_13714.wade_evenPow_fixedEndpoint_optimal_demand`,
  `Papers.arxiv_2211_13714.quarticDemandScale`,
  `Papers.arxiv_2211_13714.quarticOptimalDemand`,
  `Papers.arxiv_2211_13714.quarticOptimalReserves`,
  `Papers.arxiv_2211_13714.missing_exponent_two_erratum`
- `Papers.arxiv_2211_13714.affineCondition_endpoint_repair`,
  `Papers.arxiv_2211_13714.interpolation_endpoint_erratum`

## Source correspondence

- `The_Wade_Formula_and_the_oil_price_fluctuation.tex`:
  - Section 3 (lines 82–93 and 126–132): time-dependent `α(t)` claim and missing `m = 2` hypothesis.
  - Section 3.1 (line 162): initial-condition parameterization `Q_k`.
  - Section 3.2 (lines 176 and 184): time-reversed state ODE sign and terminal parameterization
    `R_T(k)`.
-/

@[expose] public section

open MeasureTheory Set

namespace Papers.arxiv_2211_13714

private lemma hasDerivWithinAt_primitive_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun x ↦ ∫ s in a..x, f s) (f t) (Icc a b) t := by
  have : Fact (t ∈ Icc a b) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hf.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf t ht)

/-! ### 1. Section 3.2 Time-Reversed Reserves ODE Sign Discrepancy -/

section TimeReversedODESign

/-- Counterexample and repaired formulation for the Section 3.2 time-reversed reserves ODE:
with `T = 1`, `α₀ = 1 / 2 ∈ [0, 1)`, `v = 0`, and positive reserves `R t = Real.exp (t / 2)`
solving `IsReservesIVPOn (fun _ ↦ 1 / 2) 0 R (Icc 0 1) 0 1`, the time-reversed curve
`Y := timeReverse 1 R` satisfies the repaired ODE `Y'(s) = v (1 - s) - (1 / 2) * Y s` on
`[0, 1]`, yet fails the unreversed-sign ODE `Y'(s) = -v (1 - s) + (1 / 2) * Y s` at every
`s ∈ [0, 1]`. -/
theorem timeReversedODE_sign_erratum :
    (1 / 2 : ℝ) ∈ Ico (0 : ℝ) 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 < Real.exp (t / 2)) ∧
      IsReservesIVPOn (fun _ ↦ 1 / 2) (fun _ ↦ 0) (fun t ↦ Real.exp (t / 2)) (Icc 0 1) 0 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (timeReverse 1 (fun t ↦ Real.exp (t / 2)))
          (timeReverse 1 (fun _ ↦ 0) s -
            (1 / 2) * timeReverse 1 (fun t ↦ Real.exp (t / 2)) s) (Icc 0 1) s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        ¬ HasDerivWithinAt (timeReverse 1 (fun t ↦ Real.exp (t / 2)))
          (-timeReverse 1 (fun _ ↦ 0) s +
            (1 / 2) * timeReverse 1 (fun t ↦ Real.exp (t / 2)) s) (Icc 0 1) s) := by
  have hα_mem : (1 / 2 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hR_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < Real.exp (t / 2) := fun t _ ↦ Real.exp_pos _
  have hivp :
      IsReservesIVPOn (fun _ ↦ 1 / 2) (fun _ ↦ 0) (fun t ↦ Real.exp (t / 2)) (Icc 0 1) 0 1 := by
    refine isReservesIVPOn_iff.mpr ⟨isReservesSolutionOn_iff.mpr fun t _ ↦ ?_, ?_⟩
    · have harg : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2 : ℝ) t := by
        simpa only [one_div] using (hasDerivAt_id' t).div_const (2 : ℝ)
      refine (harg.exp.hasDerivWithinAt).congr_deriv ?_
      simp only [reservesRHS_apply]
      ring
    · simp only [zero_div, Real.exp_zero]
  have hrep : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (timeReverse 1 (fun t ↦ Real.exp (t / 2)))
        (timeReverse 1 (fun _ ↦ 0) s -
          (1 / 2) * timeReverse 1 (fun t ↦ Real.exp (t / 2)) s) (Icc 0 1) s := by
    have hsol := isReservesSolutionOn_timeReverse_iff.mp hivp.1
    intro s hs
    simpa only [timeReverse_apply] using hsol s hs
  have hrefute : ∀ s ∈ Icc (0 : ℝ) 1,
      ¬ HasDerivWithinAt (timeReverse 1 (fun t ↦ Real.exp (t / 2)))
        (-timeReverse 1 (fun _ ↦ 0) s +
          (1 / 2) * timeReverse 1 (fun t ↦ Real.exp (t / 2)) s) (Icc 0 1) s := by
    intro s hs hbad
    have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) s := uniqueDiffOn_Icc zero_lt_one s hs
    have heq := ((hrep s hs).derivWithin hu).symm.trans (hbad.derivWithin hu)
    simp only [timeReverse_apply] at heq
    have hexp_pos : 0 < Real.exp ((1 - s) / 2) := Real.exp_pos _
    linarith
  exact ⟨hα_mem, hR_pos, hivp, hrep, hrefute⟩

end TimeReversedODESign

/-! ### 2. Section 3 Time-Dependent Growth Rate Discrepancy -/

section TimeDependentAlpha

/-- Normalization multiplier `c_true > 0` steering `timeDepAlphaReserves` from `1` to `0` on
`[0, 1]` under the time-varying reserve growth rate `α(t) = t / 2`, price `p ≡ 30`, and
benchmark `P₀ = 29`. -/
noncomputable def timeDepAlphaMultiplier : ℝ :=
  2 / ∫ s in (0 : ℝ)..1, Real.exp (-(s ^ 2 / 2))

/-- Definitional unfolding of `timeDepAlphaMultiplier`. -/
theorem timeDepAlphaMultiplier_def :
    timeDepAlphaMultiplier = 2 / ∫ s in (0 : ℝ)..1, Real.exp (-(s ^ 2 / 2)) :=
  rfl

/-- Repaired optimal importing-country demand `wadeOptimalDemand` for the time-varying rate
`α(t) = t / 2` on `[0, 1]` with `P₀ = wadeWinWinPrice`, `p ≡ 30`, and multiplier
`timeDepAlphaMultiplier`. -/
noncomputable def timeDepAlphaDemand (t : ℝ) : ℝ :=
  wadeOptimalDemand (fun _ ↦ wadeWinWinPrice) (fun _ ↦ 30) (fun u ↦ u / 2)
    timeDepAlphaMultiplier t

/-- Function-level unfolding of `timeDepAlphaDemand`. -/
theorem timeDepAlphaDemand_def :
    timeDepAlphaDemand =
      wadeOptimalDemand (fun _ ↦ wadeWinWinPrice) (fun _ ↦ 30) (fun u ↦ u / 2)
        timeDepAlphaMultiplier :=
  rfl

/-- Pointwise evaluation of `timeDepAlphaDemand`. -/
@[simp, grind =]
theorem timeDepAlphaDemand_apply (t : ℝ) :
    timeDepAlphaDemand t =
      wadeOptimalDemand (fun _ ↦ wadeWinWinPrice) (fun _ ↦ 30) (fun u ↦ u / 2)
        timeDepAlphaMultiplier t :=
  rfl

/-- Optimal reserves trajectory `reservesExplicitSol` driven by `timeDepAlphaDemand` and
`w = 0` from initial stock `Q = 1` under growth rate `α(t) = t / 2`. -/
noncomputable def timeDepAlphaReserves (t : ℝ) : ℝ :=
  reservesExplicitSol (fun u ↦ u / 2) (timeDepAlphaDemand + fun _ ↦ 0) 0 1 t

/-- Function-level unfolding of `timeDepAlphaReserves`. -/
theorem timeDepAlphaReserves_def :
    timeDepAlphaReserves =
      reservesExplicitSol (fun u ↦ u / 2) (timeDepAlphaDemand + fun _ ↦ 0) 0 1 :=
  rfl

/-- Pointwise evaluation of `timeDepAlphaReserves`. -/
@[simp, grind =]
theorem timeDepAlphaReserves_apply (t : ℝ) :
    timeDepAlphaReserves t =
      reservesExplicitSol (fun u ↦ u / 2) (timeDepAlphaDemand + fun _ ↦ 0) 0 1 t :=
  rfl

private lemma integral_half_id (t : ℝ) : ∫ u in (0 : ℝ)..t, u / 2 = t ^ 2 / 4 := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) t, HasDerivAt (fun y : ℝ ↦ y ^ 2 / 4) (x / 2) x := fun x _ ↦ by
    refine ((hasDerivAt_pow 2 x).div_const (4 : ℝ)).congr_deriv ?_
    ring
  have hint : IntervalIntegrable (fun y : ℝ ↦ y / 2) volume 0 t :=
    (continuous_id.div_const (2 : ℝ)).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero]
    using hftc

private lemma integral_exp_neg_half_sq_pos : 0 < ∫ s in (0 : ℝ)..1, Real.exp (-(s ^ 2 / 2)) := by
  have hcont : ContinuousOn (fun s : ℝ ↦ Real.exp (-(s ^ 2 / 2))) (Icc 0 1) :=
    (Real.continuous_exp.comp ((continuous_pow 2).div_const 2).neg).continuousOn
  exact intervalIntegral.integral_pos zero_lt_one hcont (fun s _ ↦ (Real.exp_pos _).le)
    ⟨0, left_mem_Icc.mpr zero_le_one, Real.exp_pos _⟩

/-- Counterexample and repaired formulation for the Section 3 claim that the constant-rate
optimal demand formula applies verbatim to time-dependent growth rates `α(t)`:
with `T = 1`, `α(t) = t / 2 ∈ [0, 1)` on `[0, 1]`, `p ≡ 30 > 29`, `P₀ = 29`, `w = 0`, `Q = 1`,
and `R_T = 0`, the pair `(timeDepAlphaReserves, timeDepAlphaDemand)` with
`timeDepAlphaMultiplier > 0` hits `R*(1) = 0`, globally and uniquely minimizes the quadratic
super-cost among fixed-endpoint admissible processes, yet `timeDepAlphaDemand` disagrees with both
naive constant-formula substitutions `c₀ * exp (-(α t) * t) / (2 * (p t - 29)^2)` and
`c₀ * exp (-(α 0) * t) / (2 * (p t - 29)^2)` for every `c₀ : ℝ`. -/
theorem timeDependentAlpha_formula_erratum :
    (∀ t ∈ Icc (0 : ℝ) 1, t / 2 ∈ Ico (0 : ℝ) 1) ∧
      0 < timeDepAlphaMultiplier ∧
      Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics (fun t ↦ t / 2) (fun _ ↦ 0))
        (wadeCost (fun _ ↦ wadeWinWinPrice) (fun _ ↦ 30) 2) univ 0 1 1
        timeDepAlphaReserves timeDepAlphaDemand ∧
      timeDepAlphaReserves 1 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ timeDepAlphaReserves t ∧ 0 < timeDepAlphaDemand t) ∧
      (∀ (R a : ℝ → ℝ),
        Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics (fun t ↦ t / 2) (fun _ ↦ 0))
          (wadeCost (fun _ ↦ wadeWinWinPrice) (fun _ ↦ 30) 2) univ 0 1 1 R a →
        R 1 = 0 →
        Dynamics.bolzaCost (wadeCost (fun _ ↦ wadeWinWinPrice) (fun _ ↦ 30) 2)
          (fun _ ↦ 0) 0 1 timeDepAlphaReserves timeDepAlphaDemand ≤
          Dynamics.bolzaCost (wadeCost (fun _ ↦ wadeWinWinPrice) (fun _ ↦ 30) 2)
            (fun _ ↦ 0) 0 1 R a) ∧
      (∀ (R a : ℝ → ℝ),
        ContinuousOn a (Icc 0 1) →
        Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics (fun t ↦ t / 2) (fun _ ↦ 0))
          (wadeCost (fun _ ↦ wadeWinWinPrice) (fun _ ↦ 30) 2) univ 0 1 1 R a →
        R 1 = 0 →
        Dynamics.bolzaCost (wadeCost (fun _ ↦ wadeWinWinPrice) (fun _ ↦ 30) 2)
          (fun _ ↦ 0) 0 1 R a ≤
          Dynamics.bolzaCost (wadeCost (fun _ ↦ wadeWinWinPrice) (fun _ ↦ 30) 2)
            (fun _ ↦ 0) 0 1 timeDepAlphaReserves timeDepAlphaDemand →
        ∀ t ∈ Icc (0 : ℝ) 1, a t = timeDepAlphaDemand t ∧ R t = timeDepAlphaReserves t) ∧
      (∀ c₀ : ℝ, ¬ ∀ t ∈ Icc (0 : ℝ) 1,
        timeDepAlphaDemand t = c₀ * Real.exp (-(t / 2) * t) / (2 * ((30 : ℝ) - 29) ^ 2)) ∧
      (∀ c₀ : ℝ, ¬ ∀ t ∈ Icc (0 : ℝ) 1,
        timeDepAlphaDemand t =
          c₀ * Real.exp (-((0 : ℝ) / 2) * t) / (2 * ((30 : ℝ) - 29) ^ 2)) := by
  let α : ℝ → ℝ := fun t ↦ t / 2
  let P₀ : ℝ → ℝ := fun _ ↦ wadeWinWinPrice
  let p : ℝ → ℝ := fun _ ↦ 30
  let w : ℝ → ℝ := fun _ ↦ 0
  have hα_mem : ∀ t ∈ Icc (0 : ℝ) 1, α t ∈ Ico (0 : ℝ) 1 := fun t ht ↦ by
    dsimp only [α]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hα_cont : ContinuousOn α (Icc 0 1) := (continuous_id.div_const (2 : ℝ)).continuousOn
  have hp_ne : ∀ t ∈ Icc (0 : ℝ) 1, p t ≠ P₀ t := fun t _ ↦ by
    simp only [p, P₀, wadeWinWinPrice_def]
    norm_num
  have hc_pos : 0 < timeDepAlphaMultiplier := by
    rw [timeDepAlphaMultiplier_def]
    exact div_pos two_pos integral_exp_neg_half_sq_pos
  have ha_cont : ContinuousOn timeDepAlphaDemand (Icc 0 1) :=
    continuousOn_wadeOptimalDemand hα_cont continuousOn_const continuousOn_const hp_ne
      timeDepAlphaMultiplier
  have hadm_star :
      Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics α w) (wadeCost P₀ p 2) univ 0 1 1
        timeDepAlphaReserves timeDepAlphaDemand := by
    simpa only [timeDepAlphaReserves_def, α, w, P₀, p] using
      isPiecewiseAdmissibleProcess_of_continuousControl (Ω := univ) (m := 2) (Q := 1)
        zero_le_one hα_cont continuousOn_const continuousOn_const continuousOn_const
        ha_cont fun _ _ ↦ trivial
  have hdem_eq (t : ℝ) :
      timeDepAlphaDemand t = (timeDepAlphaMultiplier / 2) * Real.exp (-(t ^ 2 / 4)) := by
    rw [timeDepAlphaDemand_apply, wadeOptimalDemand_apply, integral_half_id, wadeWinWinPrice_def]
    norm_num
    ring
  have hweighted_eq (s : ℝ) :
      Real.exp (-(∫ u in (0 : ℝ)..s, α u)) * timeDepAlphaDemand s =
        (timeDepAlphaMultiplier / 2) * Real.exp (-(s ^ 2 / 2)) := by
    rw [integral_half_id, hdem_eq, ← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hint_one :
      ∫ s in (0 : ℝ)..1, Real.exp (-(∫ u in (0 : ℝ)..s, α u)) * timeDepAlphaDemand s = 1 := by
    have hcongr :
        (∫ s in (0 : ℝ)..1, Real.exp (-(∫ u in (0 : ℝ)..s, α u)) * timeDepAlphaDemand s) =
          (timeDepAlphaMultiplier / 2) * ∫ s in (0 : ℝ)..1, Real.exp (-(s ^ 2 / 2)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ hweighted_eq s
    rw [hcongr, timeDepAlphaMultiplier_def]
    have hI_ne : (∫ s in (0 : ℝ)..1, Real.exp (-(s ^ 2 / 2))) ≠ 0 :=
      integral_exp_neg_half_sq_pos.ne'
    field_simp [hI_ne]
  have hterm_star : timeDepAlphaReserves 1 = 0 := by
    have hivp := isReservesIVPOn_reservesExplicitSol_Icc (α := α) (v := timeDepAlphaDemand + w)
      hα_cont (ha_cont.add continuousOn_const) 1
    refine (reserves_endpoint_eq_iff_integral zero_le_one hα_cont ha_cont continuousOn_const
      hivp).mpr ?_
    simpa only [w, mul_zero, intervalIntegral.integral_zero, sub_zero] using hint_one
  have hnonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ timeDepAlphaReserves t ∧ 0 < timeDepAlphaDemand t := by
    intro t ht
    refine ⟨?_, ?_⟩
    · have hg_cont : Continuous (fun s : ℝ ↦ Real.exp (-(s ^ 2 / 2))) :=
        Real.continuous_exp.comp ((continuous_pow 2).div_const 2).neg
      have hint_g :
          IntervalIntegrable (fun s : ℝ ↦ Real.exp (-(∫ u in (0 : ℝ)..s, α u)) *
            timeDepAlphaDemand s) volume 0 t :=
        ((hg_cont.const_mul (timeDepAlphaMultiplier / 2)).intervalIntegrable 0 t).congr
          fun s _ ↦ (hweighted_eq s).symm
      have hint_tail :
          IntervalIntegrable (fun s : ℝ ↦ Real.exp (-(∫ u in (0 : ℝ)..s, α u)) *
            timeDepAlphaDemand s) volume t 1 :=
        ((hg_cont.const_mul (timeDepAlphaMultiplier / 2)).intervalIntegrable t 1).congr
          fun s _ ↦ (hweighted_eq s).symm
      have hadd := intervalIntegral.integral_add_adjacent_intervals hint_g hint_tail
      have htail_nonneg :
          0 ≤ ∫ s in t..1, Real.exp (-(∫ u in (0 : ℝ)..s, α u)) * timeDepAlphaDemand s := by
        refine intervalIntegral.integral_nonneg ht.2 fun s _ ↦ ?_
        rw [hweighted_eq]
        exact mul_nonneg (by positivity) (Real.exp_pos _).le
      have hint_le :
          ∫ s in (0 : ℝ)..t, Real.exp (-(∫ u in (0 : ℝ)..s, α u)) * timeDepAlphaDemand s ≤ 1 := by
        linarith [hadd, hint_one, htail_nonneg]
      have hsub_eq :
          ∫ s in (0 : ℝ)..t, Real.exp (-(∫ u in (0 : ℝ)..s, α u)) *
            ((timeDepAlphaDemand + w) s) =
            ∫ s in (0 : ℝ)..t, Real.exp (-(∫ u in (0 : ℝ)..s, α u)) * timeDepAlphaDemand s :=
        intervalIntegral.integral_congr fun s _ ↦ by simp only [w, Pi.add_apply, add_zero]
      rw [timeDepAlphaReserves_apply, reservesExplicitSol_apply]
      change 0 ≤ Real.exp (∫ u in (0 : ℝ)..t, α u) *
        (1 - ∫ s in (0 : ℝ)..t, Real.exp (-(∫ u in (0 : ℝ)..s, α u)) *
          ((timeDepAlphaDemand + w) s))
      rw [hsub_eq]
      exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hint_le)
    · rw [hdem_eq]
      exact mul_pos (by positivity) (Real.exp_pos _)
  have hopt :
      ∀ (R a : ℝ → ℝ),
        Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics α w) (wadeCost P₀ p 2) univ 0 1 1
          R a →
        R 1 = 0 →
        Dynamics.bolzaCost (wadeCost P₀ p 2) (fun _ ↦ 0) 0 1
            timeDepAlphaReserves timeDepAlphaDemand ≤
          Dynamics.bolzaCost (wadeCost P₀ p 2) (fun _ ↦ 0) 0 1 R a :=
    fun R a hadm hterm ↦ wade_fixedEndpoint_global_min zero_le_one hα_cont continuousOn_const
      continuousOn_const continuousOn_const hp_ne hterm_star hadm hterm
  have huniq :
      ∀ (R a : ℝ → ℝ),
        ContinuousOn a (Icc 0 1) →
        Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics α w) (wadeCost P₀ p 2) univ 0 1 1
          R a →
        R 1 = 0 →
        Dynamics.bolzaCost (wadeCost P₀ p 2) (fun _ ↦ 0) 0 1 R a ≤
          Dynamics.bolzaCost (wadeCost P₀ p 2) (fun _ ↦ 0) 0 1
            timeDepAlphaReserves timeDepAlphaDemand →
        ∀ t ∈ Icc (0 : ℝ) 1, a t = timeDepAlphaDemand t ∧ R t = timeDepAlphaReserves t :=
    fun R a ha_c hadm hterm hle ↦
      wade_fixedEndpoint_eq_of_bolzaCost_le zero_lt_one hα_cont continuousOn_const
        continuousOn_const continuousOn_const hp_ne hterm_star ha_c hadm hterm hle
  have href_pointwise :
      ∀ c₀ : ℝ, ¬ ∀ t ∈ Icc (0 : ℝ) 1,
        timeDepAlphaDemand t = c₀ * Real.exp (-(t / 2) * t) / (2 * ((30 : ℝ) - 29) ^ 2) := by
    intro c₀ hfor
    have h0 := hfor 0 ⟨le_rfl, zero_le_one⟩
    have h1 := hfor 1 ⟨zero_le_one, le_rfl⟩
    rw [hdem_eq 0] at h0
    rw [hdem_eq 1] at h1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
      Real.exp_zero, mul_one, mul_zero] at h0
    norm_num at h0 h1
    have hc_eq : c₀ = timeDepAlphaMultiplier := by linarith
    rw [hc_eq] at h1
    have hexp_ne : Real.exp (-(1 / 4 : ℝ)) ≠ Real.exp (-(1 / 2 : ℝ)) :=
      fun heq ↦ by norm_num at heq
    have hexp_eq : Real.exp (-(1 / 4 : ℝ)) = Real.exp (-(1 / 2 : ℝ)) := by
      have hc_ne : timeDepAlphaMultiplier ≠ 0 := hc_pos.ne'
      field_simp [hc_ne] at h1
      linarith
    exact hexp_ne hexp_eq
  have href_frozen :
      ∀ c₀ : ℝ, ¬ ∀ t ∈ Icc (0 : ℝ) 1,
        timeDepAlphaDemand t =
          c₀ * Real.exp (-((0 : ℝ) / 2) * t) / (2 * ((30 : ℝ) - 29) ^ 2) := by
    intro c₀ hfor
    have h0 := hfor 0 ⟨le_rfl, zero_le_one⟩
    have h1 := hfor 1 ⟨zero_le_one, le_rfl⟩
    rw [hdem_eq 0] at h0
    rw [hdem_eq 1] at h1
    norm_num at h0 h1
    have hc_eq : c₀ = timeDepAlphaMultiplier := by linarith
    rw [hc_eq] at h1
    have hexp_ne : Real.exp (-(1 / 4 : ℝ)) ≠ 1 :=
      ne_of_lt (Real.exp_lt_one_iff.mpr (by norm_num))
    have hexp_eq : Real.exp (-(1 / 4 : ℝ)) = 1 := by
      have hc_ne : timeDepAlphaMultiplier ≠ 0 := hc_pos.ne'
      field_simp [hc_ne] at h1
      linarith
    exact hexp_ne hexp_eq
  exact ⟨hα_mem, hc_pos, hadm_star, hterm_star, hnonneg, hopt, huniq, href_pointwise, href_frozen⟩

end TimeDependentAlpha

/-! ### 3. Section 3 Power Exponent `m` Discrepancy -/

section MissingExponentTwo

/-- Repaired optimal importing-country demand for the even-power (`m = 2 * (k + 1)`) Wade
optimal control problem when `p t > P₀ t` and `c₀ ≥ 0`:
`(c₀ * Real.exp (-(∫ u in 0..t, α u)) / ((2 * (k + 1) : ℝ) * (p t - P₀ t) ^ (2 * (k + 1)))) ^
(1 / (2 * k + 1 : ℝ))`. -/
noncomputable def wadeEvenPowOptimalDemand (P₀ p α : ℝ → ℝ) (k : ℕ) (c₀ t : ℝ) : ℝ :=
  (c₀ * Real.exp (-(∫ u in (0 : ℝ)..t, α u)) /
    ((2 * (k + 1) : ℝ) * (p t - P₀ t) ^ (2 * (k + 1)))) ^ (1 / (2 * k + 1 : ℝ))

/-- Function-level unfolding of `wadeEvenPowOptimalDemand`. -/
theorem wadeEvenPowOptimalDemand_def (P₀ p α : ℝ → ℝ) (k : ℕ) (c₀ : ℝ) :
    wadeEvenPowOptimalDemand P₀ p α k c₀ = fun t ↦
      (c₀ * Real.exp (-(∫ u in (0 : ℝ)..t, α u)) /
        ((2 * (k + 1) : ℝ) * (p t - P₀ t) ^ (2 * (k + 1)))) ^ (1 / (2 * k + 1 : ℝ)) :=
  rfl

/-- Pointwise evaluation of `wadeEvenPowOptimalDemand`. -/
@[simp, grind =]
theorem wadeEvenPowOptimalDemand_apply (P₀ p α : ℝ → ℝ) (k : ℕ) (c₀ t : ℝ) :
    wadeEvenPowOptimalDemand P₀ p α k c₀ t =
      (c₀ * Real.exp (-(∫ u in (0 : ℝ)..t, α u)) /
        ((2 * (k + 1) : ℝ) * (p t - P₀ t) ^ (2 * (k + 1)))) ^ (1 / (2 * k + 1 : ℝ)) :=
  rfl

/-- Sharp repaired global optimality for fixed-endpoint even-power (`m = 2 * (k + 1)`) Wade
problems when `P₀ t < p t` on `[0, T]` and `c₀ ≥ 0`: `wadeEvenPowOptimalDemand P₀ p α k c₀`
globally minimizes `bolzaCost (wadeCost P₀ p (2 * (k + 1))) (fun _ ↦ 0) 0 T`. -/
theorem wade_evenPow_fixedEndpoint_optimal_demand {P₀ p α w : ℝ → ℝ} {k : ℕ} {T Q R_T c₀ : ℝ}
    (hT : 0 ≤ T) (hα : ContinuousOn α (Icc 0 T)) (hP₀ : ContinuousOn P₀ (Icc 0 T))
    (hp : ContinuousOn p (Icc 0 T)) (hw : ContinuousOn w (Icc 0 T))
    (hp_gt : ∀ t ∈ Icc 0 T, P₀ t < p t) (hc₀ : 0 ≤ c₀)
    (hterm_star : reservesExplicitSol α (wadeEvenPowOptimalDemand P₀ p α k c₀ + w) 0 Q T = R_T)
    {R a : ℝ → ℝ}
    (hadm : Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics α w)
      (wadeCost P₀ p (2 * (k + 1))) univ 0 T Q R a)
    (hterm : R T = R_T) :
    Dynamics.bolzaCost (wadeCost P₀ p (2 * (k + 1))) (fun _ ↦ 0) 0 T
        (reservesExplicitSol α (wadeEvenPowOptimalDemand P₀ p α k c₀ + w) 0 Q)
        (wadeEvenPowOptimalDemand P₀ p α k c₀) ≤
      Dynamics.bolzaCost (wadeCost P₀ p (2 * (k + 1))) (fun _ ↦ 0) 0 T R a := by
  let a_star := wadeEvenPowOptimalDemand P₀ p α k c₀
  let R_star := reservesExplicitSol α (a_star + w) 0 Q
  have hprim : ContinuousOn (fun t ↦ ∫ u in (0 : ℝ)..t, α u) (Icc 0 T) :=
    fun t ht ↦ (hasDerivWithinAt_primitive_Icc hα ht).continuousWithinAt
  have hbase_cont :
      ContinuousOn (fun t ↦ c₀ * Real.exp (-(∫ u in (0 : ℝ)..t, α u)) /
        ((2 * (k + 1) : ℝ) * (p t - P₀ t) ^ (2 * (k + 1)))) (Icc 0 T) := by
    refine (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hprim.neg)).div
      (continuousOn_const.mul ((hp.sub hP₀).pow (2 * (k + 1)))) fun t ht ↦ ?_
    exact mul_ne_zero (by positivity) (pow_ne_zero _ (sub_pos.mpr (hp_gt t ht)).ne')
  have ha_cont : ContinuousOn a_star (Icc 0 T) := by
    refine ContinuousOn.congr
      (hbase_cont.rpow_const (p := 1 / (2 * k + 1 : ℝ)) fun _ _ ↦ .inr (by positivity))
      fun t _ ↦ ?_
    dsimp only [a_star]
    rw [wadeEvenPowOptimalDemand_apply]
  have hadm_star :
      Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics α w)
        (wadeCost P₀ p (2 * (k + 1))) univ 0 T Q R_star a_star :=
    isPiecewiseAdmissibleProcess_of_continuousControl hT hα hP₀ hp hw ha_cont fun _ _ ↦ trivial
  refine wade_fixedEndpoint_evenPow_global_min (k := k) (c₀ := c₀) hT hα hadm_star hterm_star
    (fun t ht ↦ ?_) hadm hterm
  have ht_Icc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hp_sub_pos : 0 < p t - P₀ t := sub_pos.mpr (hp_gt t ht_Icc)
  have hbase_nonneg :
      0 ≤ c₀ * Real.exp (-(∫ u in (0 : ℝ)..t, α u)) /
        ((2 * (k + 1) : ℝ) * (p t - P₀ t) ^ (2 * (k + 1))) := by
    positivity
  have ha_pow :
      (a_star t) ^ (2 * k + 1) =
        c₀ * Real.exp (-(∫ u in (0 : ℝ)..t, α u)) /
          ((2 * (k + 1) : ℝ) * (p t - P₀ t) ^ (2 * (k + 1))) := by
    dsimp only [a_star]
    rw [wadeEvenPowOptimalDemand_apply, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hbase_nonneg]
    have hexp : (1 / (2 * k + 1 : ℝ)) * ((2 * k + 1 : ℕ) : ℝ) = 1 := by
      push_cast
      have hpos : (2 : ℝ) * (k : ℝ) + 1 ≠ 0 := by positivity
      exact one_div_mul_cancel hpos
    rw [hexp, Real.rpow_one]
  rw [(hasDerivAt_wadeHamiltonian_control P₀ p α w (2 * (k + 1)) t (R_star t)
    (c₀ * Real.exp (-(∫ s in (0 : ℝ)..t, α s))) (a_star t)).deriv]
  have hpow_split :
      ((p t - P₀ t) * a_star t) ^ (2 * (k + 1) - 1) =
        (p t - P₀ t) ^ (2 * k + 1) * (a_star t) ^ (2 * k + 1) := by
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, mul_pow]
  rw [hpow_split, ha_pow]
  have hden : (2 * (k + 1) : ℝ) * (p t - P₀ t) ^ (2 * (k + 1)) ≠ 0 :=
    mul_ne_zero (by positivity) (pow_ne_zero _ hp_sub_pos.ne')
  have hpow_succ : (p t - P₀ t) ^ (2 * k + 1) * (p t - P₀ t) = (p t - P₀ t) ^ (2 * (k + 1)) := by
    rw [← pow_succ, show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
  push_cast
  calc
    (2 * ((k : ℝ) + 1)) * ((p t - P₀ t) ^ (2 * k + 1) *
        (c₀ * Real.exp (-(∫ s in (0 : ℝ)..t, α s)) /
          ((2 * ((k : ℝ) + 1)) * (p t - P₀ t) ^ (2 * (k + 1))))) * (p t - P₀ t) -
        c₀ * Real.exp (-(∫ s in (0 : ℝ)..t, α s))
        = (2 * ((k : ℝ) + 1)) * (p t - P₀ t) ^ (2 * (k + 1)) *
            (c₀ * Real.exp (-(∫ s in (0 : ℝ)..t, α s)) /
              ((2 * ((k : ℝ) + 1)) * (p t - P₀ t) ^ (2 * (k + 1)))) -
            c₀ * Real.exp (-(∫ s in (0 : ℝ)..t, α s)) := by
          rw [← hpow_succ]
          ring
    _ = 0 := by
          rw [mul_div_cancel₀ _ (by exact_mod_cast hden), sub_self]

/-- Normalization constant `K := (∫ t in 0..1, (1 + t) ^ (-4 / 3))⁻¹` for the `m = 4` Wade
counterexample on `[0, 1]`. -/
noncomputable def quarticDemandScale : ℝ :=
  (∫ t in (0 : ℝ)..1, (1 + t) ^ (-(4 / 3 : ℝ)))⁻¹

/-- Definitional unfolding of `quarticDemandScale`. -/
theorem quarticDemandScale_def :
    quarticDemandScale = (∫ t in (0 : ℝ)..1, (1 + t) ^ (-(4 / 3 : ℝ)))⁻¹ :=
  rfl

/-- Optimal demand `a₄(t) = quarticDemandScale * (1 + t) ^ (-4 / 3)` for the `m = 4` Wade
problem with `α₀ = 0`, `p t = 30 + t`, `P₀ = 29`, `w = 0`, `Q = 1`, and `R_T = 0`. -/
noncomputable def quarticOptimalDemand (t : ℝ) : ℝ :=
  quarticDemandScale * (1 + t) ^ (-(4 / 3 : ℝ))

/-- Function-level unfolding of `quarticOptimalDemand`. -/
theorem quarticOptimalDemand_def :
    quarticOptimalDemand = fun t ↦ quarticDemandScale * (1 + t) ^ (-(4 / 3 : ℝ)) :=
  rfl

/-- Pointwise evaluation of `quarticOptimalDemand`. -/
@[simp, grind =]
theorem quarticOptimalDemand_apply (t : ℝ) :
    quarticOptimalDemand t = quarticDemandScale * (1 + t) ^ (-(4 / 3 : ℝ)) :=
  rfl

/-- Optimal reserves trajectory `reservesExplicitSol (fun _ ↦ 0) (quarticOptimalDemand + 0) 0 1`
for the `m = 4` Wade problem on `[0, 1]`. -/
noncomputable def quarticOptimalReserves (t : ℝ) : ℝ :=
  reservesExplicitSol (fun _ ↦ 0) (quarticOptimalDemand + fun _ ↦ 0) 0 1 t

/-- Function-level unfolding of `quarticOptimalReserves`. -/
theorem quarticOptimalReserves_def :
    quarticOptimalReserves =
      reservesExplicitSol (fun _ ↦ 0) (quarticOptimalDemand + fun _ ↦ 0) 0 1 :=
  rfl

/-- Pointwise evaluation of `quarticOptimalReserves`. -/
@[simp, grind =]
theorem quarticOptimalReserves_apply (t : ℝ) :
    quarticOptimalReserves t =
      reservesExplicitSol (fun _ ↦ 0) (quarticOptimalDemand + fun _ ↦ 0) 0 1 t :=
  rfl

private lemma continuousOn_one_add_rpow :
    ContinuousOn (fun t : ℝ ↦ (1 + t) ^ (-(4 / 3 : ℝ))) (Icc 0 1) := by
  refine (continuousOn_const.add continuousOn_id).rpow_const fun t ht ↦ .inl ?_
  simp only [Pi.add_apply, id_eq]
  linarith [ht.1]

private lemma integral_one_add_rpow_pos :
    0 < ∫ t in (0 : ℝ)..1, (1 + t) ^ (-(4 / 3 : ℝ)) := by
  refine intervalIntegral.integral_pos zero_lt_one continuousOn_one_add_rpow
    (fun t ht ↦ Real.rpow_nonneg (by linarith [ht.1]) _)
    ⟨0, left_mem_Icc.mpr zero_le_one, by norm_num⟩

/-- Counterexample and repaired formulation for the omitted `m = 2` hypothesis in Section 3:
for `m = 4` (`k = 1`), `T = 1`, `α₀ = 0 ∈ [0, 1)`, `p t = 30 + t > 29`, `P₀ = 29`, `w = 0`,
`Q = 1`, and `R_T = 0`, the constant `quarticDemandScale > 0`, the trajectory
`quarticOptimalReserves` hits `R₄(1) = 0`, `(quarticOptimalReserves, quarticOptimalDemand)`
globally minimizes `bolzaCost (wadeCost (fun _ ↦ wadeWinWinPrice) (fun t ↦ 30 + t) 4)
(fun _ ↦ 0) 0 1` among all fixed-endpoint admissible processes (via
`wade_fixedEndpoint_evenPow_global_min` with `c₀ = 4 * quarticDemandScale ^ 3`), yet
`quarticOptimalDemand` does not agree with the `m = 2` formula
`c₀ * exp (-0 * t) / (2 * (p t - 29)^2)` for any `c₀ : ℝ`. -/
theorem missing_exponent_two_erratum :
    (0 : ℝ) ∈ Ico (0 : ℝ) 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, wadeWinWinPrice < (30 : ℝ) + t) ∧
      0 < quarticDemandScale ∧
      Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics (fun _ ↦ 0) (fun _ ↦ 0))
        (wadeCost (fun _ ↦ wadeWinWinPrice) (fun t ↦ 30 + t) 4) univ 0 1 1
        quarticOptimalReserves quarticOptimalDemand ∧
      quarticOptimalReserves 1 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ quarticOptimalReserves t ∧ 0 < quarticOptimalDemand t) ∧
      (∀ (R a : ℝ → ℝ),
        Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics (fun _ ↦ 0) (fun _ ↦ 0))
          (wadeCost (fun _ ↦ wadeWinWinPrice) (fun t ↦ 30 + t) 4) univ 0 1 1 R a →
        R 1 = 0 →
        Dynamics.bolzaCost (wadeCost (fun _ ↦ wadeWinWinPrice) (fun t ↦ 30 + t) 4)
          (fun _ ↦ 0) 0 1 quarticOptimalReserves quarticOptimalDemand ≤
          Dynamics.bolzaCost (wadeCost (fun _ ↦ wadeWinWinPrice) (fun t ↦ 30 + t) 4)
            (fun _ ↦ 0) 0 1 R a) ∧
      (∀ c₀ : ℝ, ¬ ∀ t ∈ Icc (0 : ℝ) 1,
        quarticOptimalDemand t = c₀ * Real.exp (-0 * t) / (2 * ((30 + t) - 29) ^ 2)) := by
  let α : ℝ → ℝ := fun _ ↦ 0
  let P₀ : ℝ → ℝ := fun _ ↦ wadeWinWinPrice
  let p : ℝ → ℝ := fun t ↦ 30 + t
  let w : ℝ → ℝ := fun _ ↦ 0
  have hα_mem : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have hp_gt : ∀ t ∈ Icc (0 : ℝ) 1, wadeWinWinPrice < p t := fun t ht ↦ by
    rw [wadeWinWinPrice_def]
    dsimp only [p]
    linarith [ht.1]
  have hK_pos : 0 < quarticDemandScale := by
    rw [quarticDemandScale_def]
    exact inv_pos.mpr integral_one_add_rpow_pos
  have ha_cont : ContinuousOn quarticOptimalDemand (Icc 0 1) := by
    refine ContinuousOn.congr (continuousOn_one_add_rpow.const_mul quarticDemandScale)
      fun t _ ↦ ?_
    rw [quarticOptimalDemand_apply]
  have hp_cont : ContinuousOn p (Icc 0 1) := (continuousOn_const.add continuousOn_id)
  have hadm_star :
      Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics α w) (wadeCost P₀ p 4) univ 0 1 1
        quarticOptimalReserves quarticOptimalDemand := by
    simpa only [quarticOptimalReserves_def, α, w, P₀, p] using
      isPiecewiseAdmissibleProcess_of_continuousControl (Ω := univ) (m := 4) (Q := 1)
        zero_le_one continuousOn_const continuousOn_const hp_cont continuousOn_const
        ha_cont fun _ _ ↦ trivial
  have hint_one : ∫ t in (0 : ℝ)..1, quarticOptimalDemand t = 1 := by
    have hcongr :
        (∫ t in (0 : ℝ)..1, quarticOptimalDemand t) =
          quarticDemandScale * ∫ t in (0 : ℝ)..1, (1 + t) ^ (-(4 / 3 : ℝ)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ quarticOptimalDemand_apply t
    rw [hcongr, quarticDemandScale_def]
    exact inv_mul_cancel₀ integral_one_add_rpow_pos.ne'
  have hterm_star : quarticOptimalReserves 1 = 0 := by
    have hivp := isReservesIVPOn_reservesExplicitSol_Icc (α := α)
      (v := quarticOptimalDemand + w) continuousOn_const (ha_cont.add continuousOn_const) 1
    refine (reserves_endpoint_eq_iff_integral_const zero_le_one ha_cont continuousOn_const
      hivp).mpr ?_
    simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul, intervalIntegral.integral_zero,
      sub_zero] using hint_one
  have hnonneg :
      ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ quarticOptimalReserves t ∧ 0 < quarticOptimalDemand t := by
    intro t ht
    have hpos_t : 0 < 1 + t := by linarith [ht.1]
    refine ⟨?_, ?_⟩
    · have hint_0t : IntervalIntegrable quarticOptimalDemand volume 0 t :=
        (ha_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      have hint_t1 : IntervalIntegrable quarticOptimalDemand volume t 1 :=
        (ha_cont.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2
      have hadd := intervalIntegral.integral_add_adjacent_intervals hint_0t hint_t1
      have htail_nonneg : 0 ≤ ∫ s in t..1, quarticOptimalDemand s := by
        refine intervalIntegral.integral_nonneg ht.2 fun s hs ↦ ?_
        rw [quarticOptimalDemand_apply]
        exact mul_nonneg hK_pos.le (Real.rpow_nonneg (by linarith [ht.1, hs.1]) _)
      have hint_le : ∫ s in (0 : ℝ)..t, quarticOptimalDemand s ≤ 1 := by
        linarith [hadd, hint_one, htail_nonneg]
      rw [quarticOptimalReserves_apply, reservesExplicitSol_const_rate]
      have hsub_eq :
          ∫ s in (0 : ℝ)..t, Real.exp (0 * (t - s)) * ((quarticOptimalDemand + w) s) =
            ∫ s in (0 : ℝ)..t, quarticOptimalDemand s :=
        intervalIntegral.integral_congr fun s _ ↦ by
          simp only [w, zero_mul, Real.exp_zero, one_mul, Pi.add_apply, add_zero]
      rw [zero_mul, Real.exp_zero, one_mul, hsub_eq]
      linarith
    · rw [quarticOptimalDemand_apply]
      exact mul_pos hK_pos (Real.rpow_pos_of_pos hpos_t _)
  have hopt :
      ∀ (R a : ℝ → ℝ),
        Dynamics.IsPiecewiseAdmissibleProcess (wadeDynamics α w) (wadeCost P₀ p 4) univ 0 1 1
          R a →
        R 1 = 0 →
        Dynamics.bolzaCost (wadeCost P₀ p 4) (fun _ ↦ 0) 0 1
            quarticOptimalReserves quarticOptimalDemand ≤
          Dynamics.bolzaCost (wadeCost P₀ p 4) (fun _ ↦ 0) 0 1 R a := by
    intro R a hadm hterm
    refine wade_fixedEndpoint_evenPow_global_min (P₀ := P₀) (p := p) (α := α) (w := w)
      (k := 1) (T := 1) (Q := 1) (R_T := 0) (c₀ := 4 * quarticDemandScale ^ 3)
      zero_le_one continuousOn_const hadm_star hterm_star (fun t ht ↦ ?_) hadm hterm
    have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hpos_t : 0 < 1 + t := by linarith [ht_Icc.1]
    have hp_sub : p t - P₀ t = 1 + t := by
      dsimp only [p, P₀]
      rw [wadeWinWinPrice_def]
      ring
    have ha_cubed :
        (quarticOptimalDemand t) ^ 3 = quarticDemandScale ^ 3 * (1 + t) ^ (-4 : ℝ) := by
      rw [quarticOptimalDemand_apply, mul_pow, ← Real.rpow_natCast ((1 + t) ^ _),
        ← Real.rpow_mul hpos_t.le]
      congr 2
      norm_num
    have hpow_cancel : (1 + t) ^ 4 * (1 + t) ^ (-4 : ℝ) = 1 := by
      rw [← Real.rpow_natCast (1 + t) 4, ← Real.rpow_add hpos_t]
      norm_num
    rw [(hasDerivAt_wadeHamiltonian_control P₀ p α w 4 t (quarticOptimalReserves t)
      (4 * quarticDemandScale ^ 3 * Real.exp (-(∫ s in (0 : ℝ)..t, α s)))
      (quarticOptimalDemand t)).deriv]
    simp only [α, intervalIntegral.integral_zero, neg_zero, Real.exp_zero, mul_one, hp_sub]
    calc
      (4 : ℝ) * ((1 + t) * quarticOptimalDemand t) ^ (4 - 1) * (1 + t) -
          4 * quarticDemandScale ^ 3
          = 4 * (1 + t) ^ 4 * (quarticOptimalDemand t) ^ 3 - 4 * quarticDemandScale ^ 3 := by
            ring
      _ = 4 * quarticDemandScale ^ 3 * ((1 + t) ^ 4 * (1 + t) ^ (-4 : ℝ)) -
            4 * quarticDemandScale ^ 3 := by
          rw [ha_cubed]
          ring
      _ = 0 := by
          rw [hpow_cancel]
          ring
  have hrefute :
      ∀ c₀ : ℝ, ¬ ∀ t ∈ Icc (0 : ℝ) 1,
        quarticOptimalDemand t = c₀ * Real.exp (-0 * t) / (2 * ((30 + t) - 29) ^ 2) := by
    intro c₀ hfor
    have h0 := hfor 0 ⟨le_rfl, zero_le_one⟩
    have h1 := hfor 1 ⟨zero_le_one, le_rfl⟩
    rw [quarticOptimalDemand_apply] at h0 h1
    norm_num at h0 h1
    have hc_eq : c₀ = 2 * quarticDemandScale := by linarith
    rw [hc_eq] at h1
    have hpow_ne : (2 : ℝ) ^ (-(4 / 3 : ℝ)) ≠ (2 : ℝ) ^ (-2 : ℝ) :=
      ne_of_gt (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num))
    have hpow_eq : (2 : ℝ) ^ (-(4 / 3 : ℝ)) = (2 : ℝ) ^ (-2 : ℝ) := by
      have hK_ne : quarticDemandScale ≠ 0 := hK_pos.ne'
      have htwo : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by norm_num
      rw [htwo]
      calc (2 : ℝ) ^ (-(4 / 3 : ℝ))
          = quarticDemandScale⁻¹ * (quarticDemandScale * (2 : ℝ) ^ (-(4 / 3 : ℝ))) := by
            rw [← mul_assoc, inv_mul_cancel₀ hK_ne, one_mul]
        _ = quarticDemandScale⁻¹ * (2 * quarticDemandScale / 8) := by rw [h1]
        _ = 1 / 4 := by
            field_simp [hK_ne]
            norm_num
    exact hpow_ne hpow_eq
  exact ⟨hα_mem, hp_gt, hK_pos, hadm_star, hterm_star, hnonneg, hopt, hrefute⟩

end MissingExponentTwo

/-! ### 4. Sections 3.1–3.2 Affine Endpoint Parameterization Discrepancy -/

section InterpolationEndpoint

/-- General characterization of the Sections 3.1–3.2 affine parameterization discrepancy:
whenever `t₀ ≠ 0`, `t₀ + h ≠ 0`, and `Q₀ ≠ Q_star`, the unshifted formula
`Q₀ + (t₀ / (t₀ + h)) * (Q_star - Q₀)` differs from `Q₀`, whereas `affineCondition t₀ h Q₀ Q_star`
recovers `Q₀` at `t₀` and `Q_star` at `t₀ + h` for every `h ≠ 0`. -/
theorem affineCondition_endpoint_repair {t₀ h Q₀ Q_star : ℝ}
    (ht₀ : t₀ ≠ 0) (hh : h ≠ 0) (hsum : t₀ + h ≠ 0) (hQ : Q₀ ≠ Q_star) :
    Q₀ + (t₀ / (t₀ + h)) * (Q_star - Q₀) ≠ Q₀ ∧
      affineCondition t₀ h Q₀ Q_star t₀ = Q₀ ∧
      affineCondition t₀ h Q₀ Q_star (t₀ + h) = Q_star := by
  refine ⟨?_, affineCondition_left t₀ h Q₀ Q_star, affineCondition_right hh Q₀ Q_star⟩
  intro heq
  have hmul : (t₀ / (t₀ + h)) * (Q_star - Q₀) = 0 := by linarith
  rcases mul_eq_zero.mp hmul with hfrac | hdiff
  · exact ht₀ ((div_eq_zero_iff.mp hfrac).resolve_right hsum)
  · exact hQ (sub_eq_zero.mp hdiff).symm

/-- Counterexample and repaired formulation for the Sections 3.1–3.2 affine initial/terminal
parameterization: with `t₀ = 1 > 0`, `h = 1 > 0`, `Q₀ = 1`, and `Q* = 2` (`Q₀ < Q*`), the
unshifted formula `Q₀ + (k / (t₀ + h)) * (Q* - Q₀)` fails to equal `Q₀` at `k = t₀`, whereas
the repaired parameterization `affineCondition t₀ h Q₀ Q*` satisfies `affineCondition t₀ h Q₀ Q*
t₀ = Q₀`, `affineCondition t₀ h Q₀ Q* (t₀ + h) = Q*`, and maps `[t₀, t₀ + h]` into
`[Q₀, Q*]`. -/
theorem interpolation_endpoint_erratum :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧
      (1 : ℝ) + ((1 : ℝ) / ((1 : ℝ) + 1)) * ((2 : ℝ) - 1) ≠ 1 ∧
      affineCondition 1 1 1 2 1 = 1 ∧
      affineCondition 1 1 1 2 (1 + 1) = 2 ∧
      (∀ k ∈ Icc (1 : ℝ) (1 + 1), affineCondition 1 1 1 2 k ∈ Icc 1 2) := by
  have hgen := affineCondition_endpoint_repair (t₀ := (1 : ℝ)) (h := 1) (Q₀ := 1) (Q_star := 2)
    one_ne_zero one_ne_zero (by norm_num) (by norm_num)
  exact ⟨zero_lt_one, zero_lt_one, one_lt_two, hgen.1, hgen.2.1, hgen.2.2,
    fun k hk ↦ affineCondition_mem_Icc zero_lt_one one_le_two hk⟩

end InterpolationEndpoint

end Papers.arxiv_2211_13714
