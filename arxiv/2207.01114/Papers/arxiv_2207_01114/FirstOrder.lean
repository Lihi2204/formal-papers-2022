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

public import Papers.arxiv_2207_01114.IntegratingFactor

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Error Bounds for First-Order Linear ODEs with Constant Coefficients

Formalization of Section 4.1 (`section:1st-order`) of `arXiv:2207.01114v1` for the constant-
coefficient first-order linear ODE `u' + (λ + i ω) u = f` with initial value `u(t₀) = u₀* ≠ 0`.

## Main declarations

- `firstOrderNaturalResponse`: exact homogeneous natural response
  `u_n*(t) = exp(-(λ + iω)(t - t₀)) u₀*`.
- `firstOrder_norm_sub_le_integral`: generic integrating factor error bound
  (`eq:1st-order-generic`).
- `firstOrder_abs_error_le_of_pos`, `firstOrder_abs_error_isBigO_of_pos`: case (a) (`λ > 0`),
  time-independent absolute error bound `ε / λ = O(ε)`.
- `firstOrder_rel_error_le_of_neg`, `firstOrder_rel_error_isBigO_of_neg`: case (b) (`λ < 0`),
  time-independent relative error bound `ε / (-λ |u₀*|) = O(ε)`.
- `firstOrder_abs_error_le_of_zero`, `firstOrder_rel_error_le_of_zero`,
  `firstOrder_abs_and_rel_error_isBigO_of_zero`: case (c) (`λ = 0`), linear-in-time error bounds
  `O(ε t)`.
- `firstOrder_proposition`: combined Proposition of Section 4.1 covering all three regimes.
- `firstOrder_pos_witness`, `firstOrder_neg_witness`, `firstOrder_zero_witness`: non-vacuity
  and sharpness witnesses for all three stability regimes.

## Source correspondence

- `section:1st-order` (`eq:1st-order-ode`, `eq:1st-order-generic`, `eq:1st-order-abs`,
  `eq:1st-order-oscillate`, Proposition (a)-(c)) in `main.tex`.

## Implementation notes

See `Papers/arxiv-2207.01114/README.md` (`## Formalization Notes`) for global scope notes.
-/

public section

namespace Papers.arxiv_2207_01114

open Complex MeasureTheory Filter Asymptotics
open scoped Topology intervalIntegral

section NaturalResponse

/-- Homogeneous natural response `u_n*(t) = exp((lam + i * omega) * (t₀ - t)) * u₀` solving
`u_n*' + (lam + i * omega) u_n* = 0` with `u_n*(t₀) = u₀`. -/
noncomputable def firstOrderNaturalResponse (lam omega t₀ : ℝ) (u₀ : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (((lam : ℂ) + Complex.I * (omega : ℂ)) * ((t₀ - t : ℝ) : ℂ)) * u₀

theorem firstOrderNaturalResponse_def (lam omega t₀ : ℝ) (u₀ : ℂ) (t : ℝ) :
    firstOrderNaturalResponse lam omega t₀ u₀ t =
      Complex.exp (((lam : ℂ) + Complex.I * (omega : ℂ)) * ((t₀ - t : ℝ) : ℂ)) * u₀ := by
  rfl

@[simp]
theorem firstOrderNaturalResponse_at_t₀ (lam omega t₀ : ℝ) (u₀ : ℂ) :
    firstOrderNaturalResponse lam omega t₀ u₀ t₀ = u₀ := by
  simp [firstOrderNaturalResponse_def]

@[simp]
theorem norm_firstOrderNaturalResponse (lam omega t₀ : ℝ) (u₀ : ℂ) (t : ℝ) :
    ‖firstOrderNaturalResponse lam omega t₀ u₀ t‖ = Real.exp (lam * (t₀ - t)) * ‖u₀‖ := by
  rw [firstOrderNaturalResponse_def, norm_mul, Complex.norm_exp]
  simp [Complex.add_re, Complex.mul_re]

theorem firstOrderNaturalResponse_ne_zero {lam omega t₀ : ℝ} {u₀ : ℂ} (hu₀ : u₀ ≠ 0) (t : ℝ) :
    firstOrderNaturalResponse lam omega t₀ u₀ t ≠ 0 := by
  rw [firstOrderNaturalResponse_def]
  exact mul_ne_zero (Complex.exp_ne_zero _) hu₀

theorem hasDerivAt_firstOrderNaturalResponse (lam omega t₀ : ℝ) (u₀ : ℂ) (t : ℝ) :
    HasDerivAt (firstOrderNaturalResponse lam omega t₀ u₀)
      (-(((lam : ℂ) + Complex.I * (omega : ℂ)) *
        firstOrderNaturalResponse lam omega t₀ u₀ t)) t := by
  set c : ℂ := (lam : ℂ) + Complex.I * (omega : ℂ)
  have hr : HasDerivAt (fun x : ℝ ↦ ((t₀ - x : ℝ) : ℂ)) (-1 : ℂ) t :=
    (hasDerivAt_const t t₀ |>.sub (hasDerivAt_id t)).ofReal_comp.congr_deriv (by simp)
  have harg : HasDerivAt (fun x : ℝ ↦ c * ((t₀ - x : ℝ) : ℂ)) (-c) t := by
    simpa using hr.const_mul c
  have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (c * ((t₀ - x : ℝ) : ℂ)))
      ((-c) * Complex.exp (c * ((t₀ - t : ℝ) : ℂ))) t := by
    have h := (Complex.hasDerivAt_exp (c * ((t₀ - t : ℝ) : ℂ))).scomp t harg
    exact h.congr_deriv (smul_eq_mul _ _)
  convert hexp.mul_const u₀ using 1
  · ext x; simp [firstOrderNaturalResponse_def, c]
  · simp [firstOrderNaturalResponse_def, c]; ring

end NaturalResponse

section IntegralEvaluations

/-- Closed-form evaluation of `exp (-lam * t) * ∫ τ in t₀..t, exp (lam * τ)` for `lam ≠ 0`. -/
theorem exp_neg_mul_integral_exp_eq {lam t₀ t : ℝ} (hlam : lam ≠ 0) :
    Real.exp (-lam * t) * (∫ τ in t₀..t, Real.exp (lam * τ)) =
      (1 - Real.exp (lam * (t₀ - t))) / lam := by
  have hint : ∫ τ in t₀..t, Real.exp (lam * τ) =
      (Real.exp (lam * t) - Real.exp (lam * t₀)) / lam := by
    have hd : ∀ x ∈ Set.uIcc t₀ t, HasDerivAt (fun τ ↦ Real.exp (lam * τ) / lam)
        (Real.exp (lam * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun τ ↦ lam * τ) lam x := by
        simpa using (hasDerivAt_id x).const_mul lam
      have h2 : HasDerivAt (fun τ ↦ Real.exp (lam * τ)) (Real.exp (lam * x) * lam) x :=
        (Real.hasDerivAt_exp (lam * x)).comp x h1
      simpa [mul_div_cancel_right₀ _ hlam] using h2.div_const lam
    have hcont : IntervalIntegrable (fun τ ↦ Real.exp (lam * τ)) volume t₀ t :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable t₀ t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont]
    ring
  rw [hint]
  have he : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have he₀ : Real.exp (-lam * t) * Real.exp (lam * t₀) = Real.exp (lam * (t₀ - t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    Real.exp (-lam * t) * ((Real.exp (lam * t) - Real.exp (lam * t₀)) / lam)
        = (Real.exp (-lam * t) * Real.exp (lam * t) -
            Real.exp (-lam * t) * Real.exp (lam * t₀)) / lam := by ring
    _ = (1 - Real.exp (lam * (t₀ - t))) / lam := by rw [he, he₀]

/-- When `lam = 0`, `exp (-lam * t) * ∫ τ in t₀..t, exp (lam * τ) = t - t₀`. -/
private lemma exp_neg_mul_integral_exp_zero (t₀ t : ℝ) :
    Real.exp (-0 * t) * (∫ τ in t₀..t, Real.exp (0 * τ)) = t - t₀ := by
  simp

end IntegralEvaluations

section FirstOrderProposition

/-- Generic constant-coefficient first-order integral bound: if
`‖u' τ + (lam + i * omega) u τ - f τ‖ ≤ ε` on `(t₀, t]` and `u(t₀) = u*(t₀)`, then
`‖u t - u* t‖ ≤ ε * Real.exp (-lam * t) * ∫ τ in t₀..t, Real.exp (lam * τ)`. -/
theorem firstOrder_norm_sub_le_integral {t₀ t lam omega ε : ℝ} (ht : t₀ ≤ t)
    {u u' uStar uStar' f : ℝ → ℂ}
    (hu_cont : ContinuousOn u (Set.Icc t₀ t))
    (huStar_cont : ContinuousOn uStar (Set.Icc t₀ t))
    (hu : ∀ τ ∈ Set.Ioo t₀ t, HasDerivAt u (u' τ) τ)
    (huStar : ∀ τ ∈ Set.Ioo t₀ t, HasDerivAt uStar (uStar' τ) τ)
    (hsol : ∀ τ ∈ Set.Ioo t₀ t,
      uStar' τ + ((lam : ℂ) + Complex.I * (omega : ℂ)) * uStar τ = f τ)
    (hic : u t₀ = uStar t₀)
    (hres : ∀ τ ∈ Set.Ioc t₀ t,
      ‖u' τ + ((lam : ℂ) + Complex.I * (omega : ℂ)) * u τ - f τ‖ ≤ ε)
    (hint : IntervalIntegrable
      (fun τ ↦ Complex.exp (((lam * τ : ℝ) : ℂ) + Complex.I * ((omega * τ : ℝ) : ℂ)) *
        (u' τ + ((lam : ℂ) + Complex.I * (omega : ℂ)) * u τ - f τ)) volume t₀ t) :
    ‖u t - uStar t‖ ≤ ε * Real.exp (-lam * t) * ∫ τ in t₀..t, Real.exp (lam * τ) := by
  have hB_int : IntervalIntegrable (fun τ ↦ Real.exp (lam * τ) * ε) volume t₀ t :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const).intervalIntegrable t₀ t
  have h := norm_sub_le_integratingFactor_const ht hu_cont huStar_cont hu huStar hsol hic hres
    hint hB_int
  rw [intervalIntegral.integral_mul_const] at h
  linarith

/-- Pointwise absolute error bound in the convergent regime (`lam > 0`):
`‖u t - u* t‖ ≤ ε * ((1 - exp (lam * (t₀ - t))) / lam) ≤ ε / lam`. -/
theorem firstOrder_abs_error_le_of_pos {t₀ t lam omega ε : ℝ} (ht : t₀ ≤ t)
    (hlam : 0 < lam) (hε : 0 ≤ ε) {u u' uStar uStar' f : ℝ → ℂ}
    (hu_cont : ContinuousOn u (Set.Icc t₀ t))
    (huStar_cont : ContinuousOn uStar (Set.Icc t₀ t))
    (hu : ∀ τ ∈ Set.Ioo t₀ t, HasDerivAt u (u' τ) τ)
    (huStar : ∀ τ ∈ Set.Ioo t₀ t, HasDerivAt uStar (uStar' τ) τ)
    (hsol : ∀ τ ∈ Set.Ioo t₀ t,
      uStar' τ + ((lam : ℂ) + Complex.I * (omega : ℂ)) * uStar τ = f τ)
    (hic : u t₀ = uStar t₀)
    (hres : ∀ τ ∈ Set.Ioc t₀ t,
      ‖u' τ + ((lam : ℂ) + Complex.I * (omega : ℂ)) * u τ - f τ‖ ≤ ε)
    (hint : IntervalIntegrable
      (fun τ ↦ Complex.exp (((lam * τ : ℝ) : ℂ) + Complex.I * ((omega * τ : ℝ) : ℂ)) *
        (u' τ + ((lam : ℂ) + Complex.I * (omega : ℂ)) * u τ - f τ)) volume t₀ t) :
    ‖u t - uStar t‖ ≤ ε * ((1 - Real.exp (lam * (t₀ - t))) / lam) ∧
      ε * ((1 - Real.exp (lam * (t₀ - t))) / lam) ≤ ε / lam := by
  have hgen := firstOrder_norm_sub_le_integral ht hu_cont huStar_cont hu huStar hsol hic hres hint
  rw [mul_assoc, exp_neg_mul_integral_exp_eq hlam.ne'] at hgen
  refine ⟨hgen, ?_⟩
  have hexp_pos : 0 < Real.exp (lam * (t₀ - t)) := Real.exp_pos _
  have hnum : 1 - Real.exp (lam * (t₀ - t)) ≤ 1 := by linarith
  have hdiv : (1 - Real.exp (lam * (t₀ - t))) / lam ≤ 1 / lam :=
    div_le_div_of_nonneg_right hnum hlam.le
  calc
    ε * ((1 - Real.exp (lam * (t₀ - t))) / lam) ≤ ε * (1 / lam) :=
      mul_le_mul_of_nonneg_left hdiv hε
    _ = ε / lam := by ring

/-- Asymptotic absolute error bound in the convergent regime (`lam > 0`):
`‖u t - u* t‖ = O(ε)` as `t → ∞`. -/
theorem firstOrder_abs_error_isBigO_of_pos {t₀ lam omega ε : ℝ}
    (hlam : 0 < lam) (hε : 0 ≤ ε) {u u' uStar uStar' f : ℝ → ℂ}
    (hu_cont : ContinuousOn u (Set.Ici t₀))
    (huStar_cont : ContinuousOn uStar (Set.Ici t₀))
    (hu : ∀ τ, t₀ < τ → HasDerivAt u (u' τ) τ)
    (huStar : ∀ τ, t₀ < τ → HasDerivAt uStar (uStar' τ) τ)
    (hsol : ∀ τ, t₀ < τ →
      uStar' τ + ((lam : ℂ) + Complex.I * (omega : ℂ)) * uStar τ = f τ)
    (hic : u t₀ = uStar t₀)
    (hres : ∀ τ, t₀ < τ →
      ‖u' τ + ((lam : ℂ) + Complex.I * (omega : ℂ)) * u τ - f τ‖ ≤ ε)
    (hint : ∀ t, t₀ ≤ t → IntervalIntegrable
      (fun τ ↦ Complex.exp (((lam * τ : ℝ) : ℂ) + Complex.I * ((omega * τ : ℝ) : ℂ)) *
        (u' τ + ((lam : ℂ) + Complex.I * (omega : ℂ)) * u τ - f τ)) volume t₀ t) :
    (fun t ↦ ‖u t - uStar t‖) =O[atTop] (fun _ ↦ ε) := by
  refine isBigO_atTop_const_of_le (t₀ := t₀) (K := 1 / lam) hε fun t ht ↦ ?_
  have hle := firstOrder_abs_error_le_of_pos ht hlam hε
    (hu_cont.mono Set.Icc_subset_Ici_self) (huStar_cont.mono Set.Icc_subset_Ici_self)
    (fun τ hτ ↦ hu τ hτ.1) (fun τ hτ ↦ huStar τ hτ.1) (fun τ hτ ↦ hsol τ hτ.1)
    hic (fun τ hτ ↦ hres τ hτ.1) (hint t ht)
  have hbound : ‖u t - uStar t‖ ≤ ε / lam := hle.1.trans hle.2
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  simpa [div_eq_mul_inv] using hbound

/-- Pointwise relative error bound in the divergent regime (`lam < 0`, `u₀* ≠ 0`):
`‖(u t - u* t) / u_n*(t)‖ ≤ ε * ((1 - exp (-|lam| * (t - t₀))) / (|lam| * ‖u₀*‖))`
and `ε * ((1 - exp (-|lam| * (t - t₀))) / (|lam| * ‖u₀*‖)) ≤ ε / (-lam * ‖u₀*‖)`. -/
theorem firstOrder_rel_error_le_of_neg {t₀ t lam omega ε : ℝ} (ht : t₀ ≤ t)
    (hlam : lam < 0) (hε : 0 ≤ ε) {u₀Star : ℂ} (hu₀ : u₀Star ≠ 0)
    {u u' uStar uStar' f : ℝ → ℂ}
    (hu_cont : ContinuousOn u (Set.Icc t₀ t))
    (huStar_cont : ContinuousOn uStar (Set.Icc t₀ t))
    (hu : ∀ τ ∈ Set.Ioo t₀ t, HasDerivAt u (u' τ) τ)
    (huStar : ∀ τ ∈ Set.Ioo t₀ t, HasDerivAt uStar (uStar' τ) τ)
    (hsol : ∀ τ ∈ Set.Ioo t₀ t,
      uStar' τ + ((lam : ℂ) + Complex.I * (omega : ℂ)) * uStar τ = f τ)
    (hic : u t₀ = uStar t₀)
    (hres : ∀ τ ∈ Set.Ioc t₀ t,
      ‖u' τ + ((lam : ℂ) + Complex.I * (omega : ℂ)) * u τ - f τ‖ ≤ ε)
    (hint : IntervalIntegrable
      (fun τ ↦ Complex.exp (((lam * τ : ℝ) : ℂ) + Complex.I * ((omega * τ : ℝ) : ℂ)) *
        (u' τ + ((lam : ℂ) + Complex.I * (omega : ℂ)) * u τ - f τ)) volume t₀ t) :
    ‖(u t - uStar t) / firstOrderNaturalResponse lam omega t₀ u₀Star t‖ ≤
        ε * ((1 - Real.exp (-|lam| * (t - t₀))) / (|lam| * ‖u₀Star‖)) ∧
      ε * ((1 - Real.exp (-|lam| * (t - t₀))) / (|lam| * ‖u₀Star‖)) ≤
        ε / (-lam * ‖u₀Star‖) := by
  have hgen := firstOrder_norm_sub_le_integral ht hu_cont huStar_cont hu huStar hsol hic hres hint
  rw [mul_assoc, exp_neg_mul_integral_exp_eq hlam.ne] at hgen
  have habs_lam : |lam| = -lam := abs_of_neg hlam
  have hlam_pos : 0 < -lam := neg_pos.mpr hlam
  have hu₀_pos : 0 < ‖u₀Star‖ := norm_pos_iff.mpr hu₀
  have hnat_norm :
      ‖firstOrderNaturalResponse lam omega t₀ u₀Star t‖ = Real.exp (lam * (t₀ - t)) * ‖u₀Star‖ :=
    norm_firstOrderNaturalResponse lam omega t₀ u₀Star t
  have hnat_pos : 0 < ‖firstOrderNaturalResponse lam omega t₀ u₀Star t‖ :=
    norm_pos_iff.mpr (firstOrderNaturalResponse_ne_zero hu₀ t)
  have hdiv_eq :
      ε * ((1 - Real.exp (lam * (t₀ - t))) / lam) /
          (Real.exp (lam * (t₀ - t)) * ‖u₀Star‖) =
        ε * ((1 - Real.exp (-|lam| * (t - t₀))) / (|lam| * ‖u₀Star‖)) := by
    rw [habs_lam]
    have harg : - -lam * (t - t₀) = -(lam * (t₀ - t)) := by ring
    rw [harg, Real.exp_neg]
    have hexp_ne : Real.exp (lam * (t₀ - t)) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hlam.ne', hu₀_pos.ne', hexp_ne]
    ring
  have h1 :
      ‖(u t - uStar t) / firstOrderNaturalResponse lam omega t₀ u₀Star t‖ ≤
        ε * ((1 - Real.exp (-|lam| * (t - t₀))) / (|lam| * ‖u₀Star‖)) := by
    rw [norm_div, hdiv_eq.symm, ← hnat_norm]
    exact div_le_div_of_nonneg_right hgen hnat_pos.le
  refine ⟨h1, ?_⟩
  have hexp_pos : 0 < Real.exp (-|lam| * (t - t₀)) := Real.exp_pos _
  have hnum : 1 - Real.exp (-|lam| * (t - t₀)) ≤ 1 := by linarith
  have hdenom_pos : 0 < -lam * ‖u₀Star‖ := mul_pos hlam_pos hu₀_pos
  have hdiv : (1 - Real.exp (-|lam| * (t - t₀))) / (|lam| * ‖u₀Star‖) ≤ 1 / (-lam * ‖u₀Star‖) := by
    rw [habs_lam] at hnum ⊢
    exact div_le_div_of_nonneg_right hnum hdenom_pos.le
  calc
    ε * ((1 - Real.exp (-|lam| * (t - t₀))) / (|lam| * ‖u₀Star‖))
        ≤ ε * (1 / (-lam * ‖u₀Star‖)) := mul_le_mul_of_nonneg_left hdiv hε
    _ = ε / (-lam * ‖u₀Star‖) := by ring

/-- Asymptotic relative error bound in the divergent regime (`lam < 0`, `u₀* ≠ 0`):
`‖(u t - u* t) / u_n*(t)‖ = O(ε)` as `t → ∞`. -/
theorem firstOrder_rel_error_isBigO_of_neg {t₀ lam omega ε : ℝ}
    (hlam : lam < 0) (hε : 0 ≤ ε) {u₀Star : ℂ} (hu₀ : u₀Star ≠ 0)
    {u u' uStar uStar' f : ℝ → ℂ}
    (hu_cont : ContinuousOn u (Set.Ici t₀))
    (huStar_cont : ContinuousOn uStar (Set.Ici t₀))
    (hu : ∀ τ, t₀ < τ → HasDerivAt u (u' τ) τ)
    (huStar : ∀ τ, t₀ < τ → HasDerivAt uStar (uStar' τ) τ)
    (hsol : ∀ τ, t₀ < τ →
      uStar' τ + ((lam : ℂ) + Complex.I * (omega : ℂ)) * uStar τ = f τ)
    (hic : u t₀ = uStar t₀)
    (hres : ∀ τ, t₀ < τ →
      ‖u' τ + ((lam : ℂ) + Complex.I * (omega : ℂ)) * u τ - f τ‖ ≤ ε)
    (hint : ∀ t, t₀ ≤ t → IntervalIntegrable
      (fun τ ↦ Complex.exp (((lam * τ : ℝ) : ℂ) + Complex.I * ((omega * τ : ℝ) : ℂ)) *
        (u' τ + ((lam : ℂ) + Complex.I * (omega : ℂ)) * u τ - f τ)) volume t₀ t) :
    (fun t ↦ ‖(u t - uStar t) / firstOrderNaturalResponse lam omega t₀ u₀Star t‖) =O[atTop]
      (fun _ ↦ ε) := by
  refine isBigO_atTop_const_of_le (t₀ := t₀) (K := 1 / (-lam * ‖u₀Star‖)) hε fun t ht ↦ ?_
  have hle := firstOrder_rel_error_le_of_neg ht hlam hε hu₀
    (hu_cont.mono Set.Icc_subset_Ici_self) (huStar_cont.mono Set.Icc_subset_Ici_self)
    (fun τ hτ ↦ hu τ hτ.1) (fun τ hτ ↦ huStar τ hτ.1) (fun τ hτ ↦ hsol τ hτ.1)
    hic (fun τ hτ ↦ hres τ hτ.1) (hint t ht)
  have hbound := hle.1.trans hle.2
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  simpa [div_eq_mul_inv] using hbound

/-- Pointwise absolute error bound in the oscillatory regime (`lam = 0`):
`‖u t - u* t‖ ≤ ε * (t - t₀)`. -/
theorem firstOrder_abs_error_le_of_zero {t₀ t omega ε : ℝ} (ht : t₀ ≤ t)
    {u u' uStar uStar' f : ℝ → ℂ}
    (hu_cont : ContinuousOn u (Set.Icc t₀ t))
    (huStar_cont : ContinuousOn uStar (Set.Icc t₀ t))
    (hu : ∀ τ ∈ Set.Ioo t₀ t, HasDerivAt u (u' τ) τ)
    (huStar : ∀ τ ∈ Set.Ioo t₀ t, HasDerivAt uStar (uStar' τ) τ)
    (hsol : ∀ τ ∈ Set.Ioo t₀ t,
      uStar' τ + (Complex.I * (omega : ℂ)) * uStar τ = f τ)
    (hic : u t₀ = uStar t₀)
    (hres : ∀ τ ∈ Set.Ioc t₀ t,
      ‖u' τ + (Complex.I * (omega : ℂ)) * u τ - f τ‖ ≤ ε)
    (hint : IntervalIntegrable
      (fun τ ↦ Complex.exp (Complex.I * ((omega * τ : ℝ) : ℂ)) *
        (u' τ + (Complex.I * (omega : ℂ)) * u τ - f τ)) volume t₀ t) :
    ‖u t - uStar t‖ ≤ ε * (t - t₀) := by
  have hgen := firstOrder_norm_sub_le_integral (lam := 0) (omega := omega) ht hu_cont huStar_cont
    hu huStar (by simpa using hsol) hic (by simpa using hres) (by simpa using hint)
  simpa [mul_assoc, exp_neg_mul_integral_exp_zero] using hgen

/-- Pointwise relative error bound in the oscillatory regime (`lam = 0`, `u₀* ≠ 0`):
`u_n*(t) ≠ 0` and `‖(u t - u* t) / u_n*(t)‖ ≤ ε * (t - t₀) / ‖u₀*‖`. -/
theorem firstOrder_rel_error_le_of_zero {t₀ t omega ε : ℝ} (ht : t₀ ≤ t)
    {u₀Star : ℂ} (hu₀ : u₀Star ≠ 0) {u u' uStar uStar' f : ℝ → ℂ}
    (hu_cont : ContinuousOn u (Set.Icc t₀ t))
    (huStar_cont : ContinuousOn uStar (Set.Icc t₀ t))
    (hu : ∀ τ ∈ Set.Ioo t₀ t, HasDerivAt u (u' τ) τ)
    (huStar : ∀ τ ∈ Set.Ioo t₀ t, HasDerivAt uStar (uStar' τ) τ)
    (hsol : ∀ τ ∈ Set.Ioo t₀ t,
      uStar' τ + (Complex.I * (omega : ℂ)) * uStar τ = f τ)
    (hic : u t₀ = uStar t₀)
    (hres : ∀ τ ∈ Set.Ioc t₀ t,
      ‖u' τ + (Complex.I * (omega : ℂ)) * u τ - f τ‖ ≤ ε)
    (hint : IntervalIntegrable
      (fun τ ↦ Complex.exp (Complex.I * ((omega * τ : ℝ) : ℂ)) *
        (u' τ + (Complex.I * (omega : ℂ)) * u τ - f τ)) volume t₀ t) :
    firstOrderNaturalResponse 0 omega t₀ u₀Star t ≠ 0 ∧
      ‖(u t - uStar t) / firstOrderNaturalResponse 0 omega t₀ u₀Star t‖ ≤
        ε * (t - t₀) / ‖u₀Star‖ := by
  have habs := firstOrder_abs_error_le_of_zero ht hu_cont huStar_cont hu huStar hsol hic hres hint
  have hnat_ne : firstOrderNaturalResponse 0 omega t₀ u₀Star t ≠ 0 :=
    firstOrderNaturalResponse_ne_zero hu₀ t
  have hnat_norm : ‖firstOrderNaturalResponse 0 omega t₀ u₀Star t‖ = ‖u₀Star‖ := by
    simp [norm_firstOrderNaturalResponse]
  refine ⟨hnat_ne, ?_⟩
  rw [norm_div, hnat_norm]
  exact div_le_div_of_nonneg_right habs (norm_nonneg _)

/-- Asymptotic error bounds in the oscillatory regime (`lam = 0`, `u₀* ≠ 0`): `u_n*` never
vanishes and both absolute and relative errors are `O(ε t)` as `t → ∞`. -/
theorem firstOrder_abs_and_rel_error_isBigO_of_zero {t₀ omega ε : ℝ}
    (hε : 0 ≤ ε) {u₀Star : ℂ} (hu₀ : u₀Star ≠ 0) {u u' uStar uStar' f : ℝ → ℂ}
    (hu_cont : ContinuousOn u (Set.Ici t₀))
    (huStar_cont : ContinuousOn uStar (Set.Ici t₀))
    (hu : ∀ τ, t₀ < τ → HasDerivAt u (u' τ) τ)
    (huStar : ∀ τ, t₀ < τ → HasDerivAt uStar (uStar' τ) τ)
    (hsol : ∀ τ, t₀ < τ →
      uStar' τ + (Complex.I * (omega : ℂ)) * uStar τ = f τ)
    (hic : u t₀ = uStar t₀)
    (hres : ∀ τ, t₀ < τ →
      ‖u' τ + (Complex.I * (omega : ℂ)) * u τ - f τ‖ ≤ ε)
    (hint : ∀ t, t₀ ≤ t → IntervalIntegrable
      (fun τ ↦ Complex.exp (Complex.I * ((omega * τ : ℝ) : ℂ)) *
        (u' τ + (Complex.I * (omega : ℂ)) * u τ - f τ)) volume t₀ t) :
    (fun t ↦ ‖u t - uStar t‖) =O[atTop] (fun t ↦ ε * t) ∧
      (fun t ↦ ‖(u t - uStar t) / firstOrderNaturalResponse 0 omega t₀ u₀Star t‖) =O[atTop]
        (fun t ↦ ε * t) := by
  have habs : (fun t ↦ ‖u t - uStar t‖) =O[atTop] (fun t ↦ ε * t) := by
    have h := isBigO_atTop_mul_pow_of_le (g := fun t ↦ ‖u t - uStar t‖)
      (t₀ := t₀) (K := 1) (m := 1) hε fun t ht ↦ by
        have hle := firstOrder_abs_error_le_of_zero ht
          (hu_cont.mono Set.Icc_subset_Ici_self) (huStar_cont.mono Set.Icc_subset_Ici_self)
          (fun τ hτ ↦ hu τ hτ.1) (fun τ hτ ↦ huStar τ hτ.1) (fun τ hτ ↦ hsol τ hτ.1)
          hic (fun τ hτ ↦ hres τ hτ.1) (hint t ht)
        rw [Real.norm_of_nonneg (norm_nonneg _), mul_one, pow_one]
        exact hle
    simpa only [pow_one] using h
  have hrel : (fun t ↦ ‖(u t - uStar t) / firstOrderNaturalResponse 0 omega t₀ u₀Star t‖)
      =O[atTop] (fun t ↦ ε * t) := by
    have h := isBigO_atTop_mul_pow_of_le
      (g := fun t ↦ ‖(u t - uStar t) / firstOrderNaturalResponse 0 omega t₀ u₀Star t‖)
      (t₀ := t₀) (K := 1 / ‖u₀Star‖) (m := 1) hε fun t ht ↦ by
        have hle := (firstOrder_rel_error_le_of_zero ht hu₀
          (hu_cont.mono Set.Icc_subset_Ici_self) (huStar_cont.mono Set.Icc_subset_Ici_self)
          (fun τ hτ ↦ hu τ hτ.1) (fun τ hτ ↦ huStar τ hτ.1) (fun τ hτ ↦ hsol τ hτ.1)
          hic (fun τ hτ ↦ hres τ hτ.1) (hint t ht)).2
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        calc
          ‖(u t - uStar t) / firstOrderNaturalResponse 0 omega t₀ u₀Star t‖
              ≤ ε * (t - t₀) / ‖u₀Star‖ := hle
          _ = ε * (1 / ‖u₀Star‖) * (t - t₀) ^ 1 := by ring
    simpa only [pow_one] using h
  exact ⟨habs, hrel⟩

/-- Combined first-order linear ODE error bound across all three damping regimes: given
`‖Ru τ‖ ≤ ε` on `[t₀, ∞)` and `u(t₀) = u*(t₀) = u₀* ≠ 0`, establishes the pointwise and
asymptotic bounds for `lam > 0`, `lam < 0`, and `lam = 0` simultaneously. -/
theorem firstOrder_proposition {t₀ lam omega ε : ℝ} (hε : 0 ≤ ε)
    {u₀Star : ℂ} (hu₀ : u₀Star ≠ 0) {u u' uStar uStar' f : ℝ → ℂ}
    (hu_cont : ContinuousOn u (Set.Ici t₀))
    (huStar_cont : ContinuousOn uStar (Set.Ici t₀))
    (hu : ∀ τ, t₀ < τ → HasDerivAt u (u' τ) τ)
    (huStar : ∀ τ, t₀ < τ → HasDerivAt uStar (uStar' τ) τ)
    (hsol : ∀ τ, t₀ < τ →
      uStar' τ + ((lam : ℂ) + Complex.I * (omega : ℂ)) * uStar τ = f τ)
    (hic_u : u t₀ = u₀Star) (hic_uStar : uStar t₀ = u₀Star)
    (hres : ∀ τ, t₀ < τ →
      ‖u' τ + ((lam : ℂ) + Complex.I * (omega : ℂ)) * u τ - f τ‖ ≤ ε)
    (hint : ∀ t, t₀ ≤ t → IntervalIntegrable
      (fun τ ↦ Complex.exp (((lam * τ : ℝ) : ℂ) + Complex.I * ((omega * τ : ℝ) : ℂ)) *
        (u' τ + ((lam : ℂ) + Complex.I * (omega : ℂ)) * u τ - f τ)) volume t₀ t) :
    (0 < lam → (∀ t, t₀ ≤ t → ‖u t - uStar t‖ ≤ ε / lam) ∧
        (fun t ↦ ‖u t - uStar t‖) =O[atTop] (fun _ ↦ ε)) ∧
      (lam < 0 →
        (∀ t, t₀ ≤ t →
          ‖(u t - uStar t) / firstOrderNaturalResponse lam omega t₀ u₀Star t‖ ≤
            ε / (-lam * ‖u₀Star‖)) ∧
        (fun t ↦ ‖(u t - uStar t) / firstOrderNaturalResponse lam omega t₀ u₀Star t‖) =O[atTop]
          (fun _ ↦ ε)) ∧
      (lam = 0 →
        (∀ t, t₀ ≤ t → ‖u t - uStar t‖ ≤ ε * (t - t₀)) ∧
        (fun t ↦ ‖u t - uStar t‖) =O[atTop] (fun t ↦ ε * t) ∧
        (fun t ↦ ‖(u t - uStar t) / firstOrderNaturalResponse 0 omega t₀ u₀Star t‖) =O[atTop]
          (fun t ↦ ε * t)) := by
  have hic : u t₀ = uStar t₀ := hic_u.trans hic_uStar.symm
  refine ⟨fun hpos ↦ ⟨fun t ht ↦ ?_, ?_⟩, fun hneg ↦ ⟨fun t ht ↦ ?_, ?_⟩,
      fun hzero ↦ ⟨fun t ht ↦ ?_, ?_⟩⟩
  · have h := firstOrder_abs_error_le_of_pos ht hpos hε
      (hu_cont.mono Set.Icc_subset_Ici_self) (huStar_cont.mono Set.Icc_subset_Ici_self)
      (fun τ hτ ↦ hu τ hτ.1) (fun τ hτ ↦ huStar τ hτ.1) (fun τ hτ ↦ hsol τ hτ.1)
      hic (fun τ hτ ↦ hres τ hτ.1) (hint t ht)
    exact h.1.trans h.2
  · exact firstOrder_abs_error_isBigO_of_pos hpos hε hu_cont huStar_cont hu huStar hsol hic
      hres hint
  · have h := firstOrder_rel_error_le_of_neg ht hneg hε hu₀
      (hu_cont.mono Set.Icc_subset_Ici_self) (huStar_cont.mono Set.Icc_subset_Ici_self)
      (fun τ hτ ↦ hu τ hτ.1) (fun τ hτ ↦ huStar τ hτ.1) (fun τ hτ ↦ hsol τ hτ.1)
      hic (fun τ hτ ↦ hres τ hτ.1) (hint t ht)
    exact h.1.trans h.2
  · exact firstOrder_rel_error_isBigO_of_neg hneg hε hu₀ hu_cont huStar_cont hu huStar hsol hic
      hres hint
  · subst hzero
    exact firstOrder_abs_error_le_of_zero ht
      (hu_cont.mono Set.Icc_subset_Ici_self) (huStar_cont.mono Set.Icc_subset_Ici_self)
      (fun τ hτ ↦ hu τ hτ.1) (fun τ hτ ↦ huStar τ hτ.1)
      (fun τ hτ ↦ by simpa using hsol τ hτ.1)
      hic (fun τ hτ ↦ by simpa using hres τ hτ.1) (by simpa using hint t ht)
  · subst hzero
    exact firstOrder_abs_and_rel_error_isBigO_of_zero hε hu₀ hu_cont huStar_cont hu huStar
      (by simpa using hsol) hic (by simpa using hres) (by simpa using hint)

end FirstOrderProposition

section Witnesses

private lemma hasDerivAt_unit_perturbation (c : ℂ) (hc : c ≠ 0) (τ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 - Complex.exp (-(c * (x : ℂ)))) / c)
      (Complex.exp (-(c * (τ : ℂ)))) τ := by
  have hid : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) τ := by
    simpa using (hasDerivAt_id τ).ofReal_comp
  have hr : HasDerivAt (fun x : ℝ ↦ -(c * (x : ℂ))) (-c) τ := by
    have h1 := hid.const_mul (-c)
    convert h1 using 1
    · ext x; ring
    · ring
  have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (-(c * (x : ℂ))))
      ((-c) * Complex.exp (-(c * (τ : ℂ)))) τ := by
    have h := (Complex.hasDerivAt_exp (-(c * (τ : ℂ)))).scomp τ hr
    exact h.congr_deriv (smul_eq_mul _ _)
  have hsub := (hasDerivAt_const τ (1 : ℂ)).sub hexp
  simpa [hc] using (hsub.div_const c).congr_deriv (by simp [hc])

/-- Non-vacuity witness in the convergent regime (`lam = 3 > 0`, `omega = 2`, `u₀* = 2`,
`ε = 1`), showing joint satisfaction of all ODE, IC, and residual hypotheses and verifying the
strict bound `‖u t - u* t‖ ≤ 1 / 3`. -/
theorem firstOrder_pos_witness (t : ℝ) (ht : 0 ≤ t) :
    let uStar := firstOrderNaturalResponse 3 2 0 2
    let c : ℂ := (3 : ℂ) + Complex.I * (2 : ℂ)
    let u : ℝ → ℂ := fun x ↦ uStar x + (1 - Complex.exp (-(c * (x : ℂ)))) / c
    u 0 = uStar 0 ∧
      (∀ τ : ℝ, ‖deriv u τ + c * u τ‖ ≤ 1) ∧
      ‖u t - uStar t‖ ≤ 1 / 3 := by
  intro uStar c u
  have hcne : c ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [c] at hre
  have huStar_deriv : ∀ τ : ℝ, HasDerivAt uStar (-(c * uStar τ)) τ :=
    fun τ ↦ hasDerivAt_firstOrderNaturalResponse 3 2 0 2 τ
  have hu_deriv : ∀ τ : ℝ, HasDerivAt u (-(c * uStar τ) + Complex.exp (-(c * (τ : ℂ)))) τ :=
    fun τ ↦ (huStar_deriv τ).add (hasDerivAt_unit_perturbation c hcne τ)
  refine ⟨by simp [u], fun τ ↦ ?_, ?_⟩
  · rw [(hu_deriv τ).deriv]
    have hres_eq : -(c * uStar τ) + Complex.exp (-(c * (τ : ℂ))) + c * u τ = 1 := by
      simp only [u]
      field_simp [hcne]
      ring
    rw [hres_eq]
    simp
  · have hcont_u : ContinuousOn u (Set.Icc 0 t) :=
      (continuous_iff_continuousAt.mpr fun x ↦ (hu_deriv x).continuousAt).continuousOn
    have hcont_uStar : ContinuousOn uStar (Set.Icc 0 t) :=
      (continuous_iff_continuousAt.mpr fun x ↦ (huStar_deriv x).continuousAt).continuousOn
    have hres_const : ∀ τ : ℝ,
        -(c * uStar τ) + Complex.exp (-(c * (τ : ℂ))) + c * u τ - 0 = 1 := by
      intro τ
      simp only [u]
      field_simp [hcne]
      ring
    have hhint : IntervalIntegrable
        (fun τ ↦ Complex.exp (((3 * τ : ℝ) : ℂ) + Complex.I * ((2 * τ : ℝ) : ℂ)) *
          (-(c * uStar τ) + Complex.exp (-(c * (τ : ℂ))) + c * u τ - 0)) volume 0 t := by
      have hexp_int : IntervalIntegrable
          (fun τ ↦ Complex.exp (((3 * τ : ℝ) : ℂ) + Complex.I * ((2 * τ : ℝ) : ℂ))) volume 0 t :=
        Continuous.intervalIntegrable (by fun_prop) 0 t
      refine hexp_int.congr_ae (ae_of_all _ fun τ ↦ ?_)
      dsimp only
      rw [hres_const τ]
      ring
    have hprop := firstOrder_abs_error_le_of_pos (t₀ := 0) (t := t) (lam := 3) (omega := 2)
      (ε := 1) ht (by norm_num) (by norm_num) hcont_u hcont_uStar
      (fun τ _ ↦ hu_deriv τ) (fun τ _ ↦ huStar_deriv τ)
      (fun τ _ ↦ by simp [c]) (by simp [u])
      (fun τ _ ↦ by
        change ‖-(c * uStar τ) + Complex.exp (-(c * (τ : ℂ))) + c * u τ - 0‖ ≤ 1
        rw [hres_const τ]; simp)
      hhint
    exact hprop.1.trans hprop.2

/-- Non-vacuity witness in the divergent regime (`lam = -2 < 0`, `omega = 1`, `u₀* = 3`,
`ε = 1`), verifying the uniform relative error bound `‖(u t - u* t) / u*(t)‖ ≤ 1 / 6`. -/
theorem firstOrder_neg_witness (t : ℝ) (ht : 0 ≤ t) :
    let uStar := firstOrderNaturalResponse (-2) 1 0 3
    let c : ℂ := ((-2 : ℝ) : ℂ) + Complex.I * (1 : ℂ)
    let u : ℝ → ℂ := fun x ↦ uStar x + (1 - Complex.exp (-(c * (x : ℂ)))) / c
    u 0 = uStar 0 ∧
      (∀ τ : ℝ, ‖deriv u τ + c * u τ‖ ≤ 1) ∧
      ‖(u t - uStar t) / uStar t‖ ≤ 1 / (2 * ‖(3 : ℂ)‖) := by
  intro uStar c u
  have hcne : c ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [c] at hre
  have huStar_deriv : ∀ τ : ℝ, HasDerivAt uStar (-(c * uStar τ)) τ :=
    fun τ ↦ hasDerivAt_firstOrderNaturalResponse (-2) 1 0 3 τ
  have hu_deriv : ∀ τ : ℝ, HasDerivAt u (-(c * uStar τ) + Complex.exp (-(c * (τ : ℂ)))) τ :=
    fun τ ↦ (huStar_deriv τ).add (hasDerivAt_unit_perturbation c hcne τ)
  refine ⟨by simp [u], fun τ ↦ ?_, ?_⟩
  · rw [(hu_deriv τ).deriv]
    have hres_eq : -(c * uStar τ) + Complex.exp (-(c * (τ : ℂ))) + c * u τ = 1 := by
      simp only [u]; field_simp [hcne]; ring
    rw [hres_eq]; simp
  · have hcont_u : ContinuousOn u (Set.Icc 0 t) :=
      (continuous_iff_continuousAt.mpr fun x ↦ (hu_deriv x).continuousAt).continuousOn
    have hcont_uStar : ContinuousOn uStar (Set.Icc 0 t) :=
      (continuous_iff_continuousAt.mpr fun x ↦ (huStar_deriv x).continuousAt).continuousOn
    have hres_const : ∀ τ : ℝ,
        -(c * uStar τ) + Complex.exp (-(c * (τ : ℂ))) + c * u τ - 0 = 1 := by
      intro τ
      simp only [u]
      field_simp [hcne]
      ring
    have hhint : IntervalIntegrable
        (fun τ ↦ Complex.exp ((((-2 : ℝ) * τ : ℝ) : ℂ) + Complex.I * ((1 * τ : ℝ) : ℂ)) *
          (-(c * uStar τ) + Complex.exp (-(c * (τ : ℂ))) + c * u τ - 0)) volume 0 t := by
      have hexp_int : IntervalIntegrable
          (fun τ ↦ Complex.exp ((((-2 : ℝ) * τ : ℝ) : ℂ) + Complex.I * ((1 * τ : ℝ) : ℂ)))
          volume 0 t :=
        Continuous.intervalIntegrable (by fun_prop) 0 t
      refine hexp_int.congr_ae (ae_of_all _ fun τ ↦ ?_)
      dsimp only
      rw [hres_const τ]
      ring
    have hprop := firstOrder_rel_error_le_of_neg (t₀ := 0) (t := t) (lam := -2) (omega := 1)
      (ε := 1) ht (by norm_num) (by norm_num) (by norm_num : (3 : ℂ) ≠ 0) hcont_u hcont_uStar
      (fun τ _ ↦ hu_deriv τ) (fun τ _ ↦ huStar_deriv τ)
      (fun τ _ ↦ by simp [c]) (by simp [u])
      (fun τ _ ↦ by
        change ‖-(c * uStar τ) + Complex.exp (-(c * (τ : ℂ))) + c * u τ - 0‖ ≤ 1
        rw [hres_const τ]; simp)
      hhint
    simpa [uStar] using hprop.1.trans hprop.2

/-- Non-vacuity and sharpness witness in the oscillatory regime (`lam = 0`, `omega = 1`,
`u₀* = 1`, `ε = 1`), attaining `‖u t - u* t‖ = t` for `t ≥ 0`. -/
theorem firstOrder_zero_witness (t : ℝ) (ht : 0 ≤ t) :
    let uStar := firstOrderNaturalResponse 0 1 0 1
    let u : ℝ → ℂ := fun x ↦ uStar x + (x : ℂ) * Complex.exp (-Complex.I * (x : ℂ))
    u 0 = uStar 0 ∧
      (∀ τ : ℝ, ‖deriv u τ + Complex.I * u τ‖ = 1) ∧
      ‖u t - uStar t‖ = t := by
  intro uStar u
  have huStar_deriv : ∀ τ : ℝ, HasDerivAt uStar (-Complex.I * uStar τ) τ := by
    intro τ
    simpa using hasDerivAt_firstOrderNaturalResponse 0 1 0 1 τ
  have hw_deriv : ∀ τ : ℝ,
      HasDerivAt (fun x : ℝ ↦ (x : ℂ) * Complex.exp (-Complex.I * (x : ℂ)))
        ((1 - Complex.I * (τ : ℂ)) * Complex.exp (-Complex.I * (τ : ℂ))) τ := by
    intro τ
    have hid : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) τ := by
      simpa using (hasDerivAt_id τ).ofReal_comp
    have harg : HasDerivAt (fun x : ℝ ↦ -Complex.I * (x : ℂ)) (-Complex.I) τ := by
      simpa using hid.const_mul (-Complex.I)
    have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ)))
        ((-Complex.I) * Complex.exp (-Complex.I * (τ : ℂ))) τ := by
      have h := (Complex.hasDerivAt_exp (-Complex.I * (τ : ℂ))).scomp τ harg
      exact h.congr_deriv (smul_eq_mul _ _)
    convert hid.mul hexp using 1
    ring
  have hu_deriv : ∀ τ : ℝ,
      HasDerivAt u
        (-Complex.I * uStar τ + (1 - Complex.I * (τ : ℂ)) * Complex.exp (-Complex.I * (τ : ℂ)))
        τ :=
    fun τ ↦ (huStar_deriv τ).add (hw_deriv τ)
  refine ⟨by simp [u], fun τ ↦ ?_, ?_⟩
  · rw [(hu_deriv τ).deriv]
    have hres : -Complex.I * uStar τ +
        (1 - Complex.I * (τ : ℂ)) * Complex.exp (-Complex.I * (τ : ℂ)) + Complex.I * u τ =
        Complex.exp (-Complex.I * (τ : ℂ)) := by
      simp only [u]
      ring
    rw [hres, show -Complex.I * (τ : ℂ) = ↑(-τ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  · simp only [u, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht]
    have h1 : ‖Complex.exp (-Complex.I * (t : ℂ))‖ = 1 := by
      rw [show -Complex.I * (t : ℂ) = ↑(-t) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [h1, mul_one]

end Witnesses

end Papers.arxiv_2207_01114
