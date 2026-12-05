module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Qi, "An efficient numerical algorithm
   for the moment neural activation", arXiv:2212.01480 (v1), https://arxiv.org/abs/2212.01480.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexErfi
public import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics
public import PaperLib.Analysis.SpecialFunctions.ScaledErfc

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Dawson-Like Special Functions for the Moment Neural Activation

Definitions, regularity, derivatives, bounds, and exact reflection identities for the four
Dawson-like functions $g, h, G, H$ appearing in the diffusion approximation of leaky
integrate-and-fire neurons.

## Main declarations

- `Papers.«arxiv-2212.01480».dawsonG`: the scaled Dawson-like integral
  $g(x) = e^{x^2} \int_{-\infty}^x e^{-u^2} \, du$.
- `Papers.«arxiv-2212.01480».dawsonH`: the second-order Dawson-like integral
  $h(x) = e^{x^2} \int_{-\infty}^x e^{-u^2} [g(u)]^2 \, du$.
- `Papers.«arxiv-2212.01480».dawsonIntG`: the primitive $G(x) = \int_0^x g(u) \, du$.
- `Papers.«arxiv-2212.01480».dawsonIntH`: the primitive $H(x) = \int_{-\infty}^x h(u) \, du$.
- `Papers.«arxiv-2212.01480».dawsonG_eq_erfc`, `Papers.«arxiv-2212.01480».dawsonG_eq_erfcx`,
  `Papers.«arxiv-2212.01480».dawsonG_pos_eq`, `Papers.«arxiv-2212.01480».dawsonIntG_pos_eq`,
  `Papers.«arxiv-2212.01480».dawsonH_zero`, `Papers.«arxiv-2212.01480».dawsonH_pos_eq`:
  special-function bridges and exact reflection identities.
- `Papers.«arxiv-2212.01480».hasDerivAt_dawsonG`, `Papers.«arxiv-2212.01480».hasDerivAt_dawsonH`,
  `Papers.«arxiv-2212.01480».hasDerivAt_dawsonIntG`,
  `Papers.«arxiv-2212.01480».hasDerivAt_dawsonIntH`,
  `Papers.«arxiv-2212.01480».strictMono_dawsonG`, `Papers.«arxiv-2212.01480».strictMono_dawsonH`,
  `Papers.«arxiv-2212.01480».dawsonIntG_sub_eq_integral`,
  `Papers.«arxiv-2212.01480».dawsonIntH_sub_eq_integral`: exact first derivatives, strict
  monotonicity, and interval integral difference identities.

## Source correspondence

- `algorithms/moment_activation.tex` (`arXiv:2212.01480v1`):
  - `\label{eq:g}`: `dawsonG`, `dawsonG_def`.
  - `\label{eq:h}`: `dawsonH`, `dawsonH_def`.
  - `\label{eq:G}`: `dawsonIntG`, `dawsonIntG_def`.
  - `\label{eq:H}`: `dawsonIntH`, `dawsonIntH_def`.
- `algorithms/fast_dawson.tex` (`arXiv:2212.01480v1`):
  - `\label{eq:g_pos}`: `dawsonG_pos_eq`, `dawsonG_eq_erfc`, `dawsonG_eq_erfcx`.
  - `\label{eq:G_pos}`: `dawsonIntG_pos_eq`.
  - `\label{eq:h_pos}`: `dawsonH_zero`, `dawsonH_pos_eq`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2212_01480

private theorem isConst_of_hasDerivAt_eq_zero {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f 0 x) (x y : ℝ) : f x = f y := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hxy
      (fun t _ ↦ (hf t).continuousAt.continuousWithinAt) (fun t _ ↦ hf t)
    have hsub := (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hxy.ne')
    linarith
  · rfl
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hyx
      (fun t _ ↦ (hf t).continuousAt.continuousWithinAt) (fun t _ ↦ hf t)
    have hsub := (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hyx.ne')
    linarith

private theorem isConst_of_hasDerivAt_eq_zero_Ici {f : ℝ → ℝ} {a : ℝ}
    (hcont : ContinuousOn f (Set.Ici a))
    (hderiv : ∀ x ∈ Set.Ioi a, HasDerivAt f 0 x) {x : ℝ} (hx : a ≤ x) :
    f x = f a := by
  rcases eq_or_lt_of_le hx with rfl | hax
  · rfl
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hax
      (hcont.mono Set.Icc_subset_Ici_self) (fun t ht ↦ hderiv t ht.1)
    have hsub := (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hax.ne')
    linarith

/-! ### Integrability and definition of `dawsonG` -/

private theorem integrableOn_exp_neg_sq_Iic (x : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u ^ 2)) (Set.Iic x) := by
  simpa using (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn

/-- First Dawson-like function `g(x) = exp (x ^ 2) * ∫ u in Iic x, exp (-u ^ 2)`. -/
@[expose] def dawsonG (x : ℝ) : ℝ :=
  Real.exp (x ^ 2) * ∫ u in Set.Iic x, Real.exp (-u ^ 2)

/-- Unfolding lemma for `dawsonG`. -/
theorem dawsonG_def (x : ℝ) :
    dawsonG x = Real.exp (x ^ 2) * ∫ u in Set.Iic x, Real.exp (-u ^ 2) := rfl

private theorem integral_Iic_exp_neg_sq (x : ℝ) :
    ∫ u in Set.Iic x, Real.exp (-u ^ 2) = Real.sqrt Real.pi / 2 * TauCeti.Real.erfc (-x) := by
  have hcomp : ∫ u in Set.Iic x, Real.exp (-u ^ 2) = ∫ t in Set.Ioi (-x), Real.exp (-t ^ 2) := by
    have h := integral_comp_neg_Iic x (fun t : ℝ ↦ Real.exp (-t ^ 2))
    simpa [neg_sq] using h
  rw [hcomp, TauCeti.Real.integral_Ioi_exp_neg_sq]

/-- Bridge between `dawsonG` and `TauCeti.Real.erfc`:
`g(x) = (√π / 2) * exp (x ^ 2) * erfc (-x)`. -/
theorem dawsonG_eq_erfc (x : ℝ) :
    dawsonG x = Real.sqrt Real.pi / 2 * Real.exp (x ^ 2) * TauCeti.Real.erfc (-x) := by
  rw [dawsonG_def, integral_Iic_exp_neg_sq]; ring

/-- Bridge between `dawsonG` and `Real.erfcx` (`fast_dawson.tex` line 15):
`g(x) = (√π / 2) * erfcx (-x)`. -/
theorem dawsonG_eq_erfcx (x : ℝ) :
    dawsonG x = Real.sqrt Real.pi / 2 * Real.erfcx (-x) := by
  rw [dawsonG_eq_erfc, Real.erfcx_def, neg_sq]; ring

/-- `dawsonG` is strictly positive everywhere on `ℝ`. -/
theorem dawsonG_pos (x : ℝ) : 0 < dawsonG x := by
  rw [dawsonG_eq_erfc]
  exact mul_pos (mul_pos (div_pos (Real.sqrt_pos.mpr Real.pi_pos) two_pos) (Real.exp_pos _))
    (TauCeti.Real.erfc_pos _)

/-- Value of `dawsonG` at the origin: `g(0) = √π / 2`. -/
@[simp]
theorem dawsonG_zero : dawsonG 0 = Real.sqrt Real.pi / 2 := by
  simp [dawsonG_eq_erfc, TauCeti.Real.erfc_zero]

/-- Symmetric sum identity `g(x) + g(-x) = √π * exp (x ^ 2)`. -/
theorem dawsonG_add_neg (x : ℝ) :
    dawsonG x + dawsonG (-x) = Real.sqrt Real.pi * Real.exp (x ^ 2) := by
  rw [dawsonG_eq_erfc, dawsonG_eq_erfc, neg_neg, neg_sq, TauCeti.Real.erfc_neg]
  ring

/-- Reflection identity `g(x) = √π * exp (x ^ 2) - g(-x)`. -/
theorem dawsonG_pos_eq (x : ℝ) :
    dawsonG x = Real.sqrt Real.pi * Real.exp (x ^ 2) - dawsonG (-x) := by
  linarith [dawsonG_add_neg x]

/-- Exact derivative `g'(x) = 2 * x * g(x) + 1`. -/
theorem hasDerivAt_dawsonG (x : ℝ) :
    HasDerivAt dawsonG (2 * x * dawsonG x + 1) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.sqrt Real.pi / 2 * Real.exp (t ^ 2))
      (Real.sqrt Real.pi / 2 * (Real.exp (x ^ 2) * (2 * x))) x :=
    ((hasDerivAt_pow 2 x).exp.const_mul _).congr_deriv (by simp)
  have h2 : HasDerivAt (fun t : ℝ ↦ TauCeti.Real.erfc (-t))
      (-(2 / Real.sqrt Real.pi * Real.exp (-(-x) ^ 2)) * (-1)) x :=
    (TauCeti.Real.hasDerivAt_erfc (-x)).comp x (hasDerivAt_neg x)
  have hprod : HasDerivAt dawsonG
      (Real.sqrt Real.pi / 2 * (Real.exp (x ^ 2) * (2 * x)) * TauCeti.Real.erfc (-x) +
        Real.sqrt Real.pi / 2 * Real.exp (x ^ 2) *
          (-(2 / Real.sqrt Real.pi * Real.exp (-(-x) ^ 2)) * -1)) x :=
    (h1.mul h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by dsimp; exact dawsonG_eq_erfc t)
  refine hprod.congr_deriv ?_
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hexp : Real.exp (x ^ 2) * Real.exp (-(-x) ^ 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc
    Real.sqrt Real.pi / 2 * (Real.exp (x ^ 2) * (2 * x)) * TauCeti.Real.erfc (-x) +
        Real.sqrt Real.pi / 2 * Real.exp (x ^ 2) *
          (-(2 / Real.sqrt Real.pi * Real.exp (-(-x) ^ 2)) * -1)
      = 2 * x * (Real.sqrt Real.pi / 2 * Real.exp (x ^ 2) * TauCeti.Real.erfc (-x)) +
          (Real.sqrt Real.pi / Real.sqrt Real.pi) * (Real.exp (x ^ 2) * Real.exp (-(-x) ^ 2)) := by
          ring
    _ = 2 * x * dawsonG x + 1 := by
          rw [← dawsonG_eq_erfc, div_self hpi, hexp]; ring

/-- `dawsonG` is differentiable everywhere on `ℝ`. -/
theorem differentiable_dawsonG : Differentiable ℝ dawsonG :=
  fun x ↦ (hasDerivAt_dawsonG x).differentiableAt

/-- `dawsonG` is continuous everywhere on `ℝ`. -/
theorem continuous_dawsonG : Continuous dawsonG :=
  differentiable_dawsonG.continuous

/-- Upper bound `g(x) < 1 / (-2 * x)` on the negative half-line `x < 0`. -/
theorem dawsonG_lt_inv_two_mul_neg {x : ℝ} (hx : x < 0) :
    dawsonG x < 1 / (-2 * x) := by
  have hx' : 0 < -x := neg_pos.mpr hx
  have herfc := TauCeti.Real.erfc_lt_erfcAsympSum_odd 0 hx'
  rw [TauCeti.Real.erfcAsympSum_succ, TauCeti.Real.erfcAsympSum_zero,
    TauCeti.Real.erfcAsympCoeff_zero] at herfc
  simp only [zero_add, mul_one, neg_sq] at herfc
  have herfc' : TauCeti.Real.erfc (-x) < Real.exp (-x ^ 2) / (Real.sqrt Real.pi * -x) := by
    simpa using herfc
  rw [dawsonG_eq_erfc]
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hexp : 0 < Real.exp (x ^ 2) := Real.exp_pos _
  calc
    Real.sqrt Real.pi / 2 * Real.exp (x ^ 2) * TauCeti.Real.erfc (-x)
      < Real.sqrt Real.pi / 2 * Real.exp (x ^ 2) *
          (Real.exp (-x ^ 2) / (Real.sqrt Real.pi * -x)) := by
          gcongr
    _ = (Real.sqrt Real.pi / Real.sqrt Real.pi) *
          (Real.exp (x ^ 2) * Real.exp (-x ^ 2)) / (-2 * x) := by ring
    _ = 1 / (-2 * x) := by
          rw [div_self hpi.ne', ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- `dawsonG` is strictly increasing on `ℝ`. -/
theorem strictMono_dawsonG : StrictMono dawsonG := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rw [(hasDerivAt_dawsonG x).deriv]
  rcases le_or_gt 0 x with hx | hx
  · have := dawsonG_pos x; positivity
  · have hmul : (-2 * x) * dawsonG x < 1 :=
      (lt_div_iff₀' (by linarith : 0 < -2 * x)).mp (dawsonG_lt_inv_two_mul_neg hx)
    linarith

private theorem erfc_le_exp_neg_sq {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.Real.erfc t ≤ Real.exp (-t ^ 2) := by
  have h := TauCeti.Real.erfc_div_two_eq_gaussianQ t
  have hq := ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two
    (by positivity : (0 : ℝ) ≤ Real.sqrt 2 * t)
  have hsq : -(Real.sqrt 2 * t) ^ 2 / 2 = -t ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    ring
  rw [hsq] at hq
  linarith

/-- On `(-∞, 0]`, `g(x) ≤ √π / 2`. -/
theorem dawsonG_le_sqrt_pi_div_two {x : ℝ} (hx : x ≤ 0) :
    dawsonG x ≤ Real.sqrt Real.pi / 2 := by
  rw [dawsonG_eq_erfc]
  have herfc := erfc_le_exp_neg_sq (neg_nonneg.mpr hx)
  have hpi : 0 ≤ Real.sqrt Real.pi / 2 := div_nonneg (Real.sqrt_nonneg _) zero_le_two
  calc
    Real.sqrt Real.pi / 2 * Real.exp (x ^ 2) * TauCeti.Real.erfc (-x)
      ≤ Real.sqrt Real.pi / 2 * Real.exp (x ^ 2) * Real.exp (-(-x) ^ 2) := by
          gcongr
    _ = Real.sqrt Real.pi / 2 * (Real.exp (x ^ 2) * Real.exp (-(-x) ^ 2)) := by ring
    _ = Real.sqrt Real.pi / 2 := by
          rw [← Real.exp_add]; ring_nf; rw [Real.exp_zero, mul_one]

/-! ### Primitive `dawsonIntG` (`G(x) = ∫_0^x g(u) du`) -/

/-- Primitive `G(x) = ∫ u in 0..x, g(u)`. -/
@[expose] def dawsonIntG (x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..x, dawsonG u

/-- Unfolding lemma for `dawsonIntG`. -/
theorem dawsonIntG_def (x : ℝ) :
    dawsonIntG x = ∫ u in (0 : ℝ)..x, dawsonG u := rfl

/-- Value at zero: `G(0) = 0`. -/
@[simp]
theorem dawsonIntG_zero : dawsonIntG 0 = 0 := by
  simp [dawsonIntG_def]

/-- Exact derivative `G'(x) = g(x)`. -/
theorem hasDerivAt_dawsonIntG (x : ℝ) :
    HasDerivAt dawsonIntG (dawsonG x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (continuous_dawsonG.intervalIntegrable 0 x)
    (continuous_dawsonG.stronglyMeasurableAtFilter _ _)
    continuous_dawsonG.continuousAt

/-- `dawsonIntG` is differentiable everywhere on `ℝ`. -/
theorem differentiable_dawsonIntG : Differentiable ℝ dawsonIntG :=
  fun x ↦ (hasDerivAt_dawsonIntG x).differentiableAt

/-- `dawsonIntG` is continuous everywhere on `ℝ`. -/
theorem continuous_dawsonIntG : Continuous dawsonIntG :=
  differentiable_dawsonIntG.continuous

/-- `dawsonIntG` is strictly increasing on `ℝ`. -/
theorem strictMono_dawsonIntG : StrictMono dawsonIntG :=
  strictMono_of_deriv_pos fun x ↦ by
    rw [(hasDerivAt_dawsonIntG x).deriv]
    exact dawsonG_pos x

/-- Difference identity `G(b) - G(a) = ∫ u in a..b, g(u)`. -/
theorem dawsonIntG_sub_eq_integral (a b : ℝ) :
    dawsonIntG b - dawsonIntG a = ∫ u in a..b, dawsonG u := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_dawsonIntG t) (continuous_dawsonG.intervalIntegrable a b)
  exact h.symm

/-- Reflection identity `G(x) = (π / 2) * erfi x + G(-x)`. -/
theorem dawsonIntG_pos_eq (x : ℝ) :
    dawsonIntG x = Real.pi / 2 * Real.erfi x + dawsonIntG (-x) := by
  let F : ℝ → ℝ := fun t ↦ dawsonIntG t - dawsonIntG (-t) - Real.pi / 2 * Real.erfi t
  have hderiv : ∀ t : ℝ, HasDerivAt F 0 t := fun t ↦ by
    have h1 := hasDerivAt_dawsonIntG t
    have h2 : HasDerivAt (fun s : ℝ ↦ dawsonIntG (-s)) (dawsonG (-t) * (-1)) t :=
      (hasDerivAt_dawsonIntG (-t)).comp t (hasDerivAt_neg t)
    have h3 := (Real.hasDerivAt_erfi t).const_mul (Real.pi / 2)
    refine ((h1.sub h2).sub h3).congr_deriv ?_
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hpi_sq : Real.pi / Real.sqrt Real.pi = Real.sqrt Real.pi := by
      rw [div_eq_iff hpi, Real.mul_self_sqrt Real.pi_pos.le]
    calc
      dawsonG t - dawsonG (-t) * -1 - Real.pi / 2 * (2 / Real.sqrt Real.pi * Real.exp (t ^ 2))
        = (dawsonG t + dawsonG (-t)) - (Real.pi / Real.sqrt Real.pi) * Real.exp (t ^ 2) := by ring
      _ = 0 := by rw [dawsonG_add_neg, hpi_sq, sub_self]
  have hconst : F x = F 0 := isConst_of_hasDerivAt_eq_zero hderiv x 0
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0] at hconst
  dsimp [F] at hconst
  linarith

/-! ### Second Dawson-like function `dawsonH` (`h(x) = exp(x^2) * ∫_{-∞}^x exp(-u^2) g(u)^2 du`) -/

/-- The weighted square `u ↦ exp (-u ^ 2) * (dawsonG u) ^ 2` is integrable on `(-∞, x]`. -/
theorem integrableOn_exp_neg_sq_mul_dawsonG_sq_Iic (x : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u ^ 2) * (dawsonG u) ^ 2) (Set.Iic x) := by
  have hcont : Continuous (fun u : ℝ ↦ Real.exp (-u ^ 2) * (dawsonG u) ^ 2) :=
    (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-u ^ 2)).mul (continuous_dawsonG.pow 2)
  have hneg : IntegrableOn (fun u : ℝ ↦ Real.exp (-u ^ 2) * (dawsonG u) ^ 2) (Set.Iic 0) := by
    refine ((integrableOn_exp_neg_sq_Iic 0).const_mul (Real.pi / 4)).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    have hg := dawsonG_le_sqrt_pi_div_two hu
    have hsq : (dawsonG u) ^ 2 ≤ Real.pi / 4 := by
      calc
        (dawsonG u) ^ 2 ≤ (Real.sqrt Real.pi / 2) ^ 2 := by
          nlinarith [dawsonG_pos u]
        _ = Real.pi / 4 := by
          rw [div_pow, Real.sq_sqrt Real.pi_pos.le]; norm_num
    calc
      Real.exp (-u ^ 2) * (dawsonG u) ^ 2
        ≤ Real.exp (-u ^ 2) * (Real.pi / 4) := by gcongr
      _ = Real.pi / 4 * Real.exp (-u ^ 2) := by ring
  have hpos : IntegrableOn (fun u : ℝ ↦ Real.exp (-u ^ 2) * (dawsonG u) ^ 2)
      (Set.Ioc 0 (max x 0)) :=
    hcont.integrableOn_Ioc
  exact (hneg.union hpos).mono_set fun u (hu : u ≤ x) ↦ by
    by_cases hu0 : u ≤ 0
    · exact Or.inl hu0
    · exact Or.inr ⟨not_le.mp hu0, le_trans hu (le_max_left x 0)⟩

/-- Second Dawson-like function `h(x) = exp (x ^ 2) * ∫ u in Iic x, exp (-u ^ 2) * g(u) ^ 2`. -/
@[expose] def dawsonH (x : ℝ) : ℝ :=
  Real.exp (x ^ 2) * ∫ u in Set.Iic x, Real.exp (-u ^ 2) * (dawsonG u) ^ 2

/-- Unfolding lemma for `dawsonH`. -/
theorem dawsonH_def (x : ℝ) :
    dawsonH x = Real.exp (x ^ 2) * ∫ u in Set.Iic x, Real.exp (-u ^ 2) * (dawsonG u) ^ 2 := rfl

/-- `dawsonH` is strictly positive everywhere on `ℝ`. -/
theorem dawsonH_pos (x : ℝ) : 0 < dawsonH x := by
  rw [dawsonH_def]
  refine mul_pos (Real.exp_pos _) ?_
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae]
  · simp only [Function.support_mul]
    have hsupp1 : Function.support (fun u : ℝ ↦ Real.exp (-u ^ 2)) = Set.univ := by
      ext u; simp [(Real.exp_pos _).ne']
    have hsupp2 : Function.support (fun u : ℝ ↦ (dawsonG u) ^ 2) = Set.univ := by
      ext u; simp [(dawsonG_pos u).ne']
    rw [hsupp1, hsupp2, univ_inter, univ_inter, Real.volume_Iic]
    exact ENNReal.zero_lt_top
  · exact Filter.Eventually.of_forall fun u ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  · exact integrableOn_exp_neg_sq_mul_dawsonG_sq_Iic x

/-- Exact derivative `h'(x) = 2 * x * h(x) + g(x) ^ 2`. -/
theorem hasDerivAt_dawsonH (x : ℝ) :
    HasDerivAt dawsonH (2 * x * dawsonH x + (dawsonG x) ^ 2) x := by
  let φ : ℝ → ℝ := fun u ↦ Real.exp (-u ^ 2) * (dawsonG u) ^ 2
  have hφ_cont : Continuous φ :=
    (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-u ^ 2)).mul (continuous_dawsonG.pow 2)
  let I : ℝ → ℝ := fun t ↦ ∫ u in Set.Iic t, φ u
  have hI_deriv : HasDerivAt I (φ x) x := by
    have hsplit : ∀ t : ℝ, I t = I x + ∫ u in x..t, φ u := fun t ↦ by
      dsimp [I]
      rcases le_total x t with hxt | htx
      · rw [intervalIntegral.integral_of_le hxt,
          ← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
            (integrableOn_exp_neg_sq_mul_dawsonG_sq_Iic x) hφ_cont.integrableOn_Ioc,
          Set.Iic_union_Ioc_eq_Iic hxt]
      · rw [intervalIntegral.integral_of_ge htx]
        have hunion : ∫ u in Set.Iic x, φ u =
            (∫ u in Set.Iic t, φ u) + ∫ u in Set.Ioc t x, φ u := by
          rw [← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
            (integrableOn_exp_neg_sq_mul_dawsonG_sq_Iic t) hφ_cont.integrableOn_Ioc,
            Set.Iic_union_Ioc_eq_Iic htx]
        linarith
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (hφ_cont.intervalIntegrable x x) (hφ_cont.stronglyMeasurableAtFilter _ _)
      hφ_cont.continuousAt
    have hadd : HasDerivAt (fun t : ℝ ↦ I x + ∫ u in x..t, φ u) (φ x) x :=
      hftc.const_add (I x)
    exact hadd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ hsplit t)
  have hexp_deriv : HasDerivAt (fun t : ℝ ↦ Real.exp (t ^ 2)) (Real.exp (x ^ 2) * (2 * x)) x :=
    ((hasDerivAt_pow 2 x).exp).congr_deriv (by simp)
  have hprod : HasDerivAt dawsonH
      (Real.exp (x ^ 2) * (2 * x) * I x + Real.exp (x ^ 2) * φ x) x :=
    (hexp_deriv.mul hI_deriv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by dsimp; exact dawsonH_def t)
  refine hprod.congr_deriv ?_
  have hexp1 : Real.exp (x ^ 2) * Real.exp (-x ^ 2) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    Real.exp (x ^ 2) * (2 * x) * I x + Real.exp (x ^ 2) * φ x
      = 2 * x * (Real.exp (x ^ 2) * I x) +
          (Real.exp (x ^ 2) * Real.exp (-x ^ 2)) * (dawsonG x) ^ 2 := by
          dsimp [φ]; ring
    _ = 2 * x * dawsonH x + (dawsonG x) ^ 2 := by
          rw [← dawsonH_def, hexp1, one_mul]

/-- `dawsonH` is differentiable everywhere on `ℝ`. -/
theorem differentiable_dawsonH : Differentiable ℝ dawsonH :=
  fun x ↦ (hasDerivAt_dawsonH x).differentiableAt

/-- `dawsonH` is continuous everywhere on `ℝ`. -/
theorem continuous_dawsonH : Continuous dawsonH :=
  differentiable_dawsonH.continuous

/-- `dawsonH` is strictly increasing on `ℝ`. -/
theorem strictMono_dawsonH : StrictMono dawsonH := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rw [(hasDerivAt_dawsonH x).deriv]
  rcases le_or_gt 0 x with hx | hx
  · have h1 : 0 ≤ 2 * x * dawsonH x := by have := (dawsonH_pos x).le; positivity
    have h2 : 0 < (dawsonG x) ^ 2 := sq_pos_of_pos (dawsonG_pos x)
    linarith
  · have hlt : dawsonG x < 1 / (-2 * x) := dawsonG_lt_inv_two_mul_neg hx
    have hmul : (-2 * x) * dawsonG x < 1 := (lt_div_iff₀' (by linarith : 0 < -2 * x)).mp hlt
    have hint0 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u ^ 2)) (Set.Iic x) :=
      integrableOn_exp_neg_sq_Iic x
    have hint_le : ∫ u in Set.Iic x, Real.exp (-u ^ 2) * (dawsonG u) ^ 2 ≤
        (∫ u in Set.Iic x, Real.exp (-u ^ 2)) * (dawsonG x) ^ 2 := by
      rw [← integral_mul_const]
      refine MeasureTheory.setIntegral_mono_on (integrableOn_exp_neg_sq_mul_dawsonG_sq_Iic x)
        (hint0.mul_const _) measurableSet_Iic fun u (hu : u ≤ x) ↦
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (dawsonG_pos u).le (strictMono_dawsonG.monotone hu) 2)
          (Real.exp_pos _).le
    have hcube : dawsonH x ≤ dawsonG x * (dawsonG x) ^ 2 := by
      calc dawsonH x
          = Real.exp (x ^ 2) * ∫ u in Set.Iic x, Real.exp (-u ^ 2) * (dawsonG u) ^ 2 :=
            dawsonH_def x
        _ ≤ Real.exp (x ^ 2) * ((∫ u in Set.Iic x, Real.exp (-u ^ 2)) * (dawsonG x) ^ 2) :=
            mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _).le
        _ = dawsonG x * (dawsonG x) ^ 2 := by rw [dawsonG_def]; ring
    have h1 : (-2 * x) * dawsonH x ≤ (-2 * x) * (dawsonG x * (dawsonG x) ^ 2) :=
      mul_le_mul_of_nonneg_left hcube (by linarith)
    have h2 : (-2 * x) * (dawsonG x * (dawsonG x) ^ 2) < (dawsonG x) ^ 2 := by
      rw [show (-2 * x) * (dawsonG x * (dawsonG x) ^ 2) =
        ((-2 * x) * dawsonG x) * (dawsonG x) ^ 2 by ring]
      exact (mul_lt_mul_of_pos_right hmul (sq_pos_of_pos (dawsonG_pos x))).trans_eq (one_mul _)
    linarith

/-- Upper bound `h(x) ≤ 1 / (8 * (-x) ^ 3)` on the negative half-line `x < 0`. -/
theorem dawsonH_le_of_neg {x : ℝ} (hx : x < 0) :
    dawsonH x ≤ 1 / (8 * (-x) ^ 3) := by
  have hx' : 0 < -x := neg_pos.mpr hx
  have hdom : IntegrableOn (fun u : ℝ ↦ Real.exp (-u ^ 2) / (4 * (-u) ^ 2)) (Set.Iic x) := by
    have hmeas : Measurable fun u : ℝ ↦ Real.exp (-u ^ 2) / (4 * (-u) ^ 2) := by fun_prop
    refine ((integrableOn_exp_neg_sq_Iic x).div_const (4 * (-x) ^ 2)).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with u (hu : u ≤ x)
    have hu' : -x ≤ -u := neg_le_neg hu
    rw [Real.norm_of_nonneg (by positivity)]
    have h4 : 4 * (-x) ^ 2 ≤ 4 * (-u) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) h4
  have hint_le : ∫ u in Set.Iic x, Real.exp (-u ^ 2) * (dawsonG u) ^ 2 ≤
      ∫ u in Set.Iic x, Real.exp (-u ^ 2) / (4 * (-u) ^ 2) := by
    refine MeasureTheory.setIntegral_mono_on
      (integrableOn_exp_neg_sq_mul_dawsonG_sq_Iic x) hdom measurableSet_Iic fun u (hu : u ≤ x) ↦ ?_
    have hu_neg : u < 0 := lt_of_le_of_lt hu hx
    have hg := (dawsonG_lt_inv_two_mul_neg hu_neg).le
    have hsq : (dawsonG u) ^ 2 ≤ 1 / (4 * (-u) ^ 2) := by
      calc
        (dawsonG u) ^ 2 ≤ (1 / (-2 * u)) ^ 2 := by nlinarith [dawsonG_pos u]
        _ = 1 / (4 * (-u) ^ 2) := by ring
    calc
      Real.exp (-u ^ 2) * (dawsonG u) ^ 2
        ≤ Real.exp (-u ^ 2) * (1 / (4 * (-u) ^ 2)) := by gcongr
      _ = Real.exp (-u ^ 2) / (4 * (-u) ^ 2) := by ring
  have hcomp : ∫ u in Set.Iic x, Real.exp (-u ^ 2) / (4 * (-u) ^ 2) =
      ∫ t in Set.Ioi (-x), Real.exp (-t ^ 2) / (4 * t ^ 2) := by
    have h := integral_comp_neg_Iic x (fun t : ℝ ↦ Real.exp (-t ^ 2) / (4 * t ^ 2))
    simpa [neg_sq] using h
  let F : ℝ → ℝ := fun t ↦ -(Real.exp (-t ^ 2) / (8 * (-x) ^ 3))
  have hF_deriv : ∀ t ∈ Set.Ici (-x),
      HasDerivAt F (t * Real.exp (-t ^ 2) / (4 * (-x) ^ 3)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2)) (Real.exp (-t ^ 2) * (-2 * t)) t :=
      ((hasDerivAt_pow 2 t).neg.exp).congr_deriv (by simp)
    refine (h1.div_const (8 * (-x) ^ 3)).neg.congr_deriv ?_
    ring
  have hint_F' : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-t ^ 2) / (4 * (-x) ^ 3))
      (Set.Ioi (-x)) := by
    have hlin : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-t ^ 2)) (Set.Ioi (-x)) := by
      have hmul : Integrable (fun t : ℝ ↦ t ^ (1 : ℝ) * Real.exp (-1 * t ^ 2)) :=
        integrable_rpow_mul_exp_neg_mul_sq one_pos (by norm_num : (-1 : ℝ) < 1)
      have heq : (fun t : ℝ ↦ t ^ (1 : ℝ) * Real.exp (-1 * t ^ 2)) =
          fun t : ℝ ↦ t * Real.exp (-t ^ 2) := by
        ext t; simp
      rw [heq] at hmul
      exact hmul.integrableOn
    exact hlin.div_const (4 * (-x) ^ 3)
  have hF_top : Tendsto F atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ -t ^ 2) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num))
    simpa [F] using ((Real.tendsto_exp_atBot.comp h0).div_const (8 * (-x) ^ 3)).neg
  have hIoi_lin : ∫ t in Set.Ioi (-x), t * Real.exp (-t ^ 2) / (4 * (-x) ^ 3) =
      Real.exp (-x ^ 2) / (8 * (-x) ^ 3) := by
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hint_F' hF_top]
    dsimp [F]; rw [neg_sq]; ring
  have hint_Ioi_dom : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2) / (4 * t ^ 2))
      (Set.Ioi (-x)) := by
    have hmeas : Measurable fun t : ℝ ↦ Real.exp (-t ^ 2) / (4 * t ^ 2) := by fun_prop
    refine (((integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn).div_const
      (4 * (-x) ^ 2)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : -x < t)
    rw [Real.norm_of_nonneg (by positivity)]
    have ht' : 0 < t := lt_trans hx' ht
    have h4 : 4 * (-x) ^ 2 ≤ 4 * t ^ 2 := by nlinarith
    simpa using div_le_div_of_nonneg_left (Real.exp_pos (-t ^ 2)).le (by positivity) h4
  have hbound_Ioi : ∫ t in Set.Ioi (-x), Real.exp (-t ^ 2) / (4 * t ^ 2) ≤
      Real.exp (-x ^ 2) / (8 * (-x) ^ 3) := by
    rw [← hIoi_lin]
    refine MeasureTheory.setIntegral_mono_on hint_Ioi_dom hint_F' measurableSet_Ioi
      fun t (ht : -x < t) ↦ ?_
    have ht' : 0 < t := lt_trans hx' ht
    have hcube : (-x) ^ 3 ≤ t * t ^ 2 := by
      have h1 : (-x) ^ 2 ≤ t ^ 2 := by nlinarith
      nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hexp_pos : 0 ≤ Real.exp (-t ^ 2) := (Real.exp_pos _).le
    calc
      Real.exp (-t ^ 2) * (4 * (-x) ^ 3)
        = 4 * (-x) ^ 3 * Real.exp (-t ^ 2) := by ring
      _ ≤ 4 * (t * t ^ 2) * Real.exp (-t ^ 2) := by gcongr
      _ = t * Real.exp (-t ^ 2) * (4 * t ^ 2) := by ring
  rw [dawsonH_def]
  have hexp1 : Real.exp (x ^ 2) * Real.exp (-x ^ 2) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    Real.exp (x ^ 2) * ∫ u in Set.Iic x, Real.exp (-u ^ 2) * (dawsonG u) ^ 2
      ≤ Real.exp (x ^ 2) * (Real.exp (-x ^ 2) / (8 * (-x) ^ 3)) := by
          gcongr
          linarith [hint_le, hcomp, hbound_Ioi]
    _ = (Real.exp (x ^ 2) * Real.exp (-x ^ 2)) / (8 * (-x) ^ 3) := by ring
    _ = 1 / (8 * (-x) ^ 3) := by rw [hexp1, one_div]

private def dawsonHParam (a : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.pi / 4 * Real.exp (t ^ 2) * (TauCeti.Real.erfc (a * t)) ^ 2

private theorem dawsonHParam_one : dawsonHParam 1 = dawsonH 0 := by
  rw [dawsonH_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.exp_zero, one_mul]
  have hcomp : ∫ u in Set.Iic (0 : ℝ), Real.exp (-u ^ 2) * (dawsonG u) ^ 2 =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) * (dawsonG (-t)) ^ 2 := by
    have h := integral_comp_neg_Iic (0 : ℝ) (fun t : ℝ ↦ Real.exp (-t ^ 2) * (dawsonG (-t)) ^ 2)
    simpa [neg_neg, neg_sq] using h
  rw [hcomp]
  dsimp [dawsonHParam]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [one_mul, dawsonG_eq_erfc, neg_neg, neg_sq]
  have hsq : (Real.sqrt Real.pi / 2) ^ 2 = Real.pi / 4 := by
    rw [div_pow, Real.sq_sqrt Real.pi_pos.le]; norm_num
  have hexp1 : Real.exp (-t ^ 2) * (Real.exp (t ^ 2)) ^ 2 = Real.exp (t ^ 2) := by
    calc
      Real.exp (-t ^ 2) * (Real.exp (t ^ 2)) ^ 2
        = (Real.exp (-t ^ 2) * Real.exp (t ^ 2)) * Real.exp (t ^ 2) := by ring
      _ = Real.exp (t ^ 2) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  calc
    Real.pi / 4 * Real.exp (t ^ 2) * (TauCeti.Real.erfc t) ^ 2
      = (Real.sqrt Real.pi / 2) ^ 2 * (Real.exp (-t ^ 2) * (Real.exp (t ^ 2)) ^ 2) *
          (TauCeti.Real.erfc t) ^ 2 := by rw [hsq, hexp1]
    _ = Real.exp (-t ^ 2) *
          (Real.sqrt Real.pi / 2 * Real.exp (t ^ 2) * TauCeti.Real.erfc t) ^ 2 := by ring

private theorem dawsonHParam_integrand_bound {a t : ℝ} (ha : 1 ≤ a) (ht : 0 ≤ t) :
    ‖Real.pi / 4 * Real.exp (t ^ 2) * (TauCeti.Real.erfc (a * t)) ^ 2‖ ≤
      Real.pi / 4 * Real.exp (-(2 * a ^ 2 - 1) * t ^ 2) := by
  rw [Real.norm_of_nonneg (by positivity)]
  have herfc : TauCeti.Real.erfc (a * t) ≤ Real.exp (-(a * t) ^ 2) :=
    erfc_le_exp_neg_sq (mul_nonneg (by linarith) ht)
  have herfc_pos : 0 ≤ TauCeti.Real.erfc (a * t) := (TauCeti.Real.erfc_pos _).le
  have hsq : (TauCeti.Real.erfc (a * t)) ^ 2 ≤ Real.exp (-2 * a ^ 2 * t ^ 2) := by
    calc
      (TauCeti.Real.erfc (a * t)) ^ 2 ≤ (Real.exp (-(a * t) ^ 2)) ^ 2 :=
          pow_le_pow_left₀ herfc_pos herfc 2
      _ = Real.exp (-2 * a ^ 2 * t ^ 2) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hpi : 0 ≤ Real.pi / 4 := by positivity
  calc
    Real.pi / 4 * Real.exp (t ^ 2) * (TauCeti.Real.erfc (a * t)) ^ 2
      ≤ Real.pi / 4 * Real.exp (t ^ 2) * Real.exp (-2 * a ^ 2 * t ^ 2) := by gcongr
    _ = Real.pi / 4 * (Real.exp (t ^ 2) * Real.exp (-2 * a ^ 2 * t ^ 2)) := by ring
    _ = Real.pi / 4 * Real.exp (-(2 * a ^ 2 - 1) * t ^ 2) := by
          rw [← Real.exp_add]; congr 2; ring

private theorem tendsto_dawsonHParam_atTop :
    Tendsto dawsonHParam atTop (𝓝 0) := by
  have hev : ∀ᶠ a : ℝ in atTop,
      ‖dawsonHParam a‖ ≤ Real.pi / 4 * (Real.sqrt (Real.pi / (2 * a ^ 2 - 1)) / 2) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha
    have hb : 0 < 2 * a ^ 2 - 1 := by nlinarith
    have hint_dom : IntegrableOn (fun t : ℝ ↦ Real.pi / 4 * Real.exp (-(2 * a ^ 2 - 1) * t ^ 2))
        (Set.Ioi 0) :=
      ((integrable_exp_neg_mul_sq hb).const_mul (Real.pi / 4)).integrableOn
    calc
      ‖dawsonHParam a‖ ≤ ∫ t in Set.Ioi (0 : ℝ),
          Real.pi / 4 * Real.exp (-(2 * a ^ 2 - 1) * t ^ 2) := by
          refine norm_integral_le_of_norm_le hint_dom ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact dawsonHParam_integrand_bound ha ht.le
      _ = Real.pi / 4 * (Real.sqrt (Real.pi / (2 * a ^ 2 - 1)) / 2) := by
          rw [MeasureTheory.integral_const_mul, integral_gaussian_Ioi]
  refine squeeze_zero_norm' hev ?_
  have h1 : Tendsto (fun a : ℝ ↦ 2 * a ^ 2 - 1) atTop atTop := by
    refine tendsto_atTop_add_const_right atTop (-1) ?_
    exact Tendsto.const_mul_atTop zero_lt_two (tendsto_pow_atTop (by norm_num))
  have h2 : Tendsto (fun a : ℝ ↦ Real.pi / (2 * a ^ 2 - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h1
  have h3 : Tendsto (fun a : ℝ ↦ Real.sqrt (Real.pi / (2 * a ^ 2 - 1))) atTop (𝓝 0) := by
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp h2
    simpa [Function.comp_def] using hcomp
  simpa using (h3.div_const 2).const_mul (Real.pi / 4)

private theorem continuousOn_dawsonHParam :
    ContinuousOn dawsonHParam (Set.Ici 1) := by
  intro a₀ ha₀
  have hint_dom : IntegrableOn (fun t : ℝ ↦ Real.pi / 4 * Real.exp (-t ^ 2)) (Set.Ioi 0) := by
    simpa using ((integrable_exp_neg_mul_sq (b := 1) one_pos).const_mul (Real.pi / 4)).integrableOn
  refine continuousWithinAt_of_dominated
    (bound := fun t : ℝ ↦ Real.pi / 4 * Real.exp (-t ^ 2)) ?_ ?_ hint_dom ?_
  · filter_upwards [self_mem_nhdsWithin] with a _
    have hca : Continuous fun t : ℝ ↦ TauCeti.Real.erfc (a * t) :=
      TauCeti.Real.continuous_erfc.comp (by fun_prop)
    exact (by fun_prop : Continuous fun t : ℝ ↦
      Real.pi / 4 * Real.exp (t ^ 2) * (TauCeti.Real.erfc (a * t)) ^ 2).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with a (ha : 1 ≤ a)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    calc
      ‖Real.pi / 4 * Real.exp (t ^ 2) * (TauCeti.Real.erfc (a * t)) ^ 2‖
        ≤ Real.pi / 4 * Real.exp (-(2 * a ^ 2 - 1) * t ^ 2) :=
          dawsonHParam_integrand_bound ha ht.le
      _ ≤ Real.pi / 4 * Real.exp (-t ^ 2) := by
          gcongr
          have ha2 : 1 ≤ 2 * a ^ 2 - 1 := by nlinarith
          nlinarith [sq_nonneg t]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have hct : Continuous fun a : ℝ ↦ TauCeti.Real.erfc (a * t) :=
      TauCeti.Real.continuous_erfc.comp (by fun_prop)
    exact (by fun_prop : Continuous fun a : ℝ ↦
      Real.pi / 4 * Real.exp (t ^ 2) * (TauCeti.Real.erfc (a * t)) ^ 2).continuousWithinAt

private theorem hasDerivAt_dawsonHParam {a : ℝ} (ha : 1 < a) :
    HasDerivAt dawsonHParam
      (Real.sqrt Real.pi / (2 * (a ^ 2 - 1)) * (a / Real.sqrt (2 * a ^ 2 - 1) - 1)) a := by
  let f : ℝ → ℝ → ℝ := fun x t ↦
    Real.pi / 4 * Real.exp (t ^ 2) * (TauCeti.Real.erfc (x * t)) ^ 2
  let f' : ℝ → ℝ → ℝ := fun x t ↦
    -(Real.sqrt Real.pi) * t * Real.exp (-(x ^ 2 - 1) * t ^ 2) * TauCeti.Real.erfc (x * t)
  let c : ℝ := (a + 1) / 2
  have hc : 1 < c := by dsimp [c]; linarith
  have hca : c < a := by dsimp [c]; linarith
  let bound : ℝ → ℝ := fun t ↦ 2 * Real.sqrt Real.pi * t * Real.exp (-(c ^ 2 - 1) * t ^ 2)
  have hbound_int : IntegrableOn bound (Set.Ioi 0) := by
    have hb : 0 < c ^ 2 - 1 := by nlinarith
    have hmul : Integrable (fun t : ℝ ↦ t ^ (1 : ℝ) * Real.exp (-(c ^ 2 - 1) * t ^ 2)) :=
      integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 1)
    have heq : (fun t : ℝ ↦
        2 * Real.sqrt Real.pi * (t ^ (1 : ℝ) * Real.exp (-(c ^ 2 - 1) * t ^ 2))) = bound := by
      ext t; dsimp [bound]; simp; ring
    rw [← heq]
    exact (hmul.const_mul (2 * Real.sqrt Real.pi)).integrableOn
  have hderiv_param : HasDerivAt dawsonHParam (∫ t in Set.Ioi (0 : ℝ), f' a t) a := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds a (sub_pos.mpr hca))
      ?_ ?_ ?_ ?_ hbound_int ?_).2
    · filter_upwards [Metric.ball_mem_nhds a (sub_pos.mpr hca)] with x _
      have hcx : Continuous fun t : ℝ ↦ TauCeti.Real.erfc (x * t) :=
        TauCeti.Real.continuous_erfc.comp (by fun_prop)
      exact (by fun_prop : Continuous fun t : ℝ ↦
        Real.pi / 4 * Real.exp (t ^ 2) * (TauCeti.Real.erfc (x * t)) ^ 2).aestronglyMeasurable
    · have ha1 : 1 ≤ a := ha.le
      have hb : 0 < 2 * a ^ 2 - 1 := by nlinarith
      have hint_dom : IntegrableOn
          (fun t : ℝ ↦ Real.pi / 4 * Real.exp (-(2 * a ^ 2 - 1) * t ^ 2)) (Set.Ioi 0) :=
        ((integrable_exp_neg_mul_sq hb).const_mul (Real.pi / 4)).integrableOn
      refine hint_dom.mono' ?_ ?_
      · have hca' : Continuous fun t : ℝ ↦ TauCeti.Real.erfc (a * t) :=
          TauCeti.Real.continuous_erfc.comp (by fun_prop)
        exact (by fun_prop : Continuous fun t : ℝ ↦
          Real.pi / 4 * Real.exp (t ^ 2) * (TauCeti.Real.erfc (a * t)) ^ 2).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact dawsonHParam_integrand_bound ha1 ht.le
    · have hca' : Continuous fun t : ℝ ↦ TauCeti.Real.erfc (a * t) :=
        TauCeti.Real.continuous_erfc.comp (by fun_prop)
      exact (by fun_prop : Continuous fun t : ℝ ↦ f' a t).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      intro x hx
      have hcx : c ≤ x := by
        rw [Metric.mem_ball, Real.dist_eq] at hx
        linarith [abs_lt.mp hx]
      have herfc_pos : 0 ≤ TauCeti.Real.erfc (x * t) := (TauCeti.Real.erfc_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonpos (by
        dsimp [f']
        have : 0 ≤ Real.sqrt Real.pi * t * Real.exp (-(x ^ 2 - 1) * t ^ 2) *
            TauCeti.Real.erfc (x * t) := by positivity
        linarith)]
      dsimp [f', bound]
      have herfc_le : TauCeti.Real.erfc (x * t) ≤ 2 := (TauCeti.Real.erfc_lt_two _).le
      have hexp_le : Real.exp (-(x ^ 2 - 1) * t ^ 2) ≤ Real.exp (-(c ^ 2 - 1) * t ^ 2) := by
        gcongr
      have h1 : Real.sqrt Real.pi * t * Real.exp (-(x ^ 2 - 1) * t ^ 2) *
          TauCeti.Real.erfc (x * t) ≤
          2 * Real.sqrt Real.pi * t * Real.exp (-(c ^ 2 - 1) * t ^ 2) := by
        calc
          Real.sqrt Real.pi * t * Real.exp (-(x ^ 2 - 1) * t ^ 2) * TauCeti.Real.erfc (x * t)
            ≤ Real.sqrt Real.pi * t * Real.exp (-(c ^ 2 - 1) * t ^ 2) * 2 := by gcongr
          _ = 2 * Real.sqrt Real.pi * t * Real.exp (-(c ^ 2 - 1) * t ^ 2) := by ring
      linarith
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      intro x _
      have h1 : HasDerivAt (fun s : ℝ ↦ TauCeti.Real.erfc (s * t))
          (-(2 / Real.sqrt Real.pi * Real.exp (-(x * t) ^ 2)) * t) x :=
        (TauCeti.Real.hasDerivAt_erfc (x * t)).comp x (hasDerivAt_mul_const t)
      have h2 := (h1.pow 2).const_mul (Real.pi / 4 * Real.exp (t ^ 2))
      refine h2.congr_deriv ?_
      dsimp [f']
      have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hpi_sq : Real.pi / Real.sqrt Real.pi = Real.sqrt Real.pi := by
        rw [div_eq_iff hpi, Real.mul_self_sqrt Real.pi_pos.le]
      have hexp : Real.exp (t ^ 2) * Real.exp (-(x * t) ^ 2) =
          Real.exp (-(x ^ 2 - 1) * t ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        Real.pi / 4 * Real.exp (t ^ 2) *
            (2 * TauCeti.Real.erfc (x * t) ^ 1 *
              (-(2 / Real.sqrt Real.pi * Real.exp (-(x * t) ^ 2)) * t))
          = -(Real.pi / Real.sqrt Real.pi) * t *
              (Real.exp (t ^ 2) * Real.exp (-(x * t) ^ 2)) * TauCeti.Real.erfc (x * t) := by
              ring
        _ = -(Real.sqrt Real.pi) * t * Real.exp (-(x ^ 2 - 1) * t ^ 2) *
              TauCeti.Real.erfc (x * t) := by
              rw [hpi_sq, hexp]
  have ha2 : 0 < a ^ 2 - 1 := by nlinarith
  have h2a2 : 0 < 2 * a ^ 2 - 1 := by nlinarith
  let U : ℝ → ℝ := fun t ↦
    Real.sqrt Real.pi / (2 * (a ^ 2 - 1)) * Real.exp (-(a ^ 2 - 1) * t ^ 2) *
      TauCeti.Real.erfc (a * t)
  let U' : ℝ → ℝ := fun t ↦
    f' a t - a / (a ^ 2 - 1) * Real.exp (-(2 * a ^ 2 - 1) * t ^ 2)
  have hU_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt U (U' t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.sqrt Real.pi / (2 * (a ^ 2 - 1)) *
        Real.exp (-(a ^ 2 - 1) * s ^ 2))
        (Real.sqrt Real.pi / (2 * (a ^ 2 - 1)) *
          (Real.exp (-(a ^ 2 - 1) * t ^ 2) * (-(a ^ 2 - 1) * (2 * t)))) t :=
      (((hasDerivAt_pow 2 t).const_mul (-(a ^ 2 - 1))).exp.const_mul _).congr_deriv (by simp)
    have h2 : HasDerivAt (fun s : ℝ ↦ TauCeti.Real.erfc (a * s))
        (-(2 / Real.sqrt Real.pi * Real.exp (-(a * t) ^ 2)) * a) t :=
      (TauCeti.Real.hasDerivAt_erfc (a * t)).comp t (hasDerivAt_const_mul a)
    refine (h1.mul h2).congr_deriv ?_
    dsimp [U', f']
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hexp : Real.exp (-(a ^ 2 - 1) * t ^ 2) * Real.exp (-(a * t) ^ 2) =
        Real.exp (-(2 * a ^ 2 - 1) * t ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpart1 : Real.sqrt Real.pi / (2 * (a ^ 2 - 1)) *
        (Real.exp (-(a ^ 2 - 1) * t ^ 2) * (-(a ^ 2 - 1) * (2 * t))) *
        TauCeti.Real.erfc (a * t) =
        -(Real.sqrt Real.pi) * t * Real.exp (-(a ^ 2 - 1) * t ^ 2) *
          TauCeti.Real.erfc (a * t) := by
      have h1' : (2 * (a ^ 2 - 1)) ≠ 0 := by positivity
      field_simp [h1']
    have hpart2 : Real.sqrt Real.pi / (2 * (a ^ 2 - 1)) * Real.exp (-(a ^ 2 - 1) * t ^ 2) *
        (-(2 / Real.sqrt Real.pi * Real.exp (-(a * t) ^ 2)) * a) =
        -(a / (a ^ 2 - 1) * Real.exp (-(2 * a ^ 2 - 1) * t ^ 2)) := by
      have hdiv2 : Real.sqrt Real.pi / (2 * (a ^ 2 - 1)) * (2 / Real.sqrt Real.pi) =
          1 / (a ^ 2 - 1) := by
        field_simp [hpi, ha2.ne']
      calc
        Real.sqrt Real.pi / (2 * (a ^ 2 - 1)) * Real.exp (-(a ^ 2 - 1) * t ^ 2) *
            (-(2 / Real.sqrt Real.pi * Real.exp (-(a * t) ^ 2)) * a)
          = -((Real.sqrt Real.pi / (2 * (a ^ 2 - 1)) * (2 / Real.sqrt Real.pi)) * a *
              (Real.exp (-(a ^ 2 - 1) * t ^ 2) * Real.exp (-(a * t) ^ 2))) := by ring
        _ = -(a / (a ^ 2 - 1) * Real.exp (-(2 * a ^ 2 - 1) * t ^ 2)) := by
              rw [hdiv2, hexp]; ring
    linarith
  have hf'_int : IntegrableOn (fun t : ℝ ↦ f' a t) (Set.Ioi 0) := by
    have hlin : Integrable (fun t : ℝ ↦ t ^ (1 : ℝ) * Real.exp (-(a ^ 2 - 1) * t ^ 2)) :=
      integrable_rpow_mul_exp_neg_mul_sq ha2 (by norm_num : (-1 : ℝ) < 1)
    refine ((hlin.const_mul (2 * Real.sqrt Real.pi)).integrableOn).mono' ?_ ?_
    · have hca' : Continuous fun t : ℝ ↦ TauCeti.Real.erfc (a * t) :=
        TauCeti.Real.continuous_erfc.comp (by fun_prop)
      exact (by fun_prop : Continuous fun t : ℝ ↦ f' a t).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [Real.norm_eq_abs, abs_of_nonpos (by
        have herfc_pos : 0 ≤ TauCeti.Real.erfc (a * t) := (TauCeti.Real.erfc_pos _).le
        have hpi_pos : 0 ≤ Real.sqrt Real.pi := Real.sqrt_nonneg _
        dsimp [f']
        have : 0 ≤ Real.sqrt Real.pi * t * Real.exp (-(a ^ 2 - 1) * t ^ 2) *
            TauCeti.Real.erfc (a * t) := by positivity
        linarith)]
      dsimp [f']
      have herfc_le : TauCeti.Real.erfc (a * t) ≤ 2 := (TauCeti.Real.erfc_lt_two _).le
      have h1 : Real.sqrt Real.pi * t * Real.exp (-(a ^ 2 - 1) * t ^ 2) *
          TauCeti.Real.erfc (a * t) ≤
          2 * Real.sqrt Real.pi * (t ^ (1 : ℝ) * Real.exp (-(a ^ 2 - 1) * t ^ 2)) := by
        simp only [Real.rpow_one]
        calc
          Real.sqrt Real.pi * t * Real.exp (-(a ^ 2 - 1) * t ^ 2) * TauCeti.Real.erfc (a * t)
            ≤ Real.sqrt Real.pi * t * Real.exp (-(a ^ 2 - 1) * t ^ 2) * 2 := by gcongr
          _ = 2 * Real.sqrt Real.pi * (t * Real.exp (-(a ^ 2 - 1) * t ^ 2)) := by ring
      linarith
  have hg2_int : IntegrableOn (fun t : ℝ ↦ a / (a ^ 2 - 1) * Real.exp (-(2 * a ^ 2 - 1) * t ^ 2))
      (Set.Ioi 0) :=
    ((integrable_exp_neg_mul_sq h2a2).const_mul (a / (a ^ 2 - 1))).integrableOn
  have hU'_int : IntegrableOn U' (Set.Ioi 0) := hf'_int.sub hg2_int
  have hU_top : Tendsto U atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ -(a ^ 2 - 1) * t ^ 2) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha2) (tendsto_pow_atTop (by norm_num))
    have hU_bound : ∀ᶠ t : ℝ in atTop,
        ‖U t‖ ≤ Real.sqrt Real.pi / (a ^ 2 - 1) * Real.exp (-(a ^ 2 - 1) * t ^ 2) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
      rw [Real.norm_of_nonneg (by
        dsimp [U]
        have := TauCeti.Real.erfc_pos (a * t)
        positivity)]
      dsimp [U]
      have herfc_le : TauCeti.Real.erfc (a * t) ≤ 2 := (TauCeti.Real.erfc_lt_two _).le
      have hdiv2 : Real.sqrt Real.pi / (2 * (a ^ 2 - 1)) * 2 =
          Real.sqrt Real.pi / (a ^ 2 - 1) := by
        field_simp [ha2.ne']
      calc
        Real.sqrt Real.pi / (2 * (a ^ 2 - 1)) * Real.exp (-(a ^ 2 - 1) * t ^ 2) *
            TauCeti.Real.erfc (a * t)
          ≤ Real.sqrt Real.pi / (2 * (a ^ 2 - 1)) * Real.exp (-(a ^ 2 - 1) * t ^ 2) * 2 := by
              gcongr
        _ = (Real.sqrt Real.pi / (2 * (a ^ 2 - 1)) * 2) * Real.exp (-(a ^ 2 - 1) * t ^ 2) := by
              ring
        _ = Real.sqrt Real.pi / (a ^ 2 - 1) * Real.exp (-(a ^ 2 - 1) * t ^ 2) := by
              rw [hdiv2]
    refine squeeze_zero_norm' hU_bound ?_
    simpa using (Real.tendsto_exp_atBot.comp h0).const_mul (Real.sqrt Real.pi / (a ^ 2 - 1))
  have hftc_U := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hU_deriv hU'_int hU_top
  rw [MeasureTheory.integral_sub hf'_int hg2_int, MeasureTheory.integral_const_mul,
    integral_gaussian_Ioi] at hftc_U
  have hU0 : U 0 = Real.sqrt Real.pi / (2 * (a ^ 2 - 1)) := by
    simp [U, TauCeti.Real.erfc_zero]
  rw [hU0] at hftc_U
  refine hderiv_param.congr_deriv ?_
  have hsqrt_div : Real.sqrt (Real.pi / (2 * a ^ 2 - 1)) =
      Real.sqrt Real.pi / Real.sqrt (2 * a ^ 2 - 1) :=
    Real.sqrt_div Real.pi_pos.le _
  rw [hsqrt_div] at hftc_U
  have hterm : a / (a ^ 2 - 1) * (Real.sqrt Real.pi / Real.sqrt (2 * a ^ 2 - 1) / 2) =
      Real.sqrt Real.pi / (2 * (a ^ 2 - 1)) * (a / Real.sqrt (2 * a ^ 2 - 1)) := by
    field_simp [ha2.ne', h2a2.ne']
  linarith

/-- Value of `dawsonH` at the origin: `h(0) = (√π / 4) * log 2`. -/
@[simp]
theorem dawsonH_zero : dawsonH 0 = Real.sqrt Real.pi / 4 * Real.log 2 := by
  let F : ℝ → ℝ := fun a ↦
    -(Real.sqrt Real.pi / 2) * Real.log ((Real.sqrt (2 * a ^ 2 - 1) + 1) / (a + 1))
  have harg_pos : ∀ a ∈ Set.Ici (1 : ℝ), 0 < (Real.sqrt (2 * a ^ 2 - 1) + 1) / (a + 1) := by
    intro a (ha : 1 ≤ a)
    have h1 : 0 ≤ Real.sqrt (2 * a ^ 2 - 1) := Real.sqrt_nonneg _
    have h2 : 0 < a + 1 := by linarith
    positivity
  have hF_cont : ContinuousOn F (Set.Ici 1) := by
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.log ?_ fun a ha ↦ (harg_pos a ha).ne')
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun a (ha : 1 ≤ a) ↦ by linarith
  have hF_deriv : ∀ a ∈ Set.Ioi (1 : ℝ),
      HasDerivAt F
        (Real.sqrt Real.pi / (2 * (a ^ 2 - 1)) * (a / Real.sqrt (2 * a ^ 2 - 1) - 1)) a := by
    intro a (ha : 1 < a)
    have h2a2 : 0 < 2 * a ^ 2 - 1 := by nlinarith
    have ha2 : a ^ 2 - 1 ≠ 0 := by nlinarith
    have ha1 : a + 1 ≠ 0 := by linarith
    have hs : 0 < Real.sqrt (2 * a ^ 2 - 1) := Real.sqrt_pos.mpr h2a2
    have hnum : HasDerivAt (fun x : ℝ ↦ Real.sqrt (2 * x ^ 2 - 1) + 1)
        ((4 * a) / (2 * Real.sqrt (2 * a ^ 2 - 1))) a := by
      have hinner : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2 - 1) (4 * a) a :=
        (((hasDerivAt_pow 2 a).const_mul 2).sub_const 1).congr_deriv (by simp; ring)
      exact (hinner.sqrt h2a2.ne').add_const 1
    have hden : HasDerivAt (fun x : ℝ ↦ x + 1) 1 a := (hasDerivAt_id a).add_const 1
    have hq := hnum.div hden ha1
    have hlog := (hq.log (harg_pos a ha.le).ne').const_mul (-(Real.sqrt Real.pi / 2))
    refine hlog.congr_deriv ?_
    have hbeta : ((fun x : ℝ ↦ Real.sqrt (2 * x ^ 2 - 1) + 1) / fun x : ℝ ↦ x + 1) a =
        (Real.sqrt (2 * a ^ 2 - 1) + 1) / (a + 1) := rfl
    rw [hbeta]
    have hsq : Real.sqrt (2 * a ^ 2 - 1) ^ 2 = 2 * a ^ 2 - 1 := Real.sq_sqrt h2a2.le
    have hsum_ne : Real.sqrt (2 * a ^ 2 - 1) + 1 ≠ 0 := by positivity
    field_simp [hs.ne', ha2, ha1, hsum_ne]
    ring_nf
    have hsq' : Real.sqrt (-1 + a ^ 2 * 2) ^ 2 = -1 + a ^ 2 * 2 := by
      have : -1 + a ^ 2 * 2 = 2 * a ^ 2 - 1 := by ring
      rw [this]; exact hsq
    nlinarith [hsq']
  have hdiff_const : ∀ a ∈ Set.Ici (1 : ℝ),
      dawsonHParam a - F a = dawsonHParam 1 - F 1 := by
    intro a ha
    exact isConst_of_hasDerivAt_eq_zero_Ici (continuousOn_dawsonHParam.sub hF_cont)
      (fun t ht ↦ by
        rw [← sub_self (Real.sqrt Real.pi / (2 * (t ^ 2 - 1)) *
          (t / Real.sqrt (2 * t ^ 2 - 1) - 1))]
        exact (hasDerivAt_dawsonHParam ht).sub (hF_deriv t ht)) ha
  have hF1 : F 1 = 0 := by
    dsimp [F]
    have : (Real.sqrt (2 * (1 : ℝ) ^ 2 - 1) + 1) / ((1 : ℝ) + 1) = 1 := by norm_num
    rw [this, Real.log_one, mul_zero]
  have hF_top : Tendsto F atTop (𝓝 (-(Real.sqrt Real.pi / 4 * Real.log 2))) := by
    have hquot : Tendsto (fun a : ℝ ↦ (Real.sqrt (2 * a ^ 2 - 1) + 1) / (a + 1))
        atTop (𝓝 (Real.sqrt 2)) := by
      have heq : ∀ᶠ a : ℝ in atTop,
          (Real.sqrt (2 - 1 / a ^ 2) + 1 / a) / (1 + 1 / a) =
            (Real.sqrt (2 * a ^ 2 - 1) + 1) / (a + 1) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
        have hsqrt : Real.sqrt (2 * a ^ 2 - 1) = a * Real.sqrt (2 - 1 / a ^ 2) := by
          have : 2 * a ^ 2 - 1 = a ^ 2 * (2 - 1 / a ^ 2) := by field_simp [ha.ne']
          rw [this, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
        rw [hsqrt]
        field_simp [ha.ne']
      refine Tendsto.congr' heq ?_
      have hinv1 : Tendsto (fun a : ℝ ↦ (1 : ℝ) / a) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hinv2 : Tendsto (fun a : ℝ ↦ (1 : ℝ) / a ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
      have hnum : Tendsto (fun a : ℝ ↦ Real.sqrt (2 - 1 / a ^ 2) + 1 / a)
          atTop (𝓝 (Real.sqrt 2)) := by
        have hsub : Tendsto (fun a : ℝ ↦ 2 - 1 / a ^ 2) atTop (𝓝 2) := by
          simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub hinv2
        have hs : Tendsto (fun a : ℝ ↦ Real.sqrt (2 - 1 / a ^ 2)) atTop (𝓝 (Real.sqrt 2)) := by
          have hcomp := (Real.continuous_sqrt.tendsto 2).comp hsub
          simpa [Function.comp_def] using hcomp
        simpa using hs.add hinv1
      have hden : Tendsto (fun a : ℝ ↦ (1 : ℝ) + 1 / a) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv1
      simpa [div_one, Pi.div_def] using hnum.div hden one_ne_zero
    have hlog := (Real.continuousAt_log (Real.sqrt_pos.mpr zero_lt_two).ne').tendsto.comp hquot
    have hmul : Tendsto F atTop (𝓝 (-(Real.sqrt Real.pi / 2) * Real.log (Real.sqrt 2))) := by
      simpa [F, Function.comp_def] using hlog.const_mul (-(Real.sqrt Real.pi / 2))
    have hlog2 : Real.log (Real.sqrt 2) = Real.log 2 / 2 := Real.log_sqrt zero_le_two
    have heq_lim : -(Real.sqrt Real.pi / 2) * Real.log (Real.sqrt 2) =
        -(Real.sqrt Real.pi / 4 * Real.log 2) := by
      rw [hlog2]; ring
    rwa [heq_lim] at hmul
  have hlim : Tendsto (fun a : ℝ ↦ dawsonHParam a - F a)
      atTop (𝓝 (Real.sqrt Real.pi / 4 * Real.log 2)) := by
    simpa using tendsto_dawsonHParam_atTop.sub hF_top
  have hev_eq : (fun a : ℝ ↦ dawsonHParam a - F a) =ᶠ[atTop]
      fun _ ↦ dawsonHParam 1 - F 1 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha
    exact hdiff_const a ha
  have huniq := tendsto_nhds_unique (hlim.congr' hev_eq) tendsto_const_nhds
  have h1 := dawsonHParam_one
  rw [h1, hF1, sub_zero] at huniq
  exact huniq.symm

/-- Reflection identity
`h(x) = √π * exp (x ^ 2) * (1 / 2 * log 2 + G(x) + G(-x)) - h(-x)`. -/
theorem dawsonH_pos_eq (x : ℝ) :
    dawsonH x =
      Real.sqrt Real.pi * Real.exp (x ^ 2) *
        (1 / 2 * Real.log 2 + dawsonIntG x + dawsonIntG (-x)) - dawsonH (-x) := by
  let Φ : ℝ → ℝ := fun t ↦
    Real.exp (-t ^ 2) * (dawsonH t + dawsonH (-t)) -
      Real.sqrt Real.pi * (1 / 2 * Real.log 2 + dawsonIntG t + dawsonIntG (-t))
  have hderiv : ∀ t : ℝ, HasDerivAt Φ 0 t := fun t ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2)) (Real.exp (-t ^ 2) * (-2 * t)) t :=
      ((hasDerivAt_pow 2 t).neg.exp).congr_deriv (by simp)
    have hh1 := hasDerivAt_dawsonH t
    have hh2 : HasDerivAt (fun s : ℝ ↦ dawsonH (-s))
        ((2 * (-t) * dawsonH (-t) + (dawsonG (-t)) ^ 2) * (-1)) t :=
      (hasDerivAt_dawsonH (-t)).comp t (hasDerivAt_neg t)
    have hG1 := hasDerivAt_dawsonIntG t
    have hG2 : HasDerivAt (fun s : ℝ ↦ dawsonIntG (-s)) (dawsonG (-t) * (-1)) t :=
      (hasDerivAt_dawsonIntG (-t)).comp t (hasDerivAt_neg t)
    have hΦ : HasDerivAt Φ
        (Real.exp (-t ^ 2) * (-2 * t) * (dawsonH t + dawsonH (-t)) +
          Real.exp (-t ^ 2) *
            (2 * t * dawsonH t + (dawsonG t) ^ 2 +
              (2 * -t * dawsonH (-t) + (dawsonG (-t)) ^ 2) * -1) -
          Real.sqrt Real.pi * (0 + dawsonG t + dawsonG (-t) * -1)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦
          Real.sqrt Real.pi * (1 / 2 * Real.log 2 + dawsonIntG s + dawsonIntG (-s)))
          (Real.sqrt Real.pi * (0 + dawsonG t + dawsonG (-t) * -1)) t := by
        have hsum : HasDerivAt (fun s : ℝ ↦ 1 / 2 * Real.log 2 + dawsonIntG s + dawsonIntG (-s))
            (0 + dawsonG t + dawsonG (-t) * -1) t :=
          ((hG1.const_add (1 / 2 * Real.log 2)).add hG2).congr_deriv (by ring)
        exact hsum.const_mul (Real.sqrt Real.pi)
      exact (hexp.mul (hh1.add hh2)).sub hlin
    refine hΦ.congr_deriv ?_
    have hexp1 : Real.exp (-t ^ 2) * Real.exp (t ^ 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc
      Real.exp (-t ^ 2) * (-2 * t) * (dawsonH t + dawsonH (-t)) +
          Real.exp (-t ^ 2) *
            (2 * t * dawsonH t + (dawsonG t) ^ 2 +
              (2 * -t * dawsonH (-t) + (dawsonG (-t)) ^ 2) * -1) -
          Real.sqrt Real.pi * (0 + dawsonG t + dawsonG (-t) * -1)
        = Real.exp (-t ^ 2) * ((dawsonG t + dawsonG (-t)) * (dawsonG t - dawsonG (-t))) -
            Real.sqrt Real.pi * (dawsonG t - dawsonG (-t)) := by ring
      _ = (Real.exp (-t ^ 2) * Real.exp (t ^ 2) - 1) *
            Real.sqrt Real.pi * (dawsonG t - dawsonG (-t)) := by
            rw [dawsonG_add_neg]; ring
      _ = 0 := by rw [hexp1, sub_self, zero_mul, zero_mul]
  have hconst : Φ x = Φ 0 := isConst_of_hasDerivAt_eq_zero hderiv x 0
  have hΦ0 : Φ 0 = 0 := by
    change Real.exp (-(0 : ℝ) ^ 2) * (dawsonH 0 + dawsonH (-0)) -
      Real.sqrt Real.pi * (1 / 2 * Real.log 2 + dawsonIntG 0 + dawsonIntG (-0)) = 0
    simp only [neg_zero, sq, mul_zero, Real.exp_zero, one_mul, dawsonH_zero, dawsonIntG_zero,
      add_zero]
    ring
  rw [hΦ0] at hconst
  dsimp [Φ] at hconst
  have hmul := congrArg (fun z : ℝ ↦ Real.exp (x ^ 2) * z) hconst
  have hexp1 : Real.exp (x ^ 2) * Real.exp (-x ^ 2) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hmul' : (dawsonH x + dawsonH (-x)) -
      Real.sqrt Real.pi * Real.exp (x ^ 2) *
        (1 / 2 * Real.log 2 + dawsonIntG x + dawsonIntG (-x)) = 0 := by
    calc
      (dawsonH x + dawsonH (-x)) -
          Real.sqrt Real.pi * Real.exp (x ^ 2) *
            (1 / 2 * Real.log 2 + dawsonIntG x + dawsonIntG (-x))
        = Real.exp (x ^ 2) * (Real.exp (-x ^ 2) * (dawsonH x + dawsonH (-x)) -
            Real.sqrt Real.pi * (1 / 2 * Real.log 2 + dawsonIntG x + dawsonIntG (-x))) := by
            calc
              _ = (Real.exp (x ^ 2) * Real.exp (-x ^ 2)) * (dawsonH x + dawsonH (-x)) -
                    Real.sqrt Real.pi * Real.exp (x ^ 2) *
                      (1 / 2 * Real.log 2 + dawsonIntG x + dawsonIntG (-x)) := by
                    rw [hexp1, one_mul]
              _ = _ := by ring
      _ = Real.exp (x ^ 2) * 0 := hmul
      _ = 0 := mul_zero _
  linarith

/-! ### Primitive `dawsonIntH` (`H(x) = ∫_{-∞}^x h(u) du`) -/

private theorem integrableOn_Iic_neg_of_Ioi {f : ℝ → ℝ} {a : ℝ}
    (hf : IntegrableOn f (Set.Ioi (-a))) :
    IntegrableOn (fun u : ℝ ↦ f (-u)) (Set.Iic a) := by
  have hmp : MeasurePreserving (fun u : ℝ ↦ -u) volume volume :=
    Measure.measurePreserving_neg volume
  have hpre : (fun u : ℝ ↦ -u) ⁻¹' (Set.Ioi (-a)) = Set.Iio a := by
    ext u
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
    constructor <;> intro h <;> linarith
  have hio : IntegrableOn (fun u : ℝ ↦ f (-u)) (Set.Iio a) := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).mpr hf
  rw [← Set.Iio_union_right]
  exact hio.union (integrableOn_singleton (hx := by simp))

private theorem integrableOn_inv_eight_cube_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ 1 / (8 * t ^ 3)) (Set.Ioi c) := by
  have hcomp : IntegrableOn (fun t : ℝ ↦ (1 / 8 : ℝ) * t ^ (-3 : ℝ)) (Set.Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hc).const_mul _
  refine hcomp.congr_fun (fun t (ht : c < t) ↦ ?_) measurableSet_Ioi
  have ht' : 0 < t := lt_trans hc ht
  have hrpow : t ^ (-3 : ℝ) = (t ^ 3)⁻¹ := by
    rw [Real.rpow_neg ht'.le]; norm_cast
  dsimp only
  rw [hrpow]; ring

/-- The second Dawson-like function `h` is integrable on `(-∞, x]` for every `x : ℝ`. -/
theorem integrableOn_dawsonH_Iic (x : ℝ) :
    IntegrableOn dawsonH (Set.Iic x) := by
  have hneg : IntegrableOn dawsonH (Set.Iic (-1)) := by
    have hpow : IntegrableOn (fun u : ℝ ↦ 1 / (8 * (-u) ^ 3)) (Set.Iic (-1)) := by
      have h1 : IntegrableOn (fun t : ℝ ↦ 1 / (8 * t ^ 3)) (Set.Ioi (-(-1 : ℝ))) := by
        rw [neg_neg]
        exact integrableOn_inv_eight_cube_Ioi zero_lt_one
      exact integrableOn_Iic_neg_of_Ioi h1
    refine hpow.mono' continuous_dawsonH.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with u (hu : u ≤ -1)
    rw [Real.norm_of_nonneg (dawsonH_pos u).le]
    exact dawsonH_le_of_neg (by linarith)
  have hpos : IntegrableOn dawsonH (Set.Ioc (-1) (max x (-1))) :=
    continuous_dawsonH.integrableOn_Ioc
  exact (hneg.union hpos).mono_set fun u (hu : u ≤ x) ↦ by
    by_cases hu1 : u ≤ -1
    · exact Or.inl hu1
    · exact Or.inr ⟨not_le.mp hu1, le_trans hu (le_max_left x (-1))⟩

/-- Primitive `H(x) = ∫ u in Iic x, h(u)`. -/
@[expose] def dawsonIntH (x : ℝ) : ℝ :=
  ∫ u in Set.Iic x, dawsonH u

/-- Unfolding lemma for `dawsonIntH`. -/
theorem dawsonIntH_def (x : ℝ) :
    dawsonIntH x = ∫ u in Set.Iic x, dawsonH u := rfl

/-- `dawsonIntH` is strictly positive everywhere on `ℝ`. -/
theorem dawsonIntH_pos (x : ℝ) : 0 < dawsonIntH x := by
  rw [dawsonIntH_def, MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsupp : Function.support dawsonH = Set.univ := by
      ext u; simp [(dawsonH_pos u).ne']
    rw [hsupp, univ_inter, Real.volume_Iic]
    exact ENNReal.zero_lt_top
  · exact Filter.Eventually.of_forall fun u ↦ (dawsonH_pos u).le
  · exact integrableOn_dawsonH_Iic x

/-- Exact derivative `H'(x) = h(x)`. -/
theorem hasDerivAt_dawsonIntH (x : ℝ) :
    HasDerivAt dawsonIntH (dawsonH x) x := by
  have hsplit : ∀ t : ℝ, dawsonIntH t = dawsonIntH x + ∫ u in x..t, dawsonH u := fun t ↦ by
    dsimp [dawsonIntH]
    rcases le_total x t with hxt | htx
    · rw [intervalIntegral.integral_of_le hxt,
        ← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          (integrableOn_dawsonH_Iic x) continuous_dawsonH.integrableOn_Ioc,
        Set.Iic_union_Ioc_eq_Iic hxt]
    · rw [intervalIntegral.integral_of_ge htx]
      have hunion : ∫ u in Set.Iic x, dawsonH u =
          (∫ u in Set.Iic t, dawsonH u) + ∫ u in Set.Ioc t x, dawsonH u := by
        rw [← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          (integrableOn_dawsonH_Iic t) continuous_dawsonH.integrableOn_Ioc,
          Set.Iic_union_Ioc_eq_Iic htx]
      linarith
  have hftc := intervalIntegral.integral_hasDerivAt_right
    (continuous_dawsonH.intervalIntegrable x x)
    (continuous_dawsonH.stronglyMeasurableAtFilter _ _)
    continuous_dawsonH.continuousAt
  have hadd : HasDerivAt (fun t : ℝ ↦ dawsonIntH x + ∫ u in x..t, dawsonH u) (dawsonH x) x :=
    hftc.const_add (dawsonIntH x)
  exact hadd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ hsplit t)

/-- `dawsonIntH` is differentiable everywhere on `ℝ`. -/
theorem differentiable_dawsonIntH : Differentiable ℝ dawsonIntH :=
  fun x ↦ (hasDerivAt_dawsonIntH x).differentiableAt

/-- `dawsonIntH` is continuous everywhere on `ℝ`. -/
theorem continuous_dawsonIntH : Continuous dawsonIntH :=
  differentiable_dawsonIntH.continuous

/-- `dawsonIntH` is strictly increasing on `ℝ`. -/
theorem strictMono_dawsonIntH : StrictMono dawsonIntH :=
  strictMono_of_deriv_pos fun x ↦ by
    rw [(hasDerivAt_dawsonIntH x).deriv]
    exact dawsonH_pos x

/-- Difference identity `H(b) - H(a) = ∫ u in a..b, h(u)`. -/
theorem dawsonIntH_sub_eq_integral (a b : ℝ) :
    dawsonIntH b - dawsonIntH a = ∫ u in a..b, dawsonH u := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_dawsonIntH t) (continuous_dawsonH.intervalIntegrable a b)
  exact h.symm

/-- Vanishing limit at `-∞`: `lim_{x → -∞} H(x) = 0`. -/
theorem tendsto_dawsonIntH_atBot :
    Tendsto dawsonIntH atBot (𝓝 0) := by
  have hev : ∀ᶠ x : ℝ in atBot, ‖dawsonIntH x‖ ≤ 1 / (16 * (-x) ^ 2) := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x (hx : x < 0)
    have hx' : 0 < -x := neg_pos.mpr hx
    rw [Real.norm_of_nonneg (dawsonIntH_pos x).le]
    let F : ℝ → ℝ := fun u ↦ 1 / (16 * (-u) ^ 2)
    have hF_deriv : ∀ u ∈ Set.Iic x, HasDerivAt F (1 / (8 * (-u) ^ 3)) u := fun u (hu : u ≤ x) ↦ by
      have hu' : 0 < -u := by linarith
      have h1 : HasDerivAt (fun s : ℝ ↦ 16 * (-s) ^ 2) (-32 * (-u)) u := by
        have hneg := ((hasDerivAt_neg u).pow 2).const_mul 16
        refine hneg.congr_deriv ?_
        simp; ring
      have hinv := h1.inv (by positivity : 16 * (-u) ^ 2 ≠ 0)
      have hinv' : HasDerivAt F (-(-32 * -u) / (16 * (-u) ^ 2) ^ 2) u := by
        have hfeq : F = (fun s : ℝ ↦ 16 * (-s) ^ 2)⁻¹ := by
          ext s; simp [F, one_div]
        rwa [hfeq]
      refine hinv'.congr_deriv ?_
      field_simp [hu'.ne']
      ring
    have hF_bot : Tendsto F atBot (𝓝 0) := by
      have hneg_top : Tendsto (fun u : ℝ ↦ -u) atBot atTop := tendsto_neg_atBot_atTop
      have hden : Tendsto (fun u : ℝ ↦ 16 * (-u) ^ 2) atBot atTop :=
        Tendsto.const_mul_atTop (by norm_num) ((tendsto_pow_atTop (by norm_num)).comp hneg_top)
      have hlim : Tendsto (fun u : ℝ ↦ (1 : ℝ) / (16 * (-u) ^ 2)) atBot (𝓝 0) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden
      simpa [F] using hlim
    have hint_rhs : IntegrableOn (fun u : ℝ ↦ 1 / (8 * (-u) ^ 3)) (Set.Iic x) :=
      integrableOn_Iic_neg_of_Ioi (integrableOn_inv_eight_cube_Ioi hx')
    have hftc := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto' hF_deriv hint_rhs hF_bot
    rw [sub_zero] at hftc
    rw [dawsonIntH_def]
    calc
      ∫ u in Set.Iic x, dawsonH u
        ≤ ∫ u in Set.Iic x, 1 / (8 * (-u) ^ 3) :=
          MeasureTheory.setIntegral_mono_on (integrableOn_dawsonH_Iic x) hint_rhs
            measurableSet_Iic fun u (hu : u ≤ x) ↦ dawsonH_le_of_neg (lt_of_le_of_lt hu hx)
      _ = 1 / (16 * (-x) ^ 2) := hftc
  refine squeeze_zero_norm' hev ?_
  have hneg_top : Tendsto (fun x : ℝ ↦ -x) atBot atTop := tendsto_neg_atBot_atTop
  have hden : Tendsto (fun x : ℝ ↦ 16 * (-x) ^ 2) atBot atTop :=
    Tendsto.const_mul_atTop (by norm_num) ((tendsto_pow_atTop (by norm_num)).comp hneg_top)
  exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden

end Papers.arxiv_2212_01480
