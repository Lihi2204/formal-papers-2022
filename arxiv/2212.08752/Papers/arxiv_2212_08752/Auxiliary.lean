module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Fang, Anton Mosunov, "A Lower Bound
   for the Area of the Fundamental Region of a Binary Form", arXiv:2212.08752,
   https://arxiv.org/abs/2212.08752. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.FieldTheory.KummerExtension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Auxiliary Analytic and Trigonometric Results for Binary Form Fundamental Regions

This module formalizes the analytic, integral, and trigonometric prerequisites used in Jason Fang
and Anton Mosunov, *A Lower Bound for the Area of the Fundamental Region of a Binary Form*
(`arXiv:2212.08752`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_08752.trigBeta`, `Papers.arxiv_2212_08752.realTrigBeta`: complex and real
  trigonometric Beta integrals, together with `trigBeta_eq_betaIntegral`, `realTrigBeta_eq_gamma`,
  `two_mul_integral_sin_rpow_eq_realTrigBeta`, `intervalIntegrable_sin_rpow_zero_pi_div_two`, and
  `lintegral_sin_ennreal_rpow_Ioo_pi_div_two_eq_top`.
* `Papers.arxiv_2212_08752.concaveOn_le_map_interval_average`,
  `Papers.arxiv_2212_08752.integral_log_le_log_integral_average`,
  `Papers.arxiv_2212_08752.integral_log_eq_log_integral_average_iff`: interval-average Jensen
  inequalities for general concave functions and for the logarithm on almost-everywhere positive
  integrands, including the strict equality characterization.
* `Papers.arxiv_2212_08752.integral_log_sin_pi_div_two`,
  `Papers.arxiv_2212_08752.integral_log_inv_sin_sq_sub`: exact evaluations of logarithmic sine
  and shifted cosecant-squared integrals.
* `Papers.arxiv_2212_08752.integral_log_sin_cos_sq_le`,
  `Papers.arxiv_2212_08752.integral_log_sin_cos_sq_eq_iff`: sharp upper bound and equality
  characterization for
  $\int_0^\pi \log((\sin\beta\cos\theta)^2 + (\cos\beta\sin\theta)^2)\,d\theta$.
* `Papers.arxiv_2212_08752.pi_mul_log_two_le_integral_log_inv_norm_sq`: lower bound
  $\pi \log 2$ for $\int_0^\pi \log(|\delta\cos\theta - \gamma\sin\theta|^{-2})\,d\theta$ when
  $|\gamma|^2 + |\delta|^2 = 1$.
* `Papers.arxiv_2212_08752.sin_nat_mul_eq_pow_mul_prod`,
  `Papers.arxiv_2212_08752.abs_prod_sin_sub_pi_div_eq`: cyclotomic sine product identity
  $\sin(r\theta) = 2^{r - 1} \prod_{k = 1}^r \sin(k\pi/r - \theta)$ for $r \ge 1$.

## Source correspondence

* Equation (2) (`\label{eq:beta}`, lines 158–163): `trigBeta`, `realTrigBeta`,
  `trigBeta_eq_betaIntegral`, `realTrigBeta_eq_gamma`.
* Equation (3) (`\label{eq:jensen}`, lines 170–176): `concaveOn_le_map_interval_average`,
  `integral_log_le_log_integral_average`, `integral_log_eq_log_integral_average_iff`.
* Section 2, Lemma 2.1 (`\label{lem:logsin}`, lines 269–335) and Section 3 (lines 492–494):
  `integral_log_sin_pi_div_two`, `intervalIntegrable_log_inv_sin_sq_sub`,
  `integral_log_inv_sin_sq_sub`.
* Section 2, Lemma 2.2 (`\label{lem:bound}`, lines 344–392):
  `intervalIntegrable_log_sin_cos_sq`, `integral_log_sin_cos_sq_le`,
  `integral_log_sin_cos_sq_eq_iff`.
* Section 3 (lines 533–582): `intervalIntegrable_log_inv_norm_sq`,
  `pi_mul_log_two_le_integral_log_inv_norm_sq`.
* Section 4 (`\label{sec:Gnr}`, lines 635–649): `sin_nat_mul_eq_pow_mul_prod`,
  `abs_prod_sin_sub_pi_div_eq`, `two_mul_integral_sin_rpow_eq_realTrigBeta`,
  `intervalIntegrable_sin_rpow_zero_pi_div_two`,
  `lintegral_sin_ennreal_rpow_Ioo_pi_div_two_eq_top`,
  `lintegral_ofReal_sin_rpow_Ioo_pi_div_two_eq_top`,
  `lintegral_ofReal_inv_sin_rpow_Ioo_pi_div_two_eq_top`.
-/

public section

open MeasureTheory Set intervalIntegral
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2212_08752

/-! ### Trigonometric Beta Function -/

/-- The complex Beta function in trigonometric form,
$B(x, y) = 2 \int_0^{\pi/2} (\sin\theta)^{2x - 1} (\cos\theta)^{2y - 1}\,d\theta$. -/
noncomputable def trigBeta (x y : ℂ) : ℂ :=
  2 * ∫ θ : ℝ in (0 : ℝ)..(Real.pi / 2),
    (Real.sin θ : ℂ) ^ (2 * x - 1) * (Real.cos θ : ℂ) ^ (2 * y - 1)

/-- Definitional unfolding of `trigBeta`. -/
theorem trigBeta_def (x y : ℂ) :
    trigBeta x y =
      2 * ∫ θ : ℝ in (0 : ℝ)..(Real.pi / 2),
        (Real.sin θ : ℂ) ^ (2 * x - 1) * (Real.cos θ : ℂ) ^ (2 * y - 1) := by
  rfl

/-- The real Beta function in trigonometric form,
$B(x, y) = 2 \int_0^{\pi/2} (\sin\theta)^{2x - 1} (\cos\theta)^{2y - 1}\,d\theta$. -/
noncomputable def realTrigBeta (x y : ℝ) : ℝ :=
  2 * ∫ θ : ℝ in (0 : ℝ)..(Real.pi / 2),
    Real.sin θ ^ (2 * x - 1) * Real.cos θ ^ (2 * y - 1)

/-- Definitional unfolding of `realTrigBeta`. -/
theorem realTrigBeta_def (x y : ℝ) :
    realTrigBeta x y =
      2 * ∫ θ : ℝ in (0 : ℝ)..(Real.pi / 2),
        Real.sin θ ^ (2 * x - 1) * Real.cos θ ^ (2 * y - 1) := by
  rfl

/-- Symmetry of the complex trigonometric Beta function via the substitution
$\theta \mapsto \pi/2 - \theta$. -/
@[grind =]
lemma trigBeta_symm (x y : ℂ) : trigBeta y x = trigBeta x y := by
  rw [trigBeta_def, trigBeta_def]
  congr 1
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ ↦ (Real.sin θ : ℂ) ^ (2 * y - 1) * (Real.cos θ : ℂ) ^ (2 * x - 1)) (Real.pi / 2)
    (a := 0) (b := Real.pi / 2)
  rw [sub_zero, sub_self] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, mul_comm]

/-- Symmetry of the real trigonometric Beta function via the substitution
$\theta \mapsto \pi/2 - \theta$. -/
@[grind =]
lemma realTrigBeta_symm (x y : ℝ) : realTrigBeta y x = realTrigBeta x y := by
  rw [realTrigBeta_def, realTrigBeta_def]
  congr 1
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ ↦ Real.sin θ ^ (2 * y - 1) * Real.cos θ ^ (2 * x - 1)) (Real.pi / 2)
    (a := 0) (b := Real.pi / 2)
  rw [sub_zero, sub_self] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, mul_comm]

/-- Integrability of $(\sin\theta)^p$ on $[0, \pi/2]$ for every $p > -1$. -/
theorem intervalIntegrable_sin_rpow_zero_pi_div_two {p : ℝ} (hp : -1 < p) :
    IntervalIntegrable (fun θ : ℝ ↦ Real.sin θ ^ p) volume 0 (Real.pi / 2) := by
  rcases le_or_gt 0 p with hp0 | hp0
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le Real.pi_div_two_pos.le]
    intro θ _
    exact ContinuousWithinAt.rpow_const Real.continuous_sin.continuousWithinAt (Or.inr hp0)
  · have hlin : IntervalIntegrable (fun θ : ℝ ↦ (2 / Real.pi * θ) ^ p) volume 0 (Real.pi / 2) := by
      have h1 : IntervalIntegrable (fun θ : ℝ ↦ θ ^ p) volume 0 (Real.pi / 2) :=
        intervalIntegral.intervalIntegrable_rpow' hp
      have hcongr : ∀ θ ∈ Ioc (0 : ℝ) (Real.pi / 2),
          (2 / Real.pi * θ) ^ p = (2 / Real.pi) ^ p * θ ^ p := by
        intro θ hθ
        exact Real.mul_rpow (by positivity) hθ.1.le
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_div_two_pos.le] at h1 ⊢
      exact IntegrableOn.congr_fun (h1.const_mul ((2 / Real.pi) ^ p))
        (fun θ hθ ↦ (hcongr θ hθ).symm) measurableSet_Ioc
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_div_two_pos.le] at hlin ⊢
    refine hlin.mono' ?_ ?_
    · exact (Real.continuous_sin.measurable.pow_const p).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun θ hθ ↦ ?_
      have hsin_pos : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
      have hmul_pos : 0 < 2 / Real.pi * θ := by have := hθ.1; positivity
      have hjordan : 2 / Real.pi * θ ≤ Real.sin θ := Real.mul_le_sin hθ.1.le hθ.2
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hsin_pos.le p)]
      exact Real.rpow_le_rpow_of_nonpos hmul_pos hjordan hp0.le

/-- Integrability of the real trigonometric Beta integrand on $[0, \pi/2]$ for $x, y > 0$. -/
theorem intervalIntegrable_realTrigBeta {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IntervalIntegrable
      (fun θ : ℝ ↦ Real.sin θ ^ (2 * x - 1) * Real.cos θ ^ (2 * y - 1))
      volume 0 (Real.pi / 2) := by
  have h1 : IntervalIntegrable
      (fun θ : ℝ ↦ Real.sin θ ^ (2 * x - 1) * Real.cos θ ^ (2 * y - 1))
      volume 0 (Real.pi / 4) := by
    apply IntervalIntegrable.mul_continuousOn
    · exact (intervalIntegrable_sin_rpow_zero_pi_div_two (by linarith)).mono_set
        (uIcc_subset_uIcc_left (by rw [uIcc_of_le Real.pi_div_two_pos.le]; constructor <;>
          linarith [Real.pi_pos]))
    · rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 4)]
      intro θ hθ
      refine ContinuousWithinAt.rpow_const Real.continuous_cos.continuousWithinAt (Or.inl ?_)
      exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos],
        by linarith [hθ.2, Real.pi_pos]⟩).ne'
  have h2 : IntervalIntegrable
      (fun θ : ℝ ↦ Real.sin θ ^ (2 * x - 1) * Real.cos θ ^ (2 * y - 1))
      volume (Real.pi / 4) (Real.pi / 2) := by
    have h1_symm : IntervalIntegrable
        (fun θ : ℝ ↦ Real.sin θ ^ (2 * y - 1) * Real.cos θ ^ (2 * x - 1))
        volume 0 (Real.pi / 4) := by
      apply IntervalIntegrable.mul_continuousOn
      · exact (intervalIntegrable_sin_rpow_zero_pi_div_two (by linarith)).mono_set
          (uIcc_subset_uIcc_left (by rw [uIcc_of_le Real.pi_div_two_pos.le]; constructor <;>
            linarith [Real.pi_pos]))
      · rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 4)]
        intro θ hθ
        refine ContinuousWithinAt.rpow_const Real.continuous_cos.continuousWithinAt (Or.inl ?_)
        exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos],
          by linarith [hθ.2, Real.pi_pos]⟩).ne'
    have hcomp := (h1_symm.comp_sub_left (Real.pi / 2)).symm
    rw [sub_zero, show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring] at hcomp
    refine hcomp.congr fun θ _ ↦ ?_
    rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, mul_comm]
  exact h1.trans h2

/-- For real arguments, `trigBeta` agrees with the coercion of `realTrigBeta`. -/
theorem trigBeta_ofReal (x y : ℝ) :
    trigBeta (x : ℂ) (y : ℂ) = (realTrigBeta x y : ℂ) := by
  rw [trigBeta_def, realTrigBeta_def, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  rw [← intervalIntegral.integral_ofReal]
  have hpos : (0 : ℝ) ≤ Real.pi / 2 := Real.pi_div_two_pos.le
  rw [intervalIntegral.integral_of_le hpos, intervalIntegral.integral_of_le hpos]
  refine setIntegral_congr_ae measurableSet_Ioc (Filter.Eventually.of_forall fun θ hθ ↦ ?_)
  have hsin : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, Real.pi_pos])
  have hcos : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hsin, Complex.ofReal_cpow hcos]
  push_cast
  rfl

/-- Agreement between the trigonometric Beta integral `trigBeta` and Euler's Beta integral
`Complex.betaIntegral`. -/
theorem trigBeta_eq_betaIntegral (x y : ℂ) :
    trigBeta x y = Complex.betaIntegral x y := by
  let f : ℝ → ℝ := fun θ ↦ Real.sin θ ^ 2
  let f' : ℝ → ℝ := fun θ ↦ 2 * Real.sin θ * Real.cos θ
  let g : ℝ → ℂ := fun u ↦ (u : ℂ) ^ (x - 1) * (1 - (u : ℂ)) ^ (y - 1)
  have hf_cont : ContinuousOn f (uIcc 0 (Real.pi / 2)) := by fun_prop
  have hmin : min (0 : ℝ) (Real.pi / 2) = 0 := min_eq_left Real.pi_div_two_pos.le
  have hmax : max (0 : ℝ) (Real.pi / 2) = Real.pi / 2 := max_eq_right Real.pi_div_two_pos.le
  have hff' : ∀ θ ∈ Ioo (min (0 : ℝ) (Real.pi / 2)) (max (0 : ℝ) (Real.pi / 2)),
      HasDerivAt f (f' θ) θ := by
    intro θ _
    have hd := (Real.hasDerivAt_sin θ).pow 2
    convert hd using 1
    dsimp [f']
    ring
  have hf'_nonneg : ∀ θ ∈ Ioo (min (0 : ℝ) (Real.pi / 2)) (max (0 : ℝ) (Real.pi / 2)),
      0 ≤ f' θ := by
    rw [hmin, hmax]
    intro θ hθ
    have hs : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hc : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    dsimp [f']
    positivity
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f (Real.pi / 2) = 1 := by simp [f]
  have hsubst := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (a := 0) (b := Real.pi / 2) (g := g) hf_cont hff' hf'_nonneg
  rw [hf0, hf1] at hsubst
  rw [trigBeta_def, Complex.betaIntegral, ← intervalIntegral.integral_const_mul, ← hsubst]
  have hle : (0 : ℝ) ≤ Real.pi / 2 := Real.pi_div_two_pos.le
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
  have hsingleton : ∀ᵐ θ ∂volume, θ ≠ Real.pi / 2 :=
    compl_mem_ae_iff.mpr (measure_singleton (Real.pi / 2))
  apply setIntegral_congr_ae measurableSet_Ioc
  filter_upwards [hsingleton] with θ hne hθ
  have hlt : θ < Real.pi / 2 := lt_of_le_of_ne hθ.2 hne
  have hs : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hlt, Real.pi_pos])
  have hc : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hlt⟩
  have hs_ne : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hc_ne : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  dsimp [f, f', g]
  have h1 : (1 : ℂ) - ↑(Real.sin θ ^ 2) = ↑(Real.cos θ ^ 2) := by
    have hpyth : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    exact_mod_cast hpyth
  have hs_sq : (↑(Real.sin θ ^ 2) : ℂ) ^ (x - 1) = (Real.sin θ : ℂ) ^ (2 * x - 2) := by
    rw [sq, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hs.le hs.le,
      ← Complex.cpow_add _ _ hs_ne]
    congr 1; ring
  have hc_sq : (↑(Real.cos θ ^ 2) : ℂ) ^ (y - 1) = (Real.cos θ : ℂ) ^ (2 * y - 2) := by
    rw [sq, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hc.le hc.le,
      ← Complex.cpow_add _ _ hc_ne]
    congr 1; ring
  rw [h1, hs_sq, hc_sq]
  have hs_add : (Real.sin θ : ℂ) * (Real.sin θ : ℂ) ^ (2 * x - 2) =
      (Real.sin θ : ℂ) ^ (2 * x - 1) := by
    have h := (Complex.cpow_add (1 : ℂ) (2 * x - 2) hs_ne).symm
    rw [Complex.cpow_one] at h
    exact h.trans (by congr 1; ring)
  have hc_add : (Real.cos θ : ℂ) * (Real.cos θ : ℂ) ^ (2 * y - 2) =
      (Real.cos θ : ℂ) ^ (2 * y - 1) := by
    have h := (Complex.cpow_add (1 : ℂ) (2 * y - 2) hc_ne).symm
    rw [Complex.cpow_one] at h
    exact h.trans (by congr 1; ring)
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  calc
    (2 : ℂ) * ((Real.sin θ : ℂ) ^ (2 * x - 1) * (Real.cos θ : ℂ) ^ (2 * y - 1))
      = 2 * ((Real.sin θ : ℂ) * (Real.sin θ : ℂ) ^ (2 * x - 2)) *
          ((Real.cos θ : ℂ) * (Real.cos θ : ℂ) ^ (2 * y - 2)) := by
        rw [hs_add, hc_add]; ring
    _ = 2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) *
          ((Real.sin θ : ℂ) ^ (2 * x - 2) * (Real.cos θ : ℂ) ^ (2 * y - 2)) := by ring

/-- Expresses the real trigonometric Beta function in terms of `Real.Gamma` for positive inputs. -/
theorem realTrigBeta_eq_gamma {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    realTrigBeta x y = Real.Gamma x * Real.Gamma y / Real.Gamma (x + y) := by
  apply Complex.ofReal_injective
  rw [← trigBeta_ofReal x y, trigBeta_eq_betaIntegral,
    Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa) (by simpa)]
  push_cast
  rw [← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, Complex.ofReal_add]

/-- The real trigonometric Beta function is strictly positive on
$(0, \infty) \times (0, \infty)$. -/
theorem realTrigBeta_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < realTrigBeta x y := by
  rw [realTrigBeta_eq_gamma hx hy]
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos hx) (Real.Gamma_pos_of_pos hy))
    (Real.Gamma_pos_of_pos (add_pos hx hy))

/-- Evaluation $B(2^{-1}, 2^{-1}) = \pi$ of the real trigonometric Beta function. -/
@[simp, grind =]
theorem realTrigBeta_inv_two : realTrigBeta 2⁻¹ 2⁻¹ = Real.pi := by
  rw [realTrigBeta_eq_gamma (by positivity) (by positivity)]
  norm_num [Real.Gamma_one_half_eq, Real.Gamma_one]
  exact Real.mul_self_sqrt Real.pi_pos.le

/-- Evaluation $B(1/2, 1/2) = \pi$ of the real trigonometric Beta function. -/
@[grind =]
theorem realTrigBeta_half_half : realTrigBeta (1 / 2) (1 / 2) = Real.pi := by
  simp

/-- Expresses $2 \int_0^{\pi/2} (\sin\theta)^{2x - 1}\,d\theta$ as $B(x, 1/2)$. -/
theorem two_mul_integral_sin_rpow_eq_realTrigBeta (x : ℝ) :
    2 * (∫ θ : ℝ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * x - 1)) =
      realTrigBeta x (1 / 2) := by
  rw [realTrigBeta_def]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hexp : 2 * (1 / 2 : ℝ) - 1 = 0 := by norm_num
  rw [hexp, Real.rpow_zero, mul_one]

/-- Divergence of $\int_{(0, \pi/2)} (\mathrm{ofReal}(\sin\theta))^{-p}\,d\theta = \infty$ in
$\mathbb{R}_{\ge 0}^\infty$ for every $p \ge 1$. -/
theorem lintegral_sin_ennreal_rpow_Ioo_pi_div_two_eq_top {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ θ in Ioo (0 : ℝ) (Real.pi / 2), ENNReal.ofReal (Real.sin θ) ^ (-p) = ⊤ := by
  have hsub : Ioo (0 : ℝ) 1 ⊆ Ioo (0 : ℝ) (Real.pi / 2) :=
    Ioo_subset_Ioo_right (by linarith [Real.two_le_pi])
  have hnot_int : ¬ IntegrableOn (fun θ : ℝ ↦ θ ^ (-1 : ℝ)) (Ioo 0 1) volume := by
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
    norm_num
  have hlin_top : ∫⁻ θ in Ioo (0 : ℝ) 1, ENNReal.ofReal (θ ^ (-1 : ℝ)) = ⊤ := by
    by_contra hlt
    apply hnot_int
    refine ⟨(measurable_id.pow_const (-1 : ℝ)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : ∫⁻ θ in Ioo (0 : ℝ) 1, (‖θ ^ (-1 : ℝ)‖ₑ) =
        ∫⁻ θ in Ioo (0 : ℝ) 1, ENNReal.ofReal (θ ^ (-1 : ℝ)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
      exact Real.eNorm_eq_ofReal (Real.rpow_nonneg hθ.1.le _)
    rw [hcongr]
    exact lt_top_iff_ne_top.mpr hlt
  rw [← top_le_iff, ← hlin_top]
  refine le_trans ?_ (lintegral_mono_set hsub)
  refine setLIntegral_mono' measurableSet_Ioo fun θ hθ ↦ ?_
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.two_le_pi])
  have hsin_le_θ : Real.sin θ ≤ θ := Real.sin_le hθ.1.le
  have hsin_le_one : Real.sin θ ≤ 1 := hsin_le_θ.trans hθ.2.le
  have h1 : θ ^ (-1 : ℝ) ≤ (Real.sin θ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hsin_pos hsin_le_θ (by norm_num)
  have h2 : (Real.sin θ) ^ (-1 : ℝ) ≤ (Real.sin θ) ^ (-p) :=
    Real.rpow_le_rpow_of_exponent_ge hsin_pos hsin_le_one (by linarith)
  rw [ENNReal.ofReal_rpow_of_pos hsin_pos]
  exact ENNReal.ofReal_le_ofReal (h1.trans h2)

/-- Equivalent `ENNReal.ofReal` divergence form
$\int_{(0, \pi/2)} \mathrm{ofReal}((\sin\theta)^{-p})\,d\theta = \infty$ for $p \ge 1$. -/
theorem lintegral_ofReal_sin_rpow_Ioo_pi_div_two_eq_top {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ θ in Ioo (0 : ℝ) (Real.pi / 2), ENNReal.ofReal (Real.sin θ ^ (-p)) = ⊤ := by
  rw [← lintegral_sin_ennreal_rpow_Ioo_pi_div_two_eq_top hp]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  exact (ENNReal.ofReal_rpow_of_pos hsin_pos).symm

/-- Equivalent inverse-sine divergence form
$\int_{(0, \pi/2)} \mathrm{ofReal}((\sin\theta)^{-1})^p\,d\theta = \infty$ for $p \ge 1$. -/
theorem lintegral_ofReal_inv_sin_rpow_Ioo_pi_div_two_eq_top {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ θ in Ioo (0 : ℝ) (Real.pi / 2), ENNReal.ofReal ((Real.sin θ)⁻¹ ^ p) = ⊤ := by
  rw [← lintegral_ofReal_sin_rpow_Ioo_pi_div_two_eq_top hp]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  rw [Real.inv_rpow hsin_pos.le, Real.rpow_neg hsin_pos.le]

/-! ### Concave and Logarithmic Integral Jensen Inequalities -/

/-- Concave integral Jensen inequality on a bounded interval $[a, b]$ ($a < b$) for a concave
continuous function $\varphi$ on a closed convex set $s \subseteq \mathbb{R}$. -/
theorem concaveOn_le_map_interval_average {a b : ℝ} (hab : a < b) {s : Set ℝ} {φ f : ℝ → ℝ}
    (hφ : ConcaveOn ℝ s φ) (hφc : ContinuousOn φ s) (hs : IsClosed s)
    (hfs : ∀ᵐ x ∂volume.restrict (Ioc a b), f x ∈ s)
    (hfi : IntervalIntegrable f volume a b)
    (hφfi : IntervalIntegrable (φ ∘ f) volume a b) :
    (1 / (b - a)) * (∫ x in a..b, φ (f x)) ≤ φ ((1 / (b - a)) * ∫ x in a..b, f x) := by
  have h0 : volume (Ioc a b) ≠ 0 := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hab)
  have htop : volume (Ioc a b) ≠ ⊤ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hfi' : IntegrableOn f (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hfi
  have hφfi' : IntegrableOn (φ ∘ f) (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hφfi
  have hj := hφ.le_map_set_average hφc hs h0 htop hfs hfi' hφfi'
  have hvol_real : volume.real (Ioc a b) = b - a := by
    rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_pos.mpr hab).le]
  rw [setAverage_eq, setAverage_eq, hvol_real, smul_eq_mul, smul_eq_mul, inv_eq_one_div] at hj
  simpa [intervalIntegral.integral_of_le hab.le] using hj

private lemma interval_average_pos_of_ae_pos {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_pos : ∀ᵐ x ∂volume.restrict (Ioc a b), 0 < f x)
    (hfi : IntervalIntegrable f volume a b) :
    0 < (1 / (b - a)) * ∫ x in a..b, f x := by
  have hlen : 0 < b - a := sub_pos.mpr hab
  refine mul_pos (one_div_pos.mpr hlen) ?_
  rw [intervalIntegral.integral_of_le hab.le]
  have hfi' : IntegrableOn f (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hfi
  rw [integral_pos_iff_support_of_nonneg_ae (hf_pos.mono fun _ hx ↦ hx.le) hfi']
  have hsub : ∀ᵐ x ∂volume.restrict (Ioc a b), x ∈ Function.support f :=
    hf_pos.mono fun _ hx ↦ hx.ne'
  have hcompl : volume.restrict (Ioc a b) (Function.support f)ᶜ = 0 :=
    ae_iff.mp hsub
  have hle_univ : volume.restrict (Ioc a b) univ ≤
      volume.restrict (Ioc a b) (Function.support f) +
        volume.restrict (Ioc a b) (Function.support f)ᶜ := by
    simpa [Set.union_compl_self] using
      measure_union_le (μ := volume.restrict (Ioc a b))
        (Function.support f) (Function.support f)ᶜ
  rw [hcompl, add_zero, Measure.restrict_apply_univ, Real.volume_Ioc] at hle_univ
  exact (ENNReal.ofReal_pos.mpr hlen).trans_le hle_univ

/-- Logarithmic integral Jensen inequality on $[a, b]$ ($a < b$) for any almost-everywhere positive
integrable function $f$ whose logarithm is integrable, without requiring $f$ to be bounded away
from $0$. -/
theorem integral_log_le_log_integral_average {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_pos : ∀ᵐ x ∂volume.restrict (Ioc a b), 0 < f x)
    (hfi : IntervalIntegrable f volume a b)
    (hlogi : IntervalIntegrable (fun x ↦ Real.log (f x)) volume a b) :
    (1 / (b - a)) * (∫ x in a..b, Real.log (f x)) ≤
      Real.log ((1 / (b - a)) * ∫ x in a..b, f x) := by
  let m : ℝ := (1 / (b - a)) * ∫ x in a..b, f x
  have hm : 0 < m := interval_average_pos_of_ae_pos hab hf_pos hfi
  have hlen : 0 < b - a := sub_pos.mpr hab
  have hfi' : IntegrableOn f (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hfi
  have hlogi' : IntegrableOn (fun x ↦ Real.log (f x)) (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hlogi
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc a b) volume := by
    simp [Real.volume_Ioc]
  have hconstm_int : IntegrableOn (fun _ : ℝ ↦ Real.log m) (Ioc a b) volume := by
    simp [Real.volume_Ioc]
  have hrhs_int : IntegrableOn (fun x ↦ f x / m - 1) (Ioc a b) volume :=
    (hfi'.div_const m).sub hconst_int
  have hlhs_int : IntegrableOn (fun x ↦ Real.log (f x) - Real.log m) (Ioc a b) volume :=
    hlogi'.sub hconstm_int
  have hae_le : (fun x ↦ Real.log (f x) - Real.log m) ≤ᵐ[volume.restrict (Ioc a b)]
      (fun x ↦ f x / m - 1) := by
    filter_upwards [hf_pos] with x hx
    rw [← Real.log_div hx.ne' hm.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hx hm)
  have hint_le := integral_mono_ae hlhs_int hrhs_int hae_le
  have hrhs_zero : ∫ x in Ioc a b, (f x / m - 1) = 0 := by
    rw [← intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_sub (hfi.div_const m) intervalIntegrable_const,
      intervalIntegral.integral_div, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    have hdiv : (∫ x in a..b, f x) / m = b - a := by
      rw [div_eq_iff hm.ne']
      dsimp [m]
      field_simp [hlen.ne']
    rw [hdiv, sub_self]
  have hlhs_val : ∫ x in Ioc a b, (Real.log (f x) - Real.log m) =
      (∫ x in a..b, Real.log (f x)) - (b - a) * Real.log m := by
    rw [← intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_sub hlogi intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
  rw [hlhs_val, hrhs_zero, sub_nonpos] at hint_le
  exact (div_le_iff₀' hlen).mpr hint_le |>.trans_eq' (by ring)

/-- Equality characterization in the logarithmic integral Jensen inequality: equality holds if and
only if $f$ agrees almost everywhere on $(a, b]$ with its interval average. -/
theorem integral_log_eq_log_integral_average_iff {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_pos : ∀ᵐ x ∂volume.restrict (Ioc a b), 0 < f x)
    (hfi : IntervalIntegrable f volume a b)
    (hlogi : IntervalIntegrable (fun x ↦ Real.log (f x)) volume a b) :
    (1 / (b - a)) * (∫ x in a..b, Real.log (f x)) =
        Real.log ((1 / (b - a)) * ∫ x in a..b, f x) ↔
      f =ᵐ[volume.restrict (Ioc a b)] fun _ ↦ (1 / (b - a)) * ∫ x in a..b, f x := by
  let m : ℝ := (1 / (b - a)) * ∫ x in a..b, f x
  have hm : 0 < m := interval_average_pos_of_ae_pos hab hf_pos hfi
  have hlen : 0 < b - a := sub_pos.mpr hab
  constructor
  · intro heq
    have hfi' : IntegrableOn f (Ioc a b) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hfi
    have hlogi' : IntegrableOn (fun x ↦ Real.log (f x)) (Ioc a b) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hlogi
    have hconst1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc a b) volume := by
      simp [Real.volume_Ioc]
    have hconstm : IntegrableOn (fun _ : ℝ ↦ Real.log m) (Ioc a b) volume := by
      simp [Real.volume_Ioc]
    let g : ℝ → ℝ := fun x ↦ (f x / m - 1) - (Real.log (f x) - Real.log m)
    have hg_int : IntegrableOn g (Ioc a b) volume :=
      ((hfi'.div_const m).sub hconst1).sub (hlogi'.sub hconstm)
    have hg_nonneg : 0 ≤ᵐ[volume.restrict (Ioc a b)] g := by
      filter_upwards [hf_pos] with x hx
      dsimp [g]
      rw [sub_nonneg, ← Real.log_div hx.ne' hm.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hx hm)
    have hg_zero_int : ∫ x in Ioc a b, g x = 0 := by
      dsimp [g]
      rw [← intervalIntegral.integral_of_le hab.le,
        intervalIntegral.integral_sub ((hfi.div_const m).sub intervalIntegrable_const)
          (hlogi.sub intervalIntegrable_const),
        intervalIntegral.integral_sub (hfi.div_const m) intervalIntegrable_const,
        intervalIntegral.integral_sub hlogi intervalIntegrable_const,
        intervalIntegral.integral_div, intervalIntegral.integral_const,
        intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul, mul_one]
      have hlog_eq : ∫ x in a..b, Real.log (f x) = (b - a) * Real.log m := by
        calc
          ∫ x in a..b, Real.log (f x)
            = (b - a) * ((1 / (b - a)) * ∫ x in a..b, Real.log (f x)) := by
              field_simp [hlen.ne']
          _ = (b - a) * Real.log m := by rw [heq]
      have hdiv : (∫ x in a..b, f x) / m = b - a := by
        rw [div_eq_iff hm.ne']
        dsimp [m]
        field_simp [hlen.ne']
      rw [hlog_eq, hdiv, sub_self, sub_self, sub_zero]
    have hg_ae_zero : g =ᵐ[volume.restrict (Ioc a b)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hg_nonneg hg_int).mp hg_zero_int
    filter_upwards [hf_pos, hg_ae_zero] with x hx hgx
    by_contra hne
    have hdiv_ne : f x / m ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hm.ne').mp h1)
    have hlt := Real.log_lt_sub_one_of_pos (div_pos hx hm) hdiv_ne
    rw [Real.log_div hx.ne' hm.ne'] at hlt
    dsimp [g] at hgx
    linarith [show g x = 0 from hgx]
  · intro hae
    have hcongr : ∫ x in a..b, Real.log (f x) = ∫ _x in a..b, Real.log m := by
      rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le]
      exact integral_congr_ae (hae.mono fun x hx ↦ congrArg Real.log hx)
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    dsimp [m]
    field_simp [hlen.ne']

/-! ### Logarithmic Sine and Cosecant Integrals -/

/-- Exact evaluation $\int_0^{\pi/2} \log(\sin x)\,dx = -(\pi/2) \log 2$. -/
theorem integral_log_sin_pi_div_two :
    ∫ x : ℝ in (0 : ℝ)..(Real.pi / 2), Real.log (Real.sin x) = -(Real.pi / 2) * Real.log 2 := by
  rw [integral_log_sin_zero_pi_div_two]
  ring

private lemma periodic_log_inv_sin_sq :
    Function.Periodic (fun x : ℝ ↦ Real.log (((Real.sin x) ^ 2)⁻¹)) Real.pi := by
  intro x
  simp [Real.sin_add_pi]

private lemma intervalIntegrable_log_inv_sin_sq_zero_pi :
    IntervalIntegrable (fun θ : ℝ ↦ Real.log (((Real.sin θ) ^ 2)⁻¹)) volume 0 Real.pi := by
  have h := (intervalIntegrable_log_sin (a := 0) (b := Real.pi)).const_mul (-2)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le] at h ⊢
  refine h.congr_fun (fun θ _ ↦ ?_) measurableSet_Ioo
  dsimp only [Function.comp_apply]
  rw [Real.log_inv, Real.log_pow]
  push_cast
  ring

/-- Integrability of $\log(\csc^2(\theta - \alpha))$ on $[0, \pi]$ for every shift
$\alpha \in \mathbb{R}$. -/
theorem intervalIntegrable_log_inv_sin_sq_sub (α : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ Real.log (((Real.sin (θ - α)) ^ 2)⁻¹)) volume 0 Real.pi := by
  have hper := periodic_log_inv_sin_sq.intervalIntegrable₀ Real.pi_pos.ne'
    intervalIntegrable_log_inv_sin_sq_zero_pi (-α) (Real.pi - α)
  have hcomp := hper.comp_sub_right α
  simpa [sub_eq_add_neg] using hcomp

/-- Periodicity-invariant evaluation
$\int_0^\pi \log(\csc^2(\theta - \alpha))\,d\theta = \pi \log 4$ for every real shift $\alpha$. -/
theorem integral_log_inv_sin_sq_sub (α : ℝ) :
    ∫ θ : ℝ in (0 : ℝ)..Real.pi, Real.log (((Real.sin (θ - α)) ^ 2)⁻¹) =
      Real.pi * Real.log 4 := by
  have hsub := intervalIntegral.integral_comp_sub_right
    (fun x : ℝ ↦ Real.log (((Real.sin x) ^ 2)⁻¹)) α (a := 0) (b := Real.pi)
  rw [zero_sub] at hsub
  have hper := periodic_log_inv_sin_sq.intervalIntegral_add_eq (-α) 0
  rw [zero_add, show -α + Real.pi = Real.pi - α by ring] at hper
  rw [hsub, hper, intervalIntegral.integral_of_le Real.pi_pos.le]
  have hcongr : ∫ x in Ioc (0 : ℝ) Real.pi, Real.log (((Real.sin x) ^ 2)⁻¹) =
      ∫ x in Ioc (0 : ℝ) Real.pi, (-2 * Real.log (Real.sin x)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.log_inv, Real.log_pow]
    push_cast
    ring
  rw [hcongr, ← intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_const_mul, integral_log_sin_zero_pi]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [hlog4]
  ring

/-! ### Trigonometric Logarithmic Integral Bound -/

private lemma sin_cos_sq_pos_of_ne_zero {β : ℝ} (hs : Real.sin β ≠ 0) (hc : Real.cos β ≠ 0)
    (θ : ℝ) :
    0 < (Real.sin β * Real.cos θ) ^ 2 + (Real.cos β * Real.sin θ) ^ 2 := by
  have hmin : 0 < min (Real.sin β ^ 2) (Real.cos β ^ 2) :=
    lt_min (sq_pos_of_ne_zero hs) (sq_pos_of_ne_zero hc)
  have hbound : min (Real.sin β ^ 2) (Real.cos β ^ 2) ≤
      (Real.sin β * Real.cos θ) ^ 2 + (Real.cos β * Real.sin θ) ^ 2 := by
    calc
      min (Real.sin β ^ 2) (Real.cos β ^ 2)
        = min (Real.sin β ^ 2) (Real.cos β ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
          rw [Real.cos_sq_add_sin_sq, mul_one]
      _ = min (Real.sin β ^ 2) (Real.cos β ^ 2) * Real.cos θ ^ 2 +
            min (Real.sin β ^ 2) (Real.cos β ^ 2) * Real.sin θ ^ 2 := mul_add _ _ _
      _ ≤ Real.sin β ^ 2 * Real.cos θ ^ 2 + Real.cos β ^ 2 * Real.sin θ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
            (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
      _ = (Real.sin β * Real.cos θ) ^ 2 + (Real.cos β * Real.sin θ) ^ 2 := by ring
  exact hmin.trans_le hbound

/-- Integrability of $\log((\sin\beta\cos\theta)^2 + (\cos\beta\sin\theta)^2)$ on $[0, \pi]$ for
every $\beta \in \mathbb{R}$. -/
theorem intervalIntegrable_log_sin_cos_sq (β : ℝ) :
    IntervalIntegrable
      (fun θ : ℝ ↦ Real.log ((Real.sin β * Real.cos θ) ^ 2 + (Real.cos β * Real.sin θ) ^ 2))
      volume 0 Real.pi := by
  by_cases hs : Real.sin β = 0
  · have hc2 : Real.cos β ^ 2 = 1 := by
      have h := Real.sin_sq_add_cos_sq β
      rw [hs] at h; linarith
    have hlog := (intervalIntegrable_log_sin (a := 0) (b := Real.pi)).const_mul 2
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le] at hlog ⊢
    refine hlog.congr_fun (fun θ _ ↦ ?_) measurableSet_Ioo
    dsimp only [Function.comp_apply]
    have hsimp : (Real.sin β * Real.cos θ) ^ 2 + (Real.cos β * Real.sin θ) ^ 2 =
        Real.sin θ ^ 2 := by
      rw [hs, zero_mul, zero_pow two_ne_zero, zero_add, mul_pow, hc2, one_mul]
    rw [hsimp, Real.log_pow]
    push_cast
    rfl
  · by_cases hc : Real.cos β = 0
    · have hs2 : Real.sin β ^ 2 = 1 := by
        have h := Real.sin_sq_add_cos_sq β
        rw [hc] at h; linarith
      have hinv := (intervalIntegrable_log_inv_sin_sq_sub (Real.pi / 2)).neg
      refine hinv.congr fun θ _ ↦ ?_
      change -Real.log (Real.sin (θ - Real.pi / 2) ^ 2)⁻¹ =
        Real.log ((Real.sin β * Real.cos θ) ^ 2 + (Real.cos β * Real.sin θ) ^ 2)
      have hcos : Real.sin (θ - Real.pi / 2) ^ 2 = Real.cos θ ^ 2 := by
        rw [← neg_sub, Real.sin_neg, Real.sin_pi_div_two_sub]
        ring
      have hsimp : (Real.sin β * Real.cos θ) ^ 2 + (Real.cos β * Real.sin θ) ^ 2 =
          Real.cos θ ^ 2 := by
        rw [hc, zero_mul, zero_pow two_ne_zero, add_zero, mul_pow, hs2, one_mul]
      rw [hsimp, ← hcos, Real.log_inv, neg_neg]
    · refine ContinuousOn.intervalIntegrable ?_
      intro θ _
      refine ContinuousWithinAt.log (by fun_prop) ?_
      exact (sin_cos_sq_pos_of_ne_zero hs hc θ).ne'

private lemma integral_sin_sq_zero_pi :
    ∫ θ : ℝ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 = Real.pi / 2 := by
  have hcongr : ∀ θ : ℝ, Real.sin θ ^ 2 = 1 / 2 - (1 / 2) * Real.cos (2 * θ) := fun θ ↦ by
    rw [Real.sin_sq, Real.cos_two_mul]
    ring
  simp_rw [hcongr]
  have hint_cos : IntervalIntegrable (fun θ : ℝ ↦ (1 / 2 : ℝ) * Real.cos (2 * θ))
      volume 0 Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) 0 Real.pi
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint_cos,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun x ↦ Real.cos x) two_ne_zero,
    integral_cos]
  simp [Real.sin_two_mul]
  ring

private lemma integral_cos_sq_zero_pi :
    ∫ θ : ℝ in (0 : ℝ)..Real.pi, Real.cos θ ^ 2 = Real.pi / 2 := by
  have hcongr : ∀ θ : ℝ, Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := fun θ ↦ by
    linarith [Real.sin_sq_add_cos_sq θ]
  simp_rw [hcongr]
  have hint_sin : IntervalIntegrable (fun θ : ℝ ↦ Real.sin θ ^ 2) volume 0 Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) 0 Real.pi
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint_sin,
    intervalIntegral.integral_const, integral_sin_sq_zero_pi]
  simp
  ring

private lemma integral_sin_cos_sq_zero_pi (β : ℝ) :
    ∫ θ : ℝ in (0 : ℝ)..Real.pi,
      ((Real.sin β * Real.cos θ) ^ 2 + (Real.cos β * Real.sin θ) ^ 2) = Real.pi / 2 := by
  have hcongr : ∀ θ : ℝ, (Real.sin β * Real.cos θ) ^ 2 + (Real.cos β * Real.sin θ) ^ 2 =
      Real.sin β ^ 2 * Real.cos θ ^ 2 + Real.cos β ^ 2 * Real.sin θ ^ 2 := fun θ ↦ by ring
  simp_rw [hcongr]
  have h1 : IntervalIntegrable (fun θ : ℝ ↦ Real.sin β ^ 2 * Real.cos θ ^ 2) volume 0 Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) 0 Real.pi
  have h2 : IntervalIntegrable (fun θ : ℝ ↦ Real.cos β ^ 2 * Real.sin θ ^ 2) volume 0 Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) 0 Real.pi
  rw [intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_sq_zero_pi, integral_sin_sq_zero_pi]
  calc
    Real.sin β ^ 2 * (Real.pi / 2) + Real.cos β ^ 2 * (Real.pi / 2)
      = (Real.sin β ^ 2 + Real.cos β ^ 2) * (Real.pi / 2) := by ring
    _ = Real.pi / 2 := by rw [Real.sin_sq_add_cos_sq, one_mul]

private lemma ae_pos_sin_cos_sq (β : ℝ) :
    ∀ᵐ θ ∂volume.restrict (Ioc 0 Real.pi),
      0 < (Real.sin β * Real.cos θ) ^ 2 + (Real.cos β * Real.sin θ) ^ 2 := by
  have hfinite : ∀ᵐ θ ∂volume.restrict (Ioc 0 Real.pi),
      θ ∉ ({Real.pi / 2, Real.pi} : Set ℝ) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hnull : volume ({Real.pi / 2, Real.pi} : Set ℝ) = 0 :=
      (Set.toFinite _).measure_zero volume
    filter_upwards [compl_mem_ae_iff.mpr hnull] with θ hθ _
    exact hθ
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hfinite] with θ hθ hnot
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
  have hlt : θ < Real.pi := lt_of_le_of_ne hθ.2 hnot.2
  have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hlt).ne'
  have hcos_ne : Real.cos θ ≠ 0 := by
    intro hcos0
    rcases lt_or_gt_of_ne hnot.1 with h1 | h2
    · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], h1⟩).ne' hcos0
    · have hneg : Real.cos θ < 0 := by
        have hsub : Real.cos θ = -Real.cos (Real.pi - θ) := by simp [Real.cos_pi_sub]
        have hpos : 0 < Real.cos (Real.pi - θ) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hlt, Real.pi_pos], by linarith⟩
        linarith
      exact hneg.ne hcos0
  by_cases hsβ : Real.sin β = 0
  · have hcβ : Real.cos β ≠ 0 := by
      intro hc0
      have := Real.sin_sq_add_cos_sq β
      rw [hsβ, hc0] at this; norm_num at this
    exact lt_of_lt_of_le (sq_pos_of_ne_zero (mul_ne_zero hcβ hsin_ne))
      (le_add_of_nonneg_left (sq_nonneg _))
  · exact lt_of_lt_of_le (sq_pos_of_ne_zero (mul_ne_zero hsβ hcos_ne))
      (le_add_of_nonneg_right (sq_nonneg _))

/-- Upper bound $\int_0^\pi \log((\sin\beta\cos\theta)^2 + (\cos\beta\sin\theta)^2)\,d\theta
\le -\pi \log 2$ for every $\beta \in \mathbb{R}$. -/
theorem integral_log_sin_cos_sq_le (β : ℝ) :
    ∫ θ : ℝ in (0 : ℝ)..Real.pi,
      Real.log ((Real.sin β * Real.cos θ) ^ 2 + (Real.cos β * Real.sin θ) ^ 2) ≤
        -Real.pi * Real.log 2 := by
  have hint_g : IntervalIntegrable
      (fun θ : ℝ ↦ (Real.sin β * Real.cos θ) ^ 2 + (Real.cos β * Real.sin θ) ^ 2)
      volume 0 Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) 0 Real.pi
  have hj := integral_log_le_log_integral_average Real.pi_pos (ae_pos_sin_cos_sq β)
    hint_g (intervalIntegrable_log_sin_cos_sq β)
  rw [sub_zero, integral_sin_cos_sq_zero_pi β] at hj
  have hhalf : 1 / Real.pi * (Real.pi / 2) = (2 : ℝ)⁻¹ := by
    field_simp [Real.pi_pos.ne']
  rw [hhalf, Real.log_inv] at hj
  have hmul := mul_le_mul_of_nonneg_left hj Real.pi_pos.le
  calc
    ∫ θ : ℝ in (0 : ℝ)..Real.pi,
        Real.log ((Real.sin β * Real.cos θ) ^ 2 + (Real.cos β * Real.sin θ) ^ 2)
      = Real.pi * (1 / Real.pi * ∫ θ : ℝ in (0 : ℝ)..Real.pi,
          Real.log ((Real.sin β * Real.cos θ) ^ 2 + (Real.cos β * Real.sin θ) ^ 2)) := by
        field_simp [Real.pi_pos.ne']
    _ ≤ Real.pi * (-Real.log 2) := hmul
    _ = -Real.pi * Real.log 2 := by ring

private lemma sin_sq_eq_cos_sq_iff (β : ℝ) :
    Real.sin β ^ 2 = Real.cos β ^ 2 ↔ ∃ k : ℤ, β = Real.pi / 4 + Real.pi / 2 * (k : ℝ) := by
  constructor
  · intro h
    have hcos2 : Real.cos (2 * β) = 0 := by
      rw [Real.cos_two_mul']
      linarith
    rw [Real.cos_eq_zero_iff] at hcos2
    rcases hcos2 with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    linarith
  · rintro ⟨k, rfl⟩
    have hcos2 : Real.cos (2 * (Real.pi / 4 + Real.pi / 2 * (k : ℝ))) = 0 := by
      rw [Real.cos_eq_zero_iff]
      refine ⟨k, ?_⟩
      ring
    rw [Real.cos_two_mul'] at hcos2
    linarith

/-- Characterization of equality in `integral_log_sin_cos_sq_le`: equality holds if and only if
$\beta = \pi/4 + (\pi/2) k$ for some $k \in \mathbb{Z}$. -/
theorem integral_log_sin_cos_sq_eq_iff (β : ℝ) :
    (∫ θ : ℝ in (0 : ℝ)..Real.pi,
      Real.log ((Real.sin β * Real.cos θ) ^ 2 + (Real.cos β * Real.sin θ) ^ 2) =
        -Real.pi * Real.log 2) ↔
      ∃ k : ℤ, β = Real.pi / 4 + Real.pi / 2 * (k : ℝ) := by
  constructor
  · intro heq
    let g : ℝ → ℝ := fun θ ↦ (Real.sin β * Real.cos θ) ^ 2 + (Real.cos β * Real.sin θ) ^ 2
    have hcont : Continuous g := by fun_prop
    have havg : (1 / (Real.pi - 0)) * (∫ θ in (0 : ℝ)..Real.pi, Real.log (g θ)) =
        Real.log ((1 / (Real.pi - 0)) * ∫ θ in (0 : ℝ)..Real.pi, g θ) := by
      dsimp [g]
      rw [heq, sub_zero, integral_sin_cos_sq_zero_pi β]
      have hhalf : 1 / Real.pi * (Real.pi / 2) = (2 : ℝ)⁻¹ := by
        field_simp [Real.pi_pos.ne']
      rw [hhalf, Real.log_inv]
      field_simp [Real.pi_pos.ne']
    have hae := (integral_log_eq_log_integral_average_iff Real.pi_pos (ae_pos_sin_cos_sq β)
      (hcont.intervalIntegrable 0 Real.pi) (intervalIntegrable_log_sin_cos_sq β)).mp havg
    have hm : (1 / (Real.pi - 0)) * (∫ θ in (0 : ℝ)..Real.pi, g θ) = 1 / 2 := by
      dsimp [g]
      rw [sub_zero, integral_sin_cos_sq_zero_pi β]
      field_simp [Real.pi_pos.ne']
    rw [hm] at hae
    have hpt : ∀ θ ∈ Ioc (0 : ℝ) Real.pi, g θ = 1 / 2 := by
      intro θ hθ
      by_contra hne
      have hopen : IsOpen {x : ℝ | g x ≠ 1 / 2} :=
        isOpen_ne_fun hcont continuous_const
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen θ hne
      let a := max (0 : ℝ) (θ - ε / 2)
      let b := θ
      have hab : a < b := max_lt hθ.1 (by linarith)
      have hsub_Ioc : Ioc a b ⊆ Ioc 0 Real.pi :=
        Ioc_subset_Ioc (le_max_left _ _) hθ.2
      have hsub_ne : Ioc a b ⊆ {x : ℝ | g x ≠ 1 / 2} := by
        intro x hx
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hx1 : θ - ε / 2 < x := (le_max_right 0 (θ - ε / 2)).trans_lt hx.1
        exact ⟨by linarith [hx.2], by linarith [hx.2]⟩
      have hvol_zero : volume (Ioc a b) = 0 := by
        have hnull : volume.restrict (Ioc 0 Real.pi) {x : ℝ | g x ≠ 1 / 2} = 0 :=
          ae_iff.mp hae
        rw [Measure.restrict_apply hopen.measurableSet] at hnull
        exact nonpos_iff_eq_zero.mp
          ((measure_mono (subset_inter hsub_ne hsub_Ioc)).trans hnull.le)
      rw [Real.volume_Ioc] at hvol_zero
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hvol_zero
    have hpi6 : g (Real.pi / 6) = 1 / 2 :=
      hpt (Real.pi / 6) ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hpi3 : g (Real.pi / 3) = 1 / 2 :=
      hpt (Real.pi / 3) ⟨by positivity, by linarith [Real.pi_pos]⟩
    dsimp [g] at hpi6 hpi3
    rw [Real.cos_pi_div_six, Real.sin_pi_div_six] at hpi6
    rw [Real.cos_pi_div_three, Real.sin_pi_div_three] at hpi3
    have hsq3 : (√3 / 2 : ℝ) ^ 2 = 3 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have h1 : Real.sin β ^ 2 * (3 / 4) + Real.cos β ^ 2 * (1 / 4) = 1 / 2 := by
      calc
        Real.sin β ^ 2 * (3 / 4) + Real.cos β ^ 2 * (1 / 4)
          = (Real.sin β * (√3 / 2)) ^ 2 + (Real.cos β * (1 / 2)) ^ 2 := by
            rw [mul_pow, mul_pow, hsq3]; norm_num
        _ = 1 / 2 := hpi6
    have h2 : Real.sin β ^ 2 * (1 / 4) + Real.cos β ^ 2 * (3 / 4) = 1 / 2 := by
      calc
        Real.sin β ^ 2 * (1 / 4) + Real.cos β ^ 2 * (3 / 4)
          = (Real.sin β * (1 / 2)) ^ 2 + (Real.cos β * (√3 / 2)) ^ 2 := by
            rw [mul_pow, mul_pow, hsq3]; norm_num
        _ = 1 / 2 := hpi3
    exact (sin_sq_eq_cos_sq_iff β).mp (by linarith)
  · intro hk
    have hsq : Real.sin β ^ 2 = Real.cos β ^ 2 := (sin_sq_eq_cos_sq_iff β).mpr hk
    have hhalf_β : Real.sin β ^ 2 = 1 / 2 ∧ Real.cos β ^ 2 = 1 / 2 := by
      have := Real.sin_sq_add_cos_sq β
      exact ⟨by linarith, by linarith⟩
    have hconst : ∀ θ : ℝ,
        (Real.sin β * Real.cos θ) ^ 2 + (Real.cos β * Real.sin θ) ^ 2 = (2 : ℝ)⁻¹ := by
      intro θ
      calc
        (Real.sin β * Real.cos θ) ^ 2 + (Real.cos β * Real.sin θ) ^ 2
          = Real.sin β ^ 2 * Real.cos θ ^ 2 + Real.cos β ^ 2 * Real.sin θ ^ 2 := by ring
        _ = (1 / 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
          rw [hhalf_β.1, hhalf_β.2]; ring
        _ = (2 : ℝ)⁻¹ := by rw [Real.cos_sq_add_sin_sq]; norm_num
    simp_rw [hconst, Real.log_inv, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring

/-! ### Complex Linear Factor Integral Bound -/

private lemma exists_angle_of_sq_add_sq_eq_one {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ α : ℝ, Real.cos α = x ∧ Real.sin α = y := by
  let z : ℂ := ⟨x, y⟩
  have hz : z ≠ 0 := by
    intro hz0
    have hx0 : x = 0 := congrArg Complex.re hz0
    have hy0 : y = 0 := congrArg Complex.im hz0
    rw [hx0, hy0] at h
    norm_num at h
  have hnorm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_mk]
    linarith
  refine ⟨Complex.arg z, ?_, ?_⟩
  · have := Complex.cos_arg hz
    rw [hnorm, div_one] at this
    exact this
  · have := Complex.sin_arg z
    rw [hnorm, div_one] at this
    exact this

/-- Integrability of $\log(\|\delta\cos\theta - \gamma\sin\theta\|^{-2})$ on $[0, \pi]$ for any
unit-normalized complex pair $(\gamma, \delta)$ satisfying $\|\gamma\|^2 + \|\delta\|^2 = 1$. -/
theorem intervalIntegrable_log_inv_norm_sq {γ δ : ℂ} (hnorm : ‖γ‖ ^ 2 + ‖δ‖ ^ 2 = 1) :
    IntervalIntegrable
      (fun θ : ℝ ↦ Real.log ((‖δ * (Real.cos θ : ℂ) - γ * (Real.sin θ : ℂ)‖ ^ 2)⁻¹))
      volume 0 Real.pi := by
  by_cases hzero : ∃ θ₀ : ℝ, δ * (Real.cos θ₀ : ℂ) - γ * (Real.sin θ₀ : ℂ) = 0
  · rcases hzero with ⟨θ₀, hθ₀⟩
    have heq : δ * (Real.cos θ₀ : ℂ) = γ * (Real.sin θ₀ : ℂ) := sub_eq_zero.mp hθ₀
    by_cases hc0 : Real.cos θ₀ = 0
    · have hs0 : Real.sin θ₀ ≠ 0 := by
        intro hs
        have := Real.sin_sq_add_cos_sq θ₀
        rw [hs, hc0] at this; norm_num at this
      have hγ0 : γ = 0 := by
        rw [hc0, Complex.ofReal_zero, mul_zero] at heq
        exact (mul_eq_zero.mp heq.symm).resolve_right (Complex.ofReal_ne_zero.mpr hs0)
      have hδ1 : ‖δ‖ ^ 2 = 1 := by simpa [hγ0] using hnorm
      refine (intervalIntegrable_log_inv_sin_sq_sub (Real.pi / 2)).congr fun θ _ ↦ ?_
      have hsc : Real.sin (θ - Real.pi / 2) ^ 2 = Real.cos θ ^ 2 := by
        rw [← neg_sub, Real.sin_neg, Real.sin_pi_div_two_sub]; ring
      rw [hγ0, zero_mul, sub_zero, norm_mul, mul_pow, hδ1, one_mul, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, hsc]
    · let u : ℂ := γ / (Real.cos θ₀ : ℂ)
      have hγu : γ = u * (Real.cos θ₀ : ℂ) :=
        (div_mul_cancel₀ γ (Complex.ofReal_ne_zero.mpr hc0)).symm
      have hδu : δ = u * (Real.sin θ₀ : ℂ) := by
        apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hc0)
        rw [heq, hγu]
        ring
      have hu1 : ‖u‖ ^ 2 = 1 := by
        have hn := hnorm
        rw [hγu, hδu, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hn
        calc
          ‖u‖ ^ 2 = ‖u‖ ^ 2 * (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) := by
            rw [Real.cos_sq_add_sin_sq, mul_one]
          _ = ‖u‖ ^ 2 * Real.cos θ₀ ^ 2 + ‖u‖ ^ 2 * Real.sin θ₀ ^ 2 := mul_add _ _ _
          _ = 1 := hn
      refine (intervalIntegrable_log_inv_sin_sq_sub θ₀).congr fun θ _ ↦ ?_
      have htrig : δ * (Real.cos θ : ℂ) - γ * (Real.sin θ : ℂ) =
          -u * (Real.sin (θ - θ₀) : ℂ) := by
        rw [hγu, hδu, Real.sin_sub, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
        ring
      rw [htrig, norm_mul, norm_neg, mul_pow, hu1, one_mul, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
  · push Not at hzero
    refine ContinuousOn.intervalIntegrable ?_
    intro θ _
    refine ContinuousWithinAt.log ?_ ?_
    · refine ContinuousWithinAt.inv₀ ?_ ?_
      · fun_prop
      · exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hzero θ))
    · exact inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hzero θ)))

private lemma ae_linear_trig_ne_zero {γ δ : ℂ} (hnorm : ‖γ‖ ^ 2 + ‖δ‖ ^ 2 = 1) :
    ∀ᵐ θ ∂volume.restrict (Ioc 0 Real.pi),
      δ * (Real.cos θ : ℂ) - γ * (Real.sin θ : ℂ) ≠ 0 := by
  by_cases hzero : ∃ θ₀ : ℝ, δ * (Real.cos θ₀ : ℂ) - γ * (Real.sin θ₀ : ℂ) = 0
  · rcases hzero with ⟨θ₀, hθ₀⟩
    have heq : δ * (Real.cos θ₀ : ℂ) = γ * (Real.sin θ₀ : ℂ) := sub_eq_zero.mp hθ₀
    have hfinite : Set.Finite
        {θ ∈ Ioc (0 : ℝ) Real.pi | δ * (Real.cos θ : ℂ) - γ * (Real.sin θ : ℂ) = 0} := by
      by_cases hc0 : Real.cos θ₀ = 0
      · have hs0 : Real.sin θ₀ ≠ 0 := by
          intro hs
          have := Real.sin_sq_add_cos_sq θ₀
          rw [hs, hc0] at this; norm_num at this
        have hγ0 : γ = 0 := by
          rw [hc0, Complex.ofReal_zero, mul_zero] at heq
          exact (mul_eq_zero.mp heq.symm).resolve_right (Complex.ofReal_ne_zero.mpr hs0)
        have hδ_ne : δ ≠ 0 := by
          intro hδ0
          rw [hγ0, hδ0] at hnorm; norm_num at hnorm
        refine ({Real.pi / 2} : Set ℝ).toFinite.subset ?_
        rintro θ ⟨hθ, hz⟩
        rw [hγ0, zero_mul, sub_zero, mul_eq_zero] at hz
        have hcos0 : Real.cos θ = 0 :=
          Complex.ofReal_eq_zero.mp (hz.resolve_left hδ_ne)
        by_contra hne
        rcases lt_or_gt_of_ne hne with h1 | h2
        · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], h1⟩).ne' hcos0
        · have hneg : Real.cos θ < 0 := by
            have hsub : Real.cos θ = -Real.cos (Real.pi - θ) := by simp [Real.cos_pi_sub]
            have hpos : 0 < Real.cos (Real.pi - θ) :=
              Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.2, Real.pi_pos], by linarith⟩
            linarith
          exact hneg.ne hcos0
      · let u : ℂ := γ / (Real.cos θ₀ : ℂ)
        have hγu : γ = u * (Real.cos θ₀ : ℂ) :=
          (div_mul_cancel₀ γ (Complex.ofReal_ne_zero.mpr hc0)).symm
        have hδu : δ = u * (Real.sin θ₀ : ℂ) := by
          apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hc0)
          rw [heq, hγu]; ring
        have hu_ne : u ≠ 0 := by
          intro hu0
          rw [hγu, hδu, hu0] at hnorm
          norm_num at hnorm
        let k₀ : ℤ := ⌊θ₀ / Real.pi⌋
        refine ({θ₀ - (k₀ : ℝ) * Real.pi,
          θ₀ - ((k₀ - 1 : ℤ) : ℝ) * Real.pi} : Set ℝ).toFinite.subset ?_
        rintro θ ⟨hθ, hz⟩
        have htrig : δ * (Real.cos θ : ℂ) - γ * (Real.sin θ : ℂ) =
            -u * (Real.sin (θ - θ₀) : ℂ) := by
          rw [hγu, hδu, Real.sin_sub, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
          ring
        rw [htrig, mul_eq_zero, neg_eq_zero] at hz
        have hsin0 : Real.sin (θ - θ₀) = 0 :=
          Complex.ofReal_eq_zero.mp (hz.resolve_left hu_ne)
        rw [Real.sin_eq_zero_iff] at hsin0
        rcases hsin0 with ⟨m, hm⟩
        let n : ℤ := -m
        have hθ_eq : θ = θ₀ - (n : ℝ) * Real.pi := by
          dsimp [n]; push_cast; linarith
        have hn1 : θ₀ / Real.pi - 1 ≤ (n : ℝ) := by
          have := hθ.2
          rw [hθ_eq, sub_le_iff_le_add] at this
          rw [sub_le_iff_le_add, div_le_iff₀ Real.pi_pos]
          linarith
        have hn2 : (n : ℝ) < θ₀ / Real.pi := by
          have := hθ.1
          rw [hθ_eq] at this
          rw [lt_div_iff₀ Real.pi_pos]
          linarith
        have hfloor1 : (n : ℝ) < ((k₀ + 1 : ℤ) : ℝ) := by
          rw [Int.cast_add, Int.cast_one]
          exact hn2.trans (Int.lt_floor_add_one _)
        have hfloor2 : ((k₀ - 1 : ℤ) : ℝ) ≤ (n : ℝ) := by
          rw [Int.cast_sub, Int.cast_one]
          have := Int.floor_le (θ₀ / Real.pi)
          linarith
        have hn_int1 : n < k₀ + 1 := Int.cast_lt.mp hfloor1
        have hn_int2 : k₀ - 1 ≤ n := Int.cast_le.mp hfloor2
        have hn_cases : n = k₀ ∨ n = k₀ - 1 := by omega
        simp only [mem_insert_iff, mem_singleton_iff]
        rcases hn_cases with hnk | hnk
        · left; rw [← hnk]; exact hθ_eq
        · right; rw [← hnk]; exact hθ_eq
    let Z : Set ℝ :=
      {θ ∈ Ioc (0 : ℝ) Real.pi | δ * (Real.cos θ : ℂ) - γ * (Real.sin θ : ℂ) = 0}
    have hZ_null : volume Z = 0 := hfinite.measure_zero volume
    have haeZ : ∀ᵐ θ ∂volume, θ ∉ Z := compl_mem_ae_iff.mpr hZ_null
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [haeZ] with θ hnot hθ hz
    exact hnot ⟨hθ, hz⟩
  · push Not at hzero
    exact Filter.Eventually.of_forall hzero

/-- Lower bound
$\pi \log 2 \le \int_0^\pi \log(\|\delta\cos\theta - \gamma\sin\theta\|^{-2})\,d\theta$
for any $\gamma, \delta \in \mathbb{C}$ satisfying $\|\gamma\|^2 + \|\delta\|^2 = 1$. -/
theorem pi_mul_log_two_le_integral_log_inv_norm_sq {γ δ : ℂ} (hnorm : ‖γ‖ ^ 2 + ‖δ‖ ^ 2 = 1) :
    Real.pi * Real.log 2 ≤
      ∫ θ : ℝ in (0 : ℝ)..Real.pi,
        Real.log ((‖δ * (Real.cos θ : ℂ) - γ * (Real.sin θ : ℂ)‖ ^ 2)⁻¹) := by
  obtain ⟨β, hcosβ, hsinβ⟩ := exists_angle_of_sq_add_sq_eq_one hnorm
  let f : ℝ → ℝ := fun θ ↦ Real.log ((‖δ * (Real.cos θ : ℂ) - γ * (Real.sin θ : ℂ)‖ ^ 2)⁻¹)
  have hf_int : IntervalIntegrable f volume 0 Real.pi :=
    intervalIntegrable_log_inv_norm_sq hnorm
  have hf_refl_int : IntervalIntegrable (fun θ ↦ f (Real.pi - θ)) volume 0 Real.pi := by
    have h := (hf_int.comp_sub_left Real.pi).symm
    rwa [sub_self, sub_zero] at h
  have hreflect : ∫ θ : ℝ in (0 : ℝ)..Real.pi, f (Real.pi - θ) =
      ∫ θ : ℝ in (0 : ℝ)..Real.pi, f θ := by
    simp [intervalIntegral.integral_comp_sub_left f Real.pi]
  have hsum : 2 * (∫ θ : ℝ in (0 : ℝ)..Real.pi, f θ) =
      ∫ θ : ℝ in (0 : ℝ)..Real.pi, (f θ + f (Real.pi - θ)) := by
    rw [intervalIntegral.integral_add hf_int hf_refl_int, hreflect]
    ring
  let bnd : ℝ → ℝ := fun θ ↦
    -2 * Real.log ((Real.sin β * Real.cos θ) ^ 2 + (Real.cos β * Real.sin θ) ^ 2)
  have hbnd_int : IntervalIntegrable bnd volume 0 Real.pi :=
    (intervalIntegrable_log_sin_cos_sq β).const_mul (-2)
  have hnorm_symm : ‖γ‖ ^ 2 + ‖-δ‖ ^ 2 = 1 := by simpa using hnorm
  have hae1 := ae_linear_trig_ne_zero hnorm
  have hae2 := ae_linear_trig_ne_zero hnorm_symm
  have hae_le : bnd ≤ᵐ[volume.restrict (Ioc 0 Real.pi)] fun θ ↦ f θ + f (Real.pi - θ) := by
    filter_upwards [hae1, hae2] with θ h1 h2
    have h2' : δ * (Real.cos (Real.pi - θ) : ℂ) - γ * (Real.sin (Real.pi - θ) : ℂ) ≠ 0 := by
      rw [Real.cos_pi_sub, Real.sin_pi_sub, Complex.ofReal_neg, mul_neg]
      simpa [neg_mul] using h2
    have hn1 : 0 < ‖δ * (Real.cos θ : ℂ) - γ * (Real.sin θ : ℂ)‖ := norm_pos_iff.mpr h1
    have hn2 : 0 < ‖δ * (Real.cos (Real.pi - θ) : ℂ) - γ * (Real.sin (Real.pi - θ) : ℂ)‖ :=
      norm_pos_iff.mpr h2'
    have hprod_le : ‖δ * (Real.cos θ : ℂ) - γ * (Real.sin θ : ℂ)‖ *
        ‖δ * (Real.cos (Real.pi - θ) : ℂ) - γ * (Real.sin (Real.pi - θ) : ℂ)‖ ≤
          (Real.sin β * Real.cos θ) ^ 2 + (Real.cos β * Real.sin θ) ^ 2 := by
      rw [← norm_mul]
      have halg : (δ * (Real.cos θ : ℂ) - γ * (Real.sin θ : ℂ)) *
          (δ * (Real.cos (Real.pi - θ) : ℂ) - γ * (Real.sin (Real.pi - θ) : ℂ)) =
            -((δ * (Real.cos θ : ℂ)) ^ 2 - (γ * (Real.sin θ : ℂ)) ^ 2) := by
        rw [Real.cos_pi_sub, Real.sin_pi_sub, Complex.ofReal_neg]
        ring
      rw [halg, norm_neg]
      calc
        ‖(δ * (Real.cos θ : ℂ)) ^ 2 - (γ * (Real.sin θ : ℂ)) ^ 2‖
          ≤ ‖(δ * (Real.cos θ : ℂ)) ^ 2‖ + ‖(γ * (Real.sin θ : ℂ)) ^ 2‖ := norm_sub_le _ _
        _ = (‖δ‖ * |Real.cos θ|) ^ 2 + (‖γ‖ * |Real.sin θ|) ^ 2 := by
          rw [norm_pow, norm_pow, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
        _ = (Real.sin β * Real.cos θ) ^ 2 + (Real.cos β * Real.sin θ) ^ 2 := by
          rw [hcosβ, hsinβ, mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]
    have hlog_le := Real.log_le_log (mul_pos hn1 hn2) hprod_le
    rw [Real.log_mul hn1.ne' hn2.ne'] at hlog_le
    dsimp [bnd, f]
    rw [Real.log_inv, Real.log_inv, Real.log_pow, Real.log_pow, Nat.cast_ofNat]
    linarith
  have hint_le : ∫ θ : ℝ in (0 : ℝ)..Real.pi, bnd θ ≤
      ∫ θ : ℝ in (0 : ℝ)..Real.pi, (f θ + f (Real.pi - θ)) := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_of_le Real.pi_pos.le]
    exact integral_mono_ae
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp hbnd_int)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp (hf_int.add hf_refl_int))
      hae_le
  have hbnd_ge : 2 * (Real.pi * Real.log 2) ≤ ∫ θ : ℝ in (0 : ℝ)..Real.pi, bnd θ := by
    dsimp [bnd]
    rw [intervalIntegral.integral_const_mul]
    have hle := integral_log_sin_cos_sq_le β
    linarith
  linarith

/-! ### Cyclotomic Sine Product Identity -/

private lemma exp_sub_exp_neg_mul_I (x : ℝ) :
    Complex.exp (↑x * Complex.I) - Complex.exp (-(↑x * Complex.I)) =
      2 * Complex.I * (Real.sin x : ℂ) := by
  have h1 : Complex.exp (↑x * Complex.I) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have h2 : Complex.exp (-(↑x * Complex.I)) =
      (Real.cos x : ℂ) - (Real.sin x : ℂ) * Complex.I := by
    have hneg : -(↑x * Complex.I) = ↑(-x) * Complex.I := by push_cast; ring
    rw [hneg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  rw [h1, h2]
  ring

/-- Cyclotomic sine product identity: for every integer $r \ge 1$ and $\theta \in \mathbb{R}$,
$\sin(r\theta) = 2^{r - 1} \prod_{k = 1}^r \sin(k\pi/r - \theta)$. -/
theorem sin_nat_mul_eq_pow_mul_prod {r : ℕ} (hr : 1 ≤ r) (θ : ℝ) :
    Real.sin ((r : ℝ) * θ) =
      (2 : ℝ) ^ (r - 1) * ∏ k ∈ Finset.Icc 1 r, Real.sin ((k : ℝ) * Real.pi / (r : ℝ) - θ) := by
  have hr0 : r ≠ 0 := Nat.pos_iff_ne_zero.mp hr
  have hr_pos : 0 < r := hr
  let ζ : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / (r : ℂ))
  have hζ : IsPrimitiveRoot ζ r := Complex.isPrimitiveRoot_exp r hr0
  have hpoly := X_pow_sub_C_eq_prod hζ hr_pos (one_pow r)
  let w : ℂ := Complex.exp (2 * ↑θ * Complex.I)
  have heval := congrArg (Polynomial.eval w) hpoly
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_prod, mul_one] at heval
  have hw_pow : w ^ r - 1 =
      (2 * Complex.I) * Complex.exp (↑((r : ℝ) * θ) * Complex.I) *
        (Real.sin ((r : ℝ) * θ) : ℂ) := by
    dsimp [w]
    rw [← Complex.exp_nat_mul]
    have h1 : (r : ℂ) * (2 * ↑θ * Complex.I) =
        ((2 : ℕ) : ℂ) * (↑((r : ℝ) * θ) * Complex.I) := by
      push_cast; ring
    have h2 : ↑((r : ℝ) * θ) * Complex.I + -(↑((r : ℝ) * θ) * Complex.I) = 0 :=
      add_neg_cancel _
    rw [h1, Complex.exp_nat_mul]
    calc
      Complex.exp (↑((r : ℝ) * θ) * Complex.I) ^ 2 - 1
        = Complex.exp (↑((r : ℝ) * θ) * Complex.I) *
            (Complex.exp (↑((r : ℝ) * θ) * Complex.I) -
              Complex.exp (-(↑((r : ℝ) * θ) * Complex.I))) := by
          rw [mul_sub, ← sq, ← Complex.exp_add, h2, Complex.exp_zero]
      _ = (2 * Complex.I) * Complex.exp (↑((r : ℝ) * θ) * Complex.I) *
            (Real.sin ((r : ℝ) * θ) : ℂ) := by
          rw [exp_sub_exp_neg_mul_I]
          ring
  have hrange_eq_Icc : ∏ k ∈ Finset.range r, (w - ζ ^ k) =
      ∏ k ∈ Finset.Icc 1 r, (w - ζ ^ k) := by
    have h1 : Finset.range r = insert 0 (Finset.Icc 1 (r - 1)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have h2 : Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [h1, h2, Finset.prod_insert (by simp), Finset.prod_insert (by simp; omega)]
    rw [pow_zero, hζ.pow_eq_one]
  have hfactor : ∀ k : ℕ, w - ζ ^ k =
      (-2 * Complex.I) * Complex.exp (↑(θ + (k : ℝ) * Real.pi / (r : ℝ)) * Complex.I) *
        (Real.sin ((k : ℝ) * Real.pi / (r : ℝ) - θ) : ℂ) := by
    intro k
    dsimp [w, ζ]
    rw [← Complex.exp_nat_mul]
    set α : ℝ := (k : ℝ) * Real.pi / (r : ℝ)
    have hexp_w : 2 * (θ : ℂ) * Complex.I =
        (↑(θ + α) * Complex.I) + (-(↑(α - θ) * Complex.I)) := by
      push_cast; ring
    have hexp_ζ : (k : ℂ) * (2 * ↑Real.pi * Complex.I / (r : ℂ)) =
        (↑(θ + α) * Complex.I) + (↑(α - θ) * Complex.I) := by
      dsimp [α]; push_cast; ring
    rw [hexp_w, hexp_ζ, Complex.exp_add, Complex.exp_add]
    calc
      Complex.exp (↑(θ + α) * Complex.I) * Complex.exp (-(↑(α - θ) * Complex.I)) -
          Complex.exp (↑(θ + α) * Complex.I) * Complex.exp (↑(α - θ) * Complex.I)
        = -Complex.exp (↑(θ + α) * Complex.I) *
            (Complex.exp (↑(α - θ) * Complex.I) - Complex.exp (-(↑(α - θ) * Complex.I))) := by
          ring
      _ = (-2 * Complex.I) * Complex.exp (↑(θ + α) * Complex.I) * (Real.sin (α - θ) : ℂ) := by
          rw [exp_sub_exp_neg_mul_I]
          ring
  rw [hrange_eq_Icc] at heval
  simp_rw [hfactor] at heval
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Nat.card_Icc, Nat.add_sub_cancel, ← Complex.exp_sum] at heval
  have hsum_exp : ∑ x ∈ Finset.Icc 1 r, (↑(θ + (x : ℝ) * Real.pi / (r : ℝ)) * Complex.I) =
      ↑((r : ℝ) * θ) * Complex.I + ((r + 1 : ℕ) : ℂ) * (↑Real.pi / 2 * Complex.I) := by
    have hsum_nat : (∑ x ∈ Finset.Icc 1 r, (x : ℝ)) = (r : ℝ) * ((r : ℝ) + 1) / 2 := by
      have hrange : insert 0 (Finset.Icc 1 r) = Finset.range (r + 1) := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_range]
        omega
      have hnat : (∑ x ∈ Finset.Icc 1 r, x) * 2 = r * (r + 1) := by
        have h := Finset.sum_range_id_mul_two (r + 1)
        rw [Nat.add_sub_cancel, ← hrange, Finset.sum_insert (by simp), zero_add] at h
        linarith
      have hcast : (∑ x ∈ Finset.Icc 1 r, (x : ℝ)) * 2 = (r : ℝ) * ((r : ℝ) + 1) := by
        have := congrArg (Nat.cast (R := ℝ)) hnat
        push_cast at this
        exact this
      linarith
    have hsplit : ∑ x ∈ Finset.Icc 1 r, (↑(θ + (x : ℝ) * Real.pi / (r : ℝ)) * Complex.I) =
        (↑(∑ x ∈ Finset.Icc 1 r, (θ + (x : ℝ) * Real.pi / (r : ℝ))) : ℂ) * Complex.I := by
      rw [Complex.ofReal_sum, Finset.sum_mul]
    rw [hsplit]
    have hr_real_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr0
    have hreal_sum : ∑ x ∈ Finset.Icc 1 r, (θ + (x : ℝ) * Real.pi / (r : ℝ)) =
        (r : ℝ) * θ + ((r : ℝ) + 1) * (Real.pi / 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      have hfactor_sum : ∑ x ∈ Finset.Icc 1 r, (x : ℝ) * Real.pi / (r : ℝ) =
          (∑ x ∈ Finset.Icc 1 r, (x : ℝ)) * (Real.pi / (r : ℝ)) := by
        simp_rw [mul_div_assoc]
        rw [← Finset.sum_mul]
      rw [hfactor_sum, hsum_nat]
      field_simp [hr_real_ne]
    rw [hreal_sum]
    push_cast
    ring
  rw [hsum_exp, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I] at heval
  have hphase : (-2 * Complex.I) ^ r *
      (Complex.exp (↑((r : ℝ) * θ) * Complex.I) * Complex.I ^ (r + 1)) =
        (2 * Complex.I) * Complex.exp (↑((r : ℝ) * θ) * Complex.I) * ((2 : ℂ) ^ (r - 1)) := by
    have hI : (-Complex.I) ^ r * Complex.I ^ (r + 1) = Complex.I := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]
      have h1 : -Complex.I * Complex.I = 1 := by simp [Complex.I_mul_I]
      rw [h1, one_pow, one_mul]
    have h2pow : (2 : ℂ) ^ r = 2 * (2 : ℂ) ^ (r - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
    calc
      (-2 * Complex.I) ^ r * (Complex.exp (↑((r : ℝ) * θ) * Complex.I) * Complex.I ^ (r + 1))
        = (2 : ℂ) ^ r * ((-Complex.I) ^ r * Complex.I ^ (r + 1)) *
            Complex.exp (↑((r : ℝ) * θ) * Complex.I) := by
          rw [show -2 * Complex.I = (2 : ℂ) * (-Complex.I) by ring, mul_pow]
          ring
      _ = (2 * Complex.I) * Complex.exp (↑((r : ℝ) * θ) * Complex.I) * ((2 : ℂ) ^ (r - 1)) := by
          rw [hI, h2pow]; ring
  rw [hw_pow, hphase] at heval
  have hunit_ne : (2 * Complex.I) * Complex.exp (↑((r : ℝ) * θ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.exp_ne_zero _)
  have hcanc := mul_left_cancel₀ hunit_ne (by
    calc
      2 * Complex.I * Complex.exp (↑((r : ℝ) * θ) * Complex.I) * (Real.sin ((r : ℝ) * θ) : ℂ)
        = 2 * Complex.I * Complex.exp (↑((r : ℝ) * θ) * Complex.I) * (2 : ℂ) ^ (r - 1) *
            ∏ x ∈ Finset.Icc 1 r, (Real.sin ((x : ℝ) * Real.pi / (r : ℝ) - θ) : ℂ) := heval
      _ = 2 * Complex.I * Complex.exp (↑((r : ℝ) * θ) * Complex.I) *
            ((2 : ℂ) ^ (r - 1) *
              ∏ x ∈ Finset.Icc 1 r, (Real.sin ((x : ℝ) * Real.pi / (r : ℝ) - θ) : ℂ)) :=
        mul_assoc _ _ _)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_prod]
  exact hcanc

/-- Absolute-value form of the cyclotomic sine product identity: for $r \ge 1$ and
$\theta \in \mathbb{R}$,
$\left|\prod_{k = 1}^r \sin(\theta - k\pi/r)\right| = 2^{-(r - 1)} |\sin(r\theta)|$. -/
theorem abs_prod_sin_sub_pi_div_eq {r : ℕ} (hr : 1 ≤ r) (θ : ℝ) :
    |∏ k ∈ Finset.Icc 1 r, Real.sin (θ - (k : ℝ) * Real.pi / (r : ℝ))| =
      (2 : ℝ) ^ (-((r : ℝ) - 1)) * |Real.sin ((r : ℝ) * θ)| := by
  have hprod_abs : |∏ k ∈ Finset.Icc 1 r, Real.sin (θ - (k : ℝ) * Real.pi / (r : ℝ))| =
      |∏ k ∈ Finset.Icc 1 r, Real.sin ((k : ℝ) * Real.pi / (r : ℝ) - θ)| := by
    rw [Finset.abs_prod, Finset.abs_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← neg_sub, Real.sin_neg, abs_neg]
  rw [hprod_abs, sin_nat_mul_eq_pow_mul_prod hr θ, abs_mul,
    abs_of_pos (pow_pos (zero_lt_two' ℝ) _), ← mul_assoc]
  have hr_sub : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub hr, Nat.cast_one]
  rw [← Real.rpow_natCast (2 : ℝ) (r - 1), hr_sub, ← Real.rpow_add zero_lt_two,
    neg_add_cancel, Real.rpow_zero, one_mul]

end Papers.arxiv_2212_08752
