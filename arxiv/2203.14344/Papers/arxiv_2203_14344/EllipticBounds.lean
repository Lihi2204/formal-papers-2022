module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. M. Sitnik, "On generalizations of
   discrete and integral Cauchy-Bunyakovskii inequalities by the method of mean values. Some
   applications", arXiv:2203.14344 (v1), https://arxiv.org/abs/2203.14344. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2203_14344.IterativeCB
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Hypergeometric
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Asymptotic

/-!
# Complete Elliptic Integral Representations, Asymptotics, and Iterative Bounds

This module formalizes the second and third parts of Section 5.3 of S. M. Sitnik's paper
`arXiv:2203.14344v1` under standard Lean axioms: integral, hypergeometric, asymptotic, and
elementary AM–GM bounds for the complete elliptic integral of the first kind
`TauCeti.Real.legendreK`, the master rational–radical integral, the three-step iterative
two-sided bounds for `TauCeti.Real.legendreK` (Theorem 13, ), and counterexamples
to the printed `o(1 - x)` remainder in `\eqref{Leg2}` and misprinted formulas in `\eqref{Leg3}`.

## Main declarations

* `Papers.arxiv_2203_14344.legendreK_eq_jacobi_integral`,
  `Papers.arxiv_2203_14344.legendreK_eq_gauss_hypergeometric`,
  `Papers.arxiv_2203_14344.tendsto_legendreK_sub_asymptotic`,
  `Papers.arxiv_2203_14344.isLittleO_legendreK_sub_asymptotic`,
  `Papers.arxiv_2203_14344.legendreK_sub_asymptotic_not_isLittleO`,
  `Papers.arxiv_2203_14344.legendreK_ge_am_gm_log`: Jacobi representation `\eqref{Leg1}`, Gauss
  hypergeometric identity, asymptotic `\eqref{Leg2}` (with `IsLittleO` form and disproof of the
  printed `o(1 - x)` remainder), and AM–GM lower bound.
* `Papers.arxiv_2203_14344.ellipticMasterVal`,
  `Papers.arxiv_2203_14344.elliptic_master_integral`,
  `Papers.arxiv_2203_14344.legendreK_eq_split_integral`,
  `Papers.arxiv_2203_14344.legendreK_iterative_bounds`: master integral, splitting of `K(x)`,
  closed forms `ellipticL0`–`ellipticG2`, Theorem 13 (`\eqref{Leg3}`), and counterexamples at
  `x = 1/2` to the misprinted formulas `paperEllipticG1`, `paperEllipticL2`, `paperEllipticG2`.

## Source correspondence

* `arxivKB.tex` (`arXiv:2203.14344v1`, Section 5.3, lines
  1217–1328):
  * Complete elliptic integral formulas (`\eqref{Leg1}`, `\eqref{Leg2}`, AM–GM bound, lines
    1217–1261).
  * Splitting and Theorem 13 (`\eqref{Leg3}`, lines 1263–1325).

## Formalization notes

* In `\eqref{Leg2}`, the printed `o(1 - x)` remainder is false because the true error has leading
  order `(1/4) * (1 - x) * log (1 / (1 - x))` (`legendreK_sub_asymptotic_not_isLittleO`); the
  sharp `o(1)` limit is proved in `tendsto_legendreK_sub_asymptotic` and
  `isLittleO_legendreK_sub_asymptotic`.
* In Theorem 13 (`\eqref{Leg3}`), the printed expressions for `G_1`, `L_2`, and `G_2` contain
  algebraic and labeling errors refuted at `x = 1/2` (`paperEllipticG1_gt_G0_half`,
  `paperEllipticL2_gt_G0_half`, `paperEllipticG2_lt_L0_half`); the repaired exact expressions
  `ellipticL0`–`ellipticG2` satisfy Theorem 13 (`legendreK_iterative_bounds`).
-/

public section

open Asymptotics Filter Real Set MeasureTheory
open scoped Topology Interval

namespace Papers.arxiv_2203_14344

/-! ### Complete Elliptic Integral `TauCeti.Real.legendreK`: Representations and Bounds -/

section EllipticBasic

private lemma jacobi_subst_aux {x : ℝ} (hx2 : x ^ 2 < 1) :
    IntegrableOn (fun t : ℝ ↦ 1 / Real.sqrt ((1 - t ^ 2) * (1 - x ^ 2 * t ^ 2)))
      (Ioo 0 1) volume ∧
    (∫ t in Ioo (0 : ℝ) 1, 1 / Real.sqrt ((1 - t ^ 2) * (1 - x ^ 2 * t ^ 2))) =
      TauCeti.Real.legendreK x := by
  let g : ℝ → ℝ := fun t ↦ 1 / Real.sqrt ((1 - t ^ 2) * (1 - x ^ 2 * t ^ 2))
  have hsin_img : Real.sin '' Ioo (0 : ℝ) (Real.pi / 2) = Ioo 0 1 := by
    ext t
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      exact ⟨Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2]),
        by simpa [Real.sin_pi_div_two] using
          Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos, hθ.1], hθ.2.le⟩
            ⟨by linarith [Real.pi_pos], le_rfl⟩ hθ.2⟩
    · intro ht
      refine ⟨Real.arcsin t, ⟨Real.arcsin_pos.mpr ht.1, ?_⟩,
        Real.sin_arcsin (by linarith [ht.1]) ht.2.le⟩
      rw [← Real.arcsin_one]
      exact Real.strictMonoOn_arcsin ⟨by linarith [ht.1], ht.2.le⟩ ⟨by norm_num, le_rfl⟩ ht.2
  have hsin_sub : Ioo (0 : ℝ) (Real.pi / 2) ⊆ Icc (-(Real.pi / 2)) (Real.pi / 2) := fun θ hθ ↦
    ⟨by linarith [Real.pi_pos, hθ.1], hθ.2.le⟩
  have hsin_inj : InjOn Real.sin (Ioo (0 : ℝ) (Real.pi / 2)) :=
    Real.strictMonoOn_sin.injOn.mono hsin_sub
  have hsin_deriv : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt Real.sin (Real.cos θ) (Ioo 0 (Real.pi / 2)) θ :=
    fun θ _ ↦ (Real.hasDerivAt_sin θ).hasDerivWithinAt
  have hcongr : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2),
      |Real.cos θ| • g (Real.sin θ) = (1 - x ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) := by
    intro θ hθ
    have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
    have h1ms : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    have hrad : 0 < 1 - x ^ 2 * Real.sin θ ^ 2 := by nlinarith [Real.sin_sq_le_one θ, sq_nonneg x]
    dsimp only [g]
    rw [smul_eq_mul, abs_of_pos hcos, h1ms, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcos.le,
      TauCeti.Real.legendreF_integrand_eq_inv_sqrt, inv_eq_one_div]
    field_simp [hcos.ne', (Real.sqrt_pos.mpr hrad).ne']
  have hint_θ : IntegrableOn (fun θ : ℝ ↦ (1 - x ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ))
      (Ioo 0 (Real.pi / 2)) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp
      (TauCeti.Real.intervalIntegrable_legendreF_integrand hx2 0 (Real.pi / 2))).congr_set_ae
      Ioo_ae_eq_Ioc
  refine ⟨?_, ?_⟩
  · rw [← hsin_img, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      hsin_deriv hsin_inj]
    exact hint_θ.congr_fun (fun θ hθ ↦ (hcongr θ hθ).symm) measurableSet_Ioo
  · rw [TauCeti.Real.legendreK_def, TauCeti.Real.legendreF_def,
      intervalIntegral.integral_of_le (by positivity), ← setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← hsin_img,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hsin_deriv hsin_inj g]
    exact setIntegral_congr_fun measurableSet_Ioo hcongr

private lemma ae_mem_Ioo_Ioc : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), t ∈ Ioo (0 : ℝ) 1 := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact ae_restrict_mem measurableSet_Ioo

private lemma intervalIntegral_congr_Ioo {f g : ℝ → ℝ} (h : ∀ t ∈ Ioo (0 : ℝ) 1, f t = g t) :
    (∫ t in (0 : ℝ)..1, f t) = ∫ t in (0 : ℝ)..1, g t := by
  simp only [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioo h

/-- Jacobi integral representation of `TauCeti.Real.legendreK` for `0 ≤ x < 1`. -/
theorem legendreK_eq_jacobi_integral {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    TauCeti.Real.legendreK x =
      ∫ t in (0 : ℝ)..1, 1 / Real.sqrt ((1 - t ^ 2) * (1 - x ^ 2 * t ^ 2)) := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact (jacobi_subst_aux (by nlinarith)).2.symm

/-- Gauss hypergeometric representation of `TauCeti.Real.legendreK` for `0 ≤ x < 1`. -/
theorem legendreK_eq_gauss_hypergeometric {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    TauCeti.Real.legendreK x = Real.pi / 2 * ₂F₁ (1 / 2 : ℝ) (1 / 2) 1 (x ^ 2) :=
  TauCeti.Real.legendreK_eq_ordinaryHypergeometric (by nlinarith)

/-- Logarithmic singularity asymptotic of `TauCeti.Real.legendreK` as `x → 1⁻`:
`K(x) - ((1/2) * log (1 / (1 - x)) + (3/2) * log 2) → 0`. -/
theorem tendsto_legendreK_sub_asymptotic :
    Tendsto (fun x : ℝ ↦ TauCeti.Real.legendreK x -
      ((1 / 2) * Real.log (1 / (1 - x)) + (3 / 2) * Real.log 2)) (𝓝[<] 1) (𝓝 0) := by
  have h2 : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * (Real.log 2 - Real.log (1 + x)))
      (𝓝[<] 1) (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (Real.log 2 - Real.log (1 + x))) 1 :=
      continuousAt_const.mul (continuousAt_const.sub
        ((continuousAt_const.add continuousAt_id).log (by norm_num)))
    exact (by norm_num : (1 / 2 : ℝ) * (Real.log 2 - Real.log (1 + (1 : ℝ))) = 0) ▸
      hcont.continuousWithinAt.tendsto
  have hsum := TauCeti.Real.tendsto_legendreK_sub_log_nhdsLT_one.add h2
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  have h1mx : 0 < 1 - x := sub_pos.mpr hx.2
  have h1px : 0 < 1 + x := by linarith [hx.1]
  have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  rw [Real.log_div (by norm_num) (Real.sqrt_pos.mpr h1mx2).ne', Real.log_sqrt h1mx2.le,
    show 1 - x ^ 2 = (1 - x) * (1 + x) by ring, Real.log_mul h1mx.ne' h1px.ne',
    Real.log_div one_ne_zero h1mx.ne', Real.log_one, h4]
  ring

/-- `IsLittleO` formulation of the logarithmic singularity asymptotic of `TauCeti.Real.legendreK`
as `x → 1⁻`: `K(x) - ((1/2) * log (1 / (1 - x)) + (3/2) * log 2) = o(1)`. -/
theorem isLittleO_legendreK_sub_asymptotic :
    (fun x : ℝ ↦ TauCeti.Real.legendreK x -
      ((1 / 2) * Real.log (1 / (1 - x)) + (3 / 2) * Real.log 2)) =o[𝓝[<] 1]
      (fun _ : ℝ ↦ (1 : ℝ)) :=
  Asymptotics.isLittleO_iff.mpr fun _ hc ↦
    ((Metric.tendsto_nhds.mp tendsto_legendreK_sub_asymptotic) _ hc).mono fun _ hx ↦ by
      simpa [Real.norm_eq_abs, dist_zero_right] using hx.le

/-- Elementary AM–GM lower bound for `TauCeti.Real.legendreK` on `[0, 1)`:
`√(1 / (2 * (1 + k^2))) * log ((1 + √((1 + k^2) / 2)) / (1 - √((1 + k^2) / 2))) ≤ K(k)`. -/
theorem legendreK_ge_am_gm_log {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    Real.sqrt (1 / (2 * (1 + k ^ 2))) *
      Real.log ((1 + Real.sqrt ((1 + k ^ 2) / 2)) / (1 - Real.sqrt ((1 + k ^ 2) / 2))) ≤
      TauCeti.Real.legendreK k := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have h1pk2 : 0 < 1 + k ^ 2 := by positivity
  set c : ℝ := Real.sqrt ((1 + k ^ 2) / 2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc_sq : c ^ 2 = (1 + k ^ 2) / 2 := Real.sq_sqrt (by positivity)
  have hc_lt1 : c < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith)
  have h2sub_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 2 - (1 + k ^ 2) * t ^ 2 := fun t ht ↦ by
    nlinarith [ht.1, ht.2, mul_le_mul_of_nonneg_left ht.2 ht.1]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ (1 / (2 * c)) * Real.log ((1 + c * s) / (1 - c * s)))
        (2 / (2 - (1 + k ^ 2) * t ^ 2)) t := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    have hp : 0 < 1 + c * t := by nlinarith [ht.1, ht.2]
    have hm : 0 < 1 - c * t := by nlinarith [ht.1, ht.2]
    have h1 : HasDerivAt (fun s ↦ 1 + c * s) c t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id t).const_mul c)
    have h2 : HasDerivAt (fun s ↦ 1 - c * s) (-c) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).const_mul c)
    convert ((h1.fun_div h2 hm.ne').log (div_pos hp hm).ne').const_mul (1 / (2 * c)) using 1
    have hne : 2 - (1 + k ^ 2) * t ^ 2 ≠ 0 := (h2sub_pos t ht).ne'
    have hdiff : (1 - t * c) * (1 + t * c) = (2 - (1 + k ^ 2) * t ^ 2) / 2 := by
      calc (1 - t * c) * (1 + t * c) = 1 - c ^ 2 * t ^ 2 := by ring
        _ = 1 - (1 + k ^ 2) / 2 * t ^ 2 := by rw [hc_sq]
        _ = (2 - (1 + k ^ 2) * t ^ 2) / 2 := by ring
    field_simp [hc_pos.ne', hp.ne', hm.ne', hne]; rw [hdiff]; field_simp [hne]; ring
  have hcont : ContinuousOn (fun t : ℝ ↦ 2 / (2 - (1 + k ^ 2) * t ^ 2)) (Icc 0 1) :=
    continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul
      (continuousOn_id.pow 2))) (fun s hs ↦ (h2sub_pos s hs).ne')
  have hint_lhs : IntervalIntegrable (fun t : ℝ ↦ 2 / (2 - (1 + k ^ 2) * t ^ 2)) volume 0 1 :=
    hcont.intervalIntegrable_of_Icc zero_le_one
  have heval : ∫ t in (0 : ℝ)..1, 2 / (2 - (1 + k ^ 2) * t ^ 2) =
      Real.sqrt (1 / (2 * (1 + k ^ 2))) * Real.log ((1 + c) / (1 - c)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_lhs]
    simp only [mul_one, mul_zero, add_zero, sub_zero, div_one, Real.log_one]
    congr 1; rw [← Real.sqrt_sq (one_div_pos.mpr (mul_pos two_pos hc_pos)).le]
    congr 1; rw [div_pow, one_pow, mul_pow, hc_sq]; field_simp [h1pk2.ne']
  rw [← heval, legendreK_eq_jacobi_integral hk0 hk1,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  refine integral_mono_ae
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint_lhs)
    ((jacobi_subst_aux hk2).1.congr_set_ae Ioo_ae_eq_Ioc.symm) ?_
  filter_upwards [ae_mem_Ioo_Ioc] with t ht
  have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have h1kt : 0 < 1 - k ^ 2 * t ^ 2 := by nlinarith [ht.1, ht.2, hk2]
  have ham : Real.sqrt ((1 - t ^ 2) * (1 - k ^ 2 * t ^ 2)) ≤ (2 - (1 + k ^ 2) * t ^ 2) / 2 := by
    have hsq := sq_nonneg (Real.sqrt (1 - t ^ 2) - Real.sqrt (1 - k ^ 2 * t ^ 2))
    rw [sub_sq, Real.sq_sqrt h1t.le, Real.sq_sqrt h1kt.le, mul_assoc,
      ← Real.sqrt_mul h1t.le] at hsq
    linarith
  simpa [div_div_eq_mul_div] using
    div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr (mul_pos h1t h1kt)) ham

end EllipticBasic

/-! ### Master Rational–Radical Integral and Theorem 13 -/

section EllipticIterative

/-- Closed-form value of the master rational–radical integral
$\int_0^1 \frac{dt}{(p t + q)\sqrt{(1 - t)(1 - x t)}}$ for `p, q > 0` and `0 < x < 1`. -/
noncomputable def ellipticMasterVal (p q x : ℝ) : ℝ :=
  (1 / Real.sqrt ((p + q) * (p + q * x))) *
    Real.log ((2 * Real.sqrt ((p + q) * (p + q * x)) + 2 * p + q * (1 + x)) / (q * (1 - x)))

theorem ellipticMasterVal_def (p q x : ℝ) :
    ellipticMasterVal p q x = (1 / Real.sqrt ((p + q) * (p + q * x))) *
      Real.log ((2 * Real.sqrt ((p + q) * (p + q * x)) + 2 * p + q * (1 + x)) /
        (q * (1 - x))) := by rfl

/-- Positivity of `ellipticMasterVal p q x` for `p, q > 0` and `0 < x < 1`. -/
theorem ellipticMasterVal_pos {p q x : ℝ} (hp : 0 < p) (hq : 0 < q) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < ellipticMasterVal p q x := by
  rw [ellipticMasterVal_def]
  have hD : 0 < Real.sqrt ((p + q) * (p + q * x)) := Real.sqrt_pos.mpr (by positivity)
  exact mul_pos (one_div_pos.mpr hD)
    (Real.log_pos ((one_lt_div (mul_pos hq (sub_pos.mpr hx1))).mpr (by nlinarith)))

private lemma elliptic_master_subst_aux {p q x : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hx0 : 0 < x) (hx1 : x < 1) :
    IntegrableOn (fun t : ℝ ↦ 1 / ((p * t + q) * Real.sqrt ((1 - t) * (1 - x * t))))
      (Ioo 0 1) volume ∧
    (∫ t in Ioo (0 : ℝ) 1, 1 / ((p * t + q) * Real.sqrt ((1 - t) * (1 - x * t)))) =
      ∫ u in (0 : ℝ)..1, 2 / ((p + q - p * u ^ 2) * Real.sqrt (1 - x + x * u ^ 2)) := by
  let φ : ℝ → ℝ := fun u ↦ 1 - u ^ 2
  let φ' : ℝ → ℝ := fun u ↦ -2 * u
  let g : ℝ → ℝ := fun t ↦ 1 / ((p * t + q) * Real.sqrt ((1 - t) * (1 - x * t)))
  have hpq_pos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < p + q - p * u ^ 2 := fun u hu ↦ by
    nlinarith [hu.1, hu.2, mul_le_mul_of_nonneg_left hu.2 hu.1]
  have hφ_img : φ '' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
    ext t; constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
    · intro ht
      refine ⟨Real.sqrt (1 - t), ⟨Real.sqrt_pos.mpr (sub_pos.mpr ht.2),
        (Real.sqrt_lt' one_pos).mpr (by linarith [ht.1])⟩, ?_⟩
      simp only [φ, Real.sq_sqrt (sub_nonneg.mpr ht.2.le)]; ring
  have hφ_inj : InjOn φ (Ioo (0 : ℝ) 1) := fun u hu v hv h ↦ by
    dsimp only [φ] at h
    rcases mul_eq_zero.mp (show (u - v) * (u + v) = 0 by nlinarith) with h1 | h2 <;>
      linarith [hu.1, hv.1]
  have hφ_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt φ (φ' u) (Ioo 0 1) u := fun u _ ↦ by
    have h : HasDerivAt φ (0 - (2 : ℕ) * u ^ (2 - 1)) u :=
      (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_pow 2 u)
    convert h.hasDerivWithinAt (s := Ioo 0 1) using 1; dsimp only [φ']; ring
  have hcongr : ∀ u ∈ Ioo (0 : ℝ) 1,
      |φ' u| • g (φ u) = 2 / ((p + q - p * u ^ 2) * Real.sqrt (1 - x + x * u ^ 2)) := by
    intro u hu
    have habs : |φ' u| = 2 * u := by dsimp only [φ']; rw [abs_of_neg (by linarith [hu.1])]; ring
    simp only [smul_eq_mul, habs, g, φ, show 1 - (1 - u ^ 2) = u ^ 2 by ring,
      show 1 - x * (1 - u ^ 2) = 1 - x + x * u ^ 2 by ring,
      show p * (1 - u ^ 2) + q = p + q - p * u ^ 2 by ring,
      Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu.1.le]
    have h1 := hpq_pos u (Ioo_subset_Icc_self hu)
    have h2 : 0 < Real.sqrt (1 - x + x * u ^ 2) := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg u])
    field_simp [hu.1.ne', h1.ne', h2.ne']
  have hcont_rhs : ContinuousOn
      (fun u : ℝ ↦ 2 / ((p + q - p * u ^ 2) * Real.sqrt (1 - x + x * u ^ 2))) (Icc 0 1) :=
    continuousOn_const.div ((continuousOn_const.sub (continuousOn_const.mul
      (continuousOn_id.pow 2))).mul ((continuousOn_const.add (continuousOn_const.mul
      (continuousOn_id.pow 2))).sqrt)) fun u hu ↦
      (mul_pos (hpq_pos u hu) (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg u]))).ne'
  refine ⟨?_, ?_⟩
  · rw [← hφ_img, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      hφ_deriv hφ_inj]
    exact (hcont_rhs.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun u hu ↦ (hcongr u hu).symm) measurableSet_Ioo
  · rw [← hφ_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_deriv hφ_inj g,
      setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]

/-- Interval integrability of the master rational–radical integrand on `0..1`. -/
theorem intervalIntegrable_elliptic_master {p q x : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hx0 : 0 < x) (hx1 : x < 1) :
    IntervalIntegrable (fun t : ℝ ↦ 1 / ((p * t + q) * Real.sqrt ((1 - t) * (1 - x * t))))
      volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact (elliptic_master_subst_aux hp hq hx0 hx1).1.congr_set_ae Ioo_ae_eq_Ioc.symm

/-- Master rational–radical integral identity:
$\int_0^1 \frac{dt}{(p t + q)\sqrt{(1 - t)(1 - x t)}} = \mathrm{ellipticMasterVal}(p, q, x)$. -/
theorem elliptic_master_integral {p q x : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hx0 : 0 < x) (hx1 : x < 1) :
    (∫ t in (0 : ℝ)..1, 1 / ((p * t + q) * Real.sqrt ((1 - t) * (1 - x * t)))) =
      ellipticMasterVal p q x := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    (elliptic_master_subst_aux hp hq hx0 hx1).2, ellipticMasterVal_def]
  set A : ℝ := p + q; set B : ℝ := p + q * x; set D : ℝ := Real.sqrt (A * B)
  have hA : 0 < A := by linarith
  have hB : 0 < B := by positivity
  have hD : 0 < D := Real.sqrt_pos.mpr (mul_pos hA hB)
  have hD_eq : D = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA.le B
  let R : ℝ → ℝ := fun u ↦ Real.sqrt (1 - x + x * u ^ 2)
  let N : ℝ → ℝ := fun u ↦ Real.sqrt A * R u + Real.sqrt B * u
  let M : ℝ → ℝ := fun u ↦ Real.sqrt A * R u - Real.sqrt B * u
  have hpq_pos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < p + q - p * u ^ 2 := fun u hu ↦ by
    nlinarith [hu.1, hu.2, mul_le_mul_of_nonneg_left hu.2 hu.1]
  have hR_pos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < R u := fun u _ ↦
    Real.sqrt_pos.mpr (by nlinarith [sq_nonneg u])
  have hNM_prod : ∀ u ∈ Icc (0 : ℝ) 1, N u * M u = (1 - x) * (p + q - p * u ^ 2) := fun u _ ↦ by
    have hR2 : R u ^ 2 = 1 - x + x * u ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg u])
    dsimp only [N, M]; nlinarith [Real.sq_sqrt hA.le, Real.sq_sqrt hB.le, hR2]
  have hN_pos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < N u := fun u hu ↦
    add_pos_of_pos_of_nonneg (mul_pos (Real.sqrt_pos.mpr hA) (hR_pos u hu))
      (mul_nonneg (Real.sqrt_nonneg _) hu.1)
  have hM_pos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < M u := fun u hu ↦
    pos_of_mul_pos_right (hNM_prod u hu ▸ mul_pos (sub_pos.mpr hx1) (hpq_pos u hu)) (hN_pos u hu).le
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ (1 / D) * Real.log (N s / M s))
        (2 / ((p + q - p * u ^ 2) * R u)) u := fun u hu ↦ by
    rw [uIcc_of_le zero_le_one] at hu
    have hRu := hR_pos u hu; have hNu := hN_pos u hu; have hMu := hM_pos u hu
    have hrad : 0 < 1 - x + x * u ^ 2 := by nlinarith [sq_nonneg u]
    have hinner : HasDerivAt (fun s : ℝ ↦ 1 - x + x * s ^ 2) (2 * x * u) u := by
      convert (hasDerivAt_const u (1 - x)).fun_add ((hasDerivAt_pow 2 u).const_mul x) using 1; ring
    have hR' : HasDerivAt R (x * u / R u) u := by
      convert hinner.sqrt hrad.ne' using 1; dsimp only [R]; field_simp [hRu.ne']
    have hN' : HasDerivAt N (Real.sqrt A * (x * u / R u) + Real.sqrt B) u := by
      simpa [N] using (hR'.const_mul (sqrt A)).fun_add ((hasDerivAt_id u).const_mul (sqrt B))
    have hM' : HasDerivAt M (Real.sqrt A * (x * u / R u) - Real.sqrt B) u := by
      simpa [M] using (hR'.const_mul (sqrt A)).fun_sub ((hasDerivAt_id u).const_mul (sqrt B))
    convert ((hN'.fun_div hM' hMu.ne').log (div_pos hNu hMu).ne').const_mul (1 / D) using 1
    have hR2 : R u ^ 2 = 1 - x + x * u ^ 2 := Real.sq_sqrt hrad.le
    have hnum_id : (Real.sqrt A * (x * u / R u) + Real.sqrt B) * M u -
        N u * (Real.sqrt A * (x * u / R u) - Real.sqrt B) = 2 * D * (1 - x) / R u := by
      dsimp only [N, M]; rw [hD_eq]; field_simp [hRu.ne']; nlinarith [hR2]
    field_simp [hD.ne', hNu.ne', hMu.ne', hRu.ne', (hpq_pos u hu).ne', (sub_pos.mpr hx1).ne']
    calc 2 * D * M u * N u
        = 2 * D * ((1 - x) * (p + q - p * u ^ 2)) := by
            rw [mul_assoc, mul_comm (M u), hNM_prod u hu]
      _ = (p + q - p * u ^ 2) * (R u * (2 * D * (1 - x) / R u)) := by field_simp [hRu.ne']
      _ = (p + q - p * u ^ 2) * (R u * ((Real.sqrt A * (x * u / R u) + Real.sqrt B) * M u -
            N u * (Real.sqrt A * (x * u / R u) - Real.sqrt B))) := by rw [← hnum_id]
      _ = _ := by field_simp [hRu.ne']
  have hcont_u : ContinuousOn (fun s : ℝ ↦ 2 / ((p + q - p * s ^ 2) * R s)) (Icc 0 1) :=
    continuousOn_const.div ((continuousOn_const.sub (continuousOn_const.mul
      (continuousOn_id.pow 2))).mul ((continuousOn_const.add (continuousOn_const.mul
      (continuousOn_id.pow 2))).sqrt)) fun s hs ↦ (mul_pos (hpq_pos s hs) (hR_pos s hs)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont_u.intervalIntegrable_of_Icc zero_le_one)]
  have h0 : (1 / D) * Real.log (N 0 / M 0) = 0 := by
    rw [show N 0 = M 0 by dsimp only [N, M]; ring,
      div_self (hM_pos 0 ⟨le_rfl, zero_le_one⟩).ne', Real.log_one, mul_zero]
  rw [h0, sub_zero]; congr 2
  have hR1 : R 1 = 1 := by simp [R]
  have hN1 : N 1 = Real.sqrt A + Real.sqrt B := by simp [N, hR1]
  have hM1 : M 1 = Real.sqrt A - Real.sqrt B := by simp [M, hR1]
  rw [hN1, hM1, div_eq_div_iff (hM1 ▸ hM_pos 1 ⟨zero_le_one, le_rfl⟩).ne'
    (mul_pos hq (sub_pos.mpr hx1)).ne']
  have hdiff : (Real.sqrt A + Real.sqrt B) * (Real.sqrt A - Real.sqrt B) = q * (1 - x) := by
    nlinarith [Real.sq_sqrt hA.le, Real.sq_sqrt hB.le]
  have hsum : (Real.sqrt A + Real.sqrt B) ^ 2 = 2 * D + 2 * p + q * (1 + x) := by
    rw [add_sq, Real.sq_sqrt hA.le, Real.sq_sqrt hB.le, mul_assoc, ← hD_eq]; dsimp only [A, B]; ring
  calc (Real.sqrt A + Real.sqrt B) * (q * (1 - x))
      = (Real.sqrt A + Real.sqrt B) ^ 2 * (Real.sqrt A - Real.sqrt B) := by rw [← hdiff]; ring
    _ = (2 * D + 2 * p + q * (1 + x)) * (Real.sqrt A - Real.sqrt B) := by rw [hsum]

/-- Lower splitting factor $f(t) = (1 + t)^{-1/2} ((1 - t)(1 - x t))^{-1/4}$ for `K(x)`. -/
noncomputable def ellipticSplitF (x t : ℝ) : ℝ :=
  1 / ((1 + t) ^ (1 / 2 : ℝ) * ((1 - t) * (1 - x * t)) ^ (1 / 4 : ℝ))
/-- Upper splitting factor $g(t) = (1 + x t)^{-1/2} ((1 - t)(1 - x t))^{-1/4}$ for `K(x)`. -/
noncomputable def ellipticSplitG (x t : ℝ) : ℝ :=
  1 / ((1 + x * t) ^ (1 / 2 : ℝ) * ((1 - t) * (1 - x * t)) ^ (1 / 4 : ℝ))
theorem ellipticSplitF_def (x t : ℝ) : ellipticSplitF x t =
    1 / ((1 + t) ^ (1 / 2 : ℝ) * ((1 - t) * (1 - x * t)) ^ (1 / 4 : ℝ)) := by rfl
theorem ellipticSplitG_def (x t : ℝ) : ellipticSplitG x t =
    1 / ((1 + x * t) ^ (1 / 2 : ℝ) * ((1 - t) * (1 - x * t)) ^ (1 / 4 : ℝ)) := by rfl

private lemma ellipticSplit_sq {x t : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ellipticSplitF x t ^ 2 = 1 / ((1 * t + 1) * Real.sqrt ((1 - t) * (1 - x * t))) ∧
    ellipticSplitG x t ^ 2 = 1 / ((x * t + 1) * Real.sqrt ((1 - t) * (1 - x * t))) ∧
    ellipticSplitF x t * ellipticSplitG x t =
      1 / Real.sqrt ((1 - t ^ 2) * (1 - x ^ 2 * t ^ 2)) ∧
    0 < ellipticSplitF x t ∧ 0 < ellipticSplitG x t ∧
    ellipticSplitF x t ≤ ellipticSplitG x t := by
  have h1pt : 0 < 1 + t := by linarith [ht.1]
  have h1pxt : 0 < 1 + x * t := by nlinarith [ht.1]
  have hw : 0 < (1 - t) * (1 - x * t) := mul_pos (sub_pos.mpr ht.2) (by nlinarith [ht.1, ht.2])
  have hr4_sq : (((1 - t) * (1 - x * t)) ^ (1 / 4 : ℝ)) ^ 2 =
      Real.sqrt ((1 - t) * (1 - x * t)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hw.le, Real.sqrt_eq_rpow]; norm_num
  have hr2 : ∀ {z : ℝ}, 0 < z → (z ^ (1 / 2 : ℝ)) ^ 2 = z := fun hz ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le,
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ellipticSplitF_def, div_pow, one_pow, mul_pow, hr2 h1pt, hr4_sq, one_mul, add_comm]
  · rw [ellipticSplitG_def, div_pow, one_pow, mul_pow, hr2 h1pxt, hr4_sq, add_comm]
  · rw [ellipticSplitF_def, ellipticSplitG_def, div_mul_div_comm, one_mul]; congr 1
    have hmul : (1 + t) ^ (1 / 2 : ℝ) * ((1 - t) * (1 - x * t)) ^ (1 / 4 : ℝ) *
        ((1 + x * t) ^ (1 / 2 : ℝ) * ((1 - t) * (1 - x * t)) ^ (1 / 4 : ℝ)) =
        Real.sqrt (1 + t) * Real.sqrt (1 + x * t) * Real.sqrt ((1 - t) * (1 - x * t)) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← hr4_sq]; ring
    rw [hmul, ← Real.sqrt_mul h1pt.le, ← Real.sqrt_mul (mul_pos h1pt h1pxt).le]; congr 1; ring
  · rw [ellipticSplitF_def]; exact one_div_pos.mpr (by positivity)
  · rw [ellipticSplitG_def]; exact one_div_pos.mpr (by positivity)
  · rw [ellipticSplitF_def, ellipticSplitG_def]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow h1pxt.le (by nlinarith [ht.1]) (by norm_num)) (by positivity))

/-- Inner-product splitting of `TauCeti.Real.legendreK` on `(0, 1)`. -/
theorem legendreK_eq_split_integral {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (∫ t in (0 : ℝ)..1, ellipticSplitF x t * ellipticSplitG x t) = TauCeti.Real.legendreK x := by
  rw [legendreK_eq_jacobi_integral hx0.le hx1]
  exact intervalIntegral_congr_Ioo fun _ ht ↦ (ellipticSplit_sq hx0 hx1 ht).2.2.1

/-- Closed-form zeroth lower bound $L_0(x)$ for `TauCeti.Real.legendreK`. -/
noncomputable def ellipticL0 (x : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * (x + 1))) * Real.log ((2 * Real.sqrt (2 * (x + 1)) + x + 3) / (1 - x))
/-- Closed-form zeroth upper bound $G_0(x)$ for `TauCeti.Real.legendreK`. -/
noncomputable def ellipticG0 (x : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * x * (x + 1))) *
    Real.log ((2 * Real.sqrt (2 * x * (x + 1)) + 3 * x + 1) / (1 - x))
/-- Closed-form first-step lower bound $L_1(x)$ for `TauCeti.Real.legendreK`. -/
noncomputable def ellipticL1 (x : ℝ) : ℝ :=
  (2 / Real.sqrt ((x + 3) * (3 * x + 1))) *
    Real.log ((Real.sqrt ((x + 3) * (3 * x + 1)) + 2 * x + 2) / (1 - x))
/-- Closed-form first-step upper bound $G_1(x) = \frac{1}{2}(L_0(x) + G_0(x))$. -/
noncomputable def ellipticG1 (x : ℝ) : ℝ := (1 / 2) * (ellipticL0 x + ellipticG0 x)
/-- Closed-form second-step upper bound
$G_2(x) = \frac{1}{4} L_0(x) + \frac{1}{4} G_0(x) + \frac{1}{2} L_1(x)$. -/
noncomputable def ellipticG2 (x : ℝ) : ℝ :=
  (1 / 4) * ellipticL0 x + (1 / 4) * ellipticG0 x + (1 / 2) * ellipticL1 x
/-- Closed-form second-step lower bound $L_2(x)$ via partial fractions of
$4(u + v) / (u^2 + 6 u v + v^2)$. -/
noncomputable def ellipticL2 (x : ℝ) : ℝ :=
  (2 + Real.sqrt 2) * ellipticMasterVal (1 + (3 + 2 * Real.sqrt 2) * x) (4 + 2 * Real.sqrt 2) x +
  (2 - Real.sqrt 2) * ellipticMasterVal (1 + (3 - 2 * Real.sqrt 2) * x) (4 - 2 * Real.sqrt 2) x

theorem ellipticL0_def (x : ℝ) :
    ellipticL0 x = (1 / Real.sqrt (2 * (x + 1))) *
      Real.log ((2 * Real.sqrt (2 * (x + 1)) + x + 3) / (1 - x)) := by rfl
theorem ellipticG0_def (x : ℝ) :
    ellipticG0 x = (1 / Real.sqrt (2 * x * (x + 1))) *
      Real.log ((2 * Real.sqrt (2 * x * (x + 1)) + 3 * x + 1) / (1 - x)) := by rfl
theorem ellipticL1_def (x : ℝ) :
    ellipticL1 x = (2 / Real.sqrt ((x + 3) * (3 * x + 1))) *
      Real.log ((Real.sqrt ((x + 3) * (3 * x + 1)) + 2 * x + 2) / (1 - x)) := by rfl
theorem ellipticG1_def (x : ℝ) : ellipticG1 x = (1 / 2) * (ellipticL0 x + ellipticG0 x) := by rfl
theorem ellipticG2_def (x : ℝ) :
    ellipticG2 x =
      (1 / 4) * ellipticL0 x + (1 / 4) * ellipticG0 x + (1 / 2) * ellipticL1 x := by rfl
theorem ellipticL2_def (x : ℝ) :
    ellipticL2 x =
      (2 + Real.sqrt 2) *
        ellipticMasterVal (1 + (3 + 2 * Real.sqrt 2) * x) (4 + 2 * Real.sqrt 2) x +
      (2 - Real.sqrt 2) *
        ellipticMasterVal (1 + (3 - 2 * Real.sqrt 2) * x) (4 - 2 * Real.sqrt 2) x := by rfl
private lemma ellipticL0_eq_master (x : ℝ) : ellipticL0 x = ellipticMasterVal 1 1 x := by
  rw [ellipticL0_def, ellipticMasterVal_def]; ring_nf
private lemma ellipticG0_eq_master (x : ℝ) : ellipticG0 x = ellipticMasterVal x 1 x := by
  rw [ellipticG0_def, ellipticMasterVal_def]; ring_nf
private lemma ellipticL1_eq_master (x : ℝ) :
    ellipticL1 x = 2 * ellipticMasterVal (1 + x) 2 x := by
  rw [ellipticL1_def, ellipticMasterVal_def,
    show (1 + x + 2) * (1 + x + 2 * x) = (x + 3) * (3 * x + 1) by ring,
    show 2 * Real.sqrt ((x + 3) * (3 * x + 1)) + 2 * (1 + x) + 2 * (1 + x) =
      2 * (Real.sqrt ((x + 3) * (3 * x + 1)) + 2 * x + 2) by ring,
    mul_div_mul_left _ _ two_ne_zero]; ring
private lemma powerMean_two_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    powerMean (2 : ℝ) a b ^ 2 = (a ^ 2 + b ^ 2) / 2 := by
  rw [powerMean_two, quadMean_def, Real.sq_sqrt (by positivity)]
private lemma powerMean_neg_two_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    powerMean ((-2 : ℝ) : EReal) a b ^ 2 = 2 * a ^ 2 * b ^ 2 / (a ^ 2 + b ^ 2) := by
  rw [EReal.coe_neg, ← complementaryMean_powerMean (2 : ℝ) ha hb, complementaryMean_def,
    div_pow, powerMean_two_sq ha hb, mul_pow]
  field_simp [(by positivity : 0 < a ^ 2 + b ^ 2).ne']

/-- Exact evaluation `L_0 = ellipticL0 x`. -/
theorem iterCBIntervalL_elliptic_zero {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    iterCBIntervalL 2 (ellipticSplitG x) (ellipticSplitF x) 0 1 0 = ellipticL0 x := by
  rw [iterCBIntervalL_def, ellipticL0_eq_master,
    ← elliptic_master_integral zero_lt_one zero_lt_one hx0 hx1]
  exact intervalIntegral_congr_Ioo fun _ ht ↦ by
    rw [iterCBV_zero]; exact (ellipticSplit_sq hx0 hx1 ht).1

/-- Exact evaluation `G_0 = ellipticG0 x`. -/
theorem iterCBIntervalG_elliptic_zero {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    iterCBIntervalG 2 (ellipticSplitG x) (ellipticSplitF x) 0 1 0 = ellipticG0 x := by
  rw [iterCBIntervalG_def, ellipticG0_eq_master,
    ← elliptic_master_integral hx0 zero_lt_one hx0 hx1]
  exact intervalIntegral_congr_Ioo fun _ ht ↦ by
    rw [iterCBU_zero]; exact (ellipticSplit_sq hx0 hx1 ht).2.1

/-- Exact evaluation `L_1 = ellipticL1 x`. -/
theorem iterCBIntervalL_elliptic_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    iterCBIntervalL 2 (ellipticSplitG x) (ellipticSplitF x) 0 1 1 = ellipticL1 x := by
  rw [iterCBIntervalL_def, ellipticL1_eq_master,
    ← elliptic_master_integral (by linarith) two_pos hx0 hx1,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral_congr_Ioo fun t ht ↦ ?_
  have hsq := ellipticSplit_sq hx0 hx1 ht
  rw [iterCBV_succ 2 (ellipticSplitG x) (ellipticSplitF x) 0 t, iterCBU_zero, iterCBV_zero,
    powerMean_neg_two_sq hsq.2.2.2.2.1 hsq.2.2.2.1, hsq.1, hsq.2.1, one_mul]
  set u : ℝ := t + 1; set v : ℝ := x * t + 1; set W : ℝ := Real.sqrt ((1 - t) * (1 - x * t))
  have hu : 0 < u := by dsimp only [u]; linarith [ht.1]
  have hv : 0 < v := by dsimp only [v]; nlinarith [ht.1]
  have hW : 0 < W := Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr ht.2) (by nlinarith [ht.1, ht.2]))
  rw [show (1 + x) * t + 2 = u + v by dsimp only [u, v]; ring]
  field_simp [hu.ne', hv.ne', (add_pos hu hv).ne', hW.ne']

private lemma ellipticSplit_integrable_sq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    IntervalIntegrable (fun t : ℝ ↦ ellipticSplitF x t ^ 2) volume 0 1 ∧
    IntervalIntegrable (fun t : ℝ ↦ ellipticSplitG x t ^ 2) volume 0 1 := by
  constructor <;> rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  · exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_elliptic_master zero_lt_one zero_lt_one hx0 hx1)).congr_set_ae
      Ioo_ae_eq_Ioc |>.congr_fun (fun _ ht ↦ (ellipticSplit_sq hx0 hx1 ht).1.symm)
      measurableSet_Ioo).congr_set_ae Ioo_ae_eq_Ioc.symm
  · exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_elliptic_master hx0 zero_lt_one hx0 hx1)).congr_set_ae
      Ioo_ae_eq_Ioc |>.congr_fun (fun _ ht ↦ (ellipticSplit_sq hx0 hx1 ht).2.1.symm)
      measurableSet_Ioo).congr_set_ae Ioo_ae_eq_Ioc.symm

/-- Exact evaluation `G_1 = ellipticG1 x`. -/
theorem iterCBIntervalG_elliptic_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    iterCBIntervalG 2 (ellipticSplitG x) (ellipticSplitF x) 0 1 1 = ellipticG1 x := by
  have hint := ellipticSplit_integrable_sq hx0 hx1
  rw [ellipticG1_def, ← iterCBIntervalL_elliptic_zero hx0 hx1,
    ← iterCBIntervalG_elliptic_zero hx0 hx1, iterCBIntervalG_def, iterCBIntervalL_def,
    iterCBIntervalG_def]
  simp only [iterCBU_zero, iterCBV_zero]
  rw [← intervalIntegral.integral_add hint.1 hint.2, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral_congr_Ioo fun t ht ↦ ?_
  have hsq := ellipticSplit_sq hx0 hx1 ht
  rw [iterCBU_succ 2 (ellipticSplitG x) (ellipticSplitF x) 0 t, iterCBU_zero, iterCBV_zero,
    powerMean_two_sq hsq.2.2.2.2.1 hsq.2.2.2.1]; ring

/-- Exact evaluation `G_2 = ellipticG2 x`. -/
theorem iterCBIntervalG_elliptic_two {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    iterCBIntervalG 2 (ellipticSplitG x) (ellipticSplitF x) 0 1 2 = ellipticG2 x := by
  have hint0 := ellipticSplit_integrable_sq hx0 hx1
  have hint1 := iterCB_integrable_sq (α := 2) (by norm_num)
    (ae_mem_Ioo_Ioc.mono fun _ ht ↦ (ellipticSplit_sq hx0 hx1 ht).2.2.2.2.1)
    (ae_mem_Ioo_Ioc.mono fun _ ht ↦ (ellipticSplit_sq hx0 hx1 ht).2.2.2.1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint0.2)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint0.1) 1
  rw [show ellipticG2 x = (1 / 2) * (ellipticG1 x + ellipticL1 x) by
        rw [ellipticG2_def, ellipticG1_def]; ring,
    ← iterCBIntervalG_elliptic_one hx0 hx1, ← iterCBIntervalL_elliptic_one hx0 hx1,
    iterCBIntervalG_def, iterCBIntervalG_def, iterCBIntervalL_def,
    ← intervalIntegral.integral_add
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hint1.1)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hint1.2),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral_congr_Ioo fun t ht ↦ ?_
  have hsq := ellipticSplit_sq hx0 hx1 ht
  have hp1 := iterCB_pos (2 : ℝ) hsq.2.2.2.2.1 hsq.2.2.2.1 1
  rw [iterCBU_succ 2 (ellipticSplitG x) (ellipticSplitF x) 1 t,
    powerMean_two_sq hp1.1 hp1.2]; ring

/-- Exact evaluation `L_2 = ellipticL2 x`. -/
theorem iterCBIntervalL_elliptic_two {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    iterCBIntervalL 2 (ellipticSplitG x) (ellipticSplitF x) 0 1 2 = ellipticL2 x := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_lt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' two_pos).mpr (by norm_num)
  have h3m2s2 : 0 < 3 - 2 * Real.sqrt 2 := by nlinarith [hs2, Real.sqrt_nonneg 2]
  have hp1 : 0 < 1 + (3 + 2 * Real.sqrt 2) * x := by positivity
  have hq1 : 0 < 4 + 2 * Real.sqrt 2 := by positivity
  have hp2 : 0 < 1 + (3 - 2 * Real.sqrt 2) * x := by positivity
  have hq2 : 0 < 4 - 2 * Real.sqrt 2 := by linarith
  have hi1 := intervalIntegrable_elliptic_master hp1 hq1 hx0 hx1
  have hi2 := intervalIntegrable_elliptic_master hp2 hq2 hx0 hx1
  rw [ellipticL2_def, ← elliptic_master_integral hp1 hq1 hx0 hx1,
    ← elliptic_master_integral hp2 hq2 hx0 hx1, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _), iterCBIntervalL_def]
  refine intervalIntegral_congr_Ioo fun t ht ↦ ?_
  have hsq := ellipticSplit_sq hx0 hx1 ht
  have hp_step1 := iterCB_pos (2 : ℝ) hsq.2.2.2.2.1 hsq.2.2.2.1 1
  set u : ℝ := 1 + t; set v : ℝ := 1 + x * t; set W : ℝ := Real.sqrt ((1 - t) * (1 - x * t))
  have hu : 0 < u := by linarith [ht.1]
  have hv : 0 < v := by nlinarith [ht.1]
  have hW : 0 < W := Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr ht.2) (by nlinarith [ht.1, ht.2]))
  have hu_eq : (1 : ℝ) * t + 1 = u := by dsimp only [u]; ring
  have hv_eq : x * t + 1 = v := by dsimp only [v]; ring
  have hU1_sq : iterCBU 2 (ellipticSplitG x) (ellipticSplitF x) 1 t ^ 2 =
      (u + v) / (2 * u * v * W) := by
    rw [iterCBU_succ 2 (ellipticSplitG x) (ellipticSplitF x) 0 t, iterCBU_zero, iterCBV_zero,
      powerMean_two_sq hsq.2.2.2.2.1 hsq.2.2.2.1, hsq.1, hsq.2.1, hu_eq, hv_eq]
    field_simp [hu.ne', hv.ne', hW.ne']
  have hV1_sq : iterCBV 2 (ellipticSplitG x) (ellipticSplitF x) 1 t ^ 2 = 2 / ((u + v) * W) := by
    rw [iterCBV_succ 2 (ellipticSplitG x) (ellipticSplitF x) 0 t, iterCBU_zero, iterCBV_zero,
      powerMean_neg_two_sq hsq.2.2.2.2.1 hsq.2.2.2.1, hsq.1, hsq.2.1, hu_eq, hv_eq]
    field_simp [hu.ne', hv.ne', (add_pos hu hv).ne', hW.ne']
  have hq_pos : 0 < u ^ 2 + 6 * u * v + v ^ 2 := by positivity
  have hV2_sq : iterCBV 2 (ellipticSplitG x) (ellipticSplitF x) 2 t ^ 2 =
      4 * (u + v) / ((u ^ 2 + 6 * u * v + v ^ 2) * W) := by
    rw [iterCBV_succ 2 (ellipticSplitG x) (ellipticSplitF x) 1 t,
      powerMean_neg_two_sq hp_step1.1 hp_step1.2, hU1_sq, hV1_sq]
    field_simp [hu.ne', hv.ne', (add_pos hu hv).ne', hW.ne', hq_pos.ne']; ring
  have hden1 : 0 < u + (3 + 2 * Real.sqrt 2) * v := by positivity
  have hden2 : 0 < u + (3 - 2 * Real.sqrt 2) * v := by positivity
  have hpf : (2 + Real.sqrt 2) / (u + (3 + 2 * Real.sqrt 2) * v) +
      (2 - Real.sqrt 2) / (u + (3 - 2 * Real.sqrt 2) * v) =
      4 * (u + v) / (u ^ 2 + 6 * u * v + v ^ 2) := by
    rw [div_add_div _ _ hden1.ne' hden2.ne',
      show (u + (3 + 2 * Real.sqrt 2) * v) * (u + (3 - 2 * Real.sqrt 2) * v) =
        u ^ 2 + 6 * u * v + v ^ 2 by nlinarith [hs2],
      show (2 + Real.sqrt 2) * (u + (3 - 2 * Real.sqrt 2) * v) +
        (u + (3 + 2 * Real.sqrt 2) * v) * (2 - Real.sqrt 2) = 4 * (u + v) by nlinarith [hs2] ]
  rw [hV2_sq, show (1 + (3 + 2 * Real.sqrt 2) * x) * t + (4 + 2 * Real.sqrt 2) =
      u + (3 + 2 * Real.sqrt 2) * v by dsimp only [u, v]; ring,
    show (1 + (3 - 2 * Real.sqrt 2) * x) * t + (4 - 2 * Real.sqrt 2) =
      u + (3 - 2 * Real.sqrt 2) * v by dsimp only [u, v]; ring]
  calc 4 * (u + v) / ((u ^ 2 + 6 * u * v + v ^ 2) * W)
      = (4 * (u + v) / (u ^ 2 + 6 * u * v + v ^ 2)) / W := (div_div _ _ _).symm
    _ = ((2 + Real.sqrt 2) / (u + (3 + 2 * Real.sqrt 2) * v) +
          (2 - Real.sqrt 2) / (u + (3 - 2 * Real.sqrt 2) * v)) / W := by rw [← hpf]
    _ = _ := by rw [add_div, div_div, div_div]; simp only [mul_one_div]

/-- Three-step iterative two-sided bounds for the complete elliptic integral of the first kind
`TauCeti.Real.legendreK` on `(0, 1)`. -/
theorem legendreK_iterative_bounds {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ellipticL0 x ≤ ellipticL1 x ∧ ellipticL1 x ≤ ellipticL2 x ∧
    ellipticL2 x ≤ TauCeti.Real.legendreK x ∧ TauCeti.Real.legendreK x ≤ ellipticG2 x ∧
    ellipticG2 x ≤ ellipticG1 x ∧ ellipticG1 x ≤ ellipticG0 x := by
  have hint := ellipticSplit_integrable_sq hx0 hx1
  have hf_ae := ae_mem_Ioo_Ioc.mono fun _ ht ↦ (ellipticSplit_sq hx0 hx1 ht).2.2.2.1
  have hg_ae := ae_mem_Ioo_Ioc.mono fun _ ht ↦ (ellipticSplit_sq hx0 hx1 ht).2.2.2.2.1
  have hle_ae := ae_mem_Ioo_Ioc.mono fun _ ht ↦ (ellipticSplit_sq hx0 hx1 ht).2.2.2.2.2
  have h1 := iterCBInterval_LG_chain_of_le (α := 2) two_pos zero_le_one
    hg_ae hf_ae hle_ae hint.2 hint.1 (n := 1) le_rfl
  have h2 := iterCBInterval_LG_chain_of_le (α := 2) two_pos zero_le_one
    hg_ae hf_ae hle_ae hint.2 hint.1 (n := 2) (by norm_num)
  have hK : (∫ t in (0 : ℝ)..1, ellipticSplitG x t * ellipticSplitF x t) =
      TauCeti.Real.legendreK x := by
    rw [← legendreK_eq_split_integral hx0 hx1]
    exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  rw [show (1 : ℕ) - 1 = 0 by rfl, iterCBIntervalL_elliptic_zero hx0 hx1,
    iterCBIntervalL_elliptic_one hx0 hx1, iterCBIntervalG_elliptic_one hx0 hx1,
    iterCBIntervalG_elliptic_zero hx0 hx1, hK] at h1
  rw [show (2 : ℕ) - 1 = 1 by rfl, iterCBIntervalL_elliptic_one hx0 hx1,
    iterCBIntervalL_elliptic_two hx0 hx1, iterCBIntervalG_elliptic_two hx0 hx1,
    iterCBIntervalG_elliptic_one hx0 hx1, hK] at h2
  exact ⟨h1.1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2, h1.2.2.2⟩

/-! #### Counterexamples to the Misprinted Formulas and Remainder -/

/-- Refutation of the printed `o(1 - x)` remainder in `\eqref{Leg2}`: `K(x) - ((1/2) *
log (1 / (1 - x)) + (3/2) * log 2)` is not `o(1 - x)` as `x → 1⁻`. -/
theorem legendreK_sub_asymptotic_not_isLittleO :
    ¬ ((fun x : ℝ ↦ TauCeti.Real.legendreK x -
        ((1 / 2) * Real.log (1 / (1 - x)) + (3 / 2) * Real.log 2)) =o[𝓝[<] 1]
        (fun x : ℝ ↦ 1 - x)) := by
  intro ho
  have hinv : Tendsto (fun x : ℝ ↦ (1 - x)⁻¹) (𝓝[<] 1) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_,
      eventually_nhdsWithin_of_forall fun _ hx ↦ sub_pos.mpr hx⟩)
    have hcont : ContinuousAt (fun x : ℝ ↦ 1 - x) 1 := continuousAt_const.sub continuousAt_id
    simpa using hcont.continuousWithinAt.tendsto
  have hev : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Ioo (1 / 2 : ℝ) 1 ∧ 16 ≤ Real.log (1 / (1 - x)) ∧
      ‖TauCeti.Real.legendreK x - ((1 / 2) * Real.log (1 / (1 - x)) + (3 / 2) * Real.log 2)‖ ≤
        (1 / 16) * ‖1 - x‖ :=
    Filter.Eventually.and (Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1))
      (((Real.tendsto_log_atTop.comp hinv).eventually_ge_atTop 16).mono
        (fun x hx ↦ by simpa [one_div] using hx) |>.and (ho.bound (by norm_num : (0 : ℝ) < 1 / 16)))
  obtain ⟨x, hx, hlog16, hbd⟩ := hev.exists
  set ε : ℝ := 1 - x; set r : ℝ := Real.sqrt (2 * (x + 1))
  have hε0 : 0 < ε := sub_pos.mpr hx.2; have hεh : ε < 1 / 2 := by dsimp only [ε]; linarith [hx.1]
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith [hx.1])
  have hr_sq : r ^ 2 = 4 - 2 * ε := by rw [Real.sq_sqrt (by linarith [hx.1])]; dsimp only [ε]; ring
  have hr_le : r ≤ 2 - ε / 2 := by nlinarith
  have hr_ge : 2 - ε ≤ r := by nlinarith
  have hinv_r : 1 / 2 + ε / 8 ≤ 1 / r := (le_div_iff₀ hr_pos).mpr (by nlinarith)
  have h83 : 0 < 1 - 3 * ε / 8 := by linarith
  have hlog_err : -ε ≤ Real.log (1 - 3 * ε / 8) := by
    linarith [Real.one_sub_inv_le_log_of_pos h83,
      (inv_le_iff_one_le_mul₀ h83).mpr (by nlinarith : 1 ≤ (1 + ε) * (1 - 3 * ε / 8))]
  have hlog_lo : Real.log (1 / ε) + 3 * Real.log 2 - ε ≤ Real.log ((2 * r + x + 3) / ε) := by
    have harg : (8 - 3 * ε) / ε ≤ (2 * r + x + 3) / ε :=
      div_le_div_of_nonneg_right (by dsimp only [ε]; linarith) hε0.le
    have hfac : (8 - 3 * ε) / ε = (2 : ℝ) ^ (3 : ℕ) * (1 / ε) * (1 - 3 * ε / 8) := by
      field_simp [hε0.ne']; ring
    have hle := Real.log_le_log (div_pos (by linarith) hε0) harg
    rw [hfac, Real.log_mul (by positivity) h83.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_pow, one_div, Real.log_inv] at hle
    rw [one_div, Real.log_inv]; norm_num at hle; linarith
  have hK_ge : ellipticL0 x ≤ TauCeti.Real.legendreK x := by
    have hb := legendreK_iterative_bounds (by linarith [hx.1]) hx.2
    linarith [hb.1, hb.2.1, hb.2.2.1]
  have hL0_lo : (1 / 2 + ε / 8) * (Real.log (1 / ε) + 3 * Real.log 2 - ε) ≤ ellipticL0 x := by
    rw [ellipticL0_def]
    exact mul_le_mul hinv_r hlog_lo
      (by linarith [Real.log_pos one_lt_two]) (one_div_pos.mpr hr_pos).le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε0] at hbd
  nlinarith [(abs_le.mp hbd).2, Real.log_pos one_lt_two]

/-- Printed candidate expression for $G_1(x)$ omitting the factor $1/2$ on $L_0(x)$. -/
noncomputable def paperEllipticG1 (x : ℝ) : ℝ := (1 / 2) * ellipticG0 x + ellipticL0 x

/-- Printed candidate expression for $L_2(x)$ swapping the role of $G_2$ and omitting the $1/4$
factors on $L_0$ and $G_0$. -/
noncomputable def paperEllipticL2 (x : ℝ) : ℝ :=
  ellipticL0 x + ellipticG0 x + (1 / 2) * ellipticL1 x

/-- Printed candidate expression for $G_2(x)$ with $\sqrt{5}$ partial-fraction roots. -/
noncomputable def paperEllipticG2 (x : ℝ) : ℝ :=
  let s := Real.sqrt 5
  let r1 := Real.sqrt ((x + 4 + s) * (((7 + s) / 2) * x + (3 + s) / 2))
  let r2 := Real.sqrt ((x + 4 - s) * (((7 - s) / 2) * x + (3 - s) / 2))
  ((s + 1) / (2 * s)) / r1 *
    Real.log ((2 * r1 + ((9 + s) / 2) * x + (11 + 3 * s) / 2) / (((5 + s) / 2) * (1 - x))) +
  ((s - 1) / (2 * s)) / r2 *
    Real.log ((2 * r2 + ((9 - s) / 2) * x + (11 - 3 * s) / 2) / (((5 - s) / 2) * (1 - x)))

theorem paperEllipticG1_def (x : ℝ) :
    paperEllipticG1 x = (1 / 2) * ellipticG0 x + ellipticL0 x := by rfl
theorem paperEllipticL2_def (x : ℝ) :
    paperEllipticL2 x = ellipticL0 x + ellipticG0 x + (1 / 2) * ellipticL1 x := by rfl
theorem paperEllipticG2_def (x : ℝ) :
    paperEllipticG2 x =
      let s := Real.sqrt 5
      let r1 := Real.sqrt ((x + 4 + s) * (((7 + s) / 2) * x + (3 + s) / 2))
      let r2 := Real.sqrt ((x + 4 - s) * (((7 - s) / 2) * x + (3 - s) / 2))
      ((s + 1) / (2 * s)) / r1 *
        Real.log ((2 * r1 + ((9 + s) / 2) * x + (11 + 3 * s) / 2) / (((5 + s) / 2) * (1 - x))) +
      ((s - 1) / (2 * s)) / r2 *
        Real.log ((2 * r2 + ((9 - s) / 2) * x + (11 - 3 * s) / 2) /
          (((5 - s) / 2) * (1 - x))) := by rfl

/-- At `x = 1/2`, `paperEllipticG1 (1/2)` strictly exceeds `ellipticG0 (1/2)`, refuting
`G_1(x) ≤ G_0(x)` for the misprinted formula. -/
theorem paperEllipticG1_gt_G0_half : ellipticG0 (1 / 2) < paperEllipticG1 (1 / 2) := by
  rw [paperEllipticG1_def]; suffices h : ellipticG0 (1 / 2) < 2 * ellipticL0 (1 / 2) by linarith
  rw [ellipticG0_def, ellipticL0_def]
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_lt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' two_pos).mpr (by norm_num)
  rw [show (2 * Real.sqrt (2 * (1 / 2 : ℝ) * (1 / 2 + 1)) + 3 * (1 / 2) + 1) / (1 - 1 / 2) =
        4 * Real.sqrt (3 / 2) + 5 by ring_nf,
    show (2 * Real.sqrt (2 * (1 / 2 + 1)) + (1 / 2 : ℝ) + 3) / (1 - 1 / 2) =
        4 * Real.sqrt 3 + 7 by ring_nf,
    show Real.sqrt (2 * (1 / 2 : ℝ) * (1 / 2 + 1)) = Real.sqrt 3 / Real.sqrt 2 by
      rw [show (2 : ℝ) * (1 / 2) * (1 / 2 + 1) = 3 / 2 by norm_num, Real.sqrt_div (by norm_num)],
    show Real.sqrt (2 * ((1 / 2 : ℝ) + 1)) = Real.sqrt 3 by norm_num]
  have hlog_pos : 0 < Real.log (4 * Real.sqrt (3 / 2) + 5) :=
    Real.log_pos (by linarith [Real.sqrt_nonneg (3 / 2 : ℝ)])
  have hlog_lt : Real.log (4 * Real.sqrt (3 / 2) + 5) < Real.log (4 * Real.sqrt 3 + 7) :=
    Real.log_lt_log (by linarith [Real.sqrt_nonneg (3 / 2 : ℝ)]) (by
      linarith [Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num : (3 / 2 : ℝ) < 3)])
  have hstep : Real.sqrt 2 * Real.log (4 * Real.sqrt (3 / 2) + 5) <
      2 * Real.log (4 * Real.sqrt 3 + 7) :=
    lt_trans (mul_lt_mul_of_pos_right hs2_lt2 hlog_pos) (mul_lt_mul_of_pos_left hlog_lt two_pos)
  calc 1 / (Real.sqrt 3 / Real.sqrt 2) * Real.log (4 * Real.sqrt (3 / 2) + 5)
      = Real.sqrt 2 * Real.log (4 * Real.sqrt (3 / 2) + 5) / Real.sqrt 3 := by
          field_simp [hs3.ne', hs2.ne']
    _ < 2 * Real.log (4 * Real.sqrt 3 + 7) / Real.sqrt 3 := div_lt_div_of_pos_right hstep hs3
    _ = 2 * (1 / Real.sqrt 3 * Real.log (4 * Real.sqrt 3 + 7)) := by ring

/-- At `x = 1/2`, `paperEllipticL2 (1/2)` strictly exceeds `ellipticG0 (1/2)`, refuting
`L_2(x) ≤ K(x)` for the misprinted formula. -/
theorem paperEllipticL2_gt_G0_half : ellipticG0 (1 / 2) < paperEllipticL2 (1 / 2) := by
  rw [paperEllipticL2_def, ellipticL0_eq_master, ellipticL1_eq_master]
  linarith [ellipticMasterVal_pos zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1),
    ellipticMasterVal_pos (by norm_num : (0 : ℝ) < 1 + 1 / 2) two_pos
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]

/-- Corollary: `K(1/2) < paperEllipticL2 (1/2)`. -/
theorem paperEllipticL2_gt_legendreK_half :
    TauCeti.Real.legendreK (1 / 2) < paperEllipticL2 (1 / 2) := by
  have hb := legendreK_iterative_bounds (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  linarith [hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2, paperEllipticL2_gt_G0_half]

/-- At `x = 1/2`, `paperEllipticG2 (1/2)` is strictly smaller than `ellipticL0 (1/2)`, refuting
`K(x) ≤ G_2(x)` for the misprinted formula. -/
theorem paperEllipticG2_lt_L0_half : paperEllipticG2 (1 / 2) < ellipticL0 (1 / 2) := by
  rw [paperEllipticG2_def, ellipticL0_def]; dsimp only
  set s : ℝ := Real.sqrt 5
  set r1 : ℝ := Real.sqrt ((1 / 2 + 4 + s) * (((7 + s) / 2) * (1 / 2) + (3 + s) / 2))
  set r2 : ℝ := Real.sqrt ((1 / 2 + 4 - s) * (((7 - s) / 2) * (1 / 2) + (3 - s) / 2))
  have hs_lo : 2 < s := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs_hi : s < 9 / 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hs3_lo : 17 / 10 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs3_hi : Real.sqrt 3 < 9 / 5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hr1_lo : 5 < r1 := Real.lt_sqrt_of_sq_lt (by nlinarith)
  have hr1_hi : r1 < 6 := (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith)
  have hr2_lo : 15 / 8 < r2 := Real.lt_sqrt_of_sq_lt (by nlinarith)
  have hr2_hi : r2 < 11 / 5 := (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hL0_gt : (5 / 3 : ℝ) * Real.log 2 < (1 / Real.sqrt (2 * ((1 / 2 : ℝ) + 1))) *
      Real.log ((2 * Real.sqrt (2 * ((1 / 2 : ℝ) + 1)) + 1 / 2 + 3) / (1 - 1 / 2)) := by
    rw [show Real.sqrt (2 * ((1 / 2 : ℝ) + 1)) = Real.sqrt 3 by norm_num,
      show (2 * Real.sqrt 3 + (1 / 2 : ℝ) + 3) / (1 - 1 / 2) = 4 * Real.sqrt 3 + 7 by ring]
    have hlog_gt : 3 * Real.log 2 < Real.log (4 * Real.sqrt 3 + 7) := by
      rw [show (3 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (3 : ℕ)) by rw [Real.log_pow]; norm_num]
      exact Real.log_lt_log (by norm_num) (by linarith)
    have hinv : (5 / 9 : ℝ) < 1 / Real.sqrt 3 :=
      (lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr (by linarith)
    calc (5 / 3 : ℝ) * Real.log 2 = (5 / 9) * (3 * Real.log 2) := by ring
      _ < (1 / Real.sqrt 3) * Real.log (4 * Real.sqrt 3 + 7) :=
          mul_lt_mul'' hinv hlog_gt (by norm_num) (by linarith)
  have hterm1 : ((s + 1) / (2 * s)) / r1 * Real.log ((2 * r1 + ((9 + s) / 2) * (1 / 2) +
      (11 + 3 * s) / 2) / (((5 + s) / 2) * (1 - 1 / 2))) < (1 / 6) * (4 * Real.log 2) := by
    have hden : 0 < ((5 + s) / 2) * (1 - (1 / 2 : ℝ)) := by linarith
    refine mul_lt_mul'' ?_ ?_ (by positivity)
      (Real.log_nonneg ((one_le_div hden).mpr (by linarith)))
    · rw [div_div, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 6)]; nlinarith
    · rw [← hlog16]
      exact Real.log_lt_log (div_pos (by linarith) hden) ((div_lt_iff₀ hden).mpr (by linarith))
  have hterm2 : ((s - 1) / (2 * s)) / r2 * Real.log ((2 * r2 + ((9 - s) / 2) * (1 / 2) +
      (11 - 3 * s) / 2) / (((5 - s) / 2) * (1 - 1 / 2))) < (1 / 6) * (4 * Real.log 2) := by
    have hden : 0 < ((5 - s) / 2) * (1 - (1 / 2 : ℝ)) := by linarith
    refine mul_lt_mul'' ?_ ?_ (div_pos (div_pos (by linarith) (by linarith)) (by linarith)).le
      (Real.log_nonneg ((one_le_div hden).mpr (by linarith)))
    · rw [div_div, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 6)]; nlinarith
    · rw [← hlog16]
      exact Real.log_lt_log (div_pos (by linarith) hden) ((div_lt_iff₀ hden).mpr (by linarith))
  linarith [hterm1, hterm2, hL0_gt, hlog2]

/-- Corollary: `paperEllipticG2 (1/2) < K(1/2)`. -/
theorem paperEllipticG2_lt_legendreK_half :
    paperEllipticG2 (1 / 2) < TauCeti.Real.legendreK (1 / 2) := by
  have hb := legendreK_iterative_bounds (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  linarith [hb.1, hb.2.1, hb.2.2.1, paperEllipticG2_lt_L0_half]

end EllipticIterative

end Papers.arxiv_2203_14344
