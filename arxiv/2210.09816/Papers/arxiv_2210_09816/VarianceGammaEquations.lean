module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fausto Colantoni,
"Variance Gamma (non-local) equations", arXiv:2210.09816 (v1),
https://arxiv.org/abs/2210.09816. Original paper copyright (c) 2022 Fausto Colantoni,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2210_09816.NonlocalOperators
public import Papers.arxiv_2210_09816.OriginRegularityEquations
public import Papers.arxiv_2210_09816.VarianceGammaProcess

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Non-Local, Phillips Forward, and Spatial Differential Equations for Variance Gamma Densities

Completes the formalization of Fausto Colantoni, *Variance Gamma (non-local) equations*
(`arXiv:2210.09816v1`), proving under standard Lean axioms:

1. **Spatial regularity**: $C^1$, uniform bounds, and $L^1(\mathbb{R})$ integrability of
   `driftedVgDensity a b θ t`, `vgDensity a b t`, and their first spatial derivatives for
   `1 < a * t`, vanishing of $\partial_x p(t, 0)$, and $C^2$, uniform bounds, and
   $L^1(\mathbb{R})$ integrability of their second spatial derivatives for `3 < 2 * a * t`.
2. **Time differentiability & Fourier transforms (`1 < a * t`)**: differentiability of
   $\tau \mapsto p^\theta(\tau, x)$ and $\tau \mapsto p(\tau, x)$ at $t$, continuity and
   $L^1(\mathbb{R})$ integrability of the time derivatives, and their
   `MeasureTheory.angularFourierPos` transforms.
3. **Non-local & Phillips forward equations (sharp global threshold `1 < 2 * a * t`)**:
   - **Theorem 3.1 (`\label{thm:non-local}`, lines 263–283)**:
     `deriv_vgDensity_time_eq_neg_add_generalizedWeylDeriv`.
   - **Phillips Kolmogorov forward equation (`\eqref{eq:Phillips}`, lines 156–161)** and
     **Corollary 3.1 on $p(t, \cdot)$**:
     `deriv_vgDensity_time_eq_phillipsGammaOp` and
     `phillipsGammaOp_vgDensity_eq_neg_add_generalizedWeylDeriv`.
   - **Corollary 3.2 (lines 317–330)** and **Remark 3.3 (lines 331–333)**:
     `deriv_driftedVgDensity_time_eq_neg_add_generalizedWeylDeriv` and
     `deriv_driftedVgDensity_time_zero_drift`.
4. **Spatial Bessel-$K$ ODE (Theorem 3.2, `\label{eq2}`, lines 340–364)**:
   `vgDensity_spatial_ode_of_ne_zero` ($x \ne 0$, all $a, b, t > 0$) and `vgDensity_spatial_ode`
   (all $x \in \mathbb{R}$, $3 < 2 a t$).
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform NNReal Real Topology

namespace Papers.arxiv_2210_09816

/-! ### 1. Spatial Regularity, Uniform Bounds, and $L^1(\mathbb{R})$ Integrability -/

section SpatialRegularity

private lemma hasDerivAt_deriv_heatKernelPDE_space_aux {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (deriv (heatKernelPDE s))
      ((x ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) * heatKernelPDE s x) x := by
  rw [show deriv (heatKernelPDE s) = fun y : ℝ ↦ -(y / (2 * s)) * heatKernelPDE s y from
    funext (deriv_heatKernelPDE_space_eq hs)]
  have hlin : HasDerivAt (fun y : ℝ ↦ -(y / (2 * s))) (-(1 / (2 * s))) x :=
    (((hasDerivAt_id' x).div_const (2 * s)).neg).congr_deriv (by ring)
  refine (hlin.mul (hasDerivAt_heatKernelPDE_space hs x)).congr_deriv ?_
  field_simp [hs.ne']; ring

private lemma deriv_deriv_heatKernelPDE_space_eq {s : ℝ} (hs : 0 < s) (x : ℝ) :
    deriv (deriv (heatKernelPDE s)) x =
      (x ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) * heatKernelPDE s x :=
  (hasDerivAt_deriv_heatKernelPDE_space_aux hs x).deriv

private lemma heatKernelPDE_le_rpow {s : ℝ} (hs : 0 < s) (x : ℝ) :
    heatKernelPDE s x ≤ (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) := by
  refine (heatKernelPDE_le_inv_sqrt hs x).trans_eq ?_
  rw [one_div, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (4 * Real.pi),
    Real.sqrt_eq_rpow s, mul_inv, Real.rpow_neg (by positivity), Real.rpow_neg hs.le]

private lemma one_add_mul_exp_neg_le_one (u : ℝ) : (1 + u) * Real.exp (-u) ≤ 1 := by
  calc (1 + u) * Real.exp (-u)
      ≤ Real.exp u * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp u]) (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma abs_deriv_deriv_heatKernelPDE_le {s : ℝ} (hs : 0 < s) (x : ℝ) :
    |deriv (deriv (heatKernelPDE s)) x| ≤
      (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * s ^ (-(3 / 2 : ℝ)) := by
  rw [deriv_deriv_heatKernelPDE_space_eq hs x, abs_mul, abs_of_nonneg (heatKernelPDE_nonneg s x)]
  let u : ℝ := x ^ 2 / (4 * s); have hu : 0 ≤ u := by positivity
  have hexp : |u - 1 / 2| * Real.exp (-u) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩)
      (Real.exp_nonneg _)).trans (one_add_mul_exp_neg_le_one u)
  have hquad : x ^ 2 / (4 * s ^ 2) - 1 / (2 * s) = s⁻¹ * (u - 1 / 2) := by
    dsimp [u]; field_simp [hs.ne']
  have hspow : s⁻¹ * s ^ (-(1 / 2 : ℝ)) = s ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hs]; congr 1; ring
  rw [hquad, abs_mul, abs_of_pos (inv_pos.mpr hs), heatKernelPDE_of_pos hs x,
    Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (4 * Real.pi), Real.sqrt_eq_rpow s, neg_div]
  calc s⁻¹ * |u - 1 / 2| *
        (Real.exp (-u) / ((4 * Real.pi) ^ (1 / 2 : ℝ) * s ^ (1 / 2 : ℝ)))
      = ((4 * Real.pi) ^ (-(1 / 2 : ℝ)) * (s⁻¹ * s ^ (-(1 / 2 : ℝ)))) *
          (|u - 1 / 2| * Real.exp (-u)) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg hs.le]
        field_simp [(Real.rpow_pos_of_pos (by positivity : 0 < 4 * Real.pi) (1 / 2)).ne',
          (Real.rpow_pos_of_pos hs (1 / 2)).ne', hs.ne']
    _ ≤ (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * s ^ (-(3 / 2 : ℝ)) := by
        rw [hspow]; exact mul_le_of_le_one_right (by positivity) hexp

private lemma integrable_and_integral_le_of_nonneg_continuous_Ioc {f : ℝ → ℝ} {C : ℝ}
    (hf : Continuous f) (hnn : ∀ x : ℝ, 0 ≤ f x) (hC : 0 ≤ C)
    (hIoc : ∀ n : ℕ, ∫ x in Ioc (-(n + 1 : ℝ)) (n + 1 : ℝ), f x ≤ C) :
    Integrable f volume ∧ ∫ x : ℝ, f x ≤ C := by
  let g_seq : ℕ → ℝ → ℝ≥0∞ := fun n ↦
    (Ioc (-(n + 1 : ℝ)) (n + 1 : ℝ)).indicator fun x ↦ ENNReal.ofReal (f x)
  have hsup : (⨆ n : ℕ, g_seq n) = fun x ↦ ENNReal.ofReal (f x) := by
    ext x; rw [iSup_apply]
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    have hx_mem : x ∈ Ioc (-(n + 1 : ℝ)) (n + 1 : ℝ) := by
      rcases abs_lt.mp (hn.trans (by linarith : (n : ℝ) < n + 1)) with ⟨h1, h2⟩
      exact ⟨h1, h2.le⟩
    exact le_antisymm (iSup_le fun m ↦ indicator_le_self _ _ _)
      (le_iSup_of_le n (by simp only [g_seq, indicator_of_mem hx_mem, le_rfl]))
  have hm_seq : ∀ n : ℕ, Measurable (fun x : ℝ ↦
      (Ioc (-(n + 1 : ℝ)) (n + 1 : ℝ)).indicator (fun y ↦ ENNReal.ofReal (f y)) x) :=
    fun n ↦ (ENNReal.measurable_ofReal.comp hf.measurable).indicator measurableSet_Ioc
  have hlint_le : ∫⁻ x : ℝ, ENNReal.ofReal (f x) ≤ ENNReal.ofReal C := by
    rw [← hsup]; change (∫⁻ x : ℝ, (⨆ n : ℕ, g_seq n) x) ≤ ENNReal.ofReal C
    simp_rw [iSup_apply]; dsimp only [g_seq]
    rw [lintegral_iSup hm_seq (fun m n hmn x ↦ indicator_le_indicator_of_subset
      (Ioc_subset_Ioc (by have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn; linarith)
        (by have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn; linarith)) (fun _ ↦ bot_le) x)]
    refine iSup_le fun n ↦ ?_
    rw [lintegral_indicator measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hf.integrableOn_Ioc (ae_of_all _ hnn)]
    exact ENNReal.ofReal_le_ofReal (hIoc n)
  have hint : Integrable f volume := ⟨hf.aestronglyMeasurable, by
    rw [HasFiniteIntegral, lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (hnn x)]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hint.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hC hlint_le

private lemma integrable_abs_deriv_heatKernelPDE_and_le {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : ℝ ↦ |deriv (heatKernelPDE s) x|) volume ∧
      ∫ x : ℝ, |deriv (heatKernelPDE s) x| ≤ s ^ (-(1 / 2 : ℝ)) := by
  have hcont : Continuous (fun x : ℝ ↦ |deriv (heatKernelPDE s) x|) :=
    ((contDiff_heatKernelPDE s).continuous_deriv le_top).abs
  have hpos_int : ∀ R : ℝ, 0 ≤ R →
      ∫ x in (0 : ℝ)..R, |deriv (heatKernelPDE s) x| ≤ (2 * Real.sqrt s)⁻¹ := by
    intro R hR
    have hcont_int : Continuous fun x : ℝ ↦ -(-(x / (2 * s)) * heatKernelPDE s x) := by
      have := (contDiff_heatKernelPDE s).continuous; fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := R)
      (fun x _ ↦ (hasDerivAt_heatKernelPDE_space hs x).neg)
      (hcont_int.intervalIntegrable 0 R)
    have hcongr : ∫ x in Ioc (0 : ℝ) R, |deriv (heatKernelPDE s) x| =
        ∫ x in Ioc (0 : ℝ) R, -(-(x / (2 * s)) * heatKernelPDE s x) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      rw [deriv_heatKernelPDE_space_eq hs x, abs_mul, abs_neg,
        abs_of_pos (div_pos hx.1 (by positivity)), abs_of_nonneg (heatKernelPDE_nonneg s x)]; ring
    have h4π : 2 ≤ Real.sqrt (4 * Real.pi) :=
      (Real.sqrt_sq zero_le_two).symm.trans_le
        (Real.sqrt_le_sqrt (by linarith [Real.two_le_pi]))
    have h0 : heatKernelPDE s 0 ≤ (2 * Real.sqrt s)⁻¹ := by
      rw [heatKernelPDE_of_pos hs 0, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4 * Real.pi)]
      simp only [zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, one_div]
      exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right h4π (Real.sqrt_nonneg s))
    rw [intervalIntegral.integral_of_le hR, hcongr, ← intervalIntegral.integral_of_le hR, hftc]
    simp only [Pi.neg_apply]; linarith [heatKernelPDE_nonneg s R]
  refine integrable_and_integral_le_of_nonneg_continuous_Ioc hcont (fun _ ↦ abs_nonneg _)
    (Real.rpow_nonneg hs.le _) fun n ↦ ?_
  let R : ℝ := n + 1; have hR : 0 ≤ R := by positivity
  rw [← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-R) 0) (hcont.intervalIntegrable 0 R)]
  have hneg_int : ∫ x in (-R)..(0 : ℝ), |deriv (heatKernelPDE s) x| ≤ (2 * Real.sqrt s)⁻¹ := by
    have hrefl := intervalIntegral.integral_comp_neg
      (f := fun x : ℝ ↦ |deriv (heatKernelPDE s) x|) (a := -R) (b := 0)
    simp only [neg_neg, neg_zero] at hrefl
    have heven : ∀ x : ℝ, |deriv (heatKernelPDE s) (-x)| = |deriv (heatKernelPDE s) x| := fun x ↦ by
      simp [deriv_heatKernelPDE_space_eq hs, abs_div, abs_neg]
    simp_rw [heven] at hrefl; rw [hrefl]; exact hpos_int R hR
  have hsum : (2 * Real.sqrt s)⁻¹ + (2 * Real.sqrt s)⁻¹ = s ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow]; ring
  linarith [hpos_int R hR]

private lemma integral_sq_mul_heatKernelPDE_le {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : ℝ ↦ x ^ 2 * heatKernelPDE s x) volume ∧
      ∫ x : ℝ, x ^ 2 * heatKernelPDE s x ≤ 2 * s := by
  have hcont : Continuous (fun x : ℝ ↦ x ^ 2 * heatKernelPDE s x) :=
    (continuous_pow 2).mul (contDiff_heatKernelPDE s).continuous
  have hcont2 : Continuous (fun x : ℝ ↦ 2 * s * heatKernelPDE s x) :=
    continuous_const.mul (contDiff_heatKernelPDE s).continuous
  have hderiv : ∀ x : ℝ, HasDerivAt (fun w : ℝ ↦ -2 * s * w * heatKernelPDE s w)
      (x ^ 2 * heatKernelPDE s x - 2 * s * heatKernelPDE s x) x := fun x ↦ by
    have hlin : HasDerivAt (fun w : ℝ ↦ -2 * s * w) (-2 * s) x := by
      simpa using (hasDerivAt_id x).const_mul (-2 * s)
    refine (hlin.mul (hasDerivAt_heatKernelPDE_space hs x)).congr_deriv ?_
    field_simp [hs.ne']; ring
  refine integrable_and_integral_le_of_nonneg_continuous_Ioc hcont
    (fun x ↦ mul_nonneg (sq_nonneg x) (heatKernelPDE_nonneg s x)) (by positivity) fun n ↦ ?_
  let R : ℝ := n + 1; have hR : 0 ≤ R := by positivity
  rw [← intervalIntegral.integral_of_le (by linarith)]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -R) (b := R)
    (fun x _ ↦ hderiv x) ((hcont.sub hcont2).intervalIntegrable (-R) R)
  have hsub := intervalIntegral.integral_sub (μ := volume) (hcont.intervalIntegrable (-R) R)
    (hcont2.intervalIntegrable (-R) R)
  have hmul := intervalIntegral.integral_const_mul (μ := volume) (2 * s) (heatKernelPDE s)
    (a := -R) (b := R)
  have hnonpos : -2 * s * R * heatKernelPDE s R - -2 * s * (-R) * heatKernelPDE s (-R) ≤ 0 := by
    have heq : -2 * s * R * heatKernelPDE s R - -2 * s * (-R) * heatKernelPDE s (-R) =
        -(2 * s * R * (heatKernelPDE s R + heatKernelPDE s (-R))) := by ring
    have := heatKernelPDE_nonneg s R; have := heatKernelPDE_nonneg s (-R)
    rw [heq, neg_nonpos]; positivity
  have h1 : ∫ x in (-R)..R, heatKernelPDE s x ≤ 1 := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_heatKernelPDE hs]
    exact setIntegral_le_integral (integrable_heatKernelPDE hs)
      (ae_of_all _ (heatKernelPDE_nonneg s))
  nlinarith

private lemma integrable_abs_deriv_deriv_heatKernelPDE_and_le {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : ℝ ↦ |deriv (deriv (heatKernelPDE s)) x|) volume ∧
      ∫ x : ℝ, |deriv (deriv (heatKernelPDE s)) x| ≤ s ^ (-1 : ℝ) := by
  obtain ⟨hsq_int, hsq_le⟩ := integral_sq_mul_heatKernelPDE_le hs
  have hdom_int : Integrable
      (fun x : ℝ ↦ (4 * s ^ 2)⁻¹ * (x ^ 2 * heatKernelPDE s x) + (2 * s)⁻¹ * heatKernelPDE s x)
      volume :=
    (hsq_int.const_mul _).add ((integrable_heatKernelPDE hs).const_mul _)
  have hpt : ∀ x : ℝ, |deriv (deriv (heatKernelPDE s)) x| ≤
      (4 * s ^ 2)⁻¹ * (x ^ 2 * heatKernelPDE s x) + (2 * s)⁻¹ * heatKernelPDE s x := by
    intro x
    rw [deriv_deriv_heatKernelPDE_space_eq hs x, abs_mul, abs_of_nonneg (heatKernelPDE_nonneg s x)]
    have habs : |x ^ 2 / (4 * s ^ 2) - 1 / (2 * s)| ≤ x ^ 2 / (4 * s ^ 2) + 1 / (2 * s) :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])
    calc |x ^ 2 / (4 * s ^ 2) - 1 / (2 * s)| * heatKernelPDE s x
        ≤ (x ^ 2 / (4 * s ^ 2) + 1 / (2 * s)) * heatKernelPDE s x :=
          mul_le_mul_of_nonneg_right habs (heatKernelPDE_nonneg s x)
      _ = (4 * s ^ 2)⁻¹ * (x ^ 2 * heatKernelPDE s x) + (2 * s)⁻¹ * heatKernelPDE s x := by ring
  have hc1 : ContDiff ℝ ((0 : ℕ) + 1) (deriv (heatKernelPDE s)) :=
    (contDiff_succ_iff_deriv.mp ((contDiff_heatKernelPDE s).of_le le_top)).2.2
  have hint_lhs : Integrable (fun x : ℝ ↦ |deriv (deriv (heatKernelPDE s)) x|) volume :=
    hdom_int.mono' ((contDiff_succ_iff_deriv.mp hc1).2.2).continuous.abs.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt x)
  refine ⟨hint_lhs, ?_⟩
  calc ∫ x : ℝ, |deriv (deriv (heatKernelPDE s)) x|
      ≤ ∫ x : ℝ, ((4 * s ^ 2)⁻¹ * (x ^ 2 * heatKernelPDE s x) + (2 * s)⁻¹ * heatKernelPDE s x) :=
        integral_mono hint_lhs hdom_int hpt
    _ = (4 * s ^ 2)⁻¹ * (∫ x : ℝ, x ^ 2 * heatKernelPDE s x) +
          (2 * s)⁻¹ * (∫ x : ℝ, heatKernelPDE s x) := by
        rw [integral_add (hsq_int.const_mul _) ((integrable_heatKernelPDE hs).const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ (4 * s ^ 2)⁻¹ * (2 * s) + (2 * s)⁻¹ * 1 := by
        rw [integral_heatKernelPDE hs]
        exact add_le_add (mul_le_mul_of_nonneg_left hsq_le (by positivity)) le_rfl
    _ = s ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; field_simp [hs.ne']; ring

private lemma hasDerivAt_deriv_driftedHeatKernelPDE_space (θ : ℝ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (deriv (driftedHeatKernelPDE θ s))
      (deriv (deriv (heatKernelPDE s)) (x - θ * s)) x := by
  rw [show deriv (driftedHeatKernelPDE θ s) =
      deriv (heatKernelPDE s) ∘ fun y : ℝ ↦ y - θ * s from
    funext (deriv_driftedHeatKernelPDE_space_eq θ s)]
  have hlin : HasDerivAt (fun y : ℝ ↦ y - θ * s) 1 x := by
    simpa using (hasDerivAt_id x).sub_const (θ * s)
  simpa [deriv_deriv_heatKernelPDE_space_eq hs] using
    (hasDerivAt_deriv_heatKernelPDE_space_aux hs (x - θ * s)).comp x hlin

private lemma deriv_deriv_driftedHeatKernelPDE_space_eq (θ : ℝ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    deriv (deriv (driftedHeatKernelPDE θ s)) x = deriv (deriv (heatKernelPDE s)) (x - θ * s) :=
  (hasDerivAt_deriv_driftedHeatKernelPDE_space θ hs x).deriv

private lemma integrableOn_rpow_mul_gammaSubordinatorDensity {a b t : ℝ} (p : ℝ)
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hp : 0 < a * t + p) :
    IntegrableOn (fun s : ℝ ↦ s ^ p * gammaSubordinatorDensity a b t s) (Ioi 0) := by
  let a' : ℝ := (a * t + p) / t
  have ha' : 0 < a' := div_pos hp ht
  have hat' : a' * t = a * t + p := div_mul_cancel₀ _ ht.ne'
  have hint := integrableOn_exp_neg_mul_gammaSubordinatorDensity ha' hb ht le_rfl
  let C : ℝ := (b ^ (a * t) / Real.Gamma (a * t)) / (b ^ (a' * t) / Real.Gamma (a' * t))
  refine IntegrableOn.congr_fun (hint.const_mul C) (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
  rw [gammaSubordinatorDensity_of_pos ha hb ht hs, gammaSubordinatorDensity_of_pos ha' hb ht hs,
    hat', show a * t + p - 1 = p + (a * t - 1) by ring, Real.rpow_add hs]
  dsimp [C]
  field_simp [(Real.rpow_pos_of_pos hb (a' * t)).ne', (Real.Gamma_pos_of_pos (mul_pos ha' ht)).ne']
  rw [mul_comm t a', hat']; ring

private lemma integrableOn_const_rpow_gammaSubordinatorDensity {a b t : ℝ} (c p : ℝ)
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hp : 0 < a * t + p) :
    IntegrableOn (fun s : ℝ ↦ (c * s ^ p) * gammaSubordinatorDensity a b t s) (Ioi 0) :=
  IntegrableOn.congr_fun
    ((integrableOn_rpow_mul_gammaSubordinatorDensity p ha hb ht hp).const_mul c)
    (fun s _ ↦ by ring) measurableSet_Ioi

private lemma aestronglyMeasurable_deriv_driftedHeatKernelPDE_mul {a b t : ℝ} (θ y : ℝ) :
    AEStronglyMeasurable
      (fun s : ℝ ↦ deriv (driftedHeatKernelPDE θ s) y * gammaSubordinatorDensity a b t s)
      (volume.restrict (Ioi (0 : ℝ))) := by
  refine (Measurable.aestronglyMeasurable (by fun_prop : Measurable fun s : ℝ ↦
    (-((y - θ * s) / (2 * s)) * heatKernelPDE s (y - θ * s)) *
      gammaSubordinatorDensity a b t s)).congr
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs ↦ ?_))
  dsimp only
  rw [deriv_driftedHeatKernelPDE_space_eq θ s y, deriv_heatKernelPDE_space_eq hs (y - θ * s)]

private lemma aestronglyMeasurable_deriv_deriv_driftedHeatKernelPDE_mul {a b t : ℝ} (θ x : ℝ) :
    AEStronglyMeasurable
      (fun s : ℝ ↦ deriv (deriv (driftedHeatKernelPDE θ s)) x * gammaSubordinatorDensity a b t s)
      (volume.restrict (Ioi (0 : ℝ))) := by
  refine (Measurable.aestronglyMeasurable (by fun_prop : Measurable fun s : ℝ ↦
    (((x - θ * s) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) * heatKernelPDE s (x - θ * s)) *
      gammaSubordinatorDensity a b t s)).congr
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs ↦ ?_))
  dsimp only
  rw [deriv_deriv_driftedHeatKernelPDE_space_eq θ hs x,
    deriv_deriv_heatKernelPDE_space_eq hs (x - θ * s)]

private lemma lintegral_lintegral_shift_mul_lt_top {k : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (B : ℝ → ℝ) (θ : ℝ)
    (hk_meas : Measurable (fun p : ℝ × ℝ ↦ if 0 < p.1 then k p.1 p.2 else 0))
    (hg_meas : Measurable g) (hB_meas : Measurable B)
    (hg_nn : ∀ s > 0, 0 ≤ g s) (hB_nn : ∀ s > 0, 0 ≤ B s)
    (hk_int : ∀ s > 0, Integrable (fun y : ℝ ↦ |k s y|) volume ∧ ∫ y : ℝ, |k s y| ≤ B s)
    (hBg_int : IntegrableOn (fun s : ℝ ↦ B s * g s) (Ioi 0)) :
    ∫⁻ x : ℝ, ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (|k s (x - θ * s)| * g s) < ⊤ := by
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (|k p.2 (p.1 - θ * p.2)| * g p.2)
  let F₀ : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (|(if 0 < p.2 then k p.2 (p.1 - θ * p.2) else 0)| * g p.2)
  have hF₀m : Measurable F₀ := ENNReal.measurable_ofReal.comp
    (((hk_meas.comp (measurable_snd.prodMk
      (measurable_fst.sub (measurable_const.mul measurable_snd)))).norm).mul
      (hg_meas.comp measurable_snd))
  have hFm : AEMeasurable F (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine hF₀m.aemeasurable.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)]
      with p (hp : 0 < p.2)
    dsimp [F, F₀]; split_ifs; rfl
  have hswap : (∫⁻ x : ℝ, ∫⁻ s in Ioi (0 : ℝ), F (x, s)) =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x : ℝ, F (x, s) := by
    rw [← lintegral_prod _ hFm, lintegral_prod_symm _ hFm]
  have hinner : ∀ s : ℝ, 0 < s →
      (∫⁻ x : ℝ, F (x, s)) ≤ ENNReal.ofReal (B s * g s) := by
    intro s hs
    obtain ⟨hint_y, hle_y⟩ := hk_int s hs
    have hcongr : (fun x : ℝ ↦ F (x, s)) = fun x : ℝ ↦
        ENNReal.ofReal (g s) * ENNReal.ofReal |k s (x - θ * s)| := by
      ext x; dsimp [F]; rw [mul_comm, ENNReal.ofReal_mul (hg_nn s hs)]
    have hmeas_x : Measurable (fun x : ℝ ↦ ENNReal.ofReal |k s (x - θ * s)|) := by
      have hk_s : Measurable (k s) := by
        have heq : k s = fun y : ℝ ↦ if 0 < s then k s y else 0 := by ext y; split_ifs; rfl
        rw [heq]; exact hk_meas.comp (measurable_const.prodMk measurable_id)
      exact ENNReal.measurable_ofReal.comp
        ((hk_s.comp (continuous_id.sub continuous_const).measurable).norm)
    rw [hcongr, lintegral_const_mul _ hmeas_x,
      lintegral_sub_right_eq_self (fun y : ℝ ↦ ENNReal.ofReal |k s y|) (θ * s),
      ← ofReal_integral_eq_lintegral_ofReal hint_y (ae_of_all _ fun _ ↦ abs_nonneg _),
      ← ENNReal.ofReal_mul (hg_nn s hs), mul_comm]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hle_y (hg_nn s hs))
  calc ∫⁻ x : ℝ, ∫⁻ s in Ioi (0 : ℝ), F (x, s)
      = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x : ℝ, F (x, s) := hswap
    _ ≤ ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (B s * g s) :=
        setLIntegral_mono_ae (ENNReal.measurable_ofReal.comp (hB_meas.mul hg_meas)).aemeasurable
          (ae_of_all _ fun s hs ↦ hinner s hs)
    _ < ⊤ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hBg_int
          ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s (hs : 0 < s) ↦
            mul_nonneg (hB_nn s hs) (hg_nn s hs)))]
        exact ENNReal.ofReal_lt_top

private lemma aestronglyMeasurable_driftedHeatKernelPDE_mul {g : ℝ → ℝ}
    (hg : Measurable g) (θ x : ℝ) :
    AEStronglyMeasurable (fun s : ℝ ↦ driftedHeatKernelPDE θ s x * g s)
      (volume.restrict (Ioi (0 : ℝ))) :=
  ((measurable_uncurry_heatKernelPDE.comp
    (measurable_id.prodMk (measurable_const.sub (measurable_const.mul measurable_id)))).mul
    hg).aestronglyMeasurable

private lemma norm_driftedHeatKernelPDE_mul_le {a b t θ s x : ℝ} (hs : 0 < s) :
    ‖driftedHeatKernelPDE θ s x * gammaSubordinatorDensity a b t s‖ ≤
      ((4 * Real.pi) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) *
        gammaSubordinatorDensity a b t s := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (driftedHeatKernelPDE_nonneg θ s x),
    abs_of_nonneg (gammaSubordinatorDensity_nonneg a b t s), driftedHeatKernelPDE_apply]
  exact mul_le_mul_of_nonneg_right (heatKernelPDE_le_rpow hs (x - θ * s))
    (gammaSubordinatorDensity_nonneg a b t s)

private lemma norm_deriv_driftedHeatKernelPDE_mul_le {a b t θ s x : ℝ} (hs : 0 < s) :
    ‖deriv (driftedHeatKernelPDE θ s) x * gammaSubordinatorDensity a b t s‖ ≤
      ((4 * Real.pi) ^ (-(1 / 2 : ℝ)) * s ^ (-1 : ℝ)) *
        gammaSubordinatorDensity a b t s := by
  rw [Real.norm_eq_abs, abs_mul, deriv_driftedHeatKernelPDE_space_eq θ s x,
    abs_of_nonneg (gammaSubordinatorDensity_nonneg a b t s)]
  exact mul_le_mul_of_nonneg_right (abs_deriv_heatKernelPDE_le hs (x - θ * s))
    (gammaSubordinatorDensity_nonneg a b t s)

private lemma norm_deriv_deriv_driftedHeatKernelPDE_mul_le {a b t θ s x : ℝ} (hs : 0 < s) :
    ‖deriv (deriv (driftedHeatKernelPDE θ s)) x * gammaSubordinatorDensity a b t s‖ ≤
      ((4 * Real.pi) ^ (-(1 / 2 : ℝ)) * s ^ (-(3 / 2 : ℝ))) *
        gammaSubordinatorDensity a b t s := by
  rw [Real.norm_eq_abs, abs_mul, deriv_deriv_driftedHeatKernelPDE_space_eq θ hs x,
    abs_of_nonneg (gammaSubordinatorDensity_nonneg a b t s)]
  exact mul_le_mul_of_nonneg_right (abs_deriv_deriv_heatKernelPDE_le hs (x - θ * s))
    (gammaSubordinatorDensity_nonneg a b t s)

/-- First spatial derivative of `driftedVgDensity a b θ t` via differentiation under the integral
sign for `0 < a`, `0 < b`, `0 < t`, and `1 < a * t`. -/
theorem hasDerivAt_driftedVgDensity_space {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < a * t) (θ x : ℝ) :
    HasDerivAt (driftedVgDensity a b θ t)
      (∫ s in Ioi (0 : ℝ),
        deriv (driftedHeatKernelPDE θ s) x * gammaSubordinatorDensity a b t s) x := by
  rw [show driftedVgDensity a b θ t = fun y : ℝ ↦
      ∫ s in Ioi (0 : ℝ), driftedHeatKernelPDE θ s y * gammaSubordinatorDensity a b t s from
    funext (driftedVgDensity_of_pos ha hb ht θ)]
  let c : ℝ := (4 * Real.pi) ^ (-(1 / 2 : ℝ))
  have hint0 := integrableOn_const_rpow_gammaSubordinatorDensity c (-(1 / 2 : ℝ)) ha hb ht
    (by linarith)
  have hint1 := integrableOn_const_rpow_gammaSubordinatorDensity c (-1 : ℝ) ha hb ht (by linarith)
  have hmeas0 := aestronglyMeasurable_driftedHeatKernelPDE_mul
    (measurable_gammaSubordinatorDensity a b t) θ
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (x₀ := x)
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun y s ↦ driftedHeatKernelPDE θ s y * gammaSubordinatorDensity a b t s)
    (F' := fun y s ↦ deriv (driftedHeatKernelPDE θ s) y * gammaSubordinatorDensity a b t s)
    (bound := fun s ↦ (c * s ^ (-1 : ℝ)) * gammaSubordinatorDensity a b t s)
    univ_mem (Eventually.of_forall hmeas0)
    (hint0.mono' (hmeas0 x) ((ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun s hs ↦ norm_driftedHeatKernelPDE_mul_le hs)))
    (aestronglyMeasurable_deriv_driftedHeatKernelPDE_mul θ x)
    ((ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun s hs _ _ ↦ norm_deriv_driftedHeatKernelPDE_mul_le hs))
    hint1
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs y _ ↦
      (((hasDerivAt_heatKernelPDE_space hs (y - θ * s)).comp y
        ((hasDerivAt_id y).sub_const (θ * s))).congr_deriv
        (by rw [deriv_driftedHeatKernelPDE_space_eq θ s y,
          deriv_heatKernelPDE_space_eq hs (y - θ * s)]; ring)).mul_const _))).2

/-- Spatial differentiability of `driftedVgDensity a b θ t` for `0 < a`, `0 < b`, `0 < t`, and
`1 < a * t`. -/
theorem differentiable_driftedVgDensity {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < a * t) (θ : ℝ) :
    Differentiable ℝ (driftedVgDensity a b θ t) :=
  fun x ↦ (hasDerivAt_driftedVgDensity_space ha hb ht hat θ x).differentiableAt

/-- Continuity of `deriv (driftedVgDensity a b θ t)` on `ℝ` for `0 < a`, `0 < b`, `0 < t`, and
`1 < a * t`. -/
theorem continuous_deriv_driftedVgDensity {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < a * t) (θ : ℝ) :
    Continuous (deriv (driftedVgDensity a b θ t)) := by
  have heq : deriv (driftedVgDensity a b θ t) = fun x : ℝ ↦
      ∫ s in Ioi (0 : ℝ),
        deriv (driftedHeatKernelPDE θ s) x * gammaSubordinatorDensity a b t s :=
    funext fun x ↦ (hasDerivAt_driftedVgDensity_space ha hb ht hat θ x).deriv
  rw [heq]
  let c : ℝ := (4 * Real.pi) ^ (-(1 / 2 : ℝ))
  refine continuous_of_dominated
    (bound := fun s : ℝ ↦ (c * s ^ (-1 : ℝ)) * gammaSubordinatorDensity a b t s)
    (aestronglyMeasurable_deriv_driftedHeatKernelPDE_mul θ) (fun x ↦ ?_)
    (integrableOn_const_rpow_gammaSubordinatorDensity c (-1 : ℝ) ha hb ht (by linarith)) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    exact norm_deriv_driftedHeatKernelPDE_mul_le hs
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    have hcongr : (fun x : ℝ ↦
        deriv (driftedHeatKernelPDE θ s) x * gammaSubordinatorDensity a b t s) =
        fun x : ℝ ↦ (-((x - θ * s) / (2 * s)) * heatKernelPDE s (x - θ * s)) *
          gammaSubordinatorDensity a b t s := funext fun x ↦ by
      rw [deriv_driftedHeatKernelPDE_space_eq θ s x,
        deriv_heatKernelPDE_space_eq hs (x - θ * s)]
    rw [hcongr]
    exact ((((continuous_id.sub continuous_const).div_const _).neg).mul
      ((contDiff_heatKernelPDE s).continuous.comp (continuous_id.sub continuous_const))).mul_const _

/-- Second spatial derivative of `driftedVgDensity a b θ t` via differentiation under the integral
sign for `0 < a`, `0 < b`, `0 < t`, and `3 < 2 * a * t`. -/
theorem hasDerivAt_deriv_driftedVgDensity_space {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 3 < 2 * a * t) (θ x : ℝ) :
    HasDerivAt (deriv (driftedVgDensity a b θ t))
      (∫ s in Ioi (0 : ℝ),
        deriv (deriv (driftedHeatKernelPDE θ s)) x * gammaSubordinatorDensity a b t s) x := by
  rw [show deriv (driftedVgDensity a b θ t) = fun y : ℝ ↦
      ∫ s in Ioi (0 : ℝ), deriv (driftedHeatKernelPDE θ s) y * gammaSubordinatorDensity a b t s from
    funext fun y ↦ (hasDerivAt_driftedVgDensity_space ha hb ht (by linarith) θ y).deriv]
  let c : ℝ := (4 * Real.pi) ^ (-(1 / 2 : ℝ))
  have hint1 := integrableOn_const_rpow_gammaSubordinatorDensity c (-1 : ℝ) ha hb ht (by linarith)
  have hint2 := integrableOn_const_rpow_gammaSubordinatorDensity c (-(3 / 2 : ℝ)) ha hb ht
    (by linarith)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (x₀ := x)
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun y s ↦ deriv (driftedHeatKernelPDE θ s) y * gammaSubordinatorDensity a b t s)
    (F' := fun y s ↦ deriv (deriv (driftedHeatKernelPDE θ s)) y * gammaSubordinatorDensity a b t s)
    (bound := fun s ↦ (c * s ^ (-(3 / 2 : ℝ))) * gammaSubordinatorDensity a b t s)
    univ_mem (Eventually.of_forall (aestronglyMeasurable_deriv_driftedHeatKernelPDE_mul θ))
    (hint1.mono' (aestronglyMeasurable_deriv_driftedHeatKernelPDE_mul θ x)
      ((ae_restrict_iff' measurableSet_Ioi).mpr
        (ae_of_all _ fun s hs ↦ norm_deriv_driftedHeatKernelPDE_mul_le hs)))
    (aestronglyMeasurable_deriv_deriv_driftedHeatKernelPDE_mul θ x)
    ((ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun s hs _ _ ↦ norm_deriv_deriv_driftedHeatKernelPDE_mul_le hs))
    hint2
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs y _ ↦
      ((hasDerivAt_deriv_driftedHeatKernelPDE_space θ hs y).congr_deriv
        (deriv_deriv_driftedHeatKernelPDE_space_eq θ hs y).symm).mul_const _))).2

/-- Second spatial differentiability of `driftedVgDensity a b θ t` for `0 < a`, `0 < b`, `0 < t`,
and `3 < 2 * a * t`. -/
theorem differentiable_deriv_driftedVgDensity {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 3 < 2 * a * t) (θ : ℝ) :
    Differentiable ℝ (deriv (driftedVgDensity a b θ t)) :=
  fun x ↦ (hasDerivAt_deriv_driftedVgDensity_space ha hb ht hat θ x).differentiableAt

/-- Continuity of `deriv (deriv (driftedVgDensity a b θ t))` on `ℝ` for `0 < a`, `0 < b`, `0 < t`,
and `3 < 2 * a * t`. -/
theorem continuous_deriv_deriv_driftedVgDensity {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 3 < 2 * a * t) (θ : ℝ) :
    Continuous (deriv (deriv (driftedVgDensity a b θ t))) := by
  have heq : deriv (deriv (driftedVgDensity a b θ t)) = fun x : ℝ ↦
      ∫ s in Ioi (0 : ℝ),
        deriv (deriv (driftedHeatKernelPDE θ s)) x * gammaSubordinatorDensity a b t s :=
    funext fun x ↦ (hasDerivAt_deriv_driftedVgDensity_space ha hb ht hat θ x).deriv
  rw [heq]
  let c : ℝ := (4 * Real.pi) ^ (-(1 / 2 : ℝ))
  refine continuous_of_dominated
    (bound := fun s : ℝ ↦ (c * s ^ (-(3 / 2 : ℝ))) * gammaSubordinatorDensity a b t s)
    (aestronglyMeasurable_deriv_deriv_driftedHeatKernelPDE_mul θ) (fun x ↦ ?_)
    (integrableOn_const_rpow_gammaSubordinatorDensity c (-(3 / 2 : ℝ)) ha hb ht (by linarith)) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    exact norm_deriv_deriv_driftedHeatKernelPDE_mul_le hs
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    have hcongr : (fun x : ℝ ↦
        deriv (deriv (driftedHeatKernelPDE θ s)) x * gammaSubordinatorDensity a b t s) =
        fun x : ℝ ↦
          (((x - θ * s) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) * heatKernelPDE s (x - θ * s)) *
            gammaSubordinatorDensity a b t s := funext fun x ↦ by
      rw [deriv_deriv_driftedHeatKernelPDE_space_eq θ hs x,
        deriv_deriv_heatKernelPDE_space_eq hs (x - θ * s)]
    rw [hcongr]
    exact (((((continuous_id.sub continuous_const).pow 2).div_const _).sub continuous_const).mul
      ((contDiff_heatKernelPDE s).continuous.comp (continuous_id.sub continuous_const))).mul_const _

/-- Uniform spatial bound on `driftedVgDensity a b θ t` for `0 < a`, `0 < b`, `0 < t`, and
`1 < a * t`. -/
theorem exists_bound_driftedVgDensity {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < a * t) (θ : ℝ) :
    ∃ M₀ : ℝ, ∀ x : ℝ, |driftedVgDensity a b θ t x| ≤ M₀ := by
  let c : ℝ := (4 * Real.pi) ^ (-(1 / 2 : ℝ))
  have hB := integrableOn_const_rpow_gammaSubordinatorDensity c (-(1 / 2 : ℝ)) ha hb ht
    (by linarith)
  refine ⟨∫ s in Ioi (0 : ℝ), (c * s ^ (-(1 / 2 : ℝ))) * gammaSubordinatorDensity a b t s,
    fun x ↦ ?_⟩
  rw [driftedVgDensity_of_pos ha hb ht θ x, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hB ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  exact norm_driftedHeatKernelPDE_mul_le hs

/-- Uniform spatial bound on `deriv (driftedVgDensity a b θ t)` for `0 < a`, `0 < b`, `0 < t`,
and `1 < a * t`. -/
theorem exists_bound_deriv_driftedVgDensity {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < a * t) (θ : ℝ) :
    ∃ M₁ : ℝ, ∀ x : ℝ, |deriv (driftedVgDensity a b θ t) x| ≤ M₁ := by
  let c : ℝ := (4 * Real.pi) ^ (-(1 / 2 : ℝ))
  have hB := integrableOn_const_rpow_gammaSubordinatorDensity c (-1 : ℝ) ha hb ht (by linarith)
  refine ⟨∫ s in Ioi (0 : ℝ), (c * s ^ (-1 : ℝ)) * gammaSubordinatorDensity a b t s, fun x ↦ ?_⟩
  rw [(hasDerivAt_driftedVgDensity_space ha hb ht hat θ x).deriv, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hB ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  exact norm_deriv_driftedHeatKernelPDE_mul_le hs

/-- Uniform spatial bound on `deriv (deriv (driftedVgDensity a b θ t))` for `0 < a`, `0 < b`,
`0 < t`, and `3 < 2 * a * t`. -/
theorem exists_bound_deriv_deriv_driftedVgDensity {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 3 < 2 * a * t) (θ : ℝ) :
    ∃ M₂ : ℝ, ∀ x : ℝ, |deriv (deriv (driftedVgDensity a b θ t)) x| ≤ M₂ := by
  let c : ℝ := (4 * Real.pi) ^ (-(1 / 2 : ℝ))
  have hB := integrableOn_const_rpow_gammaSubordinatorDensity c (-(3 / 2 : ℝ)) ha hb ht
    (by linarith)
  refine ⟨∫ s in Ioi (0 : ℝ), (c * s ^ (-(3 / 2 : ℝ))) * gammaSubordinatorDensity a b t s,
    fun x ↦ ?_⟩
  rw [(hasDerivAt_deriv_driftedVgDensity_space ha hb ht hat θ x).deriv, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hB ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  exact norm_deriv_deriv_driftedHeatKernelPDE_mul_le hs

private lemma integrable_integral_shift_mul_gammaSubordinatorDensity {a b t p : ℝ}
    {f : ℝ → ℝ} {k : ℝ → ℝ → ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hp : 0 < a * t + p)
    (θ : ℝ) (hf_cont : Continuous f)
    (hf_eq : ∀ x : ℝ, f x = ∫ s in Ioi (0 : ℝ), k s (x - θ * s) * gammaSubordinatorDensity a b t s)
    (hk_meas : Measurable (fun q : ℝ × ℝ ↦ if 0 < q.1 then k q.1 q.2 else 0))
    (hk_int : ∀ s > 0, Integrable (fun y : ℝ ↦ |k s y|) volume ∧
      ∫ y : ℝ, |k s y| ≤ s ^ p) :
    Integrable f volume := by
  refine ⟨hf_cont.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hle : ∫⁻ x : ℝ, ‖f x‖ₑ ≤ ∫⁻ x : ℝ, ∫⁻ s in Ioi (0 : ℝ),
      ENNReal.ofReal (|k s (x - θ * s)| * gammaSubordinatorDensity a b t s) := by
    refine lintegral_mono fun x ↦ ?_
    rw [hf_eq x]
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
    refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (gammaSubordinatorDensity_nonneg a b t s)]
  exact hle.trans_lt (lintegral_lintegral_shift_mul_lt_top (k := k) (B := fun s : ℝ ↦ s ^ p) θ
    hk_meas (measurable_gammaSubordinatorDensity a b t) (by fun_prop)
    (fun s _ ↦ gammaSubordinatorDensity_nonneg a b t s) (fun s hs ↦ Real.rpow_nonneg hs.le _)
    hk_int (integrableOn_rpow_mul_gammaSubordinatorDensity p ha hb ht hp))

/-- Lebesgue integrability of `deriv (driftedVgDensity a b θ t)` on `ℝ` for `0 < a`, `0 < b`,
`0 < t`, and `1 < a * t`. -/
theorem integrable_deriv_driftedVgDensity {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < a * t) (θ : ℝ) :
    Integrable (deriv (driftedVgDensity a b θ t)) volume := by
  have hkm : Measurable (fun p : ℝ × ℝ ↦ if 0 < p.1 then deriv (heatKernelPDE p.1) p.2 else 0) := by
    rw [show (fun p : ℝ × ℝ ↦ if 0 < p.1 then deriv (heatKernelPDE p.1) p.2 else 0) =
        fun p : ℝ × ℝ ↦ if 0 < p.1 then -(p.2 / (2 * p.1)) * heatKernelPDE p.1 p.2 else 0 from
      funext fun p ↦ by split_ifs with h <;> simp [h, deriv_heatKernelPDE_space_eq]]
    exact Measurable.ite (measurableSet_Ioi.preimage measurable_fst) (by fun_prop) (by fun_prop)
  exact integrable_integral_shift_mul_gammaSubordinatorDensity ha hb ht (by linarith) θ
    (continuous_deriv_driftedVgDensity ha hb ht hat θ)
    (fun x ↦ by
      rw [(hasDerivAt_driftedVgDensity_space ha hb ht hat θ x).deriv]
      exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
        rw [deriv_driftedHeatKernelPDE_space_eq θ s x])
    hkm (fun s hs ↦ integrable_abs_deriv_heatKernelPDE_and_le hs)

/-- Lebesgue integrability of `deriv (deriv (driftedVgDensity a b θ t))` on `ℝ` for `0 < a`,
`0 < b`, `0 < t`, and `3 < 2 * a * t`. -/
theorem integrable_deriv_deriv_driftedVgDensity {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 3 < 2 * a * t) (θ : ℝ) :
    Integrable (deriv (deriv (driftedVgDensity a b θ t))) volume := by
  have hkm : Measurable
      (fun p : ℝ × ℝ ↦ if 0 < p.1 then deriv (deriv (heatKernelPDE p.1)) p.2 else 0) := by
    rw [show (fun p : ℝ × ℝ ↦ if 0 < p.1 then deriv (deriv (heatKernelPDE p.1)) p.2 else 0) =
        fun p : ℝ × ℝ ↦
          if 0 < p.1 then (p.2 ^ 2 / (4 * p.1 ^ 2) - 1 / (2 * p.1)) * heatKernelPDE p.1 p.2
          else 0 from
      funext fun p ↦ by split_ifs with h <;> simp [h, deriv_deriv_heatKernelPDE_space_eq]]
    exact Measurable.ite (measurableSet_Ioi.preimage measurable_fst) (by fun_prop) (by fun_prop)
  exact integrable_integral_shift_mul_gammaSubordinatorDensity ha hb ht (by linarith) θ
    (continuous_deriv_deriv_driftedVgDensity ha hb ht hat θ)
    (fun x ↦ by
      rw [(hasDerivAt_deriv_driftedVgDensity_space ha hb ht hat θ x).deriv]
      exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
        rw [deriv_deriv_driftedHeatKernelPDE_space_eq θ hs x])
    hkm (fun s hs ↦ integrable_abs_deriv_deriv_heatKernelPDE_and_le hs)

private lemma vgDensity_eq_driftedVgDensity_zero (a b t : ℝ) :
    vgDensity a b t = driftedVgDensity a b 0 t :=
  funext fun x ↦ (driftedVgDensity_zero_drift a b t x).symm

/-- Spatial differentiability of `vgDensity a b t` for `1 < a * t`. -/
theorem differentiable_vgDensity {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hat : 1 < a * t) : Differentiable ℝ (vgDensity a b t) :=
  vgDensity_eq_driftedVgDensity_zero a b t ▸ differentiable_driftedVgDensity ha hb ht hat 0

/-- Spatial continuity of `deriv (vgDensity a b t)` for `1 < a * t`. -/
theorem continuous_deriv_vgDensity {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hat : 1 < a * t) : Continuous (deriv (vgDensity a b t)) :=
  vgDensity_eq_driftedVgDensity_zero a b t ▸ continuous_deriv_driftedVgDensity ha hb ht hat 0

/-- Second spatial differentiability of `vgDensity a b t` for `3 < 2 * a * t`. -/
theorem differentiable_deriv_vgDensity {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hat : 3 < 2 * a * t) : Differentiable ℝ (deriv (vgDensity a b t)) :=
  vgDensity_eq_driftedVgDensity_zero a b t ▸ differentiable_deriv_driftedVgDensity ha hb ht hat 0

/-- Spatial continuity of `deriv (deriv (vgDensity a b t))` for `3 < 2 * a * t`. -/
theorem continuous_deriv_deriv_vgDensity {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hat : 3 < 2 * a * t) : Continuous (deriv (deriv (vgDensity a b t))) :=
  vgDensity_eq_driftedVgDensity_zero a b t ▸ continuous_deriv_deriv_driftedVgDensity ha hb ht hat 0

/-- Uniform spatial bound on `vgDensity a b t` for `1 < a * t`. -/
theorem exists_bound_vgDensity {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hat : 1 < a * t) : ∃ M₀ : ℝ, ∀ x : ℝ, |vgDensity a b t x| ≤ M₀ :=
  vgDensity_eq_driftedVgDensity_zero a b t ▸ exists_bound_driftedVgDensity ha hb ht hat 0

/-- Uniform spatial bound on `deriv (vgDensity a b t)` for `1 < a * t`. -/
theorem exists_bound_deriv_vgDensity {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hat : 1 < a * t) : ∃ M₁ : ℝ, ∀ x : ℝ, |deriv (vgDensity a b t) x| ≤ M₁ :=
  vgDensity_eq_driftedVgDensity_zero a b t ▸ exists_bound_deriv_driftedVgDensity ha hb ht hat 0

/-- Uniform spatial bound on `deriv (deriv (vgDensity a b t))` for `3 < 2 * a * t`. -/
theorem exists_bound_deriv_deriv_vgDensity {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hat : 3 < 2 * a * t) : ∃ M₂ : ℝ, ∀ x : ℝ, |deriv (deriv (vgDensity a b t)) x| ≤ M₂ :=
  vgDensity_eq_driftedVgDensity_zero a b t ▸
    exists_bound_deriv_deriv_driftedVgDensity ha hb ht hat 0

/-- Lebesgue integrability of `deriv (vgDensity a b t)` on `ℝ` for `1 < a * t`. -/
theorem integrable_deriv_vgDensity {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hat : 1 < a * t) : Integrable (deriv (vgDensity a b t)) volume :=
  vgDensity_eq_driftedVgDensity_zero a b t ▸ integrable_deriv_driftedVgDensity ha hb ht hat 0

/-- Lebesgue integrability of `deriv (deriv (vgDensity a b t))` on `ℝ` for `3 < 2 * a * t`. -/
theorem integrable_deriv_deriv_vgDensity {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hat : 3 < 2 * a * t) : Integrable (deriv (deriv (vgDensity a b t))) volume :=
  vgDensity_eq_driftedVgDensity_zero a b t ▸ integrable_deriv_deriv_driftedVgDensity ha hb ht hat 0

/-- Vanishing of the first spatial derivative of `vgDensity a b t` at `x = 0`
for `1 < a * t`. -/
theorem deriv_vgDensity_zero {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hat : 1 < a * t) : deriv (vgDensity a b t) 0 = 0 := by
  have hcomp : HasDerivAt (vgDensity a b t ∘ Neg.neg) (deriv (vgDensity a b t) (-0) * (-1)) 0 :=
    ((differentiable_vgDensity ha hb ht hat (-0)).hasDerivAt).comp 0 (hasDerivAt_id' (0 : ℝ)).neg
  rw [show vgDensity a b t ∘ Neg.neg = vgDensity a b t from funext (vgDensity_neg_right a b t),
    neg_zero] at hcomp
  have hd : deriv (vgDensity a b t) 0 = deriv (vgDensity a b t) 0 * (-1) := hcomp.deriv
  linarith

end SpatialRegularity

/-! ### 2. Time Differentiability and Fourier Transforms (`1 < a * t`) -/

section TimeDifferentiability

private lemma continuousOn_deriv_Gamma_Ioi : ContinuousOn (deriv Real.Gamma) (Ioi 0) := by
  let H : Set ℂ := {z : ℂ | 0 < z.re}
  have hGamma_diff : DifferentiableOn ℂ Complex.Gamma H := fun z (hz : 0 < z.re) ↦
    (Complex.differentiableAt_Gamma z fun m hm ↦ by
      have : z.re = -(m : ℝ) := by
        simpa [Complex.neg_re, Complex.natCast_re] using congrArg Complex.re hm
      linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt
  have hderiv_cont : ContinuousOn (deriv Complex.Gamma) H :=
    (hGamma_diff.deriv (isOpen_lt continuous_const Complex.continuous_re)).continuousOn
  have heq : EqOn (deriv Real.Gamma) (fun u : ℝ ↦ (deriv Complex.Gamma (u : ℂ)).re) (Ioi 0) := by
    intro u (hu : 0 < u)
    have hcd : HasDerivAt Complex.Gamma (deriv Complex.Gamma (u : ℂ)) (u : ℂ) :=
      (Complex.differentiableAt_Gamma (u : ℂ) fun m hm ↦ by
        have : u = -(m : ℝ) := by
          simpa [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] using congrArg Complex.re hm
        linarith [Nat.cast_nonneg (α := ℝ) m]).hasDerivAt
    have hrd : HasDerivAt (fun x : ℝ ↦ (Complex.Gamma (x : ℂ)).re)
        (deriv Complex.Gamma (u : ℂ)).re u := hcd.real_of_complex
    rw [show (fun x : ℝ ↦ (Complex.Gamma (x : ℂ)).re) = Real.Gamma from
      funext fun x ↦ by rw [Complex.Gamma_ofReal, Complex.ofReal_re]] at hrd
    exact hrd.deriv
  exact ((Complex.continuous_re.comp_continuousOn
    (hderiv_cont.comp Complex.continuous_ofReal.continuousOn
      (fun u hu ↦ by simpa [H, mem_Ioi] using hu)))).congr heq

private noncomputable def gammaNormConst (a b τ : ℝ) : ℝ := b ^ (a * τ) / Real.Gamma (a * τ)

private noncomputable def gammaNormConstDeriv (a b τ : ℝ) : ℝ :=
  (a * Real.log b * b ^ (a * τ) * Real.Gamma (a * τ) -
    b ^ (a * τ) * (a * deriv Real.Gamma (a * τ))) / Real.Gamma (a * τ) ^ 2

private lemma hasDerivAt_gammaNormConst {a b τ : ℝ} (ha : 0 < a) (hb : 0 < b) (hτ : 0 < τ) :
    HasDerivAt (gammaNormConst a b) (gammaNormConstDeriv a b τ) τ := by
  have hat : 0 < a * τ := mul_pos ha hτ
  have hlin : HasDerivAt (fun u : ℝ ↦ a * u) a τ := by simpa using (hasDerivAt_id τ).const_mul a
  have hnum : HasDerivAt (fun u : ℝ ↦ b ^ (a * u)) (a * Real.log b * b ^ (a * τ)) τ :=
    (hlin.const_rpow hb).congr_deriv (by ring)
  have hden : HasDerivAt (fun u : ℝ ↦ Real.Gamma (a * u)) (a * deriv Real.Gamma (a * τ)) τ := by
    have hg : DifferentiableAt ℝ Real.Gamma (a * τ) :=
      Real.differentiableAt_Gamma fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    simpa [mul_comm, Function.comp_def] using hg.hasDerivAt.comp τ hlin
  exact hnum.div hden (Real.Gamma_pos_of_pos hat).ne'

private lemma continuousOn_gammaNormConst_Icc {a b t₁ t₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht₁ : 0 < t₁) : ContinuousOn (gammaNormConst a b) (Icc t₁ t₂) := fun _ hτ ↦
  (hasDerivAt_gammaNormConst ha hb (ht₁.trans_le hτ.1)).continuousAt.continuousWithinAt

private lemma continuousOn_gammaNormConstDeriv_Icc {a b t₁ t₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht₁ : 0 < t₁) : ContinuousOn (gammaNormConstDeriv a b) (Icc t₁ t₂) := by
  have hlin_cont : Continuous (fun u : ℝ ↦ a * u) := continuous_const.mul continuous_id
  have hGamma_cont : ContinuousOn (fun u : ℝ ↦ Real.Gamma (a * u)) (Icc t₁ t₂) := fun u hu ↦ by
    have hg : DifferentiableAt ℝ Real.Gamma (a * u) :=
      Real.differentiableAt_Gamma fun m hm ↦ by
        have : 0 < a * u := mul_pos ha (ht₁.trans_le hu.1); linarith [Nat.cast_nonneg (α := ℝ) m]
    exact hg.continuousAt.continuousWithinAt.comp
      (continuous_const.mul continuous_id).continuousWithinAt (fun _ _ ↦ mem_univ _)
  have hdGamma_cont : ContinuousOn (fun u : ℝ ↦ deriv Real.Gamma (a * u)) (Icc t₁ t₂) :=
    continuousOn_deriv_Gamma_Ioi.comp hlin_cont.continuousOn
      (fun u hu ↦ mul_pos ha (ht₁.trans_le hu.1))
  have hpow_cont : ContinuousOn (fun u : ℝ ↦ b ^ (a * u)) (Icc t₁ t₂) :=
    (continuous_const.rpow hlin_cont (fun _ ↦ Or.inl hb.ne')).continuousOn
  refine (((((continuousOn_const.mul hpow_cont).mul hGamma_cont).sub
    (hpow_cont.mul (continuousOn_const.mul hdGamma_cont)))).div (hGamma_cont.pow 2) ?_)
  exact fun u hu ↦ pow_ne_zero 2 (Real.Gamma_pos_of_pos (mul_pos ha (ht₁.trans_le hu.1))).ne'

private noncomputable def gammaSubordinatorDensityTimeDeriv (a b τ s : ℝ) : ℝ :=
  (gammaNormConstDeriv a b τ + gammaNormConst a b τ * (a * Real.log s)) *
    s ^ (a * τ - 1) * Real.exp (-b * s)

private lemma measurable_gammaSubordinatorDensityTimeDeriv (a b τ : ℝ) :
    Measurable (gammaSubordinatorDensityTimeDeriv a b τ) := by
  unfold gammaSubordinatorDensityTimeDeriv; fun_prop

private lemma hasDerivAt_gammaSubordinatorDensity_time {a b τ s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hτ : 0 < τ) (hs : 0 < s) :
    HasDerivAt (fun u : ℝ ↦ gammaSubordinatorDensity a b u s)
      (gammaSubordinatorDensityTimeDeriv a b τ s) τ := by
  have hev : (fun u : ℝ ↦ gammaSubordinatorDensity a b u s) =ᶠ[𝓝 τ]
      fun u : ℝ ↦ gammaNormConst a b u * s ^ (a * u - 1) * Real.exp (-b * s) := by
    filter_upwards [eventually_gt_nhds hτ] with u hu
    rw [gammaSubordinatorDensity_of_pos ha hb hu hs, gammaNormConst]
  have hpow : HasDerivAt (fun u : ℝ ↦ s ^ (a * u - 1)) (s ^ (a * τ - 1) * Real.log s * a) τ := by
    have hlin : HasDerivAt (fun u : ℝ ↦ a * u - 1) a τ := by
      simpa using ((hasDerivAt_id τ).const_mul a).sub_const 1
    exact (hlin.const_rpow hs).congr_deriv (by ring)
  refine (((((hasDerivAt_gammaNormConst ha hb hτ).mul hpow).mul_const (Real.exp (-b * s)))
    |>.congr_of_eventuallyEq hev)).congr_deriv ?_
  dsimp [gammaSubordinatorDensityTimeDeriv]; ring

private lemma integrableOn_mul_rpow_exp_neg_mul {b : ℝ} (K p : ℝ)
    (hb : 0 < b) (hp : 0 < p) :
    IntegrableOn (fun s : ℝ ↦ K * s ^ (p - 1) * Real.exp (-b * s)) (Ioi 0) := by
  refine IntegrableOn.congr_fun
    ((integrableOn_exp_neg_mul_gammaSubordinatorDensity hp hb one_pos le_rfl).const_mul
      (K / (b ^ p / Real.Gamma p))) (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
  rw [gammaSubordinatorDensity_of_pos hp hb one_pos hs, mul_one]
  field_simp [(Real.rpow_pos_of_pos hb p).ne', (Real.Gamma_pos_of_pos hp).ne']

private lemma integrableOn_ite_rpow_exp_neg_mul {b : ℝ} (K₁ p₁ K₂ p₂ : ℝ)
    (hb : 0 < b) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) :
    IntegrableOn (fun s : ℝ ↦
      if s ≤ 1 then K₁ * s ^ (p₁ - 1) * Real.exp (-b * s)
      else K₂ * s ^ (p₂ - 1) * Real.exp (-b * s)) (Ioi 0) := by
  refine ((integrableOn_mul_rpow_exp_neg_mul K₁ p₁ hb hp₁).add
    (integrableOn_mul_rpow_exp_neg_mul K₂ p₂ hb hp₂)).mono'
    (Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  have h1 : 0 ≤ K₁ * s ^ (p₁ - 1) * Real.exp (-b * s) :=
    mul_nonneg (mul_nonneg hK₁ (Real.rpow_nonneg hs.le _)) (Real.exp_nonneg _)
  have h2 : 0 ≤ K₂ * s ^ (p₂ - 1) * Real.exp (-b * s) :=
    mul_nonneg (mul_nonneg hK₂ (Real.rpow_nonneg hs.le _)) (Real.exp_nonneg _)
  dsimp only [Pi.add_apply]; split_ifs
  · rw [Real.norm_eq_abs, abs_of_nonneg h1]; linarith
  · rw [Real.norm_eq_abs, abs_of_nonneg h2]; linarith

private lemma exists_timeDeriv_dominator {a b t₁ t₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) (hat₁ : 1 < a * t₁) :
    ∃ B : ℝ → ℝ,
      Measurable B ∧ (∀ s > 0, 0 ≤ B s) ∧
      (∀ τ ∈ Icc t₁ t₂, ∀ s > 0, |gammaSubordinatorDensityTimeDeriv a b τ s| ≤ B s) ∧
      IntegrableOn B (Ioi 0) ∧ IntegrableOn (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ)) * B s) (Ioi 0) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_gammaNormConst_Icc (t₂ := t₂) ha hb ht₁)
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_gammaNormConstDeriv_Icc (t₂ := t₂) ha hb ht₁)
  let C₀ : ℝ := max M₀ 0; let C₁ : ℝ := max M₁ 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _; have hC₁ : 0 ≤ C₁ := le_max_right _ _
  let δ : ℝ := (a * t₁ - 1) / 2; have hδ : 0 < δ := by dsimp [δ]; linarith
  let K₁ : ℝ := C₁ + C₀ * a * δ⁻¹; let K₂ : ℝ := C₁ + C₀ * a
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  have ht₂ : 0 < t₂ := ht₁.trans ht₁₂
  let B : ℝ → ℝ := fun s ↦
    if s ≤ 1 then K₁ * s ^ (a * t₁ - 1 - δ) * Real.exp (-b * s)
    else K₂ * s ^ (a * t₂) * Real.exp (-b * s)
  refine ⟨B, Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop), ?_, ?_, ?_, ?_⟩
  · intro s hs; dsimp [B]; split_ifs <;> positivity
  · intro τ hτ s hs
    have hc₀ : |gammaNormConst a b τ| ≤ C₀ :=
      le_trans (by simpa [Real.norm_eq_abs] using hM₀ τ hτ) (le_max_left _ _)
    have hc₁ : |gammaNormConstDeriv a b τ| ≤ C₁ :=
      le_trans (by simpa [Real.norm_eq_abs] using hM₁ τ hτ) (le_max_left _ _)
    have hcoeff : |gammaNormConstDeriv a b τ + gammaNormConst a b τ * (a * Real.log s)| ≤
        C₁ + C₀ * (a * |Real.log s|) := by
      calc |gammaNormConstDeriv a b τ + gammaNormConst a b τ * (a * Real.log s)|
          ≤ |gammaNormConstDeriv a b τ| + |gammaNormConst a b τ * (a * Real.log s)| :=
            abs_add_le _ _
        _ = |gammaNormConstDeriv a b τ| + |gammaNormConst a b τ| * (a * |Real.log s|) := by
            rw [abs_mul, abs_mul, abs_of_pos ha]
        _ ≤ C₁ + C₀ * (a * |Real.log s|) :=
            add_le_add hc₁ (mul_le_mul_of_nonneg_right hc₀ (by positivity))
    dsimp [gammaSubordinatorDensityTimeDeriv, B]
    rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs _), abs_of_pos (Real.exp_pos _)]
    split_ifs with hs1
    · have hlog_bd : -Real.log s ≤ δ⁻¹ * s ^ (-δ) := by
        have h1 : Real.log ((s⁻¹) ^ δ) ≤ (s⁻¹) ^ δ := by
          linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (inv_pos.mpr hs) δ)]
        rw [Real.log_rpow (inv_pos.mpr hs), Real.log_inv, Real.inv_rpow hs.le,
          ← Real.rpow_neg hs.le] at h1
        exact (le_div_iff₀' hδ).mpr h1 |>.trans_eq (div_eq_inv_mul _ _)
      have h1_le : 1 ≤ s ^ (-δ) := by
        rw [Real.rpow_neg hs.le, ← Real.inv_rpow hs.le]
        exact Real.one_le_rpow ((one_le_inv₀ hs).mpr hs1) hδ.le
      have hpref : (C₁ + C₀ * (a * |Real.log s|)) * s ^ (a * τ - 1) ≤
          K₁ * s ^ (a * t₁ - 1 - δ) := by
        rw [abs_of_nonpos (Real.log_nonpos hs.le hs1)]
        calc (C₁ + C₀ * (a * (-Real.log s))) * s ^ (a * τ - 1)
            ≤ (C₁ * s ^ (-δ) + C₀ * (a * (δ⁻¹ * s ^ (-δ)))) * s ^ (a * t₁ - 1) := by
              refine mul_le_mul (add_le_add (le_mul_of_one_le_right hC₁ h1_le)
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_bd ha.le) hC₀))
                (Real.rpow_le_rpow_of_exponent_ge hs hs1 (by nlinarith [hτ.1, ha]))
                (Real.rpow_nonneg hs.le _) (by positivity)
          _ = K₁ * (s ^ (a * t₁ - 1) * s ^ (-δ)) := by dsimp [K₁]; ring
          _ = K₁ * s ^ (a * t₁ - 1 - δ) := by rw [← Real.rpow_add hs, ← sub_eq_add_neg]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hs.le _)).trans hpref)
        (Real.exp_nonneg _)
    · push Not at hs1
      have hspow_s : s ^ (a * t₂ - 1) * s = s ^ (a * t₂) := by
        conv_rhs => rw [show a * t₂ = (a * t₂ - 1) + 1 by ring, Real.rpow_add hs, Real.rpow_one]
      have hpref : (C₁ + C₀ * (a * |Real.log s|)) * s ^ (a * τ - 1) ≤ K₂ * s ^ (a * t₂) := by
        rw [abs_of_pos (Real.log_pos hs1)]
        calc (C₁ + C₀ * (a * Real.log s)) * s ^ (a * τ - 1)
            ≤ (C₁ * s + C₀ * (a * s)) * s ^ (a * t₂ - 1) := by
              refine mul_le_mul (add_le_add (le_mul_of_one_le_right hC₁ hs1.le)
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (by linarith [Real.log_le_sub_one_of_pos hs]) ha.le) hC₀))
                (Real.rpow_le_rpow_of_exponent_le hs1.le (by nlinarith [hτ.2, ha]))
                (Real.rpow_nonneg hs.le _) (by positivity)
          _ = K₂ * (s ^ (a * t₂ - 1) * s) := by dsimp [K₂]; ring
          _ = K₂ * s ^ (a * t₂) := by rw [hspow_s]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hs.le _)).trans hpref)
        (Real.exp_nonneg _)
  · exact (integrableOn_ite_rpow_exp_neg_mul K₁ (a * t₁ - δ) K₂ (a * t₂ + 1) hb
      (by dsimp [δ]; linarith) (by positivity) hK₁ hK₂).congr_fun
      (fun s _ ↦ by dsimp [B]; split_ifs <;> · congr 2; congr 1; ring) measurableSet_Ioi
  · exact (integrableOn_ite_rpow_exp_neg_mul K₁ (a * t₁ - 1 / 2 - δ) K₂ (a * t₂ + 1 / 2) hb
      (by dsimp [δ]; linarith) (by positivity) hK₁ hK₂).congr_fun
      (fun s (hs : 0 < s) ↦ by
        dsimp [B]; split_ifs <;>
        · rw [← mul_assoc, mul_left_comm (s ^ (-(1 / 2 : ℝ))), ← Real.rpow_add hs]
          congr 2; congr 1; ring) measurableSet_Ioi

private lemma exists_Ioo_sub_lt_of_one_lt {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hat : 1 < a * t) :
    ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t ∧ t < t₂ ∧ 1 < a * t₁ := by
  refine ⟨(t + 1 / a) / 2, t + 1, by positivity, ?_, by linarith, ?_⟩
  · have : 1 / a < t := (div_lt_iff₀ ha).mpr (by linarith)
    linarith
  · have : a * ((t + 1 / a) / 2) = (a * t + 1) / 2 := by field_simp [ha.ne']
    linarith

private lemma hasDerivAt_driftedVgDensity_time_aux {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < a * t) (θ x : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ driftedVgDensity a b θ τ x)
      (∫ s in Ioi (0 : ℝ),
        driftedHeatKernelPDE θ s x * gammaSubordinatorDensityTimeDeriv a b t s) t := by
  obtain ⟨t₁, t₂, ht₁, ht₁_lt, ht_lt₂, hat₁⟩ := exists_Ioo_sub_lt_of_one_lt ha ht hat
  obtain ⟨B, _, _, hB_le, _, hB_half⟩ :=
    exists_timeDeriv_dominator ha hb ht₁ (ht₁_lt.trans ht_lt₂) hat₁
  let c : ℝ := (4 * Real.pi) ^ (-(1 / 2 : ℝ))
  have hev : (fun τ : ℝ ↦ driftedVgDensity a b θ τ x) =ᶠ[𝓝 t] fun τ : ℝ ↦
      ∫ s in Ioi (0 : ℝ), driftedHeatKernelPDE θ s x * gammaSubordinatorDensity a b τ s := by
    filter_upwards [Ioo_mem_nhds ht₁_lt ht_lt₂] with τ hτ
    exact driftedVgDensity_of_pos ha hb (ht₁.trans hτ.1) θ x
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Ioo t₁ t₂) (x₀ := t) (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun τ s ↦ driftedHeatKernelPDE θ s x * gammaSubordinatorDensity a b τ s)
    (F' := fun τ s ↦ driftedHeatKernelPDE θ s x * gammaSubordinatorDensityTimeDeriv a b τ s)
    (bound := fun s ↦ c * (s ^ (-(1 / 2 : ℝ)) * B s))
    (isOpen_Ioo.mem_nhds ⟨ht₁_lt, ht_lt₂⟩)
    (Eventually.of_forall fun τ ↦
      aestronglyMeasurable_driftedHeatKernelPDE_mul (measurable_gammaSubordinatorDensity a b τ) θ x)
    (((integrableOn_rpow_mul_gammaSubordinatorDensity (-(1 / 2 : ℝ)) ha hb ht
      (by linarith)).const_mul c).mono'
      (aestronglyMeasurable_driftedHeatKernelPDE_mul
        (measurable_gammaSubordinatorDensity a b t) θ x)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
        exact (norm_driftedHeatKernelPDE_mul_le hs).trans_eq (mul_assoc _ _ _)))
    (aestronglyMeasurable_driftedHeatKernelPDE_mul
      (measurable_gammaSubordinatorDensityTimeDeriv a b t) θ x)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s) τ hτ
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (driftedHeatKernelPDE_nonneg θ s x),
        driftedHeatKernelPDE_apply]
      calc heatKernelPDE s (x - θ * s) * |gammaSubordinatorDensityTimeDeriv a b τ s|
          ≤ (c * s ^ (-(1 / 2 : ℝ))) * B s :=
            mul_le_mul (heatKernelPDE_le_rpow hs (x - θ * s))
              (hB_le τ ⟨hτ.1.le, hτ.2.le⟩ s hs) (abs_nonneg _) (by positivity)
        _ = c * (s ^ (-(1 / 2 : ℝ)) * B s) := by ring)
    (hB_half.const_mul c)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s) τ hτ
      exact (hasDerivAt_gammaSubordinatorDensity_time ha hb (ht₁.trans hτ.1) hs).const_mul _)
  exact hd.2.congr_of_eventuallyEq hev

/-- Time differentiability of `τ ↦ driftedVgDensity a b θ τ x` at `t` for `1 < a * t`. -/
theorem differentiableAt_driftedVgDensity_time {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < a * t) (θ x : ℝ) :
    DifferentiableAt ℝ (fun τ : ℝ ↦ driftedVgDensity a b θ τ x) t :=
  (hasDerivAt_driftedVgDensity_time_aux ha hb ht hat θ x).differentiableAt

/-- Spatial continuity of `x ↦ deriv (fun τ : ℝ ↦ driftedVgDensity a b θ τ x) t` for
`1 < a * t`. -/
theorem continuous_deriv_driftedVgDensity_time {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < a * t) (θ : ℝ) :
    Continuous (fun x : ℝ ↦ deriv (fun τ : ℝ ↦ driftedVgDensity a b θ τ x) t) := by
  have heq : (fun x : ℝ ↦ deriv (fun τ : ℝ ↦ driftedVgDensity a b θ τ x) t) = fun x : ℝ ↦
      ∫ s in Ioi (0 : ℝ),
        driftedHeatKernelPDE θ s x * gammaSubordinatorDensityTimeDeriv a b t s :=
    funext fun x ↦ (hasDerivAt_driftedVgDensity_time_aux ha hb ht hat θ x).deriv
  rw [heq]
  obtain ⟨t₁, t₂, ht₁, ht₁_lt, ht_lt₂, hat₁⟩ := exists_Ioo_sub_lt_of_one_lt ha ht hat
  obtain ⟨B, _, _, hB_le, _, hB_half⟩ :=
    exists_timeDeriv_dominator ha hb ht₁ (ht₁_lt.trans ht_lt₂) hat₁
  let c : ℝ := (4 * Real.pi) ^ (-(1 / 2 : ℝ))
  refine continuous_of_dominated (bound := fun s : ℝ ↦ c * (s ^ (-(1 / 2 : ℝ)) * B s))
    (aestronglyMeasurable_driftedHeatKernelPDE_mul
      (measurable_gammaSubordinatorDensityTimeDeriv a b t) θ)
    (fun x ↦ ?_) (hB_half.const_mul c) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (driftedHeatKernelPDE_nonneg θ s x),
      driftedHeatKernelPDE_apply]
    calc heatKernelPDE s (x - θ * s) * |gammaSubordinatorDensityTimeDeriv a b t s|
        ≤ (c * s ^ (-(1 / 2 : ℝ))) * B s :=
          mul_le_mul (heatKernelPDE_le_rpow hs (x - θ * s))
            (hB_le t ⟨ht₁_lt.le, ht_lt₂.le⟩ s hs) (abs_nonneg _) (by positivity)
      _ = c * (s ^ (-(1 / 2 : ℝ)) * B s) := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (_ : 0 < s)
    exact ((contDiff_heatKernelPDE s).continuous.comp
      (continuous_id.sub continuous_const)).mul_const _

/-- Lebesgue integrability of `x ↦ deriv (fun τ : ℝ ↦ driftedVgDensity a b θ τ x) t` on `ℝ` for
`1 < a * t`. -/
theorem integrable_deriv_driftedVgDensity_time {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < a * t) (θ : ℝ) :
    Integrable (fun x : ℝ ↦ deriv (fun τ : ℝ ↦ driftedVgDensity a b θ τ x) t) volume := by
  refine ⟨(continuous_deriv_driftedVgDensity_time ha hb ht hat θ).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  obtain ⟨t₁, t₂, ht₁, ht₁_lt, ht_lt₂, hat₁⟩ := exists_Ioo_sub_lt_of_one_lt ha ht hat
  obtain ⟨B, _, _, hB_le, hB_int, _⟩ :=
    exists_timeDeriv_dominator ha hb ht₁ (ht₁_lt.trans ht_lt₂) hat₁
  have hle : ∫⁻ x : ℝ, ‖deriv (fun τ : ℝ ↦ driftedVgDensity a b θ τ x) t‖ₑ ≤
      ∫⁻ x : ℝ, ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal
          (|heatKernelPDE s (x - θ * s)| * |gammaSubordinatorDensityTimeDeriv a b t s|) := by
    refine lintegral_mono fun x ↦ ?_
    rw [(hasDerivAt_driftedVgDensity_time_aux ha hb ht hat θ x).deriv]
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
    refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_mul, driftedHeatKernelPDE_apply]
  have hBg :
      IntegrableOn (fun s : ℝ ↦ 1 * |gammaSubordinatorDensityTimeDeriv a b t s|) (Ioi 0) := by
    refine hB_int.mono' (measurable_const.mul
      (measurable_gammaSubordinatorDensityTimeDeriv a b t).norm).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rw [Real.norm_eq_abs, one_mul, abs_abs]
    exact hB_le t ⟨ht₁_lt.le, ht_lt₂.le⟩ s hs
  have hkm : Measurable (fun p : ℝ × ℝ ↦ if 0 < p.1 then heatKernelPDE p.1 p.2 else 0) := by
    rw [show (fun p : ℝ × ℝ ↦ if 0 < p.1 then heatKernelPDE p.1 p.2 else 0) =
        Function.uncurry heatKernelPDE from funext fun p ↦ by
      by_cases h : 0 < p.1
      · simp [h, Function.uncurry]
      · simp [h, Function.uncurry, heatKernelPDE_of_nonpos (not_lt.mp h)]]
    exact measurable_uncurry_heatKernelPDE
  exact hle.trans_lt (lintegral_lintegral_shift_mul_lt_top (k := heatKernelPDE)
    (B := fun _ : ℝ ↦ (1 : ℝ)) θ hkm
    (measurable_gammaSubordinatorDensityTimeDeriv a b t).norm (by fun_prop)
    (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ zero_le_one)
    (fun s hs ↦ ⟨(integrable_heatKernelPDE hs).norm, by
      rw [show (fun y : ℝ ↦ |heatKernelPDE s y|) = heatKernelPDE s from
        funext fun y ↦ abs_of_nonneg (heatKernelPDE_nonneg s y)]
      exact (integral_heatKernelPDE hs).le⟩)
    hBg)

private lemma norm_cexp_I_mul_ofReal (ξ x : ℝ) :
    ‖Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))‖ = 1 := by
  rw [show Complex.I * (ξ : ℂ) * (x : ℂ) = ((ξ * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma re_neg_mul_ofReal_nonpos {w : ℂ} (hw : 0 ≤ w.re) {s : ℝ} (hs : 0 ≤ s) :
    (-w * (s : ℂ)).re ≤ 0 := by
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
    Complex.ofReal_im, mul_zero, sub_zero]
  nlinarith

private lemma integrable_uncurry_cexp_driftedHeatKernelPDE_mul
    {g : ℝ → ℝ} {B : ℝ → ℝ} (θ ξ : ℝ)
    (hg_meas : Measurable g) (hB_meas : Measurable B) (hB_nn : ∀ s > 0, 0 ≤ B s)
    (hg_le : ∀ s > 0, |g s| ≤ B s) (hB_int : IntegrableOn B (Ioi 0)) :
    Integrable (Function.uncurry fun x s : ℝ ↦
      Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) *
        ((driftedHeatKernelPDE θ s x * g s : ℝ) : ℂ))
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let F : ℝ → ℝ → ℂ := fun x s ↦ Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) *
    ((driftedHeatKernelPDE θ s x * g s : ℝ) : ℂ)
  have hm : Measurable (Function.uncurry F) :=
    (Continuous.measurable (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      Complex.exp (Complex.I * (ξ : ℂ) * (p.1 : ℂ)))).mul
      (Complex.continuous_ofReal.measurable.comp
        ((measurable_uncurry_heatKernelPDE.comp
          (measurable_snd.prodMk (measurable_fst.sub (measurable_const.mul measurable_snd)))).mul
          (hg_meas.comp measurable_snd)))
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod_symm _ hm.eNorm.aemeasurable]
  have hinner : ∀ s : ℝ, 0 < s → (∫⁻ x : ℝ, ‖F x s‖ₑ) ≤ ENNReal.ofReal (B s) := by
    intro s hs
    let φ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (driftedHeatKernelPDE θ s x)
    have hφ : Measurable φ := ENNReal.measurable_ofReal.comp (measurable_driftedHeatKernelPDE θ s)
    have hcongr : (fun x : ℝ ↦ ‖F x s‖ₑ) = fun x : ℝ ↦ ENNReal.ofReal |g s| * φ x := by
      ext x; dsimp [F, φ]
      rw [eNorm_mul, ← eNorm_norm (Complex.exp _), norm_cexp_I_mul_ofReal, eNorm_one, one_mul,
        ← eNorm_norm ((heatKernelPDE s (x - θ * s) * g s : ℝ) : ℂ), Complex.norm_real,
        Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs, abs_abs, abs_mul,
        abs_of_nonneg (heatKernelPDE_nonneg s _), mul_comm, ENNReal.ofReal_mul (abs_nonneg _)]
    rw [hcongr, lintegral_const_mul (ENNReal.ofReal |g s|) hφ]
    dsimp only [φ]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_driftedHeatKernelPDE θ hs)
        (ae_of_all _ (driftedHeatKernelPDE_nonneg θ s)),
      integral_driftedHeatKernelPDE θ hs, ENNReal.ofReal_one, mul_one]
    exact ENNReal.ofReal_le_ofReal (hg_le s hs)
  calc ∫⁻ s : ℝ in Ioi (0 : ℝ), ∫⁻ x : ℝ, ‖F x s‖ₑ
      ≤ ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (B s) :=
        setLIntegral_mono_ae (ENNReal.measurable_ofReal.comp hB_meas).aemeasurable
          (ae_of_all _ fun s (hs : 0 < s) ↦ hinner s hs)
    _ < ⊤ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hB_int
          ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s (hs : 0 < s) ↦ hB_nn s hs))]
        exact ENNReal.ofReal_lt_top

private lemma angularFourierPos_integral_driftedHeatKernelPDE_mul
    {g : ℝ → ℝ} {B : ℝ → ℝ} (θ ξ : ℝ)
    (hg_meas : Measurable g) (hB_meas : Measurable B) (hB_nn : ∀ s > 0, 0 ≤ B s)
    (hg_le : ∀ s > 0, |g s| ≤ B s) (hB_int : IntegrableOn B (Ioi 0)) :
    MeasureTheory.angularFourierPos
        (fun x : ℝ ↦ Complex.ofReal
          (∫ s in Ioi (0 : ℝ), driftedHeatKernelPDE θ s x * g s)) ξ =
      ∫ s in Ioi (0 : ℝ),
        Complex.exp (-((ξ : ℂ) ^ 2 - Complex.I * (ξ : ℂ) * (θ : ℂ)) * s) * (g s : ℂ) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℂ := fun x s ↦ Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) *
    ((driftedHeatKernelPDE θ s x * g s : ℝ) : ℂ)
  have hF_int :=
    integrable_uncurry_cexp_driftedHeatKernelPDE_mul θ ξ hg_meas hB_meas hB_nn hg_le hB_int
  rw [MeasureTheory.angularFourierPos_def]
  have hlhs : (∫ x : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) *
        Complex.ofReal (∫ s in Ioi (0 : ℝ), driftedHeatKernelPDE θ s x * g s)) =
      ∫ x : ℝ, ∫ s : ℝ, F x s ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp [F, μ]; rw [← integral_complex_ofReal, ← integral_const_mul]
  rw [hlhs, integral_integral_swap hF_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hsplit : (fun x : ℝ ↦ F x s) = fun x : ℝ ↦
      (Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * (driftedHeatKernelPDE θ s x : ℂ)) *
        (g s : ℂ) := by ext x; dsimp [F]; rw [Complex.ofReal_mul]; ring
  rw [hsplit, integral_mul_const, ← MeasureTheory.angularFourierPos_def,
    angularFourierPos_driftedHeatKernelPDE hs θ ξ]
  congr 2; ring

private lemma integral_cexp_neg_quad_mul_gammaSubordinatorDensity {a b τ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hτ : 0 < τ) (θ ξ : ℝ) :
    (∫ s in Ioi (0 : ℝ),
      Complex.exp (-((ξ : ℂ) ^ 2 - Complex.I * (ξ : ℂ) * (θ : ℂ)) * s) *
        (gammaSubordinatorDensity a b τ s : ℂ)) =
      (1 + ((ξ : ℂ) ^ 2 - Complex.I * (ξ : ℂ) * (θ : ℂ)) / b) ^ (-(a * τ : ℂ)) := by
  have heq : (fun x : ℝ ↦ Complex.ofReal
        (∫ s in Ioi (0 : ℝ), driftedHeatKernelPDE θ s x * gammaSubordinatorDensity a b τ s)) =
      fun x : ℝ ↦ (driftedVgDensity a b θ τ x : ℂ) := by
    ext x; congr 1; exact (driftedVgDensity_of_pos ha hb hτ θ x).symm
  rw [← angularFourierPos_integral_driftedHeatKernelPDE_mul θ ξ
      (measurable_gammaSubordinatorDensity a b τ) (measurable_gammaSubordinatorDensity a b τ)
      (fun s _ ↦ gammaSubordinatorDensity_nonneg a b τ s)
      (fun s _ ↦ by rw [abs_of_nonneg (gammaSubordinatorDensity_nonneg a b τ s)])
      (by simpa using integrableOn_exp_neg_mul_gammaSubordinatorDensity ha hb hτ le_rfl),
    heq, angularFourierPos_driftedVgDensity ha hb hτ θ ξ]
  congr 1; ring

/-- Forward-phase angular Fourier transform of
`x ↦ deriv (fun τ : ℝ ↦ driftedVgDensity a b θ τ x) t` for `1 < a * t`. -/
theorem angularFourierPos_deriv_driftedVgDensity_time {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < a * t) (θ ξ : ℝ) :
    MeasureTheory.angularFourierPos
        (fun x : ℝ ↦ Complex.ofReal (deriv (fun τ : ℝ ↦ driftedVgDensity a b θ τ x) t)) ξ =
      -(a : ℂ) * Complex.log (1 - Complex.I * ξ * (θ / b) + (ξ : ℂ) ^ 2 / b) *
        (1 - Complex.I * ξ * (θ / b) + (ξ : ℂ) ^ 2 / b) ^ (-(a * t : ℂ)) := by
  obtain ⟨t₁, t₂, ht₁, ht₁_lt, ht_lt₂, hat₁⟩ := exists_Ioo_sub_lt_of_one_lt ha ht hat
  obtain ⟨B, hB_meas, hB_nn, hB_le, hB_int, _⟩ :=
    exists_timeDeriv_dominator ha hb ht₁ (ht₁_lt.trans ht_lt₂) hat₁
  have heq : (fun x : ℝ ↦ Complex.ofReal (deriv (fun τ : ℝ ↦ driftedVgDensity a b θ τ x) t)) =
      fun x : ℝ ↦ Complex.ofReal (∫ s in Ioi (0 : ℝ),
        driftedHeatKernelPDE θ s x * gammaSubordinatorDensityTimeDeriv a b t s) := by
    ext x; congr 1; exact (hasDerivAt_driftedVgDensity_time_aux ha hb ht hat θ x).deriv
  rw [heq, angularFourierPos_integral_driftedHeatKernelPDE_mul θ ξ
    (measurable_gammaSubordinatorDensityTimeDeriv a b t) hB_meas hB_nn
    (fun s hs ↦ hB_le t ⟨ht₁_lt.le, ht_lt₂.le⟩ s hs) hB_int]
  let w : ℂ := (ξ : ℂ) ^ 2 - Complex.I * (ξ : ℂ) * (θ : ℂ)
  have hw_re : 0 ≤ w.re := by
    dsimp [w]; simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, sub_zero, mul_zero]
    rw [← Complex.ofReal_pow, Complex.ofReal_re]; exact sq_nonneg ξ
  let Φ : ℝ → ℂ := fun τ ↦
    ∫ s in Ioi (0 : ℝ), Complex.exp (-w * s) * (gammaSubordinatorDensity a b τ s : ℂ)
  let Ψ : ℝ → ℂ := fun τ ↦ (1 + w / b) ^ (-(a * τ : ℂ))
  have hmeas_c : ∀ g : ℝ → ℝ, Measurable g →
      AEStronglyMeasurable (fun s : ℝ ↦ Complex.exp (-w * s) * (g s : ℂ))
        (volume.restrict (Ioi (0 : ℝ))) := fun g hg ↦
    ((Continuous.measurable (by fun_prop : Continuous fun s : ℝ ↦ Complex.exp (-w * (s : ℂ)))).mul
      (Complex.continuous_ofReal.measurable.comp hg)).aestronglyMeasurable
  have hΦ_deriv : HasDerivAt Φ
      (∫ s in Ioi (0 : ℝ),
        Complex.exp (-w * s) * (gammaSubordinatorDensityTimeDeriv a b t s : ℂ)) t :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Ioo t₁ t₂) (x₀ := t) (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := fun τ s ↦ Complex.exp (-w * s) * (gammaSubordinatorDensity a b τ s : ℂ))
      (F' := fun τ s ↦ Complex.exp (-w * s) * (gammaSubordinatorDensityTimeDeriv a b τ s : ℂ))
      (bound := B) (isOpen_Ioo.mem_nhds ⟨ht₁_lt, ht_lt₂⟩)
      (Eventually.of_forall fun τ ↦ hmeas_c _ (measurable_gammaSubordinatorDensity a b τ))
      ((integrableOn_exp_neg_mul_gammaSubordinatorDensity ha hb ht le_rfl).mono'
        (hmeas_c _ (measurable_gammaSubordinatorDensity a b t))
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs ↦ by
          rw [norm_mul, Complex.norm_exp, Complex.norm_real,
            Real.norm_of_nonneg (gammaSubordinatorDensity_nonneg a b t s)]
          simpa using mul_le_of_le_one_left (gammaSubordinatorDensity_nonneg a b t s)
            (Real.exp_le_one_iff.mpr (re_neg_mul_ofReal_nonpos hw_re hs.le)))))
      (hmeas_c _ (measurable_gammaSubordinatorDensityTimeDeriv a b t))
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs τ hτ ↦ by
        rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (abs_nonneg _)
          (Real.exp_le_one_iff.mpr (re_neg_mul_ofReal_nonpos hw_re hs.le))).trans
          (hB_le τ ⟨hτ.1.le, hτ.2.le⟩ s hs)))
      hB_int
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs τ hτ ↦ by
        simpa using ((hasDerivAt_gammaSubordinatorDensity_time ha hb
          (ht₁.trans hτ.1) hs).ofReal_comp).const_mul (Complex.exp (-w * s))))).2
  have hbase_re : 0 < (1 + w / b).re := by
    simp only [Complex.add_re, Complex.one_re, Complex.div_ofReal_re]
    linarith [div_pos (by linarith : 0 < b + w.re) hb,
      show 1 + w.re / b = (b + w.re) / b by field_simp [hb.ne']]
  have hbase_ne : 1 + w / b ≠ 0 := fun h0 ↦ by simp [h0] at hbase_re
  have hΨ_deriv : HasDerivAt Ψ
      (-(a : ℂ) * Complex.log (1 + w / b) * (1 + w / b) ^ (-(a * t : ℂ))) t := by
    rw [show Ψ = fun τ : ℝ ↦ Complex.exp (Complex.log (1 + w / b) * (-(a : ℂ) * (τ : ℂ))) from
      funext fun τ ↦ by dsimp [Ψ]; rw [Complex.cpow_def_of_ne_zero hbase_ne]; congr 1; ring]
    have hlin : HasDerivAt (fun u : ℝ ↦ Complex.log (1 + w / b) * (-(a : ℂ) * (u : ℂ)))
        (Complex.log (1 + w / b) * (-(a : ℂ))) t := by
      simpa using (((hasDerivAt_id t).ofReal_comp.const_mul (-(a : ℂ))).const_mul
        (Complex.log (1 + w / b)))
    refine (hlin.cexp).congr_deriv ?_
    rw [← Complex.cpow_def_of_ne_zero hbase_ne]; simp only [neg_mul]; ring
  have hΦΨ : Φ =ᶠ[𝓝 t] Ψ := by
    filter_upwards [eventually_gt_nhds ht] with τ hτ
    exact integral_cexp_neg_quad_mul_gammaSubordinatorDensity ha hb hτ θ ξ
  rw [hΦ_deriv.unique (hΨ_deriv.congr_of_eventuallyEq hΦΨ),
    show 1 + w / b = 1 - Complex.I * ξ * (θ / b) + (ξ : ℂ) ^ 2 / b by dsimp [w]; ring]

/-- Time differentiability of `τ ↦ vgDensity a b τ x` at `t` for `1 < a * t`. -/
theorem differentiableAt_vgDensity_time {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < a * t) (x : ℝ) :
    DifferentiableAt ℝ (fun τ : ℝ ↦ vgDensity a b τ x) t := by
  simpa only [← driftedVgDensity_zero_drift] using
    differentiableAt_driftedVgDensity_time ha hb ht hat 0 x

/-- Spatial continuity of `x ↦ deriv (fun τ : ℝ ↦ vgDensity a b τ x) t` for `1 < a * t`. -/
theorem continuous_deriv_vgDensity_time {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < a * t) :
    Continuous (fun x : ℝ ↦ deriv (fun τ : ℝ ↦ vgDensity a b τ x) t) := by
  simpa only [← driftedVgDensity_zero_drift] using
    continuous_deriv_driftedVgDensity_time ha hb ht hat 0

/-- Lebesgue integrability of `x ↦ deriv (fun τ : ℝ ↦ vgDensity a b τ x) t` on `ℝ` for
`1 < a * t`. -/
theorem integrable_deriv_vgDensity_time {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < a * t) :
    Integrable (fun x : ℝ ↦ deriv (fun τ : ℝ ↦ vgDensity a b τ x) t) volume := by
  simpa only [← driftedVgDensity_zero_drift] using
    integrable_deriv_driftedVgDensity_time ha hb ht hat 0

/-- Forward-phase angular Fourier transform of `x ↦ deriv (fun τ : ℝ ↦ vgDensity a b τ x) t`
for `1 < a * t`. -/
theorem angularFourierPos_deriv_vgDensity_time {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < a * t) (ξ : ℝ) :
    MeasureTheory.angularFourierPos
        (fun x : ℝ ↦ Complex.ofReal (deriv (fun τ : ℝ ↦ vgDensity a b τ x) t)) ξ =
      -(a : ℂ) * (Real.log (1 + ξ ^ 2 / b) : ℂ) *
        Complex.exp (-(a * t : ℂ) * (Real.log (1 + ξ ^ 2 / b) : ℂ)) := by
  simp_rw [← driftedVgDensity_zero_drift]
  rw [angularFourierPos_deriv_driftedVgDensity_time ha hb ht hat 0 ξ,
    show 1 - Complex.I * (ξ : ℂ) * ((0 : ℝ) / b) + (ξ : ℂ) ^ 2 / b =
      ((1 + ξ ^ 2 / b : ℝ) : ℂ) by simp,
    ← Complex.ofReal_log (by positivity : 0 ≤ 1 + ξ ^ 2 / b),
    show ((1 + ξ ^ 2 / b : ℝ) : ℂ) = 1 + (ξ : ℂ) ^ 2 / b by push_cast; ring,
    ← cexp_neg_mul_log_one_add_sq_div_eq_cpow hb a t ξ]

end TimeDifferentiability

/-! ### 3. Non-Local Equations and Phillips Kolmogorov Forward Equation (`1 < a * t`) -/

section NonlocalEquations

/-- **Theorem 3.1 (`\label{thm:non-local}`, lines 263–283)**: for `0 < a`, `0 < b`, `0 < t`,
`1 < 2 * a * t`, and all `x : ℝ` (including `x = 0`),
$$\frac{\partial}{\partial t} p(t, x) =
  -\left(\mathcal{D}_{a,\sqrt{b}}^+ p(t, x) + \mathcal{D}_{a,\sqrt{b}}^- p(t, x)\right).$$ -/
theorem deriv_vgDensity_time_eq_neg_add_generalizedWeylDeriv {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < 2 * a * t) (x : ℝ) :
    deriv (fun τ : ℝ ↦ vgDensity a b τ x) t =
      -(generalizedWeylDerivPos a (Real.sqrt b) (vgDensity a b t) x +
        generalizedWeylDerivNeg a (Real.sqrt b) (vgDensity a b t) x) :=
  deriv_vgDensity_time_eq_neg_add_generalizedWeylDeriv_of_two_mul_gt_one ha hb ht hat x

/-- **Phillips Kolmogorov forward equation (`\eqref{eq:Phillips}`, lines 156–161)**:
$\partial_t p(t, x) = -\Phi(-\Delta) p(t, x)$ for `1 < 2 * a * t` and all `x : ℝ`. -/
theorem deriv_vgDensity_time_eq_phillipsGammaOp {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < 2 * a * t) (x : ℝ) :
    deriv (fun τ : ℝ ↦ vgDensity a b τ x) t = phillipsGammaOp a b (vgDensity a b t) x :=
  deriv_vgDensity_time_eq_phillipsGammaOp_of_two_mul_gt_one ha hb ht hat x

/-- **Corollary 3.1 applied to the Variance Gamma density (`main.tex`, lines 288–306)**:
$-\Phi(-\Delta) p(t, x) = -(\mathcal{D}_{a,\sqrt{b}}^+ p(t, x) + \mathcal{D}_{a,\sqrt{b}}^- p(t,
x))$
for `1 < 2 * a * t` and all `x : ℝ`. -/
theorem phillipsGammaOp_vgDensity_eq_neg_add_generalizedWeylDeriv {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < 2 * a * t) (x : ℝ) :
    phillipsGammaOp a b (vgDensity a b t) x =
      -(generalizedWeylDerivPos a (Real.sqrt b) (vgDensity a b t) x +
        generalizedWeylDerivNeg a (Real.sqrt b) (vgDensity a b t) x) :=
  phillipsGammaOp_vgDensity_eq_neg_add_generalizedWeylDeriv_of_two_mul_gt_one ha hb ht hat x

/-- **Corollary 3.2 (lines 317–330)**: non-local evolution equation for `driftedVgDensity a b θ t`
when `1 < 2 * a * t` and for all `x : ℝ`. -/
theorem deriv_driftedVgDensity_time_eq_neg_add_generalizedWeylDeriv {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (θ : ℝ) (ht : 0 < t) (hat : 1 < 2 * a * t) (x : ℝ) :
    deriv (fun τ : ℝ ↦ driftedVgDensity a b θ τ x) t =
      -(generalizedWeylDerivPos a (driftedGammaRatePos b θ) (driftedVgDensity a b θ t) x +
        generalizedWeylDerivNeg a (driftedGammaRateNeg b θ) (driftedVgDensity a b θ t) x) :=
  deriv_driftedVgDensity_time_eq_neg_add_generalizedWeylDeriv_of_two_mul_gt_one ha hb θ ht hat x

/-- **Remark 3.3 (lines 331–333)**: zero-drift specialization $\theta = 0$ of Corollary 3.2 to
Theorem 3.1 for `1 < 2 * a * t` and all `x : ℝ`. -/
theorem deriv_driftedVgDensity_time_zero_drift {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < 2 * a * t) (x : ℝ) :
    deriv (fun τ : ℝ ↦ driftedVgDensity a b 0 τ x) t =
      -(generalizedWeylDerivPos a (Real.sqrt b) (vgDensity a b t) x +
        generalizedWeylDerivNeg a (Real.sqrt b) (vgDensity a b t) x) :=
  deriv_driftedVgDensity_time_zero_drift_of_two_mul_gt_one ha hb ht hat x

end NonlocalEquations

/-! ### 4. Spatial Bessel-$K$ Differential Equation (Theorem 3.2, `\label{eq2}`) -/

section SpatialODE

/-- **Theorem 3.2 away from the origin (`\label{eq2}`, lines 340–364)**: for `0 < a`, `0 < b`,
`0 < t`, and `x ≠ 0`,
$x \partial_x^2 p(t, x) - (2 a t - 2) \partial_x p(t, x) - b x p(t, x) = 0$. -/
theorem vgDensity_spatial_ode_of_ne_zero {a b t x : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hx : x ≠ 0) :
    x * deriv (deriv (vgDensity a b t)) x - (2 * a * t - 2) * deriv (vgDensity a b t) x -
      b * x * vgDensity a b t x = 0 := by
  let C : ℝ := b ^ (a * t) / Real.sqrt Real.pi / Real.Gamma (a * t) *
    (1 / (2 * Real.sqrt b)) ^ (a * t - 1 / 2)
  let ν : ℝ := a * t - 1 / 2
  have hd1_ev : deriv (vgDensity a b t) =ᶠ[𝓝 x] fun y : ℝ ↦ C * deriv (scaledAbsBesselK ν b) y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    have hev_y : vgDensity a b t =ᶠ[𝓝 y] fun z : ℝ ↦ C * scaledAbsBesselK ν b z := by
      filter_upwards [isOpen_ne.mem_nhds hy] with z hz
      exact vgDensity_eq_besselK ha hb ht hz
    rw [hev_y.deriv_eq, deriv_const_mul]
    exact (contDiffAt_scaledAbsBesselK ν hb hy).differentiableAt (by simp)
  have hd1_x : deriv (vgDensity a b t) x = C * deriv (scaledAbsBesselK ν b) x := hd1_ev.eq_of_nhds
  have hd2_x : deriv (deriv (vgDensity a b t)) x = C * deriv (deriv (scaledAbsBesselK ν b)) x := by
    rw [hd1_ev.deriv_eq, deriv_const_mul]
    exact ((contDiffAt_scaledAbsBesselK ν hb hx).derivWithin (m := 1) (by simp)).differentiableAt
      one_ne_zero
  have hν_eq : 2 * ν - 1 = 2 * a * t - 2 := by dsimp [ν]; ring
  rw [vgDensity_eq_besselK ha hb ht hx, hd1_x, hd2_x, ← hν_eq]
  linear_combination C * mul_deriv_deriv_scaledAbsBesselK_sub ν hb hx

/-- **Theorem 3.2 on all of $\mathbb{R}$ (`\label{eq2}`, lines 340–364)**: for `0 < a`, `0 < b`,
`0 < t` with `3 < 2 * a * t`, and every `x : ℝ` (including `x = 0`),
$x \partial_x^2 p(t, x) - (2 a t - 2) \partial_x p(t, x) - b x p(t, x) = 0$. -/
theorem vgDensity_spatial_ode {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hat : 3 < 2 * a * t) (x : ℝ) :
    x * deriv (deriv (vgDensity a b t)) x - (2 * a * t - 2) * deriv (vgDensity a b t) x -
      b * x * vgDensity a b t x = 0 := by
  by_cases hx : x = 0
  · subst hx; rw [deriv_vgDensity_zero ha hb ht (by linarith)]; ring
  · exact vgDensity_spatial_ode_of_ne_zero ha hb ht hx

end SpatialODE

end Papers.arxiv_2210_09816
