module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruy Coimbra Charão and Ryo Ikehata, "Asymptotic profile of L^2-norm of solutions for wave
equations with critical log-damping", arXiv:2209.10154 (v1), https://arxiv.org/abs/2209.10154.
Original paper copyright (c) 2022 Ruy Coimbra Charão and Ryo Ikehata, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2209_10154.SpectralRoots
public import Papers.arxiv_2209_10154.WaveSemigroup

import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Explicit Fourier Representation of Mild Solutions

This module establishes the explicit Fourier-space formula for the semigroup mild solution
`waveSol` and velocity `waveSolVel` constructed in `WaveSemigroup.lean`, matching the ODE
fundamental solution matrix `(odeSol0, odeSol1, odeDeriv0, odeDeriv1)` on `ℝⁿ`.

## Main declarations

* `Papers.arxiv_2209_10154.angularFourier_h1ToLp_waveSol`: `û(t, ξ) = odeSol0 μ ‖ξ‖ t * û₀(ξ) +
  odeSol1 μ ‖ξ‖ t * û₁(ξ)` a.e. for `μ ≥ 0`, `t ≥ 0`.
* `Papers.arxiv_2209_10154.angularFourier_waveSolVel`: `û_t(t, ξ) = odeDeriv0 μ ‖ξ‖ t * û₀(ξ) +
  odeDeriv1 μ ‖ξ‖ t * û₁(ξ)` a.e. for `μ ≥ 0`, `t ≥ 0`.

## Source correspondence

* Section 2 (`\label{F-eqn}`–`\label{F-initial}`) and Section 3:
  `angularFourier_h1ToLp_waveSol`, `angularFourier_waveSolVel`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_10154

open MeasureTheory Filter
open scoped Topology ENNReal Real BesselPotentialSpace

private lemma one_add_norm_sq_rpow_half_le (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) ≤ 1 + ‖ξ‖ := by
  rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg ξ]⟩

private lemma norm_le_one_add_norm_sq_rpow_half (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖ξ‖ ≤ (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by linarith)

private lemma one_add_norm_sq_rpow_half_sq (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 = 1 + ‖ξ‖ ^ 2 := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num

private lemma log_one_add_norm_le_norm (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    Real.log (1 + ‖ξ‖) ≤ ‖ξ‖ := by
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ‖ξ‖)]

private lemma slope_odeSol0_le {μ t s : ℝ} (hμ : 0 ≤ μ) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hne : s - t ≠ 0) (r : ℝ) (hr : 0 ≤ r) :
    |(odeSol0 μ r s - odeSol0 μ r t) / (s - t)| ≤ r := by
  rw [abs_div, div_le_iff₀ (abs_pos.mpr hne)]
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := r) (fun x _ ↦ (hasDerivAt_odeSol0 μ r x).hasDerivWithinAt)
    (fun x hx ↦ by rw [Real.norm_eq_abs]; exact abs_odeDeriv0_le hμ hr hx) (convex_Ici 0) ht hs

private lemma slope_odeSol1_le {μ t s : ℝ} (hμ : 0 ≤ μ) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hne : s - t ≠ 0) (r : ℝ) (hr : 0 ≤ r) :
    |(odeSol1 μ r s - odeSol1 μ r t) / (s - t)| ≤ 1 := by
  rw [abs_div, div_le_iff₀ (abs_pos.mpr hne)]
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 1) (fun x _ ↦ (hasDerivAt_odeSol1 μ r x).hasDerivWithinAt)
    (fun x hx ↦ by rw [Real.norm_eq_abs]; exact abs_odeDeriv1_le hμ hr hx) (convex_Ici 0) ht hs

private lemma slope_odeDeriv0_le {μ t s : ℝ} (hμ : 0 ≤ μ) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hne : s - t ≠ 0) (r : ℝ) (hr : 0 ≤ r) :
    |(odeDeriv0 μ r s - odeDeriv0 μ r t) / (s - t)| ≤ (1 + μ) * (1 + r ^ 2) := by
  rw [abs_div, div_le_iff₀ (abs_pos.mpr hne)]
  refine (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := (1 + μ) * (1 + r ^ 2))
    (fun x _ ↦ (hasDerivAt_odeDeriv0 μ r x).hasDerivWithinAt) (fun x hx ↦ ?_)
    (convex_Ici 0) ht hs).trans_eq (by simp [Real.norm_eq_abs])
  rw [Real.norm_eq_abs]
  have htri := abs_add_le (-(r ^ 2 * odeSol0 μ r x)) (-(μ * Real.log (1 + r) * odeDeriv0 μ r x))
  rw [abs_neg, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg r),
    abs_of_nonneg hμ, abs_of_nonneg (Real.log_nonneg (by linarith))] at htri
  have h1 : r ^ 2 * |odeSol0 μ r x| ≤ r ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg _) (abs_odeSol0_le hμ hr hx)
  have hlog : Real.log (1 + r) ≤ r := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + r)]
  have h2 : μ * Real.log (1 + r) * |odeDeriv0 μ r x| ≤ μ * r ^ 2 :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hlog hμ)
      (abs_odeDeriv0_le hμ hr hx) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hle : |-(r ^ 2 * odeSol0 μ r x) + -(μ * Real.log (1 + r) * odeDeriv0 μ r x)| ≤
      (1 + μ) * (1 + r ^ 2) := htri.trans ((add_le_add h1 h2).trans (by nlinarith))
  convert hle using 2; ring

private lemma slope_odeDeriv1_le {μ t s : ℝ} (hμ : 0 ≤ μ) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hne : s - t ≠ 0) (r : ℝ) (hr : 0 ≤ r) :
    |(odeDeriv1 μ r s - odeDeriv1 μ r t) / (s - t)| ≤ (1 + μ) * (1 + r ^ 2) ^ (1 / 2 : ℝ) := by
  rw [abs_div, div_le_iff₀ (abs_pos.mpr hne)]
  refine (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := (1 + μ) * (1 + r ^ 2) ^ (1 / 2 : ℝ))
    (fun x _ ↦ (hasDerivAt_odeDeriv1 μ r x).hasDerivWithinAt) (fun x hx ↦ ?_)
    (convex_Ici 0) ht hs).trans_eq (by simp [Real.norm_eq_abs])
  rw [Real.norm_eq_abs]
  have htri := abs_add_le (-(r ^ 2 * odeSol1 μ r x)) (-(μ * Real.log (1 + r) * odeDeriv1 μ r x))
  rw [abs_neg, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg r),
    abs_of_nonneg hμ, abs_of_nonneg (Real.log_nonneg (by linarith))] at htri
  have h1 : r ^ 2 * |odeSol1 μ r x| ≤ r := by
    calc r ^ 2 * |odeSol1 μ r x| = r * (r * |odeSol1 μ r x|) := by ring
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left (mul_abs_odeSol1_le hμ hr hx) hr
      _ = r := mul_one _
  have hlog : Real.log (1 + r) ≤ r := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + r)]
  have h2 : μ * Real.log (1 + r) * |odeDeriv1 μ r x| ≤ μ * r :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hlog hμ)
      (abs_odeDeriv1_le hμ hr hx) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hrpow : r ≤ (1 + r ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by linarith)
  have hle : |-(r ^ 2 * odeSol1 μ r x) + -(μ * Real.log (1 + r) * odeDeriv1 μ r x)| ≤
      (1 + μ) * (1 + r ^ 2) ^ (1 / 2 : ℝ) :=
    calc |-(r ^ 2 * odeSol1 μ r x) + -(μ * Real.log (1 + r) * odeDeriv1 μ r x)|
        ≤ r + μ * r := htri.trans (add_le_add h1 h2)
      _ = (1 + μ) * r := by ring
      _ ≤ (1 + μ) * (1 + r ^ 2) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hrpow (by positivity)
  convert hle using 2; ring

private lemma aesm_ofReal_ode {n : ℕ} {f : ℝ → ℝ} (hf : Measurable f) :
    AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (f ‖ξ‖ : ℂ)) volume := by
  have hn : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ := continuous_norm
  exact (Complex.continuous_ofReal.measurable.comp (hf.comp hn.measurable)).aestronglyMeasurable

private lemma aesm_ofReal_sub {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : AEStronglyMeasurable (fun ξ ↦ (f ξ : ℂ)) volume)
    (hg : AEStronglyMeasurable (fun ξ ↦ (g ξ : ℂ)) volume) :
    AEStronglyMeasurable (fun ξ ↦ ((f ξ - g ξ : ℝ) : ℂ)) volume := by
  have h : (fun ξ ↦ ((f ξ - g ξ : ℝ) : ℂ)) = (fun ξ ↦ (f ξ : ℂ)) - fun ξ ↦ (g ξ : ℂ) :=
    funext fun ξ ↦ Complex.ofReal_sub _ _
  rw [h]; exact hf.sub hg

private lemma aesm_ofReal_log (n : ℕ) :
    AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ))
      volume :=
  (Complex.continuous_ofReal.comp ((continuous_const.add continuous_norm).log
    fun _ ↦ ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)))).aestronglyMeasurable

private lemma aesm_ofReal_norm_sq (n : ℕ) :
    AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ)) volume :=
  (Complex.continuous_ofReal.comp (continuous_norm.pow 2)).aestronglyMeasurable

private lemma aesm_one_add_norm_sq (n : ℕ) :
    AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖ξ‖ ^ 2 : ℝ)) volume :=
  (continuous_const.add (continuous_norm.pow 2)).aestronglyMeasurable

private lemma aesm_ofReal_one_add_norm_sq_rpow_half (n : ℕ) :
    AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) volume :=
  (Complex.continuous_ofReal.comp ((continuous_const.add (continuous_norm.pow 2)).rpow_const
    fun _ ↦ Or.inl (by positivity : 1 + ‖_‖ ^ 2 ≠ 0))).aestronglyMeasurable

private lemma aesm_ofReal_one_add_norm_sq (n : ℕ) :
    AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ)) volume :=
  (Complex.continuous_ofReal.comp
    (continuous_const.add (continuous_norm.pow 2))).aestronglyMeasurable

private lemma coeFn_angularFourier_add {n : ℕ}
    (a b : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (angularFourier n (a + b) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (angularFourier n a : EuclideanSpace ℝ (Fin n) → ℂ) ξ +
        (angularFourier n b : EuclideanSpace ℝ (Fin n) → ℂ) ξ := by
  rw [map_add]; exact Lp.coeFn_add _ _

private lemma coeFn_angularFourier_sub {n : ℕ}
    (a b : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (angularFourier n (a - b) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (angularFourier n a : EuclideanSpace ℝ (Fin n) → ℂ) ξ -
        (angularFourier n b : EuclideanSpace ℝ (Fin n) → ℂ) ξ := by
  rw [map_sub]; exact Lp.coeFn_sub _ _

private lemma coeFn_angularFourier_real_smul {n : ℕ} (r : ℝ)
    (a : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (angularFourier n (r • a) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (r : ℂ) * (angularFourier n a : EuclideanSpace ℝ (Fin n) → ℂ) ξ := by
  rw [← algebraMap_smul ℂ r a, map_smul]
  filter_upwards [Lp.coeFn_smul (algebraMap ℝ ℂ r) (angularFourier n a)] with ξ hξ
  simpa [Pi.smul_apply, smul_eq_mul] using hξ

private lemma norm_sq_snd_lp_eq {n : ℕ}
    (v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖v‖ ^ 2 = (2 * π) ^ (-(n : ℝ)) *
      ∫ ξ, ‖(angularFourier n v : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2 := by
  rw [integral_norm_sq_angularFourier, MeasureTheory.Lp.integral_norm_sq_eq_norm_sq,
    ← mul_assoc, ← Real.rpow_natCast _ n, ← Real.rpow_add Real.two_pi_pos,
    neg_add_cancel, Real.rpow_zero, one_mul]

private lemma norm_sq_waveState_eq {n : ℕ} (U : WaveState n) :
    ‖U‖ ^ 2 = (2 * π) ^ (-(n : ℝ)) *
      ((∫ ξ, (1 + ‖ξ‖ ^ 2) *
          ‖(angularFourier n (h1ToLp n (WithLp.ofLp U).fst.toH1) :
            EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2) +
        ∫ ξ, ‖(angularFourier n (WithLp.ofLp U).snd :
          EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2) := by
  have hU : ‖U‖ ^ 2 = ‖(WithLp.ofLp U).fst‖ ^ 2 + ‖(WithLp.ofLp U).snd‖ ^ 2 := by
    simpa using WithLp.prod_norm_sq_eq_of_L2 U
  rw [hU, norm_sq_h1Ang_eq, norm_sq_snd_lp_eq, ← mul_add]

private lemma memLp_fourierSol1 {n : ℕ} {μ t : ℝ} (hμ : 0 ≤ μ) (ht : 0 ≤ t)
    (U₀ : WaveState n) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (odeSol0 μ ‖ξ‖ t : ℂ) *
        (angularFourier n (h1ToLp n (WithLp.ofLp U₀).fst.toH1) :
          EuclideanSpace ℝ (Fin n) → ℂ) ξ +
      (odeSol1 μ ‖ξ‖ t : ℂ) *
        (angularFourier n (WithLp.ofLp U₀).snd : EuclideanSpace ℝ (Fin n) → ℂ) ξ) 2 volume := by
  let E := EuclideanSpace ℝ (Fin n)
  let w₀ := angularFourier n (h1ToLp n (WithLp.ofLp U₀).fst.toH1)
  let w₁ := angularFourier n (WithLp.ofLp U₀).snd
  have hp0 : MemLp (fun ξ : E ↦ (odeSol0 μ ‖ξ‖ t : ℂ) * (w₀ : E → ℂ) ξ) 2 volume := by
    refine (Lp.memLp w₀).of_le
      ((aesm_ofReal_ode (measurable_odeSol0 μ t)).mul (Lp.aestronglyMeasurable w₀))
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_odeSol0_le hμ (norm_nonneg ξ) ht)
  have hp1 : MemLp (fun ξ : E ↦ (odeSol1 μ ‖ξ‖ t : ℂ) * (w₁ : E → ℂ) ξ) 2 volume := by
    refine (Lp.memLp w₁).of_le_mul (c := t)
      ((aesm_ofReal_ode (measurable_odeSol1 μ t)).mul (Lp.aestronglyMeasurable w₁))
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_odeSol1_le hμ (norm_nonneg ξ) ht) (norm_nonneg _)
  exact hp0.add hp1

private lemma memLp_weighted_fourierSol1 {n : ℕ} {μ t : ℝ} (hμ : 0 ≤ μ) (ht : 0 ≤ t)
    (U₀ : WaveState n) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        ((odeSol0 μ ‖ξ‖ t : ℂ) *
          (angularFourier n (h1ToLp n (WithLp.ofLp U₀).fst.toH1) :
            EuclideanSpace ℝ (Fin n) → ℂ) ξ +
        (odeSol1 μ ‖ξ‖ t : ℂ) *
          (angularFourier n (WithLp.ofLp U₀).snd : EuclideanSpace ℝ (Fin n) → ℂ) ξ)) 2 volume := by
  let E := EuclideanSpace ℝ (Fin n)
  let w₀ := angularFourier n (h1ToLp n (WithLp.ofLp U₀).fst.toH1)
  let w₁ := angularFourier n (WithLp.ofLp U₀).snd
  have hm_w := aesm_ofReal_one_add_norm_sq_rpow_half n
  have h1 : MemLp (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      ((odeSol0 μ ‖ξ‖ t : ℂ) * (w₀ : E → ℂ) ξ)) 2 volume := by
    refine (memLp_one_add_norm_sq_rpow_half_angularFourier_of_H1 n
      (WithLp.ofLp U₀).fst.toH1).of_le
      (hm_w.mul ((aesm_ofReal_ode (measurable_odeSol0 μ t)).mul (Lp.aestronglyMeasurable w₀)))
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, mul_left_comm]
    exact mul_le_of_le_one_left (by positivity) (abs_odeSol0_le hμ (norm_nonneg ξ) ht)
  have h2 : MemLp (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      ((odeSol1 μ ‖ξ‖ t : ℂ) * (w₁ : E → ℂ) ξ)) 2 volume := by
    refine (Lp.memLp w₁).of_le_mul (c := t + 1)
      (hm_w.mul ((aesm_ofReal_ode (measurable_odeSol1 μ t)).mul (Lp.aestronglyMeasurable w₁)))
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, ← mul_assoc]
    have hbnd : (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * |odeSol1 μ ‖ξ‖ t| ≤ t + 1 := by
      have h1r := one_add_norm_sq_rpow_half_le n ξ
      calc (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * |odeSol1 μ ‖ξ‖ t|
          ≤ (1 + ‖ξ‖) * |odeSol1 μ ‖ξ‖ t| := mul_le_mul_of_nonneg_right h1r (abs_nonneg _)
        _ = |odeSol1 μ ‖ξ‖ t| + ‖ξ‖ * |odeSol1 μ ‖ξ‖ t| := by ring
        _ ≤ t + 1 := add_le_add (abs_odeSol1_le hμ (norm_nonneg ξ) ht)
          (mul_abs_odeSol1_le hμ (norm_nonneg ξ) ht)
    exact mul_le_mul_of_nonneg_right hbnd (norm_nonneg _)
  exact (h1.add h2).ae_eq (Filter.Eventually.of_forall fun ξ ↦ by
    simp only [Pi.add_apply]; ring)

private lemma memLp_fourierSol2 {n : ℕ} {μ t : ℝ} (hμ : 0 ≤ μ) (ht : 0 ≤ t)
    (U₀ : WaveState n) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (odeDeriv0 μ ‖ξ‖ t : ℂ) *
        (angularFourier n (h1ToLp n (WithLp.ofLp U₀).fst.toH1) :
          EuclideanSpace ℝ (Fin n) → ℂ) ξ +
      (odeDeriv1 μ ‖ξ‖ t : ℂ) *
        (angularFourier n (WithLp.ofLp U₀).snd : EuclideanSpace ℝ (Fin n) → ℂ) ξ) 2 volume := by
  let E := EuclideanSpace ℝ (Fin n)
  let w₀ := angularFourier n (h1ToLp n (WithLp.ofLp U₀).fst.toH1)
  let w₁ := angularFourier n (WithLp.ofLp U₀).snd
  have hp0 : MemLp (fun ξ : E ↦ (odeDeriv0 μ ‖ξ‖ t : ℂ) * (w₀ : E → ℂ) ξ) 2 volume := by
    refine (memLp_one_add_norm_sq_rpow_half_angularFourier_of_H1 n
      (WithLp.ofLp U₀).fst.toH1).of_le
      ((aesm_ofReal_ode (measurable_odeDeriv0 μ t)).mul (Lp.aestronglyMeasurable w₀))
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (by positivity)]
    have hle :=
      (abs_odeDeriv0_le hμ (norm_nonneg ξ) ht).trans (norm_le_one_add_norm_sq_rpow_half n ξ)
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  have hp1 : MemLp (fun ξ : E ↦ (odeDeriv1 μ ‖ξ‖ t : ℂ) * (w₁ : E → ℂ) ξ) 2 volume := by
    refine (Lp.memLp w₁).of_le
      ((aesm_ofReal_ode (measurable_odeDeriv1 μ t)).mul (Lp.aestronglyMeasurable w₁))
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_odeDeriv1_le hμ (norm_nonneg ξ) ht)
  exact hp0.add hp1

private lemma exists_fourierSol1_H1 {n : ℕ} {μ t : ℝ} (hμ : 0 ≤ μ) (ht : 0 ≤ t)
    (U₀ : WaveState n) :
    ∃ u : H^{1}(EuclideanSpace ℝ (Fin n)),
      h1ToLp n u = (angularFourier n).symm ((memLp_fourierSol1 hμ ht U₀).toLp _) := by
  refine exists_H1_of_memLp_angularFourier _ ?_
  refine (memLp_weighted_fourierSol1 hμ ht U₀).ae_eq ?_
  filter_upwards [(memLp_fourierSol1 hμ ht U₀).coeFn_toLp] with ξ hξ
  rw [ContinuousLinearEquiv.apply_symm_apply, hξ]

private def fourierOrbitState {n : ℕ} {μ t : ℝ} (hμ : 0 ≤ μ) (ht : 0 ≤ t)
    (U₀ : WaveState n) : WaveState n :=
  WithLp.toLp 2 (⟨Classical.choose (exists_fourierSol1_H1 hμ ht U₀)⟩,
    (angularFourier n).symm ((memLp_fourierSol2 hμ ht U₀).toLp _))

private lemma h1ToLp_fourierOrbitState {n : ℕ} {μ t : ℝ} (hμ : 0 ≤ μ) (ht : 0 ≤ t)
    (U₀ : WaveState n) :
    h1ToLp n ((WithLp.ofLp (fourierOrbitState hμ ht U₀)).fst.toH1) =
      (angularFourier n).symm ((memLp_fourierSol1 hμ ht U₀).toLp _) :=
  Classical.choose_spec (exists_fourierSol1_H1 hμ ht U₀)

private lemma coeFn_angularFourier_fst_fourierOrbitState {n : ℕ} {μ t : ℝ} (hμ : 0 ≤ μ)
    (ht : 0 ≤ t) (U₀ : WaveState n) :
    (angularFourier n (h1ToLp n (WithLp.ofLp (fourierOrbitState hμ ht U₀)).fst.toH1) :
        EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (odeSol0 μ ‖ξ‖ t : ℂ) *
          (angularFourier n (h1ToLp n (WithLp.ofLp U₀).fst.toH1) :
            EuclideanSpace ℝ (Fin n) → ℂ) ξ +
        (odeSol1 μ ‖ξ‖ t : ℂ) *
          (angularFourier n (WithLp.ofLp U₀).snd : EuclideanSpace ℝ (Fin n) → ℂ) ξ := by
  rw [h1ToLp_fourierOrbitState, ContinuousLinearEquiv.apply_symm_apply]
  exact (memLp_fourierSol1 hμ ht U₀).coeFn_toLp

private lemma coeFn_angularFourier_snd_fourierOrbitState {n : ℕ} {μ t : ℝ} (hμ : 0 ≤ μ)
    (ht : 0 ≤ t) (U₀ : WaveState n) :
    (angularFourier n (WithLp.ofLp (fourierOrbitState hμ ht U₀)).snd :
        EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (odeDeriv0 μ ‖ξ‖ t : ℂ) *
          (angularFourier n (h1ToLp n (WithLp.ofLp U₀).fst.toH1) :
            EuclideanSpace ℝ (Fin n) → ℂ) ξ +
        (odeDeriv1 μ ‖ξ‖ t : ℂ) *
          (angularFourier n (WithLp.ofLp U₀).snd : EuclideanSpace ℝ (Fin n) → ℂ) ξ := by
  change (angularFourier n ((angularFourier n).symm ((memLp_fourierSol2 hμ ht U₀).toLp _)) :
      EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact (memLp_fourierSol2 hμ ht U₀).coeFn_toLp

private lemma fourierOrbitState_zero {n : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) (U₀ : WaveState n) :
    fourierOrbitState hμ le_rfl U₀ = U₀ := by
  apply (WithLp.equiv 2 _).injective
  ext1
  · apply H1Ang.ext; apply h1ToLp_injective n; apply (angularFourier n).injective; apply Lp.ext
    filter_upwards [coeFn_angularFourier_fst_fourierOrbitState hμ le_rfl U₀] with ξ hξ
    change (angularFourier n (h1ToLp n
        (WithLp.ofLp (fourierOrbitState hμ le_rfl U₀)).fst.toH1) :
        EuclideanSpace ℝ (Fin n) → ℂ) ξ = _
    rw [hξ]; simp
  · apply (angularFourier n).injective; apply Lp.ext
    filter_upwards [coeFn_angularFourier_snd_fourierOrbitState hμ le_rfl U₀] with ξ hξ
    change (angularFourier n (WithLp.ofLp (fourierOrbitState hμ le_rfl U₀)).snd :
        EuclideanSpace ℝ (Fin n) → ℂ) ξ = _
    rw [hξ]; simp

private lemma norm_fourierOrbitState_le {n : ℕ} {μ t : ℝ} (hμ : 0 ≤ μ) (ht : 0 ≤ t)
    (U₀ : WaveState n) :
    ‖fourierOrbitState hμ ht U₀‖ ≤ 2 * (t + 2) * ‖U₀‖ := by
  let E := EuclideanSpace ℝ (Fin n)
  let w₀ := angularFourier n (h1ToLp n (WithLp.ofLp U₀).fst.toH1)
  let w₁ := angularFourier n (WithLp.ofLp U₀).snd
  have hint_f : Integrable (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) *
      ‖(angularFourier n (h1ToLp n (WithLp.ofLp (fourierOrbitState hμ ht U₀)).fst.toH1) :
        E → ℂ) ξ‖ ^ 2) volume := by
    refine ((memLp_one_add_norm_sq_rpow_half_angularFourier_of_H1 n
      (WithLp.ofLp (fourierOrbitState hμ ht U₀)).fst.toH1).integrable_norm_pow
      two_ne_zero).congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    norm_num
  have hint_s : Integrable (fun ξ : E ↦
      ‖(angularFourier n (WithLp.ofLp (fourierOrbitState hμ ht U₀)).snd : E → ℂ) ξ‖ ^ 2) volume :=
    (Lp.memLp _).integrable_norm_pow two_ne_zero
  have hint0 : Integrable (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) * ‖(w₀ : E → ℂ) ξ‖ ^ 2) volume := by
    refine ((memLp_one_add_norm_sq_rpow_half_angularFourier_of_H1 n
      (WithLp.ofLp U₀).fst.toH1).integrable_norm_pow two_ne_zero).congr
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [w₀]
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    norm_num
  have hint1 : Integrable (fun ξ : E ↦ ‖(w₁ : E → ℂ) ξ‖ ^ 2) volume :=
    (Lp.memLp w₁).integrable_norm_pow two_ne_zero
  have hdom_f : Integrable (fun ξ : E ↦
      2 * ((1 + ‖ξ‖ ^ 2) * ‖(w₀ : E → ℂ) ξ‖ ^ 2) +
        (2 * (t + 1) ^ 2) * ‖(w₁ : E → ℂ) ξ‖ ^ 2) volume :=
    (hint0.const_mul 2).add (hint1.const_mul _)
  have hdom_s : Integrable (fun ξ : E ↦
      2 * ((1 + ‖ξ‖ ^ 2) * ‖(w₀ : E → ℂ) ξ‖ ^ 2) + 2 * ‖(w₁ : E → ℂ) ξ‖ ^ 2) volume :=
    (hint0.const_mul 2).add (hint1.const_mul 2)
  have hle_f : ∫ ξ : E, (1 + ‖ξ‖ ^ 2) *
      ‖(angularFourier n (h1ToLp n (WithLp.ofLp (fourierOrbitState hμ ht U₀)).fst.toH1) :
        E → ℂ) ξ‖ ^ 2 ≤
      ∫ ξ : E, 2 * ((1 + ‖ξ‖ ^ 2) * ‖(w₀ : E → ℂ) ξ‖ ^ 2) +
        (2 * (t + 1) ^ 2) * ‖(w₁ : E → ℂ) ξ‖ ^ 2 := by
    refine integral_mono_ae hint_f hdom_f ?_
    filter_upwards [coeFn_angularFourier_fst_fourierOrbitState hμ ht U₀] with ξ hξ
    rw [hξ]
    have htri := norm_add_le ((odeSol0 μ ‖ξ‖ t : ℂ) * (w₀ : E → ℂ) ξ)
      ((odeSol1 μ ‖ξ‖ t : ℂ) * (w₁ : E → ℂ) ξ)
    have h0sq : ‖(odeSol0 μ ‖ξ‖ t : ℂ) * (w₀ : E → ℂ) ξ‖ ^ 2 ≤ ‖(w₀ : E → ℂ) ξ‖ ^ 2 := by
      have h0 : ‖(odeSol0 μ ‖ξ‖ t : ℂ) * (w₀ : E → ℂ) ξ‖ ≤ ‖(w₀ : E → ℂ) ξ‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (abs_odeSol0_le hμ (norm_nonneg ξ) ht)
      exact pow_le_pow_left₀ (norm_nonneg _) h0 2
    have h1 : (1 + ‖ξ‖ ^ 2) * ‖(odeSol1 μ ‖ξ‖ t : ℂ) * (w₁ : E → ℂ) ξ‖ ^ 2 ≤
        (t + 1) ^ 2 * ‖(w₁ : E → ℂ) ξ‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      have hbnd : (1 + ‖ξ‖ ^ 2) * |odeSol1 μ ‖ξ‖ t| ^ 2 ≤ (t + 1) ^ 2 := by
        have h1r : 1 + ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ 2 := by nlinarith [norm_nonneg ξ]
        have hprod : (1 + ‖ξ‖) * |odeSol1 μ ‖ξ‖ t| ≤ t + 1 := by
          calc (1 + ‖ξ‖) * |odeSol1 μ ‖ξ‖ t|
              = |odeSol1 μ ‖ξ‖ t| + ‖ξ‖ * |odeSol1 μ ‖ξ‖ t| := by ring
            _ ≤ t + 1 := add_le_add (abs_odeSol1_le hμ (norm_nonneg ξ) ht)
              (mul_abs_odeSol1_le hμ (norm_nonneg ξ) ht)
        calc (1 + ‖ξ‖ ^ 2) * |odeSol1 μ ‖ξ‖ t| ^ 2
            ≤ ((1 + ‖ξ‖) * |odeSol1 μ ‖ξ‖ t|) ^ 2 := by
              nlinarith [sq_nonneg |odeSol1 μ ‖ξ‖ t|]
          _ ≤ (t + 1) ^ 2 := pow_le_pow_left₀ (by positivity) hprod 2
      nlinarith [sq_nonneg ‖(w₁ : E → ℂ) ξ‖]
    have hsq : ‖(odeSol0 μ ‖ξ‖ t : ℂ) * (w₀ : E → ℂ) ξ +
        (odeSol1 μ ‖ξ‖ t : ℂ) * (w₁ : E → ℂ) ξ‖ ^ 2 ≤
        2 * ‖(w₀ : E → ℂ) ξ‖ ^ 2 +
          2 * ‖(odeSol1 μ ‖ξ‖ t : ℂ) * (w₁ : E → ℂ) ξ‖ ^ 2 := by
      have h12 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖(odeSol0 μ ‖ξ‖ t : ℂ) * (w₀ : E → ℂ) ξ‖ -
        ‖(odeSol1 μ ‖ξ‖ t : ℂ) * (w₁ : E → ℂ) ξ‖)]
    nlinarith [sq_nonneg ‖ξ‖]
  have hle_s : ∫ ξ : E,
      ‖(angularFourier n (WithLp.ofLp (fourierOrbitState hμ ht U₀)).snd : E → ℂ) ξ‖ ^ 2 ≤
      ∫ ξ : E, 2 * ((1 + ‖ξ‖ ^ 2) * ‖(w₀ : E → ℂ) ξ‖ ^ 2) + 2 * ‖(w₁ : E → ℂ) ξ‖ ^ 2 := by
    refine integral_mono_ae hint_s hdom_s ?_
    filter_upwards [coeFn_angularFourier_snd_fourierOrbitState hμ ht U₀] with ξ hξ
    rw [hξ]
    have htri := norm_add_le ((odeDeriv0 μ ‖ξ‖ t : ℂ) * (w₀ : E → ℂ) ξ)
      ((odeDeriv1 μ ‖ξ‖ t : ℂ) * (w₁ : E → ℂ) ξ)
    have h0 : ‖(odeDeriv0 μ ‖ξ‖ t : ℂ) * (w₀ : E → ℂ) ξ‖ ^ 2 ≤
        (1 + ‖ξ‖ ^ 2) * ‖(w₀ : E → ℂ) ξ‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      have hd0 : |odeDeriv0 μ ‖ξ‖ t| ^ 2 ≤ 1 + ‖ξ‖ ^ 2 := by
        have := abs_odeDeriv0_le hμ (norm_nonneg ξ) ht
        nlinarith [abs_nonneg (odeDeriv0 μ ‖ξ‖ t), norm_nonneg ξ]
      nlinarith [sq_nonneg ‖(w₀ : E → ℂ) ξ‖]
    have h1sq : ‖(odeDeriv1 μ ‖ξ‖ t : ℂ) * (w₁ : E → ℂ) ξ‖ ^ 2 ≤ ‖(w₁ : E → ℂ) ξ‖ ^ 2 := by
      have h1 : ‖(odeDeriv1 μ ‖ξ‖ t : ℂ) * (w₁ : E → ℂ) ξ‖ ≤ ‖(w₁ : E → ℂ) ξ‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (abs_odeDeriv1_le hμ (norm_nonneg ξ) ht)
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hsq : ‖(odeDeriv0 μ ‖ξ‖ t : ℂ) * (w₀ : E → ℂ) ξ +
        (odeDeriv1 μ ‖ξ‖ t : ℂ) * (w₁ : E → ℂ) ξ‖ ^ 2 ≤
        2 * ‖(odeDeriv0 μ ‖ξ‖ t : ℂ) * (w₀ : E → ℂ) ξ‖ ^ 2 +
          2 * ‖(odeDeriv1 μ ‖ξ‖ t : ℂ) * (w₁ : E → ℂ) ξ‖ ^ 2 := by
      have h12 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖(odeDeriv0 μ ‖ξ‖ t : ℂ) * (w₀ : E → ℂ) ξ‖ -
        ‖(odeDeriv1 μ ‖ξ‖ t : ℂ) * (w₁ : E → ℂ) ξ‖)]
    linarith
  have hI0 : (2 * π) ^ (-(n : ℝ)) * ∫ ξ : E, (1 + ‖ξ‖ ^ 2) * ‖(w₀ : E → ℂ) ξ‖ ^ 2 =
      ‖(WithLp.ofLp U₀).fst‖ ^ 2 := (norm_sq_h1Ang_eq n (WithLp.ofLp U₀).fst).symm
  have hI1 : (2 * π) ^ (-(n : ℝ)) * ∫ ξ : E, ‖(w₁ : E → ℂ) ξ‖ ^ 2 =
      ‖(WithLp.ofLp U₀).snd‖ ^ 2 := (norm_sq_snd_lp_eq (WithLp.ofLp U₀).snd).symm
  have hU : ‖(WithLp.ofLp U₀).fst‖ ^ 2 + ‖(WithLp.ofLp U₀).snd‖ ^ 2 = ‖U₀‖ ^ 2 := by
    simpa using (WithLp.prod_norm_sq_eq_of_L2 U₀).symm
  have hsq : ‖fourierOrbitState hμ ht U₀‖ ^ 2 ≤ (2 * (t + 2) * ‖U₀‖) ^ 2 := by
    rw [norm_sq_waveState_eq]
    have hsum := add_le_add hle_f hle_s
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (2 * π) ^ (-(n : ℝ)))
    have hrhs : (2 * π) ^ (-(n : ℝ)) *
        ((∫ ξ : E, 2 * ((1 + ‖ξ‖ ^ 2) * ‖(w₀ : E → ℂ) ξ‖ ^ 2) +
            (2 * (t + 1) ^ 2) * ‖(w₁ : E → ℂ) ξ‖ ^ 2) +
          ∫ ξ : E, 2 * ((1 + ‖ξ‖ ^ 2) * ‖(w₀ : E → ℂ) ξ‖ ^ 2) + 2 * ‖(w₁ : E → ℂ) ξ‖ ^ 2) =
        4 * ‖(WithLp.ofLp U₀).fst‖ ^ 2 +
          (2 * (t + 1) ^ 2 + 2) * ‖(WithLp.ofLp U₀).snd‖ ^ 2 := by
      rw [integral_add (hint0.const_mul 2) (hint1.const_mul _),
        integral_add (hint0.const_mul 2) (hint1.const_mul 2)]
      simp only [integral_const_mul]
      linear_combination 4 * hI0 + (2 * (t + 1) ^ 2 + 2) * hI1
    have hcoeff1 : (4 : ℝ) ≤ (2 * (t + 2)) ^ 2 := by nlinarith
    have hcoeff2 : 2 * (t + 1) ^ 2 + 2 ≤ (2 * (t + 2)) ^ 2 := by nlinarith
    calc (2 * π) ^ (-(n : ℝ)) * ((∫ ξ : E, (1 + ‖ξ‖ ^ 2) *
          ‖(angularFourier n (h1ToLp n (WithLp.ofLp (fourierOrbitState hμ ht U₀)).fst.toH1) :
            E → ℂ) ξ‖ ^ 2) +
          ∫ ξ : E, ‖(angularFourier n (WithLp.ofLp (fourierOrbitState hμ ht U₀)).snd :
            E → ℂ) ξ‖ ^ 2)
        ≤ 4 * ‖(WithLp.ofLp U₀).fst‖ ^ 2 +
            (2 * (t + 1) ^ 2 + 2) * ‖(WithLp.ofLp U₀).snd‖ ^ 2 := hmul.trans_eq hrhs
      _ ≤ (2 * (t + 2)) ^ 2 * ‖(WithLp.ofLp U₀).fst‖ ^ 2 +
            (2 * (t + 2)) ^ 2 * ‖(WithLp.ofLp U₀).snd‖ ^ 2 := by gcongr
      _ = (2 * (t + 2) * ‖U₀‖) ^ 2 := by rw [← mul_add, hU]; ring
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

private lemma h1ToLp_real_smul {n : ℕ} (r : ℝ) (u : H1Ang n) :
    h1ToLp n (r • u).toH1 = r • h1ToLp n u.toH1 := by
  have h1 : (r • u).toH1 = (r : ℂ) • u.toH1 := by
    rw [toH1_real_smul]
    exact BesselPotentialSpace.ext (by
      rw [BesselPotentialSpace.toDistr_smul r, BesselPotentialSpace.toDistr_smul (r : ℂ),
        ← Complex.coe_smul])
  rw [h1, map_smul]
  simpa [Complex.real_smul] using smul_one_smul ℂ r (h1ToLp n u.toH1)

private lemma coeFn_af_fst_add {n : ℕ} (U V : WaveState n) :
    (angularFourier n (h1ToLp n (WithLp.ofLp (U + V)).fst.toH1) :
        EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (angularFourier n (h1ToLp n (WithLp.ofLp U).fst.toH1) :
          EuclideanSpace ℝ (Fin n) → ℂ) ξ +
        (angularFourier n (h1ToLp n (WithLp.ofLp V).fst.toH1) :
          EuclideanSpace ℝ (Fin n) → ℂ) ξ := by
  have h : h1ToLp n (WithLp.ofLp (U + V)).fst.toH1 =
      h1ToLp n (WithLp.ofLp U).fst.toH1 + h1ToLp n (WithLp.ofLp V).fst.toH1 := by
    simp [WithLp.ofLp_add, Prod.fst_add, toH1_add, map_add]
  rw [h]; exact coeFn_angularFourier_add _ _

private lemma coeFn_af_fst_smul {n : ℕ} (r : ℝ) (U : WaveState n) :
    (angularFourier n (h1ToLp n (WithLp.ofLp (r • U)).fst.toH1) :
        EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (r : ℂ) * (angularFourier n (h1ToLp n (WithLp.ofLp U).fst.toH1) :
        EuclideanSpace ℝ (Fin n) → ℂ) ξ := by
  have h : h1ToLp n (WithLp.ofLp (r • U)).fst.toH1 =
      r • h1ToLp n (WithLp.ofLp U).fst.toH1 := by
    rw [WithLp.ofLp_smul]; exact h1ToLp_real_smul r (WithLp.ofLp U).fst
  rw [h]; exact coeFn_angularFourier_real_smul r _

private lemma coeFn_af_snd_add {n : ℕ} (U V : WaveState n) :
    (angularFourier n (WithLp.ofLp (U + V)).snd : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (angularFourier n (WithLp.ofLp U).snd : EuclideanSpace ℝ (Fin n) → ℂ) ξ +
        (angularFourier n (WithLp.ofLp V).snd : EuclideanSpace ℝ (Fin n) → ℂ) ξ := by
  have h : (WithLp.ofLp (U + V)).snd = (WithLp.ofLp U).snd + (WithLp.ofLp V).snd := rfl
  rw [h]; exact coeFn_angularFourier_add _ _

private lemma coeFn_af_snd_smul {n : ℕ} (r : ℝ) (U : WaveState n) :
    (angularFourier n (WithLp.ofLp (r • U)).snd : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (r : ℂ) *
        (angularFourier n (WithLp.ofLp U).snd : EuclideanSpace ℝ (Fin n) → ℂ) ξ := by
  have h : (WithLp.ofLp (r • U)).snd = r • (WithLp.ofLp U).snd := rfl
  rw [h]; exact coeFn_angularFourier_real_smul r _

private lemma waveState_ext_of_ae {n : ℕ} {U V : WaveState n}
    (hfst : (angularFourier n (h1ToLp n (WithLp.ofLp U).fst.toH1) :
        EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      (angularFourier n (h1ToLp n (WithLp.ofLp V).fst.toH1) :
        EuclideanSpace ℝ (Fin n) → ℂ))
    (hsnd : (angularFourier n (WithLp.ofLp U).snd : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      (angularFourier n (WithLp.ofLp V).snd : EuclideanSpace ℝ (Fin n) → ℂ)) :
    U = V := by
  apply (WithLp.equiv 2 _).injective
  ext1
  · exact H1Ang.ext (h1ToLp_injective n ((angularFourier n).injective (Lp.ext hfst)))
  · exact (angularFourier n).injective (Lp.ext hsnd)

private lemma fourierOrbitState_add {n : ℕ} {μ t : ℝ} (hμ : 0 ≤ μ) (ht : 0 ≤ t)
    (U V : WaveState n) :
    fourierOrbitState hμ ht (U + V) =
      fourierOrbitState hμ ht U + fourierOrbitState hμ ht V := by
  refine waveState_ext_of_ae ?_ ?_
  · filter_upwards [coeFn_angularFourier_fst_fourierOrbitState hμ ht (U + V),
      coeFn_angularFourier_fst_fourierOrbitState hμ ht U,
      coeFn_angularFourier_fst_fourierOrbitState hμ ht V,
      coeFn_af_fst_add (fourierOrbitState hμ ht U) (fourierOrbitState hμ ht V),
      coeFn_af_fst_add U V, coeFn_af_snd_add U V] with ξ huv hu hv h1 h0 hs
    rw [huv, h1, hu, hv, h0, hs]; ring
  · filter_upwards [coeFn_angularFourier_snd_fourierOrbitState hμ ht (U + V),
      coeFn_angularFourier_snd_fourierOrbitState hμ ht U,
      coeFn_angularFourier_snd_fourierOrbitState hμ ht V,
      coeFn_af_snd_add (fourierOrbitState hμ ht U) (fourierOrbitState hμ ht V),
      coeFn_af_fst_add U V, coeFn_af_snd_add U V] with ξ huv hu hv h1 h0 hs
    rw [huv, h1, hu, hv, h0, hs]; ring

private lemma fourierOrbitState_smul {n : ℕ} {μ t : ℝ} (hμ : 0 ≤ μ) (ht : 0 ≤ t)
    (r : ℝ) (U : WaveState n) :
    fourierOrbitState hμ ht (r • U) = r • fourierOrbitState hμ ht U := by
  refine waveState_ext_of_ae ?_ ?_
  · filter_upwards [coeFn_angularFourier_fst_fourierOrbitState hμ ht (r • U),
      coeFn_angularFourier_fst_fourierOrbitState hμ ht U,
      coeFn_af_fst_smul r (fourierOrbitState hμ ht U),
      coeFn_af_fst_smul r U, coeFn_af_snd_smul r U] with ξ hru hu h1 h0 hs
    rw [hru, h1, hu, h0, hs]; ring
  · filter_upwards [coeFn_angularFourier_snd_fourierOrbitState hμ ht (r • U),
      coeFn_angularFourier_snd_fourierOrbitState hμ ht U,
      coeFn_af_snd_smul r (fourierOrbitState hμ ht U),
      coeFn_af_fst_smul r U, coeFn_af_snd_smul r U] with ξ hru hu h1 h0 hs
    rw [hru, h1, hu, h0, hs]; ring

private def fourierOrbitCLM {n : ℕ} {μ t : ℝ} (hμ : 0 ≤ μ) (ht : 0 ≤ t) :
    WaveState n →L[ℝ] WaveState n :=
  LinearMap.mkContinuous
    { toFun := fourierOrbitState hμ ht
      map_add' := fourierOrbitState_add hμ ht
      map_smul' := fun r U ↦ fourierOrbitState_smul hμ ht r U }
    (2 * (t + 2)) (norm_fourierOrbitState_le hμ ht)

private def fourierOrbitFun {n : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) (U₀ : WaveState n)
    (t : ℝ) : WaveState n :=
  fourierOrbitState hμ (le_max_left 0 t) U₀

private lemma fourierOrbitFun_eq_of_nonneg {n : ℕ} {μ t : ℝ} (hμ : 0 ≤ μ) (ht : 0 ≤ t)
    (U₀ : WaveState n) :
    fourierOrbitFun hμ U₀ t = fourierOrbitState hμ ht U₀ := by
  have hmax : max 0 t = t := max_eq_right ht
  change fourierOrbitState hμ (le_max_left 0 t) U₀ = fourierOrbitState hμ ht U₀
  grind

private lemma waveDomain_integrable_weights {n : ℕ} {U₀ : WaveState n} (hU₀ : U₀ ∈ waveDomain n) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖ξ‖ ^ 2) ^ 2 *
      ‖(angularFourier n (h1ToLp n (WithLp.ofLp U₀).fst.toH1) :
        EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2) volume ∧
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖ξ‖ ^ 2) *
      ‖(angularFourier n (WithLp.ofLp U₀).snd :
        EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2) volume := by
  obtain ⟨u₀, v₀, huv₀⟩ := (mem_waveDomain_iff U₀).mp hU₀
  have hfst : (WithLp.ofLp U₀).fst.toH1 = h2ToH1 n u₀ :=
    congrArg (fun x : WaveState n ↦ (WithLp.ofLp x).fst.toH1) huv₀.symm
  have hw₀_eq : h1ToLp n (WithLp.ofLp U₀).fst.toH1 = h2ToLp n u₀ := by
    rw [hfst, h1ToLp_h2ToH1]
  have hw₁_eq : (WithLp.ofLp U₀).snd = h1ToLp n v₀ := by rw [← huv₀]
  constructor
  · refine ((memLp_one_add_norm_sq_angularFourier_of_H2 n u₀).integrable_norm_pow
      two_ne_zero).congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [hw₀_eq, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  · refine ((memLp_one_add_norm_sq_rpow_half_angularFourier_of_H1 n v₀).integrable_norm_pow
      two_ne_zero).congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [hw₁_eq, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    norm_num

private lemma fourierOrbitState_mem_waveDomain {n : ℕ} {μ t : ℝ} (hμ : 0 ≤ μ) (ht : 0 ≤ t)
    {U₀ : WaveState n} (hU₀ : U₀ ∈ waveDomain n) :
    fourierOrbitState hμ ht U₀ ∈ waveDomain n := by
  obtain ⟨u₀, v₀, huv₀⟩ := (mem_waveDomain_iff U₀).mp hU₀
  let E := EuclideanSpace ℝ (Fin n)
  let w₀ := angularFourier n (h1ToLp n (WithLp.ofLp U₀).fst.toH1)
  let w₁ := angularFourier n (WithLp.ofLp U₀).snd
  have hw₀_eq : (w₀ : E → ℂ) =ᵐ[volume]
      fun ξ ↦ (angularFourier n (h2ToLp n u₀) : E → ℂ) ξ := by
    have hfst : (WithLp.ofLp U₀).fst.toH1 = h2ToH1 n u₀ :=
      congrArg (fun x : WaveState n ↦ (WithLp.ofLp x).fst.toH1) huv₀.symm
    have h : h1ToLp n (WithLp.ofLp U₀).fst.toH1 = h2ToLp n u₀ := by
      rw [hfst, h1ToLp_h2ToH1]
    rw [show w₀ = angularFourier n (h1ToLp n (WithLp.ofLp U₀).fst.toH1) from rfl, h]
  have hw₁_eq : (w₁ : E → ℂ) =ᵐ[volume]
      fun ξ ↦ (angularFourier n (h1ToLp n v₀) : E → ℂ) ξ := by
    have h : (WithLp.ofLp U₀).snd = h1ToLp n v₀ := by rw [← huv₀]
    rw [show w₁ = angularFourier n (WithLp.ofLp U₀).snd from rfl, h]
  have hm_w2 := aesm_ofReal_one_add_norm_sq n
  have hm_w1 := aesm_ofReal_one_add_norm_sq_rpow_half n
  have hu_mem : MemLp (fun ξ : E ↦ ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) *
      (angularFourier n (h1ToLp n (WithLp.ofLp (fourierOrbitState hμ ht U₀)).fst.toH1) :
        E → ℂ) ξ) 2 volume := by
    have hA : MemLp (fun ξ : E ↦ ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) *
        ((odeSol0 μ ‖ξ‖ t : ℂ) * (w₀ : E → ℂ) ξ)) 2 volume := by
      refine (memLp_one_add_norm_sq_angularFourier_of_H2 n u₀).of_le
        (hm_w2.mul ((aesm_ofReal_ode (measurable_odeSol0 μ t)).mul
          (Lp.aestronglyMeasurable w₀))) ?_
      filter_upwards [hw₀_eq] with ξ hξ
      rw [norm_mul, norm_mul, norm_mul, hξ, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, mul_left_comm]
      have hle := mul_le_of_le_one_left (by positivity : 0 ≤ (1 + ‖ξ‖ ^ 2) *
          ‖(angularFourier n (h2ToLp n u₀) : E → ℂ) ξ‖) (abs_odeSol0_le hμ (norm_nonneg ξ) ht)
      simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖ξ‖ ^ 2)]
        using hle
    have hB : MemLp (fun ξ : E ↦ ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) *
        ((odeSol1 μ ‖ξ‖ t : ℂ) * (w₁ : E → ℂ) ξ)) 2 volume := by
      refine (memLp_one_add_norm_sq_rpow_half_angularFourier_of_H1 n v₀).of_le_mul (c := t + 1)
        (hm_w2.mul ((aesm_ofReal_ode (measurable_odeSol1 μ t)).mul
          (Lp.aestronglyMeasurable w₁))) ?_
      filter_upwards [hw₁_eq] with ξ hξ
      rw [norm_mul, norm_mul, norm_mul, hξ, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
      have hrn : ‖(((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ)‖ = (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hrn]
      have hsq1 : (1 + ‖ξ‖ ^ 2 : ℝ) =
          (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      have hbnd : (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * |odeSol1 μ ‖ξ‖ t| ≤ t + 1 := by
        have h1r := one_add_norm_sq_rpow_half_le n ξ
        calc (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * |odeSol1 μ ‖ξ‖ t|
            ≤ (1 + ‖ξ‖) * |odeSol1 μ ‖ξ‖ t| := mul_le_mul_of_nonneg_right h1r (abs_nonneg _)
          _ = |odeSol1 μ ‖ξ‖ t| + ‖ξ‖ * |odeSol1 μ ‖ξ‖ t| := by ring
          _ ≤ t + 1 := add_le_add (abs_odeSol1_le hμ (norm_nonneg ξ) ht)
            (mul_abs_odeSol1_le hμ (norm_nonneg ξ) ht)
      calc (1 + ‖ξ‖ ^ 2) * (|odeSol1 μ ‖ξ‖ t| * ‖(angularFourier n (h1ToLp n v₀) : E → ℂ) ξ‖)
          = ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * |odeSol1 μ ‖ξ‖ t|) *
              ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖(angularFourier n (h1ToLp n v₀) : E → ℂ) ξ‖) := by
            linear_combination hsq1 * (|odeSol1 μ ‖ξ‖ t| *
              ‖(angularFourier n (h1ToLp n v₀) : E → ℂ) ξ‖)
        _ ≤ (t + 1) * ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) *
              ‖(angularFourier n (h1ToLp n v₀) : E → ℂ) ξ‖) :=
            mul_le_mul_of_nonneg_right hbnd (by positivity)
    refine (hA.add hB).ae_eq ?_
    filter_upwards [coeFn_angularFourier_fst_fourierOrbitState hμ ht U₀] with ξ hξ
    simp only [Pi.add_apply]; rw [hξ]; ring
  have hv_mem : MemLp (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      (angularFourier n (WithLp.ofLp (fourierOrbitState hμ ht U₀)).snd : E → ℂ) ξ) 2 volume := by
    have hA : MemLp (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        ((odeDeriv0 μ ‖ξ‖ t : ℂ) * (w₀ : E → ℂ) ξ)) 2 volume := by
      refine (memLp_one_add_norm_sq_angularFourier_of_H2 n u₀).of_le
        (hm_w1.mul ((aesm_ofReal_ode (measurable_odeDeriv0 μ t)).mul
          (Lp.aestronglyMeasurable w₀))) ?_
      filter_upwards [hw₀_eq] with ξ hξ
      rw [norm_mul, norm_mul, norm_mul, hξ, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
      have hrn : ‖((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ)‖ = 1 + ‖ξ‖ ^ 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hrn]
      have hle : (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * |odeDeriv0 μ ‖ξ‖ t| ≤ 1 + ‖ξ‖ ^ 2 := by
        calc (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * |odeDeriv0 μ ‖ξ‖ t|
            ≤ (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖ξ‖ :=
              mul_le_mul_of_nonneg_left (abs_odeDeriv0_le hμ (norm_nonneg ξ) ht) (by positivity)
          _ ≤ (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left (norm_le_one_add_norm_sq_rpow_half n ξ) (by positivity)
          _ = 1 + ‖ξ‖ ^ 2 := by rw [← Real.rpow_add (by positivity)]; norm_num
      calc (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) *
            (|odeDeriv0 μ ‖ξ‖ t| * ‖(angularFourier n (h2ToLp n u₀) : E → ℂ) ξ‖)
          = ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * |odeDeriv0 μ ‖ξ‖ t|) *
              ‖(angularFourier n (h2ToLp n u₀) : E → ℂ) ξ‖ := by ring
        _ ≤ (1 + ‖ξ‖ ^ 2) * ‖(angularFourier n (h2ToLp n u₀) : E → ℂ) ξ‖ :=
            mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    have hB : MemLp (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        ((odeDeriv1 μ ‖ξ‖ t : ℂ) * (w₁ : E → ℂ) ξ)) 2 volume := by
      refine (memLp_one_add_norm_sq_rpow_half_angularFourier_of_H1 n v₀).of_le
        (hm_w1.mul ((aesm_ofReal_ode (measurable_odeDeriv1 μ t)).mul
          (Lp.aestronglyMeasurable w₁))) ?_
      filter_upwards [hw₁_eq] with ξ hξ
      rw [norm_mul, norm_mul, norm_mul, hξ, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, mul_left_comm]
      have hle := mul_le_of_le_one_left (by positivity : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) *
          ‖(angularFourier n (h1ToLp n v₀) : E → ℂ) ξ‖) (abs_odeDeriv1_le hμ (norm_nonneg ξ) ht)
      simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖ξ‖ ^ 2)]
        using hle
    refine (hA.add hB).ae_eq ?_
    filter_upwards [coeFn_angularFourier_snd_fourierOrbitState hμ ht U₀] with ξ hξ
    simp only [Pi.add_apply]; rw [hξ]; ring
  obtain ⟨ut, hut⟩ := exists_H2_of_memLp_angularFourier _ hu_mem
  obtain ⟨vt, hvt⟩ := exists_H1_of_memLp_angularFourier _ hv_mem
  refine (mem_waveDomain_iff _).mpr ⟨ut, vt, ?_⟩
  apply (WithLp.equiv 2 _).injective
  ext1
  · apply H1Ang.ext; apply h1ToLp_injective n
    change h1ToLp n (h2ToH1 n ut) = h1ToLp n (WithLp.ofLp (fourierOrbitState hμ ht U₀)).fst.toH1
    rw [h1ToLp_h2ToH1]; exact hut
  · exact hvt

private lemma fourierOrbitFun_mem_waveDomain {n : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    {U₀ : WaveState n} (hU₀ : U₀ ∈ waveDomain n) (t : ℝ) :
    fourierOrbitFun hμ U₀ t ∈ waveDomain n :=
  fourierOrbitState_mem_waveDomain hμ (le_max_left 0 t) hU₀

private lemma coeFn_angularFourier_waveGenerator_fourierOrbitFun {n : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    {U₀ : WaveState n} (hU₀ : U₀ ∈ waveDomain n) {r : ℝ} (hr : 0 ≤ r) :
    let hmem : fourierOrbitFun hμ U₀ r ∈ (waveGenerator n μ).domain :=
      waveGenerator_domain n μ ▸ fourierOrbitFun_mem_waveDomain hμ hU₀ r
    let G := waveGenerator n μ ⟨fourierOrbitFun hμ U₀ r, hmem⟩
    let w₀ := angularFourier n (h1ToLp n (WithLp.ofLp U₀).fst.toH1)
    let w₁ := angularFourier n (WithLp.ofLp U₀).snd
    ((angularFourier n (h1ToLp n (WithLp.ofLp G).fst.toH1) :
        EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (odeDeriv0 μ ‖ξ‖ r : ℂ) * (w₀ : EuclideanSpace ℝ (Fin n) → ℂ) ξ +
        (odeDeriv1 μ ‖ξ‖ r : ℂ) * (w₁ : EuclideanSpace ℝ (Fin n) → ℂ) ξ) ∧
    ((angularFourier n (WithLp.ofLp G).snd : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ -(((‖ξ‖ ^ 2 : ℝ) : ℂ) *
          ((odeSol0 μ ‖ξ‖ r : ℂ) * (w₀ : EuclideanSpace ℝ (Fin n) → ℂ) ξ +
            (odeSol1 μ ‖ξ‖ r : ℂ) * (w₁ : EuclideanSpace ℝ (Fin n) → ℂ) ξ) +
        (μ : ℂ) * ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) *
          ((odeDeriv0 μ ‖ξ‖ r : ℂ) * (w₀ : EuclideanSpace ℝ (Fin n) → ℂ) ξ +
            (odeDeriv1 μ ‖ξ‖ r : ℂ) * (w₁ : EuclideanSpace ℝ (Fin n) → ℂ) ξ))) := by
  intro hmem G w₀ w₁
  obtain ⟨ur, vr, huvr⟩ := (mem_waveDomain_iff _).mp (waveGenerator_domain n μ ▸ hmem)
  have hsub : (⟨fourierOrbitFun hμ U₀ r, hmem⟩ : (waveGenerator n μ).domain) =
      ⟨WithLp.toLp 2 (⟨h2ToH1 n ur⟩, h1ToLp n vr),
        waveGenerator_domain n μ ▸ waveState_mem_waveDomain ur vr⟩ :=
    Subtype.ext huvr.symm
  have hfst_r : (WithLp.ofLp (fourierOrbitFun hμ U₀ r)).fst.toH1 = h2ToH1 n ur :=
    congrArg (fun x : WaveState n ↦ (WithLp.ofLp x).fst.toH1) huvr.symm
  have hsnd_r : (WithLp.ofLp (fourierOrbitFun hμ U₀ r)).snd = h1ToLp n vr :=
    congrArg (fun x : WaveState n ↦ (WithLp.ofLp x).snd) huvr.symm
  have hgen_r : G =
      WithLp.toLp 2 ((⟨vr⟩ : H1Ang n), laplacianH2 n ur - (μ : ℂ) • logDampingH1 n vr) := by
    dsimp only [G]; rw [hsub, waveGenerator_apply]
  constructor
  · rw [hgen_r]; dsimp only [WithLp.ofLp_toLp]; rw [← hsnd_r, fourierOrbitFun_eq_of_nonneg hμ hr]
    exact coeFn_angularFourier_snd_fourierOrbitState hμ hr U₀
  · have hlap : (angularFourier n (laplacianH2 n ur) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
        fun ξ ↦ -((‖ξ‖ ^ 2 : ℝ) : ℂ) *
          ((odeSol0 μ ‖ξ‖ r : ℂ) * (w₀ : EuclideanSpace ℝ (Fin n) → ℂ) ξ +
            (odeSol1 μ ‖ξ‖ r : ℂ) * (w₁ : EuclideanSpace ℝ (Fin n) → ℂ) ξ) := by
      refine (angularFourier_laplacian_H2 n ur).trans ?_
      have heq : h2ToLp n ur = h1ToLp n (WithLp.ofLp (fourierOrbitState hμ hr U₀)).fst.toH1 := by
        rw [← fourierOrbitFun_eq_of_nonneg hμ hr, hfst_r, h1ToLp_h2ToH1]
      rw [heq]
      filter_upwards [coeFn_angularFourier_fst_fourierOrbitState hμ hr U₀] with ξ hξ
      rw [hξ]
    have hlog : (angularFourier n ((μ : ℂ) • logDampingH1 n vr) :
          EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
        fun ξ ↦ (μ : ℂ) * ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) *
          ((odeDeriv0 μ ‖ξ‖ r : ℂ) * (w₀ : EuclideanSpace ℝ (Fin n) → ℂ) ξ +
            (odeDeriv1 μ ‖ξ‖ r : ℂ) * (w₁ : EuclideanSpace ℝ (Fin n) → ℂ) ξ) := by
      rw [map_smul]
      filter_upwards [Lp.coeFn_smul (μ : ℂ) (angularFourier n (logDampingH1 n vr)),
        coeFn_angularFourier_logDampingH1 n vr,
        coeFn_angularFourier_snd_fourierOrbitState hμ hr U₀] with ξ hsm hld hsnd
      rw [hsm, Pi.smul_apply, smul_eq_mul, hld, ← hsnd_r,
        fourierOrbitFun_eq_of_nonneg hμ hr, hsnd]; ring
    rw [hgen_r]; dsimp only [WithLp.ofLp_toLp]
    filter_upwards [coeFn_angularFourier_sub (laplacianH2 n ur) ((μ : ℂ) • logDampingH1 n vr),
      hlap, hlog] with ξ hsub' hl hg
    rw [hsub', hl, hg]; ring

private lemma sq_sum_four_le (z : ℂ) (a b c d A B : ℝ)
    (hz : ‖z‖ ≤ a + b + c + d) (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ A) (hd : d ≤ B) :
    ‖z‖ ^ 2 ≤ 8 * A ^ 2 + 8 * B ^ 2 := by
  have h1 : ‖z‖ ≤ 2 * A + 2 * B := hz.trans (by linarith)
  have h12 := pow_le_pow_left₀ (norm_nonneg z) h1 2
  nlinarith [sq_nonneg (2 * A - 2 * B)]

private lemma combine_freq_bound {μ r a b : ℝ} (hμ : 0 ≤ μ) (hr : 1 ≤ r) (ha : 0 ≤ a)
    (hb : 0 ≤ b) {t1 t2 : ℝ}
    (ht1 : t1 ≤ 8 * r ^ 2 * a + 8 * r * b)
    (ht2 : t2 ≤ 8 * (1 + μ) ^ 2 * r ^ 2 * a + 8 * (1 + μ) ^ 2 * r * b) :
    t1 + t2 ≤ 16 * (1 + μ) ^ 2 * (r ^ 2 * a) + 16 * (1 + μ) ^ 2 * (r * b) := by
  have h1mu : (1 : ℝ) ≤ (1 + μ) ^ 2 := by nlinarith
  nlinarith [sq_nonneg r, mul_nonneg (sq_nonneg r) ha, mul_nonneg (by linarith : 0 ≤ r) hb]

private lemma sq_add_sub_two_le (w₀ w₁ : ℂ) {r a₀ b₀ c₀ d₀ : ℝ} (hr : 1 ≤ r)
    (ha : |a₀| ≤ r ^ (1 / 2 : ℝ)) (hb : |b₀| ≤ 1) (hc : |c₀| ≤ r ^ (1 / 2 : ℝ)) (hd : |d₀| ≤ 1) :
    r * ‖((a₀ : ℂ) * w₀ + (b₀ : ℂ) * w₁) - ((c₀ : ℂ) * w₀ + (d₀ : ℂ) * w₁)‖ ^ 2 ≤
      8 * r ^ 2 * ‖w₀‖ ^ 2 + 8 * r * ‖w₁‖ ^ 2 := by
  have hr0 : 0 ≤ r := by linarith
  have hre : ((a₀ : ℂ) * w₀ + (b₀ : ℂ) * w₁) - ((c₀ : ℂ) * w₀ + (d₀ : ℂ) * w₁) =
      ((a₀ : ℂ) * w₀ - (c₀ : ℂ) * w₀) + ((b₀ : ℂ) * w₁ - (d₀ : ℂ) * w₁) := by ring
  have htri : ‖((a₀ : ℂ) * w₀ + (b₀ : ℂ) * w₁) - ((c₀ : ℂ) * w₀ + (d₀ : ℂ) * w₁)‖ ≤
      ‖(a₀ : ℂ) * w₀‖ + ‖(b₀ : ℂ) * w₁‖ + ‖(c₀ : ℂ) * w₀‖ + ‖(d₀ : ℂ) * w₁‖ := by
    rw [hre]
    exact ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))).trans_eq
      (by ring)
  have h1 : ‖(a₀ : ℂ) * w₀‖ ≤ r ^ (1 / 2 : ℝ) * ‖w₀‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  have h2 : ‖(b₀ : ℂ) * w₁‖ ≤ ‖w₁‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hb
  have h3 : ‖(c₀ : ℂ) * w₀‖ ≤ r ^ (1 / 2 : ℝ) * ‖w₀‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  have h4 : ‖(d₀ : ℂ) * w₁‖ ≤ ‖w₁‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hd
  have hsq := sq_sum_four_le _ _ _ _ _ (r ^ (1 / 2 : ℝ) * ‖w₀‖) ‖w₁‖ htri h1 h2 h3 h4
  have hpow : (r ^ (1 / 2 : ℝ)) ^ 2 = r := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr0]; norm_num
  rw [mul_pow, hpow] at hsq
  nlinarith [sq_nonneg r]

private lemma sq_sum_two_pair_le (z₀ z₁ w₀ w₁ : ℂ) {μ r : ℝ} (_hμ : 0 ≤ μ) (_hr : 1 ≤ r)
    (h0 : ‖z₀‖ ≤ 2 * (1 + μ) * r * ‖w₀‖) (h1 : ‖z₁‖ ≤ 2 * (1 + μ) * r ^ (1 / 2 : ℝ) * ‖w₁‖) :
    ‖z₀ + z₁‖ ^ 2 ≤ 8 * (1 + μ) ^ 2 * r ^ 2 * ‖w₀‖ ^ 2 + 8 * (1 + μ) ^ 2 * r * ‖w₁‖ ^ 2 := by
  have hr0 : 0 ≤ r := by linarith
  have htri := (norm_add_le z₀ z₁).trans (add_le_add h0 h1)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hdiff : (2 * (1 + μ) * r * ‖w₀‖ + 2 * (1 + μ) * r ^ (1 / 2 : ℝ) * ‖w₁‖) ^ 2 ≤
      2 * (2 * (1 + μ) * r * ‖w₀‖) ^ 2 + 2 * (2 * (1 + μ) * r ^ (1 / 2 : ℝ) * ‖w₁‖) ^ 2 := by
    nlinarith [sq_nonneg (2 * (1 + μ) * r * ‖w₀‖ - 2 * (1 + μ) * r ^ (1 / 2 : ℝ) * ‖w₁‖)]
  have hpow : (r ^ (1 / 2 : ℝ)) ^ 2 = r := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr0]; norm_num
  refine (hsq.trans hdiff).trans_eq ?_
  rw [mul_pow, mul_pow, mul_pow, mul_pow]
  linear_combination (8 * (1 + μ) ^ 2 * ‖w₁‖ ^ 2) * hpow

private lemma norm_inv_mul_real_sub_mul_le {a b c d B : ℝ} (h : |(a - b) / (c - d)| ≤ B)
    (w : ℂ) :
    ‖((c - d : ℝ) : ℂ)⁻¹ * ((a - b : ℝ) : ℂ) * w‖ ≤ B * ‖w‖ := by
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, ← div_eq_inv_mul, ← abs_div]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

private lemma norm_damped_ode_term0_le {n : ℕ} {μ r₀ r₁ : ℝ} (hμ : 0 ≤ μ)
    (ξ : EuclideanSpace ℝ (Fin n)) (hr₀ : |r₀| ≤ 1) (hr₁ : |r₁| ≤ ‖ξ‖) (w : ℂ) :
    ‖((‖ξ‖ ^ 2 : ℝ) : ℂ) * ((r₀ : ℂ) * w) +
        (μ : ℂ) * ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) * ((r₁ : ℂ) * w)‖ ≤
      (1 + μ) * (1 + ‖ξ‖ ^ 2) * ‖w‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_eq_abs, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hμ,
    Real.norm_of_nonneg (Real.log_nonneg (by linarith [norm_nonneg ξ])), Real.norm_eq_abs]
  have h1 : ‖ξ‖ ^ 2 * |r₀| ≤ 1 + ‖ξ‖ ^ 2 := by
    linarith [mul_le_of_le_one_right (sq_nonneg ‖ξ‖) hr₀]
  have h2 : μ * Real.log (1 + ‖ξ‖) * |r₁| ≤ μ * (1 + ‖ξ‖ ^ 2) :=
    (mul_le_mul (mul_le_mul_of_nonneg_left (log_one_add_norm_le_norm n ξ) hμ) hr₁ (abs_nonneg _)
      (by positivity)).trans (by nlinarith [sq_nonneg ‖ξ‖, hμ])
  nlinarith [norm_nonneg w]

private lemma norm_damped_ode_term1_le {n : ℕ} {μ r₀ r₁ : ℝ} (hμ : 0 ≤ μ)
    (ξ : EuclideanSpace ℝ (Fin n)) (hr₀ : ‖ξ‖ * |r₀| ≤ 1) (hr₁ : |r₁| ≤ 1) (w : ℂ) :
    ‖((‖ξ‖ ^ 2 : ℝ) : ℂ) * ((r₀ : ℂ) * w) +
        (μ : ℂ) * ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) * ((r₁ : ℂ) * w)‖ ≤
      (1 + μ) * (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖w‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_eq_abs, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hμ,
    Real.norm_of_nonneg (Real.log_nonneg (by linarith [norm_nonneg ξ])), Real.norm_eq_abs]
  have h1 : ‖ξ‖ ^ 2 * |r₀| ≤ (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by
    calc ‖ξ‖ ^ 2 * |r₀| = ‖ξ‖ * (‖ξ‖ * |r₀|) := by ring
      _ ≤ ‖ξ‖ * 1 := mul_le_mul_of_nonneg_left hr₀ (norm_nonneg _)
      _ ≤ (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := (mul_one ‖ξ‖).symm ▸ norm_le_one_add_norm_sq_rpow_half n ξ
  have h2 : μ * Real.log (1 + ‖ξ‖) * |r₁| ≤ μ * (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by
    have h2a := mul_le_mul (mul_le_mul_of_nonneg_left (log_one_add_norm_le_norm n ξ) hμ) hr₁
      (abs_nonneg _) (by positivity)
    rw [mul_one] at h2a
    exact h2a.trans (mul_le_mul_of_nonneg_left (norm_le_one_add_norm_sq_rpow_half n ξ) hμ)
  nlinarith [norm_nonneg w]

private lemma tendsto_ofReal_inv_sub_mul_diff {f : ℝ → ℝ} {t f' : ℝ} {S : Set ℝ}
    (hd : HasDerivAt f f' t) (hsub : 𝓝[S] t ≤ 𝓝[≠] t) :
    Filter.Tendsto (fun s : ℝ ↦ ((s - t : ℝ) : ℂ)⁻¹ * ((f s - f t : ℝ) : ℂ))
      (𝓝[S] t) (𝓝 (f' : ℂ)) := by
  have hd' : Filter.Tendsto (fun s : ℝ ↦ (s - t)⁻¹ * (f s - f t)) (𝓝[≠] t) (𝓝 f') :=
    hd.tendsto_slope.congr fun s ↦ by simp [slope, vsub_eq_sub, smul_eq_mul]
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (hd'.mono_left hsub)).congr
    fun s ↦ by simp only [Function.comp_def, Complex.ofReal_mul, Complex.ofReal_inv]

private lemma norm_sq_waveState_of_ae {n : ℕ} (U : WaveState n)
    {A B : EuclideanSpace ℝ (Fin n) → ℂ}
    (hA_ae : (angularFourier n (h1ToLp n (WithLp.ofLp U).fst.toH1) :
        EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] A)
    (hB_ae : (angularFourier n (WithLp.ofLp U).snd :
        EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] B) :
    ‖U‖ ^ 2 = (2 * π) ^ (-(n : ℝ)) *
      ∫ ξ, (1 + ‖ξ‖ ^ 2) * ‖A ξ‖ ^ 2 + ‖B ξ‖ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin n)
  have hint1 : Integrable (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) * ‖A ξ‖ ^ 2) volume := by
    refine ((memLp_one_add_norm_sq_rpow_half_angularFourier_of_H1 n
      (WithLp.ofLp U).fst.toH1).integrable_norm_pow two_ne_zero).congr ?_
    filter_upwards [hA_ae] with ξ hξ
    rw [← hξ, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      one_add_norm_sq_rpow_half_sq]
  have hint2 : Integrable (fun ξ : E ↦ ‖B ξ‖ ^ 2) volume := by
    refine ((Lp.memLp (angularFourier n (WithLp.ofLp U).snd)).integrable_norm_pow
      two_ne_zero).congr ?_
    filter_upwards [hB_ae] with ξ hξ; rw [hξ]
  have hI1 : ∫ ξ : E, (1 + ‖ξ‖ ^ 2) *
        ‖(angularFourier n (h1ToLp n (WithLp.ofLp U).fst.toH1) : E → ℂ) ξ‖ ^ 2 =
      ∫ ξ : E, (1 + ‖ξ‖ ^ 2) * ‖A ξ‖ ^ 2 := by
    refine integral_congr_ae ?_; filter_upwards [hA_ae] with ξ hξ; rw [hξ]
  have hI2 : ∫ ξ : E, ‖(angularFourier n (WithLp.ofLp U).snd : E → ℂ) ξ‖ ^ 2 =
      ∫ ξ : E, ‖B ξ‖ ^ 2 := by
    refine integral_congr_ae ?_; filter_upwards [hB_ae] with ξ hξ; rw [hξ]
  rw [norm_sq_waveState_eq, hI1, hI2, ← integral_add hint1 hint2]

private lemma aesm_ode_pair {n : ℕ} {μ : ℝ} (f g : ℝ → ℝ → ℝ → ℝ)
    (hf : ∀ s : ℝ, Measurable fun r ↦ f μ r s) (hg : ∀ s : ℝ, Measurable fun r ↦ g μ r s)
    (w₀ w₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (s t : ℝ) :
    AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ((f μ ‖ξ‖ s - f μ ‖ξ‖ t : ℝ) : ℂ) * (w₀ : EuclideanSpace ℝ (Fin n) → ℂ) ξ +
          ((g μ ‖ξ‖ s - g μ ‖ξ‖ t : ℝ) : ℂ) * (w₁ : EuclideanSpace ℝ (Fin n) → ℂ) ξ) volume := by
  have ha := (aesm_ofReal_sub (aesm_ofReal_ode (hf s)) (aesm_ofReal_ode (hf t))).mul
    (Lp.aestronglyMeasurable w₀)
  have hb := (aesm_ofReal_sub (aesm_ofReal_ode (hg s)) (aesm_ofReal_ode (hg t))).mul
    (Lp.aestronglyMeasurable w₁)
  rw [Pi.mul_def] at ha hb
  exact ha.add hb

private lemma aesm_ode_single {n : ℕ} {μ : ℝ} (f g : ℝ → ℝ → ℝ → ℝ)
    (hf : ∀ s : ℝ, Measurable fun r ↦ f μ r s) (hg : ∀ s : ℝ, Measurable fun r ↦ g μ r s)
    (w₀ w₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (t : ℝ) :
    AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (f μ ‖ξ‖ t : ℂ) * (w₀ : EuclideanSpace ℝ (Fin n) → ℂ) ξ +
          (g μ ‖ξ‖ t : ℂ) * (w₁ : EuclideanSpace ℝ (Fin n) → ℂ) ξ) volume := by
  have ha := (aesm_ofReal_ode (hf t)).mul (Lp.aestronglyMeasurable w₀)
  have hb := (aesm_ofReal_ode (hg t)).mul (Lp.aestronglyMeasurable w₁)
  rw [Pi.mul_def] at ha hb
  exact ha.add hb

private lemma aesm_fourier_sq_energy {n : ℕ} {A B : EuclideanSpace ℝ (Fin n) → ℂ}
    (hA : AEStronglyMeasurable A volume) (hB : AEStronglyMeasurable B volume) :
    AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (2 * π) ^ (-(n : ℝ)) * ((1 + ‖ξ‖ ^ 2) * ‖A ξ‖ ^ 2 + ‖B ξ‖ ^ 2)) volume :=
  ((aesm_one_add_norm_sq n).mul (hA.norm.pow 2)).add (hB.norm.pow 2) |>.const_mul _

private lemma dist_lt_of_integral_dom {E : Type*} [MeasurableSpace E] {μV : Measure E}
    {X : Type*} [PseudoMetricSpace X] {f : ℝ → X} {y : X} {S : Set ℝ} {t : ℝ}
    {F : ℝ → E → ℝ} {bound : E → ℝ}
    (hF_meas : ∀ s : ℝ, AEStronglyMeasurable (F s) μV)
    (hF_bound : ∀ s ∈ S, ∀ᵐ ξ ∂μV, ‖F s ξ‖ ≤ bound ξ)
    (hbound_int : Integrable bound μV)
    (hF_lim : ∀ᵐ ξ ∂μV, Filter.Tendsto (fun s ↦ F s ξ) (𝓝[S] t) (𝓝 0))
    (hnorm_eq : ∀ s ∈ S, dist (f s) y ^ 2 = ∫ ξ, F s ξ ∂μV) :
    ∀ ε > 0, ∃ δ > 0, ∀ s ∈ S, dist s t < δ → dist (f s) y < ε := by
  have hInt_lim : Filter.Tendsto (fun s ↦ ∫ ξ, F s ξ ∂μV) (𝓝[S] t) (𝓝 0) := by
    simpa only [integral_zero] using MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      bound (Filter.Eventually.of_forall hF_meas) (eventually_nhdsWithin_of_forall hF_bound)
      hbound_int hF_lim
  intro ε hε
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp hInt_lim (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
  have hsq_lt : dist (f s) y ^ 2 < ε ^ 2 := by
    rw [hnorm_eq s hs]
    have hlt := hδ_lt hs hdist
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by rw [← hnorm_eq s hs]; positivity)] at hlt
  have hnonneg : 0 ≤ dist (f s) y := dist_nonneg
  nlinarith

private lemma hasDerivWithinAt_fourierOrbitFun {n : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    {U₀ : WaveState n} (hU₀ : U₀ ∈ waveDomain n) {t : ℝ} (ht : 0 ≤ t) :
    ∃ hut : fourierOrbitFun hμ U₀ t ∈ (waveGenerator n μ).domain,
      HasDerivWithinAt (fourierOrbitFun hμ U₀)
        (waveGenerator n μ ⟨fourierOrbitFun hμ U₀ t, hut⟩) (Set.Ici 0) t := by
  have hut : fourierOrbitFun hμ U₀ t ∈ (waveGenerator n μ).domain :=
    waveGenerator_domain n μ ▸ fourierOrbitFun_mem_waveDomain hμ hU₀ t
  refine ⟨hut, ?_⟩
  let E := EuclideanSpace ℝ (Fin n)
  let w₀ := angularFourier n (h1ToLp n (WithLp.ofLp U₀).fst.toH1)
  let w₁ := angularFourier n (WithLp.ofLp U₀).snd
  let G := waveGenerator n μ ⟨fourierOrbitFun hμ U₀ t, hut⟩
  obtain ⟨hG_fst, hG_snd⟩ := coeFn_angularFourier_waveGenerator_fourierOrbitFun hμ hU₀ ht
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  obtain ⟨hint_w0, hint_w1⟩ := waveDomain_integrable_weights hU₀
  let bound : E → ℝ := fun ξ ↦
    (2 * π) ^ (-(n : ℝ)) *
      (16 * (1 + μ) ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ 2 * ‖(w₀ : E → ℂ) ξ‖ ^ 2) +
        16 * (1 + μ) ^ 2 * ((1 + ‖ξ‖ ^ 2) * ‖(w₁ : E → ℂ) ξ‖ ^ 2))
  let F : ℝ → E → ℝ := fun s ξ ↦
    (2 * π) ^ (-(n : ℝ)) *
      ((1 + ‖ξ‖ ^ 2) *
          ‖((s - t : ℝ) : ℂ)⁻¹ *
              (((odeSol0 μ ‖ξ‖ s - odeSol0 μ ‖ξ‖ t : ℝ) : ℂ) * (w₀ : E → ℂ) ξ +
                ((odeSol1 μ ‖ξ‖ s - odeSol1 μ ‖ξ‖ t : ℝ) : ℂ) * (w₁ : E → ℂ) ξ) -
            ((odeDeriv0 μ ‖ξ‖ t : ℂ) * (w₀ : E → ℂ) ξ +
              (odeDeriv1 μ ‖ξ‖ t : ℂ) * (w₁ : E → ℂ) ξ)‖ ^ 2 +
        ‖((s - t : ℝ) : ℂ)⁻¹ *
            (((odeDeriv0 μ ‖ξ‖ s - odeDeriv0 μ ‖ξ‖ t : ℝ) : ℂ) * (w₀ : E → ℂ) ξ +
              ((odeDeriv1 μ ‖ξ‖ s - odeDeriv1 μ ‖ξ‖ t : ℝ) : ℂ) * (w₁ : E → ℂ) ξ) +
          (((‖ξ‖ ^ 2 : ℝ) : ℂ) *
              ((odeSol0 μ ‖ξ‖ t : ℂ) * (w₀ : E → ℂ) ξ +
                (odeSol1 μ ‖ξ‖ t : ℂ) * (w₁ : E → ℂ) ξ) +
            (μ : ℂ) * ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) *
              ((odeDeriv0 μ ‖ξ‖ t : ℂ) * (w₀ : E → ℂ) ξ +
                (odeDeriv1 μ ‖ξ‖ t : ℂ) * (w₁ : E → ℂ) ξ))‖ ^ 2)
  refine dist_lt_of_integral_dom (F := F) (bound := bound) (fun s ↦ ?_) (fun s hs ↦ ?_)
    (((hint_w0.const_mul _).add (hint_w1.const_mul _)).const_mul _) ?_ (fun s hs ↦ ?_)
  · have hA := (aesm_ode_pair odeSol0 odeSol1 (measurable_odeSol0 μ) (measurable_odeSol1 μ)
      w₀ w₁ s t).const_mul ((s - t : ℝ) : ℂ)⁻¹ |>.sub
      (aesm_ode_single odeDeriv0 odeDeriv1 (measurable_odeDeriv0 μ) (measurable_odeDeriv1 μ)
        w₀ w₁ t)
    have hB := (aesm_ode_pair odeDeriv0 odeDeriv1 (measurable_odeDeriv0 μ)
      (measurable_odeDeriv1 μ) w₀ w₁ s t).const_mul ((s - t : ℝ) : ℂ)⁻¹ |>.add
      (((aesm_ofReal_norm_sq n).mul (aesm_ode_single odeSol0 odeSol1 (measurable_odeSol0 μ)
        (measurable_odeSol1 μ) w₀ w₁ t)).add
        (((aesm_ofReal_log n).const_mul (μ : ℂ)).mul (aesm_ode_single odeDeriv0 odeDeriv1
          (measurable_odeDeriv0 μ) (measurable_odeDeriv1 μ) w₀ w₁ t)))
    exact aesm_fourier_sq_energy hA hB
  · have hs0 : 0 ≤ s := hs.1
    filter_upwards with ξ
    rw [Real.norm_of_nonneg (by positivity)]
    have hne : s - t ≠ 0 := sub_ne_zero.mpr hs.2
    have hslo_s0 := slope_odeSol0_le hμ ht hs0 hne ‖ξ‖ (norm_nonneg ξ)
    have hslo_s1 := slope_odeSol1_le hμ ht hs0 hne ‖ξ‖ (norm_nonneg ξ)
    have hslo_d0 := slope_odeDeriv0_le hμ ht hs0 hne ‖ξ‖ (norm_nonneg ξ)
    have hslo_d1 := slope_odeDeriv1_le hμ ht hs0 hne ‖ξ‖ (norm_nonneg ξ)
    have hterm1 : (1 + ‖ξ‖ ^ 2) *
        ‖((s - t : ℝ) : ℂ)⁻¹ *
            (((odeSol0 μ ‖ξ‖ s - odeSol0 μ ‖ξ‖ t : ℝ) : ℂ) * (w₀ : E → ℂ) ξ +
              ((odeSol1 μ ‖ξ‖ s - odeSol1 μ ‖ξ‖ t : ℝ) : ℂ) * (w₁ : E → ℂ) ξ) -
          ((odeDeriv0 μ ‖ξ‖ t : ℂ) * (w₀ : E → ℂ) ξ +
            (odeDeriv1 μ ‖ξ‖ t : ℂ) * (w₁ : E → ℂ) ξ)‖ ^ 2 ≤
        8 * (1 + ‖ξ‖ ^ 2) ^ 2 * ‖(w₀ : E → ℂ) ξ‖ ^ 2 +
          8 * (1 + ‖ξ‖ ^ 2) * ‖(w₁ : E → ℂ) ξ‖ ^ 2 := by
      have hsub := sq_add_sub_two_le ((w₀ : E → ℂ) ξ) ((w₁ : E → ℂ) ξ)
        (by linarith [sq_nonneg ‖ξ‖] : 1 ≤ 1 + ‖ξ‖ ^ 2)
        (by rw [abs_div] at hslo_s0 ⊢; exact hslo_s0.trans (norm_le_one_add_norm_sq_rpow_half n ξ))
        (by rw [abs_div] at hslo_s1 ⊢; exact hslo_s1)
        ((abs_odeDeriv0_le hμ (norm_nonneg ξ) ht).trans (norm_le_one_add_norm_sq_rpow_half n ξ))
        (abs_odeDeriv1_le hμ (norm_nonneg ξ) ht)
      convert hsub using 4; push_cast; simp [div_eq_inv_mul]; ring
    have hterm2 : ‖((s - t : ℝ) : ℂ)⁻¹ *
            (((odeDeriv0 μ ‖ξ‖ s - odeDeriv0 μ ‖ξ‖ t : ℝ) : ℂ) * (w₀ : E → ℂ) ξ +
              ((odeDeriv1 μ ‖ξ‖ s - odeDeriv1 μ ‖ξ‖ t : ℝ) : ℂ) * (w₁ : E → ℂ) ξ) +
          (((‖ξ‖ ^ 2 : ℝ) : ℂ) *
              ((odeSol0 μ ‖ξ‖ t : ℂ) * (w₀ : E → ℂ) ξ +
                (odeSol1 μ ‖ξ‖ t : ℂ) * (w₁ : E → ℂ) ξ) +
            (μ : ℂ) * ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) *
              ((odeDeriv0 μ ‖ξ‖ t : ℂ) * (w₀ : E → ℂ) ξ +
                (odeDeriv1 μ ‖ξ‖ t : ℂ) * (w₁ : E → ℂ) ξ))‖ ^ 2 ≤
        8 * (1 + μ) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ 2 * ‖(w₀ : E → ℂ) ξ‖ ^ 2 +
          8 * (1 + μ) ^ 2 * (1 + ‖ξ‖ ^ 2) * ‖(w₁ : E → ℂ) ξ‖ ^ 2 := by
      have ha := norm_inv_mul_real_sub_mul_le hslo_d0 ((w₀ : E → ℂ) ξ)
      have hb := norm_inv_mul_real_sub_mul_le hslo_d1 ((w₁ : E → ℂ) ξ)
      have hc := norm_damped_ode_term0_le hμ ξ (abs_odeSol0_le hμ (norm_nonneg ξ) ht)
        (abs_odeDeriv0_le hμ (norm_nonneg ξ) ht) ((w₀ : E → ℂ) ξ)
      have hd := norm_damped_ode_term1_le hμ ξ (mul_abs_odeSol1_le hμ (norm_nonneg ξ) ht)
        (abs_odeDeriv1_le hμ (norm_nonneg ξ) ht) ((w₁ : E → ℂ) ξ)
      have hre : ((s - t : ℝ) : ℂ)⁻¹ *
            (((odeDeriv0 μ ‖ξ‖ s - odeDeriv0 μ ‖ξ‖ t : ℝ) : ℂ) * (w₀ : E → ℂ) ξ +
              ((odeDeriv1 μ ‖ξ‖ s - odeDeriv1 μ ‖ξ‖ t : ℝ) : ℂ) * (w₁ : E → ℂ) ξ) +
          (((‖ξ‖ ^ 2 : ℝ) : ℂ) *
              ((odeSol0 μ ‖ξ‖ t : ℂ) * (w₀ : E → ℂ) ξ +
                (odeSol1 μ ‖ξ‖ t : ℂ) * (w₁ : E → ℂ) ξ) +
            (μ : ℂ) * ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) *
              ((odeDeriv0 μ ‖ξ‖ t : ℂ) * (w₀ : E → ℂ) ξ +
                (odeDeriv1 μ ‖ξ‖ t : ℂ) * (w₁ : E → ℂ) ξ)) =
          (((s - t : ℝ) : ℂ)⁻¹ * ((odeDeriv0 μ ‖ξ‖ s - odeDeriv0 μ ‖ξ‖ t : ℝ) : ℂ) *
              (w₀ : E → ℂ) ξ +
            (((‖ξ‖ ^ 2 : ℝ) : ℂ) * ((odeSol0 μ ‖ξ‖ t : ℂ) * (w₀ : E → ℂ) ξ) +
              (μ : ℂ) * ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) *
                ((odeDeriv0 μ ‖ξ‖ t : ℂ) * (w₀ : E → ℂ) ξ))) +
          (((s - t : ℝ) : ℂ)⁻¹ * ((odeDeriv1 μ ‖ξ‖ s - odeDeriv1 μ ‖ξ‖ t : ℝ) : ℂ) *
              (w₁ : E → ℂ) ξ +
            (((‖ξ‖ ^ 2 : ℝ) : ℂ) * ((odeSol1 μ ‖ξ‖ t : ℂ) * (w₁ : E → ℂ) ξ) +
              (μ : ℂ) * ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) *
                ((odeDeriv1 μ ‖ξ‖ t : ℂ) * (w₁ : E → ℂ) ξ))) := by ring
      rw [hre]
      exact sq_sum_two_pair_le _ _ _ _ hμ (by linarith [sq_nonneg ‖ξ‖])
        ((norm_add_le _ _).trans ((add_le_add ha hc).trans (le_of_eq (by ring))))
        ((norm_add_le _ _).trans ((add_le_add hb hd).trans (le_of_eq (by ring))))
    dsimp only [F, bound]
    exact mul_le_mul_of_nonneg_left
      (combine_freq_bound hμ (by linarith [sq_nonneg ‖ξ‖]) (sq_nonneg _) (sq_nonneg _)
        hterm1 hterm2)
      (by positivity)
  · filter_upwards with ξ
    have hsub : 𝓝[Set.Ici (0 : ℝ) \ {t}] t ≤ 𝓝[≠] t := nhdsWithin_mono t (fun _ hx ↦ hx.2)
    have hs0 := tendsto_ofReal_inv_sub_mul_diff (hasDerivAt_odeSol0 μ ‖ξ‖ t) hsub
    have hs1 := tendsto_ofReal_inv_sub_mul_diff (hasDerivAt_odeSol1 μ ‖ξ‖ t) hsub
    have hd0 := tendsto_ofReal_inv_sub_mul_diff (hasDerivAt_odeDeriv0 μ ‖ξ‖ t) hsub
    have hd1 := tendsto_ofReal_inv_sub_mul_diff (hasDerivAt_odeDeriv1 μ ‖ξ‖ t) hsub
    have hA_lim : Filter.Tendsto (fun s ↦
        ((s - t : ℝ) : ℂ)⁻¹ *
            (((odeSol0 μ ‖ξ‖ s - odeSol0 μ ‖ξ‖ t : ℝ) : ℂ) * (w₀ : E → ℂ) ξ +
              ((odeSol1 μ ‖ξ‖ s - odeSol1 μ ‖ξ‖ t : ℝ) : ℂ) * (w₁ : E → ℂ) ξ) -
          ((odeDeriv0 μ ‖ξ‖ t : ℂ) * (w₀ : E → ℂ) ξ +
            (odeDeriv1 μ ‖ξ‖ t : ℂ) * (w₁ : E → ℂ) ξ))
        (𝓝[Set.Ici (0 : ℝ) \ {t}] t) (𝓝 0) := by
      have h := ((hs0.mul_const ((w₀ : E → ℂ) ξ)).add (hs1.mul_const ((w₁ : E → ℂ) ξ))).sub_const
        ((odeDeriv0 μ ‖ξ‖ t : ℂ) * (w₀ : E → ℂ) ξ + (odeDeriv1 μ ‖ξ‖ t : ℂ) * (w₁ : E → ℂ) ξ)
      rw [sub_self] at h; exact h.congr fun s ↦ by ring
    have hB_lim : Filter.Tendsto (fun s ↦
        ((s - t : ℝ) : ℂ)⁻¹ *
            (((odeDeriv0 μ ‖ξ‖ s - odeDeriv0 μ ‖ξ‖ t : ℝ) : ℂ) * (w₀ : E → ℂ) ξ +
              ((odeDeriv1 μ ‖ξ‖ s - odeDeriv1 μ ‖ξ‖ t : ℝ) : ℂ) * (w₁ : E → ℂ) ξ) +
          (((‖ξ‖ ^ 2 : ℝ) : ℂ) *
              ((odeSol0 μ ‖ξ‖ t : ℂ) * (w₀ : E → ℂ) ξ +
                (odeSol1 μ ‖ξ‖ t : ℂ) * (w₁ : E → ℂ) ξ) +
            (μ : ℂ) * ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) *
              ((odeDeriv0 μ ‖ξ‖ t : ℂ) * (w₀ : E → ℂ) ξ +
                (odeDeriv1 μ ‖ξ‖ t : ℂ) * (w₁ : E → ℂ) ξ)))
        (𝓝[Set.Ici (0 : ℝ) \ {t}] t) (𝓝 0) := by
      have h := ((hd0.mul_const ((w₀ : E → ℂ) ξ)).add (hd1.mul_const ((w₁ : E → ℂ) ξ))).add_const
        (((‖ξ‖ ^ 2 : ℝ) : ℂ) *
            ((odeSol0 μ ‖ξ‖ t : ℂ) * (w₀ : E → ℂ) ξ + (odeSol1 μ ‖ξ‖ t : ℂ) * (w₁ : E → ℂ) ξ) +
          (μ : ℂ) * ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) *
            ((odeDeriv0 μ ‖ξ‖ t : ℂ) * (w₀ : E → ℂ) ξ +
              (odeDeriv1 μ ‖ξ‖ t : ℂ) * (w₁ : E → ℂ) ξ))
      rw [show ((-(μ * Real.log (1 + ‖ξ‖) * odeDeriv0 μ ‖ξ‖ t +
              ‖ξ‖ ^ 2 * odeSol0 μ ‖ξ‖ t) : ℝ) : ℂ) * (w₀ : E → ℂ) ξ +
          ((-(μ * Real.log (1 + ‖ξ‖) * odeDeriv1 μ ‖ξ‖ t +
              ‖ξ‖ ^ 2 * odeSol1 μ ‖ξ‖ t) : ℝ) : ℂ) * (w₁ : E → ℂ) ξ +
          (((‖ξ‖ ^ 2 : ℝ) : ℂ) *
              ((odeSol0 μ ‖ξ‖ t : ℂ) * (w₀ : E → ℂ) ξ + (odeSol1 μ ‖ξ‖ t : ℂ) * (w₁ : E → ℂ) ξ) +
            (μ : ℂ) * ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) *
              ((odeDeriv0 μ ‖ξ‖ t : ℂ) * (w₀ : E → ℂ) ξ +
                (odeDeriv1 μ ‖ξ‖ t : ℂ) * (w₁ : E → ℂ) ξ)) = 0 by push_cast; ring] at h
      exact h.congr fun s ↦ by ring
    refine ((((hA_lim.norm.pow 2).const_mul (1 + ‖ξ‖ ^ 2)).add
      (hB_lim.norm.pow 2)).const_mul ((2 * π) ^ (-(n : ℝ)))).trans_eq (by simp)
  · have hs0 : 0 ≤ s := hs.1
    let Q : WaveState n :=
      (s - t)⁻¹ • (fourierOrbitState hμ hs0 U₀ - fourierOrbitState hμ ht U₀) - G
    have hQ : slope (fourierOrbitFun hμ U₀) t s - G = Q := by
      rw [slope_def_module, fourierOrbitFun_eq_of_nonneg hμ hs0, fourierOrbitFun_eq_of_nonneg hμ ht]
    rw [dist_eq_norm, hQ]
    have hfst_ae : (angularFourier n (h1ToLp n (WithLp.ofLp Q).fst.toH1) : E → ℂ) =ᵐ[volume]
        fun ξ ↦ ((s - t : ℝ) : ℂ)⁻¹ *
            (((odeSol0 μ ‖ξ‖ s - odeSol0 μ ‖ξ‖ t : ℝ) : ℂ) * (w₀ : E → ℂ) ξ +
              ((odeSol1 μ ‖ξ‖ s - odeSol1 μ ‖ξ‖ t : ℝ) : ℂ) * (w₁ : E → ℂ) ξ) -
          ((odeDeriv0 μ ‖ξ‖ t : ℂ) * (w₀ : E → ℂ) ξ +
            (odeDeriv1 μ ‖ξ‖ t : ℂ) * (w₁ : E → ℂ) ξ) := by
      have h1 : h1ToLp n (WithLp.ofLp Q).fst.toH1 =
          (s - t)⁻¹ • (h1ToLp n (WithLp.ofLp (fourierOrbitState hμ hs0 U₀)).fst.toH1 -
            h1ToLp n (WithLp.ofLp (fourierOrbitState hμ ht U₀)).fst.toH1) -
            h1ToLp n (WithLp.ofLp G).fst.toH1 := by
        dsimp only [Q]
        rw [WithLp.ofLp_sub, Prod.fst_sub, toH1_sub, map_sub, WithLp.ofLp_smul, Prod.smul_fst,
          h1ToLp_real_smul, WithLp.ofLp_sub, Prod.fst_sub, toH1_sub, map_sub]
      rw [h1]
      filter_upwards [coeFn_angularFourier_sub _ _, coeFn_angularFourier_real_smul _ _,
        coeFn_angularFourier_sub _ _, coeFn_angularFourier_fst_fourierOrbitState hμ hs0 U₀,
        coeFn_angularFourier_fst_fourierOrbitState hμ ht U₀, hG_fst] with ξ ha hb hc hs_f ht_f hg_f
      rw [ha, hb, hc, hs_f, ht_f, hg_f]; push_cast; ring
    have hsnd_ae : (angularFourier n (WithLp.ofLp Q).snd : E → ℂ) =ᵐ[volume]
        fun ξ ↦ ((s - t : ℝ) : ℂ)⁻¹ *
            (((odeDeriv0 μ ‖ξ‖ s - odeDeriv0 μ ‖ξ‖ t : ℝ) : ℂ) * (w₀ : E → ℂ) ξ +
              ((odeDeriv1 μ ‖ξ‖ s - odeDeriv1 μ ‖ξ‖ t : ℝ) : ℂ) * (w₁ : E → ℂ) ξ) +
          (((‖ξ‖ ^ 2 : ℝ) : ℂ) *
              ((odeSol0 μ ‖ξ‖ t : ℂ) * (w₀ : E → ℂ) ξ +
                (odeSol1 μ ‖ξ‖ t : ℂ) * (w₁ : E → ℂ) ξ) +
            (μ : ℂ) * ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) *
              ((odeDeriv0 μ ‖ξ‖ t : ℂ) * (w₀ : E → ℂ) ξ +
                (odeDeriv1 μ ‖ξ‖ t : ℂ) * (w₁ : E → ℂ) ξ)) := by
      have h1 : (WithLp.ofLp Q).snd =
          (s - t)⁻¹ • ((WithLp.ofLp (fourierOrbitState hμ hs0 U₀)).snd -
            (WithLp.ofLp (fourierOrbitState hμ ht U₀)).snd) - (WithLp.ofLp G).snd := by
        dsimp only [Q]
        rw [WithLp.ofLp_sub, Prod.snd_sub, WithLp.ofLp_smul, Prod.smul_snd,
          WithLp.ofLp_sub, Prod.snd_sub]
      rw [h1]
      filter_upwards [coeFn_angularFourier_sub _ _, coeFn_angularFourier_real_smul _ _,
        coeFn_angularFourier_sub _ _, coeFn_angularFourier_snd_fourierOrbitState hμ hs0 U₀,
        coeFn_angularFourier_snd_fourierOrbitState hμ ht U₀, hG_snd] with ξ ha hb hc hs_s ht_s hg_s
      rw [ha, hb, hc, hs_s, ht_s, hg_s]; push_cast; ring
    exact (norm_sq_waveState_of_ae Q hfst_ae hsnd_ae).trans (integral_const_mul _ _).symm

private lemma norm_sub_damped_ode_term_sq_le {n : ℕ} {μ r₀ r₁ r₂ r₃ : ℝ} (hμ : 0 ≤ μ)
    (ξ : EuclideanSpace ℝ (Fin n)) (w₀ w₁ : ℂ)
    (hr₀ : |r₀| ≤ 1) (hr₁ : |r₁| ≤ ‖ξ‖) (hr₂ : ‖ξ‖ * |r₂| ≤ 1) (hr₃ : |r₃| ≤ 1) :
    ‖((‖ξ‖ ^ 2 : ℝ) : ℂ) * ((r₀ : ℂ) * w₀ + (r₂ : ℂ) * w₁) +
        (μ : ℂ) * ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) * ((r₁ : ℂ) * w₀ + (r₃ : ℂ) * w₁)‖ ^ 2 ≤
      2 * (1 + μ) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ 2 * ‖w₀‖ ^ 2 +
        2 * (1 + μ) ^ 2 * (1 + ‖ξ‖ ^ 2) * ‖w₁‖ ^ 2 := by
  have h0 := norm_damped_ode_term0_le hμ ξ hr₀ hr₁ w₀
  have h1 := norm_damped_ode_term1_le hμ ξ hr₂ hr₃ w₁
  have hre : ((‖ξ‖ ^ 2 : ℝ) : ℂ) * ((r₀ : ℂ) * w₀ + (r₂ : ℂ) * w₁) +
      (μ : ℂ) * ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) * ((r₁ : ℂ) * w₀ + (r₃ : ℂ) * w₁) =
      (((‖ξ‖ ^ 2 : ℝ) : ℂ) * ((r₀ : ℂ) * w₀) +
        (μ : ℂ) * ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) * ((r₁ : ℂ) * w₀)) +
      (((‖ξ‖ ^ 2 : ℝ) : ℂ) * ((r₂ : ℂ) * w₁) +
        (μ : ℂ) * ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) * ((r₃ : ℂ) * w₁)) := by ring
  have htri := hre ▸ (norm_add_le _ _).trans (add_le_add h0 h1)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hdiff : ((1 + μ) * (1 + ‖ξ‖ ^ 2) * ‖w₀‖ +
      (1 + μ) * (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖w₁‖) ^ 2 ≤
      2 * ((1 + μ) * (1 + ‖ξ‖ ^ 2) * ‖w₀‖) ^ 2 +
        2 * ((1 + μ) * (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖w₁‖) ^ 2 := by
    nlinarith [sq_nonneg ((1 + μ) * (1 + ‖ξ‖ ^ 2) * ‖w₀‖ -
      (1 + μ) * (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖w₁‖)]
  have hpow : ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 = 1 + ‖ξ‖ ^ 2 :=
    one_add_norm_sq_rpow_half_sq n ξ
  refine (hsq.trans hdiff).trans_eq ?_
  rw [mul_pow, mul_pow, mul_pow, mul_pow]
  linear_combination (2 * (1 + μ) ^ 2 * ‖w₁‖ ^ 2) * hpow

private lemma continuousOn_waveGenerator_fourierOrbitFun {n : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    {U₀ : WaveState n} (hU₀ : U₀ ∈ waveDomain n) :
    ContinuousOn
      (fun t ↦ waveGenerator n μ
        ⟨fourierOrbitFun hμ U₀ t,
          waveGenerator_domain n μ ▸ fourierOrbitFun_mem_waveDomain hμ hU₀ t⟩)
      (Set.Ici 0) := by
  intro t ht
  have ht0 : 0 ≤ t := ht
  rw [Metric.continuousWithinAt_iff]
  let E := EuclideanSpace ℝ (Fin n)
  let w₀ := angularFourier n (h1ToLp n (WithLp.ofLp U₀).fst.toH1)
  let w₁ := angularFourier n (WithLp.ofLp U₀).snd
  obtain ⟨hint_w0, hint_w1⟩ := waveDomain_integrable_weights hU₀
  let bound : E → ℝ := fun ξ ↦
    (2 * π) ^ (-(n : ℝ)) *
      (16 * (1 + μ) ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ 2 * ‖(w₀ : E → ℂ) ξ‖ ^ 2) +
        16 * (1 + μ) ^ 2 * ((1 + ‖ξ‖ ^ 2) * ‖(w₁ : E → ℂ) ξ‖ ^ 2))
  let G : ℝ → E → ℝ := fun s ξ ↦
    (2 * π) ^ (-(n : ℝ)) *
      ((1 + ‖ξ‖ ^ 2) *
          ‖((odeDeriv0 μ ‖ξ‖ s - odeDeriv0 μ ‖ξ‖ t : ℝ) : ℂ) * (w₀ : E → ℂ) ξ +
            ((odeDeriv1 μ ‖ξ‖ s - odeDeriv1 μ ‖ξ‖ t : ℝ) : ℂ) * (w₁ : E → ℂ) ξ‖ ^ 2 +
        ‖((‖ξ‖ ^ 2 : ℝ) : ℂ) *
            (((odeSol0 μ ‖ξ‖ s - odeSol0 μ ‖ξ‖ t : ℝ) : ℂ) * (w₀ : E → ℂ) ξ +
              ((odeSol1 μ ‖ξ‖ s - odeSol1 μ ‖ξ‖ t : ℝ) : ℂ) * (w₁ : E → ℂ) ξ) +
          (μ : ℂ) * ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) *
            (((odeDeriv0 μ ‖ξ‖ s - odeDeriv0 μ ‖ξ‖ t : ℝ) : ℂ) * (w₀ : E → ℂ) ξ +
              ((odeDeriv1 μ ‖ξ‖ s - odeDeriv1 μ ‖ξ‖ t : ℝ) : ℂ) * (w₁ : E → ℂ) ξ)‖ ^ 2)
  refine dist_lt_of_integral_dom (F := G) (bound := bound) (fun s ↦ ?_) (fun s hs ↦ ?_)
    (((hint_w0.const_mul _).add (hint_w1.const_mul _)).const_mul _) ?_ (fun s hs ↦ ?_)
  · have hA := aesm_ode_pair odeDeriv0 odeDeriv1 (measurable_odeDeriv0 μ) (measurable_odeDeriv1 μ)
      w₀ w₁ s t
    have hS := aesm_ode_pair odeSol0 odeSol1 (measurable_odeSol0 μ) (measurable_odeSol1 μ)
      w₀ w₁ s t
    exact aesm_fourier_sq_energy hA
      (((aesm_ofReal_norm_sq n).mul hS).add (((aesm_ofReal_log n).const_mul (μ : ℂ)).mul hA))
  · have hs0 : 0 ≤ s := hs
    filter_upwards with ξ
    rw [Real.norm_of_nonneg (by positivity)]
    have hA_sq : (1 + ‖ξ‖ ^ 2) * ‖((odeDeriv0 μ ‖ξ‖ s - odeDeriv0 μ ‖ξ‖ t : ℝ) : ℂ) *
        (w₀ : E → ℂ) ξ + ((odeDeriv1 μ ‖ξ‖ s - odeDeriv1 μ ‖ξ‖ t : ℝ) : ℂ) *
        (w₁ : E → ℂ) ξ‖ ^ 2 ≤
        8 * (1 + ‖ξ‖ ^ 2) ^ 2 * ‖(w₀ : E → ℂ) ξ‖ ^ 2 +
          8 * (1 + ‖ξ‖ ^ 2) * ‖(w₁ : E → ℂ) ξ‖ ^ 2 := by
      have hsub := sq_add_sub_two_le ((w₀ : E → ℂ) ξ) ((w₁ : E → ℂ) ξ)
        (by linarith [sq_nonneg ‖ξ‖] : 1 ≤ 1 + ‖ξ‖ ^ 2)
        ((abs_odeDeriv0_le hμ (norm_nonneg ξ) hs0).trans (norm_le_one_add_norm_sq_rpow_half n ξ))
        (abs_odeDeriv1_le hμ (norm_nonneg ξ) hs0)
        ((abs_odeDeriv0_le hμ (norm_nonneg ξ) ht0).trans (norm_le_one_add_norm_sq_rpow_half n ξ))
        (abs_odeDeriv1_le hμ (norm_nonneg ξ) ht0)
      convert hsub using 4; push_cast; ring
    have hB_sq : ‖((‖ξ‖ ^ 2 : ℝ) : ℂ) *
            (((odeSol0 μ ‖ξ‖ s - odeSol0 μ ‖ξ‖ t : ℝ) : ℂ) * (w₀ : E → ℂ) ξ +
              ((odeSol1 μ ‖ξ‖ s - odeSol1 μ ‖ξ‖ t : ℝ) : ℂ) * (w₁ : E → ℂ) ξ) +
          (μ : ℂ) * ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) *
            (((odeDeriv0 μ ‖ξ‖ s - odeDeriv0 μ ‖ξ‖ t : ℝ) : ℂ) * (w₀ : E → ℂ) ξ +
              ((odeDeriv1 μ ‖ξ‖ s - odeDeriv1 μ ‖ξ‖ t : ℝ) : ℂ) * (w₁ : E → ℂ) ξ)‖ ^ 2 ≤
        8 * (1 + μ) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ 2 * ‖(w₀ : E → ℂ) ξ‖ ^ 2 +
          8 * (1 + μ) ^ 2 * (1 + ‖ξ‖ ^ 2) * ‖(w₁ : E → ℂ) ξ‖ ^ 2 := by
      have hd0 : |(odeDeriv0 μ ‖ξ‖ s - odeDeriv0 μ ‖ξ‖ t) / 2| ≤ ‖ξ‖ := by
        rw [abs_div, abs_two]
        have := (abs_sub _ _).trans (add_le_add (abs_odeDeriv0_le hμ (norm_nonneg ξ) hs0)
          (abs_odeDeriv0_le hμ (norm_nonneg ξ) ht0))
        linarith
      have hd1 : |(odeDeriv1 μ ‖ξ‖ s - odeDeriv1 μ ‖ξ‖ t) / 2| ≤ 1 := by
        rw [abs_div, abs_two]
        have := (abs_sub _ _).trans (add_le_add (abs_odeDeriv1_le hμ (norm_nonneg ξ) hs0)
          (abs_odeDeriv1_le hμ (norm_nonneg ξ) ht0))
        linarith
      have hs0b : |(odeSol0 μ ‖ξ‖ s - odeSol0 μ ‖ξ‖ t) / 2| ≤ 1 := by
        rw [abs_div, abs_two]
        have := (abs_sub _ _).trans (add_le_add (abs_odeSol0_le hμ (norm_nonneg ξ) hs0)
          (abs_odeSol0_le hμ (norm_nonneg ξ) ht0))
        linarith
      have hs1b : ‖ξ‖ * |(odeSol1 μ ‖ξ‖ s - odeSol1 μ ‖ξ‖ t) / 2| ≤ 1 := by
        rw [abs_div, abs_two, ← mul_div_assoc]
        have h := mul_le_mul_of_nonneg_left (abs_sub (odeSol1 μ ‖ξ‖ s) (odeSol1 μ ‖ξ‖ t))
          (norm_nonneg ξ)
        rw [mul_add] at h
        linarith [mul_abs_odeSol1_le hμ (norm_nonneg ξ) hs0,
          mul_abs_odeSol1_le hμ (norm_nonneg ξ) ht0]
      have hbd := norm_sub_damped_ode_term_sq_le hμ ξ ((2 : ℂ) * (w₀ : E → ℂ) ξ)
        ((2 : ℂ) * (w₁ : E → ℂ) ξ) hs0b hd0 hs1b hd1
      rw [norm_mul, norm_mul, Complex.norm_ofNat, mul_pow, mul_pow] at hbd
      have hre : ((‖ξ‖ ^ 2 : ℝ) : ℂ) *
            (((odeSol0 μ ‖ξ‖ s - odeSol0 μ ‖ξ‖ t : ℝ) : ℂ) * (w₀ : E → ℂ) ξ +
              ((odeSol1 μ ‖ξ‖ s - odeSol1 μ ‖ξ‖ t : ℝ) : ℂ) * (w₁ : E → ℂ) ξ) +
          (μ : ℂ) * ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) *
            (((odeDeriv0 μ ‖ξ‖ s - odeDeriv0 μ ‖ξ‖ t : ℝ) : ℂ) * (w₀ : E → ℂ) ξ +
              ((odeDeriv1 μ ‖ξ‖ s - odeDeriv1 μ ‖ξ‖ t : ℝ) : ℂ) * (w₁ : E → ℂ) ξ) =
          ((‖ξ‖ ^ 2 : ℝ) : ℂ) *
              ((((odeSol0 μ ‖ξ‖ s - odeSol0 μ ‖ξ‖ t) / 2 : ℝ) : ℂ) * ((2 : ℂ) * (w₀ : E → ℂ) ξ) +
                (((odeSol1 μ ‖ξ‖ s - odeSol1 μ ‖ξ‖ t) / 2 : ℝ) : ℂ) *
                  ((2 : ℂ) * (w₁ : E → ℂ) ξ)) +
            (μ : ℂ) * ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) *
              ((((odeDeriv0 μ ‖ξ‖ s - odeDeriv0 μ ‖ξ‖ t) / 2 : ℝ) : ℂ) *
                  ((2 : ℂ) * (w₀ : E → ℂ) ξ) +
                (((odeDeriv1 μ ‖ξ‖ s - odeDeriv1 μ ‖ξ‖ t) / 2 : ℝ) : ℂ) *
                  ((2 : ℂ) * (w₁ : E → ℂ) ξ)) := by push_cast; ring
      rw [hre]; refine hbd.trans_eq ?_; norm_num; ring
    dsimp only [G, bound]
    exact mul_le_mul_of_nonneg_left
      (combine_freq_bound hμ (by linarith [sq_nonneg ‖ξ‖]) (sq_nonneg _) (sq_nonneg _)
        hA_sq hB_sq)
      (by positivity)
  · filter_upwards with ξ
    have tend_diff (f : ℝ → ℝ) (hf : Continuous f) :
        Filter.Tendsto (fun s ↦ ((f s - f t : ℝ) : ℂ)) (𝓝[Set.Ici (0 : ℝ)] t) (𝓝 0) := by
      have hc := (hf.continuousAt (x := t)).tendsto.sub_const (f t)
      rw [sub_self] at hc
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (hc.mono_left nhdsWithin_le_nhds)).trans_eq (by simp)
    have hA_lim : Filter.Tendsto (fun s ↦
        ((odeDeriv0 μ ‖ξ‖ s - odeDeriv0 μ ‖ξ‖ t : ℝ) : ℂ) * (w₀ : E → ℂ) ξ +
          ((odeDeriv1 μ ‖ξ‖ s - odeDeriv1 μ ‖ξ‖ t : ℝ) : ℂ) * (w₁ : E → ℂ) ξ)
        (𝓝[Set.Ici (0 : ℝ)] t) (𝓝 0) := by
      simpa using ((tend_diff _ (continuous_odeDeriv0 μ ‖ξ‖)).mul_const _).add
        ((tend_diff _ (continuous_odeDeriv1 μ ‖ξ‖)).mul_const _)
    have hS_lim : Filter.Tendsto (fun s ↦
        ((odeSol0 μ ‖ξ‖ s - odeSol0 μ ‖ξ‖ t : ℝ) : ℂ) * (w₀ : E → ℂ) ξ +
          ((odeSol1 μ ‖ξ‖ s - odeSol1 μ ‖ξ‖ t : ℝ) : ℂ) * (w₁ : E → ℂ) ξ)
        (𝓝[Set.Ici (0 : ℝ)] t) (𝓝 0) := by
      simpa using ((tend_diff _ (continuous_odeSol0 μ ‖ξ‖)).mul_const _).add
        ((tend_diff _ (continuous_odeSol1 μ ‖ξ‖)).mul_const _)
    have hB_lim : Filter.Tendsto (fun s ↦
        ((‖ξ‖ ^ 2 : ℝ) : ℂ) *
            (((odeSol0 μ ‖ξ‖ s - odeSol0 μ ‖ξ‖ t : ℝ) : ℂ) * (w₀ : E → ℂ) ξ +
              ((odeSol1 μ ‖ξ‖ s - odeSol1 μ ‖ξ‖ t : ℝ) : ℂ) * (w₁ : E → ℂ) ξ) +
          (μ : ℂ) * ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) *
            (((odeDeriv0 μ ‖ξ‖ s - odeDeriv0 μ ‖ξ‖ t : ℝ) : ℂ) * (w₀ : E → ℂ) ξ +
              ((odeDeriv1 μ ‖ξ‖ s - odeDeriv1 μ ‖ξ‖ t : ℝ) : ℂ) * (w₁ : E → ℂ) ξ))
        (𝓝[Set.Ici (0 : ℝ)] t) (𝓝 0) := by
      simpa using (hS_lim.const_mul _).add (hA_lim.const_mul _)
    refine ((((hA_lim.norm.pow 2).const_mul (1 + ‖ξ‖ ^ 2)).add
      (hB_lim.norm.pow 2)).const_mul ((2 * π) ^ (-(n : ℝ)))).trans_eq (by simp)
  · obtain ⟨hs_fst, hs_snd⟩ := coeFn_angularFourier_waveGenerator_fourierOrbitFun hμ hU₀ hs
    obtain ⟨ht_fst, ht_snd⟩ := coeFn_angularFourier_waveGenerator_fourierOrbitFun hμ hU₀ ht0
    let Gs : WaveState n := waveGenerator n μ
      ⟨fourierOrbitFun hμ U₀ s, waveGenerator_domain n μ ▸ fourierOrbitFun_mem_waveDomain hμ hU₀ s⟩
    let Gt : WaveState n := waveGenerator n μ
      ⟨fourierOrbitFun hμ U₀ t, waveGenerator_domain n μ ▸ fourierOrbitFun_mem_waveDomain hμ hU₀ t⟩
    change dist Gs Gt ^ 2 = _
    rw [dist_eq_norm]
    have hfst_ae : (angularFourier n (h1ToLp n (WithLp.ofLp (Gs - Gt)).fst.toH1) : E → ℂ) =ᵐ[volume]
        fun ξ ↦ ((odeDeriv0 μ ‖ξ‖ s - odeDeriv0 μ ‖ξ‖ t : ℝ) : ℂ) * (w₀ : E → ℂ) ξ +
          ((odeDeriv1 μ ‖ξ‖ s - odeDeriv1 μ ‖ξ‖ t : ℝ) : ℂ) * (w₁ : E → ℂ) ξ := by
      rw [WithLp.ofLp_sub, Prod.fst_sub, toH1_sub, map_sub]
      filter_upwards [coeFn_angularFourier_sub _ _, hs_fst, ht_fst] with ξ hsub hs' ht'
      rw [hsub, hs', ht']; push_cast; ring
    have hsnd_ae : (angularFourier n (WithLp.ofLp (Gs - Gt)).snd : E → ℂ) =ᵐ[volume]
        fun ξ ↦ -(((‖ξ‖ ^ 2 : ℝ) : ℂ) *
            (((odeSol0 μ ‖ξ‖ s - odeSol0 μ ‖ξ‖ t : ℝ) : ℂ) * (w₀ : E → ℂ) ξ +
              ((odeSol1 μ ‖ξ‖ s - odeSol1 μ ‖ξ‖ t : ℝ) : ℂ) * (w₁ : E → ℂ) ξ) +
          (μ : ℂ) * ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) *
            (((odeDeriv0 μ ‖ξ‖ s - odeDeriv0 μ ‖ξ‖ t : ℝ) : ℂ) * (w₀ : E → ℂ) ξ +
              ((odeDeriv1 μ ‖ξ‖ s - odeDeriv1 μ ‖ξ‖ t : ℝ) : ℂ) * (w₁ : E → ℂ) ξ)) := by
      rw [WithLp.ofLp_sub, Prod.snd_sub]
      filter_upwards [coeFn_angularFourier_sub _ _, hs_snd, ht_snd] with ξ hsub hs' ht'
      rw [hsub, hs', ht']; push_cast; ring
    refine (norm_sq_waveState_of_ae (Gs - Gt) hfst_ae hsnd_ae).trans ?_
    rw [integral_const_mul]; congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [G]
    rw [norm_neg]

private lemma fourierOrbitCLM_eq_realOperator {n : ℕ} {μ t : ℝ} (hμ : 0 ≤ μ) (ht : 0 ≤ t) :
    fourierOrbitCLM hμ ht = (waveSemigroup n μ).realOperator t := by
  refine ContinuousLinearMap.ext fun U₀ ↦ ?_
  have hd : Dense (waveDomain n : Set (WaveState n)) := by
    simpa [waveBaseOp_domain] using dense_waveBaseOp_domain n
  refine Continuous.ext_on hd (fourierOrbitCLM hμ ht).continuous
    ((waveSemigroup n μ).realOperator t).continuous ?_ |> fun h ↦ congrFun h U₀
  intro V₀ hV₀
  change fourierOrbitState hμ ht V₀ = (waveSemigroup n μ).realOperator t V₀
  rw [← fourierOrbitFun_eq_of_nonneg hμ ht V₀]
  have hclass : TauCeti.Semigroups.IsClassicalSolution (waveGenerator n μ) V₀
      (fourierOrbitFun hμ V₀) := by
    rw [TauCeti.Semigroups.isClassicalSolution_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [fourierOrbitFun_eq_of_nonneg hμ le_rfl, fourierOrbitState_zero]
    · exact fun r ↦ waveGenerator n μ ⟨fourierOrbitFun hμ V₀ r,
        waveGenerator_domain n μ ▸ fourierOrbitFun_mem_waveDomain hμ hV₀ r⟩
    · exact continuousOn_waveGenerator_fourierOrbitFun hμ hV₀
    · intro r hr
      obtain ⟨hur, hderiv⟩ := hasDerivWithinAt_fourierOrbitFun hμ hV₀ hr
      exact ⟨hur, hderiv, rfl⟩
  rw [← waveSemigroup_generator_eq hμ] at hclass
  exact hclass.eq_realOperator ht

/-- Explicit Fourier-space representation of `waveSol` for `μ ≥ 0` and `t ≥ 0`:
`û(t, ξ) = odeSol0 μ ‖ξ‖ t * û₀(ξ) + odeSol1 μ ‖ξ‖ t * û₁(ξ)` a.e. -/
theorem angularFourier_h1ToLp_waveSol {n : ℕ} {μ t : ℝ} (hμ : 0 ≤ μ) (ht : 0 ≤ t)
    (u₀ : H^{1}(EuclideanSpace ℝ (Fin n)))
    (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (angularFourier n (h1ToLp n (waveSol n μ u₀ u₁ t)) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (odeSol0 μ ‖ξ‖ t : ℂ) *
          (angularFourier n (h1ToLp n u₀) : EuclideanSpace ℝ (Fin n) → ℂ) ξ +
        (odeSol1 μ ‖ξ‖ t : ℂ) *
          (angularFourier n u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ξ := by
  let U₀ : WaveState n := WithLp.toLp 2 (⟨u₀⟩, u₁)
  have hclm := congrArg (fun T : WaveState n →L[ℝ] WaveState n ↦ T U₀)
    (fourierOrbitCLM_eq_realOperator hμ ht)
  change fourierOrbitState hμ ht U₀ = (waveSemigroup n μ).realOperator t U₀ at hclm
  have hfst : (WithLp.ofLp (fourierOrbitState hμ ht U₀)).fst.toH1 = waveSol n μ u₀ u₁ t := by
    rw [waveSol_def, ← hclm]
  rw [← hfst]
  exact coeFn_angularFourier_fst_fourierOrbitState hμ ht U₀

/-- Explicit Fourier-space representation of the velocity `waveSolVel` for `μ ≥ 0` and `t ≥ 0`:
`û_t(t, ξ) = odeDeriv0 μ ‖ξ‖ t * û₀(ξ) + odeDeriv1 μ ‖ξ‖ t * û₁(ξ)` a.e. -/
theorem angularFourier_waveSolVel {n : ℕ} {μ t : ℝ} (hμ : 0 ≤ μ) (ht : 0 ≤ t)
    (u₀ : H^{1}(EuclideanSpace ℝ (Fin n)))
    (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (angularFourier n (waveSolVel n μ u₀ u₁ t) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (odeDeriv0 μ ‖ξ‖ t : ℂ) *
          (angularFourier n (h1ToLp n u₀) : EuclideanSpace ℝ (Fin n) → ℂ) ξ +
        (odeDeriv1 μ ‖ξ‖ t : ℂ) *
          (angularFourier n u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ξ := by
  let U₀ : WaveState n := WithLp.toLp 2 (⟨u₀⟩, u₁)
  have hclm := congrArg (fun T : WaveState n →L[ℝ] WaveState n ↦ T U₀)
    (fourierOrbitCLM_eq_realOperator hμ ht)
  change fourierOrbitState hμ ht U₀ = (waveSemigroup n μ).realOperator t U₀ at hclm
  have hsnd : (WithLp.ofLp (fourierOrbitState hμ ht U₀)).snd = waveSolVel n μ u₀ u₁ t := by
    rw [waveSolVel_def, ← hclm]
  rw [← hsnd]
  exact coeFn_angularFourier_snd_fourierOrbitState hμ ht U₀

end Papers.arxiv_2209_10154
