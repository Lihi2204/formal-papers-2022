module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Pathan, M. I. Qureshi, Javid Majid,
   "Analytical expressions for the exact curved surface area of a hemiellipsoid via
   Mellin-Barnes type contour integration", arXiv:2210.02858 (v1),
   https://arxiv.org/abs/2210.02858. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Papers.arxiv_2210_02858.Defs

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Parameter Integrals and Recurrence Identities for Case II (`arXiv:2210.02858v1`, Section 3)

This module defines the parameter integrals $I_m(\delta)$ and $J_m(\delta)$ and the finite
polynomials $P_m(\delta)$ used in the proof of **Theorem 6, Case II**, and
establishes their differential-recurrence identity
$$2(m + 1) I_m(\delta) = \frac{\pi}{\sqrt{\delta}} P_m(\delta) - 2(-1)^m(m + 1) J_m(\delta)$$
for all $m \in \mathbb{N}$ and $\delta > 1$.

## Source correspondence

Corresponds to `ellipsoid.tex` (`arXiv:2210.02858v1`, Section 3,
Eqs. `\eqref{t12.16}`–`\eqref{t12.18}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_02858

open Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology Real

/-! ### 1. Parameter Integrals and Polynomial Recurrences for Case II -/

section CaseTwoHelpers

/-- Parameter integral
$I_m(\delta) = \int_0^1 s^{-1/2}(1 - s)^m (1 + \delta s)^{-(m + 2)}\,ds$. -/
def intI (m : ℕ) (δ : ℝ) : ℝ :=
  ∫ s in Set.Ioo (0 : ℝ) 1,
    s ^ (-(1 / 2 : ℝ)) * (1 - s) ^ m * (1 + δ * s) ^ (-((m : ℝ) + 2))

/-- Definitional unfolding of `intI`. -/
theorem intI_def (m : ℕ) (δ : ℝ) :
    intI m δ = ∫ s in Set.Ioo (0 : ℝ) 1,
      s ^ (-(1 / 2 : ℝ)) * (1 - s) ^ m * (1 + δ * s) ^ (-((m : ℝ) + 2)) := rfl

/-- Complementary parameter integral
$J_m(\delta) = \int_0^1 s^m(1 - s)^{1/2}(\delta + 1 - s)^{-(m + 2)}\,ds$. -/
def intJ (m : ℕ) (δ : ℝ) : ℝ :=
  ∫ s in Set.Ioo (0 : ℝ) 1,
    s ^ m * (1 - s) ^ (1 / 2 : ℝ) * (δ + 1 - s) ^ (-((m : ℝ) + 2))

/-- Definitional unfolding of `intJ`. -/
theorem intJ_def (m : ℕ) (δ : ℝ) :
    intJ m δ = ∫ s in Set.Ioo (0 : ℝ) 1,
      s ^ m * (1 - s) ^ (1 / 2 : ℝ) * (δ + 1 - s) ^ (-((m : ℝ) + 2)) := rfl

/-- Coefficient $\frac{(3/2)_{m-k}(1/2)_k}{(m-k)!\,k!}$ in the polynomial $P_m(\delta)$. -/
def polyCoeff (m k : ℕ) : ℝ :=
  (ascPochhammer ℝ (m - k)).eval (3 / 2 : ℝ) * (ascPochhammer ℝ k).eval (1 / 2 : ℝ) /
    (((m - k)! : ℝ) * (k ! : ℝ))

/-- Definitional unfolding of `polyCoeff`. -/
theorem polyCoeff_def (m k : ℕ) :
    polyCoeff m k =
      (ascPochhammer ℝ (m - k)).eval (3 / 2 : ℝ) * (ascPochhammer ℝ k).eval (1 / 2 : ℝ) /
        (((m - k)! : ℝ) * (k ! : ℝ)) := rfl

/-- Finite polynomial
$P_m(\delta) = \sum_{k=0}^m \frac{(3/2)_{m-k}(1/2)_k}{(m-k)!\,k!} (-\delta^{-1})^k$. -/
def polyP (m : ℕ) (δ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), polyCoeff m k * (-δ⁻¹) ^ k

/-- Definitional unfolding of `polyP`. -/
theorem polyP_def (m : ℕ) (δ : ℝ) :
    polyP m δ = ∑ k ∈ Finset.range (m + 1), polyCoeff m k * (-δ⁻¹) ^ k := rfl

private lemma ascPochhammer_nonneg_of_nonneg {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    0 ≤ (ascPochhammer ℝ n).eval r := by
  induction n with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval]; positivity

private lemma integrableOn_rpow_neg_half :
    IntegrableOn (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) (Set.Ioo (0 : ℝ) 1) := by
  have hbeta := Real.betaIntegral_eq_gamma_div (a := (1 / 2 : ℝ)) (b := 1)
    (by norm_num) (by norm_num)
  have hcongr : ∫ s in Set.Ioo (0 : ℝ) 1, s ^ ((1 / 2 : ℝ) - 1) * (1 - s) ^ ((1 : ℝ) - 1) =
      ∫ s in Set.Ioo (0 : ℝ) 1, s ^ (-(1 / 2 : ℝ)) := by
    refine MeasureTheory.setIntegral_congr_fun
      (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1)) fun s _ ↦ ?_
    rw [sub_self, Real.rpow_zero, mul_one, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring]
  rw [hcongr] at hbeta
  refine MeasureTheory.Integrable.of_integral_ne_zero ?_
  rw [hbeta]
  have h1 : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have h2 : 0 < Real.Gamma 1 := Real.Gamma_pos_of_pos (by norm_num)
  have h3 : 0 < Real.Gamma (1 / 2 + 1) := Real.Gamma_pos_of_pos (by norm_num)
  exact (div_pos (mul_pos h1 h2) h3).ne'

/-- Integrability of the integrand of `intI m δ` on `(0, 1)` for `0 < δ`. -/
theorem integrableOn_intI_integrand (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun s : ℝ ↦
      s ^ (-(1 / 2 : ℝ)) * (1 - s) ^ m * (1 + δ * s) ^ (-((m : ℝ) + 2)))
      (Set.Ioo (0 : ℝ) 1) := by
  refine integrableOn_rpow_neg_half.mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    fun_prop
  · filter_upwards [ae_restrict_mem
      (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1))] with s hs
    rcases Set.mem_Ioo.mp hs with ⟨hs0, hs1⟩
    have h1s : 0 ≤ 1 - s := by linarith
    have hden : 1 ≤ 1 + δ * s := by nlinarith
    have hden_pos : 0 < 1 + δ * s := by linarith
    have hnonneg : 0 ≤ s ^ (-(1 / 2 : ℝ)) * (1 - s) ^ m * (1 + δ * s) ^ (-((m : ℝ) + 2)) := by
      positivity
    rw [Real.norm_of_nonneg hnonneg]
    have hp1 : (1 - s) ^ m ≤ 1 := pow_le_one₀ h1s (by linarith)
    have hp2 : (1 + δ * s) ^ (-((m : ℝ) + 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hden (by linarith)
    calc s ^ (-(1 / 2 : ℝ)) * (1 - s) ^ m * (1 + δ * s) ^ (-((m : ℝ) + 2))
        ≤ s ^ (-(1 / 2 : ℝ)) * 1 * 1 := by gcongr
      _ = s ^ (-(1 / 2 : ℝ)) := by ring

private lemma integrableOn_intJ_integrand (m : ℕ) {δ : ℝ} (hδ : 1 < δ) :
    IntegrableOn (fun s : ℝ ↦
      s ^ m * (1 - s) ^ (1 / 2 : ℝ) * (δ + 1 - s) ^ (-((m : ℝ) + 2)))
      (Set.Ioo (0 : ℝ) 1) := by
  refine (ContinuousOn.mul (ContinuousOn.mul (by fun_prop) (by fun_prop))
    ?_).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  refine ContinuousOn.rpow_const (by fun_prop) fun s hs ↦ Or.inl ?_
  linarith [hs.1, hs.2]

private lemma intI_zero {δ : ℝ} (hδ : 0 < δ) :
    intI 0 δ = 1 / (1 + δ) + Real.arctan (Real.sqrt δ) / Real.sqrt δ := by
  dsimp [intI]
  let g : ℝ → ℝ := fun u ↦ u ^ 2
  have hg_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt g (2 * u) (Set.Ioo (0 : ℝ) 1) u := by
    intro u _
    convert ((hasDerivAt_id' u).pow 2).hasDerivWithinAt using 1
    ring
  have hg_inj : InjOn g (Set.Ioo (0 : ℝ) 1) := by
    intro u hu v hv huv
    have h := congr_arg Real.sqrt huv
    dsimp [g] at h
    rwa [Real.sqrt_sq (Set.mem_Ioo.mp hu).1.le, Real.sqrt_sq (Set.mem_Ioo.mp hv).1.le] at h
  have hg_img : g '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext s
    simp only [Set.mem_image, Set.mem_Ioo, g]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      exact ⟨sq_pos_of_pos hu0, by nlinarith⟩
    · rintro ⟨hs0, hs1⟩
      refine ⟨Real.sqrt s, ⟨Real.sqrt_pos.mpr hs0, ?_⟩, Real.sq_sqrt hs0.le⟩
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hg_deriv hg_inj
    (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ)) * (1 - s) ^ 0 * (1 + δ * s) ^ (-((0 : ℕ) + (2 : ℝ))))
  rw [hg_img] at hchg
  rw [hchg]
  have hcongr : ∫ u in Set.Ioo (0 : ℝ) 1,
      (|2 * u| • (g u ^ (-(1 / 2 : ℝ)) * (1 - g u) ^ 0 *
        (1 + δ * g u) ^ (-((0 : ℕ) + (2 : ℝ)))) : ℝ) =
      ∫ u in Set.Ioo (0 : ℝ) 1, 2 / (1 + δ * u ^ 2) ^ 2 := by
    refine MeasureTheory.setIntegral_congr_fun (E := ℝ)
      (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1)) fun u hu ↦ ?_
    rcases Set.mem_Ioo.mp hu with ⟨hu0, _⟩
    have hden : 0 < 1 + δ * u ^ 2 := by positivity
    have habs : |2 * u| = 2 * u := abs_of_pos (by positivity)
    have hgu : (g u) ^ (-(1 / 2 : ℝ)) = u⁻¹ := by
      dsimp [g]
      rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu0.le,
        show (2 : ℕ) * (-(1 / 2 : ℝ)) = -(1 : ℝ) by norm_num, Real.rpow_neg_one]
    have hpow : (1 + δ * g u) ^ (-((0 : ℕ) + (2 : ℝ))) = ((1 + δ * u ^ 2) ^ 2)⁻¹ := by
      dsimp [g]
      rw [show -((0 : ℕ) + (2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hden.le, Real.rpow_natCast]
    simp only [smul_eq_mul, habs, hgu, hpow, pow_zero, mul_one]
    field_simp [hu0.ne', hden.ne']
  rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  let F : ℝ → ℝ := fun u ↦ u / (1 + δ * u ^ 2) + Real.arctan (Real.sqrt δ * u) / Real.sqrt δ
  have hF_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (2 / (1 + δ * u ^ 2) ^ 2) u := by
    intro u _
    have hden : 1 + δ * u ^ 2 ≠ 0 := by positivity
    have hsqδ : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
    have hd1 : HasDerivAt (fun x : ℝ ↦ x / (1 + δ * x ^ 2))
        ((1 * (1 + δ * u ^ 2) - u * (0 + δ * (2 * u))) / (1 + δ * u ^ 2) ^ 2) u := by
      refine (hasDerivAt_id u).div ?_ hden
      simpa using ((hasDerivAt_id u).pow 2).const_mul δ |>.const_add 1
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.arctan (Real.sqrt δ * x) / Real.sqrt δ)
        ((1 / (1 + (Real.sqrt δ * u) ^ 2) * (Real.sqrt δ * 1)) / Real.sqrt δ) u := by
      refine ((Real.hasDerivAt_arctan (Real.sqrt δ * u)).comp u
        ((hasDerivAt_id u).const_mul (Real.sqrt δ))).div_const (Real.sqrt δ)
    convert hd1.add hd2 using 1
    have hsq : (Real.sqrt δ * u) ^ 2 = δ * u ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hδ.le]
    rw [hsq]
    field_simp [hden, hsqδ]
    ring
  have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    ((Continuous.div continuous_const (by fun_prop) fun u ↦ by positivity).intervalIntegrable 0 1)
  rw [hint_eq]
  dsimp [F]
  simp only [one_pow, mul_one, mul_zero, add_zero, zero_div, Real.arctan_zero, sub_zero]

private lemma intJ_zero {δ : ℝ} (hδ : 0 < δ) :
    intJ 0 δ = -(1 / (1 + δ)) + Real.arctan ((Real.sqrt δ)⁻¹) / Real.sqrt δ := by
  dsimp [intJ]
  let g : ℝ → ℝ := fun v ↦ 1 - v ^ 2
  have hg_deriv : ∀ v ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt g (-2 * v) (Set.Ioo (0 : ℝ) 1) v := by
    intro v _
    convert (((hasDerivAt_id' v).pow 2).const_sub 1).hasDerivWithinAt using 1
    ring
  have hg_inj : InjOn g (Set.Ioo (0 : ℝ) 1) := by
    intro u hu v hv huv
    dsimp [g] at huv
    have hsq : u ^ 2 = v ^ 2 := by linarith
    have h := congr_arg Real.sqrt hsq
    rwa [Real.sqrt_sq (Set.mem_Ioo.mp hu).1.le, Real.sqrt_sq (Set.mem_Ioo.mp hv).1.le] at h
  have hg_img : g '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext s
    simp only [Set.mem_image, Set.mem_Ioo, g]
    constructor
    · rintro ⟨v, ⟨hv0, hv1⟩, rfl⟩
      exact ⟨by nlinarith, by nlinarith [sq_pos_of_pos hv0]⟩
    · rintro ⟨hs0, hs1⟩
      refine ⟨Real.sqrt (1 - s), ⟨Real.sqrt_pos.mpr (by linarith), ?_⟩, ?_⟩
      · rw [Real.sqrt_lt' (by norm_num)]; linarith
      · rw [Real.sq_sqrt (by linarith)]; ring
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hg_deriv hg_inj
    (fun s : ℝ ↦ s ^ 0 * (1 - s) ^ (1 / 2 : ℝ) * (δ + 1 - s) ^ (-((0 : ℕ) + (2 : ℝ))))
  rw [hg_img] at hchg
  rw [hchg]
  have hcongr : ∫ v in Set.Ioo (0 : ℝ) 1,
      (|-2 * v| • (g v ^ 0 * (1 - g v) ^ (1 / 2 : ℝ) *
        (δ + 1 - g v) ^ (-((0 : ℕ) + (2 : ℝ)))) : ℝ) =
      ∫ v in Set.Ioo (0 : ℝ) 1, 2 * v ^ 2 / (δ + v ^ 2) ^ 2 := by
    refine MeasureTheory.setIntegral_congr_fun (E := ℝ)
      (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1)) fun v hv ↦ ?_
    rcases Set.mem_Ioo.mp hv with ⟨hv0, _⟩
    have hden : 0 < δ + v ^ 2 := by positivity
    have habs : |-2 * v| = 2 * v := by
      rw [abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0), abs_of_pos hv0]
      ring
    have h1g : (1 - g v) ^ (1 / 2 : ℝ) = v := by
      have hsub : 1 - g v = v ^ 2 := by dsimp [g]; ring
      rw [hsub, ← Real.rpow_natCast v 2, ← Real.rpow_mul hv0.le,
        show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
    have hden_eq : δ + 1 - g v = δ + v ^ 2 := by dsimp [g]; ring
    have hpow : (δ + 1 - g v) ^ (-((0 : ℕ) + (2 : ℝ))) = ((δ + v ^ 2) ^ 2)⁻¹ := by
      rw [hden_eq, show -((0 : ℕ) + (2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hden.le, Real.rpow_natCast]
    simp only [smul_eq_mul, habs, pow_zero, one_mul, h1g, hpow]
    field_simp [hden.ne']
  rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  let F : ℝ → ℝ := fun v ↦ -(v / (δ + v ^ 2)) + Real.arctan (v / Real.sqrt δ) / Real.sqrt δ
  have hF_deriv : ∀ v ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (2 * v ^ 2 / (δ + v ^ 2) ^ 2) v := by
    intro v _
    have hden : δ + v ^ 2 ≠ 0 := by positivity
    have hsqδ : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
    have hd1 : HasDerivAt (fun x : ℝ ↦ -(x / (δ + x ^ 2)))
        (-((1 * (δ + v ^ 2) - v * (0 + 2 * v)) / (δ + v ^ 2) ^ 2)) v := by
      refine ((hasDerivAt_id v).div ?_ hden).neg
      simpa using ((hasDerivAt_id v).pow 2).const_add δ
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.arctan (x / Real.sqrt δ) / Real.sqrt δ)
        ((1 / (1 + (v / Real.sqrt δ) ^ 2) * (1 / Real.sqrt δ)) / Real.sqrt δ) v := by
      refine ((Real.hasDerivAt_arctan (v / Real.sqrt δ)).comp v
        ((hasDerivAt_id v).div_const (Real.sqrt δ))).div_const (Real.sqrt δ)
    convert hd1.add hd2 using 1
    have hsq : (v / Real.sqrt δ) ^ 2 = v ^ 2 / δ := by
      rw [div_pow, Real.sq_sqrt hδ.le]
    rw [hsq]
    field_simp [hden, hsqδ, hδ.ne']
    rw [Real.sq_sqrt hδ.le]
    ring
  have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    ((Continuous.div (by fun_prop) (by fun_prop) fun v ↦ by positivity).intervalIntegrable 0 1)
  rw [hint_eq]
  dsimp [F]
  simp [one_div, add_comm]

private lemma hasDerivAt_intI (m : ℕ) {δ : ℝ} (hδ : 1 < δ) :
    HasDerivAt (intI m)
      (-((m : ℝ) + 2) * ∫ s in Set.Ioo (0 : ℝ) 1,
        s ^ (1 / 2 : ℝ) * (1 - s) ^ m * (1 + δ * s) ^ (-((m : ℝ) + 3))) δ := by
  let F : ℝ → ℝ → ℝ := fun x s ↦
    s ^ (-(1 / 2 : ℝ)) * (1 - s) ^ m * (1 + x * s) ^ (-((m : ℝ) + 2))
  let F' : ℝ → ℝ → ℝ := fun x s ↦
    -((m : ℝ) + 2) * (s ^ (1 / 2 : ℝ) * (1 - s) ^ m * (1 + x * s) ^ (-((m : ℝ) + 3)))
  let bound : ℝ → ℝ := fun s ↦ ((m : ℝ) + 2) * s ^ (-(1 / 2 : ℝ))
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (F := F) (F' := F') (bound := bound)
    (Ioi_mem_nhds hδ)
    (Eventually.of_forall fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop))
    (integrableOn_intI_integrand m (by linarith))
    (Measurable.aestronglyMeasurable (by fun_prop))
    ?_
    (MeasureTheory.Integrable.const_mul integrableOn_rpow_neg_half ((m : ℝ) + 2))
    ?_
  · have hconst : ∫ s in Set.Ioo (0 : ℝ) 1, F' δ s =
        -((m : ℝ) + 2) * ∫ s in Set.Ioo (0 : ℝ) 1,
          s ^ (1 / 2 : ℝ) * (1 - s) ^ m * (1 + δ * s) ^ (-((m : ℝ) + 3)) :=
      MeasureTheory.integral_const_mul (-((m : ℝ) + 2)) _
    rw [hconst] at hmain
    exact hmain.2
  · filter_upwards [ae_restrict_mem
      (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1))] with s hs x hx
    rcases Set.mem_Ioo.mp hs with ⟨hs0, hs1⟩
    have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
    have hden : 1 ≤ 1 + x * s := by nlinarith
    have hden_pos : 0 < 1 + x * s := by linarith
    have h1s : 0 ≤ 1 - s := by linarith
    dsimp [F', bound]
    rw [abs_mul, abs_of_neg (by linarith : -((m : ℝ) + 2) < 0), neg_neg]
    have hnonneg : 0 ≤ s ^ (1 / 2 : ℝ) * (1 - s) ^ m * (1 + x * s) ^ (-((m : ℝ) + 3)) := by
      positivity
    rw [abs_of_nonneg hnonneg]
    have hs_le : s ^ (1 / 2 : ℝ) ≤ s ^ (-(1 / 2 : ℝ)) := by
      calc s ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hs0.le hs1.le (by norm_num)
        _ ≤ s ^ (-(1 / 2 : ℝ)) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs0 hs1.le (by norm_num)
    have hp1 : (1 - s) ^ m ≤ 1 := pow_le_one₀ h1s (by linarith)
    have hp2 : (1 + x * s) ^ (-((m : ℝ) + 3)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hden (by linarith)
    have hprod : s ^ (1 / 2 : ℝ) * (1 - s) ^ m * (1 + x * s) ^ (-((m : ℝ) + 3)) ≤
        s ^ (-(1 / 2 : ℝ)) := by
      calc s ^ (1 / 2 : ℝ) * (1 - s) ^ m * (1 + x * s) ^ (-((m : ℝ) + 3))
          ≤ s ^ (-(1 / 2 : ℝ)) * 1 * 1 := by gcongr
        _ = s ^ (-(1 / 2 : ℝ)) := by ring
    nlinarith
  · filter_upwards [ae_restrict_mem
      (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1))] with s hs x hx
    rcases Set.mem_Ioo.mp hs with ⟨hs0, _⟩
    have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
    have hden_pos : 0 < 1 + x * s := by positivity
    have hd_base : HasDerivAt (fun y : ℝ ↦ 1 + y * s) s x := by
      simpa using ((hasDerivAt_id' x).mul_const s).const_add 1
    have hd_rpow : HasDerivAt (fun y : ℝ ↦ (1 + y * s) ^ (-((m : ℝ) + 2)))
        (s * (-((m : ℝ) + 2)) * (1 + x * s) ^ (-((m : ℝ) + 2) - 1)) x :=
      hd_base.rpow_const (Or.inl hden_pos.ne')
    dsimp [F, F']
    convert hd_rpow.const_mul (s ^ (-(1 / 2 : ℝ)) * (1 - s) ^ m) using 1
    have hs_split : s ^ (-(1 / 2 : ℝ)) * s = s ^ (1 / 2 : ℝ) := by
      calc s ^ (-(1 / 2 : ℝ)) * s
          = s ^ (-(1 / 2 : ℝ)) * s ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = s ^ (-(1 / 2 : ℝ) + 1) := (Real.rpow_add hs0 _ _).symm
        _ = s ^ (1 / 2 : ℝ) := by norm_num
    have hexp : -((m : ℝ) + 2) - 1 = -((m : ℝ) + 3) := by ring
    rw [hexp]
    calc -((m : ℝ) + 2) * (s ^ (1 / 2 : ℝ) * (1 - s) ^ m *
            (1 + x * s) ^ (-((m : ℝ) + 3)))
        = -((m : ℝ) + 2) * ((s ^ (-(1 / 2 : ℝ)) * s) *
            (1 - s) ^ m * (1 + x * s) ^ (-((m : ℝ) + 3))) := by rw [hs_split]
      _ = s ^ (-(1 / 2 : ℝ)) * (1 - s) ^ m *
            (s * (-((m : ℝ) + 2)) * (1 + x * s) ^ (-((m : ℝ) + 3))) := by ring

private lemma hasDerivAt_intJ (m : ℕ) {δ : ℝ} (hδ : 1 < δ) :
    HasDerivAt (intJ m)
      (-((m : ℝ) + 2) * ∫ s in Set.Ioo (0 : ℝ) 1,
        s ^ m * (1 - s) ^ (1 / 2 : ℝ) * (δ + 1 - s) ^ (-((m : ℝ) + 3))) δ := by
  let F : ℝ → ℝ → ℝ := fun x s ↦
    s ^ m * (1 - s) ^ (1 / 2 : ℝ) * (x + 1 - s) ^ (-((m : ℝ) + 2))
  let F' : ℝ → ℝ → ℝ := fun x s ↦
    -((m : ℝ) + 2) * (s ^ m * (1 - s) ^ (1 / 2 : ℝ) * (x + 1 - s) ^ (-((m : ℝ) + 3)))
  let bound : ℝ → ℝ := fun _ ↦ (m : ℝ) + 2
  have hbound_int : Integrable bound (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    convert h1.const_mul ((m : ℝ) + 2) using 1
    ext _; dsimp [bound]; ring
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (F := F) (F' := F') (bound := bound)
    (Ioi_mem_nhds hδ)
    (Eventually.of_forall fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop))
    (integrableOn_intJ_integrand m hδ)
    (Measurable.aestronglyMeasurable (by fun_prop))
    ?_
    hbound_int
    ?_
  · have hconst : ∫ s in Set.Ioo (0 : ℝ) 1, F' δ s =
        -((m : ℝ) + 2) * ∫ s in Set.Ioo (0 : ℝ) 1,
          s ^ m * (1 - s) ^ (1 / 2 : ℝ) * (δ + 1 - s) ^ (-((m : ℝ) + 3)) :=
      MeasureTheory.integral_const_mul (-((m : ℝ) + 2)) _
    rw [hconst] at hmain
    exact hmain.2
  · filter_upwards [ae_restrict_mem
      (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1))] with s hs x hx
    rcases Set.mem_Ioo.mp hs with ⟨hs0, hs1⟩
    have hx1 : 1 < x := Set.mem_Ioi.mp hx
    have hden : 1 ≤ x + 1 - s := by linarith
    have hden_pos : 0 < x + 1 - s := by linarith
    have h1s : 0 ≤ 1 - s := by linarith
    dsimp [F', bound]
    rw [abs_mul, abs_of_neg (by linarith : -((m : ℝ) + 2) < 0), neg_neg]
    have hnonneg : 0 ≤ s ^ m * (1 - s) ^ (1 / 2 : ℝ) * (x + 1 - s) ^ (-((m : ℝ) + 3)) := by
      positivity
    rw [abs_of_nonneg hnonneg]
    have hp1 : s ^ m ≤ 1 := pow_le_one₀ hs0.le hs1.le
    have hp2 : (1 - s) ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one h1s (by linarith) (by norm_num)
    have hp3 : (x + 1 - s) ^ (-((m : ℝ) + 3)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hden (by linarith)
    have hprod : s ^ m * (1 - s) ^ (1 / 2 : ℝ) * (x + 1 - s) ^ (-((m : ℝ) + 3)) ≤ 1 := by
      calc s ^ m * (1 - s) ^ (1 / 2 : ℝ) * (x + 1 - s) ^ (-((m : ℝ) + 3))
          ≤ 1 * 1 * 1 := by gcongr
        _ = 1 := by ring
    nlinarith
  · filter_upwards [ae_restrict_mem
      (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1))] with s hs x hx
    rcases Set.mem_Ioo.mp hs with ⟨_, hs1⟩
    have hx1 : 1 < x := Set.mem_Ioi.mp hx
    have hden_pos : 0 < x + 1 - s := by linarith
    have hd_base : HasDerivAt (fun y : ℝ ↦ y + 1 - s) 1 x := by
      simpa using ((hasDerivAt_id' x).add_const 1).sub_const s
    have hd_rpow : HasDerivAt (fun y : ℝ ↦ (y + 1 - s) ^ (-((m : ℝ) + 2)))
        (1 * (-((m : ℝ) + 2)) * (x + 1 - s) ^ (-((m : ℝ) + 2) - 1)) x :=
      hd_base.rpow_const (Or.inl hden_pos.ne')
    dsimp [F, F']
    convert hd_rpow.const_mul (s ^ m * (1 - s) ^ (1 / 2 : ℝ)) using 1
    have hexp : -((m : ℝ) + 2) - 1 = -((m : ℝ) + 3) := by ring
    rw [hexp]
    ring

private lemma intI_step (m : ℕ) {δ : ℝ} (hδ : 1 < δ) :
    intI (m + 1) δ = intI m δ + ((δ + 1) / ((m : ℝ) + 2)) * (deriv (intI m) δ) := by
  have hderiv := (hasDerivAt_intI m hδ).deriv
  rw [hderiv]
  let K : ℝ := ∫ s in Set.Ioo (0 : ℝ) 1,
    s ^ (-(1 / 2 : ℝ)) * (1 - s) ^ m * (1 + δ * s) ^ (-((m : ℝ) + 3))
  have hK_int : IntegrableOn (fun s : ℝ ↦
      s ^ (-(1 / 2 : ℝ)) * (1 - s) ^ m * (1 + δ * s) ^ (-((m : ℝ) + 3)))
      (Set.Ioo (0 : ℝ) 1) := by
    refine integrableOn_rpow_neg_half.mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem
      (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1))] with s hs
    rcases Set.mem_Ioo.mp hs with ⟨hs0, hs1⟩
    have h1s : 0 ≤ 1 - s := by linarith
    have hden : 1 ≤ 1 + δ * s := by nlinarith
    have hden_pos : 0 < 1 + δ * s := by linarith
    have hnonneg : 0 ≤ s ^ (-(1 / 2 : ℝ)) * (1 - s) ^ m * (1 + δ * s) ^ (-((m : ℝ) + 3)) := by
      positivity
    rw [Real.norm_of_nonneg hnonneg]
    have hp1 : (1 - s) ^ m ≤ 1 := pow_le_one₀ h1s (by linarith)
    have hp2 : (1 + δ * s) ^ (-((m : ℝ) + 3)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hden (by linarith)
    calc s ^ (-(1 / 2 : ℝ)) * (1 - s) ^ m * (1 + δ * s) ^ (-((m : ℝ) + 3))
        ≤ s ^ (-(1 / 2 : ℝ)) * 1 * 1 := by gcongr
      _ = s ^ (-(1 / 2 : ℝ)) := by ring
  have hI1_int := integrableOn_intI_integrand (m + 1) (by linarith : 0 < δ)
  have hI0_int := integrableOn_intI_integrand m (by linarith : 0 < δ)
  have hrel1 : intI (m + 1) δ = ((δ + 1) / δ) * K - (1 / δ) * intI m δ := by
    dsimp [intI, K]
    rw [← MeasureTheory.integral_const_mul ((δ + 1) / δ),
      ← MeasureTheory.integral_const_mul (1 / δ),
      ← MeasureTheory.integral_sub (hK_int.const_mul _) (hI0_int.const_mul _)]
    refine MeasureTheory.setIntegral_congr_fun (E := ℝ)
      (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1)) fun s hs ↦ ?_
    rcases Set.mem_Ioo.mp hs with ⟨hs0, _⟩
    have hden_pos : 0 < 1 + δ * s := by positivity
    have hpow2 : (1 + δ * s) ^ (-((m : ℝ) + 2)) =
        (1 + δ * s) * (1 + δ * s) ^ (-((m : ℝ) + 3)) := by
      calc (1 + δ * s) ^ (-((m : ℝ) + 2))
          = (1 + δ * s) ^ (1 + -((m : ℝ) + 3)) := by congr 1; ring
        _ = (1 + δ * s) ^ (1 : ℝ) * (1 + δ * s) ^ (-((m : ℝ) + 3)) :=
            Real.rpow_add hden_pos _ _
        _ = (1 + δ * s) * (1 + δ * s) ^ (-((m : ℝ) + 3)) := by rw [Real.rpow_one]
    have hpow1 : (1 + δ * s) ^ (-(((m + 1 : ℕ) : ℝ) + 2)) =
        (1 + δ * s) ^ (-((m : ℝ) + 3)) := by
      congr 1; push_cast; ring
    rw [hpow1, hpow2, pow_succ]
    field_simp [hδ.ne']
    ring
  have hrel2 : ∫ s in Set.Ioo (0 : ℝ) 1,
      s ^ (1 / 2 : ℝ) * (1 - s) ^ m * (1 + δ * s) ^ (-((m : ℝ) + 3)) =
      K - intI (m + 1) δ := by
    dsimp [intI, K]
    rw [← MeasureTheory.integral_sub hK_int hI1_int]
    refine MeasureTheory.setIntegral_congr_fun (E := ℝ)
      (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1)) fun s hs ↦ ?_
    rcases Set.mem_Ioo.mp hs with ⟨hs0, _⟩
    have hs_split : s ^ (1 / 2 : ℝ) = s ^ (-(1 / 2 : ℝ)) * (1 - (1 - s)) := by
      calc s ^ (1 / 2 : ℝ)
          = s ^ (-(1 / 2 : ℝ) + 1) := by norm_num
        _ = s ^ (-(1 / 2 : ℝ)) * s ^ (1 : ℝ) := Real.rpow_add hs0 _ _
        _ = s ^ (-(1 / 2 : ℝ)) * (1 - (1 - s)) := by rw [Real.rpow_one]; ring
    have hpow1 : (1 + δ * s) ^ (-(((m + 1 : ℕ) : ℝ) + 2)) =
        (1 + δ * s) ^ (-((m : ℝ) + 3)) := by
      congr 1; push_cast; ring
    rw [hs_split, hpow1, pow_succ]
    ring
  rw [hrel2]
  have hm2_ne : (m : ℝ) + 2 ≠ 0 := by positivity
  have hK_solve : K = (δ / (δ + 1)) * (intI (m + 1) δ + (1 / δ) * intI m δ) := by
    have hδ1_ne : δ + 1 ≠ 0 := by linarith
    field_simp [hδ.ne', hδ1_ne] at hrel1 ⊢
    linarith
  rw [hK_solve]
  have hδ1_ne : δ + 1 ≠ 0 := by linarith
  field_simp [hδ.ne', hδ1_ne, hm2_ne]
  linarith

private lemma intJ_step (m : ℕ) {δ : ℝ} (hδ : 1 < δ) :
    -intJ (m + 1) δ = intJ m δ + ((δ + 1) / ((m : ℝ) + 2)) * (deriv (intJ m) δ) := by
  have hderiv := (hasDerivAt_intJ m hδ).deriv
  rw [hderiv]
  have hm2_ne : (m : ℝ) + 2 ≠ 0 := by positivity
  have hcancel : ((δ + 1) / ((m : ℝ) + 2)) * (-((m : ℝ) + 2) *
      ∫ s in Set.Ioo (0 : ℝ) 1,
        s ^ m * (1 - s) ^ (1 / 2 : ℝ) * (δ + 1 - s) ^ (-((m : ℝ) + 3))) =
      ∫ s in Set.Ioo (0 : ℝ) 1,
        (-(δ + 1)) * (s ^ m * (1 - s) ^ (1 / 2 : ℝ) * (δ + 1 - s) ^ (-((m : ℝ) + 3))) := by
    have hcoeff : ((δ + 1) / ((m : ℝ) + 2)) * (-((m : ℝ) + 2) *
        ∫ s in Set.Ioo (0 : ℝ) 1,
          s ^ m * (1 - s) ^ (1 / 2 : ℝ) * (δ + 1 - s) ^ (-((m : ℝ) + 3))) =
        (-(δ + 1)) * ∫ s in Set.Ioo (0 : ℝ) 1,
          s ^ m * (1 - s) ^ (1 / 2 : ℝ) * (δ + 1 - s) ^ (-((m : ℝ) + 3)) := by
      field_simp [hm2_ne]
    rw [hcoeff, ← MeasureTheory.integral_const_mul (-(δ + 1))]
  rw [hcancel]
  have hJ3_int : IntegrableOn (fun s : ℝ ↦
      s ^ m * (1 - s) ^ (1 / 2 : ℝ) * (δ + 1 - s) ^ (-((m : ℝ) + 3)))
      (Set.Ioo (0 : ℝ) 1) := by
    refine (ContinuousOn.mul (ContinuousOn.mul (by fun_prop) (by fun_prop))
      ?_).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    refine ContinuousOn.rpow_const (by fun_prop) fun s hs ↦ Or.inl ?_
    linarith [hs.1, hs.2]
  dsimp [intJ]
  rw [← MeasureTheory.integral_add (integrableOn_intJ_integrand m hδ) (hJ3_int.const_mul _),
    ← MeasureTheory.integral_neg]
  refine MeasureTheory.setIntegral_congr_fun (E := ℝ)
    (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1)) fun s hs ↦ ?_
  rcases Set.mem_Ioo.mp hs with ⟨_, hs1⟩
  have hden_pos : 0 < δ + 1 - s := by linarith
  have hpow2 : (δ + 1 - s) ^ (-((m : ℝ) + 2)) =
      (δ + 1 - s) * (δ + 1 - s) ^ (-((m : ℝ) + 3)) := by
    calc (δ + 1 - s) ^ (-((m : ℝ) + 2))
        = (δ + 1 - s) ^ (1 + -((m : ℝ) + 3)) := by congr 1; ring
      _ = (δ + 1 - s) ^ (1 : ℝ) * (δ + 1 - s) ^ (-((m : ℝ) + 3)) :=
          Real.rpow_add hden_pos _ _
      _ = (δ + 1 - s) * (δ + 1 - s) ^ (-((m : ℝ) + 3)) := by rw [Real.rpow_one]
  have hpow1 : (δ + 1 - s) ^ (-(((m + 1 : ℕ) : ℝ) + 2)) =
      (δ + 1 - s) ^ (-((m : ℝ) + 3)) := by
    congr 1; push_cast; ring
  rw [hpow1, hpow2, pow_succ]
  ring

private lemma polyP_step (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ((m : ℝ) + 2) / ((m : ℝ) + 1) *
      ((Real.pi / Real.sqrt δ) * polyP m δ +
        ((δ + 1) / ((m : ℝ) + 2)) * deriv (fun x : ℝ ↦ (Real.pi / Real.sqrt x) * polyP m x) δ) =
      (Real.pi / Real.sqrt δ) * polyP (m + 1) δ := by
  let termP : ℕ → ℝ → ℝ := fun k x ↦
    Real.pi * (-1 : ℝ) ^ k * polyCoeff m k * x ^ (-((k : ℝ) + 1 / 2))
  have hfun_eq : ∀ᶠ x in 𝓝 δ,
      (Real.pi / Real.sqrt x) * polyP m x = ∑ k ∈ Finset.range (m + 1), termP k x := by
    filter_upwards [Ioi_mem_nhds hδ] with x hx
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    dsimp [polyP, termP]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hx_rpow : (Real.sqrt x)⁻¹ * (-x⁻¹) ^ k = (-1 : ℝ) ^ k * x ^ (-((k : ℝ) + 1 / 2)) := by
      have h1 : (-x⁻¹) ^ k = (-1 : ℝ) ^ k * (x ^ (k : ℝ))⁻¹ := by
        rw [neg_eq_neg_one_mul, mul_pow, inv_pow, Real.rpow_natCast]
      have h2 : (Real.sqrt x)⁻¹ = x ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx0.le]
      calc (Real.sqrt x)⁻¹ * (-x⁻¹) ^ k
          = x ^ (-(1 / 2 : ℝ)) * ((-1 : ℝ) ^ k * x ^ (-(k : ℝ))) := by
            rw [h1, h2, ← Real.rpow_neg hx0.le]
        _ = (-1 : ℝ) ^ k * (x ^ (-(1 / 2 : ℝ)) * x ^ (-(k : ℝ))) := by ring
        _ = (-1 : ℝ) ^ k * x ^ (-((k : ℝ) + 1 / 2)) := by
            rw [← Real.rpow_add hx0]; congr 2; ring
    calc (Real.pi / Real.sqrt x) * (polyCoeff m k * (-x⁻¹) ^ k)
        = Real.pi * polyCoeff m k * ((Real.sqrt x)⁻¹ * (-x⁻¹) ^ k) := by ring
      _ = Real.pi * (-1 : ℝ) ^ k * polyCoeff m k * x ^ (-((k : ℝ) + 1 / 2)) := by
          rw [hx_rpow]; ring
  have hderiv_sum : HasDerivAt (fun x : ℝ ↦ ∑ k ∈ Finset.range (m + 1), termP k x)
      (∑ k ∈ Finset.range (m + 1),
        Real.pi * (-1 : ℝ) ^ k * polyCoeff m k *
          (-((k : ℝ) + 1 / 2)) * δ ^ (-((k : ℝ) + 3 / 2))) δ := by
    have hd_each : ∀ k ∈ Finset.range (m + 1),
        HasDerivAt (termP k)
          (Real.pi * (-1 : ℝ) ^ k * polyCoeff m k *
            (-((k : ℝ) + 1 / 2)) * δ ^ (-((k : ℝ) + 3 / 2))) δ := by
      intro k _
      have hd := ((hasDerivAt_id' δ).rpow_const (p := -((k : ℝ) + 1 / 2))
        (Or.inl hδ.ne')).const_mul (Real.pi * (-1 : ℝ) ^ k * polyCoeff m k)
      convert hd using 1
      have hexp : -((k : ℝ) + 1 / 2) - 1 = -((k : ℝ) + 3 / 2) := by ring
      rw [hexp]
      ring
    have hsum := HasDerivAt.sum hd_each
    have hsum_fn : (∑ i ∈ Finset.range (m + 1), termP i) =
        fun x ↦ ∑ k ∈ Finset.range (m + 1), termP k x :=
      funext fun x ↦ Finset.sum_apply x _ _
    rw [hsum_fn] at hsum
    exact hsum
  rw [Filter.EventuallyEq.deriv_eq hfun_eq, hderiv_sum.deriv, hfun_eq.self_of_nhds]
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2_ne : (m : ℝ) + 2 ≠ 0 := by positivity
  have hsplit_term : ∀ k ∈ Finset.range (m + 1),
      ((m : ℝ) + 2) / ((m : ℝ) + 1) *
        (termP k δ + ((δ + 1) / ((m : ℝ) + 2)) *
          (Real.pi * (-1 : ℝ) ^ k * polyCoeff m k *
            (-((k : ℝ) + 1 / 2)) * δ ^ (-((k : ℝ) + 3 / 2)))) =
      (((m - k : ℕ) : ℝ) + 1) / ((m : ℝ) + 1) *
          (Real.pi * (-1 : ℝ) ^ k * polyCoeff (m + 1) k * δ ^ (-((k : ℝ) + 1 / 2))) +
        (((k : ℝ) + 1) / ((m : ℝ) + 1)) *
          (Real.pi * (-1 : ℝ) ^ (k + 1) * polyCoeff (m + 1) (k + 1) *
            δ ^ (-(((k + 1 : ℕ) : ℝ) + 1 / 2))) := by
    intro k hk
    have hkle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow_rel : δ ^ (-((k : ℝ) + 1 / 2)) = δ * δ ^ (-((k : ℝ) + 3 / 2)) := by
      calc δ ^ (-((k : ℝ) + 1 / 2))
          = δ ^ (1 + -((k : ℝ) + 3 / 2)) := by congr 1; ring
        _ = δ ^ (1 : ℝ) * δ ^ (-((k : ℝ) + 3 / 2)) := Real.rpow_add hδ _ _
        _ = δ * δ ^ (-((k : ℝ) + 3 / 2)) := by rw [Real.rpow_one]
    have hexp_next : -(((k + 1 : ℕ) : ℝ) + 1 / 2) = -((k : ℝ) + 3 / 2) := by
      push_cast; ring
    have hc_left : (((m - k : ℕ) : ℝ) + 1) * polyCoeff (m + 1) k =
        (((m - k : ℕ) : ℝ) + 3 / 2) * polyCoeff m k := by
      have hsub : m + 1 - k = (m - k) + 1 := Nat.sub_add_comm hkle
      dsimp [polyCoeff]
      rw [hsub, ascPochhammer_succ_eval, Nat.factorial_succ]
      push_cast
      have hne1 : (((m - k : ℕ) + 1 : ℝ)) ≠ 0 := by positivity
      have hne2 : (((m - k)! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (m - k).factorial_ne_zero
      have hne3 : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      field_simp [hne1, hne2, hne3]
      ring
    have hc_right : ((k : ℝ) + 1) * polyCoeff (m + 1) (k + 1) =
        ((k : ℝ) + 1 / 2) * polyCoeff m k := by
      have hsub : m + 1 - (k + 1) = m - k := Nat.succ_sub_succ m k
      dsimp [polyCoeff]
      rw [hsub, ascPochhammer_succ_eval (n := k), Nat.factorial_succ (n := k)]
      push_cast
      have hne1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hne2 : (((m - k)! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (m - k).factorial_ne_zero
      have hne3 : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      field_simp [hne1, hne2, hne3]
      ring
    dsimp [termP]
    rw [hexp_next, pow_succ (-1 : ℝ) k]
    calc ((m : ℝ) + 2) / ((m : ℝ) + 1) *
          (Real.pi * (-1 : ℝ) ^ k * polyCoeff m k * δ ^ (-((k : ℝ) + 1 / 2)) +
            ((δ + 1) / ((m : ℝ) + 2)) *
              (Real.pi * (-1 : ℝ) ^ k * polyCoeff m k *
                (-((k : ℝ) + 1 / 2)) * δ ^ (-((k : ℝ) + 3 / 2))))
        = Real.pi * (-1 : ℝ) ^ k * δ ^ (-((k : ℝ) + 3 / 2)) *
            ((((m : ℝ) + 2) * δ - (δ + 1) * ((k : ℝ) + 1 / 2)) * polyCoeff m k) /
              ((m : ℝ) + 1) := by
          rw [hpow_rel]; field_simp [hm1_ne, hm2_ne]; ring
      _ = Real.pi * (-1 : ℝ) ^ k * δ ^ (-((k : ℝ) + 3 / 2)) *
            (δ * ((((m - k : ℕ) : ℝ) + 3 / 2) * polyCoeff m k) -
              ((k : ℝ) + 1 / 2) * polyCoeff m k) / ((m : ℝ) + 1) := by
          have hm_cast : (m : ℝ) = ((m - k : ℕ) : ℝ) + (k : ℝ) := by
            exact_mod_cast (Nat.sub_add_cancel hkle).symm
          rw [hm_cast]; ring
      _ = Real.pi * (-1 : ℝ) ^ k * δ ^ (-((k : ℝ) + 3 / 2)) *
            (δ * ((((m - k : ℕ) : ℝ) + 1) * polyCoeff (m + 1) k) -
              ((k : ℝ) + 1) * polyCoeff (m + 1) (k + 1)) / ((m : ℝ) + 1) := by
          rw [hc_left, hc_right]
      _ = (((m - k : ℕ) : ℝ) + 1) / ((m : ℝ) + 1) *
            (Real.pi * (-1 : ℝ) ^ k * polyCoeff (m + 1) k * δ ^ (-((k : ℝ) + 1 / 2))) +
          (((k : ℝ) + 1) / ((m : ℝ) + 1)) *
            (Real.pi * ((-1 : ℝ) ^ k * -1) * polyCoeff (m + 1) (k + 1) *
              δ ^ (-((k : ℝ) + 3 / 2))) := by
          rw [hpow_rel]; field_simp [hm1_ne]; ring
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum,
    Finset.sum_congr rfl hsplit_term, Finset.sum_add_distrib]
  let A : ℕ → ℝ := fun k ↦
    Real.pi * (-1 : ℝ) ^ k * polyCoeff (m + 1) k * δ ^ (-((k : ℝ) + 1 / 2))
  have hsum1 : ∑ k ∈ Finset.range (m + 1), (((m - k : ℕ) : ℝ) + 1) / ((m : ℝ) + 1) * A k =
      ∑ k ∈ Finset.range (m + 2), (((m + 1 - k : ℕ) : ℝ)) / ((m : ℝ) + 1) * A k := by
    rw [Finset.sum_range_succ (fun k ↦ (((m + 1 - k : ℕ) : ℝ)) / ((m : ℝ) + 1) * A k) (m + 1)]
    simp only [Nat.sub_self, Nat.cast_zero, zero_div, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.sub_add_comm hkle]
    push_cast
    rfl
  have hsum2 : ∑ k ∈ Finset.range (m + 1), (((k : ℝ) + 1) / ((m : ℝ) + 1)) * A (k + 1) =
      ∑ k ∈ Finset.range (m + 2), ((k : ℝ) / ((m : ℝ) + 1)) * A k := by
    rw [Finset.sum_range_succ' (fun k ↦ ((k : ℝ) / ((m : ℝ) + 1)) * A k) (m + 1)]
    simp only [Nat.cast_zero, zero_div, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
  change (∑ k ∈ Finset.range (m + 1), (((m - k : ℕ) : ℝ) + 1) / ((m : ℝ) + 1) * A k) +
      (∑ k ∈ Finset.range (m + 1), (((k : ℝ) + 1) / ((m : ℝ) + 1)) * A (k + 1)) =
    (Real.pi / Real.sqrt δ) * polyP (m + 1) δ
  rw [hsum1, hsum2, ← Finset.sum_add_distrib]
  have hrhs_eq : (Real.pi / Real.sqrt δ) * polyP (m + 1) δ =
      ∑ k ∈ Finset.range (m + 2), A k := by
    dsimp [polyP, A]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hx_rpow : (Real.sqrt δ)⁻¹ * (-δ⁻¹) ^ k = (-1 : ℝ) ^ k * δ ^ (-((k : ℝ) + 1 / 2)) := by
      have h1 : (-δ⁻¹) ^ k = (-1 : ℝ) ^ k * (δ ^ (k : ℝ))⁻¹ := by
        rw [neg_eq_neg_one_mul, mul_pow, inv_pow, Real.rpow_natCast]
      have h2 : (Real.sqrt δ)⁻¹ = δ ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hδ.le]
      calc (Real.sqrt δ)⁻¹ * (-δ⁻¹) ^ k
          = δ ^ (-(1 / 2 : ℝ)) * ((-1 : ℝ) ^ k * δ ^ (-(k : ℝ))) := by
            rw [h1, h2, ← Real.rpow_neg hδ.le]
        _ = (-1 : ℝ) ^ k * (δ ^ (-(1 / 2 : ℝ)) * δ ^ (-(k : ℝ))) := by ring
        _ = (-1 : ℝ) ^ k * δ ^ (-((k : ℝ) + 1 / 2)) := by
            rw [← Real.rpow_add hδ]; congr 2; ring
    calc (Real.pi / Real.sqrt δ) * (polyCoeff (m + 1) k * (-δ⁻¹) ^ k)
        = Real.pi * polyCoeff (m + 1) k * ((Real.sqrt δ)⁻¹ * (-δ⁻¹) ^ k) := by ring
      _ = Real.pi * (-1 : ℝ) ^ k * polyCoeff (m + 1) k * δ ^ (-((k : ℝ) + 1 / 2)) := by
          rw [hx_rpow]; ring
  rw [hrhs_eq]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hm_cast : ((m + 1 - k : ℕ) : ℝ) + (k : ℝ) = (m : ℝ) + 1 := by
    exact_mod_cast Nat.sub_add_cancel hkle
  calc (((m + 1 - k : ℕ) : ℝ)) / ((m : ℝ) + 1) * A k + ((k : ℝ) / ((m : ℝ) + 1)) * A k
      = ((((m + 1 - k : ℕ) : ℝ) + (k : ℝ)) / ((m : ℝ) + 1)) * A k := by ring
    _ = A k := by rw [hm_cast, div_self hm1_ne, one_mul]

/-- Recurrence identity relating `intI m δ`, `polyP m δ`, and `intJ m δ` for `1 < δ`. -/
theorem two_mul_succ_mul_intI (m : ℕ) {δ : ℝ} (hδ : 1 < δ) :
    2 * ((m : ℝ) + 1) * intI m δ =
      (Real.pi / Real.sqrt δ) * polyP m δ -
        2 * (-1 : ℝ) ^ m * ((m : ℝ) + 1) * intJ m δ := by
  induction m generalizing δ with
  | zero =>
    have hδ0 : 0 < δ := by linarith
    have hsqδ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
    have hpi_poly : (Real.pi / Real.sqrt δ) * polyP 0 δ = Real.pi / Real.sqrt δ := by
      simp [polyP, polyCoeff]
    rw [intI_zero hδ0, intJ_zero hδ0, hpi_poly, Real.arctan_inv_of_pos hsqδ]
    simp only [Nat.cast_zero, zero_add, mul_one, pow_zero]
    ring
  | succ m ih =>
    have hδ0 : 0 < δ := by linarith
    have h_ev : ∀ᶠ x in 𝓝 δ,
        2 * ((m : ℝ) + 1) * intI m x =
          (Real.pi / Real.sqrt x) * polyP m x -
            2 * (-1 : ℝ) ^ m * ((m : ℝ) + 1) * intJ m x := by
      filter_upwards [Ioi_mem_nhds hδ] with x hx
      exact ih hx
    have hdI := (hasDerivAt_intI m hδ).differentiableAt.hasDerivAt.const_mul (2 * ((m : ℝ) + 1))
    have hdJ := (hasDerivAt_intJ m hδ).differentiableAt.hasDerivAt.const_mul
      (2 * (-1 : ℝ) ^ m * ((m : ℝ) + 1))
    have hsqrt_diff : DifferentiableAt ℝ Real.sqrt δ := by
      have hd := (hasDerivAt_id' δ).rpow_const (p := (1 / 2 : ℝ)) (Or.inl hδ0.ne')
      convert hd.differentiableAt using 1
      ext x; exact Real.sqrt_eq_rpow x
    have hpoly_diff : DifferentiableAt ℝ (polyP m) δ := by
      unfold polyP
      refine Finset.induction_on (Finset.range (m + 1)) ?_ ?_
      · simp [differentiableAt_const]
      · intro k s hk ih
        have hsum_fn : (fun x : ℝ ↦ ∑ i ∈ insert k s, polyCoeff m i * (-x⁻¹) ^ i) =
            (fun x : ℝ ↦ polyCoeff m k * (-x⁻¹) ^ k) +
              (fun x : ℝ ↦ ∑ i ∈ s, polyCoeff m i * (-x⁻¹) ^ i) := by
          ext x; exact Finset.sum_insert hk
        rw [hsum_fn]
        have hd : DifferentiableAt ℝ (fun x : ℝ ↦ (-x⁻¹) ^ k) δ :=
          ((differentiableAt_id (𝕜 := ℝ)).inv hδ0.ne').neg.pow k
        exact (DifferentiableAt.const_mul (𝕜 := ℝ) hd (polyCoeff m k)).add ih
    have hd_poly : DifferentiableAt ℝ (fun x : ℝ ↦ (Real.pi / Real.sqrt x) * polyP m x) δ :=
      ((differentiableAt_const Real.pi).div hsqrt_diff (Real.sqrt_pos.mpr hδ0).ne').mul hpoly_diff
    have hderiv_eq : deriv (fun x : ℝ ↦ 2 * ((m : ℝ) + 1) * intI m x) δ =
        deriv (fun x : ℝ ↦ (Real.pi / Real.sqrt x) * polyP m x -
          2 * (-1 : ℝ) ^ m * ((m : ℝ) + 1) * intJ m x) δ :=
      Filter.EventuallyEq.deriv_eq h_ev
    have hsub_fn : (fun x : ℝ ↦ (Real.pi / Real.sqrt x) * polyP m x -
        2 * (-1 : ℝ) ^ m * ((m : ℝ) + 1) * intJ m x) =
        (fun x : ℝ ↦ (Real.pi / Real.sqrt x) * polyP m x) -
          (fun x : ℝ ↦ 2 * (-1 : ℝ) ^ m * ((m : ℝ) + 1) * intJ m x) := rfl
    rw [hsub_fn, deriv_sub hd_poly hdJ.differentiableAt, hdI.deriv, hdJ.deriv] at hderiv_eq
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    have hm2_ne : (m : ℝ) + 2 ≠ 0 := by positivity
    have hstep := congr_arg
      (fun z : ℝ ↦ ((m : ℝ) + 2) / ((m : ℝ) + 1) *
        (2 * ((m : ℝ) + 1) * intI m δ + ((δ + 1) / ((m : ℝ) + 2)) * z)) hderiv_eq
    beta_reduce at hstep
    have hlhs : ((m : ℝ) + 2) / ((m : ℝ) + 1) *
        (2 * ((m : ℝ) + 1) * intI m δ +
          ((δ + 1) / ((m : ℝ) + 2)) * (2 * ((m : ℝ) + 1) * deriv (intI m) δ)) =
        2 * (((m + 1 : ℕ) : ℝ) + 1) * intI (m + 1) δ := by
      rw [intI_step m hδ]
      push_cast
      field_simp [hm1_ne, hm2_ne]
      ring
    have hrhs : ((m : ℝ) + 2) / ((m : ℝ) + 1) *
        (((Real.pi / Real.sqrt δ) * polyP m δ -
            2 * (-1 : ℝ) ^ m * ((m : ℝ) + 1) * intJ m δ) +
          ((δ + 1) / ((m : ℝ) + 2)) *
            (deriv (fun x : ℝ ↦ (Real.pi / Real.sqrt x) * polyP m x) δ -
              2 * (-1 : ℝ) ^ m * ((m : ℝ) + 1) * deriv (intJ m) δ)) =
        (Real.pi / Real.sqrt δ) * polyP (m + 1) δ -
          2 * (-1 : ℝ) ^ (m + 1) * (((m + 1 : ℕ) : ℝ) + 1) * intJ (m + 1) δ := by
      have hpoly := polyP_step m hδ0
      have hJ := intJ_step m hδ
      calc ((m : ℝ) + 2) / ((m : ℝ) + 1) *
            (((Real.pi / Real.sqrt δ) * polyP m δ -
                2 * (-1 : ℝ) ^ m * ((m : ℝ) + 1) * intJ m δ) +
              ((δ + 1) / ((m : ℝ) + 2)) *
                (deriv (fun x : ℝ ↦ (Real.pi / Real.sqrt x) * polyP m x) δ -
                  2 * (-1 : ℝ) ^ m * ((m : ℝ) + 1) * deriv (intJ m) δ))
          = ((m : ℝ) + 2) / ((m : ℝ) + 1) *
              ((Real.pi / Real.sqrt δ) * polyP m δ +
                ((δ + 1) / ((m : ℝ) + 2)) *
                  deriv (fun x : ℝ ↦ (Real.pi / Real.sqrt x) * polyP m x) δ) -
            2 * (-1 : ℝ) ^ m * ((m : ℝ) + 2) *
              (intJ m δ + ((δ + 1) / ((m : ℝ) + 2)) * deriv (intJ m) δ) := by
            field_simp [hm1_ne, hm2_ne]; ring
        _ = (Real.pi / Real.sqrt δ) * polyP (m + 1) δ -
              2 * (-1 : ℝ) ^ m * ((m : ℝ) + 2) * (-intJ (m + 1) δ) := by
            rw [hpoly, hJ]
        _ = (Real.pi / Real.sqrt δ) * polyP (m + 1) δ -
              2 * (-1 : ℝ) ^ (m + 1) * (((m + 1 : ℕ) : ℝ) + 1) * intJ (m + 1) δ := by
            rw [pow_succ]; push_cast; ring
    rw [hlhs, ih hδ] at hstep
    exact hstep.trans hrhs


end CaseTwoHelpers

end Papers.arxiv_2210_02858
