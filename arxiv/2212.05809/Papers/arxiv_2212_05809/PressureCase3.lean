/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentao Hu, Zhengce Zhang, "Liouville--type
   Theorems for Steady MHD and Hall--MHD Equations in $\R^2 \times \T$", arXiv:2212.05809,
   https://arxiv.org/abs/2212.05809. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05809.Bogovskii
public import Papers.arxiv_2212_05809.Cylindrical
public import Papers.arxiv_2212_05809.CutoffEnergyBasic
public import Papers.arxiv_2212_05809.CutoffEnergyPolar
public import Papers.arxiv_2212_05809.Poincare
public import Papers.arxiv_2212_05809.PoincareCase3
public import Papers.arxiv_2212_05809.PressureCase3Bogovskii

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Pressure Flux Estimate in Case (iii) (`I₃`)

Formalizes Section 3.3 (`\eqref{eq: divV=rur_case3}`--`\eqref{eq: I3_estimate_case3}`) of
`arXiv:2212.05809`: using the 3D Bogovskii operator on `(R - 1, R) × (0, 2π) × (0, 1)` applied to
`r u^r`, integrates the annular pressure flux `I₃(R)` by parts into `K₃₁ + K₃₂ + K₃₃`, substitutes
the three cylindrical momentum equations, integrates the second-order cylindrical Laplacian terms
by parts, and proves `|I₃(R)| ≤ C₁ R^{1/2} ‖(∇u, ∇b)‖_{L^2(O_R)} + C₂ R⁻¹` for all `R ≥ 2`.

## Main declarations

* `Papers.arxiv_2212_05809.pressure_flux_I3_case3_le`:
  uniform annular pressure flux bound `|I₃(R)| ≤ C₁ R^{1/2} ‖(∇u, ∇b)‖_{L^2(O_R)} + C₂ R⁻¹` in
  Case (iii) (`\eqref{eq: I3_estimate_case3}`).

## Source correspondence

Corresponds to `main.tex` (arXiv:2212.05809) Section 3.3:
* Bogovskii pressure decomposition `\eqref{eq: divV=rur_case3}`--`\eqref{eq: I3_case3}` and
  cylindrical momentum expansions `\eqref{eq: dp/drVr_case3}`--`\eqref{eq: dp/dzVz_case3}`:
  `PressureCase3Bogovskii.lean` and `pressure_flux_I3_case3_le`.
* Componentwise and total pressure flux bounds `\eqref{eq: dp/drVr_estimate_case3}`--
  `\eqref{eq: I3_estimate_case3}` (lines 568--632): `pressure_flux_I3_case3_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_05809

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval

section PressureFluxCase3

private def cylAdvectionReg
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (g : ℝ → ℝ → ℝ → ℝ) (r θ z : ℝ) : ℝ :=
  cylRadialComp u r θ z * cylPartialR g r θ z +
    invReg1 r * cylSwirlComp u r θ z * cylPartialTheta g r θ z +
    cylAxialComp u r θ z * cylPartialZ g r θ z

private lemma cylAdvectionReg_eq_of_one_le
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (g : ℝ → ℝ → ℝ → ℝ) {r : ℝ} (hr : 1 ≤ r) (θ z : ℝ) :
    cylAdvectionReg u g r θ z = cylAdvection u g r θ z := by
  simp only [cylAdvectionReg, cylAdvection_def, invReg1_eq_inv hr]

private lemma continuous_cylAdvectionReg
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u)
    {g : ℝ → ℝ → ℝ → ℝ} (hg : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ g q.1.1 q.1.2 q.2)) :
    Continuous (fun q : (ℝ × ℝ) × ℝ ↦ cylAdvectionReg u g q.1.1 q.1.2 q.2) := by
  obtain ⟨hur, huth, huz⟩ := contDiff_cylCompP hu
  exact ((hur.continuous.mul (contDiff_cylPartialR hg).continuous).add
    (((contDiff_invReg1.continuous.comp continuous_fst1P).mul huth.continuous).mul
      (contDiff_cylPartialTheta hg).continuous)).add
    (huz.continuous.mul (contDiff_cylPartialZ hg).continuous)

private lemma inv_le_two_mul_inv_of_mem_Icc {R r : ℝ} (hR : 2 ≤ R) (hr : r ∈ Icc (R - 1) R) :
    r⁻¹ ≤ 2 * R⁻¹ := by
  have hR_pos : 0 < R := by linarith
  have hr_pos : 0 < r := by linarith [hr.1]
  have hr_half : R / 2 ≤ r := by linarith [hr.1]
  have : r⁻¹ * R ≤ 2 := by
    have : r⁻¹ * r = 1 := inv_mul_cancel₀ hr_pos.ne'; nlinarith [inv_pos.mpr hr_pos]
  exact (le_div_iff₀ hR_pos).mpr (by linarith)

private lemma abs_neg3_add2_le (a b c d e : ℝ) :
    |-a + -b + -c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
  have h1 := abs_add_le (-a + -b + -c + d) e
  have h2 := abs_add_le (-a + -b + -c) d
  have h3 := abs_add_le (-a + -b) (-c)
  have h4 := abs_add_le (-a) (-b)
  simp only [abs_neg] at h3 h4; linarith

private lemma abs_add3_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
  have h1 := abs_add_le (a + b) c; have h2 := abs_add_le a b; linarith

private lemma abs_cylComps_le
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {Mu : ℝ}
    (hMu_nn : 0 ≤ Mu) (hu_le : ∀ x, ‖u x‖ ≤ Mu) (r θ z : ℝ) :
    |cylRadialComp u r θ z| ≤ Mu ∧ |cylSwirlComp u r θ z| ≤ Mu ∧ |cylAxialComp u r θ z| ≤ Mu := by
  have hsq : cylRadialComp u r θ z ^ 2 + cylSwirlComp u r θ z ^ 2 +
      cylAxialComp u r θ z ^ 2 ≤ Mu ^ 2 := by
    rw [← norm_sq_at_cylPoint u r θ z]; exact pow_le_pow_left₀ (norm_nonneg _) (hu_le _) 2
  have h1 : cylRadialComp u r θ z ^ 2 ≤ Mu ^ 2 := by
    nlinarith [sq_nonneg (cylSwirlComp u r θ z), sq_nonneg (cylAxialComp u r θ z)]
  have h2 : cylSwirlComp u r θ z ^ 2 ≤ Mu ^ 2 := by
    nlinarith [sq_nonneg (cylRadialComp u r θ z), sq_nonneg (cylAxialComp u r θ z)]
  have h3 : cylAxialComp u r θ z ^ 2 ≤ Mu ^ 2 := by
    nlinarith [sq_nonneg (cylRadialComp u r θ z), sq_nonneg (cylSwirlComp u r θ z)]
  exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩,
    abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

private lemma abs_inv_mul_cylPartialTheta_cylRadialComp_le
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) {Mu : ℝ} (hMu_nn : 0 ≤ Mu) (hu_le : ∀ x, ‖u x‖ ≤ Mu)
    {R r : ℝ} (hR : 2 ≤ R) (hr : r ∈ Icc (R - 1) R) (θ z : ℝ) :
    |r⁻¹ * cylPartialTheta (cylRadialComp u) r θ z| ≤
      Real.sqrt (gradNormSq3 u (cylPoint r θ z)) + (2 * Mu) * R⁻¹ := by
  have hr_pos : 0 < r := by linarith [hr.1]
  have h1 := abs_inv_mul_cylPartialTheta_sub_swirl_le hu hr_pos θ z
  have hsw := (abs_cylComps_le hMu_nn hu_le r θ z).2.1
  have hinv_le := inv_le_two_mul_inv_of_mem_Icc hR hr
  have hid : r⁻¹ * cylPartialTheta (cylRadialComp u) r θ z =
      r⁻¹ * (cylPartialTheta (cylRadialComp u) r θ z - cylSwirlComp u r θ z) +
        r⁻¹ * cylSwirlComp u r θ z := by ring
  calc _ ≤ |r⁻¹ * (cylPartialTheta (cylRadialComp u) r θ z - cylSwirlComp u r θ z)| +
          |r⁻¹ * cylSwirlComp u r θ z| := by rw [hid]; exact abs_add_le _ _
    _ ≤ Real.sqrt (gradNormSq3 u (cylPoint r θ z)) + r⁻¹ * |cylSwirlComp u r θ z| := by
          rw [abs_mul (a := r⁻¹) (b := cylSwirlComp u r θ z),
            abs_of_pos (inv_pos.mpr hr_pos)]; gcongr
    _ ≤ Real.sqrt (gradNormSq3 u (cylPoint r θ z)) + (2 * R⁻¹) * Mu := by gcongr
    _ = _ := by ring

private lemma abs_inv_mul_cylPartialTheta_cylSwirlComp_le
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) {Mu : ℝ} (hMu_nn : 0 ≤ Mu) (hu_le : ∀ x, ‖u x‖ ≤ Mu)
    {R r : ℝ} (hR : 2 ≤ R) (hr : r ∈ Icc (R - 1) R) (θ z : ℝ) :
    |r⁻¹ * cylPartialTheta (cylSwirlComp u) r θ z| ≤
      Real.sqrt (gradNormSq3 u (cylPoint r θ z)) + (2 * Mu) * R⁻¹ := by
  have hr_pos : 0 < r := by linarith [hr.1]
  have h1 := abs_inv_mul_cylPartialTheta_add_radial_le hu hr_pos θ z
  have hrad := (abs_cylComps_le hMu_nn hu_le r θ z).1
  have hinv_le := inv_le_two_mul_inv_of_mem_Icc hR hr
  have hid : r⁻¹ * cylPartialTheta (cylSwirlComp u) r θ z =
      r⁻¹ * (cylPartialTheta (cylSwirlComp u) r θ z + cylRadialComp u r θ z) -
        r⁻¹ * cylRadialComp u r θ z := by ring
  calc _ ≤ |r⁻¹ * (cylPartialTheta (cylSwirlComp u) r θ z + cylRadialComp u r θ z)| +
          |r⁻¹ * cylRadialComp u r θ z| := by rw [hid]; exact abs_sub _ _
    _ ≤ Real.sqrt (gradNormSq3 u (cylPoint r θ z)) + r⁻¹ * |cylRadialComp u r θ z| := by
          rw [abs_mul (a := r⁻¹) (b := cylRadialComp u r θ z),
            abs_of_pos (inv_pos.mpr hr_pos)]; gcongr
    _ ≤ Real.sqrt (gradNormSq3 u (cylPoint r θ z)) + (2 * R⁻¹) * Mu := by gcongr
    _ = _ := by ring

private lemma abs_boxIntP_gradComp_mul_le
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u)
    {R B E : ℝ} (hR : 2 ≤ R) (hB : 0 ≤ B)
    {H w : ℝ → ℝ → ℝ → ℝ}
    (hH : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ H q.1.1 q.1.2 q.2))
    (hw : IsBoxSobolevField R w (B ^ 2))
    (hEu_le : Real.sqrt (boxIntP3 R (fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r)) ≤ Real.sqrt E)
    (hH_le : ∀ r ∈ Icc (R - 1) R, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ z ∈ Icc (0 : ℝ) 1,
      |H r θ z| ≤ Real.sqrt (gradNormSq3 u (cylPoint r θ z))) :
    |boxIntP3 R (fun r θ z ↦ H r θ z * w r θ z)| ≤
      (1 * Real.sqrt 2 * B) * R ^ ((1 : ℝ) / 2) * Real.sqrt E + 0 * R⁻¹ := by
  have hb := abs_boxIntP3_mul_le_of_linear_R_invR (H := H) hR zero_le_one le_rfl hB
    hH ((continuous_gradNormSq3P3 hu).comp continuous_cylPoint3P3)
    hw (fun _ _ _ _ _ _ ↦ gradNormSq3_nonneg u _) hEu_le
    fun r hr θ hθ z hz ↦ by
      have h1 := hH_le r hr θ hθ z hz
      have hgn : 0 ≤ Real.sqrt (gradNormSq3 u (cylPoint r θ z)) := Real.sqrt_nonneg _
      simp only [zero_mul, add_zero, one_mul]; nlinarith
  simpa only [zero_mul] using hb

private lemma abs_boxIntP_r_gradComp_mul_le
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u)
    {R B E : ℝ} (hR : 2 ≤ R) (hB : 0 ≤ B)
    {H w : ℝ → ℝ → ℝ → ℝ}
    (hH : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ H q.1.1 q.1.2 q.2))
    (hw : IsBoxSobolevField R w (B ^ 2))
    (hEu_le : Real.sqrt (boxIntP3 R (fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r)) ≤ Real.sqrt E)
    (hH_le : ∀ r ∈ Icc (R - 1) R, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ z ∈ Icc (0 : ℝ) 1,
      |H r θ z| ≤ Real.sqrt (gradNormSq3 u (cylPoint r θ z))) :
    |boxIntP3 R (fun r θ z ↦ (r * H r θ z) * w r θ z)| ≤
      (1 * Real.sqrt 2 * B) * R ^ ((1 : ℝ) / 2) * Real.sqrt E + 0 * R⁻¹ := by
  have hrH : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1 * H q.1.1 q.1.2 q.2) :=
    continuous_fst1P.mul hH
  have hb := abs_boxIntP3_mul_le_of_linear_R_invR (H := fun r θ z ↦ r * H r θ z) hR zero_le_one
    le_rfl hB hrH ((continuous_gradNormSq3P3 hu).comp continuous_cylPoint3P3)
    hw (fun _ _ _ _ _ _ ↦ gradNormSq3_nonneg u _) hEu_le
    fun r hr θ hθ z hz ↦ by
      have hr_pos : 0 < r := by linarith [hr.1]
      rw [abs_mul, abs_of_pos hr_pos, zero_mul, add_zero, one_mul]
      exact mul_le_mul hr.2 (hH_le r hr θ hθ z hz) (abs_nonneg _) (by linarith)
  simpa only [zero_mul] using hb

private lemma abs_boxIntP_ibp5_le {R S A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : ℝ}
    {target G1 G2 G3 Ru Rb w dr_w dθ_w dz_w : ℝ → ℝ → ℝ → ℝ}
    (hG1 : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ G1 q.1.1 q.1.2 q.2))
    (hG2 : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ G2 q.1.1 q.1.2 q.2))
    (hG3 : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ G3 q.1.1 q.1.2 q.2))
    (hibp : HasBoxIBP R w dr_w dθ_w dz_w)
    (hsplit : boxIntP3 R (fun r θ z ↦ target r θ z * w r θ z) =
      boxIntP3 R (fun r θ z ↦ cylPartialR G1 r θ z * w r θ z) +
        boxIntP3 R (fun r θ z ↦ cylPartialTheta G2 r θ z * w r θ z) +
        boxIntP3 R (fun r θ z ↦ cylPartialZ G3 r θ z * w r θ z) +
        boxIntP3 R (fun r θ z ↦ Ru r θ z * w r θ z) +
        boxIntP3 R (fun r θ z ↦ Rb r θ z * w r θ z))
    (hb1 : |boxIntP3 R (fun r θ z ↦ G1 r θ z * dr_w r θ z)| ≤ A₁ * S + B₁ * R⁻¹)
    (hb2 : |boxIntP3 R (fun r θ z ↦ G2 r θ z * dθ_w r θ z)| ≤ A₂ * S + B₂ * R⁻¹)
    (hb3 : |boxIntP3 R (fun r θ z ↦ G3 r θ z * dz_w r θ z)| ≤ A₃ * S + B₃ * R⁻¹)
    (hb4 : |boxIntP3 R (fun r θ z ↦ Ru r θ z * w r θ z)| ≤ A₄ * S + B₄ * R⁻¹)
    (hb5 : |boxIntP3 R (fun r θ z ↦ Rb r θ z * w r θ z)| ≤ A₅ * S + B₅ * R⁻¹) :
    |boxIntP3 R (fun r θ z ↦ target r θ z * w r θ z)| ≤
      (A₁ + A₂ + A₃ + A₄ + A₅) * S + (B₁ + B₂ + B₃ + B₄ + B₅) * R⁻¹ := by
  rw [hsplit, (hibp hG1).1, (hibp hG2).2.1, (hibp hG3).2.2]
  have htri := abs_neg3_add2_le
    (boxIntP3 R (fun r θ z ↦ G1 r θ z * dr_w r θ z))
    (boxIntP3 R (fun r θ z ↦ G2 r θ z * dθ_w r θ z))
    (boxIntP3 R (fun r θ z ↦ G3 r θ z * dz_w r θ z))
    (boxIntP3 R (fun r θ z ↦ Ru r θ z * w r θ z))
    (boxIntP3 R (fun r θ z ↦ Rb r θ z * w r θ z))
  have hid : (A₁ * S + B₁ * R⁻¹) + (A₂ * S + B₂ * R⁻¹) + (A₃ * S + B₃ * R⁻¹) +
      (A₄ * S + B₄ * R⁻¹) + (A₅ * S + B₅ * R⁻¹) =
      (A₁ + A₂ + A₃ + A₄ + A₅) * S + (B₁ + B₂ + B₃ + B₄ + B₅) * R⁻¹ := by ring
  linarith

private lemma abs_cylAdvectionReg_le_of_grad_le
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Mu K R r : ℝ} (hMu_pos : 0 < Mu) (hR : 2 ≤ R) (hr : r ∈ Icc (R - 1) R)
    (hu_le : ∀ x, ‖u x‖ ≤ Mu) {g : ℝ → ℝ → ℝ → ℝ} {θ z : ℝ}
    (hdr : |cylPartialR g r θ z| ≤ Real.sqrt (gradNormSq3 u (cylPoint r θ z)))
    (hdth : |r⁻¹ * cylPartialTheta g r θ z| ≤
      Real.sqrt (gradNormSq3 u (cylPoint r θ z)) + K * R⁻¹)
    (hdz : |cylPartialZ g r θ z| ≤ Real.sqrt (gradNormSq3 u (cylPoint r θ z))) :
    |cylAdvectionReg u g r θ z| ≤
      (3 * Mu) * R * Real.sqrt (gradNormSq3 u (cylPoint r θ z)) + (Mu * K) * R⁻¹ := by
  have hr1 : 1 ≤ r := by linarith [hr.1]
  have h1R : 1 ≤ R := by linarith
  have hgn : 0 ≤ Real.sqrt (gradNormSq3 u (cylPoint r θ z)) := Real.sqrt_nonneg _
  have hMuG : 0 ≤ Mu * Real.sqrt (gradNormSq3 u (cylPoint r θ z)) := mul_nonneg hMu_pos.le hgn
  obtain ⟨hur_le, huth_le, huz_le⟩ := abs_cylComps_le hMu_pos.le hu_le r θ z
  dsimp only [cylAdvectionReg]; rw [invReg1_eq_inv hr1]
  have hrew : r⁻¹ * cylSwirlComp u r θ z * cylPartialTheta g r θ z =
      cylSwirlComp u r θ z * (r⁻¹ * cylPartialTheta g r θ z) := by ring
  rw [hrew]
  have ha1 : |cylRadialComp u r θ z * cylPartialR g r θ z| ≤
      Mu * Real.sqrt (gradNormSq3 u (cylPoint r θ z)) := by
    rw [abs_mul]; exact mul_le_mul hur_le hdr (abs_nonneg _) hMu_pos.le
  have ha2 : |cylSwirlComp u r θ z * (r⁻¹ * cylPartialTheta g r θ z)| ≤
      Mu * (Real.sqrt (gradNormSq3 u (cylPoint r θ z)) + K * R⁻¹) := by
    rw [abs_mul]; exact mul_le_mul huth_le hdth (abs_nonneg _) hMu_pos.le
  have ha3 : |cylAxialComp u r θ z * cylPartialZ g r θ z| ≤
      Mu * Real.sqrt (gradNormSq3 u (cylPoint r θ z)) := by
    rw [abs_mul]; exact mul_le_mul huz_le hdz (abs_nonneg _) hMu_pos.le
  have htri := abs_add3_le
    (cylRadialComp u r θ z * cylPartialR g r θ z)
    (cylSwirlComp u r θ z * (r⁻¹ * cylPartialTheta g r θ z))
    (cylAxialComp u r θ z * cylPartialZ g r θ z)
  have hR_scale : Mu * Real.sqrt (gradNormSq3 u (cylPoint r θ z)) ≤
      Mu * R * Real.sqrt (gradNormSq3 u (cylPoint r θ z)) := by nlinarith
  linarith

private lemma abs_r_cylAdvection_swirl_le
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u)
    {Mu Mwu R r : ℝ} (hMu_pos : 0 < Mu) (hMwu_nn : 0 ≤ Mwu) (hR : 2 ≤ R) (hr : r ∈ Icc (R - 1) R)
    (hu_le : ∀ x, ‖u x‖ ≤ Mu)
    (hMwu : ∀ r : ℝ, 0 < r → ∀ θ z : ℝ, |r * cylRadialComp u r θ z| ≤ Mwu) (θ z : ℝ) :
    |r * cylRadialComp u r θ z * cylPartialR (cylSwirlComp u) r θ z +
      r * cylSwirlComp u r θ z *
        (r⁻¹ * (cylPartialTheta (cylSwirlComp u) r θ z + cylRadialComp u r θ z)) +
      r * cylAxialComp u r θ z * cylPartialZ (cylSwirlComp u) r θ z| ≤
      (Mwu + 2 * Mu) * R * Real.sqrt (gradNormSq3 u (cylPoint r θ z)) := by
  have hr_pos : 0 < r := by linarith [hr.1]
  have h1R : 1 ≤ R := by linarith
  have hgn : 0 ≤ Real.sqrt (gradNormSq3 u (cylPoint r θ z)) := Real.sqrt_nonneg _
  have hMwuG : 0 ≤ Mwu * Real.sqrt (gradNormSq3 u (cylPoint r θ z)) := mul_nonneg hMwu_nn hgn
  obtain ⟨_, huth_le, huz_le⟩ := abs_cylComps_le hMu_pos.le hu_le r θ z
  have ha1 : |r * cylRadialComp u r θ z * cylPartialR (cylSwirlComp u) r θ z| ≤
      Mwu * Real.sqrt (gradNormSq3 u (cylPoint r θ z)) := by
    rw [abs_mul]; exact mul_le_mul (hMwu r hr_pos θ z)
      (abs_cylPartialR_cylSwirlComp_le hu hr_pos θ z) (abs_nonneg _) hMwu_nn
  have ha2 : |r * cylSwirlComp u r θ z *
      (r⁻¹ * (cylPartialTheta (cylSwirlComp u) r θ z + cylRadialComp u r θ z))| ≤
      R * Mu * Real.sqrt (gradNormSq3 u (cylPoint r θ z)) := by
    rw [abs_mul, abs_mul, abs_of_pos hr_pos]
    exact mul_le_mul (mul_le_mul hr.2 huth_le (abs_nonneg _) (by linarith))
      (abs_inv_mul_cylPartialTheta_add_radial_le hu hr_pos θ z) (abs_nonneg _) (by positivity)
  have ha3 : |r * cylAxialComp u r θ z * cylPartialZ (cylSwirlComp u) r θ z| ≤
      R * Mu * Real.sqrt (gradNormSq3 u (cylPoint r θ z)) := by
    rw [abs_mul, abs_mul, abs_of_pos hr_pos]
    exact mul_le_mul (mul_le_mul hr.2 huz_le (abs_nonneg _) (by linarith))
      (abs_cylPartialZ_cylSwirlComp_le hu hr_pos θ z) (abs_nonneg _) (by positivity)
  have htri := abs_add3_le
    (r * cylRadialComp u r θ z * cylPartialR (cylSwirlComp u) r θ z)
    (r * cylSwirlComp u r θ z *
      (r⁻¹ * (cylPartialTheta (cylSwirlComp u) r θ z + cylRadialComp u r θ z)))
    (r * cylAxialComp u r θ z * cylPartialZ (cylSwirlComp u) r θ z)
  have hR_scale : Mwu * Real.sqrt (gradNormSq3 u (cylPoint r θ z)) ≤
      Mwu * R * Real.sqrt (gradNormSq3 u (cylPoint r θ z)) := by nlinarith
  linarith

private lemma annulusDirichletEnergy_piecesP
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (hb : ContDiff ℝ ∞ b) {R : ℝ} (hR : 2 ≤ R) :
    0 ≤ annulusDirichletEnergy u b R ∧
      Real.sqrt (boxIntP3 R (fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r)) ≤
        Real.sqrt (annulusDirichletEnergy u b R) ∧
      Real.sqrt (boxIntP3 R (fun r θ z ↦ gradNormSq3 b (cylPoint r θ z) * r)) ≤
        Real.sqrt (annulusDirichletEnergy u b R) := by
  rw [annulusDirichletEnergy_def, integral_slabAnnulus_eq_polar
    (F := fun x ↦ gradNormSq3 u x + gradNormSq3 b x)
    ((continuous_gradNormSq3P3 hu).add (continuous_gradNormSq3P3 hb)) hR]
  have hEu_cont : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
      gradNormSq3 u (cylPoint q.1.1 q.1.2 q.2) * q.1.1) :=
    ((continuous_gradNormSq3P3 hu).comp continuous_cylPoint3P3).mul continuous_fst1P
  have hEb_cont : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
      gradNormSq3 b (cylPoint q.1.1 q.1.2 q.2) * q.1.1) :=
    ((continuous_gradNormSq3P3 hb).comp continuous_cylPoint3P3).mul continuous_fst1P
  have hEu_int : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦
      gradNormSq3 u (cylPoint q.1.1 q.1.2 q.2) * q.1.1) (boxDomP3 R) volume :=
    hEu_cont.continuousOn.integrableOn_compact (isCompact_boxDomP3 R)
  have hEb_int : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦
      gradNormSq3 b (cylPoint q.1.1 q.1.2 q.2) * q.1.1) (boxDomP3 R) volume :=
    hEb_cont.continuousOn.integrableOn_compact (isCompact_boxDomP3 R)
  have hsum : (∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
      r * (gradNormSq3 u (cylPoint r θ z) + gradNormSq3 b (cylPoint r θ z))) =
      boxIntP3 R (fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r) +
        boxIntP3 R (fun r θ z ↦ gradNormSq3 b (cylPoint r θ z) * r) := by
    rw [← boxIntP3_add hR hEu_int hEb_int]
    exact boxIntP3_congr_on fun r _ θ _ z _ ↦ by ring
  have hEu_nn : 0 ≤ boxIntP3 R (fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r) := by
    rw [boxIntP3_eq_setIntegral hR hEu_int]
    exact setIntegral_nonneg (μ := volume) (isCompact_boxDomP3 R).measurableSet fun q hq ↦
      mul_nonneg (gradNormSq3_nonneg u _) (by linarith [hq.1.1.1])
  have hEb_nn : 0 ≤ boxIntP3 R (fun r θ z ↦ gradNormSq3 b (cylPoint r θ z) * r) := by
    rw [boxIntP3_eq_setIntegral hR hEb_int]
    exact setIntegral_nonneg (μ := volume) (isCompact_boxDomP3 R).measurableSet fun q hq ↦
      mul_nonneg (gradNormSq3_nonneg b _) (by linarith [hq.1.1.1])
  rw [hsum]
  exact ⟨by linarith, Real.sqrt_le_sqrt (by linarith), Real.sqrt_le_sqrt (by linarith)⟩

private lemma split_K31
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ ∞ u) (hb : ContDiff ℝ ∞ b) (hp : ContDiff ℝ ∞ p)
    (hmom : ∀ x, convective3 u u x + gradient3 p x - convective3 b b x - vecLaplacian3 u x = 0)
    {R B : ℝ} (hR : 2 ≤ R) {vr : ℝ → ℝ → ℝ → ℝ} (hvr : IsBoxSobolevField R vr (B ^ 2)) :
    boxIntP3 R (fun r θ z ↦ cylPartialR (fun ρ φ ζ ↦ p (cylPoint ρ φ ζ)) r θ z * vr r θ z) =
      boxIntP3 R (fun r θ z ↦ cylPartialR (cylPartialR (cylRadialComp u)) r θ z * vr r θ z) +
        boxIntP3 R (fun r θ z ↦
          cylPartialTheta (fun ρ φ ζ ↦ invReg1 ρ ^ 2 * cylPartialTheta (cylRadialComp u) ρ φ ζ)
            r θ z * vr r θ z) +
        boxIntP3 R (fun r θ z ↦ cylPartialZ (cylPartialZ (cylRadialComp u)) r θ z * vr r θ z) +
        boxIntP3 R (fun r θ z ↦
          (invReg1 r * cylPartialR (cylRadialComp u) r θ z -
            2 * invReg1 r ^ 2 * cylPartialTheta (cylSwirlComp u) r θ z +
            ((cylSwirlComp u r θ z) ^ 2 - (cylSwirlComp b r θ z) ^ 2) * invReg1 r -
            cylRadialComp u r θ z * invReg1 r ^ 2 -
            cylAdvectionReg u (cylRadialComp u) r θ z) * vr r θ z) +
        boxIntP3 R (fun r θ z ↦ cylAdvectionReg b (cylRadialComp b) r θ z * vr r θ z) := by
  obtain ⟨hur_cd, huth_cd, _⟩ := contDiff_cylCompP hu
  obtain ⟨hbr_cd, hbth_cd, _⟩ := contDiff_cylCompP hb
  have hinv_cd := contDiff_invReg1.comp (contDiff_fst1P.of_le (by simp))
  have hinv2_cd := hinv_cd.pow 2
  let G2 : ℝ → ℝ → ℝ → ℝ := fun r θ z ↦ invReg1 r ^ 2 * cylPartialTheta (cylRadialComp u) r θ z
  let Ru : ℝ → ℝ → ℝ → ℝ := fun r θ z ↦
    invReg1 r * cylPartialR (cylRadialComp u) r θ z -
      2 * invReg1 r ^ 2 * cylPartialTheta (cylSwirlComp u) r θ z +
      ((cylSwirlComp u r θ z) ^ 2 - (cylSwirlComp b r θ z) ^ 2) * invReg1 r -
      cylRadialComp u r θ z * invReg1 r ^ 2 - cylAdvectionReg u (cylRadialComp u) r θ z
  have hG2_th : ∀ r θ z, cylPartialTheta G2 r θ z =
      invReg1 r ^ 2 * cylPartialTheta (cylPartialTheta (cylRadialComp u)) r θ z := fun r θ z ↦ by
    dsimp only [G2, cylPartialTheta_def]; rw [deriv_const_mul]
    exact ((contDiff_cylPartialTheta hur_cd).comp
      ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)).differentiable (by simp) θ
  have hG2_th_cont : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ cylPartialTheta G2 q.1.1 q.1.2 q.2) := by
    rw [show (fun q : (ℝ × ℝ) × ℝ ↦ cylPartialTheta G2 q.1.1 q.1.2 q.2) =
      fun q ↦ invReg1 q.1.1 ^ 2 *
        cylPartialTheta (cylPartialTheta (cylRadialComp u)) q.1.1 q.1.2 q.2 from
      funext fun q ↦ hG2_th q.1.1 q.1.2 q.2]
    exact hinv2_cd.continuous.mul
      (contDiff_cylPartialTheta (contDiff_cylPartialTheta hur_cd)).continuous
  have hRu_cont : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ Ru q.1.1 q.1.2 q.2) :=
    ((((hinv_cd.continuous.mul (contDiff_cylPartialR hur_cd).continuous).sub
      ((continuous_const.mul hinv2_cd.continuous).mul
        (contDiff_cylPartialTheta huth_cd).continuous)).add
      (((huth_cd.continuous.pow 2).sub (hbth_cd.continuous.pow 2)).mul hinv_cd.continuous)).sub
      (hur_cd.continuous.mul hinv2_cd.continuous)).sub (continuous_cylAdvectionReg hu hur_cd)
  change _ = boxIntP3 R (fun r θ z ↦ cylPartialR (cylPartialR (cylRadialComp u)) r θ z * vr r θ z) +
    boxIntP3 R (fun r θ z ↦ cylPartialTheta G2 r θ z * vr r θ z) +
    boxIntP3 R (fun r θ z ↦ cylPartialZ (cylPartialZ (cylRadialComp u)) r θ z * vr r θ z) +
    boxIntP3 R (fun r θ z ↦ Ru r θ z * vr r θ z) +
    boxIntP3 R (fun r θ z ↦ cylAdvectionReg b (cylRadialComp b) r θ z * vr r θ z)
  rw [← boxIntP3_add5 hR
    (integrableOn_cont_mul_w_boxDomP3 R
      (contDiff_cylPartialR (contDiff_cylPartialR hur_cd)).continuous hvr.1 hvr.2.1)
    (integrableOn_cont_mul_w_boxDomP3 R hG2_th_cont hvr.1 hvr.2.1)
    (integrableOn_cont_mul_w_boxDomP3 R
      (contDiff_cylPartialZ (contDiff_cylPartialZ hur_cd)).continuous hvr.1 hvr.2.1)
    (integrableOn_cont_mul_w_boxDomP3 R hRu_cont hvr.1 hvr.2.1)
    (integrableOn_cont_mul_w_boxDomP3 R (continuous_cylAdvectionReg hb hbr_cd) hvr.1 hvr.2.1)]
  refine boxIntP3_congr_on fun r hr θ _ z _ ↦ ?_
  have hr1 : 1 ≤ r := by linarith [hr.1]
  have hmom_r := cyl_momentum_radial hu hb hp hmom (by linarith : 0 < r) θ z
  have hp_r : cylPartialR (fun ρ φ ζ ↦ p (cylPoint ρ φ ζ)) r θ z =
      deriv (fun ρ ↦ p (cylPoint ρ θ z)) r := rfl
  rw [hp_r, hG2_th]; dsimp only [Ru]
  rw [cylAdvectionReg_eq_of_one_le u (cylRadialComp u) hr1,
    cylAdvectionReg_eq_of_one_le b (cylRadialComp b) hr1, invReg1_eq_inv hr1]
  simp only [cylLaplacian_def] at hmom_r
  linear_combination hmom_r * vr r θ z

private lemma bound_K31
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ ∞ u) (hb : ContDiff ℝ ∞ b) (hp : ContDiff ℝ ∞ p)
    (hmom : ∀ x, convective3 u u x + gradient3 p x - convective3 b b x - vecLaplacian3 u x = 0)
    {Mu Mb B : ℝ} (hMu_pos : 0 < Mu) (hMb_pos : 0 < Mb) (hB : 0 ≤ B)
    (hu_le : ∀ x, ‖u x‖ ≤ Mu) (hb_le : ∀ x, ‖b x‖ ≤ Mb)
    {R : ℝ} (hR : 2 ≤ R)
    {vr dr_vr dθ_vr dz_vr : ℝ → ℝ → ℝ → ℝ}
    (hvr : IsBoxSobolevField R vr (B ^ 2)) (hdr : IsBoxSobolevField R dr_vr (B ^ 2))
    (hdθ : IsBoxSobolevField R dθ_vr (B ^ 2)) (hdz : IsBoxSobolevField R dz_vr (B ^ 2))
    (hibp : HasBoxIBP R vr dr_vr dθ_vr dz_vr) :
    |boxIntP3 R (fun r θ z ↦
      cylPartialR (fun ρ φ ζ ↦ p (cylPoint ρ φ ζ)) r θ z * vr r θ z)| ≤
      ((7 + 3 * Mu + 3 * Mb) * Real.sqrt 2 * B) *
        R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R) +
      ((12 * Mu + 2 * (Mu ^ 2 + Mb ^ 2) + 2 * Mu ^ 2 + 2 * Mb ^ 2) *
        Real.sqrt (2 * Real.pi) * B) * R⁻¹ := by
  have hR_pos : 0 < R := by linarith
  obtain ⟨_, hEu_le, hEb_le⟩ := annulusDirichletEnergy_piecesP hu hb hR
  obtain ⟨hur_cd, huth_cd, _⟩ := contDiff_cylCompP hu
  obtain ⟨hbr_cd, hbth_cd, _⟩ := contDiff_cylCompP hb
  have hinv_cd := contDiff_invReg1.comp (contDiff_fst1P.of_le (by simp))
  have hinv2_cd := hinv_cd.pow 2
  let G1 : ℝ → ℝ → ℝ → ℝ := fun r θ z ↦ cylPartialR (cylRadialComp u) r θ z
  let G2 : ℝ → ℝ → ℝ → ℝ := fun r θ z ↦ invReg1 r ^ 2 * cylPartialTheta (cylRadialComp u) r θ z
  let G3 : ℝ → ℝ → ℝ → ℝ := fun r θ z ↦ cylPartialZ (cylRadialComp u) r θ z
  let Ru : ℝ → ℝ → ℝ → ℝ := fun r θ z ↦
    invReg1 r * cylPartialR (cylRadialComp u) r θ z -
      2 * invReg1 r ^ 2 * cylPartialTheta (cylSwirlComp u) r θ z +
      ((cylSwirlComp u r θ z) ^ 2 - (cylSwirlComp b r θ z) ^ 2) * invReg1 r -
      cylRadialComp u r θ z * invReg1 r ^ 2 - cylAdvectionReg u (cylRadialComp u) r θ z
  let Rb : ℝ → ℝ → ℝ → ℝ := fun r θ z ↦ cylAdvectionReg b (cylRadialComp b) r θ z
  have hG1_cd : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ G1 q.1.1 q.1.2 q.2) :=
    (contDiff_cylPartialR hur_cd).of_le (by simp)
  have hG2_cd : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ G2 q.1.1 q.1.2 q.2) :=
    hinv2_cd.mul ((contDiff_cylPartialTheta hur_cd).of_le (by simp))
  have hG3_cd : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ G3 q.1.1 q.1.2 q.2) :=
    (contDiff_cylPartialZ hur_cd).of_le (by simp)
  have hRu_cont : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ Ru q.1.1 q.1.2 q.2) :=
    ((((hinv_cd.continuous.mul (contDiff_cylPartialR hur_cd).continuous).sub
      ((continuous_const.mul hinv2_cd.continuous).mul
        (contDiff_cylPartialTheta huth_cd).continuous)).add
      (((huth_cd.continuous.pow 2).sub (hbth_cd.continuous.pow 2)).mul hinv_cd.continuous)).sub
      (hur_cd.continuous.mul hinv2_cd.continuous)).sub (continuous_cylAdvectionReg hu hur_cd)
  have hRb_cont : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ Rb q.1.1 q.1.2 q.2) :=
    continuous_cylAdvectionReg hb hbr_cd
  have h2inv_le_one : 2 * R⁻¹ ≤ 1 := by
    have : R * R⁻¹ = 1 := mul_inv_cancel₀ hR_pos.ne'; nlinarith
  have hb1 := abs_boxIntP_gradComp_mul_le hu hR hB (contDiff_cylPartialR hur_cd).continuous
    hdr hEu_le fun r hr θ _ z _ ↦ abs_cylPartialR_cylRadialComp_le hu (by linarith [hr.1]) θ z
  have hG2_cont : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ G2 q.1.1 q.1.2 q.2) :=
    hinv2_cd.continuous.mul (contDiff_cylPartialTheta hur_cd).continuous
  have hb2 := abs_boxIntP3_mul_le_of_linear_R_invR (H := G2) hR (by positivity : 0 ≤ (2 : ℝ))
    (by positivity : 0 ≤ 2 * Mu) hB hG2_cont
    ((continuous_gradNormSq3P3 hu).comp continuous_cylPoint3P3)
    hdθ (fun _ _ _ _ _ _ ↦ gradNormSq3_nonneg u _) hEu_le
    fun r hr θ _ z _ ↦ by
      have hr1 : 1 ≤ r := by linarith [hr.1]
      have hr_pos : 0 < r := by linarith
      have hth := abs_inv_mul_cylPartialTheta_cylRadialComp_le hu hMu_pos.le hu_le hR hr θ z
      have hi := inv_le_two_mul_inv_of_mem_Icc hR hr
      have hgn : 0 ≤ Real.sqrt (gradNormSq3 u (cylPoint r θ z)) := Real.sqrt_nonneg _
      change |invReg1 r ^ 2 * cylPartialTheta (cylRadialComp u) r θ z| ≤ _
      rw [invReg1_eq_inv hr1, sq, mul_assoc, abs_mul, abs_of_pos (inv_pos.mpr hr_pos)]
      have hstep : r⁻¹ * |r⁻¹ * cylPartialTheta (cylRadialComp u) r θ z| ≤
          (2 * R⁻¹) * (Real.sqrt (gradNormSq3 u (cylPoint r θ z)) + (2 * Mu) * R⁻¹) :=
        mul_le_mul hi hth (abs_nonneg _) (by positivity)
      have hstep2 : (2 * R⁻¹) * Real.sqrt (gradNormSq3 u (cylPoint r θ z)) ≤
          2 * R * Real.sqrt (gradNormSq3 u (cylPoint r θ z)) := by nlinarith
      have hstep3 : (2 * R⁻¹) * ((2 * Mu) * R⁻¹) ≤ (2 * Mu) * R⁻¹ := by
        have : (2 * R⁻¹) * ((2 * Mu) * R⁻¹) = ((2 * Mu) * R⁻¹) * (2 * R⁻¹) := by ring
        nlinarith [show 0 ≤ (2 * Mu) * R⁻¹ by positivity]
      linarith
  have hb3 := abs_boxIntP_gradComp_mul_le hu hR hB (contDiff_cylPartialZ hur_cd).continuous
    hdz hEu_le fun r hr θ _ z _ ↦ abs_cylPartialZ_cylRadialComp_le hu (by linarith [hr.1]) θ z
  have hb4 := abs_boxIntP3_mul_le_of_linear_R_invR (H := Ru) hR (by positivity : 0 ≤ 3 + 3 * Mu)
    (by positivity : 0 ≤ 6 * Mu + 2 * (Mu ^ 2 + Mb ^ 2) + 2 * Mu ^ 2) hB
    hRu_cont ((continuous_gradNormSq3P3 hu).comp continuous_cylPoint3P3)
    hvr (fun _ _ _ _ _ _ ↦ gradNormSq3_nonneg u _) hEu_le
    fun r hr θ _ z _ ↦ by
      have hr1 : 1 ≤ r := by linarith [hr.1]
      have hr_pos : 0 < r := by linarith
      have hi := inv_le_two_mul_inv_of_mem_Icc hR hr
      have hgn : 0 ≤ Real.sqrt (gradNormSq3 u (cylPoint r θ z)) := Real.sqrt_nonneg _
      obtain ⟨hur_le, _, _⟩ := abs_cylComps_le hMu_pos.le hu_le r θ z
      obtain ⟨_, hbth_le, _⟩ := abs_cylComps_le hMb_pos.le hb_le r θ z
      have hdth_uth := abs_inv_mul_cylPartialTheta_cylSwirlComp_le hu hMu_pos.le hu_le hR hr θ z
      dsimp only [Ru]; rw [invReg1_eq_inv hr1]
      have ht1 : |r⁻¹ * cylPartialR (cylRadialComp u) r θ z| ≤
          Real.sqrt (gradNormSq3 u (cylPoint r θ z)) := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hr_pos)]
        nlinarith [abs_cylPartialR_cylRadialComp_le hu hr_pos θ z,
          abs_nonneg (cylPartialR (cylRadialComp u) r θ z)]
      have ht2 : |2 * r⁻¹ ^ 2 * cylPartialTheta (cylSwirlComp u) r θ z| ≤
          2 * Real.sqrt (gradNormSq3 u (cylPoint r θ z)) + (4 * Mu) * R⁻¹ := by
        rw [show 2 * r⁻¹ ^ 2 * cylPartialTheta (cylSwirlComp u) r θ z =
          (2 * r⁻¹) * (r⁻¹ * cylPartialTheta (cylSwirlComp u) r θ z) by ring,
          abs_mul, abs_of_pos (by positivity : 0 < 2 * r⁻¹)]
        have hmul : (2 * r⁻¹) * |r⁻¹ * cylPartialTheta (cylSwirlComp u) r θ z| ≤
            (4 * R⁻¹) * (Real.sqrt (gradNormSq3 u (cylPoint r θ z)) + (2 * Mu) * R⁻¹) :=
          mul_le_mul (by linarith) hdth_uth (abs_nonneg _) (by positivity)
        have h1 : (4 * R⁻¹) * Real.sqrt (gradNormSq3 u (cylPoint r θ z)) ≤
            2 * Real.sqrt (gradNormSq3 u (cylPoint r θ z)) := by nlinarith
        have h2 : (4 * R⁻¹) * ((2 * Mu) * R⁻¹) ≤ (4 * Mu) * R⁻¹ := by
          have : (4 * R⁻¹) * ((2 * Mu) * R⁻¹) = ((4 * Mu) * R⁻¹) * (2 * R⁻¹) := by ring
          nlinarith [show 0 ≤ (4 * Mu) * R⁻¹ by positivity]
        linarith
      have ht3 : |((cylSwirlComp u r θ z) ^ 2 - (cylSwirlComp b r θ z) ^ 2) * r⁻¹| ≤
          (2 * (Mu ^ 2 + Mb ^ 2)) * R⁻¹ := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hr_pos)]
        have hdiff : |(cylSwirlComp u r θ z) ^ 2 - (cylSwirlComp b r θ z) ^ 2| ≤
            Mu ^ 2 + Mb ^ 2 := by
          calc _ ≤ |(cylSwirlComp u r θ z) ^ 2| + |(cylSwirlComp b r θ z) ^ 2| := abs_sub _ _
            _ = |cylSwirlComp u r θ z| ^ 2 + |cylSwirlComp b r θ z| ^ 2 := by
                rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _), sq_abs, sq_abs]
            _ ≤ Mu ^ 2 + Mb ^ 2 := by gcongr
        calc _ ≤ (Mu ^ 2 + Mb ^ 2) * (2 * R⁻¹) := by gcongr
          _ = _ := by ring
      have ht4 : |cylRadialComp u r θ z * r⁻¹ ^ 2| ≤ (2 * Mu) * R⁻¹ := by
        rw [abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hr_pos)]
        calc |cylRadialComp u r θ z| * r⁻¹ ^ 2 ≤ Mu * (2 * R⁻¹) ^ 2 := by gcongr
          _ = ((2 * Mu) * R⁻¹) * (2 * R⁻¹) := by ring
          _ ≤ (2 * Mu) * R⁻¹ := by nlinarith [show 0 ≤ (2 * Mu) * R⁻¹ by positivity]
      have ht5 := abs_cylAdvectionReg_le_of_grad_le hMu_pos hR hr hu_le
        (abs_cylPartialR_cylRadialComp_le hu hr_pos θ z)
        (abs_inv_mul_cylPartialTheta_cylRadialComp_le hu hMu_pos.le hu_le hR hr θ z)
        (abs_cylPartialZ_cylRadialComp_le hu hr_pos θ z)
      have hsq_mu : Mu * (2 * Mu) * R⁻¹ = 2 * Mu ^ 2 * R⁻¹ := by ring
      calc _ ≤ |r⁻¹ * cylPartialR (cylRadialComp u) r θ z -
              2 * r⁻¹ ^ 2 * cylPartialTheta (cylSwirlComp u) r θ z +
              ((cylSwirlComp u r θ z) ^ 2 - (cylSwirlComp b r θ z) ^ 2) * r⁻¹ -
              cylRadialComp u r θ z * r⁻¹ ^ 2| + |cylAdvectionReg u (cylRadialComp u) r θ z| :=
            abs_sub _ _
        _ ≤ |r⁻¹ * cylPartialR (cylRadialComp u) r θ z -
              2 * r⁻¹ ^ 2 * cylPartialTheta (cylSwirlComp u) r θ z +
              ((cylSwirlComp u r θ z) ^ 2 - (cylSwirlComp b r θ z) ^ 2) * r⁻¹| +
              |cylRadialComp u r θ z * r⁻¹ ^ 2| + |cylAdvectionReg u (cylRadialComp u) r θ z| := by
            gcongr; exact abs_sub _ _
        _ ≤ |r⁻¹ * cylPartialR (cylRadialComp u) r θ z -
              2 * r⁻¹ ^ 2 * cylPartialTheta (cylSwirlComp u) r θ z| +
              |((cylSwirlComp u r θ z) ^ 2 - (cylSwirlComp b r θ z) ^ 2) * r⁻¹| +
              |cylRadialComp u r θ z * r⁻¹ ^ 2| + |cylAdvectionReg u (cylRadialComp u) r θ z| := by
            gcongr; exact abs_add_le _ _
        _ ≤ |r⁻¹ * cylPartialR (cylRadialComp u) r θ z| +
              |2 * r⁻¹ ^ 2 * cylPartialTheta (cylSwirlComp u) r θ z| +
              |((cylSwirlComp u r θ z) ^ 2 - (cylSwirlComp b r θ z) ^ 2) * r⁻¹| +
              |cylRadialComp u r θ z * r⁻¹ ^ 2| + |cylAdvectionReg u (cylRadialComp u) r θ z| := by
            gcongr; exact abs_sub _ _
        _ ≤ _ := by
            have hR_sqrt : Real.sqrt (gradNormSq3 u (cylPoint r θ z)) ≤
                R * Real.sqrt (gradNormSq3 u (cylPoint r θ z)) :=
              le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith)
            linarith
  have hb5 := abs_boxIntP3_mul_le_of_linear_R_invR (H := Rb) hR (by positivity : 0 ≤ 3 * Mb)
    (by positivity : 0 ≤ 2 * Mb ^ 2) hB
    hRb_cont ((continuous_gradNormSq3P3 hb).comp continuous_cylPoint3P3)
    hvr (fun _ _ _ _ _ _ ↦ gradNormSq3_nonneg b _) hEb_le
    fun r hr θ _ z _ ↦ by
      have hr_pos : 0 < r := by linarith [hr.1]
      have h5 := abs_cylAdvectionReg_le_of_grad_le hMb_pos hR hr hb_le
        (abs_cylPartialR_cylRadialComp_le hb hr_pos θ z)
        (abs_inv_mul_cylPartialTheta_cylRadialComp_le hb hMb_pos.le hb_le hR hr θ z)
        (abs_cylPartialZ_cylRadialComp_le hb hr_pos θ z)
      dsimp only [Rb]; linarith
  have hall := abs_boxIntP_ibp5_le hG1_cd hG2_cd hG3_cd hibp
    (split_K31 hu hb hp hmom hR hvr) hb1 hb2 hb3 hb4 hb5
  have h1 : 0 ≤ (4 * Mu) * Real.sqrt (2 * Real.pi) * B * R⁻¹ := by positivity
  have hid : ((1 * Real.sqrt 2 * B) + (2 * Real.sqrt 2 * B) + (1 * Real.sqrt 2 * B) +
      ((3 + 3 * Mu) * Real.sqrt 2 * B) + ((3 * Mb) * Real.sqrt 2 * B)) *
      (R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R)) +
      (0 + (2 * Mu * Real.sqrt (2 * Real.pi) * B) + 0 +
        ((6 * Mu + 2 * (Mu ^ 2 + Mb ^ 2) + 2 * Mu ^ 2) * Real.sqrt (2 * Real.pi) * B) +
        ((2 * Mb ^ 2) * Real.sqrt (2 * Real.pi) * B)) * R⁻¹ +
      (4 * Mu) * Real.sqrt (2 * Real.pi) * B * R⁻¹ =
      ((7 + 3 * Mu + 3 * Mb) * Real.sqrt 2 * B) *
        R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R) +
      ((12 * Mu + 2 * (Mu ^ 2 + Mb ^ 2) + 2 * Mu ^ 2 + 2 * Mb ^ 2) *
        Real.sqrt (2 * Real.pi) * B) * R⁻¹ := by ring
  linarith

private lemma split_K32
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ ∞ u) (hb : ContDiff ℝ ∞ b) (hp : ContDiff ℝ ∞ p)
    (hmom : ∀ x, convective3 u u x + gradient3 p x - convective3 b b x - vecLaplacian3 u x = 0)
    {R B : ℝ} (hR : 2 ≤ R) {vθ : ℝ → ℝ → ℝ → ℝ} (hvθ : IsBoxSobolevField R vθ (B ^ 2)) :
    boxIntP3 R (fun r θ z ↦ cylPartialTheta (fun ρ φ ζ ↦ p (cylPoint ρ φ ζ)) r θ z * vθ r θ z) =
      boxIntP3 R (fun r θ z ↦
        cylPartialR (fun ρ φ ζ ↦ ρ * cylPartialR (cylSwirlComp u) ρ φ ζ) r θ z * vθ r θ z) +
      boxIntP3 R (fun r θ z ↦
        cylPartialTheta (fun ρ φ ζ ↦ invReg1 ρ * cylPartialTheta (cylSwirlComp u) ρ φ ζ)
          r θ z * vθ r θ z) +
      boxIntP3 R (fun r θ z ↦
        cylPartialZ (fun ρ φ ζ ↦ ρ * cylPartialZ (cylSwirlComp u) ρ φ ζ) r θ z * vθ r θ z) +
      boxIntP3 R (fun r θ z ↦
        (-(invReg1 r * cylSwirlComp u r θ z -
            2 * invReg1 r * cylPartialTheta (cylRadialComp u) r θ z) -
          (r * cylRadialComp u r θ z * cylPartialR (cylSwirlComp u) r θ z +
            r * cylSwirlComp u r θ z *
              (invReg1 r * (cylPartialTheta (cylSwirlComp u) r θ z + cylRadialComp u r θ z)) +
            r * cylAxialComp u r θ z * cylPartialZ (cylSwirlComp u) r θ z)) * vθ r θ z) +
      boxIntP3 R (fun r θ z ↦
        (r * cylRadialComp b r θ z * cylPartialR (cylSwirlComp b) r θ z +
          r * cylSwirlComp b r θ z *
            (invReg1 r * (cylPartialTheta (cylSwirlComp b) r θ z + cylRadialComp b r θ z)) +
          r * cylAxialComp b r θ z * cylPartialZ (cylSwirlComp b) r θ z) * vθ r θ z) := by
  obtain ⟨hur_cd, huth_cd, huz_cd⟩ := contDiff_cylCompP hu
  obtain ⟨hbr_cd, hbth_cd, hbz_cd⟩ := contDiff_cylCompP hb
  have hinv_cd := contDiff_invReg1.comp (contDiff_fst1P.of_le (by simp))
  let G1 : ℝ → ℝ → ℝ → ℝ := fun r θ z ↦ r * cylPartialR (cylSwirlComp u) r θ z
  let G2 : ℝ → ℝ → ℝ → ℝ := fun r θ z ↦ invReg1 r * cylPartialTheta (cylSwirlComp u) r θ z
  let G3 : ℝ → ℝ → ℝ → ℝ := fun r θ z ↦ r * cylPartialZ (cylSwirlComp u) r θ z
  let Ru : ℝ → ℝ → ℝ → ℝ := fun r θ z ↦
    -(invReg1 r * cylSwirlComp u r θ z -
        2 * invReg1 r * cylPartialTheta (cylRadialComp u) r θ z) -
      (r * cylRadialComp u r θ z * cylPartialR (cylSwirlComp u) r θ z +
        r * cylSwirlComp u r θ z *
          (invReg1 r * (cylPartialTheta (cylSwirlComp u) r θ z + cylRadialComp u r θ z)) +
        r * cylAxialComp u r θ z * cylPartialZ (cylSwirlComp u) r θ z)
  let Rb : ℝ → ℝ → ℝ → ℝ := fun r θ z ↦
    r * cylRadialComp b r θ z * cylPartialR (cylSwirlComp b) r θ z +
      r * cylSwirlComp b r θ z *
        (invReg1 r * (cylPartialTheta (cylSwirlComp b) r θ z + cylRadialComp b r θ z)) +
      r * cylAxialComp b r θ z * cylPartialZ (cylSwirlComp b) r θ z
  have hG1_r : ∀ r θ z, cylPartialR G1 r θ z =
      cylPartialR (cylSwirlComp u) r θ z +
        r * cylPartialR (cylPartialR (cylSwirlComp u)) r θ z := fun r θ z ↦ by
    have hd : DifferentiableAt ℝ (fun ρ ↦ cylPartialR (cylSwirlComp u) ρ θ z) r :=
      ((contDiff_cylPartialR huth_cd).comp
        ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)).differentiable (by simp) r
    change deriv (fun ρ ↦ id ρ * cylPartialR (cylSwirlComp u) ρ θ z) r =
      cylPartialR (cylSwirlComp u) r θ z + r * deriv (fun ρ ↦ cylPartialR (cylSwirlComp u) ρ θ z) r
    rw [deriv_fun_mul differentiableAt_id hd, deriv_id r, id_eq, one_mul]
  have hG2_th : ∀ r θ z, cylPartialTheta G2 r θ z =
      invReg1 r * cylPartialTheta (cylPartialTheta (cylSwirlComp u)) r θ z := fun r θ z ↦ by
    dsimp only [G2, cylPartialTheta_def]; rw [deriv_const_mul]
    exact ((contDiff_cylPartialTheta huth_cd).comp
      ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)).differentiable (by simp) θ
  have hG3_z : ∀ r θ z, cylPartialZ G3 r θ z =
      r * cylPartialZ (cylPartialZ (cylSwirlComp u)) r θ z := fun r θ z ↦ by
    dsimp only [G3, cylPartialZ_def]; rw [deriv_const_mul]
    exact ((contDiff_cylPartialZ huth_cd).comp
      ((contDiff_const.prodMk contDiff_const).prodMk contDiff_id)).differentiable (by simp) z
  have hG1_r_cont : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ cylPartialR G1 q.1.1 q.1.2 q.2) := by
    rw [show (fun q : (ℝ × ℝ) × ℝ ↦ cylPartialR G1 q.1.1 q.1.2 q.2) =
      fun q ↦ cylPartialR (cylSwirlComp u) q.1.1 q.1.2 q.2 +
        q.1.1 * cylPartialR (cylPartialR (cylSwirlComp u)) q.1.1 q.1.2 q.2 from
      funext fun q ↦ hG1_r q.1.1 q.1.2 q.2]
    exact (contDiff_cylPartialR huth_cd).continuous.add
      (continuous_fst1P.mul (contDiff_cylPartialR (contDiff_cylPartialR huth_cd)).continuous)
  have hG2_th_cont : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ cylPartialTheta G2 q.1.1 q.1.2 q.2) := by
    rw [show (fun q : (ℝ × ℝ) × ℝ ↦ cylPartialTheta G2 q.1.1 q.1.2 q.2) =
      fun q ↦ invReg1 q.1.1 *
        cylPartialTheta (cylPartialTheta (cylSwirlComp u)) q.1.1 q.1.2 q.2 from
      funext fun q ↦ hG2_th q.1.1 q.1.2 q.2]
    exact hinv_cd.continuous.mul
      (contDiff_cylPartialTheta (contDiff_cylPartialTheta huth_cd)).continuous
  have hG3_z_cont : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ cylPartialZ G3 q.1.1 q.1.2 q.2) := by
    rw [show (fun q : (ℝ × ℝ) × ℝ ↦ cylPartialZ G3 q.1.1 q.1.2 q.2) =
      fun q ↦ q.1.1 * cylPartialZ (cylPartialZ (cylSwirlComp u)) q.1.1 q.1.2 q.2 from
      funext fun q ↦ hG3_z q.1.1 q.1.2 q.2]
    exact continuous_fst1P.mul (contDiff_cylPartialZ (contDiff_cylPartialZ huth_cd)).continuous
  have hRu_cont : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ Ru q.1.1 q.1.2 q.2) :=
    (((hinv_cd.continuous.mul huth_cd.continuous).sub
      ((continuous_const.mul hinv_cd.continuous).mul
        (contDiff_cylPartialTheta hur_cd).continuous)).neg).sub
      (((continuous_fst1P.mul hur_cd.continuous).mul (contDiff_cylPartialR huth_cd).continuous).add
        ((continuous_fst1P.mul huth_cd.continuous).mul
          (hinv_cd.continuous.mul
            ((contDiff_cylPartialTheta huth_cd).continuous.add hur_cd.continuous))) |>.add
        ((continuous_fst1P.mul huz_cd.continuous).mul (contDiff_cylPartialZ huth_cd).continuous))
  have hRb_cont : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ Rb q.1.1 q.1.2 q.2) :=
    (((continuous_fst1P.mul hbr_cd.continuous).mul (contDiff_cylPartialR hbth_cd).continuous).add
      ((continuous_fst1P.mul hbth_cd.continuous).mul
        (hinv_cd.continuous.mul
          ((contDiff_cylPartialTheta hbth_cd).continuous.add hbr_cd.continuous)))).add
      ((continuous_fst1P.mul hbz_cd.continuous).mul (contDiff_cylPartialZ hbth_cd).continuous)
  change _ = boxIntP3 R (fun r θ z ↦ cylPartialR G1 r θ z * vθ r θ z) +
    boxIntP3 R (fun r θ z ↦ cylPartialTheta G2 r θ z * vθ r θ z) +
    boxIntP3 R (fun r θ z ↦ cylPartialZ G3 r θ z * vθ r θ z) +
    boxIntP3 R (fun r θ z ↦ Ru r θ z * vθ r θ z) +
    boxIntP3 R (fun r θ z ↦ Rb r θ z * vθ r θ z)
  rw [← boxIntP3_add5 hR
    (integrableOn_cont_mul_w_boxDomP3 R hG1_r_cont hvθ.1 hvθ.2.1)
    (integrableOn_cont_mul_w_boxDomP3 R hG2_th_cont hvθ.1 hvθ.2.1)
    (integrableOn_cont_mul_w_boxDomP3 R hG3_z_cont hvθ.1 hvθ.2.1)
    (integrableOn_cont_mul_w_boxDomP3 R hRu_cont hvθ.1 hvθ.2.1)
    (integrableOn_cont_mul_w_boxDomP3 R hRb_cont hvθ.1 hvθ.2.1)]
  refine boxIntP3_congr_on fun r hr θ _ z _ ↦ ?_
  have hr1 : 1 ≤ r := by linarith [hr.1]
  have hr_pos : 0 < r := by linarith
  have hmom_th := cyl_momentum_swirl hu hb hp hmom hr_pos θ z
  have hp_th : cylPartialTheta (fun ρ φ ζ ↦ p (cylPoint ρ φ ζ)) r θ z =
      deriv (fun φ ↦ p (cylPoint r φ z)) θ := rfl
  rw [hp_th, hG1_r, hG2_th, hG3_z]; dsimp only [Ru, Rb]; rw [invReg1_eq_inv hr1]
  have hadv_u : r * cylAdvection u (cylSwirlComp u) r θ z +
      cylRadialComp u r θ z * cylSwirlComp u r θ z =
      r * cylRadialComp u r θ z * cylPartialR (cylSwirlComp u) r θ z +
      r * cylSwirlComp u r θ z *
        (r⁻¹ * (cylPartialTheta (cylSwirlComp u) r θ z + cylRadialComp u r θ z)) +
      r * cylAxialComp u r θ z * cylPartialZ (cylSwirlComp u) r θ z := by
    simp only [cylAdvection_def]; field_simp [hr_pos.ne']; ring
  have hadv_b : r * cylAdvection b (cylSwirlComp b) r θ z +
      cylRadialComp b r θ z * cylSwirlComp b r θ z =
      r * cylRadialComp b r θ z * cylPartialR (cylSwirlComp b) r θ z +
      r * cylSwirlComp b r θ z *
        (r⁻¹ * (cylPartialTheta (cylSwirlComp b) r θ z + cylRadialComp b r θ z)) +
      r * cylAxialComp b r θ z * cylPartialZ (cylSwirlComp b) r θ z := by
    simp only [cylAdvection_def]; field_simp [hr_pos.ne']; ring
  simp only [cylLaplacian_def] at hmom_th
  have hscaled : r * ((cylAdvection u (cylSwirlComp u) r θ z +
      cylSwirlComp u r θ z * cylRadialComp u r θ z / r -
      2 / r ^ 2 * cylPartialTheta (cylRadialComp u) r θ z +
      r⁻¹ * deriv (fun φ ↦ p (cylPoint r φ z)) θ) -
      (cylAdvection b (cylSwirlComp b) r θ z +
        cylRadialComp b r θ z * cylSwirlComp b r θ z / r +
        (cylPartialR (cylPartialR (cylSwirlComp u)) r θ z +
          r⁻¹ * cylPartialR (cylSwirlComp u) r θ z +
          r⁻¹ ^ 2 * cylPartialTheta (cylPartialTheta (cylSwirlComp u)) r θ z +
          cylPartialZ (cylPartialZ (cylSwirlComp u)) r θ z -
          cylSwirlComp u r θ z / r ^ 2))) = 0 := by rw [hmom_th, sub_self, mul_zero]
  have hdiv1 : r * (cylSwirlComp u r θ z * cylRadialComp u r θ z / r) =
      cylSwirlComp u r θ z * cylRadialComp u r θ z := by field_simp [hr_pos.ne']
  have hdiv2 : r * (cylRadialComp b r θ z * cylSwirlComp b r θ z / r) =
      cylRadialComp b r θ z * cylSwirlComp b r θ z := by field_simp [hr_pos.ne']
  have hdiv3 : r * (r⁻¹ * deriv (fun φ ↦ p (cylPoint r φ z)) θ) =
      deriv (fun φ ↦ p (cylPoint r φ z)) θ := by field_simp [hr_pos.ne']
  have hdiv4 : r * (r⁻¹ * cylPartialR (cylSwirlComp u) r θ z) =
      cylPartialR (cylSwirlComp u) r θ z := by field_simp [hr_pos.ne']
  have hdiv5 : r * (r⁻¹ ^ 2 * cylPartialTheta (cylPartialTheta (cylSwirlComp u)) r θ z) =
      r⁻¹ * cylPartialTheta (cylPartialTheta (cylSwirlComp u)) r θ z := by field_simp [hr_pos.ne']
  have hdiv6 : r * (cylSwirlComp u r θ z / r ^ 2) =
      r⁻¹ * cylSwirlComp u r θ z := by field_simp [hr_pos.ne']
  have hdiv7 : r * (2 / r ^ 2 * cylPartialTheta (cylRadialComp u) r θ z) =
      2 * r⁻¹ * cylPartialTheta (cylRadialComp u) r θ z := by field_simp [hr_pos.ne']
  linear_combination (hscaled - hdiv1 + hdiv2 - hdiv3 + hdiv4 + hdiv5 - hdiv6 + hdiv7 -
    hadv_u + hadv_b) * vθ r θ z

private lemma bound_K32
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ ∞ u) (hb : ContDiff ℝ ∞ b) (hp : ContDiff ℝ ∞ p)
    (hmom : ∀ x, convective3 u u x + gradient3 p x - convective3 b b x - vecLaplacian3 u x = 0)
    {Mu Mb Mwu Mwb B : ℝ} (hMu_pos : 0 < Mu) (hMb_pos : 0 < Mb)
    (hMwu_nn : 0 ≤ Mwu) (hMwb_nn : 0 ≤ Mwb) (hB : 0 ≤ B)
    (hu_le : ∀ x, ‖u x‖ ≤ Mu) (hb_le : ∀ x, ‖b x‖ ≤ Mb)
    (hMwu : ∀ r : ℝ, 0 < r → ∀ θ z : ℝ, |r * cylRadialComp u r θ z| ≤ Mwu)
    (hMwb : ∀ r : ℝ, 0 < r → ∀ θ z : ℝ, |r * cylRadialComp b r θ z| ≤ Mwb)
    {R : ℝ} (hR : 2 ≤ R)
    {vθ dr_vθ dθ_vθ dz_vθ : ℝ → ℝ → ℝ → ℝ}
    (hvθ : IsBoxSobolevField R vθ (B ^ 2)) (hdr : IsBoxSobolevField R dr_vθ (B ^ 2))
    (hdθ : IsBoxSobolevField R dθ_vθ (B ^ 2)) (hdz : IsBoxSobolevField R dz_vθ (B ^ 2))
    (hibp : HasBoxIBP R vθ dr_vθ dθ_vθ dz_vθ) :
    |boxIntP3 R (fun r θ z ↦
      cylPartialTheta (fun ρ φ ζ ↦ p (cylPoint ρ φ ζ)) r θ z * vθ r θ z)| ≤
      ((6 + Mwu + 2 * Mu + Mwb + 2 * Mb) * Real.sqrt 2 * B) *
        R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R) +
      ((4 * Mu) * Real.sqrt (2 * Real.pi) * B) * R⁻¹ := by
  obtain ⟨_, hEu_le, hEb_le⟩ := annulusDirichletEnergy_piecesP hu hb hR
  obtain ⟨hur_cd, huth_cd, huz_cd⟩ := contDiff_cylCompP hu
  obtain ⟨hbr_cd, hbth_cd, hbz_cd⟩ := contDiff_cylCompP hb
  have hinv_cd := contDiff_invReg1.comp (contDiff_fst1P.of_le (by simp))
  let G1 : ℝ → ℝ → ℝ → ℝ := fun r θ z ↦ r * cylPartialR (cylSwirlComp u) r θ z
  let G2 : ℝ → ℝ → ℝ → ℝ := fun r θ z ↦ invReg1 r * cylPartialTheta (cylSwirlComp u) r θ z
  let G3 : ℝ → ℝ → ℝ → ℝ := fun r θ z ↦ r * cylPartialZ (cylSwirlComp u) r θ z
  let Ru : ℝ → ℝ → ℝ → ℝ := fun r θ z ↦
    -(invReg1 r * cylSwirlComp u r θ z -
        2 * invReg1 r * cylPartialTheta (cylRadialComp u) r θ z) -
      (r * cylRadialComp u r θ z * cylPartialR (cylSwirlComp u) r θ z +
        r * cylSwirlComp u r θ z *
          (invReg1 r * (cylPartialTheta (cylSwirlComp u) r θ z + cylRadialComp u r θ z)) +
        r * cylAxialComp u r θ z * cylPartialZ (cylSwirlComp u) r θ z)
  let Rb : ℝ → ℝ → ℝ → ℝ := fun r θ z ↦
    r * cylRadialComp b r θ z * cylPartialR (cylSwirlComp b) r θ z +
      r * cylSwirlComp b r θ z *
        (invReg1 r * (cylPartialTheta (cylSwirlComp b) r θ z + cylRadialComp b r θ z)) +
      r * cylAxialComp b r θ z * cylPartialZ (cylSwirlComp b) r θ z
  have hG1_cd : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ G1 q.1.1 q.1.2 q.2) :=
    (contDiff_fst1P.mul (contDiff_cylPartialR huth_cd)).of_le (by simp)
  have hG2_cd : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ G2 q.1.1 q.1.2 q.2) :=
    hinv_cd.mul ((contDiff_cylPartialTheta huth_cd).of_le (by simp))
  have hG3_cd : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ G3 q.1.1 q.1.2 q.2) :=
    (contDiff_fst1P.mul (contDiff_cylPartialZ huth_cd)).of_le (by simp)
  have hRu_cont : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ Ru q.1.1 q.1.2 q.2) :=
    (((hinv_cd.continuous.mul huth_cd.continuous).sub
      ((continuous_const.mul hinv_cd.continuous).mul
        (contDiff_cylPartialTheta hur_cd).continuous)).neg).sub
      (((continuous_fst1P.mul hur_cd.continuous).mul (contDiff_cylPartialR huth_cd).continuous).add
        ((continuous_fst1P.mul huth_cd.continuous).mul
          (hinv_cd.continuous.mul
            ((contDiff_cylPartialTheta huth_cd).continuous.add hur_cd.continuous))) |>.add
        ((continuous_fst1P.mul huz_cd.continuous).mul (contDiff_cylPartialZ huth_cd).continuous))
  have hRb_cont : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ Rb q.1.1 q.1.2 q.2) :=
    (((continuous_fst1P.mul hbr_cd.continuous).mul (contDiff_cylPartialR hbth_cd).continuous).add
      ((continuous_fst1P.mul hbth_cd.continuous).mul
        (hinv_cd.continuous.mul
          ((contDiff_cylPartialTheta hbth_cd).continuous.add hbr_cd.continuous)))).add
      ((continuous_fst1P.mul hbz_cd.continuous).mul (contDiff_cylPartialZ hbth_cd).continuous)
  have hb1 := abs_boxIntP_r_gradComp_mul_le hu hR hB (contDiff_cylPartialR huth_cd).continuous
    hdr hEu_le fun r hr θ _ z _ ↦ abs_cylPartialR_cylSwirlComp_le hu (by linarith [hr.1]) θ z
  have hG2_cont : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ G2 q.1.1 q.1.2 q.2) :=
    hinv_cd.continuous.mul (contDiff_cylPartialTheta huth_cd).continuous
  have hb2 := abs_boxIntP3_mul_le_of_linear_R_invR (H := G2) hR (by positivity : 0 ≤ (2 : ℝ))
    (by positivity : 0 ≤ 2 * Mu) hB hG2_cont
    ((continuous_gradNormSq3P3 hu).comp continuous_cylPoint3P3)
    hdθ (fun _ _ _ _ _ _ ↦ gradNormSq3_nonneg u _) hEu_le
    fun r hr θ _ z _ ↦ by
      have hr1 : 1 ≤ r := by linarith [hr.1]
      have hth := abs_inv_mul_cylPartialTheta_cylSwirlComp_le hu hMu_pos.le hu_le hR hr θ z
      have hgn : 0 ≤ Real.sqrt (gradNormSq3 u (cylPoint r θ z)) := Real.sqrt_nonneg _
      change |invReg1 r * cylPartialTheta (cylSwirlComp u) r θ z| ≤ _
      rw [invReg1_eq_inv hr1]; nlinarith
  have hb3 := abs_boxIntP_r_gradComp_mul_le hu hR hB (contDiff_cylPartialZ huth_cd).continuous
    hdz hEu_le fun r hr θ _ z _ ↦ abs_cylPartialZ_cylSwirlComp_le hu (by linarith [hr.1]) θ z
  have hb4 := abs_boxIntP3_mul_le_of_linear_R_invR (H := Ru) hR
    (by positivity : 0 ≤ 2 + Mwu + 2 * Mu)
    (by positivity : 0 ≤ 2 * Mu) hB
    hRu_cont ((continuous_gradNormSq3P3 hu).comp continuous_cylPoint3P3)
    hvθ (fun _ _ _ _ _ _ ↦ gradNormSq3_nonneg u _) hEu_le
    fun r hr θ _ z _ ↦ by
      have hr1 : 1 ≤ r := by linarith [hr.1]
      have hr_pos : 0 < r := by linarith
      have hi := inv_le_two_mul_inv_of_mem_Icc hR hr
      have hgn : 0 ≤ Real.sqrt (gradNormSq3 u (cylPoint r θ z)) := Real.sqrt_nonneg _
      obtain ⟨_, huth_le, _⟩ := abs_cylComps_le hMu_pos.le hu_le r θ z
      have hdth_sub := abs_inv_mul_cylPartialTheta_sub_swirl_le hu hr_pos θ z
      dsimp only [Ru]; rw [invReg1_eq_inv hr1]
      have ht1 : |-(r⁻¹ * cylSwirlComp u r θ z -
          2 * r⁻¹ * cylPartialTheta (cylRadialComp u) r θ z)| ≤
          2 * Real.sqrt (gradNormSq3 u (cylPoint r θ z)) + (2 * Mu) * R⁻¹ := by
        rw [show -(r⁻¹ * cylSwirlComp u r θ z -
            2 * r⁻¹ * cylPartialTheta (cylRadialComp u) r θ z) =
          2 * (r⁻¹ * (cylPartialTheta (cylRadialComp u) r θ z - cylSwirlComp u r θ z)) +
            r⁻¹ * cylSwirlComp u r θ z by ring]
        calc _ ≤ |2 * (r⁻¹ * (cylPartialTheta (cylRadialComp u) r θ z - cylSwirlComp u r θ z))| +
                |r⁻¹ * cylSwirlComp u r θ z| := abs_add_le _ _
          _ = 2 * |r⁻¹ * (cylPartialTheta (cylRadialComp u) r θ z - cylSwirlComp u r θ z)| +
                r⁻¹ * |cylSwirlComp u r θ z| := by
              rw [abs_mul, abs_of_pos zero_lt_two,
                abs_mul (a := r⁻¹) (b := cylSwirlComp u r θ z), abs_of_pos (inv_pos.mpr hr_pos)]
          _ ≤ 2 * Real.sqrt (gradNormSq3 u (cylPoint r θ z)) + (2 * R⁻¹) * Mu := by gcongr
          _ = _ := by ring
      have ht2 := abs_r_cylAdvection_swirl_le hu hMu_pos hMwu_nn hR hr hu_le hMwu θ z
      have hR2 : 2 * Real.sqrt (gradNormSq3 u (cylPoint r θ z)) ≤
          2 * R * Real.sqrt (gradNormSq3 u (cylPoint r θ z)) := by nlinarith
      calc _ ≤ |-(r⁻¹ * cylSwirlComp u r θ z - 2 * r⁻¹ * cylPartialTheta (cylRadialComp u) r θ z)| +
              |r * cylRadialComp u r θ z * cylPartialR (cylSwirlComp u) r θ z +
                r * cylSwirlComp u r θ z *
                  (r⁻¹ * (cylPartialTheta (cylSwirlComp u) r θ z + cylRadialComp u r θ z)) +
                r * cylAxialComp u r θ z * cylPartialZ (cylSwirlComp u) r θ z| := abs_sub _ _
        _ ≤ _ := by linarith
  have hb5 := abs_boxIntP3_mul_le_of_linear_R_invR (H := Rb) hR (by positivity : 0 ≤ Mwb + 2 * Mb)
    le_rfl hB
    hRb_cont ((continuous_gradNormSq3P3 hb).comp continuous_cylPoint3P3)
    hvθ (fun _ _ _ _ _ _ ↦ gradNormSq3_nonneg b _) hEb_le
    fun r hr θ _ z _ ↦ by
      have hr1 : 1 ≤ r := by linarith [hr.1]
      have h5 := abs_r_cylAdvection_swirl_le hb hMb_pos hMwb_nn hR hr hb_le hMwb θ z
      dsimp only [Rb]; rw [invReg1_eq_inv hr1, zero_mul, add_zero]; exact h5
  have hall := abs_boxIntP_ibp5_le hG1_cd hG2_cd hG3_cd hibp
    (split_K32 hu hb hp hmom hR hvθ) hb1 hb2 hb3 hb4 hb5
  have hid : ((1 * Real.sqrt 2 * B) + (2 * Real.sqrt 2 * B) + (1 * Real.sqrt 2 * B) +
      ((2 + Mwu + 2 * Mu) * Real.sqrt 2 * B) + ((Mwb + 2 * Mb) * Real.sqrt 2 * B)) *
      (R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R)) +
      (0 + (2 * Mu * Real.sqrt (2 * Real.pi) * B) + 0 +
        (2 * Mu * Real.sqrt (2 * Real.pi) * B) + 0) * R⁻¹ =
      ((6 + Mwu + 2 * Mu + Mwb + 2 * Mb) * Real.sqrt 2 * B) *
        R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R) +
      ((4 * Mu) * Real.sqrt (2 * Real.pi) * B) * R⁻¹ := by ring
  linarith

private lemma split_K33
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ ∞ u) (hb : ContDiff ℝ ∞ b) (hp : ContDiff ℝ ∞ p)
    (hmom : ∀ x, convective3 u u x + gradient3 p x - convective3 b b x - vecLaplacian3 u x = 0)
    {R B : ℝ} (hR : 2 ≤ R) {vz : ℝ → ℝ → ℝ → ℝ} (hvz : IsBoxSobolevField R vz (B ^ 2)) :
    boxIntP3 R (fun r θ z ↦ cylPartialZ (fun ρ φ ζ ↦ p (cylPoint ρ φ ζ)) r θ z * vz r θ z) =
      boxIntP3 R (fun r θ z ↦ cylPartialR (cylPartialR (cylAxialComp u)) r θ z * vz r θ z) +
        boxIntP3 R (fun r θ z ↦
          cylPartialTheta (fun ρ φ ζ ↦ invReg1 ρ ^ 2 * cylPartialTheta (cylAxialComp u) ρ φ ζ)
            r θ z * vz r θ z) +
        boxIntP3 R (fun r θ z ↦ cylPartialZ (cylPartialZ (cylAxialComp u)) r θ z * vz r θ z) +
        boxIntP3 R (fun r θ z ↦
          (invReg1 r * cylPartialR (cylAxialComp u) r θ z -
            cylAdvectionReg u (cylAxialComp u) r θ z) * vz r θ z) +
        boxIntP3 R (fun r θ z ↦ cylAdvectionReg b (cylAxialComp b) r θ z * vz r θ z) := by
  obtain ⟨_, _, huz_cd⟩ := contDiff_cylCompP hu
  obtain ⟨_, _, hbz_cd⟩ := contDiff_cylCompP hb
  have hinv_cd := contDiff_invReg1.comp (contDiff_fst1P.of_le (by simp))
  have hinv2_cd := hinv_cd.pow 2
  let G2 : ℝ → ℝ → ℝ → ℝ := fun r θ z ↦ invReg1 r ^ 2 * cylPartialTheta (cylAxialComp u) r θ z
  let Ru : ℝ → ℝ → ℝ → ℝ := fun r θ z ↦
    invReg1 r * cylPartialR (cylAxialComp u) r θ z - cylAdvectionReg u (cylAxialComp u) r θ z
  have hG2_th : ∀ r θ z, cylPartialTheta G2 r θ z =
      invReg1 r ^ 2 * cylPartialTheta (cylPartialTheta (cylAxialComp u)) r θ z := fun r θ z ↦ by
    dsimp only [G2, cylPartialTheta_def]; rw [deriv_const_mul]
    exact ((contDiff_cylPartialTheta huz_cd).comp
      ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)).differentiable (by simp) θ
  have hG2_th_cont : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ cylPartialTheta G2 q.1.1 q.1.2 q.2) := by
    rw [show (fun q : (ℝ × ℝ) × ℝ ↦ cylPartialTheta G2 q.1.1 q.1.2 q.2) =
      fun q ↦ invReg1 q.1.1 ^ 2 *
        cylPartialTheta (cylPartialTheta (cylAxialComp u)) q.1.1 q.1.2 q.2 from
      funext fun q ↦ hG2_th q.1.1 q.1.2 q.2]
    exact hinv2_cd.continuous.mul
      (contDiff_cylPartialTheta (contDiff_cylPartialTheta huz_cd)).continuous
  have hRu_cont : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ Ru q.1.1 q.1.2 q.2) :=
    (hinv_cd.continuous.mul (contDiff_cylPartialR huz_cd).continuous).sub
      (continuous_cylAdvectionReg hu huz_cd)
  change _ = boxIntP3 R (fun r θ z ↦ cylPartialR (cylPartialR (cylAxialComp u)) r θ z * vz r θ z) +
    boxIntP3 R (fun r θ z ↦ cylPartialTheta G2 r θ z * vz r θ z) +
    boxIntP3 R (fun r θ z ↦ cylPartialZ (cylPartialZ (cylAxialComp u)) r θ z * vz r θ z) +
    boxIntP3 R (fun r θ z ↦ Ru r θ z * vz r θ z) +
    boxIntP3 R (fun r θ z ↦ cylAdvectionReg b (cylAxialComp b) r θ z * vz r θ z)
  rw [← boxIntP3_add5 hR
    (integrableOn_cont_mul_w_boxDomP3 R
      (contDiff_cylPartialR (contDiff_cylPartialR huz_cd)).continuous hvz.1 hvz.2.1)
    (integrableOn_cont_mul_w_boxDomP3 R hG2_th_cont hvz.1 hvz.2.1)
    (integrableOn_cont_mul_w_boxDomP3 R
      (contDiff_cylPartialZ (contDiff_cylPartialZ huz_cd)).continuous hvz.1 hvz.2.1)
    (integrableOn_cont_mul_w_boxDomP3 R hRu_cont hvz.1 hvz.2.1)
    (integrableOn_cont_mul_w_boxDomP3 R (continuous_cylAdvectionReg hb hbz_cd) hvz.1 hvz.2.1)]
  refine boxIntP3_congr_on fun r hr θ _ z _ ↦ ?_
  have hr1 : 1 ≤ r := by linarith [hr.1]
  have hmom_z := cyl_momentum_axial hu hb hp hmom (by linarith : 0 < r) θ z
  have hp_z : cylPartialZ (fun ρ φ ζ ↦ p (cylPoint ρ φ ζ)) r θ z =
      deriv (fun ζ ↦ p (cylPoint r θ ζ)) z := rfl
  rw [hp_z, hG2_th]; dsimp only [Ru]
  rw [cylAdvectionReg_eq_of_one_le u (cylAxialComp u) hr1,
    cylAdvectionReg_eq_of_one_le b (cylAxialComp b) hr1, invReg1_eq_inv hr1]
  simp only [cylLaplacian_def] at hmom_z
  linear_combination hmom_z * vz r θ z

private lemma bound_K33
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ ∞ u) (hb : ContDiff ℝ ∞ b) (hp : ContDiff ℝ ∞ p)
    (hmom : ∀ x, convective3 u u x + gradient3 p x - convective3 b b x - vecLaplacian3 u x = 0)
    {Mu Mb B : ℝ} (hMu_pos : 0 < Mu) (hMb_pos : 0 < Mb) (hB : 0 ≤ B)
    (hu_le : ∀ x, ‖u x‖ ≤ Mu) (hb_le : ∀ x, ‖b x‖ ≤ Mb)
    {R : ℝ} (hR : 2 ≤ R)
    {vz dr_vz dθ_vz dz_vz : ℝ → ℝ → ℝ → ℝ}
    (hvz : IsBoxSobolevField R vz (B ^ 2)) (hdr : IsBoxSobolevField R dr_vz (B ^ 2))
    (hdθ : IsBoxSobolevField R dθ_vz (B ^ 2)) (hdz : IsBoxSobolevField R dz_vz (B ^ 2))
    (hibp : HasBoxIBP R vz dr_vz dθ_vz dz_vz) :
    |boxIntP3 R (fun r θ z ↦
      cylPartialZ (fun ρ φ ζ ↦ p (cylPoint ρ φ ζ)) r θ z * vz r θ z)| ≤
      ((4 + 3 * Mu + 3 * Mb) * Real.sqrt 2 * B) *
        R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R) := by
  obtain ⟨_, hEu_le, hEb_le⟩ := annulusDirichletEnergy_piecesP hu hb hR
  obtain ⟨_, _, huz_cd⟩ := contDiff_cylCompP hu
  obtain ⟨_, _, hbz_cd⟩ := contDiff_cylCompP hb
  have hinv_cd := contDiff_invReg1.comp (contDiff_fst1P.of_le (by simp))
  have hinv2_cd := hinv_cd.pow 2
  let G1 : ℝ → ℝ → ℝ → ℝ := fun r θ z ↦ cylPartialR (cylAxialComp u) r θ z
  let G2 : ℝ → ℝ → ℝ → ℝ := fun r θ z ↦ invReg1 r ^ 2 * cylPartialTheta (cylAxialComp u) r θ z
  let G3 : ℝ → ℝ → ℝ → ℝ := fun r θ z ↦ cylPartialZ (cylAxialComp u) r θ z
  let Ru : ℝ → ℝ → ℝ → ℝ := fun r θ z ↦
    invReg1 r * cylPartialR (cylAxialComp u) r θ z - cylAdvectionReg u (cylAxialComp u) r θ z
  let Rb : ℝ → ℝ → ℝ → ℝ := fun r θ z ↦ cylAdvectionReg b (cylAxialComp b) r θ z
  have hG1_cd : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ G1 q.1.1 q.1.2 q.2) :=
    (contDiff_cylPartialR huz_cd).of_le (by simp)
  have hG2_cd : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ G2 q.1.1 q.1.2 q.2) :=
    hinv2_cd.mul ((contDiff_cylPartialTheta huz_cd).of_le (by simp))
  have hG3_cd : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ G3 q.1.1 q.1.2 q.2) :=
    (contDiff_cylPartialZ huz_cd).of_le (by simp)
  have hRu_cont : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ Ru q.1.1 q.1.2 q.2) :=
    (hinv_cd.continuous.mul (contDiff_cylPartialR huz_cd).continuous).sub
      (continuous_cylAdvectionReg hu huz_cd)
  have hRb_cont : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ Rb q.1.1 q.1.2 q.2) :=
    continuous_cylAdvectionReg hb hbz_cd
  have hb1 := abs_boxIntP_gradComp_mul_le hu hR hB (contDiff_cylPartialR huz_cd).continuous
    hdr hEu_le fun r hr θ _ z _ ↦ abs_cylPartialR_cylAxialComp_le hu (by linarith [hr.1]) θ z
  have hG2_cont : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ G2 q.1.1 q.1.2 q.2) :=
    hinv2_cd.continuous.mul (contDiff_cylPartialTheta huz_cd).continuous
  have hb2 := abs_boxIntP_gradComp_mul_le hu hR hB hG2_cont
    hdθ hEu_le fun r hr θ _ z _ ↦ by
      have hr1 : 1 ≤ r := by linarith [hr.1]
      have hr_pos : 0 < r := by linarith
      have hinv1 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
      have hth := abs_inv_mul_cylPartialTheta_cylAxialComp_le hu hr_pos θ z
      change |invReg1 r ^ 2 * cylPartialTheta (cylAxialComp u) r θ z| ≤ _
      rw [invReg1_eq_inv hr1, sq, mul_assoc, abs_mul, abs_of_pos (inv_pos.mpr hr_pos)]
      nlinarith [abs_nonneg (r⁻¹ * cylPartialTheta (cylAxialComp u) r θ z)]
  have hb3 := abs_boxIntP_gradComp_mul_le hu hR hB (contDiff_cylPartialZ huz_cd).continuous
    hdz hEu_le fun r hr θ _ z _ ↦ abs_cylPartialZ_cylAxialComp_le hu (by linarith [hr.1]) θ z
  have hb4 := abs_boxIntP3_mul_le_of_linear_R_invR (H := Ru) hR (by positivity : 0 ≤ 1 + 3 * Mu)
    le_rfl hB
    hRu_cont ((continuous_gradNormSq3P3 hu).comp continuous_cylPoint3P3)
    hvz (fun _ _ _ _ _ _ ↦ gradNormSq3_nonneg u _) hEu_le
    fun r hr θ _ z _ ↦ by
      have hr1 : 1 ≤ r := by linarith [hr.1]
      have hr_pos : 0 < r := by linarith
      have hinv1 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
      have hgn : 0 ≤ Real.sqrt (gradNormSq3 u (cylPoint r θ z)) := Real.sqrt_nonneg _
      have ht1 : |r⁻¹ * cylPartialR (cylAxialComp u) r θ z| ≤
          Real.sqrt (gradNormSq3 u (cylPoint r θ z)) := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hr_pos)]
        nlinarith [abs_cylPartialR_cylAxialComp_le hu hr_pos θ z,
          abs_nonneg (cylPartialR (cylAxialComp u) r θ z)]
      have ht2 := abs_cylAdvectionReg_le_of_grad_le hMu_pos hR hr hu_le
        (abs_cylPartialR_cylAxialComp_le hu hr_pos θ z)
        (by rw [zero_mul, add_zero]
            exact abs_inv_mul_cylPartialTheta_cylAxialComp_le hu hr_pos θ z)
        (abs_cylPartialZ_cylAxialComp_le hu hr_pos θ z)
      rw [mul_zero] at ht2
      have htri := abs_sub (r⁻¹ * cylPartialR (cylAxialComp u) r θ z)
        (cylAdvectionReg u (cylAxialComp u) r θ z)
      have hR_sqrt : Real.sqrt (gradNormSq3 u (cylPoint r θ z)) ≤
          R * Real.sqrt (gradNormSq3 u (cylPoint r θ z)) :=
        le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith)
      dsimp only [Ru]; rw [invReg1_eq_inv hr1]; linarith
  have hb5 := abs_boxIntP3_mul_le_of_linear_R_invR (H := Rb) hR (by positivity : 0 ≤ 3 * Mb)
    le_rfl hB
    hRb_cont ((continuous_gradNormSq3P3 hb).comp continuous_cylPoint3P3)
    hvz (fun _ _ _ _ _ _ ↦ gradNormSq3_nonneg b _) hEb_le
    fun r hr θ _ z _ ↦ by
      have hr_pos : 0 < r := by linarith [hr.1]
      have h5 := abs_cylAdvectionReg_le_of_grad_le hMb_pos hR hr hb_le
        (abs_cylPartialR_cylAxialComp_le hb hr_pos θ z)
        (by rw [zero_mul, add_zero]
            exact abs_inv_mul_cylPartialTheta_cylAxialComp_le hb hr_pos θ z)
        (abs_cylPartialZ_cylAxialComp_le hb hr_pos θ z)
      dsimp only [Rb]; linarith
  have hall := abs_boxIntP_ibp5_le hG1_cd hG2_cd hG3_cd hibp
    (split_K33 hu hb hp hmom hR hvz) hb1 hb2 hb3 hb4 hb5
  have hid : ((1 * Real.sqrt 2 * B) + (1 * Real.sqrt 2 * B) + (1 * Real.sqrt 2 * B) +
      ((1 + 3 * Mu) * Real.sqrt 2 * B) + ((3 * Mb) * Real.sqrt 2 * B)) *
      (R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R)) +
      (0 + 0 + 0 + 0 * Real.sqrt (2 * Real.pi) * B + 0 * Real.sqrt (2 * Real.pi) * B) * R⁻¹ =
      ((4 + 3 * Mu + 3 * Mb) * Real.sqrt 2 * B) *
        R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R) := by ring
  linarith

private def radialDenomRegP (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  max 1 (Real.sqrt (x 0 ^ 2 + x 1 ^ 2))

private lemma continuous_radialDenomRegP : Continuous radialDenomRegP :=
  continuous_const.max
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.pow 2)).sqrt

private lemma radialDenomRegP_eq_of_mem_slabAnnulus {R : ℝ} (hR : 2 ≤ R)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ slabAnnulus R) :
    radialDenomRegP x = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
  rw [slabAnnulus_def] at hx
  exact max_eq_right
    (by simpa using Real.sqrt_le_sqrt (by nlinarith [hx.1] : 1 ≤ x 0 ^ 2 + x 1 ^ 2))

private def radialCompRegP
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (u x 0 * x 0 + u x 1 * x 1) / radialDenomRegP x

private lemma continuous_radialCompRegP
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u) :
    Continuous (radialCompRegP u) := by
  have hc0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  have hc1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
  exact (((hc0.comp hu.continuous).mul hc0).add
    ((hc1.comp hu.continuous).mul hc1)).div continuous_radialDenomRegP fun x ↦ by
    have : 1 ≤ radialDenomRegP x := le_max_left _ _; linarith

private lemma energyFluxI3_eq_polar
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ ∞ u) (hp : ContDiff ℝ ∞ p) (pR : ℝ) {R : ℝ} (hR : 2 ≤ R) :
    energyFluxI3 u p pR R =
      -boxIntP3 R (fun r θ z ↦ (p (cylPoint r θ z) - pR) * (r * cylRadialComp u r θ z)) := by
  rw [energyFluxI3_def]
  have hcongr : (∫ x in slabAnnulus R, (p x - pR) * radialCompAt u x) =
      ∫ x in slabAnnulus R, (p x - pR) * radialCompRegP u x := by
    refine setIntegral_congr_fun ?_ fun x hx ↦ ?_
    · rw [slabAnnulus_def]
      have hr2 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 ^ 2 + x 1 ^ 2) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.pow 2).add
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.pow 2)
      have hz_set : IsClosed {x : EuclideanSpace ℝ (Fin 3) | x 2 ∈ Icc (0 : ℝ) 1} :=
        isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
      exact ((isClosed_le continuous_const hr2).inter
        ((isClosed_le hr2 continuous_const).inter hz_set)).measurableSet
    · simp only [radialCompRegP, radialCompAt_def, radialDenomRegP_eq_of_mem_slabAnnulus hR hx]
  rw [hcongr, integral_slabAnnulus_eq_polar
    (F := fun x ↦ (p x - pR) * radialCompRegP u x)
    ((hp.continuous.sub continuous_const).mul (continuous_radialCompRegP hu)) hR]
  congr 1
  refine boxIntP3_congr_on fun r hr θ _ z _ ↦ ?_
  have hr1 : 1 ≤ r := by linarith [hr.1]
  have hr_pos : 0 < r := by linarith
  have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hreg : radialDenomRegP (cylPoint r θ z) = r := by
    simp only [radialDenomRegP, cylPoint_def, vec3_zero, vec3_one, hsq, Real.sqrt_sq hr_pos.le]
    exact max_eq_right hr1
  have hrc : radialCompRegP u (cylPoint r θ z) = cylRadialComp u r θ z := by
    rw [radialCompRegP, hreg]; simp only [cylPoint_def, vec3_zero, vec3_one, cylRadialComp_def]
    field_simp [hr_pos.ne']
  rw [hrc]; ring

/-- **Pressure flux estimate in Case (iii)**:
for any smooth bounded `z`-periodic solution `(u, b, p)` to `\eqref{eq: MHD_Hall-MHD}` on
`ℝ² × 𝕋` with `(r u^r, r b^r)` uniformly bounded, and any `pR : ℝ`, there exist constants
`C₁ > 0` and `C₂ ≥ 0` independent of `R` such that for all `R ≥ 2`,
`|I₃(R)| ≤ C₁ R^{1/2} ‖(∇u, ∇b)‖_{L^2(O_R)} + C₂ R⁻¹`. -/
theorem pressure_flux_I3_case3_le {δ : ℝ}
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsStationaryHallMHDSolution δ u b p)
    (hwt_u : IsBoundedRadialWeighted (cylRadialComp u))
    (hwt_b : IsBoundedRadialWeighted (cylRadialComp b))
    (pR : ℝ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 ≤ C₂ ∧
      ∀ R : ℝ, 2 ≤ R →
        |energyFluxI3 u p pR R| ≤
          C₁ * R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R) +
          C₂ * R⁻¹ := by
  obtain ⟨hu, hb, hp, hu_bdd, hb_bdd, hper_u, _, hmom, _, hdiv⟩ := hsol
  obtain ⟨Mu, hMu_pos, hMu⟩ := hu_bdd.exists_pos_norm_le
  obtain ⟨Mb, hMb_pos, hMb⟩ := hb_bdd.exists_pos_norm_le
  have hu_le : ∀ x, ‖u x‖ ≤ Mu := fun x ↦ hMu (u x) ⟨x, rfl⟩
  have hb_le : ∀ x, ‖b x‖ ≤ Mb := fun x ↦ hMb (b x) ⟨x, rfl⟩
  obtain ⟨Mwu, hMwu_nn, hMwu⟩ := hwt_u
  obtain ⟨Mwb, hMwb_nn, hMwb⟩ := hwt_b
  set B : ℝ := Real.sqrt (bogovskiiBox3DConstP * (2 * Real.pi * Mwu ^ 2))
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hbog_pos : 0 < bogovskiiBox3DConstP := bogovskiiBox3DConstP_pos
  set C₁ : ℝ := ((7 + 3 * Mu + 3 * Mb) + (6 + Mwu + 2 * Mu + Mwb + 2 * Mb) +
    (4 + 3 * Mu + 3 * Mb)) * Real.sqrt 2 * B + 1
  set C₂ : ℝ := ((12 * Mu + 2 * (Mu ^ 2 + Mb ^ 2) + 2 * Mu ^ 2 + 2 * Mb ^ 2) + (4 * Mu)) *
    Real.sqrt (2 * Real.pi) * B
  refine ⟨C₁, C₂, by positivity, by positivity, fun R hR ↦ ?_⟩
  obtain ⟨hE_nn, _, _⟩ := annulusDirichletEnergy_piecesP hu hb hR
  obtain ⟨hur_cd, _, _⟩ := contDiff_cylCompP hu
  have hf_cd : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦
      q.1.1 * cylRadialComp u q.1.1 q.1.2 q.2) := contDiff_fst1P.mul hur_cd
  have hf_mean : boxIntP3 R (fun r θ z ↦ r * cylRadialComp u r θ z) = 0 := by
    rw [boxIntP3_def]
    have hzero : ∀ r ∈ uIcc (R - 1) R,
        (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1, r * cylRadialComp u r θ z) = 0 := by
      intro r hr; rw [uIcc_of_le (by linarith)] at hr
      simp_rw [intervalIntegral.integral_const_mul]
      rw [zero_theta_z_mean_cylRadialComp hu hper_u (fun x ↦ (hdiv x).1) (by linarith [hr.1]),
        mul_zero]
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  have hf_sq_le : boxIntP3 R (fun r θ z ↦ (r * cylRadialComp u r θ z) ^ 2) ≤
      2 * Real.pi * Mwu ^ 2 := by
    have hcont_f2 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
        (q.1.1 * cylRadialComp u q.1.1 q.1.2 q.2) ^ 2) := hf_cd.continuous.pow 2
    rw [boxIntP3_eq_setIntegral hR
      (hcont_f2.continuousOn.integrableOn_compact (isCompact_boxDomP3 R))]
    have hconst_int : IntegrableOn (fun _ : (ℝ × ℝ) × ℝ ↦ Mwu ^ 2) (boxDomP3 R) volume :=
      continuous_const.continuousOn.integrableOn_compact (isCompact_boxDomP3 R)
    have hmono := setIntegral_mono_on
      (hcont_f2.continuousOn.integrableOn_compact (isCompact_boxDomP3 R))
      hconst_int (isCompact_boxDomP3 R).measurableSet fun q hq ↦ by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hMwu q.1.1 (by linarith [hq.1.1.1]) q.1.2 q.2) 2
    have hconst_eq : ∫ _q in boxDomP3 R, Mwu ^ 2 = 2 * Real.pi * Mwu ^ 2 := by
      rw [← boxIntP3_eq_setIntegral hR (g := fun _ _ _ ↦ Mwu ^ 2) hconst_int, boxIntP3_def]
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
    linarith
  have hB_le : bogovskiiBox3DConstP * boxIntP3 R (fun r θ z ↦ (r * cylRadialComp u r θ z) ^ 2) ≤
      B ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; exact mul_le_mul_of_nonneg_left hf_sq_le hbog_pos.le
  obtain ⟨vr, vθ, vz, dr_vr, dθ_vr, dz_vr, dr_vθ, dθ_vθ, dz_vθ, dr_vz, dθ_vz, dz_vz,
    hvr, hvθ, hvz, hdr_vr, hdθ_vr, hdz_vr, hdr_vθ, hdθ_vθ, hdz_vθ,
    hdr_vz, hdθ_vz, hdz_vz, hibp_div, hibp_vr, hibp_vθ, hibp_vz⟩ :=
    exists_bogovskii_box3D_ibp hf_cd hf_mean hB_le
  have hp_cd : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ p (cylPoint q.1.1 q.1.2 q.2)) :=
    hp.comp (contDiff_cylPointP3 contDiff_fst1P contDiff_snd1P contDiff_snd2P)
  have hG_cd : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ p (cylPoint q.1.1 q.1.2 q.2) - pR) :=
    (hp_cd.sub contDiff_const).of_le (by simp)
  have hI3_eq : energyFluxI3 u p pR R =
      boxIntP3 R (fun r θ z ↦ cylPartialR (fun ρ φ ζ ↦ p (cylPoint ρ φ ζ)) r θ z * vr r θ z) +
        boxIntP3 R (fun r θ z ↦ cylPartialTheta (fun ρ φ ζ ↦ p (cylPoint ρ φ ζ)) r θ z * vθ r θ z) +
        boxIntP3 R (fun r θ z ↦ cylPartialZ (fun ρ φ ζ ↦ p (cylPoint ρ φ ζ)) r θ z * vz r θ z) := by
    rw [energyFluxI3_eq_polar hu hp pR hR, hibp_div hG_cd, neg_neg]
    have hpr : ∀ r θ z, cylPartialR (fun ρ φ ζ ↦ p (cylPoint ρ φ ζ) - pR) r θ z =
        cylPartialR (fun ρ φ ζ ↦ p (cylPoint ρ φ ζ)) r θ z := fun r θ z ↦ by
      simp only [cylPartialR_def]
      have hd : DifferentiableAt ℝ (fun ρ : ℝ ↦ p (cylPoint ρ θ z)) r :=
        (hp_cd.comp ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)).differentiable
          (by simp) r
      rw [(hd.hasDerivAt.sub_const pR).deriv]
    have hpth : ∀ r θ z, cylPartialTheta (fun ρ φ ζ ↦ p (cylPoint ρ φ ζ) - pR) r θ z =
        cylPartialTheta (fun ρ φ ζ ↦ p (cylPoint ρ φ ζ)) r θ z := fun r θ z ↦ by
      simp only [cylPartialTheta_def]
      have hd : DifferentiableAt ℝ (fun φ : ℝ ↦ p (cylPoint r φ z)) θ :=
        (hp_cd.comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)).differentiable
          (by simp) θ
      rw [(hd.hasDerivAt.sub_const pR).deriv]
    have hpz : ∀ r θ z, cylPartialZ (fun ρ φ ζ ↦ p (cylPoint ρ φ ζ) - pR) r θ z =
        cylPartialZ (fun ρ φ ζ ↦ p (cylPoint ρ φ ζ)) r θ z := fun r θ z ↦ by
      simp only [cylPartialZ_def]
      have hd : DifferentiableAt ℝ (fun ζ : ℝ ↦ p (cylPoint r θ ζ)) z :=
        (hp_cd.comp ((contDiff_const.prodMk contDiff_const).prodMk contDiff_id)).differentiable
          (by simp) z
      rw [(hd.hasDerivAt.sub_const pR).deriv]
    have hi1 := integrableOn_cont_mul_w_boxDomP3 R
      (H := cylPartialR (fun ρ φ ζ ↦ p (cylPoint ρ φ ζ)))
      (contDiff_cylPartialR hp_cd).continuous hvr.1 hvr.2.1
    have hi2 := integrableOn_cont_mul_w_boxDomP3 R
      (H := cylPartialTheta (fun ρ φ ζ ↦ p (cylPoint ρ φ ζ)))
      (contDiff_cylPartialTheta hp_cd).continuous hvθ.1 hvθ.2.1
    have hi3 := integrableOn_cont_mul_w_boxDomP3 R
      (H := cylPartialZ (fun ρ φ ζ ↦ p (cylPoint ρ φ ζ)))
      (contDiff_cylPartialZ hp_cd).continuous hvz.1 hvz.2.1
    have hcongr : boxIntP3 R (fun r θ z ↦
        cylPartialR (fun ρ φ ζ ↦ p (cylPoint ρ φ ζ) - pR) r θ z * vr r θ z +
          cylPartialTheta (fun ρ φ ζ ↦ p (cylPoint ρ φ ζ) - pR) r θ z * vθ r θ z +
          cylPartialZ (fun ρ φ ζ ↦ p (cylPoint ρ φ ζ) - pR) r θ z * vz r θ z) =
        boxIntP3 R (fun r θ z ↦
          cylPartialR (fun ρ φ ζ ↦ p (cylPoint ρ φ ζ)) r θ z * vr r θ z +
            cylPartialTheta (fun ρ φ ζ ↦ p (cylPoint ρ φ ζ)) r θ z * vθ r θ z +
            cylPartialZ (fun ρ φ ζ ↦ p (cylPoint ρ φ ζ)) r θ z * vz r θ z) :=
      boxIntP3_congr_on fun r _ θ _ z _ ↦ by rw [hpr, hpth, hpz]
    rw [hcongr, boxIntP3_add hR (hi1.add hi2) hi3, boxIntP3_add hR hi1 hi2]
  have hK31 := bound_K31 hu hb hp hmom hMu_pos hMb_pos hB hu_le hb_le hR
    hvr hdr_vr hdθ_vr hdz_vr hibp_vr
  have hK32 := bound_K32 hu hb hp hmom hMu_pos hMb_pos hMwu_nn hMwb_nn hB hu_le hb_le
    hMwu hMwb hR hvθ hdr_vθ hdθ_vθ hdz_vθ hibp_vθ
  have hK33 := bound_K33 hu hb hp hmom hMu_pos hMb_pos hB hu_le hb_le hR
    hvz hdr_vz hdθ_vz hdz_vz hibp_vz
  rw [hI3_eq]
  have habs_sum := abs_add3_le
    (boxIntP3 R (fun r θ z ↦ cylPartialR (fun ρ φ ζ ↦ p (cylPoint ρ φ ζ)) r θ z * vr r θ z))
    (boxIntP3 R (fun r θ z ↦ cylPartialTheta (fun ρ φ ζ ↦ p (cylPoint ρ φ ζ)) r θ z * vθ r θ z))
    (boxIntP3 R (fun r θ z ↦ cylPartialZ (fun ρ φ ζ ↦ p (cylPoint ρ φ ζ)) r θ z * vz r θ z))
  have hR_half_nn : 0 ≤ R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R) := by
    positivity
  have hC1_le : ((7 + 3 * Mu + 3 * Mb) * Real.sqrt 2 * B) +
      ((6 + Mwu + 2 * Mu + Mwb + 2 * Mb) * Real.sqrt 2 * B) +
      ((4 + 3 * Mu + 3 * Mb) * Real.sqrt 2 * B) ≤ C₁ := by dsimp only [C₁]; linarith
  have hC2_eq : ((12 * Mu + 2 * (Mu ^ 2 + Mb ^ 2) + 2 * Mu ^ 2 + 2 * Mb ^ 2) *
      Real.sqrt (2 * Real.pi) * B) +
      ((4 * Mu) * Real.sqrt (2 * Real.pi) * B) = C₂ := by dsimp only [C₂]; ring
  calc _ ≤ _ := habs_sum
    _ ≤ (((7 + 3 * Mu + 3 * Mb) * Real.sqrt 2 * B) +
          ((6 + Mwu + 2 * Mu + Mwb + 2 * Mb) * Real.sqrt 2 * B) +
          ((4 + 3 * Mu + 3 * Mb) * Real.sqrt 2 * B)) *
          (R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R)) +
          (((12 * Mu + 2 * (Mu ^ 2 + Mb ^ 2) + 2 * Mu ^ 2 + 2 * Mb ^ 2) *
            Real.sqrt (2 * Real.pi) * B) +
            ((4 * Mu) * Real.sqrt (2 * Real.pi) * B)) * R⁻¹ := by linarith
    _ ≤ C₁ * (R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R)) + C₂ * R⁻¹ := by
        rw [hC2_eq]; gcongr
    _ = _ := by ring

end PressureFluxCase3

end Papers.arxiv_2212_05809
