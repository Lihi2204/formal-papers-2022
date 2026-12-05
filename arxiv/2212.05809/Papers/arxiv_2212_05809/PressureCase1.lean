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

public import Papers.arxiv_2212_05809.CutoffEnergyPolar
public import Papers.arxiv_2212_05809.Cylindrical
public import Papers.arxiv_2212_05809.ParametricBogovskii2D
public import Papers.arxiv_2212_05809.Poincare

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Annular Pressure Flux Estimate in Case (i) (`I₃`)

Formalizes Section 3.1 (`\eqref{eq: divV=rur}`--`\eqref{eq: I3_estimate}`) of `arXiv:2212.05809`,
establishing the pressure boundary flux bound
`|I₃(R)| ≤ C₁ R^{1/2} ‖(∇u, ∇b)‖_{L^2(O_R)} + C₂ ‖(∇u, ∇b)‖_{L^2(O_R)}^2`
for smooth bounded `z`-periodic stationary MHD / Hall--MHD solutions `(u, b, p)` in `ℝ² × 𝕋`
whose swirl components `(u^θ, b^θ)` are axisymmetric.

## Main declarations

* `Papers.arxiv_2212_05809.pressure_flux_I3_case1_le`:
  annular pressure flux estimate `\eqref{eq: I3_estimate}` in Case (i).

## Source correspondence

Corresponds to `main.tex` (arXiv:2212.05809) Section 3.1:
* Parametric 2D Bogovskii family (`\eqref{eq: divV=rur}`, `\eqref{eq: divV'=rur'}`,
  `\eqref{eq: DV_estimate}`, `\eqref{eq: DV'_estimate}`): `exists_bogovskii_rect2D_full` in
  `ParametricBogovskii2D.lean`, together with `bogovskii_full_L2_estimates` below.
* Decomposition `I₃ = I₃₁ + I₃₂ = ∑ᵢ I₃₁ᵢ + ∑ᵢ I₃₂ᵢ` (`\eqref{eq: I3}`--`\eqref{eq: dp/dzVz}`)
  and term-by-term bounds (`\eqref{eq: dp/drVr_1-1}`--`\eqref{eq: I3_estimate}`):
  `pressure_flux_I3_case1_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_05809

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Real Interval

section Helpers

private def invR1 (r : ℝ) : ℝ := (max 1 r)⁻¹

private lemma continuous_invR1 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ invR1 q.1.1) :=
  (continuous_const.max (continuous_fst.comp continuous_fst)).inv₀ fun q ↦ by
    dsimp [invR1]; linarith [le_max_left (1 : ℝ) q.1.1]

private lemma invR1_eq_inv {r : ℝ} (hr : 1 ≤ r) : invR1 r = r⁻¹ := by
  dsimp only [invR1]; rw [max_eq_right hr]

private def cylAdvectionReg1 (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (g : ℝ → ℝ → ℝ → ℝ) (r θ z : ℝ) : ℝ :=
  cylRadialComp u r θ z * cylPartialR g r θ z +
    invR1 r * cylSwirlComp u r θ z * cylPartialTheta g r θ z +
    cylAxialComp u r θ z * cylPartialZ g r θ z

private lemma continuous_cylAdvectionReg1
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u)
    {g : ℝ → ℝ → ℝ → ℝ} (hg : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ g q.1.1 q.1.2 q.2)) :
    Continuous (fun q : (ℝ × ℝ) × ℝ ↦ cylAdvectionReg1 u g q.1.1 q.1.2 q.2) :=
  (((contDiff_cylRadialCompP hu).continuous.mul (contDiff_cylPartialR hg).continuous).add
    ((continuous_invR1.mul (contDiff_cylSwirlCompP hu).continuous).mul
      (contDiff_cylPartialTheta hg).continuous)).add
    ((contDiff_cylAxialCompP hu).continuous.mul (contDiff_cylPartialZ hg).continuous)

private lemma cylAdvectionReg1_eq_of_one_le
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (g : ℝ → ℝ → ℝ → ℝ) {r : ℝ} (hr : 1 ≤ r) (θ z : ℝ) :
    cylAdvectionReg1 u g r θ z = cylAdvection u g r θ z := by
  simp only [cylAdvectionReg1, cylAdvection_def, invR1_eq_inv hr]

private lemma cylPoint_periodic_two_pi (r θ z : ℝ) :
    cylPoint r (θ + 2 * Real.pi) z = cylPoint r θ z := by
  ext i; fin_cases i <;> simp [cylPoint_def, vec3_apply, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma cylRadialComp_periodic_two_pi
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (r θ z : ℝ) :
    cylRadialComp u r (θ + 2 * Real.pi) z = cylRadialComp u r θ z := by
  simp [cylRadialComp_def, cylPoint_periodic_two_pi, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma cylPartialTheta_periodic_two_pi {g : ℝ → ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ g q.1.1 q.1.2 q.2))
    (hper : ∀ r θ z, g r (θ + 2 * Real.pi) z = g r θ z) (r θ z : ℝ) :
    cylPartialTheta g r (θ + 2 * Real.pi) z = cylPartialTheta g r θ z := by
  have hd : Differentiable ℝ (fun φ : ℝ ↦ g r φ z) :=
    (hg.comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)).differentiable (by simp)
  have hfn : (fun φ : ℝ ↦ g r (φ + 2 * Real.pi) z) = fun φ ↦ g r φ z :=
    funext fun φ ↦ hper r φ z
  have hc : HasDerivAt (fun φ : ℝ ↦ g r (φ + 2 * Real.pi) z)
      (deriv (fun φ ↦ g r φ z) (θ + 2 * Real.pi) * 1) θ := by
    simpa [Function.comp_def] using
      (hd (θ + 2 * Real.pi)).hasDerivAt.comp θ ((hasDerivAt_id θ).add_const (2 * Real.pi))
  rw [hfn] at hc
  simpa [cylPartialTheta_def] using hc.unique (hd θ).hasDerivAt

private lemma cylPartialTheta_eq_zero_of_axisym1 {g : ℝ → ℝ → ℝ → ℝ}
    (hax : IsAxisymmetricCylComp g) {r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    cylPartialTheta g r θ z = 0 := by
  rw [cylPartialTheta_def, show (fun φ : ℝ ↦ g r φ z) = fun _ ↦ g r 0 z from
    funext fun φ ↦ hax r hr φ 0 z, deriv_const]

private lemma abs_cylSwirlComp_le1 {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Mu : ℝ} (hMu : ∀ x, ‖u x‖ ≤ Mu) (r θ z : ℝ) : |cylSwirlComp u r θ z| ≤ Mu := by
  rw [cylSwirlComp_eq_inner]
  exact (abs_real_inner_le_norm _ _).trans (by rw [norm_swirlUnit, mul_one]; exact hMu _)

private lemma abs_cylRadialComp_le1 {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Mu : ℝ} (hMu : ∀ x, ‖u x‖ ≤ Mu) (r θ z : ℝ) : |cylRadialComp u r θ z| ≤ Mu := by
  rw [cylRadialComp_eq_inner]
  exact (abs_real_inner_le_norm _ _).trans (by rw [norm_radialUnit, mul_one]; exact hMu _)

private lemma abs_cylAxialComp_le1 {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Mu : ℝ} (hMu : ∀ x, ‖u x‖ ≤ Mu) (r θ z : ℝ) : |cylAxialComp u r θ z| ≤ Mu := by
  rw [cylAxialComp_eq_inner]
  exact (abs_real_inner_le_norm _ _).trans (by rw [norm_axialUnit, mul_one]; exact hMu _)

private lemma abs_invR1_mul_grad_le {R : ℝ} (hR : 2 ≤ R)
    {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {G : ℝ → ℝ → ℝ → ℝ}
    (hG : ∀ {r : ℝ}, 0 < r → ∀ θ z, |G r θ z| ≤ Real.sqrt (gradNormSq3 w (cylPoint r θ z)))
    {r : ℝ} (hr : r ∈ Icc (R - 1) R) (θ z : ℝ) :
    |invR1 r * G r θ z| ≤ 1 * Real.sqrt (gradNormSq3 w (cylPoint r θ z)) := by
  rw [invR1_eq_inv (by linarith [hr.1]), abs_mul, abs_of_nonneg (inv_nonneg.2 (by linarith [hr.1])),
    one_mul]
  exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (by linarith [hr.1]))
    (abs_nonneg _)).trans ((one_mul _).le.trans (hG (by linarith [hr.1]) θ z))

private lemma abs_invR1_mul_le_abs_inv_mul {r : ℝ} (hr : 0 < r) (x : ℝ) :
    |invR1 r * x| ≤ |r⁻¹ * x| := by
  have hinv : invR1 r ≤ r⁻¹ := by
    dsimp only [invR1]
    exact inv_anti₀ hr (le_max_right 1 r)
  have hnn : 0 ≤ invR1 r := by
    dsimp only [invR1]
    exact inv_nonneg.2 (zero_le_one.trans (le_max_left 1 r))
  rw [abs_mul, abs_mul, abs_of_nonneg hnn, abs_of_nonneg (inv_nonneg.2 hr.le)]
  exact mul_le_mul_of_nonneg_right hinv (abs_nonneg x)

private lemma abs_advection_radial_le {R : ℝ} (hR : 2 ≤ R)
    {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hw : ContDiff ℝ ∞ w) {Mw : ℝ} (hMw_pos : 0 < Mw) (hMw : ∀ x, ‖w x‖ ≤ Mw)
    {r : ℝ} (hr : r ∈ Icc (R - 1) R) (θ z : ℝ) :
    |cylAdvectionReg1 w (cylRadialComp w) r θ z| ≤
      3 * Mw * Real.sqrt (gradNormSq3 w (cylPoint r θ z)) + Mw ^ 2 := by
  have hr_pos : 0 < r := by linarith [hr.1]
  have hr_one : 1 ≤ r := by linarith [hr.1]
  rw [cylAdvectionReg1_eq_of_one_le w _ hr_one, cylAdvection_def]
  have hsplit : r⁻¹ * cylSwirlComp w r θ z * cylPartialTheta (cylRadialComp w) r θ z =
      cylSwirlComp w r θ z *
        (r⁻¹ * (cylPartialTheta (cylRadialComp w) r θ z - cylSwirlComp w r θ z)) +
      r⁻¹ * cylSwirlComp w r θ z ^ 2 := by ring
  rw [hsplit]
  have h1 := abs_add_le
    (cylRadialComp w r θ z * cylPartialR (cylRadialComp w) r θ z +
      cylSwirlComp w r θ z *
        (r⁻¹ * (cylPartialTheta (cylRadialComp w) r θ z - cylSwirlComp w r θ z)) +
      cylAxialComp w r θ z * cylPartialZ (cylRadialComp w) r θ z)
    (r⁻¹ * cylSwirlComp w r θ z ^ 2)
  have h2 := abs_add_le
    (cylRadialComp w r θ z * cylPartialR (cylRadialComp w) r θ z +
      cylSwirlComp w r θ z *
        (r⁻¹ * (cylPartialTheta (cylRadialComp w) r θ z - cylSwirlComp w r θ z)))
    (cylAxialComp w r θ z * cylPartialZ (cylRadialComp w) r θ z)
  have h3 := abs_add_le
    (cylRadialComp w r θ z * cylPartialR (cylRadialComp w) r θ z)
    (cylSwirlComp w r θ z *
      (r⁻¹ * (cylPartialTheta (cylRadialComp w) r θ z - cylSwirlComp w r θ z)))
  rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hr_pos.le), abs_pow] at h1
  rw [abs_mul] at h2
  rw [abs_mul, abs_mul] at h3
  have hinv_le : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr_one
  have hsw_sq : r⁻¹ * |cylSwirlComp w r θ z| ^ 2 ≤ Mw ^ 2 :=
    (mul_le_of_le_one_left (sq_nonneg _) hinv_le).trans
      (pow_le_pow_left₀ (abs_nonneg _) (abs_cylSwirlComp_le1 hMw r θ z) 2)
  have hb1 := mul_le_mul (abs_cylRadialComp_le1 hMw r θ z)
    (abs_cylPartialR_cylRadialComp_le hw hr_pos θ z) (abs_nonneg _) hMw_pos.le
  have hb2 := mul_le_mul (abs_cylSwirlComp_le1 hMw r θ z)
    (abs_inv_mul_cylPartialTheta_sub_swirl_le hw hr_pos θ z) (abs_nonneg _) hMw_pos.le
  have hb3 := mul_le_mul (abs_cylAxialComp_le1 hMw r θ z)
    (abs_cylPartialZ_cylRadialComp_le hw hr_pos θ z) (abs_nonneg _) hMw_pos.le
  have heq_alg : cylRadialComp w r θ z * cylPartialR (cylRadialComp w) r θ z +
      (cylSwirlComp w r θ z *
          (r⁻¹ * (cylPartialTheta (cylRadialComp w) r θ z - cylSwirlComp w r θ z)) +
        r⁻¹ * cylSwirlComp w r θ z ^ 2) +
      cylAxialComp w r θ z * cylPartialZ (cylRadialComp w) r θ z =
      cylRadialComp w r θ z * cylPartialR (cylRadialComp w) r θ z +
      cylSwirlComp w r θ z *
        (r⁻¹ * (cylPartialTheta (cylRadialComp w) r θ z - cylSwirlComp w r θ z)) +
      cylAxialComp w r θ z * cylPartialZ (cylRadialComp w) r θ z +
      r⁻¹ * cylSwirlComp w r θ z ^ 2 := by ring
  rw [heq_alg]; linarith

private lemma abs_advection_axial_le {R : ℝ} (hR : 2 ≤ R)
    {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hw : ContDiff ℝ ∞ w) {Mw : ℝ} (hMw_pos : 0 < Mw) (hMw : ∀ x, ‖w x‖ ≤ Mw)
    {r : ℝ} (hr : r ∈ Icc (R - 1) R) (θ z : ℝ) :
    |cylAdvectionReg1 w (cylAxialComp w) r θ z| ≤
      3 * Mw * Real.sqrt (gradNormSq3 w (cylPoint r θ z)) := by
  have hr_pos : 0 < r := by linarith [hr.1]
  rw [cylAdvectionReg1_eq_of_one_le w _ (by linarith [hr.1]), cylAdvection_def,
    show r⁻¹ * cylSwirlComp w r θ z * cylPartialTheta (cylAxialComp w) r θ z =
      cylSwirlComp w r θ z * (r⁻¹ * cylPartialTheta (cylAxialComp w) r θ z) by ring]
  have h1 := abs_add_le
    (cylRadialComp w r θ z * cylPartialR (cylAxialComp w) r θ z +
      cylSwirlComp w r θ z * (r⁻¹ * cylPartialTheta (cylAxialComp w) r θ z))
    (cylAxialComp w r θ z * cylPartialZ (cylAxialComp w) r θ z)
  have h2 := abs_add_le (cylRadialComp w r θ z * cylPartialR (cylAxialComp w) r θ z)
    (cylSwirlComp w r θ z * (r⁻¹ * cylPartialTheta (cylAxialComp w) r θ z))
  rw [abs_mul] at h1
  rw [abs_mul, abs_mul] at h2
  linarith [mul_le_mul (abs_cylRadialComp_le1 hMw r θ z)
      (abs_cylPartialR_cylAxialComp_le hw hr_pos θ z) (abs_nonneg _) hMw_pos.le,
    mul_le_mul (abs_cylSwirlComp_le1 hMw r θ z)
      (abs_inv_mul_cylPartialTheta_cylAxialComp_le hw hr_pos θ z) (abs_nonneg _) hMw_pos.le,
    mul_le_mul (abs_cylAxialComp_le1 hMw r θ z)
      (abs_cylPartialZ_cylAxialComp_le hw hr_pos θ z) (abs_nonneg _) hMw_pos.le]

private lemma abs_sum6_le (a b c d e f : ℝ) :
    |a + b + c + d + e + f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := by
  linarith [abs_add_le (a + b + c + d + e) f, abs_add_le (a + b + c + d) e,
    abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]

private lemma abs_sum8_le1 (a b c d e f g h : ℝ) :
    |a + b + c + d + e + f + g + h| ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| + |h| := by
  linarith [abs_sum6_le a b c d e f, abs_add_le (a + b + c + d + e + f + g) h,
    abs_add_le (a + b + c + d + e + f) g]

end Helpers

section EnergyAndBoxBounds

private lemma energyFluxI3_eq_polar1
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ ∞ u) (hp : ContDiff ℝ ∞ p) (pR : ℝ) {R : ℝ} (hR : 2 ≤ R) :
    energyFluxI3 u p pR R =
      -boxIntP R (fun r θ z ↦ (p (cylPoint r θ z) - pR) * (r * cylRadialComp u r θ z)) := by
  rw [energyFluxI3_def]; congr 1
  have hc0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  have hc1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
  have hr2 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 ^ 2 + x 1 ^ 2) :=
    (hc0.pow 2).add (hc1.pow 2)
  have hclosed : IsClosed (slabAnnulus R) := by
    rw [slabAnnulus_def]; exact (isClosed_le continuous_const hr2).inter
      ((isClosed_le hr2 continuous_const).inter
        (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))
  have hcongr : (∫ x in slabAnnulus R, (p x - pR) * radialCompAt u x) =
      ∫ x in slabAnnulus R,
        (p x - pR) * ((u x 0 * x 0 + u x 1 * x 1) / max 1 (Real.sqrt (x 0 ^ 2 + x 1 ^ 2))) :=
    setIntegral_congr_fun hclosed.measurableSet fun x hx ↦ by
      have hx1 : (R - 1) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 := hx.1
      have hge1 : (1 : ℝ) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 := by nlinarith [hx1, hR]
      rw [radialCompAt_def, max_eq_right (Real.le_sqrt_of_sq_le hge1)]
  have hFc : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (p x - pR) *
        ((u x 0 * x 0 + u x 1 * x 1) / max 1 (Real.sqrt (x 0 ^ 2 + x 1 ^ 2)))) :=
    (hp.continuous.sub continuous_const).mul
      ((((hc0.comp hu.continuous).mul hc0).add ((hc1.comp hu.continuous).mul hc1)).div
        (continuous_const.max hr2.sqrt)
        fun x ↦ by linarith [le_max_left (1 : ℝ) (Real.sqrt (x 0 ^ 2 + x 1 ^ 2))])
  rw [hcongr, integral_slabAnnulus_eq_polar hFc hR]
  refine boxIntP_congr R fun r hr θ _ z _ ↦ ?_
  have hr_pos : 0 < r := by linarith [hr.1]
  have hden : max 1 (Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2)) = r := by
    rw [show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 by
      calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
          = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one],
      Real.sqrt_sq hr_pos.le]; exact max_eq_right (by linarith [hr.1])
  simp only [cylPoint_def, vec3_zero, vec3_one, hden, cylRadialComp_def]; field_simp [hr_pos.ne']

private lemma annulusDirichletEnergy_eq_add1
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (hb : ContDiff ℝ ∞ b) {R : ℝ} (hR : 2 ≤ R) :
    annulusDirichletEnergy u b R =
      boxIntP R (fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r) +
      boxIntP R (fun r θ z ↦ gradNormSq3 b (cylPoint r θ z) * r) := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦
      gradNormSq3 u x + gradNormSq3 b x) :=
    (continuous_gradNormSq3P hu).add (continuous_gradNormSq3P hb)
  have hpol : annulusDirichletEnergy u b R =
      boxIntP R (fun r θ z ↦
        gradNormSq3 u (cylPoint r θ z) * r + gradNormSq3 b (cylPoint r θ z) * r) := by
    rw [annulusDirichletEnergy_def, integral_slabAnnulus_eq_polar hcont hR]
    exact boxIntP_congr R fun r _ θ _ z _ ↦ by ring
  have hEu_int : IntegrableOn
      (fun q : (ℝ × ℝ) × ℝ ↦ gradNormSq3 u (cylPoint q.1.1 q.1.2 q.2) * q.1.1)
      (boxDomP R) volume :=
    integrableOn_box3DP_of_continuous (h := fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r)
      (((continuous_gradNormSq3P hu).comp continuous_cylPoint3P).mul
        (continuous_fst.comp continuous_fst))
  have hEb_int : IntegrableOn
      (fun q : (ℝ × ℝ) × ℝ ↦ gradNormSq3 b (cylPoint q.1.1 q.1.2 q.2) * q.1.1)
      (boxDomP R) volume :=
    integrableOn_box3DP_of_continuous (h := fun r θ z ↦ gradNormSq3 b (cylPoint r θ z) * r)
      (((continuous_gradNormSq3P hb).comp continuous_cylPoint3P).mul
        (continuous_fst.comp continuous_fst))
  rw [hpol, boxIntP_add hR hEu_int hEb_int]

private lemma annulusDirichletEnergy_pieces1
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (hb : ContDiff ℝ ∞ b) {R : ℝ} (hR : 2 ≤ R) :
    Real.sqrt (boxIntP R (fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r)) ≤
      Real.sqrt (annulusDirichletEnergy u b R) ∧
    Real.sqrt (boxIntP R (fun r θ z ↦ gradNormSq3 b (cylPoint r θ z) * r)) ≤
      Real.sqrt (annulusDirichletEnergy u b R) := by
  rw [annulusDirichletEnergy_eq_add1 hu hb hR]
  have hEu : 0 ≤ boxIntP R (fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r) :=
    boxIntP_nonneg fun r hr _ _ _ _ ↦ mul_nonneg (gradNormSq3_nonneg u _) (by linarith [hr.1])
  have hEb : 0 ≤ boxIntP R (fun r θ z ↦ gradNormSq3 b (cylPoint r θ z) * r) :=
    boxIntP_nonneg fun r hr _ _ _ _ ↦ mul_nonneg (gradNormSq3_nonneg b _) (by linarith [hr.1])
  exact ⟨Real.sqrt_le_sqrt (by linarith), Real.sqrt_le_sqrt (by linarith)⟩

private lemma radial_poincare_energy_le1
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (hper_u : IsPeriodicInZ u)
    (hdiv_u : ∀ x, divergence3 u x = 0) (haxi_u : IsAxisymmetricCylComp (cylSwirlComp u))
    {R : ℝ} (hR : 2 ≤ R) :
    boxIntP R (fun r θ z ↦ cylRadialComp u r θ z ^ 2 * r) ≤
      boxIntP R (fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r) := by
  have hpz := contDiff_cylPartialZ (contDiff_cylRadialCompP hu)
  have hc1 : IntegrableOn
      (fun q : (ℝ × ℝ) × ℝ ↦ cylPartialZ (cylRadialComp u) q.1.1 q.1.2 q.2 ^ 2 * q.1.1)
      (boxDomP R) volume :=
    integrableOn_box3DP_of_continuous
      (h := fun r θ z ↦ cylPartialZ (cylRadialComp u) r θ z ^ 2 * r)
      ((hpz.continuous.pow 2).mul (continuous_fst.comp continuous_fst))
  have hc2 : IntegrableOn
      (fun q : (ℝ × ℝ) × ℝ ↦ gradNormSq3 u (cylPoint q.1.1 q.1.2 q.2) * q.1.1)
      (boxDomP R) volume :=
    integrableOn_box3DP_of_continuous (h := fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r)
      (((continuous_gradNormSq3P hu).comp continuous_cylPoint3P).mul
        (continuous_fst.comp continuous_fst))
  have hpoinc := poincare_annulus_radial hu hper_u hdiv_u (Or.inl haxi_u) hR
  simp_rw [← cylPartialZ_def] at hpoinc
  refine hpoinc.trans (boxIntP_mono hR hc1 hc2 fun r hr θ _ z _ ↦ ?_)
  have hr_pos : 0 < r := by linarith [hr.1]
  refine mul_le_mul_of_nonneg_right ?_ hr_pos.le
  have hle := abs_cylPartialZ_cylRadialComp_le hu hr_pos θ z
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) hle 2).trans_eq (Real.sq_sqrt (gradNormSq3_nonneg u _))

private lemma sqrt_boxIntP_sq_le_sqrt_div_r1 {R : ℝ} (hR : 2 ≤ R)
    {F : ℝ → ℝ → ℝ → ℝ} (hFc : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2))
    {E : ℝ} (hE : boxIntP R (fun r θ z ↦ F r θ z ^ 2 * r) ≤ E) :
    Real.sqrt (boxIntP R (fun r θ z ↦ F r θ z ^ 2)) ≤ Real.sqrt (2 / R) * Real.sqrt E := by
  have hR_pos : 0 < R := by linarith
  have h1c : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2 ^ 2) (boxDomP R) volume :=
    integrableOn_box3DP_of_continuous (h := fun r θ z ↦ F r θ z ^ 2) (hFc.pow 2)
  have h2c : IntegrableOn
      (fun q : (ℝ × ℝ) × ℝ ↦ (2 / R) * (F q.1.1 q.1.2 q.2 ^ 2 * q.1.1)) (boxDomP R) volume :=
    (integrableOn_box3DP_of_continuous (h := fun r θ z ↦ F r θ z ^ 2 * r)
      ((hFc.pow 2).mul (continuous_fst.comp continuous_fst))).const_mul (2 / R)
  have hmono : boxIntP R (fun r θ z ↦ F r θ z ^ 2) ≤
      boxIntP R (fun r θ z ↦ (2 / R) * (F r θ z ^ 2 * r)) :=
    boxIntP_mono hR h1c h2c fun r hr θ _ z _ ↦ by
      have h1 : 1 ≤ (2 / R) * r :=
        (by field_simp [hR_pos.ne'] : (1 : ℝ) = (2 / R) * (R / 2)).le.trans
          (mul_le_mul_of_nonneg_left (by linarith [hr.1]) (by positivity))
      nlinarith [sq_nonneg (F r θ z)]
  simp_rw [boxIntP_def, intervalIntegral.integral_const_mul] at hmono
  exact (Real.sqrt_le_sqrt (hmono.trans (mul_le_mul_of_nonneg_left hE (by positivity)))).trans_eq
    (Real.sqrt_mul (by positivity) E)

private lemma abs_boxIntP_grad_pair_bound {R : ℝ} (hR : 2 ≤ R)
    {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hw : ContDiff ℝ ∞ w) {F : ℝ → ℝ → ℝ → ℝ}
    (hFc : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2))
    {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ r ∈ Icc (R - 1) R, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ z ∈ Icc (0 : ℝ) 1,
      |F r θ z| ≤ M * Real.sqrt (gradNormSq3 w (cylPoint r θ z)))
    {ψ : ℝ → ℝ → ℝ → ℝ}
    (hψm : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ ψ q.1.1 q.1.2 q.2))
    (hψsq : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ ψ q.1.1 q.1.2 q.2 ^ 2) (boxDomP R) volume)
    {K E_psi : ℝ}
    (hψ_le : Real.sqrt (boxIntP R (fun r θ z ↦ ψ r θ z ^ 2)) ≤ K * R ^ ((1 : ℝ) / 2) * E_psi) :
    |boxIntP R (fun r θ z ↦ F r θ z * ψ r θ z)| ≤
      M * Real.sqrt 2 * K *
        Real.sqrt (boxIntP R (fun r θ z ↦ gradNormSq3 w (cylPoint r θ z) * r)) * E_psi := by
  have hR_pos : 0 < R := by linarith
  have hweighted : boxIntP R (fun r θ z ↦ F r θ z ^ 2 * r) ≤
      M ^ 2 * boxIntP R (fun r θ z ↦ gradNormSq3 w (cylPoint r θ z) * r) := by
    have h1c : IntegrableOn
        (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2 ^ 2 * q.1.1) (boxDomP R) volume :=
      integrableOn_box3DP_of_continuous (h := fun r θ z ↦ F r θ z ^ 2 * r)
        ((hFc.pow 2).mul (continuous_fst.comp continuous_fst))
    have h2c : IntegrableOn
        (fun q : (ℝ × ℝ) × ℝ ↦ M ^ 2 * (gradNormSq3 w (cylPoint q.1.1 q.1.2 q.2) * q.1.1))
        (boxDomP R) volume :=
      (integrableOn_box3DP_of_continuous (h := fun r θ z ↦ gradNormSq3 w (cylPoint r θ z) * r)
        (((continuous_gradNormSq3P hw).comp continuous_cylPoint3P).mul
          (continuous_fst.comp continuous_fst))).const_mul (M ^ 2)
    have hm : boxIntP R (fun r θ z ↦ F r θ z ^ 2 * r) ≤
        boxIntP R (fun r θ z ↦ M ^ 2 * (gradNormSq3 w (cylPoint r θ z) * r)) :=
      boxIntP_mono hR h1c h2c fun r hr θ hθ z hz ↦ by
        rw [← sq_abs]
        have hsq : |F r θ z| ^ 2 ≤ M ^ 2 * gradNormSq3 w (cylPoint r θ z) :=
          (pow_le_pow_left₀ (abs_nonneg _) (hF r hr θ hθ z hz) 2).trans_eq
            (by rw [mul_pow, Real.sq_sqrt (gradNormSq3_nonneg w _)])
        have hr_pos : 0 < r := by linarith [hr.1]
        nlinarith
    simp_rw [boxIntP_def, intervalIntegral.integral_const_mul] at hm; exact hm
  have hF_L2 := sqrt_boxIntP_sq_le_sqrt_div_r1 hR hFc hweighted
  rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM, Real.sqrt_div zero_le_two, Real.sqrt_eq_rpow R,
    div_eq_mul_inv] at hF_L2
  have hprod := (abs_boxIntP_mul_le_sqrt hR hFc.measurable hψm
    (integrableOn_box3DP_of_continuous (h := fun r θ z ↦ F r θ z ^ 2) (hFc.pow 2)) hψsq).trans
    (mul_le_mul hF_L2 hψ_le (Real.sqrt_nonneg _) (by positivity))
  have hrpow : (R ^ ((1 : ℝ) / 2))⁻¹ * R ^ ((1 : ℝ) / 2) = 1 :=
    inv_mul_cancel₀ (Real.rpow_pos_of_pos hR_pos _).ne'
  refine hprod.trans_eq ?_
  calc _ = M * Real.sqrt 2 * K * ((R ^ ((1 : ℝ) / 2))⁻¹ * R ^ ((1 : ℝ) / 2)) *
          Real.sqrt (boxIntP R (fun r θ z ↦ gradNormSq3 w (cylPoint r θ z) * r)) * E_psi := by ring
    _ = M * Real.sqrt 2 * K *
          Real.sqrt (boxIntP R (fun r θ z ↦ gradNormSq3 w (cylPoint r θ z) * r)) * E_psi := by
        rw [hrpow, mul_one]

private lemma abs_boxIntP_const_pair_bound {R : ℝ} (hR : 2 ≤ R)
    {F : ℝ → ℝ → ℝ → ℝ} (hFc : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2))
    {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ r ∈ Icc (R - 1) R, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ z ∈ Icc (0 : ℝ) 1,
      |F r θ z| ≤ M)
    {ψ : ℝ → ℝ → ℝ → ℝ}
    (hψm : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ ψ q.1.1 q.1.2 q.2))
    (hψsq : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ ψ q.1.1 q.1.2 q.2 ^ 2) (boxDomP R) volume)
    {K E_psi : ℝ}
    (hψ_le : Real.sqrt (boxIntP R (fun r θ z ↦ ψ r θ z ^ 2)) ≤ K * R ^ ((1 : ℝ) / 2) * E_psi) :
    |boxIntP R (fun r θ z ↦ F r θ z * ψ r θ z)| ≤
      M * Real.sqrt (2 * Real.pi) * K * R ^ ((1 : ℝ) / 2) * E_psi := by
  have hm : boxIntP R (fun r θ z ↦ F r θ z ^ 2) ≤ boxIntP R (fun _ _ _ ↦ M ^ 2) :=
    boxIntP_mono hR
      (integrableOn_box3DP_of_continuous (h := fun r θ z ↦ F r θ z ^ 2) (hFc.pow 2))
      (integrableOn_box3DP_of_continuous (h := fun _ _ _ ↦ M ^ 2) continuous_const)
      fun r hr θ hθ z hz ↦ by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hF r hr θ hθ z hz) 2
  simp only [boxIntP_def, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
  rw [show (R - (R - 1)) * (2 * Real.pi * (1 * M ^ 2)) = (M * Real.sqrt (2 * Real.pi)) ^ 2 by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring] at hm
  have hF_L2 := (Real.sqrt_le_sqrt hm).trans_eq (Real.sqrt_sq (by positivity))
  exact ((abs_boxIntP_mul_le_sqrt hR hFc.measurable hψm
    (integrableOn_box3DP_of_continuous (h := fun r θ z ↦ F r θ z ^ 2) (hFc.pow 2)) hψsq).trans
    (mul_le_mul hF_L2 hψ_le (Real.sqrt_nonneg _) (by positivity))).trans_eq (by ring)

private lemma abs_boxIntP_grad_plus_const_bound {R : ℝ} (hR : 2 ≤ R)
    {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hw : ContDiff ℝ ∞ w) {F : ℝ → ℝ → ℝ → ℝ}
    (hFc : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2))
    {M1 M2 : ℝ} (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (hF : ∀ r ∈ Icc (R - 1) R, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ z ∈ Icc (0 : ℝ) 1,
      |F r θ z| ≤ M1 * Real.sqrt (gradNormSq3 w (cylPoint r θ z)) + M2)
    {ψ : ℝ → ℝ → ℝ → ℝ}
    (hψm : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ ψ q.1.1 q.1.2 q.2))
    (hψsq : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ ψ q.1.1 q.1.2 q.2 ^ 2) (boxDomP R) volume)
    {K E_psi : ℝ}
    (hψ_le : Real.sqrt (boxIntP R (fun r θ z ↦ ψ r θ z ^ 2)) ≤ K * R ^ ((1 : ℝ) / 2) * E_psi) :
    |boxIntP R (fun r θ z ↦ F r θ z * ψ r θ z)| ≤
      M1 * Real.sqrt 2 * K *
        Real.sqrt (boxIntP R (fun r θ z ↦ gradNormSq3 w (cylPoint r θ z) * r)) * E_psi +
      M2 * Real.sqrt (2 * Real.pi) * K * R ^ ((1 : ℝ) / 2) * E_psi := by
  let G1 : ℝ → ℝ → ℝ → ℝ := fun r θ z ↦ M1 * Real.sqrt (gradNormSq3 w (cylPoint r θ z))
  have hG1c : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ G1 q.1.1 q.1.2 q.2) :=
    continuous_const.mul ((continuous_gradNormSq3P hw).comp continuous_cylPoint3P).sqrt
  have hψm_abs : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ |ψ q.1.1 q.1.2 q.2|) :=
    continuous_abs.measurable.comp hψm
  have hM2c : Continuous (fun _ : (ℝ × ℝ) × ℝ ↦ M2) := continuous_const
  have hint_prod := integrableOn_cont_mul_meas_box3DP R hFc hψm hψsq
  have hint_neg : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ -(F q.1.1 q.1.2 q.2 * ψ q.1.1 q.1.2 q.2))
      (boxDomP R) volume := hint_prod.neg
  have hint_g1 := integrableOn_cont_mul_meas_box3DP R (g₂ := fun r θ z ↦ |ψ r θ z|)
    hG1c hψm_abs (by simpa [sq_abs] using hψsq)
  have hint_g2 := integrableOn_cont_mul_meas_box3DP R
    (g₁ := fun _ _ _ ↦ M2) (g₂ := fun r θ z ↦ |ψ r θ z|)
    hM2c hψm_abs (by simpa [sq_abs] using hψsq)
  have hint_sum : IntegrableOn
      (fun q : (ℝ × ℝ) × ℝ ↦ G1 q.1.1 q.1.2 q.2 * |ψ q.1.1 q.1.2 q.2| + M2 * |ψ q.1.1 q.1.2 q.2|)
      (boxDomP R) volume := hint_g1.add hint_g2
  have habs : |boxIntP R (fun r θ z ↦ F r θ z * ψ r θ z)| ≤
      boxIntP R (fun r θ z ↦ G1 r θ z * |ψ r θ z| + M2 * |ψ r θ z|) := by
    rw [abs_le]
    refine ⟨?_, boxIntP_mono hR hint_prod hint_sum fun r hr θ hθ z hz ↦ ?_⟩
    · have h1 : boxIntP R (fun r θ z ↦ -(F r θ z * ψ r θ z)) ≤
          boxIntP R (fun r θ z ↦ G1 r θ z * |ψ r θ z| + M2 * |ψ r θ z|) :=
        boxIntP_mono hR hint_neg hint_sum fun r hr θ hθ z hz ↦ by
          have hb := mul_le_mul_of_nonneg_right (hF r hr θ hθ z hz) (abs_nonneg (ψ r θ z))
          have hneg : -(F r θ z * ψ r θ z) ≤ |F r θ z| * |ψ r θ z| := by
            rw [← abs_mul]; exact neg_le_abs _
          dsimp only [G1]; linarith
      rw [boxIntP_neg] at h1; linarith
    · have hb := mul_le_mul_of_nonneg_right (hF r hr θ hθ z hz) (abs_nonneg (ψ r θ z))
      have hpos : F r θ z * ψ r θ z ≤ |F r θ z| * |ψ r θ z| := by
        rw [← abs_mul]; exact le_abs_self _
      dsimp only [G1]; linarith
  rw [boxIntP_add hR hint_g1 hint_g2] at habs
  have hψ_abs_sq : boxIntP R (fun r θ z ↦ |ψ r θ z| ^ 2) = boxIntP R (fun r θ z ↦ ψ r θ z ^ 2) := by
    simp only [sq_abs]
  have hb1 := (le_abs_self _).trans (abs_boxIntP_grad_pair_bound hR hw hG1c hM1
    (fun _ _ _ _ _ _ ↦ by dsimp only [G1]; rw [abs_of_nonneg (by positivity)])
    (ψ := fun r θ z ↦ |ψ r θ z|) hψm_abs (by simpa [sq_abs] using hψsq)
    (by rw [hψ_abs_sq]; exact hψ_le))
  have hb2 := (le_abs_self _).trans (abs_boxIntP_const_pair_bound hR
    (F := fun _ _ _ ↦ M2) hM2c hM2 (fun _ _ _ _ _ _ ↦ by rw [abs_of_nonneg hM2])
    (ψ := fun r θ z ↦ |ψ r θ z|) hψm_abs (by simpa [sq_abs] using hψsq)
    (by rw [hψ_abs_sq]; exact hψ_le))
  linarith

private lemma abs_boxIntP_theta_second_bound {R : ℝ} (hR : 2 ≤ R)
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) {G : ℝ → ℝ → ℝ → ℝ}
    (hGc : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2))
    (hG : ∀ {r : ℝ}, 0 < r → ∀ θ z, |G r θ z| ≤ Real.sqrt (gradNormSq3 u (cylPoint r θ z)))
    {dθ_ψ : ℝ → ℝ → ℝ → ℝ}
    (hdθ_m : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ dθ_ψ q.1.1 q.1.2 q.2))
    (hdθ_sq : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ dθ_ψ q.1.1 q.1.2 q.2 ^ 2) (boxDomP R) volume)
    {Mu A B : ℝ} (hMu : 0 ≤ Mu) (hB : 0 ≤ B)
    (hdθ_le : Real.sqrt (boxIntP R (fun r θ z ↦ dθ_ψ r θ z ^ 2)) ≤
      A * R ^ ((3 : ℝ) / 2) *
        Real.sqrt (boxIntP R (fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r)) + B * R * Mu) :
    |boxIntP R (fun r θ z ↦ (invR1 r * G r θ z) * dθ_ψ r θ z)| ≤
      2 * Real.sqrt 2 * A * boxIntP R (fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r) +
      2 * Real.sqrt 2 * B * Mu * R ^ ((1 : ℝ) / 2) *
        Real.sqrt (boxIntP R (fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r)) := by
  have hR_pos : 0 < R := by linarith
  set Eu : ℝ := boxIntP R (fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r)
  have hEu_nn : 0 ≤ Eu := boxIntP_nonneg (R := R) fun r hr _ _ _ _ ↦
    mul_nonneg (gradNormSq3_nonneg u _) (by linarith [hr.1])
  have hFc : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ invR1 q.1.1 * G q.1.1 q.1.2 q.2) :=
    continuous_invR1.mul hGc
  have hweighted : boxIntP R (fun r θ z ↦ (invR1 r * G r θ z) ^ 2 * r) ≤ (2 / R) ^ 2 * Eu := by
    have h1c : IntegrableOn
        (fun q : (ℝ × ℝ) × ℝ ↦ (invR1 q.1.1 * G q.1.1 q.1.2 q.2) ^ 2 * q.1.1)
        (boxDomP R) volume :=
      integrableOn_box3DP_of_continuous (h := fun r θ z ↦ (invR1 r * G r θ z) ^ 2 * r)
        ((hFc.pow 2).mul (continuous_fst.comp continuous_fst))
    have h2c : IntegrableOn
        (fun q : (ℝ × ℝ) × ℝ ↦ (2 / R) ^ 2 * (gradNormSq3 u (cylPoint q.1.1 q.1.2 q.2) * q.1.1))
        (boxDomP R) volume :=
      (integrableOn_box3DP_of_continuous (h := fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r)
        (((continuous_gradNormSq3P hu).comp continuous_cylPoint3P).mul
          (continuous_fst.comp continuous_fst))).const_mul ((2 / R) ^ 2)
    have hm : boxIntP R (fun r θ z ↦ (invR1 r * G r θ z) ^ 2 * r) ≤
        boxIntP R (fun r θ z ↦ (2 / R) ^ 2 * (gradNormSq3 u (cylPoint r θ z) * r)) :=
      boxIntP_mono hR h1c h2c fun r hr θ _ z _ ↦ by
        have hr_pos : 0 < r := by linarith [hr.1]
        have hr_one : 1 ≤ r := by linarith [hr.1]
        rw [← sq_abs, invR1_eq_inv hr_one, abs_mul, abs_of_nonneg (inv_nonneg.2 hr_pos.le)]
        have hinv_le : r⁻¹ ≤ 2 / R :=
          (inv_anti₀ (show 0 < R / 2 by linarith) (by linarith [hr.1])).trans_eq (inv_div R 2)
        have h1 : r⁻¹ * |G r θ z| ≤ (2 / R) * Real.sqrt (gradNormSq3 u (cylPoint r θ z)) :=
          mul_le_mul hinv_le (hG hr_pos θ z) (abs_nonneg _) (by positivity)
        have hsq := (pow_le_pow_left₀ (mul_nonneg (inv_nonneg.2 hr_pos.le) (abs_nonneg _))
          h1 2).trans_eq (by rw [mul_pow, Real.sq_sqrt (gradNormSq3_nonneg u _)])
        nlinarith
    simp_rw [boxIntP_def, intervalIntegral.integral_const_mul] at hm; exact hm
  have hF_L2 : Real.sqrt (boxIntP R (fun r θ z ↦ (invR1 r * G r θ z) ^ 2)) ≤
      2 * Real.sqrt 2 * R ^ (-(3 : ℝ) / 2) * Real.sqrt Eu := by
    have h1 := sqrt_boxIntP_sq_le_sqrt_div_r1 hR hFc hweighted
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
      Real.sqrt_div zero_le_two, Real.sqrt_eq_rpow R] at h1
    refine h1.trans_eq ?_
    have hrpow : R⁻¹ * (R ^ ((1 : ℝ) / 2))⁻¹ = R ^ (-(3 : ℝ) / 2) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_neg hR_pos.le, ← Real.rpow_add hR_pos]
      norm_num
    calc Real.sqrt 2 / R ^ ((1 : ℝ) / 2) * (2 / R * Real.sqrt Eu)
        = 2 * Real.sqrt 2 * (R⁻¹ * (R ^ ((1 : ℝ) / 2))⁻¹) * Real.sqrt Eu := by ring
      _ = 2 * Real.sqrt 2 * R ^ (-(3 : ℝ) / 2) * Real.sqrt Eu := by rw [hrpow]
  have hprod := (abs_boxIntP_mul_le_sqrt hR hFc.measurable hdθ_m
    (integrableOn_box3DP_of_continuous (h := fun r θ z ↦ (invR1 r * G r θ z) ^ 2) (hFc.pow 2))
    hdθ_sq).trans (mul_le_mul hF_L2 hdθ_le (Real.sqrt_nonneg _) (by positivity))
  have hrpow1 : R ^ (-(3 : ℝ) / 2) * R ^ ((3 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hR_pos, neg_div, neg_add_cancel, Real.rpow_zero]
  have hrpow2 : R ^ (-(3 : ℝ) / 2) * R = R ^ (-(1 : ℝ) / 2) := by
    conv_lhs => rhs; rw [← Real.rpow_one R]
    rw [← Real.rpow_add hR_pos]; norm_num
  have hrpow_le : R ^ (-(1 : ℝ) / 2) ≤ R ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hexp : (2 * Real.sqrt 2 * R ^ (-(3 : ℝ) / 2) * Real.sqrt Eu) *
      (A * R ^ ((3 : ℝ) / 2) * Real.sqrt Eu + B * R * Mu) =
      2 * Real.sqrt 2 * A * Eu +
      2 * Real.sqrt 2 * B * Mu * R ^ (-(1 : ℝ) / 2) * Real.sqrt Eu := by
    calc (2 * Real.sqrt 2 * R ^ (-(3 : ℝ) / 2) * Real.sqrt Eu) *
          (A * R ^ ((3 : ℝ) / 2) * Real.sqrt Eu + B * R * Mu)
        = 2 * Real.sqrt 2 * A * (R ^ (-(3 : ℝ) / 2) * R ^ ((3 : ℝ) / 2)) *
            (Real.sqrt Eu * Real.sqrt Eu) +
          2 * Real.sqrt 2 * B * Mu * (R ^ (-(3 : ℝ) / 2) * R) * Real.sqrt Eu := by ring
      _ = 2 * Real.sqrt 2 * A * Eu +
          2 * Real.sqrt 2 * B * Mu * R ^ (-(1 : ℝ) / 2) * Real.sqrt Eu := by
          rw [hrpow1, Real.mul_self_sqrt hEu_nn, hrpow2]; ring
  rw [hexp] at hprod
  have hle : 2 * Real.sqrt 2 * B * Mu * R ^ (-(1 : ℝ) / 2) * Real.sqrt Eu ≤
      2 * Real.sqrt 2 * B * Mu * R ^ ((1 : ℝ) / 2) * Real.sqrt Eu :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrpow_le (by positivity)) (Real.sqrt_nonneg _)
  linarith

end EnergyAndBoxBounds

section FluxDecompositionAndMainTheorem

private lemma bogovskii_full_L2_estimates
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (hper_u : IsPeriodicInZ u)
    (hdiv_u : ∀ x, divergence3 u x = 0) (haxi_u : IsAxisymmetricCylComp (cylSwirlComp u))
    {Mu : ℝ} (hMu_pos : 0 < Mu) (hu_le : ∀ x, ‖u x‖ ≤ Mu) {R : ℝ} (hR : 2 ≤ R)
    {vr vz dr_vr dz_vr dr_vz dz_vz dθ_vr dθ_vz : ℝ → ℝ → ℝ → ℝ}
    (hvr_sq : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ vr q.1.1 q.1.2 q.2 ^ 2) (boxDomP R) volume)
    (hvz_sq : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ vz q.1.1 q.1.2 q.2 ^ 2) (boxDomP R) volume)
    (hdr_vr_sq : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ dr_vr q.1.1 q.1.2 q.2 ^ 2) (boxDomP R) volume)
    (hdz_vr_sq : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ dz_vr q.1.1 q.1.2 q.2 ^ 2) (boxDomP R) volume)
    (hdr_vz_sq : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ dr_vz q.1.1 q.1.2 q.2 ^ 2) (boxDomP R) volume)
    (hdz_vz_sq : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ dz_vz q.1.1 q.1.2 q.2 ^ 2) (boxDomP R) volume)
    (hdθ_vr_sq : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ dθ_vr q.1.1 q.1.2 q.2 ^ 2) (boxDomP R) volume)
    (hdθ_vz_sq : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ dθ_vz q.1.1 q.1.2 q.2 ^ 2) (boxDomP R) volume)
    (hbnd1 : boxIntP R (fun r θ z ↦
        vr r θ z ^ 2 + vz r θ z ^ 2 + dr_vr r θ z ^ 2 + dz_vr r θ z ^ 2 +
          dr_vz r θ z ^ 2 + dz_vz r θ z ^ 2) ≤
      bogovskiiConstP * boxIntP R (fun r θ z ↦ (r * cylRadialComp u r θ z) ^ 2))
    (hbnd2 : boxIntP R (fun r θ z ↦ dθ_vr r θ z ^ 2 + dθ_vz r θ z ^ 2) ≤
      bogovskiiConstP * boxIntP R (fun r θ z ↦ deriv (fun φ ↦ r * cylRadialComp u r φ z) θ ^ 2)) :
    let CB := bogovskiiConstP
    let Eu := boxIntP R (fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r)
    Real.sqrt (boxIntP R (fun r θ z ↦ vr r θ z ^ 2)) ≤
        Real.sqrt CB * R ^ ((1 : ℝ) / 2) * Real.sqrt Eu ∧
      Real.sqrt (boxIntP R (fun r θ z ↦ vz r θ z ^ 2)) ≤
        Real.sqrt CB * R ^ ((1 : ℝ) / 2) * Real.sqrt Eu ∧
      Real.sqrt (boxIntP R (fun r θ z ↦ dr_vr r θ z ^ 2)) ≤
        Real.sqrt CB * R ^ ((1 : ℝ) / 2) * Real.sqrt Eu ∧
      Real.sqrt (boxIntP R (fun r θ z ↦ dz_vr r θ z ^ 2)) ≤
        Real.sqrt CB * R ^ ((1 : ℝ) / 2) * Real.sqrt Eu ∧
      Real.sqrt (boxIntP R (fun r θ z ↦ dr_vz r θ z ^ 2)) ≤
        Real.sqrt CB * R ^ ((1 : ℝ) / 2) * Real.sqrt Eu ∧
      Real.sqrt (boxIntP R (fun r θ z ↦ dz_vz r θ z ^ 2)) ≤
        Real.sqrt CB * R ^ ((1 : ℝ) / 2) * Real.sqrt Eu ∧
      Real.sqrt (boxIntP R (fun r θ z ↦ dθ_vr r θ z ^ 2)) ≤
        Real.sqrt (2 * CB) * R ^ ((3 : ℝ) / 2) * Real.sqrt Eu +
          2 * Real.sqrt (Real.pi * CB) * R * Mu ∧
      Real.sqrt (boxIntP R (fun r θ z ↦ dθ_vz r θ z ^ 2)) ≤
        Real.sqrt (2 * CB) * R ^ ((3 : ℝ) / 2) * Real.sqrt Eu +
          2 * Real.sqrt (Real.pi * CB) * R * Mu := by
  intro CB Eu
  have hR_pos : 0 < R := by linarith
  have hCB_pos : 0 < CB := bogovskiiConstP_pos
  have hEu_nn : 0 ≤ Eu := boxIntP_nonneg (R := R) fun r hr _ _ _ _ ↦
    mul_nonneg (gradNormSq3_nonneg u _) (by linarith [hr.1])
  have hur_cd := contDiff_cylRadialCompP hu
  have h1_rhs : boxIntP R (fun r θ z ↦ (r * cylRadialComp u r θ z) ^ 2) ≤ R * Eu := by
    have h1c : IntegrableOn
        (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1 * cylRadialComp u q.1.1 q.1.2 q.2) ^ 2)
        (boxDomP R) volume :=
      integrableOn_box3DP_of_continuous (h := fun r θ z ↦ (r * cylRadialComp u r θ z) ^ 2)
        (((continuous_fst.comp continuous_fst).mul hur_cd.continuous).pow 2)
    have h2c : IntegrableOn
        (fun q : (ℝ × ℝ) × ℝ ↦ R * (cylRadialComp u q.1.1 q.1.2 q.2 ^ 2 * q.1.1))
        (boxDomP R) volume :=
      (integrableOn_box3DP_of_continuous (h := fun r θ z ↦ cylRadialComp u r θ z ^ 2 * r)
        ((hur_cd.continuous.pow 2).mul (continuous_fst.comp continuous_fst))).const_mul R
    have hm : boxIntP R (fun r θ z ↦ (r * cylRadialComp u r θ z) ^ 2) ≤
        boxIntP R (fun r θ z ↦ R * (cylRadialComp u r θ z ^ 2 * r)) :=
      boxIntP_mono hR h1c h2c fun r hr θ _ z _ ↦ by
        have hr_pos : 0 < r := by linarith [hr.1]
        calc (r * cylRadialComp u r θ z) ^ 2
            = r * (cylRadialComp u r θ z ^ 2 * r) := by ring
          _ ≤ R * (cylRadialComp u r θ z ^ 2 * r) :=
              mul_le_mul_of_nonneg_right hr.2 (mul_nonneg (sq_nonneg _) hr_pos.le)
    simp_rw [boxIntP_def, intervalIntegral.integral_const_mul] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left
      (radial_poincare_energy_le1 hu hper_u hdiv_u haxi_u hR) hR_pos.le)
  have hsum1_le : boxIntP R (fun r θ z ↦
      vr r θ z ^ 2 + vz r θ z ^ 2 + dr_vr r θ z ^ 2 + dz_vr r θ z ^ 2 +
        dr_vz r θ z ^ 2 + dz_vz r θ z ^ 2) ≤
      (Real.sqrt CB * R ^ ((1 : ℝ) / 2) * Real.sqrt Eu) ^ 2 := by
    refine (hbnd1.trans (mul_le_mul_of_nonneg_left h1_rhs hCB_pos.le)).trans_eq ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hCB_pos.le, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt hR_pos.le, Real.sq_sqrt hEu_nn]; ring
  have mk_part1 {g : ℝ → ℝ → ℝ → ℝ}
      (hgsq : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ g q.1.1 q.1.2 q.2 ^ 2) (boxDomP R) volume)
      (hg : ∀ r θ z, g r θ z ^ 2 ≤
        vr r θ z ^ 2 + vz r θ z ^ 2 + dr_vr r θ z ^ 2 + dz_vr r θ z ^ 2 +
          dr_vz r θ z ^ 2 + dz_vz r θ z ^ 2) :
      Real.sqrt (boxIntP R (fun r θ z ↦ g r θ z ^ 2)) ≤
        Real.sqrt CB * R ^ ((1 : ℝ) / 2) * Real.sqrt Eu := by
    have hle := boxIntP_mono hR hgsq
      ((((hvr_sq.add hvz_sq).add hdr_vr_sq).add hdz_vr_sq).add hdr_vz_sq |>.add hdz_vz_sq)
      fun r _ θ _ z _ ↦ hg r θ z
    exact (Real.sqrt_le_sqrt (hle.trans hsum1_le)).trans_eq (Real.sqrt_sq (by positivity))
  have h2_rhs : boxIntP R (fun r θ z ↦ deriv (fun φ ↦ r * cylRadialComp u r φ z) θ ^ 2) ≤
      2 * R ^ 3 * Eu + 4 * Real.pi * R ^ 2 * Mu ^ 2 := by
    have hrc_cd : ContDiff ℝ ∞
        (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1 * cylRadialComp u q.1.1 q.1.2 q.2) :=
      (contDiff_fst.comp contDiff_fst).mul hur_cd
    have hd_cd := contDiff_cylPartialTheta (g := fun r θ z ↦ r * cylRadialComp u r θ z) hrc_cd
    have h_lhs_int : IntegrableOn
        (fun q : (ℝ × ℝ) × ℝ ↦ deriv (fun φ ↦ q.1.1 * cylRadialComp u q.1.1 φ q.2) q.1.2 ^ 2)
        (boxDomP R) volume :=
      integrableOn_box3DP_of_continuous
        (h := fun r θ z ↦ deriv (fun φ ↦ r * cylRadialComp u r φ z) θ ^ 2)
        ((continuous_pow 2).comp (by simpa only [cylPartialTheta_def] using hd_cd.continuous))
    have h_eu_int : IntegrableOn
        (fun q : (ℝ × ℝ) × ℝ ↦ (2 * R ^ 3) * (gradNormSq3 u (cylPoint q.1.1 q.1.2 q.2) * q.1.1))
        (boxDomP R) volume :=
      (integrableOn_box3DP_of_continuous
        (h := fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r)
        (((continuous_gradNormSq3P hu).comp continuous_cylPoint3P).mul
          (continuous_fst.comp continuous_fst))).const_mul (2 * R ^ 3)
    have h_c_int : IntegrableOn
        (fun _ : (ℝ × ℝ) × ℝ ↦ 2 * R ^ 2 * Mu ^ 2) (boxDomP R) volume :=
      integrableOn_box3DP_of_continuous (h := fun _ _ _ ↦ 2 * R ^ 2 * Mu ^ 2)
        continuous_const
    have hm : boxIntP R (fun r θ z ↦ deriv (fun φ ↦ r * cylRadialComp u r φ z) θ ^ 2) ≤
        boxIntP R (fun r θ z ↦
          (2 * R ^ 3) * (gradNormSq3 u (cylPoint r θ z) * r) +
            2 * R ^ 2 * Mu ^ 2) := by
      refine boxIntP_mono hR h_lhs_int (h_eu_int.add h_c_int) fun r hr θ _ z _ ↦ ?_
      have hr_pos : 0 < r := by linarith [hr.1]
      have hdiff_φ : Differentiable ℝ (fun φ : ℝ ↦ cylRadialComp u r φ z) :=
        (hur_cd.comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)).differentiable
          (by simp)
      have hderiv_eq : deriv (fun φ ↦ r * cylRadialComp u r φ z) θ =
          r * (r * (r⁻¹ * (cylPartialTheta (cylRadialComp u) r θ z - cylSwirlComp u r θ z)) +
            cylSwirlComp u r θ z) := by
        rw [deriv_const_mul r (hdiff_φ θ), ← cylPartialTheta_def]
        field_simp [hr_pos.ne']; ring
      have habs_le : |deriv (fun φ ↦ r * cylRadialComp u r φ z) θ| ≤
          r * (r * Real.sqrt (gradNormSq3 u (cylPoint r θ z)) + Mu) := by
        rw [hderiv_eq, abs_mul, abs_of_nonneg hr_pos.le]
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hr_pos.le
        rw [abs_mul, abs_of_nonneg hr_pos.le]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (abs_inv_mul_cylPartialTheta_sub_swirl_le hu hr_pos θ z)
            hr_pos.le)
          (abs_cylSwirlComp_le1 hu_le r θ z)
      have hsq1 : (r * (r * Real.sqrt (gradNormSq3 u (cylPoint r θ z)) + Mu)) ^ 2 ≤
          2 * r ^ 3 * (gradNormSq3 u (cylPoint r θ z) * r) + 2 * r ^ 2 * Mu ^ 2 := by
        set G := Real.sqrt (gradNormSq3 u (cylPoint r θ z))
        have hGsq : G ^ 2 = gradNormSq3 u (cylPoint r θ z) :=
          Real.sq_sqrt (gradNormSq3_nonneg u _)
        have h2ab : (r * G + Mu) ^ 2 ≤ 2 * r ^ 2 * G ^ 2 + 2 * Mu ^ 2 := by
          nlinarith [sq_nonneg (r * G - Mu)]
        calc (r * (r * G + Mu)) ^ 2 = r ^ 2 * (r * G + Mu) ^ 2 := by ring
          _ ≤ r ^ 2 * (2 * r ^ 2 * G ^ 2 + 2 * Mu ^ 2) :=
              mul_le_mul_of_nonneg_left h2ab (sq_nonneg r)
          _ = 2 * r ^ 3 * (G ^ 2 * r) + 2 * r ^ 2 * Mu ^ 2 := by ring
          _ = 2 * r ^ 3 * (gradNormSq3 u (cylPoint r θ z) * r) + 2 * r ^ 2 * Mu ^ 2 := by
              rw [hGsq]
      have hr3 : r ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ hr_pos.le hr.2 3
      have hr2 : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr_pos.le hr.2 2
      have hgn_r_nn : 0 ≤ gradNormSq3 u (cylPoint r θ z) * r :=
        mul_nonneg (gradNormSq3_nonneg u _) hr_pos.le
      have hp : deriv (fun φ ↦ r * cylRadialComp u r φ z) θ ^ 2 ≤
          (r * (r * Real.sqrt (gradNormSq3 u (cylPoint r θ z)) + Mu)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      have hp' := hp.trans hsq1
      nlinarith [sq_nonneg Mu, sq_nonneg R]
    rw [boxIntP_add hR h_eu_int h_c_int] at hm
    simp only [Eu, boxIntP_def, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm ⊢
    exact hm.trans_eq (by ring)
  have hsum2_le : boxIntP R (fun r θ z ↦ dθ_vr r θ z ^ 2 + dθ_vz r θ z ^ 2) ≤
      (Real.sqrt (2 * CB) * R ^ ((3 : ℝ) / 2) * Real.sqrt Eu +
        2 * Real.sqrt (Real.pi * CB) * R * Mu) ^ 2 := by
    have h1 := hbnd2.trans (mul_le_mul_of_nonneg_left h2_rhs hCB_pos.le)
    have hsq_rhs : CB * (2 * R ^ 3 * Eu + 4 * Real.pi * R ^ 2 * Mu ^ 2) =
        (Real.sqrt (2 * CB) * R ^ ((3 : ℝ) / 2) * Real.sqrt Eu) ^ 2 +
        (2 * Real.sqrt (Real.pi * CB) * R * Mu) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by positivity), Real.sq_sqrt hEu_nn, Real.sq_sqrt (by positivity),
        ← Real.rpow_natCast R 3, ← Real.rpow_natCast (R ^ ((3 : ℝ) / 2)) 2,
        ← Real.rpow_mul hR_pos.le]
      norm_num; ring
    have hcross : 0 ≤ 2 * (Real.sqrt (2 * CB) * R ^ ((3 : ℝ) / 2) * Real.sqrt Eu) *
        (2 * Real.sqrt (Real.pi * CB) * R * Mu) := by positivity
    nlinarith
  have mk_part2 {g : ℝ → ℝ → ℝ → ℝ}
      (hgsq : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ g q.1.1 q.1.2 q.2 ^ 2) (boxDomP R) volume)
      (hg : ∀ r θ z, g r θ z ^ 2 ≤ dθ_vr r θ z ^ 2 + dθ_vz r θ z ^ 2) :
      Real.sqrt (boxIntP R (fun r θ z ↦ g r θ z ^ 2)) ≤
        Real.sqrt (2 * CB) * R ^ ((3 : ℝ) / 2) * Real.sqrt Eu +
          2 * Real.sqrt (Real.pi * CB) * R * Mu := by
    have hle := boxIntP_mono hR hgsq (hdθ_vr_sq.add hdθ_vz_sq) fun r _ θ _ z _ ↦ hg r θ z
    exact (Real.sqrt_le_sqrt (hle.trans hsum2_le)).trans_eq (Real.sqrt_sq (by positivity))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mk_part1 hvr_sq fun r θ z ↦ by
      linarith [sq_nonneg (vz r θ z), sq_nonneg (dr_vr r θ z), sq_nonneg (dz_vr r θ z),
        sq_nonneg (dr_vz r θ z), sq_nonneg (dz_vz r θ z)]
  · exact mk_part1 hvz_sq fun r θ z ↦ by
      linarith [sq_nonneg (vr r θ z), sq_nonneg (dr_vr r θ z), sq_nonneg (dz_vr r θ z),
        sq_nonneg (dr_vz r θ z), sq_nonneg (dz_vz r θ z)]
  · exact mk_part1 hdr_vr_sq fun r θ z ↦ by
      linarith [sq_nonneg (vr r θ z), sq_nonneg (vz r θ z), sq_nonneg (dz_vr r θ z),
        sq_nonneg (dr_vz r θ z), sq_nonneg (dz_vz r θ z)]
  · exact mk_part1 hdz_vr_sq fun r θ z ↦ by
      linarith [sq_nonneg (vr r θ z), sq_nonneg (vz r θ z), sq_nonneg (dr_vr r θ z),
        sq_nonneg (dr_vz r θ z), sq_nonneg (dz_vz r θ z)]
  · exact mk_part1 hdr_vz_sq fun r θ z ↦ by
      linarith [sq_nonneg (vr r θ z), sq_nonneg (vz r θ z), sq_nonneg (dr_vr r θ z),
        sq_nonneg (dz_vr r θ z), sq_nonneg (dz_vz r θ z)]
  · exact mk_part1 hdz_vz_sq fun r θ z ↦ by
      linarith [sq_nonneg (vr r θ z), sq_nonneg (vz r θ z), sq_nonneg (dr_vr r θ z),
        sq_nonneg (dz_vr r θ z), sq_nonneg (dr_vz r θ z)]
  · exact mk_part2 hdθ_vr_sq fun r θ z ↦ by linarith [sq_nonneg (dθ_vz r θ z)]
  · exact mk_part2 hdθ_vz_sq fun r θ z ↦ by linarith [sq_nonneg (dθ_vr r θ z)]

private lemma abs_I31_case1_le
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ ∞ u) (hb : ContDiff ℝ ∞ b) (hp : ContDiff ℝ ∞ p)
    (hper_u : IsPeriodicInZ u) (hdiv_u : ∀ x, divergence3 u x = 0)
    (hmom : ∀ x, convective3 u u x + gradient3 p x - convective3 b b x - vecLaplacian3 u x = 0)
    (haxi_u : IsAxisymmetricCylComp (cylSwirlComp u))
    {Mu Mb : ℝ} (hMu_pos : 0 < Mu) (hMb_pos : 0 < Mb)
    (hu_le : ∀ x, ‖u x‖ ≤ Mu) (hb_le : ∀ x, ‖b x‖ ≤ Mb)
    {R : ℝ} (hR : 2 ≤ R)
    {vr dr_vr dz_vr dθ_vr : ℝ → ℝ → ℝ → ℝ}
    (hvr_m : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ vr q.1.1 q.1.2 q.2))
    (hdr_vr_m : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ dr_vr q.1.1 q.1.2 q.2))
    (hdz_vr_m : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ dz_vr q.1.1 q.1.2 q.2))
    (hdθ_vr_m : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ dθ_vr q.1.1 q.1.2 q.2))
    (hvr_sq : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ vr q.1.1 q.1.2 q.2 ^ 2) (boxDomP R) volume)
    (hdr_vr_sq : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ dr_vr q.1.1 q.1.2 q.2 ^ 2) (boxDomP R) volume)
    (hdz_vr_sq : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ dz_vr q.1.1 q.1.2 q.2 ^ 2) (boxDomP R) volume)
    (hdθ_vr_sq : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ dθ_vr q.1.1 q.1.2 q.2 ^ 2) (boxDomP R) volume)
    (hdr_vr_ibp : ∀ {G : ℝ → ℝ → ℝ → ℝ},
      ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) →
      boxIntP R (fun r θ z ↦ G r θ z * dr_vr r θ z) =
        -boxIntP R (fun r θ z ↦ deriv (fun ρ ↦ G ρ θ z) r * vr r θ z))
    (hdz_vr_ibp : ∀ {G : ℝ → ℝ → ℝ → ℝ},
      ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) →
      boxIntP R (fun r θ z ↦ G r θ z * dz_vr r θ z) =
        -boxIntP R (fun r θ z ↦ deriv (fun ζ ↦ G r θ ζ) z * vr r θ z))
    (hdθ_vr_ibp : ∀ {w : ℝ → ℝ}, ContinuousOn w (Icc (R - 1) R) →
      ∀ {H : ℝ → ℝ → ℝ → ℝ}, ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ H q.1.1 q.1.2 q.2) →
      (∀ r θ z, H r (θ + 2 * Real.pi) z = H r θ z) →
      boxIntP R (fun r θ z ↦ w r * H r θ z * dθ_vr r θ z) =
        -boxIntP R (fun r θ z ↦ w r * deriv (fun φ ↦ H r φ z) θ * vr r θ z))
    (hvr_L2 : Real.sqrt (boxIntP R (fun r θ z ↦ vr r θ z ^ 2)) ≤
      Real.sqrt bogovskiiConstP * R ^ ((1 : ℝ) / 2) *
        Real.sqrt (boxIntP R (fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r)))
    (hdr_vr_L2 : Real.sqrt (boxIntP R (fun r θ z ↦ dr_vr r θ z ^ 2)) ≤
      Real.sqrt bogovskiiConstP * R ^ ((1 : ℝ) / 2) *
        Real.sqrt (boxIntP R (fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r)))
    (hdz_vr_L2 : Real.sqrt (boxIntP R (fun r θ z ↦ dz_vr r θ z ^ 2)) ≤
      Real.sqrt bogovskiiConstP * R ^ ((1 : ℝ) / 2) *
        Real.sqrt (boxIntP R (fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r)))
    (hdθ_vr_L2 : Real.sqrt (boxIntP R (fun r θ z ↦ dθ_vr r θ z ^ 2)) ≤
      Real.sqrt (2 * bogovskiiConstP) * R ^ ((3 : ℝ) / 2) *
        Real.sqrt (boxIntP R (fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r)) +
        2 * Real.sqrt (Real.pi * bogovskiiConstP) * R * Mu) :
    let CB := bogovskiiConstP
    let E_tot := Real.sqrt (annulusDirichletEnergy u b R)
    |boxIntP R (fun r θ z ↦ deriv (fun ρ ↦ p (cylPoint ρ θ z)) r * vr r θ z)| ≤
      (4 * Real.sqrt (2 * Real.pi * CB) * Mu +
        2 * (Mu ^ 2 + Mb ^ 2) * Real.sqrt (2 * Real.pi * CB)) *
        R ^ ((1 : ℝ) / 2) * E_tot +
      ((4 + 3 * Mu + 3 * Mb) * Real.sqrt (2 * CB) + 4 * Real.sqrt CB) *
        annulusDirichletEnergy u b R := by
  intro CB E_tot
  have hCB_pos : 0 < CB := bogovskiiConstP_pos
  obtain ⟨hsqrt_Eu, hsqrt_Eb⟩ := annulusDirichletEnergy_pieces1 hu hb hR
  set Eu : ℝ := boxIntP R (fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r)
  set Eb : ℝ := boxIntP R (fun r θ z ↦ gradNormSq3 b (cylPoint r θ z) * r)
  have hEu_nn : 0 ≤ Eu := boxIntP_nonneg (R := R) fun r hr _ _ _ _ ↦
    mul_nonneg (gradNormSq3_nonneg u _) (by linarith [hr.1])
  have hEb_nn : 0 ≤ Eb := boxIntP_nonneg (R := R) fun r hr _ _ _ _ ↦
    mul_nonneg (gradNormSq3_nonneg b _) (by linarith [hr.1])
  have hE_eq := annulusDirichletEnergy_eq_add1 hu hb hR
  have hEu_le : Eu ≤ annulusDirichletEnergy u b R := by rw [hE_eq]; linarith
  have hEuEb_le : Real.sqrt Eb * Real.sqrt Eu ≤ annulusDirichletEnergy u b R := by
    have := mul_le_mul hsqrt_Eb hsqrt_Eu (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rwa [Real.mul_self_sqrt (by rw [hE_eq]; exact add_nonneg hEu_nn hEb_nn)] at this
  have hur_cd := contDiff_cylRadialCompP hu
  have huth_cd := contDiff_cylSwirlCompP hu
  have hbr_cd := contDiff_cylRadialCompP hb
  have hbth_cd := contDiff_cylSwirlCompP hb
  have hdr_ur := contDiff_cylPartialR hur_cd
  have hdth_ur := contDiff_cylPartialTheta hur_cd
  have hdz_ur := contDiff_cylPartialZ hur_cd
  have hdr2_ur := contDiff_cylPartialR hdr_ur
  have hdth2_ur := contDiff_cylPartialTheta hdth_ur
  have hdz2_ur := contDiff_cylPartialZ hdz_ur
  let J1a := -boxIntP R (fun r θ z ↦ cylPartialR (cylRadialComp u) r θ z * dr_vr r θ z)
  let J1b := -boxIntP R (fun r θ z ↦ cylPartialZ (cylRadialComp u) r θ z * dz_vr r θ z)
  let J2 := -boxIntP R (fun r θ z ↦ (invR1 r ^ 2 * cylPartialTheta (cylRadialComp u) r θ z) *
    dθ_vr r θ z)
  let J3 := boxIntP R (fun r θ z ↦ (invR1 r * cylPartialR (cylRadialComp u) r θ z) * vr r θ z)
  let J4 := -boxIntP R (fun r θ z ↦ (cylRadialComp u r θ z * invR1 r ^ 2) * vr r θ z)
  let J5 := boxIntP R (fun r θ z ↦
    (((cylSwirlComp u r θ z) ^ 2 - (cylSwirlComp b r θ z) ^ 2) * invR1 r) * vr r θ z)
  let J6 := -boxIntP R (fun r θ z ↦ cylAdvectionReg1 u (cylRadialComp u) r θ z * vr r θ z)
  let J7 := boxIntP R (fun r θ z ↦ cylAdvectionReg1 b (cylRadialComp b) r θ z * vr r θ z)
  have hI31_eq : boxIntP R (fun r θ z ↦ deriv (fun ρ ↦ p (cylPoint ρ θ z)) r * vr r θ z) =
      J1a + J1b + J2 + J3 + J4 + J5 + J6 + J7 := by
    have hi (F : ℝ → ℝ → ℝ → ℝ)
        (hFc : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2)) :=
      integrableOn_cont_mul_meas_box3DP R hFc hvr_m hvr_sq
    have hi1 := hi _ hdr2_ur.continuous; have hi2 := hi _ hdz2_ur.continuous
    have hi2' := hi
      (fun r θ z ↦ invR1 r ^ 2 * cylPartialTheta (cylPartialTheta (cylRadialComp u)) r θ z)
      ((continuous_invR1.pow 2).mul hdth2_ur.continuous)
    have hi3 := hi (fun r θ z ↦ invR1 r * cylPartialR (cylRadialComp u) r θ z)
      (continuous_invR1.mul hdr_ur.continuous)
    have hi4 := hi (fun r θ z ↦ -(cylRadialComp u r θ z * invR1 r ^ 2))
      (hur_cd.continuous.mul (continuous_invR1.pow 2)).neg
    have hi5 := hi
      (fun r θ z ↦ ((cylSwirlComp u r θ z) ^ 2 - (cylSwirlComp b r θ z) ^ 2) * invR1 r)
      (((huth_cd.continuous.pow 2).sub (hbth_cd.continuous.pow 2)).mul continuous_invR1)
    have hi6 := hi (fun r θ z ↦ -cylAdvectionReg1 u (cylRadialComp u) r θ z)
      (continuous_cylAdvectionReg1 hu hur_cd).neg
    have hi7 := hi _ (continuous_cylAdvectionReg1 hb hbr_cd)
    have h_th_ibp : boxIntP R (fun r θ z ↦
        (invR1 r ^ 2 * cylPartialTheta (cylPartialTheta (cylRadialComp u)) r θ z) * vr r θ z) =
        J2 := by
      have hibp := hdθ_vr_ibp (w := fun r ↦ invR1 r ^ 2)
        (((continuous_const.max continuous_id).inv₀ (fun r ↦ by
          dsimp; linarith [le_max_left (1 : ℝ) r])).pow 2 |>.continuousOn)
        (H := cylPartialTheta (cylRadialComp u)) hdth_ur
        (cylPartialTheta_periodic_two_pi hur_cd (cylRadialComp_periodic_two_pi u))
      have hL : boxIntP R (fun r θ z ↦
          invR1 r ^ 2 * cylPartialTheta (cylRadialComp u) r θ z * dθ_vr r θ z) =
          -J2 := by dsimp only [J2]; ring
      have hR_eq : boxIntP R (fun r θ z ↦
          invR1 r ^ 2 * deriv (fun φ ↦ cylPartialTheta (cylRadialComp u) r φ z) θ * vr r θ z) =
          boxIntP R (fun r θ z ↦
            (invR1 r ^ 2 * cylPartialTheta (cylPartialTheta (cylRadialComp u)) r θ z) * vr r θ z) :=
        boxIntP_congr R fun r _ θ _ z _ ↦ by simp only [cylPartialTheta_def]
      rw [hL, hR_eq] at hibp; linarith
    rw [boxIntP_congr R (g := fun r θ z ↦
        (cylPartialR (cylPartialR (cylRadialComp u)) r θ z * vr r θ z +
          cylPartialZ (cylPartialZ (cylRadialComp u)) r θ z * vr r θ z) +
        ((invR1 r ^ 2 * cylPartialTheta (cylPartialTheta (cylRadialComp u)) r θ z) * vr r θ z +
          (invR1 r * cylPartialR (cylRadialComp u) r θ z) * vr r θ z) +
        (-(cylRadialComp u r θ z * invR1 r ^ 2) * vr r θ z +
          (((cylSwirlComp u r θ z) ^ 2 - (cylSwirlComp b r θ z) ^ 2) * invR1 r) * vr r θ z) +
        (-cylAdvectionReg1 u (cylRadialComp u) r θ z * vr r θ z +
          cylAdvectionReg1 b (cylRadialComp b) r θ z * vr r θ z))
        fun r hr θ _ z _ ↦ by
          have hr_pos : 0 < r := by linarith [hr.1]
          have hr_one : 1 ≤ r := by linarith [hr.1]
          have hm := cyl_momentum_radial hu hb hp hmom hr_pos θ z
          rw [cylLaplacian_def, cylPartialTheta_eq_zero_of_axisym1 haxi_u hr_pos θ z] at hm
          rw [invR1_eq_inv hr_one, cylAdvectionReg1_eq_of_one_le u _ hr_one,
            cylAdvectionReg1_eq_of_one_le b _ hr_one]
          have hm' := congrArg (· * vr r θ z) hm
          simp only [div_eq_mul_inv, inv_pow] at hm' ⊢; linear_combination hm',
      boxIntP_add hR (((hi1.add hi2).add (hi2'.add hi3)).add (hi4.add hi5)) (hi6.add hi7),
      boxIntP_add hR ((hi1.add hi2).add (hi2'.add hi3)) (hi4.add hi5),
      boxIntP_add hR (hi1.add hi2) (hi2'.add hi3), boxIntP_add hR hi1 hi2,
      boxIntP_add hR hi2' hi3, boxIntP_add hR hi4 hi5, boxIntP_add hR hi6 hi7]
    dsimp only [J1a, J1b, J3, J4, J5, J6, J7]
    rw [hdr_vr_ibp hdr_ur, hdz_vr_ibp hdz_ur, h_th_ibp]
    simp only [cylPartialR_def, cylPartialZ_def, neg_mul, boxIntP_neg]; ring
  have b1a : |J1a| ≤ Real.sqrt (2 * CB) * Eu := by
    dsimp only [J1a]; rw [abs_neg]
    refine (abs_boxIntP_grad_pair_bound hR hu hdr_ur.continuous zero_le_one
      (fun r hr θ _ z _ ↦ by
        simpa using abs_cylPartialR_cylRadialComp_le hu (by linarith [hr.1]) θ z)
      hdr_vr_m hdr_vr_sq hdr_vr_L2).trans_eq ?_
    rw [one_mul, ← Real.sqrt_mul zero_le_two, mul_assoc, Real.mul_self_sqrt hEu_nn]
  have b1b : |J1b| ≤ Real.sqrt (2 * CB) * Eu := by
    dsimp only [J1b]; rw [abs_neg]
    refine (abs_boxIntP_grad_pair_bound hR hu hdz_ur.continuous zero_le_one
      (fun r hr θ _ z _ ↦ by
        simpa using abs_cylPartialZ_cylRadialComp_le hu (by linarith [hr.1]) θ z)
      hdz_vr_m hdz_vr_sq hdz_vr_L2).trans_eq ?_
    rw [one_mul, ← Real.sqrt_mul zero_le_two, mul_assoc, Real.mul_self_sqrt hEu_nn]
  have b2 : |J2| ≤ 4 * Real.sqrt CB * Eu +
      4 * Real.sqrt (2 * Real.pi * CB) * Mu * R ^ ((1 : ℝ) / 2) * E_tot := by
    dsimp only [J2]; rw [abs_neg]
    let G_sub : ℝ → ℝ → ℝ → ℝ := fun r θ z ↦
      invR1 r * (cylPartialTheta (cylRadialComp u) r θ z - cylSwirlComp u r θ z)
    have hG_sub_c : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ G_sub q.1.1 q.1.2 q.2) :=
      continuous_invR1.mul (hdth_ur.continuous.sub huth_cd.continuous)
    have hsplit_J2 : boxIntP R (fun r θ z ↦
        (invR1 r ^ 2 * cylPartialTheta (cylRadialComp u) r θ z) * dθ_vr r θ z) =
        boxIntP R (fun r θ z ↦ (invR1 r * G_sub r θ z) * dθ_vr r θ z) +
        boxIntP R (fun r θ z ↦ invR1 r ^ 2 * cylSwirlComp u r θ z * dθ_vr r θ z) := by
      have h1_int := integrableOn_cont_mul_meas_box3DP R (g₁ := fun r θ z ↦ invR1 r * G_sub r θ z)
        (continuous_invR1.mul hG_sub_c) hdθ_vr_m hdθ_vr_sq
      have h2_int := integrableOn_cont_mul_meas_box3DP R
        (g₁ := fun r θ z ↦ invR1 r ^ 2 * cylSwirlComp u r θ z)
        ((continuous_invR1.pow 2).mul huth_cd.continuous) hdθ_vr_m hdθ_vr_sq
      rw [← boxIntP_add hR h1_int h2_int]
      exact boxIntP_congr R fun _ _ _ _ _ _ ↦ by dsimp only [G_sub]; ring
    have hsw_zero :
        boxIntP R (fun r θ z ↦ invR1 r ^ 2 * cylSwirlComp u r θ z * dθ_vr r θ z) = 0 := by
      have hibp := hdθ_vr_ibp (w := fun r ↦ invR1 r ^ 2)
        (((continuous_const.max continuous_id).inv₀ (fun r ↦ by
          dsimp; linarith [le_max_left (1 : ℝ) r])).pow 2).continuousOn
        (H := cylSwirlComp u) huth_cd
        (fun r θ z ↦ by
          simp [cylSwirlComp_def, cylPoint_periodic_two_pi, Real.cos_add_two_pi,
            Real.sin_add_two_pi])
      have h0 : boxIntP R (fun r θ z ↦
          invR1 r ^ 2 * deriv (fun φ ↦ cylSwirlComp u r φ z) θ * vr r θ z) =
          boxIntP R (fun _ _ _ ↦ 0) := by
        refine boxIntP_congr R fun r hr θ _ z _ ↦ ?_
        have hd0 : deriv (fun φ ↦ cylSwirlComp u r φ z) θ = 0 := by
          rw [← cylPartialTheta_def,
            cylPartialTheta_eq_zero_of_axisym1 haxi_u (by linarith [hr.1]) θ z]
        simp [hd0]
      rw [hibp, h0]
      simp [boxIntP_def]
    rw [hsplit_J2, hsw_zero, add_zero]
    refine (abs_boxIntP_theta_second_bound hR hu hG_sub_c
      (fun {r} hr θ z ↦ (abs_invR1_mul_le_abs_inv_mul hr _).trans
        (abs_inv_mul_cylPartialTheta_sub_swirl_le hu hr θ z))
      hdθ_vr_m hdθ_vr_sq hMu_pos.le (by positivity) hdθ_vr_L2).trans ?_
    have hc1 : 2 * Real.sqrt 2 * Real.sqrt (2 * CB) = 4 * Real.sqrt CB := by
      rw [Real.sqrt_mul zero_le_two, ← mul_assoc, mul_assoc (2 : ℝ) (Real.sqrt 2) (Real.sqrt 2),
        Real.mul_self_sqrt zero_le_two]; ring
    have hc2 : 2 * Real.sqrt 2 * (2 * Real.sqrt (Real.pi * CB)) =
        4 * Real.sqrt (2 * Real.pi * CB) := by
      calc 2 * Real.sqrt 2 * (2 * Real.sqrt (Real.pi * CB))
          = 4 * (Real.sqrt 2 * Real.sqrt (Real.pi * CB)) := by ring
        _ = 4 * Real.sqrt (2 * Real.pi * CB) := by rw [← Real.sqrt_mul zero_le_two, mul_assoc]
    rw [hc1, hc2]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsqrt_Eu
      (show (0 : ℝ) ≤ 4 * Real.sqrt (2 * Real.pi * CB) * Mu * R ^ ((1 : ℝ) / 2) by positivity))
  have b3 : |J3| ≤ Real.sqrt (2 * CB) * Eu := by
    have hFc : Continuous
        (fun q : (ℝ × ℝ) × ℝ ↦ invR1 q.1.1 * cylPartialR (cylRadialComp u) q.1.1 q.1.2 q.2) :=
      continuous_invR1.mul hdr_ur.continuous
    refine (abs_boxIntP_grad_pair_bound hR hu hFc zero_le_one
      (fun r hr θ _ z _ ↦
        abs_invR1_mul_grad_le hR (fun h ↦ abs_cylPartialR_cylRadialComp_le hu h) hr θ z)
      hvr_m hvr_sq hvr_L2).trans_eq ?_
    rw [one_mul, ← Real.sqrt_mul zero_le_two, mul_assoc, Real.mul_self_sqrt hEu_nn]
  have b4 : |J4| ≤ Real.sqrt (2 * CB) * Eu := by
    dsimp only [J4]; rw [abs_neg]
    have hFc : Continuous
        (fun q : (ℝ × ℝ) × ℝ ↦ cylRadialComp u q.1.1 q.1.2 q.2 * invR1 q.1.1 ^ 2) :=
      hur_cd.continuous.mul (continuous_invR1.pow 2)
    have h1c : IntegrableOn
        (fun q : (ℝ × ℝ) × ℝ ↦ (cylRadialComp u q.1.1 q.1.2 q.2 * invR1 q.1.1 ^ 2) ^ 2 * q.1.1)
        (boxDomP R) volume :=
      integrableOn_box3DP_of_continuous
        (h := fun r θ z ↦ (cylRadialComp u r θ z * invR1 r ^ 2) ^ 2 * r)
        ((hFc.pow 2).mul (continuous_fst.comp continuous_fst))
    have h2c : IntegrableOn
        (fun q : (ℝ × ℝ) × ℝ ↦ cylRadialComp u q.1.1 q.1.2 q.2 ^ 2 * q.1.1) (boxDomP R) volume :=
      integrableOn_box3DP_of_continuous (h := fun r θ z ↦ cylRadialComp u r θ z ^ 2 * r)
        ((hur_cd.continuous.pow 2).mul (continuous_fst.comp continuous_fst))
    have hsq_le : boxIntP R (fun r θ z ↦ (cylRadialComp u r θ z * invR1 r ^ 2) ^ 2 * r) ≤ Eu := by
      refine (boxIntP_mono hR h1c h2c fun r hr θ _ z _ ↦ ?_).trans
        (radial_poincare_energy_le1 hu hper_u hdiv_u haxi_u hR)
      have hr_one : 1 ≤ r := by linarith [hr.1]
      have hr_pos : 0 < r := by linarith
      rw [invR1_eq_inv hr_one]
      have hinv1 : (r⁻¹ ^ 2) ^ 2 ≤ 1 := pow_le_one₀ (sq_nonneg _)
        (pow_le_one₀ (inv_nonneg.2 hr_pos.le) (inv_le_one_of_one_le₀ hr_one))
      nlinarith [mul_nonneg (sq_nonneg (cylRadialComp u r θ z)) hr_pos.le]
    have hF_L2 := sqrt_boxIntP_sq_le_sqrt_div_r1 hR hFc hsq_le
    rw [Real.sqrt_div zero_le_two, Real.sqrt_eq_rpow R, div_eq_mul_inv] at hF_L2
    have hprod := (abs_boxIntP_mul_le_sqrt hR hFc.measurable hvr_m
      (integrableOn_box3DP_of_continuous
        (h := fun r θ z ↦ (cylRadialComp u r θ z * invR1 r ^ 2) ^ 2) (hFc.pow 2)) hvr_sq).trans
      (mul_le_mul hF_L2 hvr_L2 (Real.sqrt_nonneg _) (by positivity))
    have hR_pos : 0 < R := by linarith
    have hrpow : (R ^ ((1 : ℝ) / 2))⁻¹ * R ^ ((1 : ℝ) / 2) = 1 :=
      inv_mul_cancel₀ (Real.rpow_pos_of_pos hR_pos _).ne'
    refine hprod.trans_eq ?_
    calc _ = (Real.sqrt 2 * Real.sqrt CB) * ((R ^ ((1 : ℝ) / 2))⁻¹ * R ^ ((1 : ℝ) / 2)) *
            (Real.sqrt Eu * Real.sqrt Eu) := by dsimp only [CB]; ring
      _ = Real.sqrt (2 * CB) * Eu := by
          rw [hrpow, mul_one, ← Real.sqrt_mul zero_le_two, Real.mul_self_sqrt hEu_nn]
  have b5 : |J5| ≤
      (Mu ^ 2 + Mb ^ 2) * Real.sqrt (2 * Real.pi * CB) * R ^ ((1 : ℝ) / 2) * E_tot := by
    have hFc : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
        ((cylSwirlComp u q.1.1 q.1.2 q.2) ^ 2 - (cylSwirlComp b q.1.1 q.1.2 q.2) ^ 2) *
          invR1 q.1.1) :=
      ((huth_cd.continuous.pow 2).sub (hbth_cd.continuous.pow 2)).mul continuous_invR1
    refine (abs_boxIntP_const_pair_bound hR hFc (M := Mu ^ 2 + Mb ^ 2) (by positivity)
      (fun r hr θ _ z _ ↦ by
        have hr_one : 1 ≤ r := by linarith [hr.1]
        have hr_pos : 0 < r := by linarith
        rw [invR1_eq_inv hr_one, abs_mul, abs_of_nonneg (inv_nonneg.2 hr_pos.le)]
        have hnum : |(cylSwirlComp u r θ z) ^ 2 - (cylSwirlComp b r θ z) ^ 2| ≤
            Mu ^ 2 + Mb ^ 2 := (abs_sub _ _).trans (by
          rw [abs_pow, abs_pow]
          exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) (abs_cylSwirlComp_le1 hu_le r θ z) 2)
            (pow_le_pow_left₀ (abs_nonneg _) (abs_cylSwirlComp_le1 hb_le r θ z) 2))
        exact (mul_le_mul hnum (inv_le_one_of_one_le₀ hr_one)
          (inv_nonneg.2 hr_pos.le) (by positivity)).trans_eq (mul_one _))
      hvr_m hvr_sq hvr_L2).trans ?_
    rw [mul_assoc _ (Real.sqrt (2 * Real.pi)), ← Real.sqrt_mul (by positivity)]
    exact mul_le_mul_of_nonneg_left hsqrt_Eu (by positivity)
  have b6 : |J6| ≤ 3 * Mu * Real.sqrt (2 * CB) * Eu +
      Mu ^ 2 * Real.sqrt (2 * Real.pi * CB) * R ^ ((1 : ℝ) / 2) * E_tot := by
    dsimp only [J6]; rw [abs_neg]
    refine (abs_boxIntP_grad_plus_const_bound hR hu (continuous_cylAdvectionReg1 hu hur_cd)
      (M1 := 3 * Mu) (M2 := Mu ^ 2) (by positivity) (by positivity)
      (fun r hr θ _ z _ ↦ abs_advection_radial_le hR hu hMu_pos hu_le hr θ z)
      hvr_m hvr_sq hvr_L2).trans ?_
    have hc1 : 3 * Mu * Real.sqrt 2 * Real.sqrt CB * Real.sqrt Eu * Real.sqrt Eu =
        3 * Mu * Real.sqrt (2 * CB) * Eu := by
      rw [mul_assoc (3 * Mu), ← Real.sqrt_mul zero_le_two, mul_assoc, Real.mul_self_sqrt hEu_nn]
    have hc2 : Mu ^ 2 * Real.sqrt (2 * Real.pi) * Real.sqrt CB =
        Mu ^ 2 * Real.sqrt (2 * Real.pi * CB) := by
      rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
    rw [hc1, hc2]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsqrt_Eu
      (show (0 : ℝ) ≤ Mu ^ 2 * Real.sqrt (2 * Real.pi * CB) * R ^ ((1 : ℝ) / 2) by positivity))
  have b7 : |J7| ≤ 3 * Mb * Real.sqrt (2 * CB) * annulusDirichletEnergy u b R +
      Mb ^ 2 * Real.sqrt (2 * Real.pi * CB) * R ^ ((1 : ℝ) / 2) * E_tot := by
    refine (abs_boxIntP_grad_plus_const_bound hR hb (continuous_cylAdvectionReg1 hb hbr_cd)
      (M1 := 3 * Mb) (M2 := Mb ^ 2) (by positivity) (by positivity)
      (fun r hr θ _ z _ ↦ abs_advection_radial_le hR hb hMb_pos hb_le hr θ z)
      hvr_m hvr_sq hvr_L2).trans ?_
    have hc1 : 3 * Mb * Real.sqrt 2 * Real.sqrt CB * Real.sqrt Eb * Real.sqrt Eu =
        3 * Mb * Real.sqrt (2 * CB) * (Real.sqrt Eb * Real.sqrt Eu) := by
      rw [mul_assoc (3 * Mb), ← Real.sqrt_mul zero_le_two, mul_assoc]
    have hc2 : Mb ^ 2 * Real.sqrt (2 * Real.pi) * Real.sqrt CB =
        Mb ^ 2 * Real.sqrt (2 * Real.pi * CB) := by
      rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
    rw [hc1, hc2]
    exact add_le_add (mul_le_mul_of_nonneg_left hEuEb_le (by positivity))
      (mul_le_mul_of_nonneg_left hsqrt_Eu (by positivity))
  rw [hI31_eq]
  have hEu_E : ∀ c : ℝ, 0 ≤ c → c * Eu ≤ c * annulusDirichletEnergy u b R :=
    fun c hc ↦ mul_le_mul_of_nonneg_left hEu_le hc
  linarith [abs_sum8_le1 J1a J1b J2 J3 J4 J5 J6 J7,
    hEu_E (Real.sqrt (2 * CB)) (by positivity),
    hEu_E (4 * Real.sqrt CB) (by positivity),
    hEu_E (3 * Mu * Real.sqrt (2 * CB)) (by positivity),
    show Real.sqrt (2 * CB) * annulusDirichletEnergy u b R +
        Real.sqrt (2 * CB) * annulusDirichletEnergy u b R +
        (4 * Real.sqrt CB * annulusDirichletEnergy u b R +
          4 * Real.sqrt (2 * Real.pi * CB) * Mu * R ^ ((1 : ℝ) / 2) * E_tot) +
        Real.sqrt (2 * CB) * annulusDirichletEnergy u b R +
        Real.sqrt (2 * CB) * annulusDirichletEnergy u b R +
        (Mu ^ 2 + Mb ^ 2) * Real.sqrt (2 * Real.pi * CB) * R ^ ((1 : ℝ) / 2) * E_tot +
        (3 * Mu * Real.sqrt (2 * CB) * annulusDirichletEnergy u b R +
          Mu ^ 2 * Real.sqrt (2 * Real.pi * CB) * R ^ ((1 : ℝ) / 2) * E_tot) +
        (3 * Mb * Real.sqrt (2 * CB) * annulusDirichletEnergy u b R +
          Mb ^ 2 * Real.sqrt (2 * Real.pi * CB) * R ^ ((1 : ℝ) / 2) * E_tot) =
        (4 * Real.sqrt (2 * Real.pi * CB) * Mu +
          2 * (Mu ^ 2 + Mb ^ 2) * Real.sqrt (2 * Real.pi * CB)) *
          R ^ ((1 : ℝ) / 2) * E_tot +
        ((4 + 3 * Mu + 3 * Mb) * Real.sqrt (2 * CB) + 4 * Real.sqrt CB) *
          annulusDirichletEnergy u b R by ring]

private lemma abs_I32_case1_le
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ ∞ u) (hb : ContDiff ℝ ∞ b) (hp : ContDiff ℝ ∞ p)
    (hmom : ∀ x, convective3 u u x + gradient3 p x - convective3 b b x - vecLaplacian3 u x = 0)
    {Mu Mb : ℝ} (hMu_pos : 0 < Mu) (hMb_pos : 0 < Mb)
    (hu_le : ∀ x, ‖u x‖ ≤ Mu) (hb_le : ∀ x, ‖b x‖ ≤ Mb)
    {R : ℝ} (hR : 2 ≤ R)
    {vz dr_vz dz_vz dθ_vz : ℝ → ℝ → ℝ → ℝ}
    (hvz_m : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ vz q.1.1 q.1.2 q.2))
    (hdr_vz_m : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ dr_vz q.1.1 q.1.2 q.2))
    (hdz_vz_m : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ dz_vz q.1.1 q.1.2 q.2))
    (hdθ_vz_m : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ dθ_vz q.1.1 q.1.2 q.2))
    (hvz_sq : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ vz q.1.1 q.1.2 q.2 ^ 2) (boxDomP R) volume)
    (hdr_vz_sq : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ dr_vz q.1.1 q.1.2 q.2 ^ 2) (boxDomP R) volume)
    (hdz_vz_sq : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ dz_vz q.1.1 q.1.2 q.2 ^ 2) (boxDomP R) volume)
    (hdθ_vz_sq : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ dθ_vz q.1.1 q.1.2 q.2 ^ 2) (boxDomP R) volume)
    (hdr_vz_ibp : ∀ {G : ℝ → ℝ → ℝ → ℝ},
      ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) →
      boxIntP R (fun r θ z ↦ G r θ z * dr_vz r θ z) =
        -boxIntP R (fun r θ z ↦ deriv (fun ρ ↦ G ρ θ z) r * vz r θ z))
    (hdz_vz_ibp : ∀ {G : ℝ → ℝ → ℝ → ℝ},
      ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) →
      boxIntP R (fun r θ z ↦ G r θ z * dz_vz r θ z) =
        -boxIntP R (fun r θ z ↦ deriv (fun ζ ↦ G r θ ζ) z * vz r θ z))
    (hdθ_vz_ibp : ∀ {w : ℝ → ℝ}, ContinuousOn w (Icc (R - 1) R) →
      ∀ {H : ℝ → ℝ → ℝ → ℝ}, ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ H q.1.1 q.1.2 q.2) →
      (∀ r θ z, H r (θ + 2 * Real.pi) z = H r θ z) →
      boxIntP R (fun r θ z ↦ w r * H r θ z * dθ_vz r θ z) =
        -boxIntP R (fun r θ z ↦ w r * deriv (fun φ ↦ H r φ z) θ * vz r θ z))
    (hvz_L2 : Real.sqrt (boxIntP R (fun r θ z ↦ vz r θ z ^ 2)) ≤
      Real.sqrt bogovskiiConstP * R ^ ((1 : ℝ) / 2) *
        Real.sqrt (boxIntP R (fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r)))
    (hdr_vz_L2 : Real.sqrt (boxIntP R (fun r θ z ↦ dr_vz r θ z ^ 2)) ≤
      Real.sqrt bogovskiiConstP * R ^ ((1 : ℝ) / 2) *
        Real.sqrt (boxIntP R (fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r)))
    (hdz_vz_L2 : Real.sqrt (boxIntP R (fun r θ z ↦ dz_vz r θ z ^ 2)) ≤
      Real.sqrt bogovskiiConstP * R ^ ((1 : ℝ) / 2) *
        Real.sqrt (boxIntP R (fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r)))
    (hdθ_vz_L2 : Real.sqrt (boxIntP R (fun r θ z ↦ dθ_vz r θ z ^ 2)) ≤
      Real.sqrt (2 * bogovskiiConstP) * R ^ ((3 : ℝ) / 2) *
        Real.sqrt (boxIntP R (fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r)) +
        2 * Real.sqrt (Real.pi * bogovskiiConstP) * R * Mu) :
    let CB := bogovskiiConstP
    let E_tot := Real.sqrt (annulusDirichletEnergy u b R)
    |boxIntP R (fun r θ z ↦ deriv (fun ζ ↦ p (cylPoint r θ ζ)) z * vz r θ z)| ≤
      (4 * Real.sqrt (2 * Real.pi * CB) * Mu) * R ^ ((1 : ℝ) / 2) * E_tot +
      ((3 + 3 * Mu + 3 * Mb) * Real.sqrt (2 * CB) + 4 * Real.sqrt CB) *
        annulusDirichletEnergy u b R := by
  intro CB E_tot
  have hCB_pos : 0 < CB := bogovskiiConstP_pos
  obtain ⟨hsqrt_Eu, hsqrt_Eb⟩ := annulusDirichletEnergy_pieces1 hu hb hR
  set Eu : ℝ := boxIntP R (fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r)
  set Eb : ℝ := boxIntP R (fun r θ z ↦ gradNormSq3 b (cylPoint r θ z) * r)
  have hEu_nn : 0 ≤ Eu := boxIntP_nonneg (R := R) fun r hr _ _ _ _ ↦
    mul_nonneg (gradNormSq3_nonneg u _) (by linarith [hr.1])
  have hEb_nn : 0 ≤ Eb := boxIntP_nonneg (R := R) fun r hr _ _ _ _ ↦
    mul_nonneg (gradNormSq3_nonneg b _) (by linarith [hr.1])
  have hE_eq := annulusDirichletEnergy_eq_add1 hu hb hR
  have hEu_le : Eu ≤ annulusDirichletEnergy u b R := by rw [hE_eq]; linarith
  have hEuEb_le : Real.sqrt Eb * Real.sqrt Eu ≤ annulusDirichletEnergy u b R := by
    have := mul_le_mul hsqrt_Eb hsqrt_Eu (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rwa [Real.mul_self_sqrt (by rw [hE_eq]; exact add_nonneg hEu_nn hEb_nn)] at this
  have huz_cd := contDiff_cylAxialCompP hu
  have hbz_cd := contDiff_cylAxialCompP hb
  have hdr_uz := contDiff_cylPartialR huz_cd
  have hdth_uz := contDiff_cylPartialTheta huz_cd
  have hdz_uz := contDiff_cylPartialZ huz_cd
  have hdr2_uz := contDiff_cylPartialR hdr_uz
  have hdth2_uz := contDiff_cylPartialTheta hdth_uz
  have hdz2_uz := contDiff_cylPartialZ hdz_uz
  let Z1a := -boxIntP R (fun r θ z ↦ cylPartialR (cylAxialComp u) r θ z * dr_vz r θ z)
  let Z1b := -boxIntP R (fun r θ z ↦ cylPartialZ (cylAxialComp u) r θ z * dz_vz r θ z)
  let Z2 := -boxIntP R (fun r θ z ↦ (invR1 r ^ 2 * cylPartialTheta (cylAxialComp u) r θ z) *
    dθ_vz r θ z)
  let Z3 := boxIntP R (fun r θ z ↦ (invR1 r * cylPartialR (cylAxialComp u) r θ z) * vz r θ z)
  let Z4 := -boxIntP R (fun r θ z ↦ cylAdvectionReg1 u (cylAxialComp u) r θ z * vz r θ z)
  let Z5 := boxIntP R (fun r θ z ↦ cylAdvectionReg1 b (cylAxialComp b) r θ z * vz r θ z)
  have hI32_eq : boxIntP R (fun r θ z ↦ deriv (fun ζ ↦ p (cylPoint r θ ζ)) z * vz r θ z) =
      Z1a + Z1b + Z2 + Z3 + Z4 + Z5 := by
    have hz (F : ℝ → ℝ → ℝ → ℝ)
        (hFc : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2)) :=
      integrableOn_cont_mul_meas_box3DP R hFc hvz_m hvz_sq
    have hz1 := hz _ hdr2_uz.continuous; have hz2 := hz _ hdz2_uz.continuous
    have hz3 := hz
      (fun r θ z ↦ invR1 r ^ 2 * cylPartialTheta (cylPartialTheta (cylAxialComp u)) r θ z)
      ((continuous_invR1.pow 2).mul hdth2_uz.continuous)
    have hz4 := hz (fun r θ z ↦ invR1 r * cylPartialR (cylAxialComp u) r θ z)
      (continuous_invR1.mul hdr_uz.continuous)
    have hz5 := hz (fun r θ z ↦ -cylAdvectionReg1 u (cylAxialComp u) r θ z)
      (continuous_cylAdvectionReg1 hu huz_cd).neg
    have hz6 := hz _ (continuous_cylAdvectionReg1 hb hbz_cd)
    have h_th_ibp : boxIntP R (fun r θ z ↦
        (invR1 r ^ 2 * cylPartialTheta (cylPartialTheta (cylAxialComp u)) r θ z) * vz r θ z) =
        Z2 := by
      have hibp := hdθ_vz_ibp (w := fun r ↦ invR1 r ^ 2)
        (((continuous_const.max continuous_id).inv₀ (fun r ↦ by
          dsimp; linarith [le_max_left (1 : ℝ) r])).pow 2).continuousOn
        (H := cylPartialTheta (cylAxialComp u)) hdth_uz
        (cylPartialTheta_periodic_two_pi huz_cd fun r θ z ↦ by
          simp [cylAxialComp_def, cylPoint_periodic_two_pi])
      have hL : boxIntP R (fun r θ z ↦
          invR1 r ^ 2 * cylPartialTheta (cylAxialComp u) r θ z * dθ_vz r θ z) = -Z2 := by
        dsimp only [Z2]; ring
      have hR_eq : boxIntP R (fun r θ z ↦
          invR1 r ^ 2 * deriv (fun φ ↦ cylPartialTheta (cylAxialComp u) r φ z) θ * vz r θ z) =
          boxIntP R (fun r θ z ↦
            (invR1 r ^ 2 * cylPartialTheta (cylPartialTheta (cylAxialComp u)) r θ z) * vz r θ z) :=
        boxIntP_congr R fun r _ θ _ z _ ↦ by simp only [cylPartialTheta_def]
      rw [hL, hR_eq] at hibp; linarith
    rw [boxIntP_congr R (g := fun r θ z ↦
        (cylPartialR (cylPartialR (cylAxialComp u)) r θ z * vz r θ z +
          cylPartialZ (cylPartialZ (cylAxialComp u)) r θ z * vz r θ z) +
        ((invR1 r ^ 2 * cylPartialTheta (cylPartialTheta (cylAxialComp u)) r θ z) * vz r θ z +
          (invR1 r * cylPartialR (cylAxialComp u) r θ z) * vz r θ z) +
        (-cylAdvectionReg1 u (cylAxialComp u) r θ z * vz r θ z +
          cylAdvectionReg1 b (cylAxialComp b) r θ z * vz r θ z))
        fun r hr θ _ z _ ↦ by
          have hr_pos : 0 < r := by linarith [hr.1]
          have hr_one : 1 ≤ r := by linarith [hr.1]
          have hm := cyl_momentum_axial hu hb hp hmom hr_pos θ z
          rw [cylLaplacian_def] at hm
          rw [invR1_eq_inv hr_one, cylAdvectionReg1_eq_of_one_le u _ hr_one,
            cylAdvectionReg1_eq_of_one_le b _ hr_one]
          have hm' := congrArg (· * vz r θ z) hm
          simp only [inv_pow] at hm' ⊢; linear_combination hm',
      boxIntP_add hR ((hz1.add hz2).add (hz3.add hz4)) (hz5.add hz6),
      boxIntP_add hR (hz1.add hz2) (hz3.add hz4), boxIntP_add hR hz1 hz2,
      boxIntP_add hR hz3 hz4, boxIntP_add hR hz5 hz6]
    dsimp only [Z1a, Z1b, Z3, Z4, Z5]
    rw [hdr_vz_ibp hdr_uz, hdz_vz_ibp hdz_uz, h_th_ibp]
    simp only [cylPartialR_def, cylPartialZ_def, neg_mul, boxIntP_neg]; ring
  have bz1a : |Z1a| ≤ Real.sqrt (2 * CB) * Eu := by
    dsimp only [Z1a]; rw [abs_neg]
    refine (abs_boxIntP_grad_pair_bound hR hu hdr_uz.continuous zero_le_one
      (fun r hr θ _ z _ ↦ by
        simpa using abs_cylPartialR_cylAxialComp_le hu (by linarith [hr.1]) θ z)
      hdr_vz_m hdr_vz_sq hdr_vz_L2).trans_eq ?_
    rw [one_mul, ← Real.sqrt_mul zero_le_two, mul_assoc, Real.mul_self_sqrt hEu_nn]
  have bz1b : |Z1b| ≤ Real.sqrt (2 * CB) * Eu := by
    dsimp only [Z1b]; rw [abs_neg]
    refine (abs_boxIntP_grad_pair_bound hR hu hdz_uz.continuous zero_le_one
      (fun r hr θ _ z _ ↦ by
        simpa using abs_cylPartialZ_cylAxialComp_le hu (by linarith [hr.1]) θ z)
      hdz_vz_m hdz_vz_sq hdz_vz_L2).trans_eq ?_
    rw [one_mul, ← Real.sqrt_mul zero_le_two, mul_assoc, Real.mul_self_sqrt hEu_nn]
  have bz2 : |Z2| ≤
      4 * Real.sqrt CB * Eu +
        4 * Real.sqrt (2 * Real.pi * CB) * Mu * R ^ ((1 : ℝ) / 2) * E_tot := by
    dsimp only [Z2]; rw [abs_neg]
    let G_ax : ℝ → ℝ → ℝ → ℝ := fun r θ z ↦ invR1 r * cylPartialTheta (cylAxialComp u) r θ z
    have hG_ax_c : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ G_ax q.1.1 q.1.2 q.2) :=
      continuous_invR1.mul hdth_uz.continuous
    rw [boxIntP_congr R (g := fun r θ z ↦ (invR1 r * G_ax r θ z) * dθ_vz r θ z)
      fun _ _ _ _ _ _ ↦ by dsimp only [G_ax]; ring]
    refine (abs_boxIntP_theta_second_bound hR hu hG_ax_c
      (fun {r} hr θ z ↦ (abs_invR1_mul_le_abs_inv_mul hr _).trans
        (abs_inv_mul_cylPartialTheta_cylAxialComp_le hu hr θ z))
      hdθ_vz_m hdθ_vz_sq hMu_pos.le (by positivity) hdθ_vz_L2).trans ?_
    have hc1 : 2 * Real.sqrt 2 * Real.sqrt (2 * CB) = 4 * Real.sqrt CB := by
      rw [Real.sqrt_mul zero_le_two, ← mul_assoc, mul_assoc (2 : ℝ) (Real.sqrt 2) (Real.sqrt 2),
        Real.mul_self_sqrt zero_le_two]; ring
    have hc2 : 2 * Real.sqrt 2 * (2 * Real.sqrt (Real.pi * CB)) =
        4 * Real.sqrt (2 * Real.pi * CB) := by
      calc 2 * Real.sqrt 2 * (2 * Real.sqrt (Real.pi * CB))
          = 4 * (Real.sqrt 2 * Real.sqrt (Real.pi * CB)) := by ring
        _ = 4 * Real.sqrt (2 * Real.pi * CB) := by rw [← Real.sqrt_mul zero_le_two, mul_assoc]
    rw [hc1, hc2]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsqrt_Eu
      (show (0 : ℝ) ≤ 4 * Real.sqrt (2 * Real.pi * CB) * Mu * R ^ ((1 : ℝ) / 2) by positivity))
  have bz3 : |Z3| ≤ Real.sqrt (2 * CB) * Eu := by
    have hFc : Continuous
        (fun q : (ℝ × ℝ) × ℝ ↦ invR1 q.1.1 * cylPartialR (cylAxialComp u) q.1.1 q.1.2 q.2) :=
      continuous_invR1.mul hdr_uz.continuous
    refine (abs_boxIntP_grad_pair_bound hR hu hFc zero_le_one
      (fun r hr θ _ z _ ↦
        abs_invR1_mul_grad_le hR (fun h ↦ abs_cylPartialR_cylAxialComp_le hu h) hr θ z)
      hvz_m hvz_sq hvz_L2).trans_eq ?_
    rw [one_mul, ← Real.sqrt_mul zero_le_two, mul_assoc, Real.mul_self_sqrt hEu_nn]
  have bz4 : |Z4| ≤ 3 * Mu * Real.sqrt (2 * CB) * Eu := by
    dsimp only [Z4]; rw [abs_neg]
    refine (abs_boxIntP_grad_pair_bound hR hu (continuous_cylAdvectionReg1 hu huz_cd)
      (M := 3 * Mu) (by positivity)
      (fun r hr θ _ z _ ↦ abs_advection_axial_le hR hu hMu_pos hu_le hr θ z)
      hvz_m hvz_sq hvz_L2).trans_eq ?_
    rw [mul_assoc (3 * Mu), ← Real.sqrt_mul zero_le_two, mul_assoc, Real.mul_self_sqrt hEu_nn]
  have bz5 : |Z5| ≤ 3 * Mb * Real.sqrt (2 * CB) * annulusDirichletEnergy u b R := by
    refine (abs_boxIntP_grad_pair_bound hR hb (continuous_cylAdvectionReg1 hb hbz_cd)
      (M := 3 * Mb) (by positivity)
      (fun r hr θ _ z _ ↦ abs_advection_axial_le hR hb hMb_pos hb_le hr θ z)
      hvz_m hvz_sq hvz_L2).trans ?_
    calc 3 * Mb * Real.sqrt 2 * Real.sqrt CB * Real.sqrt Eb * Real.sqrt Eu
        = 3 * Mb * (Real.sqrt 2 * Real.sqrt CB) * (Real.sqrt Eb * Real.sqrt Eu) := by ring
      _ ≤ 3 * Mb * Real.sqrt (2 * CB) * annulusDirichletEnergy u b R := by
          rw [← Real.sqrt_mul zero_le_two]
          exact mul_le_mul_of_nonneg_left hEuEb_le (by positivity)
  rw [hI32_eq]
  have hEu_E : ∀ c : ℝ, 0 ≤ c → c * Eu ≤ c * annulusDirichletEnergy u b R :=
    fun c hc ↦ mul_le_mul_of_nonneg_left hEu_le hc
  linarith [abs_sum6_le Z1a Z1b Z2 Z3 Z4 Z5,
    hEu_E (Real.sqrt (2 * CB)) (by positivity),
    hEu_E (4 * Real.sqrt CB) (by positivity),
    hEu_E (3 * Mu * Real.sqrt (2 * CB)) (by positivity),
    show Real.sqrt (2 * CB) * annulusDirichletEnergy u b R +
        Real.sqrt (2 * CB) * annulusDirichletEnergy u b R +
        (4 * Real.sqrt CB * annulusDirichletEnergy u b R +
          4 * Real.sqrt (2 * Real.pi * CB) * Mu * R ^ ((1 : ℝ) / 2) * E_tot) +
        Real.sqrt (2 * CB) * annulusDirichletEnergy u b R +
        3 * Mu * Real.sqrt (2 * CB) * annulusDirichletEnergy u b R +
        3 * Mb * Real.sqrt (2 * CB) * annulusDirichletEnergy u b R =
        (4 * Real.sqrt (2 * Real.pi * CB) * Mu) * R ^ ((1 : ℝ) / 2) * E_tot +
        ((3 + 3 * Mu + 3 * Mb) * Real.sqrt (2 * CB) + 4 * Real.sqrt CB) *
          annulusDirichletEnergy u b R by ring]

/-- **Pressure flux estimate `\eqref{eq: I3_estimate}` in Case (i)**:
for any smooth bounded `z`-periodic solution `(u, b, p)` to `\eqref{eq: MHD_Hall-MHD}` on
`ℝ² × 𝕋` with `u^θ` axisymmetric, and any `pR : ℝ`, there exist constants `C₁, C₂ > 0`
independent of `R` such that for all `R ≥ 2`,
`|I₃(R)| ≤ C₁ R^{1/2} ‖(∇u, ∇b)‖_{L^2(O_R)} + C₂ ‖(∇u, ∇b)‖_{L^2(O_R)}^2`. -/
theorem pressure_flux_I3_case1_le {δ : ℝ}
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsStationaryHallMHDSolution δ u b p)
    (haxi_u : IsAxisymmetricCylComp (cylSwirlComp u))
    (pR : ℝ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ R : ℝ, 2 ≤ R →
        |energyFluxI3 u p pR R| ≤
          C₁ * R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R) +
          C₂ * annulusDirichletEnergy u b R := by
  obtain ⟨hu, hb, hp, hu_bdd, hb_bdd, hper_u, _, hmom, _, hdiv⟩ := hsol
  obtain ⟨Mu, hMu_pos, hMu⟩ := hu_bdd.exists_pos_norm_le
  obtain ⟨Mb, hMb_pos, hMb⟩ := hb_bdd.exists_pos_norm_le
  have hu_le : ∀ x, ‖u x‖ ≤ Mu := fun x ↦ hMu (u x) ⟨x, rfl⟩
  have hb_le : ∀ x, ‖b x‖ ≤ Mb := fun x ↦ hMb (b x) ⟨x, rfl⟩
  set CB : ℝ := bogovskiiConstP; have hCB_pos : 0 < CB := bogovskiiConstP_pos
  set C₁ : ℝ := 8 * Real.sqrt (2 * Real.pi * CB) * Mu +
    2 * (Mu ^ 2 + Mb ^ 2) * Real.sqrt (2 * Real.pi * CB)
  set C₂ : ℝ := (7 + 6 * Mu + 6 * Mb) * Real.sqrt (2 * CB) + 8 * Real.sqrt CB
  refine ⟨C₁, C₂, by dsimp [C₁]; positivity, by dsimp [C₂]; positivity, fun R hR ↦ ?_⟩
  let f : ℝ → ℝ → ℝ → ℝ := fun r θ z ↦ r * cylRadialComp u r θ z
  have hf_cd : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ f q.1.1 q.1.2 q.2) :=
    (contDiff_fst.comp contDiff_fst).mul (contDiff_cylRadialCompP hu)
  have hf_per : ∀ r θ z, f r (θ + 2 * Real.pi) z = f r θ z := fun r θ z ↦ by
    dsimp only [f]; rw [cylRadialComp_periodic_two_pi]
  have hf_mean : ∀ r ∈ Icc (R - 1) R, ∀ θ, ∫ z in (0 : ℝ)..1, f r θ z = 0 := fun r hr θ ↦ by
    dsimp only [f]
    rw [intervalIntegral.integral_const_mul,
      zero_z_mean_cylRadialComp hu hper_u (fun x ↦ (hdiv x).1) (Or.inl haxi_u)
        (by linarith [hr.1]) θ, mul_zero]
  obtain ⟨vr, vz, dr_vr, dz_vr, dr_vz, dz_vz, dθ_vr, dθ_vz,
    hvr_m, hvz_m, hdr_vr_m, hdz_vr_m, hdr_vz_m, hdz_vz_m, hdθ_vr_m, hdθ_vz_m,
    hvr_sq, hvz_sq, hdr_vr_sq, hdz_vr_sq, hdr_vz_sq, hdz_vz_sq, hdθ_vr_sq, hdθ_vz_sq,
    hdiv_ibp, hdr_vr_ibp, hdz_vr_ibp, hdr_vz_ibp, hdz_vz_ibp, hdθ_vr_ibp, hdθ_vz_ibp,
    hbnd1, hbnd2⟩ := exists_bogovskii_rect2D_full hf_cd hf_per hf_mean
  obtain ⟨hvr_L2, hvz_L2, hdr_vr_L2, hdz_vr_L2, hdr_vz_L2, hdz_vz_L2, hdθ_vr_L2, hdθ_vz_L2⟩ :=
    bogovskii_full_L2_estimates hu hper_u (fun x ↦ (hdiv x).1) haxi_u hMu_pos hu_le hR
      hvr_sq hvz_sq hdr_vr_sq hdz_vr_sq hdr_vz_sq hdz_vz_sq hdθ_vr_sq hdθ_vz_sq hbnd1 hbnd2
  have hp_cd : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ p (cylPoint q.1.1 q.1.2 q.2)) :=
    hp.comp (contDiff_cylPointP (contDiff_fst.comp contDiff_fst)
      (contDiff_snd.comp contDiff_fst) contDiff_snd)
  have hpr_p := contDiff_cylPartialR (g := fun r θ z ↦ p (cylPoint r θ z)) hp_cd
  have hpz_p := contDiff_cylPartialZ (g := fun r θ z ↦ p (cylPoint r θ z)) hp_cd
  have hI3_ibp : energyFluxI3 u p pR R =
      boxIntP R (fun r θ z ↦ deriv (fun ρ ↦ p (cylPoint ρ θ z)) r * vr r θ z) +
      boxIntP R (fun r θ z ↦ deriv (fun ζ ↦ p (cylPoint r θ ζ)) z * vz r θ z) := by
    rw [energyFluxI3_eq_polar1 hu hp pR hR,
      hdiv_ibp (G := fun r θ z ↦ p (cylPoint r θ z) - pR) (hp_cd.sub contDiff_const), neg_neg,
      (boxIntP_congr R (g := fun r θ z ↦
        cylPartialR (fun ρ φ ζ ↦ p (cylPoint ρ φ ζ)) r θ z * vr r θ z +
        cylPartialZ (fun ρ φ ζ ↦ p (cylPoint ρ φ ζ)) r θ z * vz r θ z)
        fun r _ θ _ z _ ↦ by
          simp only [cylPartialR_def, cylPartialZ_def, deriv_sub_const])]
    have hint1 := integrableOn_cont_mul_meas_box3DP R hpr_p.continuous hvr_m hvr_sq
    have hint2 := integrableOn_cont_mul_meas_box3DP R hpz_p.continuous hvz_m hvz_sq
    rw [boxIntP_add hR hint1 hint2]
    simp only [cylPartialR_def, cylPartialZ_def]
  rw [hI3_ibp]
  linarith [abs_add_le
      (boxIntP R (fun r θ z ↦ deriv (fun ρ ↦ p (cylPoint ρ θ z)) r * vr r θ z))
      (boxIntP R (fun r θ z ↦ deriv (fun ζ ↦ p (cylPoint r θ ζ)) z * vz r θ z)),
    abs_I31_case1_le hu hb hp hper_u (fun x ↦ (hdiv x).1) hmom haxi_u
      hMu_pos hMb_pos hu_le hb_le hR
      hvr_m hdr_vr_m hdz_vr_m hdθ_vr_m hvr_sq hdr_vr_sq hdz_vr_sq hdθ_vr_sq
      hdr_vr_ibp hdz_vr_ibp hdθ_vr_ibp hvr_L2 hdr_vr_L2 hdz_vr_L2 hdθ_vr_L2,
    abs_I32_case1_le hu hb hp hmom
      hMu_pos hMb_pos hu_le hb_le hR
      hvz_m hdr_vz_m hdz_vz_m hdθ_vz_m hvz_sq hdr_vz_sq hdz_vz_sq hdθ_vz_sq
      hdr_vz_ibp hdz_vz_ibp hdθ_vz_ibp hvz_L2 hdr_vz_L2 hdz_vz_L2 hdθ_vz_L2,
    show ((4 * Real.sqrt (2 * Real.pi * CB) * Mu +
          2 * (Mu ^ 2 + Mb ^ 2) * Real.sqrt (2 * Real.pi * CB)) *
          R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R) +
        ((4 + 3 * Mu + 3 * Mb) * Real.sqrt (2 * CB) + 4 * Real.sqrt CB) *
          annulusDirichletEnergy u b R) +
        ((4 * Real.sqrt (2 * Real.pi * CB) * Mu) *
          R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R) +
        ((3 + 3 * Mu + 3 * Mb) * Real.sqrt (2 * CB) + 4 * Real.sqrt CB) *
          annulusDirichletEnergy u b R) =
        C₁ * R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R) +
        C₂ * annulusDirichletEnergy u b R by
      dsimp only [C₁, C₂, CB]; ring]

end FluxDecompositionAndMainTheorem

end Papers.arxiv_2212_05809
