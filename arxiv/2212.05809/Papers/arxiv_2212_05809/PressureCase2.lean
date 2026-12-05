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

public import Papers.arxiv_2212_05809.BogovskiiRect2D
public import Papers.arxiv_2212_05809.Cylindrical
public import Papers.arxiv_2212_05809.CutoffEnergyPolar
public import Papers.arxiv_2212_05809.Poincare
public import Papers.arxiv_2212_05809.PressureCase2Bogovskii

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Pressure Energy Flux Estimate in Case (ii) (`I₃(R)`)

Formalizes Section 3.2 (`\eqref{eq: divV=rur_case2}`--`\eqref{eq: I3_estimate_case2}`) of
`arXiv:2212.05809`: when the radial velocity and magnetic components `(u^r, b^r)` are
axisymmetric, `r u^r` is `θ`-independent with vanishing `z`-mean, yielding a `θ`-independent 2D
Bogovskii potential `Ψ_R = (Ψ_R^r, Ψ_R^z)` on `(R - 1, R) × (0, 1)` and the uniform bound
`|I₃(R)| ≤ C R^{1/2} ‖(∇u, ∇b)‖_{L^2(O_R)}` for all `R ≥ 2`.

## Main declarations

* `Papers.arxiv_2212_05809.pressure_flux_I3_case2_le`:
  uniform `R^{1/2} ‖(∇u, ∇b)‖_{L^2(O_R)}` bound for the annular pressure flux `|I₃(R)|` in
  Case (ii) (`\eqref{eq: I3_estimate_case2}`).

## Source correspondence

Corresponds to `main.tex` (arXiv:2212.05809) Section 3.2
(lines 482--519):
* `θ`-independent 2D Bogovskii representation `\eqref{eq: divV=rur_case2}`--`\eqref{eq: I3_case2}`
  and momentum expansion `\eqref{eq: dp/drVr_case2}`--`\eqref{eq: dp/dzVz_case2}`:
  internal Bogovskii and integration-by-parts lemmas in `PressureCase2Bogovskii.lean` and
  `PressureCase2.lean`.
* Swirl derivative estimate `\eqref{eq: dp/drVr_case2_2-3}` and total pressure flux bound
  `\eqref{eq: I3_estimate_case2}`: `pressure_flux_I3_case2_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_05809

open MeasureTheory Set
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval Real

section FluxDecomposition

private def cylAdvectionReg (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (g : ℝ → ℝ → ℝ → ℝ) (r θ z : ℝ) : ℝ :=
  cylRadialComp u r θ z * cylPartialR g r θ z +
    invR r * cylSwirlComp u r θ z * cylPartialTheta g r θ z +
    cylAxialComp u r θ z * cylPartialZ g r θ z

private lemma continuous_cylAdvectionReg
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u)
    {g : ℝ → ℝ → ℝ → ℝ} (hg : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ g q.1.1 q.1.2 q.2)) :
    Continuous (fun q : (ℝ × ℝ) × ℝ ↦ cylAdvectionReg u g q.1.1 q.1.2 q.2) := by
  obtain ⟨hur, huth, huz⟩ := contDiff_cylComps3 hu
  obtain ⟨hpr, hpth, hpz⟩ := contDiff_cylPartials hg
  exact ((hur.continuous.mul hpr.continuous).add
    ((continuous_invR.mul huth.continuous).mul hpth.continuous)).add
    (huz.continuous.mul hpz.continuous)

private lemma cylAdvectionReg_eq_of_one_le
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (g : ℝ → ℝ → ℝ → ℝ) {r : ℝ} (hr : 1 ≤ r) (θ z : ℝ) :
    cylAdvectionReg u g r θ z = cylAdvection u g r θ z := by
  simp only [cylAdvectionReg, cylAdvection_def, invR_eq_inv hr]

private lemma energyFluxI3_eq_polar
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ ∞ u) (hp : ContDiff ℝ ∞ p) (pR : ℝ) {R : ℝ} (hR : 2 ≤ R) :
    energyFluxI3 u p pR R =
      -boxIntP R (fun r θ z ↦ (p (cylPoint r θ z) - pR) * (r * cylRadialComp u r θ z)) := by
  rw [energyFluxI3_def]; congr 1
  have hc0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  have hc1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
  have hc01 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 ^ 2 + x 1 ^ 2) :=
    (hc0.pow 2).add (hc1.pow 2)
  have hclosed : IsClosed (slabAnnulus R) := by
    rw [slabAnnulus_def]; exact (isClosed_le continuous_const hc01).inter
      ((isClosed_le hc01 continuous_const).inter
        (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))
  have hcongr : (∫ x in slabAnnulus R, (p x - pR) * radialCompAt u x) =
      ∫ x in slabAnnulus R,
        (p x - pR) * ((u x 0 * x 0 + u x 1 * x 1) / max 1 (Real.sqrt (x 0 ^ 2 + x 1 ^ 2))) :=
    setIntegral_congr_fun hclosed.measurableSet fun x hx ↦ by
      have hx1 : (R - 1) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 := hx.1
      rw [radialCompAt_def,
        max_eq_right (Real.le_sqrt_of_sq_le (by nlinarith : (1 : ℝ) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2))]
  rw [hcongr, integral_slabAnnulus_eq_polar
    (F := fun x ↦
      (p x - pR) * ((u x 0 * x 0 + u x 1 * x 1) / max 1 (Real.sqrt (x 0 ^ 2 + x 1 ^ 2))))
    ((hp.continuous.sub continuous_const).mul
      ((((hc0.comp hu.continuous).mul hc0).add ((hc1.comp hu.continuous).mul hc1)).div
        (continuous_const.max hc01.sqrt)
        fun x ↦ by linarith [le_max_left (1 : ℝ) (Real.sqrt (x 0 ^ 2 + x 1 ^ 2))])) hR]
  refine boxIntP_congr R fun r hr θ _ z _ ↦ ?_
  have hr_pos : 0 < r := by linarith [hr.1]
  have hden : max 1 (Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2)) = r := by
    rw [show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 by
      calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
          = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one],
      Real.sqrt_sq hr_pos.le]; exact max_eq_right (by linarith [hr.1])
  simp only [cylPoint_def, vec3_zero, vec3_one, hden, cylRadialComp_def]; field_simp [hr_pos.ne']

private lemma cylPartialTheta_eq_zero_of_axisym {g : ℝ → ℝ → ℝ → ℝ}
    (hax : IsAxisymmetricCylComp g) {r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    cylPartialTheta g r θ z = 0 := by
  rw [cylPartialTheta_def, show (fun φ : ℝ ↦ g r φ z) = fun _ ↦ g r 0 z from
    funext fun φ ↦ hax r hr φ 0 z, deriv_const]

private lemma cylPartialTheta_sq_eq_zero_of_axisym {g : ℝ → ℝ → ℝ → ℝ}
    (hax : IsAxisymmetricCylComp g) {r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    cylPartialTheta (cylPartialTheta g) r θ z = 0 := by
  rw [cylPartialTheta_def, show (fun φ : ℝ ↦ cylPartialTheta g r φ z) = fun _ ↦ 0 from
    funext fun φ ↦ cylPartialTheta_eq_zero_of_axisym hax hr φ z, deriv_const]

private lemma radial_dp_eq_of_axisym
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ ∞ u) (hb : ContDiff ℝ ∞ b) (hp : ContDiff ℝ ∞ p)
    (hmom : ∀ x, convective3 u u x + gradient3 p x - convective3 b b x - vecLaplacian3 u x = 0)
    (haxi_u : IsAxisymmetricCylComp (cylRadialComp u))
    (haxi_b : IsAxisymmetricCylComp (cylRadialComp b))
    {r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    deriv (fun ρ ↦ p (cylPoint ρ θ z)) r =
      cylPartialR (cylPartialR (cylRadialComp u)) r θ z +
      cylPartialZ (cylPartialZ (cylRadialComp u)) r θ z +
      r⁻¹ * cylPartialR (cylRadialComp u) r θ z -
      cylRadialComp u r θ z / r ^ 2 +
      ((cylSwirlComp u r θ z) ^ 2 - (cylSwirlComp b r θ z) ^ 2) / r -
      2 / r ^ 2 * cylPartialTheta (cylSwirlComp u) r θ z -
      (cylRadialComp u r θ z * cylPartialR (cylRadialComp u) r θ z +
        cylAxialComp u r θ z * cylPartialZ (cylRadialComp u) r θ z) +
      (cylRadialComp b r θ z * cylPartialR (cylRadialComp b) r θ z +
        cylAxialComp b r θ z * cylPartialZ (cylRadialComp b) r θ z) := by
  have hm := cyl_momentum_radial hu hb hp hmom hr θ z
  rw [cylLaplacian_def, cylAdvection_def, cylAdvection_def,
    cylPartialTheta_eq_zero_of_axisym haxi_u hr θ z,
    cylPartialTheta_sq_eq_zero_of_axisym haxi_u hr θ z,
    cylPartialTheta_eq_zero_of_axisym haxi_b hr θ z] at hm
  simp only [mul_zero, add_zero] at hm
  rw [sub_div]
  linarith

private lemma boxIntP_ibp_axis {R : ℝ} (hR : 2 ≤ R) (axis : Fin 2)
    {g : ℝ → ℝ → ℝ → ℝ} (hg : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ g q.1.1 q.1.2 q.2))
    {ψ dψ : ℝ → ℝ → ℝ}
    (hψm : Measurable (fun q : ℝ × ℝ ↦ ψ q.1 q.2))
    (hdψm : Measurable (fun q : ℝ × ℝ ↦ dψ q.1 q.2))
    (hψsq : IntegrableOn (fun q : ℝ × ℝ ↦ ψ q.1 q.2 ^ 2) (rectDomP R) volume)
    (hdψsq : IntegrableOn (fun q : ℝ × ℝ ↦ dψ q.1 q.2 ^ 2) (rectDomP R) volume)
    (hibp : ∀ {H : ℝ → ℝ → ℝ}, ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ H q.1 q.2) →
      rectIntP R (fun r z ↦ H r z * dψ r z) =
        -rectIntP R (fun r z ↦
          (if axis = 0 then deriv (fun ρ ↦ H ρ z) r else deriv (fun ζ ↦ H r ζ) z) * ψ r z)) :
    boxIntP R (fun r θ z ↦
        (if axis = 0 then cylPartialR g r θ z else cylPartialZ g r θ z) * ψ r z) =
      -boxIntP R (fun r θ z ↦ g r θ z * dψ r z) := by
  obtain ⟨hpr, _, hpz⟩ := contDiff_cylPartials hg
  have hDc : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
      if axis = 0 then cylPartialR g q.1.1 q.1.2 q.2 else cylPartialZ g q.1.1 q.1.2 q.2) := by
    fin_cases axis
    · simpa using hpr.continuous
    · simpa using hpz.continuous
  rw [swap_r_theta_boxIntP hR (integrableOn_cont_mul_2d_box3D R
      (F := fun r θ z ↦ if axis = 0 then cylPartialR g r θ z else cylPartialZ g r θ z)
      hDc hψm hψsq),
    swap_r_theta_boxIntP hR (integrableOn_cont_mul_2d_box3D R hg.continuous hdψm hdψsq),
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hH_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ g q.1 θ q.2) :=
    hg.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
  have hstep := hibp (H := fun r z ↦ g r θ z) (hH_cd.of_le (by simp))
  rw [show (fun r z ↦
      (if axis = 0 then deriv (fun ρ ↦ g ρ θ z) r else deriv (fun ζ ↦ g r θ ζ) z) * ψ r z) =
      fun r z ↦ (if axis = 0 then cylPartialR g r θ z else cylPartialZ g r θ z) * ψ r z from
    (funext fun r ↦ funext fun z ↦ by
      fin_cases axis <;> simp [cylPartialR_def, cylPartialZ_def])] at hstep
  simp only [rectIntP_def] at hstep
  linarith

private lemma boxIntP_ibp_r {R : ℝ} (hR : 2 ≤ R)
    {g : ℝ → ℝ → ℝ → ℝ} (hg : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ g q.1.1 q.1.2 q.2))
    {ψ dψ : ℝ → ℝ → ℝ}
    (hψm : Measurable (fun q : ℝ × ℝ ↦ ψ q.1 q.2))
    (hdψm : Measurable (fun q : ℝ × ℝ ↦ dψ q.1 q.2))
    (hψsq : IntegrableOn (fun q : ℝ × ℝ ↦ ψ q.1 q.2 ^ 2) (rectDomP R) volume)
    (hdψsq : IntegrableOn (fun q : ℝ × ℝ ↦ dψ q.1 q.2 ^ 2) (rectDomP R) volume)
    (hibp : ∀ {H : ℝ → ℝ → ℝ}, ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ H q.1 q.2) →
      rectIntP R (fun r z ↦ H r z * dψ r z) =
        -rectIntP R (fun r z ↦ deriv (fun ρ ↦ H ρ z) r * ψ r z)) :
    boxIntP R (fun r θ z ↦ cylPartialR g r θ z * ψ r z) =
      -boxIntP R (fun r θ z ↦ g r θ z * dψ r z) := by
  simpa using boxIntP_ibp_axis hR 0 hg hψm hdψm hψsq hdψsq fun {H} hH ↦ by simpa using hibp hH

private lemma boxIntP_ibp_z {R : ℝ} (hR : 2 ≤ R)
    {g : ℝ → ℝ → ℝ → ℝ} (hg : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ g q.1.1 q.1.2 q.2))
    {ψ dψ : ℝ → ℝ → ℝ}
    (hψm : Measurable (fun q : ℝ × ℝ ↦ ψ q.1 q.2))
    (hdψm : Measurable (fun q : ℝ × ℝ ↦ dψ q.1 q.2))
    (hψsq : IntegrableOn (fun q : ℝ × ℝ ↦ ψ q.1 q.2 ^ 2) (rectDomP R) volume)
    (hdψsq : IntegrableOn (fun q : ℝ × ℝ ↦ dψ q.1 q.2 ^ 2) (rectDomP R) volume)
    (hibp : ∀ {H : ℝ → ℝ → ℝ}, ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ H q.1 q.2) →
      rectIntP R (fun r z ↦ H r z * dψ r z) =
        -rectIntP R (fun r z ↦ deriv (fun ζ ↦ H r ζ) z * ψ r z)) :
    boxIntP R (fun r θ z ↦ cylPartialZ g r θ z * ψ r z) =
      -boxIntP R (fun r θ z ↦ g r θ z * dψ r z) := by
  simpa using boxIntP_ibp_axis hR 1 hg hψm hdψm hψsq hdψsq fun {H} hH ↦ by simpa using hibp hH

private lemma boxIntP_theta_laplacian_axial_eq_zero {R : ℝ} (hR : 2 ≤ R)
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u)
    {ψz : ℝ → ℝ → ℝ} (hψz_m : Measurable (fun q : ℝ × ℝ ↦ ψz q.1 q.2))
    (hψz_sq : IntegrableOn (fun q : ℝ × ℝ ↦ ψz q.1 q.2 ^ 2) (rectDomP R) volume) :
    boxIntP R (fun r θ z ↦
      (invR r ^ 2 * cylPartialTheta (cylPartialTheta (cylAxialComp u)) r θ z) * ψz r z) = 0 := by
  obtain ⟨_, _, huz⟩ := contDiff_cylComps3 hu
  obtain ⟨_, hd1, _⟩ := contDiff_cylPartials huz
  obtain ⟨_, hd2, _⟩ := contDiff_cylPartials hd1
  let F : ℝ → ℝ → ℝ → ℝ := fun r θ z ↦
    invR r ^ 2 * cylPartialTheta (cylPartialTheta (cylAxialComp u)) r θ z
  have hFc : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2) :=
    (continuous_invR.pow 2).mul hd2.continuous
  have hinner_zero (r z : ℝ) :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), F r θ z * ψz r z = 0 := by
    rw [show (fun θ : ℝ ↦ F r θ z * ψz r z) =
        fun θ : ℝ ↦ (invR r ^ 2 * ψz r z) *
          deriv (fun φ ↦ cylPartialTheta (cylAxialComp u) r φ z) θ from funext fun θ ↦ by
      simp [F, cylPartialTheta_def]; ring, intervalIntegral.integral_const_mul]
    have hd_θ : ContDiff ℝ ∞ (fun θ ↦ cylPartialTheta (cylAxialComp u) r θ z) :=
      hd1.comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)
    have hbase : ContDiff ℝ ∞ (fun θ ↦ cylAxialComp u r θ z) :=
      huz.comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)
    have hfn : (fun t : ℝ ↦ cylAxialComp u r (t + 2 * Real.pi) z) =
        fun t : ℝ ↦ cylAxialComp u r t z := funext fun t ↦ by
      have hcp : cylPoint r (t + 2 * Real.pi) z = cylPoint r t z := by
        ext i; fin_cases i <;>
          simp [cylPoint_def, vec3_apply, Real.cos_add_two_pi, Real.sin_add_two_pi]
      simp [cylAxialComp_def, hcp]
    have hcomp2 := (hbase.differentiable (by simp) (0 + 2 * Real.pi)).hasDerivAt.comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).add_const (2 * Real.pi))
    have hper : cylPartialTheta (cylAxialComp u) r (2 * Real.pi) z =
        cylPartialTheta (cylAxialComp u) r 0 z := by
      have hderiv := hcomp2.deriv
      change deriv (fun t ↦ cylAxialComp u r (t + 2 * Real.pi) z) 0 = _ at hderiv
      rw [hfn] at hderiv
      simpa [cylPartialTheta_def] using hderiv.symm
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ ↦ (hd_θ.differentiable (by simp) θ).hasDerivAt)
      (((hd_θ.continuous_fderiv (by simp)).clm_apply continuous_const).intervalIntegrable 0
        (2 * Real.pi)), hper, sub_self, mul_zero]
  have hint_box : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2 * ψz q.1.1 q.2)
      (boxDomP R) volume :=
    integrableOn_cont_mul_2d_box3D R hFc hψz_m hψz_sq
  have hswap_r : boxIntP R (fun r θ z ↦ F r θ z * ψz r z) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in (R - 1)..R, ∫ z in (0 : ℝ)..1,
        F r θ z * ψz r z :=
    swap_r_theta_boxIntP hR hint_box
  have : IsFiniteMeasure (volume.restrict (rectDomP R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top⟩
  have hrect_eq (θ : ℝ) :
      (∫ r in (R - 1)..R, ∫ z in (0 : ℝ)..1, F r θ z * ψz r z) =
        ∫ q in rectDomP R, F q.1 θ q.2 * ψz q.1 q.2 := by
    have hFcθ : Continuous (fun q : ℝ × ℝ ↦ F q.1 θ q.2) :=
      hFc.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
    obtain ⟨M, hM⟩ :=
      (isCompact_Icc.prod isCompact_Icc : IsCompact (rectDomP R)).exists_bound_of_continuousOn
        hFcθ.continuousOn
    have hψz_int : IntegrableOn (fun q : ℝ × ℝ ↦ ψz q.1 q.2) (rectDomP R) volume :=
      ((memLp_two_iff_integrable_sq hψz_m.aestronglyMeasurable).2 hψz_sq).integrable one_le_two
    have hq_int : IntegrableOn (fun q : ℝ × ℝ ↦ F q.1 θ q.2 * ψz q.1 q.2) (rectDomP R) volume :=
      hψz_int.bdd_mul hFcθ.aestronglyMeasurable
        ((ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)).2
          (Filter.Eventually.of_forall hM))
    have hq_prod : IntegrableOn (fun q : ℝ × ℝ ↦ F q.1 θ q.2 * ψz q.1 q.2)
        (Icc (R - 1) R ×ˢ Icc (0 : ℝ) 1) (volume.prod volume) := by
      rwa [← Measure.volume_eq_prod, ← rectDomP_def]
    rw [intervalIntegral.integral_of_le (by linarith), restrict_Ioc_eq_restrict_Icc]
    simp_rw [intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc]
    rw [rectDomP_def, Measure.volume_eq_prod, ← MeasureTheory.setIntegral_prod _ hq_prod]
  let e : ℝ × (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × ℝ :=
    MeasurableEquiv.prodComm.trans
      (MeasurableEquiv.prodAssoc.trans
        (((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodComm).trans
          MeasurableEquiv.prodAssoc.symm))
  have he_apply (p : ℝ × (ℝ × ℝ)) : e p = ((p.2.1, p.1), p.2.2) := rfl
  have hpre : e ⁻¹' (boxDomP R) = Icc (0 : ℝ) (2 * Real.pi) ×ˢ rectDomP R := by
    ext p; simp only [mem_preimage, he_apply, mem_prod, boxDomP_def, rectDomP_def]; tauto
  have hmp : MeasurePreserving e volume volume :=
    ((((MeasureTheory.volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ)).symm.comp
      ((MeasurePreserving.id (volume : Measure ℝ)).prod
        MeasureTheory.Measure.measurePreserving_swap)).comp
      (MeasureTheory.volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ))).comp
      MeasureTheory.Measure.measurePreserving_swap)
  have hint_prod : Integrable (fun p : ℝ × (ℝ × ℝ) ↦ F p.2.1 p.1 p.2.2 * ψz p.2.1 p.2.2)
      ((volume.restrict (Icc (0 : ℝ) (2 * Real.pi))).prod (volume.restrict (rectDomP R))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← hpre]
    exact (hmp.integrableOn_comp_preimage e.measurableEmbedding (s := boxDomP R)).mpr hint_box
  change boxIntP R (fun r θ z ↦ F r θ z * ψz r z) = 0
  rw [hswap_r]
  simp_rw [hrect_eq]
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    restrict_Ioc_eq_restrict_Icc, MeasureTheory.integral_integral_swap hint_prod]
  refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  dsimp only
  rw [← restrict_Ioc_eq_restrict_Icc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  exact hinner_zero q.1 q.2

end FluxDecomposition

section TermEstimatesAndMainTheorem

private lemma sqrt_two_div_mul_self {R : ℝ} (hR : 0 < R) :
    Real.sqrt (2 / R) * R = Real.sqrt 2 * R ^ ((1 : ℝ) / 2) := by
  rw [Real.sqrt_div zero_le_two, ← Real.sqrt_eq_rpow]
  calc Real.sqrt 2 / Real.sqrt R * R
      = Real.sqrt 2 / Real.sqrt R * (Real.sqrt R * Real.sqrt R) := by rw [Real.mul_self_sqrt hR.le]
    _ = Real.sqrt 2 * Real.sqrt R := by field_simp [(Real.sqrt_pos.2 hR).ne']

private lemma abs_cylSwirlComp_le {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Mu : ℝ} (hMu : ∀ x, ‖u x‖ ≤ Mu) (r θ z : ℝ) : |cylSwirlComp u r θ z| ≤ Mu := by
  rw [cylSwirlComp_eq_inner]
  exact (abs_real_inner_le_norm _ _).trans (by rw [norm_swirlUnit, mul_one]; exact hMu _)

private lemma abs_cylRadialComp_le {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Mu : ℝ} (hMu : ∀ x, ‖u x‖ ≤ Mu) (r θ z : ℝ) : |cylRadialComp u r θ z| ≤ Mu := by
  rw [cylRadialComp_eq_inner]
  exact (abs_real_inner_le_norm _ _).trans (by rw [norm_radialUnit, mul_one]; exact hMu _)

private lemma abs_cylAxialComp_le {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Mu : ℝ} (hMu : ∀ x, ‖u x‖ ≤ Mu) (r θ z : ℝ) : |cylAxialComp u r θ z| ≤ Mu := by
  rw [cylAxialComp_eq_inner]
  exact (abs_real_inner_le_norm _ _).trans (by rw [norm_axialUnit, mul_one]; exact hMu _)

private lemma abs_invR_mul_grad_le {R : ℝ} (hR : 2 ≤ R)
    {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {G : ℝ → ℝ → ℝ → ℝ}
    (hG : ∀ {r : ℝ}, 0 < r → ∀ θ z, |G r θ z| ≤ Real.sqrt (gradNormSq3 w (cylPoint r θ z)))
    {r : ℝ} (hr : r ∈ Icc (R - 1) R) (θ z : ℝ) :
    |invR r * G r θ z| ≤ 1 * Real.sqrt (gradNormSq3 w (cylPoint r θ z)) := by
  rw [invR_eq_inv (by linarith [hr.1]), abs_mul, abs_of_nonneg (inv_nonneg.2 (by linarith [hr.1])),
    one_mul]
  exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (by linarith [hr.1]))
    (abs_nonneg _)).trans ((one_mul _).le.trans (hG (by linarith [hr.1]) θ z))

private lemma mul_sqrt_le_etot {x c E_part E_tot : ℝ} (hc : 0 ≤ c)
    (hx : x ≤ c * Real.sqrt E_part) (hE : Real.sqrt E_part ≤ E_tot) : x ≤ c * E_tot :=
  hx.trans (mul_le_mul_of_nonneg_left hE hc)

private lemma abs_sum5_le (a b c d e : ℝ) :
    |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
  linarith [abs_add_le (a + b + c + d) e, abs_add_le (a + b + c) d,
    abs_add_le (a + b) c, abs_add_le a b]

private lemma abs_sum8_le (a b c d e f g h : ℝ) :
    |a + b + c + d + e + f + g + h| ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| + |h| := by
  linarith [abs_sum5_le a b c d e, abs_add_le (a + b + c + d + e + f + g) h,
    abs_add_le (a + b + c + d + e + f) g, abs_add_le (a + b + c + d + e) f]

private lemma radial_poincare_energy_le
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (hper_u : IsPeriodicInZ u)
    (hdiv_u : ∀ x, divergence3 u x = 0) (haxi_u : IsAxisymmetricCylComp (cylRadialComp u))
    {R : ℝ} (hR : 2 ≤ R) :
    boxIntP R (fun r θ z ↦ cylRadialComp u r θ z ^ 2 * r) ≤
      boxIntP R (fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r) := by
  obtain ⟨_, _, hpz⟩ := contDiff_cylPartials (contDiff_cylComps3 hu).1
  exact (poincare_annulus_radial hu hper_u hdiv_u (Or.inr haxi_u) hR).trans
    (boxIntP_mono hR
      (integrableOn_box3D_of_continuous (R := R)
        (h := fun r θ z ↦ deriv (fun ζ ↦ cylRadialComp u r θ ζ) z ^ 2 * r)
        ((hpz.continuous.pow 2).mul (continuous_fst.comp continuous_fst)))
      (integrableOn_box3D_of_continuous (R := R)
        (h := fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r)
        (((continuous_gradNormSq3P hu).comp continuous_cylPoint3P).mul
          (continuous_fst.comp continuous_fst)))
      fun r hr θ _ z _ ↦ mul_le_mul_of_nonneg_right (by
        have hr_pos : 0 < r := by linarith [hr.1]
        have hle := abs_cylPartialZ_cylRadialComp_le hu hr_pos θ z
        have hsq_eq : deriv (fun ζ ↦ cylRadialComp u r θ ζ) z ^ 2 =
            |cylPartialZ (cylRadialComp u) r θ z| ^ 2 := by simp [cylPartialZ_def]
        rw [hsq_eq]
        exact (pow_le_pow_left₀ (abs_nonneg _) hle 2).trans_eq
          (Real.sq_sqrt (gradNormSq3_nonneg u _))) (by linarith [hr.1]))

private lemma abs_boxIntP_grad_bound {R : ℝ} (hR : 2 ≤ R) {K_inf : ℝ} (_hK_inf : 0 ≤ K_inf)
    {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hw : ContDiff ℝ ∞ w) {F : ℝ → ℝ → ℝ → ℝ}
    (hFc : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2))
    {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ r ∈ Icc (R - 1) R, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ z ∈ Icc (0 : ℝ) 1,
      |F r θ z| ≤ M * Real.sqrt (gradNormSq3 w (cylPoint r θ z)))
    {ψ : ℝ → ℝ → ℝ} (hψm : Measurable (fun q : ℝ × ℝ ↦ ψ q.1 q.2))
    (hψsq : IntegrableOn (fun q : ℝ × ℝ ↦ ψ q.1 q.2 ^ 2) (rectDomP R) volume)
    (hψ_inf : Real.sqrt (boxIntP R (fun r _ z ↦ ψ r z ^ 2)) ≤ K_inf * R) :
    |boxIntP R (fun r θ z ↦ F r θ z * ψ r z)| ≤
      M * Real.sqrt 2 * K_inf * R ^ ((1 : ℝ) / 2) *
        Real.sqrt (boxIntP R (fun r θ z ↦ gradNormSq3 w (cylPoint r θ z) * r)) := by
  have hR_pos : 0 < R := by linarith
  have hweighted : boxIntP R (fun r θ z ↦ F r θ z ^ 2 * r) ≤
      M ^ 2 * boxIntP R (fun r θ z ↦ gradNormSq3 w (cylPoint r θ z) * r) := by
    have hm := boxIntP_mono hR
      (f := fun r θ z ↦ F r θ z ^ 2 * r)
      (g := fun r θ z ↦ M ^ 2 * (gradNormSq3 w (cylPoint r θ z) * r))
      (integrableOn_box3D_of_continuous (R := R) (h := fun r θ z ↦ F r θ z ^ 2 * r)
        ((hFc.pow 2).mul (continuous_fst.comp continuous_fst)))
      ((integrableOn_box3D_of_continuous (R := R)
        (h := fun r θ z ↦ gradNormSq3 w (cylPoint r θ z) * r)
        (((continuous_gradNormSq3P hw).comp continuous_cylPoint3P).mul
          (continuous_fst.comp continuous_fst))).const_mul (M ^ 2))
      fun r hr θ hθ z hz ↦ by
        rw [← sq_abs]
        have hsq : |F r θ z| ^ 2 ≤ M ^ 2 * gradNormSq3 w (cylPoint r θ z) :=
          (pow_le_pow_left₀ (abs_nonneg _) (hF r hr θ hθ z hz) 2).trans_eq
            (by rw [mul_pow, Real.sq_sqrt (gradNormSq3_nonneg w _)])
        have hr_pos' : 0 < r := by linarith [hr.1]
        exact (mul_le_mul_of_nonneg_right hsq hr_pos'.le).trans_eq (by ring)
    simp_rw [boxIntP_def, intervalIntegral.integral_const_mul] at hm; exact hm
  have hF_L2 : Real.sqrt (boxIntP R (fun r θ z ↦ F r θ z ^ 2)) ≤
      M * Real.sqrt (2 / R) *
        Real.sqrt (boxIntP R (fun r θ z ↦ gradNormSq3 w (cylPoint r θ z) * r)) := by
    refine (sqrt_boxIntP_sq_le_sqrt_div_r hR hFc hweighted).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM]; ring
  exact ((abs_boxIntP_mul_le_sqrt hR hFc.measurable (lift2D_measurable hψm)
    (integrableOn_box3D_of_continuous (R := R) (h := fun r θ z ↦ F r θ z ^ 2) (hFc.pow 2))
    (lift2D_integrableOn_sq_box3D hψsq)).trans
    (mul_le_mul hF_L2 hψ_inf (Real.sqrt_nonneg _) (by positivity))).trans_eq
    (by
      rw [show (M * Real.sqrt (2 / R) *
          Real.sqrt (boxIntP R (fun r θ z ↦ gradNormSq3 w (cylPoint r θ z) * r))) *
          (K_inf * R) = M * (Real.sqrt (2 / R) * R) * K_inf *
          Real.sqrt (boxIntP R (fun r θ z ↦ gradNormSq3 w (cylPoint r θ z) * r)) by ring,
        sqrt_two_div_mul_self hR_pos]; ring)

private lemma bogovskii_L2_and_energy_bounds
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) (hper_u : IsPeriodicInZ u)
    (hdiv_u : ∀ x, divergence3 u x = 0) (haxi_u : IsAxisymmetricCylComp (cylRadialComp u))
    {Mu : ℝ} (hu_le : ∀ x, ‖u x‖ ≤ Mu) {R : ℝ} (hR : 2 ≤ R)
    {g : ℝ → ℝ → ℝ}
    (hg : IsRect2DL2Bound R (fun r z ↦ r * cylRadialComp u r 0 z) g) :
    Real.sqrt (boxIntP R (fun r _ z ↦ g r z ^ 2)) ≤
        (Real.sqrt (2 * Real.pi) * bogovskiiFullConst * Mu) * R ∧
      Real.sqrt (boxIntP R (fun r _ z ↦ g r z ^ 2)) ≤
        bogovskiiFullConst * R ^ ((1 : ℝ) / 2) *
          Real.sqrt (boxIntP R (fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r)) := by
  obtain ⟨_, hgsq, hbnd⟩ := hg
  have hR_pos : 0 < R := by linarith
  have hMu_nn : 0 ≤ Mu := (norm_nonneg (u 0)).trans (hu_le 0)
  set CB : ℝ := bogovskiiFullConst; have hCB_pos : 0 < CB := bogovskiiFullConst_pos
  set K_inf : ℝ := Real.sqrt (2 * Real.pi) * CB * Mu
  set Eu : ℝ := boxIntP R (fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r)
  have hEu_nn : 0 ≤ Eu := boxIntP_nonneg (R := R) fun r hr _ _ _ _ ↦
    mul_nonneg (gradNormSq3_nonneg u _) (by linarith [hr.1])
  have hur_cd := (contDiff_cylComps3 hu).1
  let f : ℝ → ℝ → ℝ := fun r z ↦ r * cylRadialComp u r 0 z
  have hf_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ f q.1 q.2) :=
    contDiff_fst.mul (contDiff_cylRadialComp2D hu)
  have hf_sq_linf : rectIntP R (fun r z ↦ f r z ^ 2) ≤ (R * Mu) ^ 2 := by
    rw [rectIntP_def]
    refine (intervalIntegral.integral_mono_on (by linarith : R - 1 ≤ R)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (hf_cd.continuous.pow 2) 0 1).intervalIntegrable (R - 1) R)
      (intervalIntegrable_const (c := (R * Mu) ^ 2)) fun r hr ↦ ?_).trans_eq (by simp)
    refine (intervalIntegral.integral_mono_on zero_le_one
      (((hf_cd.comp (contDiff_const.prodMk contDiff_id)).continuous.pow 2).intervalIntegrable 0 1)
      (intervalIntegrable_const (c := (R * Mu) ^ 2)) fun z _ ↦ ?_).trans_eq (by simp)
    dsimp only [f, Pi.pow_apply, Function.comp_apply, id_eq]
    rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [abs_mul, abs_of_nonneg (by linarith [hr.1])]
    exact mul_le_mul hr.2 (abs_cylRadialComp_le hu_le r 0 z) (abs_nonneg _) hR_pos.le
  have hf_sq_poin : 2 * Real.pi * rectIntP R (fun r z ↦ f r z ^ 2) ≤ R * Eu := by
    rw [← boxIntP_lift2D hR ((hf_cd.continuous.pow 2).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)),
      boxIntP_congr R (g := fun r θ z ↦ r * (cylRadialComp u r θ z ^ 2 * r))
        fun r hr θ _ z _ ↦ by dsimp only [f]; rw [haxi_u r (by linarith [hr.1]) 0 θ z]; ring]
    have hmono1 := boxIntP_mono hR
      (f := fun r θ z ↦ r * (cylRadialComp u r θ z ^ 2 * r))
      (g := fun r θ z ↦ R * (cylRadialComp u r θ z ^ 2 * r))
      (integrableOn_box3D_of_continuous (R := R)
        (h := fun r θ z ↦ r * (cylRadialComp u r θ z ^ 2 * r))
        ((continuous_fst.comp continuous_fst).mul
          ((hur_cd.continuous.pow 2).mul (continuous_fst.comp continuous_fst))))
      ((integrableOn_box3D_of_continuous (R := R) (h := fun r θ z ↦ cylRadialComp u r θ z ^ 2 * r)
        ((hur_cd.continuous.pow 2).mul (continuous_fst.comp continuous_fst))).const_mul R)
      fun r hr θ _ z _ ↦ mul_le_mul_of_nonneg_right hr.2
        (mul_nonneg (sq_nonneg _) (by linarith [hr.1]))
    have hmono1_rhs : boxIntP R (fun r θ z ↦ R * (cylRadialComp u r θ z ^ 2 * r)) =
        R * boxIntP R (fun r θ z ↦ cylRadialComp u r θ z ^ 2 * r) := by
      simp_rw [boxIntP_def, intervalIntegral.integral_const_mul]
    rw [hmono1_rhs] at hmono1
    exact hmono1.trans (mul_le_mul_of_nonneg_left
      (radial_poincare_energy_le hu hper_u hdiv_u haxi_u hR) hR_pos.le)
  rw [boxIntP_lift2D hR hgsq]
  refine ⟨(Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left
      (hbnd.trans (mul_le_mul_of_nonneg_left hf_sq_linf (sq_nonneg _))) (by positivity)).trans_eq
      (by
        dsimp [K_inf]
        simp only [mul_pow]; rw [Real.sq_sqrt (by positivity)]; ring))).trans_eq
      (Real.sqrt_sq (by dsimp [K_inf]; positivity)), ?_⟩
  have h1 : 2 * Real.pi * rectIntP R (fun r z ↦ g r z ^ 2) ≤ CB ^ 2 * (R * Eu) := by
    have := mul_le_mul_of_nonneg_left hbnd (by positivity : 0 ≤ 2 * Real.pi)
    have := mul_le_mul_of_nonneg_left hf_sq_poin (sq_nonneg CB); linarith
  exact (Real.sqrt_le_sqrt (h1.trans_eq (by
    rw [mul_pow, mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hR_pos.le,
      Real.sq_sqrt hEu_nn]; ring))).trans_eq (Real.sqrt_sq (by positivity))

private lemma abs_swirl_theta_flux_le
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) {R : ℝ} (hR : 2 ≤ R) {K_inf : ℝ} (hK_inf : 0 < K_inf)
    (h_radial_poin_E : boxIntP R (fun r θ z ↦ cylRadialComp u r θ z ^ 2 * r) ≤
      boxIntP R (fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r))
    {Ψr : ℝ → ℝ → ℝ} (hΨr_m : Measurable (fun q : ℝ × ℝ ↦ Ψr q.1 q.2))
    (hΨr_sq : IntegrableOn (fun q : ℝ × ℝ ↦ Ψr q.1 q.2 ^ 2) (rectDomP R) volume)
    (hΨr_inf : Real.sqrt (boxIntP R (fun r _ z ↦ Ψr r z ^ 2)) ≤ K_inf * R) :
    |boxIntP R (fun r θ z ↦
        (2 * invR r ^ 2 * cylPartialTheta (cylSwirlComp u) r θ z) * Ψr r z)| ≤
      24 * K_inf * R ^ ((1 : ℝ) / 2) *
        Real.sqrt (boxIntP R (fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r)) := by
  have hR_pos : 0 < R := by linarith
  set Eu : ℝ := boxIntP R (fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r)
  obtain ⟨hur_cd, huth_cd, _⟩ := contDiff_cylComps3 hu
  obtain ⟨_, hdth_uth, _⟩ := contDiff_cylPartials huth_cd
  have hFc : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
      2 * invR q.1.1 ^ 2 * cylPartialTheta (cylSwirlComp u) q.1.1 q.1.2 q.2) :=
    (continuous_const.mul (continuous_invR.pow 2)).mul hdth_uth.continuous
  let G1 : ℝ → ℝ → ℝ → ℝ := fun r θ z ↦
    invR r * (cylPartialTheta (cylSwirlComp u) r θ z + cylRadialComp u r θ z)
  have hG1c : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ G1 q.1.1 q.1.2 q.2) :=
    continuous_invR.mul (hdth_uth.continuous.add hur_cd.continuous)
  have hG1_E : boxIntP R (fun r θ z ↦ G1 r θ z ^ 2 * r) ≤ Eu :=
    boxIntP_mono hR
      (f := fun r θ z ↦ G1 r θ z ^ 2 * r) (g := fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r)
      (integrableOn_box3D_of_continuous (R := R) (h := fun r θ z ↦ G1 r θ z ^ 2 * r)
        ((hG1c.pow 2).mul (continuous_fst.comp continuous_fst)))
      (integrableOn_box3D_of_continuous (R := R)
        (h := fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r)
        (((continuous_gradNormSq3P hu).comp continuous_cylPoint3P).mul
          (continuous_fst.comp continuous_fst)))
      fun r hr θ _ z _ ↦ by
        have hpt : |G1 r θ z| ≤ Real.sqrt (gradNormSq3 u (cylPoint r θ z)) := by
          dsimp only [G1]; rw [invR_eq_inv (by linarith [hr.1])]
          exact abs_inv_mul_cylPartialTheta_add_radial_le hu (by linarith [hr.1]) θ z
        rw [← sq_abs]
        exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (abs_nonneg _) hpt 2).trans_eq
          (Real.sq_sqrt (gradNormSq3_nonneg u _))) (by linarith [hr.1])
  have hsq_le : boxIntP R (fun r θ z ↦
      (2 * invR r ^ 2 * cylPartialTheta (cylSwirlComp u) r θ z) ^ 2 * r) ≤
      (12 / R) ^ 2 * (Eu + Eu) := by
    have hmono := boxIntP_mono hR
      (f := fun r θ z ↦ (2 * invR r ^ 2 * cylPartialTheta (cylSwirlComp u) r θ z) ^ 2 * r)
      (g := fun r θ z ↦ (12 / R) ^ 2 * (G1 r θ z ^ 2 * r + cylRadialComp u r θ z ^ 2 * r))
      (integrableOn_box3D_of_continuous (R := R)
        (h := fun r θ z ↦ (2 * invR r ^ 2 * cylPartialTheta (cylSwirlComp u) r θ z) ^ 2 * r)
        ((hFc.pow 2).mul (continuous_fst.comp continuous_fst)))
      ((integrableOn_box3D_of_continuous (R := R)
        (h := fun r θ z ↦ G1 r θ z ^ 2 * r + cylRadialComp u r θ z ^ 2 * r)
        (((hG1c.pow 2).mul (continuous_fst.comp continuous_fst)).add
          ((hur_cd.continuous.pow 2).mul (continuous_fst.comp continuous_fst)))).const_mul
        ((12 / R) ^ 2))
      fun r hr θ _ z _ ↦ by
        have hr_pos' : 0 < r := by linarith [hr.1]
        have hr1 : 1 ≤ r := by linarith [hr.1, hR]
        have hR2_le : R / 2 ≤ r := by linarith [hr.1, hR]
        rw [invR_eq_inv hr1]
        have hinv_le : r⁻¹ ≤ 2 / R :=
          (inv_anti₀ (by linarith : 0 < R / 2) hR2_le).trans_eq (by rw [inv_div])
        have hinv2_le : r⁻¹ ^ 2 ≤ 4 / R :=
          (pow_le_pow_left₀ (inv_nonneg.2 hr_pos'.le) hinv_le 2).trans
            (by rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hR_pos) hR_pos]; nlinarith)
        set A1 : ℝ := r⁻¹ * (cylPartialTheta (cylSwirlComp u) r θ z + cylRadialComp u r θ z)
        set A2 : ℝ := cylRadialComp u r θ z
        have hid : 2 * r⁻¹ ^ 2 * cylPartialTheta (cylSwirlComp u) r θ z =
            (2 * r⁻¹) * A1 - (2 * r⁻¹ ^ 2) * A2 := by
          dsimp [A1, A2]; field_simp [hr_pos'.ne']; ring
        have h1 : |(2 * r⁻¹) * A1 - (2 * r⁻¹ ^ 2) * A2| ≤ (4 / R) * |A1| + (8 / R) * |A2| := by
          refine (abs_sub _ _).trans ?_
          simp only [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
            abs_of_nonneg (inv_nonneg.2 hr_pos'.le), abs_of_nonneg (sq_nonneg r⁻¹)]
          rw [show (4 : ℝ) / R = 2 * (2 / R) by ring, show (8 : ℝ) / R = 2 * (4 / R) by ring]
          gcongr
        have h2 : ((4 / R) * |A1| + (8 / R) * |A2|) ^ 2 ≤ (12 / R) ^ 2 * (A1 ^ 2 + A2 ^ 2) := by
          rw [← sq_abs A1, ← sq_abs A2]
          have hnn : 0 ≤ (8 * |A1| - 4 * |A2|) ^ 2 + 64 * (|A1| ^ 2 + |A2| ^ 2) := by positivity
          have hcalc : (12 / R) ^ 2 * (|A1| ^ 2 + |A2| ^ 2) -
              ((4 / R) * |A1| + (8 / R) * |A2|) ^ 2 =
              R⁻¹ ^ 2 * ((8 * |A1| - 4 * |A2|) ^ 2 + 64 * (|A1| ^ 2 + |A2| ^ 2)) := by
            simp only [div_eq_mul_inv]; ring
          linarith [mul_nonneg (sq_nonneg R⁻¹) hnn]
        have hsq_pt : ((2 * r⁻¹) * A1 - (2 * r⁻¹ ^ 2) * A2) ^ 2 ≤
            (12 / R) ^ 2 * (A1 ^ 2 + A2 ^ 2) := by
          rw [← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans h2
        rw [show G1 r θ z = A1 by dsimp [G1, A1]; rw [invR_eq_inv hr1], hid]
        exact (mul_le_mul_of_nonneg_right hsq_pt hr_pos'.le).trans_eq (by ring)
    have hmono_rhs : boxIntP R
        (fun r θ z ↦ (12 / R) ^ 2 * (G1 r θ z ^ 2 * r + cylRadialComp u r θ z ^ 2 * r)) =
        (12 / R) ^ 2 *
          boxIntP R (fun r θ z ↦ G1 r θ z ^ 2 * r + cylRadialComp u r θ z ^ 2 * r) := by
      simp_rw [boxIntP_def, intervalIntegral.integral_const_mul]
    rw [hmono_rhs, boxIntP_add hR
      (f := fun r θ z ↦ G1 r θ z ^ 2 * r) (g := fun r θ z ↦ cylRadialComp u r θ z ^ 2 * r)
      (integrableOn_box3D_of_continuous (R := R) (h := fun r θ z ↦ G1 r θ z ^ 2 * r)
        ((hG1c.pow 2).mul (continuous_fst.comp continuous_fst)))
      (integrableOn_box3D_of_continuous (R := R)
        (h := fun r θ z ↦ cylRadialComp u r θ z ^ 2 * r)
        ((hur_cd.continuous.pow 2).mul (continuous_fst.comp continuous_fst)))] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left (add_le_add hG1_E h_radial_poin_E) (sq_nonneg _))
  have hF_L2 : Real.sqrt (boxIntP R (fun r θ z ↦
      (2 * invR r ^ 2 * cylPartialTheta (cylSwirlComp u) r θ z) ^ 2)) ≤
      (12 / R) * Real.sqrt (2 / R) * Real.sqrt (Eu + Eu) := by
    have h1 := sqrt_boxIntP_sq_le_sqrt_div_r hR hFc hsq_le
    rw [Real.sqrt_mul (sq_nonneg _) _, Real.sqrt_sq (by positivity)] at h1; linarith
  refine ((abs_boxIntP_mul_le_sqrt hR hFc.measurable (lift2D_measurable hΨr_m)
    (integrableOn_box3D_of_continuous (R := R)
      (h := fun r θ z ↦ (2 * invR r ^ 2 * cylPartialTheta (cylSwirlComp u) r θ z) ^ 2)
      (hFc.pow 2))
    (lift2D_integrableOn_sq_box3D hΨr_sq)).trans
    (mul_le_mul hF_L2 hΨr_inf (Real.sqrt_nonneg _) (by positivity))).trans ?_
  have hrle : R ^ (-(1 : ℝ) / 2) ≤ R ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have heq : ((12 / R) * Real.sqrt (2 / R) * Real.sqrt (Eu + Eu)) * (K_inf * R) =
      24 * R ^ (-(1 : ℝ) / 2) * K_inf * Real.sqrt Eu := by
    rw [show Eu + Eu = 2 * Eu by ring, Real.sqrt_mul zero_le_two, Real.sqrt_div zero_le_two]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have hrpow : (Real.sqrt R)⁻¹ = R ^ (-(1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hR_pos.le]; norm_num
    calc (12 / R) * (Real.sqrt 2 / Real.sqrt R) * (Real.sqrt 2 * Real.sqrt Eu) * (K_inf * R)
        = 12 * (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt R)⁻¹ * (R⁻¹ * R) * K_inf *
            Real.sqrt Eu := by ring
      _ = 24 * R ^ (-(1 : ℝ) / 2) * K_inf * Real.sqrt Eu := by
          rw [hsq2, hrpow, inv_mul_cancel₀ hR_pos.ne']; ring
  rw [heq]
  have hbound : 24 * R ^ (-(1 : ℝ) / 2) * K_inf * Real.sqrt Eu ≤
      24 * R ^ ((1 : ℝ) / 2) * K_inf * Real.sqrt Eu := by gcongr
  linarith

private lemma abs_boxIntP_axisDeriv_bound {R : ℝ} (hR : 2 ≤ R) {K_inf : ℝ} (hK_inf : 0 ≤ K_inf)
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u)
    {F : ℝ → ℝ → ℝ → ℝ} (hFc : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2))
    (hF : ∀ {r : ℝ}, 0 < r → ∀ θ z, |F r θ z| ≤ Real.sqrt (gradNormSq3 u (cylPoint r θ z)))
    {ψ : ℝ → ℝ → ℝ} (hψm : Measurable (fun q : ℝ × ℝ ↦ ψ q.1 q.2))
    (hψsq : IntegrableOn (fun q : ℝ × ℝ ↦ ψ q.1 q.2 ^ 2) (rectDomP R) volume)
    (hψ_inf : Real.sqrt (boxIntP R (fun r _ z ↦ ψ r z ^ 2)) ≤ K_inf * R) :
    |boxIntP R (fun r θ z ↦ F r θ z * ψ r z)| ≤
      Real.sqrt 2 * K_inf * R ^ ((1 : ℝ) / 2) *
        Real.sqrt (boxIntP R (fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r)) := by
  simpa using abs_boxIntP_grad_bound hR hK_inf hu hFc zero_le_one
    (fun r hr θ _ z _ ↦ by simpa using hF (by linarith [hr.1]) θ z) hψm hψsq hψ_inf

private lemma abs_J31_case2_le
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ ∞ u) (hb : ContDiff ℝ ∞ b) (hp : ContDiff ℝ ∞ p)
    (hper_u : IsPeriodicInZ u) (hdiv_u : ∀ x, divergence3 u x = 0)
    (hmom : ∀ x, convective3 u u x + gradient3 p x - convective3 b b x - vecLaplacian3 u x = 0)
    (haxi_u : IsAxisymmetricCylComp (cylRadialComp u))
    (haxi_b : IsAxisymmetricCylComp (cylRadialComp b))
    {Mu Mb : ℝ} (hMu_pos : 0 < Mu) (hMb_pos : 0 < Mb)
    (hu_le : ∀ x, ‖u x‖ ≤ Mu) (hb_le : ∀ x, ‖b x‖ ≤ Mb)
    {R : ℝ} (hR : 2 ≤ R)
    (B : BogovskiiRect2DPair R (fun r z ↦ r * cylRadialComp u r 0 z)) :
    |boxIntP R (fun r θ z ↦ deriv (fun ρ ↦ p (cylPoint ρ θ z)) r * B.Ψr r z)| ≤
      ((4 + 2 * Mu + 2 * Mb) * Real.sqrt 2 *
          (Real.sqrt (2 * Real.pi) * bogovskiiFullConst * Mu) +
        24 * (Real.sqrt (2 * Real.pi) * bogovskiiFullConst * Mu) +
        2 * (Mu ^ 2 + Mb ^ 2) * Real.sqrt (2 * Real.pi) * bogovskiiFullConst) *
        R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R) := by
  have hl_Ψr := B.l2_all.1
  have hl_dr_Ψr := B.l2_all.2.2.1
  have hl_dz_Ψr := B.l2_all.2.2.2.1
  have hΨr_m := hl_Ψr.1; have hΨr_sq := hl_Ψr.2.1
  have hdr_Ψr_m := hl_dr_Ψr.1; have hdr_Ψr_sq := hl_dr_Ψr.2.1
  have hdz_Ψr_m := hl_dz_Ψr.1; have hdz_Ψr_sq := hl_dz_Ψr.2.1
  obtain ⟨hΨr_inf, hΨr_en⟩ := bogovskii_L2_and_energy_bounds hu hper_u hdiv_u haxi_u hu_le hR hl_Ψr
  obtain ⟨hdr_Ψr_inf, _⟩ := bogovskii_L2_and_energy_bounds hu hper_u hdiv_u haxi_u hu_le hR hl_dr_Ψr
  obtain ⟨hdz_Ψr_inf, _⟩ := bogovskii_L2_and_energy_bounds hu hper_u hdiv_u haxi_u hu_le hR hl_dz_Ψr
  have h_radial_poin_E := radial_poincare_energy_le hu hper_u hdiv_u haxi_u hR
  have hR_pos : 0 < R := by linarith
  set CB : ℝ := bogovskiiFullConst; have hCB_pos : 0 < CB := bogovskiiFullConst_pos
  set K_inf : ℝ := Real.sqrt (2 * Real.pi) * CB * Mu; have hK_inf_pos : 0 < K_inf := by positivity
  obtain ⟨hsqrt_Eu, hsqrt_Eb⟩ := annulusDirichletEnergy_piecesP hu hb hR
  set Eu : ℝ := boxIntP R (fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r)
  set Eb : ℝ := boxIntP R (fun r θ z ↦ gradNormSq3 b (cylPoint r θ z) * r)
  obtain ⟨hur_cd, huth_cd, huz_cd⟩ := contDiff_cylComps3 hu
  obtain ⟨hbr_cd, hbth_cd, hbz_cd⟩ := contDiff_cylComps3 hb
  obtain ⟨hdr_ur, _, hdz_ur⟩ := contDiff_cylPartials hur_cd
  obtain ⟨hdr_br, _, hdz_br⟩ := contDiff_cylPartials hbr_cd
  obtain ⟨_, hdth_uth, _⟩ := contDiff_cylPartials huth_cd
  obtain ⟨hdr2_ur, _, _⟩ := contDiff_cylPartials hdr_ur
  obtain ⟨_, _, hdz2_ur⟩ := contDiff_cylPartials hdz_ur
  let T1 := -boxIntP R (fun r θ z ↦ cylPartialR (cylRadialComp u) r θ z * B.dr_Ψr r z)
  let T2 := -boxIntP R (fun r θ z ↦ cylPartialZ (cylRadialComp u) r θ z * B.dz_Ψr r z)
  let T3 := boxIntP R (fun r θ z ↦ (invR r * cylPartialR (cylRadialComp u) r θ z) * B.Ψr r z)
  let T4 := -boxIntP R (fun r θ z ↦ (cylRadialComp u r θ z * invR r ^ 2) * B.Ψr r z)
  let T5 := boxIntP R (fun r θ z ↦
    (((cylSwirlComp u r θ z) ^ 2 - (cylSwirlComp b r θ z) ^ 2) * invR r) * B.Ψr r z)
  let T6 := -boxIntP R (fun r θ z ↦
    (2 * invR r ^ 2 * cylPartialTheta (cylSwirlComp u) r θ z) * B.Ψr r z)
  let T7 := -boxIntP R (fun r θ z ↦
    (cylRadialComp u r θ z * cylPartialR (cylRadialComp u) r θ z +
      cylAxialComp u r θ z * cylPartialZ (cylRadialComp u) r θ z) * B.Ψr r z)
  let T8 := boxIntP R (fun r θ z ↦
    (cylRadialComp b r θ z * cylPartialR (cylRadialComp b) r θ z +
      cylAxialComp b r θ z * cylPartialZ (cylRadialComp b) r θ z) * B.Ψr r z)
  have hJ31_eq : boxIntP R (fun r θ z ↦ deriv (fun ρ ↦ p (cylPoint ρ θ z)) r * B.Ψr r z) =
      T1 + T2 + T3 + T4 + T5 + T6 + T7 + T8 := by
    have hi (F : ℝ → ℝ → ℝ → ℝ)
        (hFc : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2)) :=
      integrableOn_cont_mul_2d_box3D R hFc hΨr_m hΨr_sq
    have hi1 := hi _ hdr2_ur.continuous; have hi2 := hi _ hdz2_ur.continuous
    have hi3 := hi (fun r θ z ↦ invR r * cylPartialR (cylRadialComp u) r θ z)
      (continuous_invR.mul hdr_ur.continuous)
    have hi4 := hi (fun r θ z ↦ cylRadialComp u r θ z * invR r ^ 2)
      (hur_cd.continuous.mul (continuous_invR.pow 2))
    have hi5 := hi
      (fun r θ z ↦ ((cylSwirlComp u r θ z) ^ 2 - (cylSwirlComp b r θ z) ^ 2) * invR r)
      (((huth_cd.continuous.pow 2).sub (hbth_cd.continuous.pow 2)).mul continuous_invR)
    have hi6 := hi (fun r θ z ↦ 2 * invR r ^ 2 * cylPartialTheta (cylSwirlComp u) r θ z)
      ((continuous_const.mul (continuous_invR.pow 2)).mul hdth_uth.continuous)
    have hi7 := hi
      (fun r θ z ↦ -(cylRadialComp u r θ z * cylPartialR (cylRadialComp u) r θ z +
        cylAxialComp u r θ z * cylPartialZ (cylRadialComp u) r θ z))
      (((hur_cd.continuous.mul hdr_ur.continuous).add
        (huz_cd.continuous.mul hdz_ur.continuous)).neg)
    have hi8 := hi
      (fun r θ z ↦ cylRadialComp b r θ z * cylPartialR (cylRadialComp b) r θ z +
        cylAxialComp b r θ z * cylPartialZ (cylRadialComp b) r θ z)
      ((hbr_cd.continuous.mul hdr_br.continuous).add (hbz_cd.continuous.mul hdz_br.continuous))
    rw [boxIntP_congr R (g := fun r θ z ↦
        (cylPartialR (cylPartialR (cylRadialComp u)) r θ z * B.Ψr r z +
          cylPartialZ (cylPartialZ (cylRadialComp u)) r θ z * B.Ψr r z) +
        ((invR r * cylPartialR (cylRadialComp u) r θ z) * B.Ψr r z -
          (cylRadialComp u r θ z * invR r ^ 2) * B.Ψr r z) +
        ((((cylSwirlComp u r θ z) ^ 2 - (cylSwirlComp b r θ z) ^ 2) * invR r) * B.Ψr r z -
          (2 * invR r ^ 2 * cylPartialTheta (cylSwirlComp u) r θ z) * B.Ψr r z) +
        (-(cylRadialComp u r θ z * cylPartialR (cylRadialComp u) r θ z +
            cylAxialComp u r θ z * cylPartialZ (cylRadialComp u) r θ z) * B.Ψr r z +
          (cylRadialComp b r θ z * cylPartialR (cylRadialComp b) r θ z +
            cylAxialComp b r θ z * cylPartialZ (cylRadialComp b) r θ z) * B.Ψr r z))
        fun r hr θ _ z _ ↦ by
          have hr_pos' : 0 < r := by linarith [hr.1]
          rw [radial_dp_eq_of_axisym hu hb hp hmom haxi_u haxi_b hr_pos' θ z,
            invR_eq_inv (by linarith [hr.1])]; simp only [div_eq_mul_inv]; ring,
      boxIntP_add hR (((hi1.add hi2).add (hi3.sub hi4)).add (hi5.sub hi6)) (hi7.add hi8),
      boxIntP_add hR ((hi1.add hi2).add (hi3.sub hi4)) (hi5.sub hi6),
      boxIntP_add hR (hi1.add hi2) (hi3.sub hi4), boxIntP_add hR hi1 hi2,
      boxIntP_sub hR hi3 hi4, boxIntP_sub hR hi5 hi6, boxIntP_add hR hi7 hi8,
      boxIntP_ibp_r hR hdr_ur hΨr_m hdr_Ψr_m hΨr_sq hdr_Ψr_sq
        (fun hH ↦ by simpa using B.ibp_deriv 0 0 hH),
      boxIntP_ibp_z hR hdz_ur hΨr_m hdz_Ψr_m hΨr_sq hdz_Ψr_sq
        (fun hH ↦ by simpa using B.ibp_deriv 0 1 hH),
      boxIntP_neg_left]
    dsimp only [T1, T2, T3, T4, T5, T6, T7, T8]; ring
  have b1 : |T1| ≤ Real.sqrt 2 * K_inf * R ^ ((1 : ℝ) / 2) * Real.sqrt Eu := by
    dsimp only [T1]; rw [abs_neg]
    exact abs_boxIntP_axisDeriv_bound hR hK_inf_pos.le hu hdr_ur.continuous
      (fun h ↦ abs_cylPartialR_cylRadialComp_le hu h) hdr_Ψr_m hdr_Ψr_sq hdr_Ψr_inf
  have b2 : |T2| ≤ Real.sqrt 2 * K_inf * R ^ ((1 : ℝ) / 2) * Real.sqrt Eu := by
    dsimp only [T2]; rw [abs_neg]
    exact abs_boxIntP_axisDeriv_bound hR hK_inf_pos.le hu hdz_ur.continuous
      (fun h ↦ abs_cylPartialZ_cylRadialComp_le hu h) hdz_Ψr_m hdz_Ψr_sq hdz_Ψr_inf
  have b3 : |T3| ≤ Real.sqrt 2 * K_inf * R ^ ((1 : ℝ) / 2) * Real.sqrt Eu := by
    simpa using abs_boxIntP_grad_bound hR hK_inf_pos.le hu (continuous_invR.mul hdr_ur.continuous)
      zero_le_one (fun r hr θ _ z _ ↦
        abs_invR_mul_grad_le hR (fun h ↦ abs_cylPartialR_cylRadialComp_le hu h) hr θ z)
      hΨr_m hΨr_sq hΨr_inf
  have b4 : |T4| ≤ Real.sqrt 2 * K_inf * R ^ ((1 : ℝ) / 2) * Real.sqrt Eu := by
    dsimp only [T4]; rw [abs_neg]
    have hFc : Continuous
        (fun q : (ℝ × ℝ) × ℝ ↦ cylRadialComp u q.1.1 q.1.2 q.2 * invR q.1.1 ^ 2) :=
      hur_cd.continuous.mul (continuous_invR.pow 2)
    have hsq_le : boxIntP R (fun r θ z ↦ (cylRadialComp u r θ z * invR r ^ 2) ^ 2 * r) ≤ Eu :=
      (boxIntP_mono hR
        (f := fun r θ z ↦ (cylRadialComp u r θ z * invR r ^ 2) ^ 2 * r)
        (g := fun r θ z ↦ cylRadialComp u r θ z ^ 2 * r)
        (integrableOn_box3D_of_continuous (R := R)
          (h := fun r θ z ↦ (cylRadialComp u r θ z * invR r ^ 2) ^ 2 * r)
          ((hFc.pow 2).mul (continuous_fst.comp continuous_fst)))
        (integrableOn_box3D_of_continuous (R := R) (h := fun r θ z ↦ cylRadialComp u r θ z ^ 2 * r)
          ((hur_cd.continuous.pow 2).mul (continuous_fst.comp continuous_fst)))
        fun r hr θ _ z _ ↦ by
          rw [invR_eq_inv (by linarith [hr.1])]
          have hinv1 : (r⁻¹ ^ 2) ^ 2 ≤ 1 := pow_le_one₀ (sq_nonneg _)
            (pow_le_one₀ (inv_nonneg.2 (by linarith [hr.1]))
              (inv_le_one_of_one_le₀ (by linarith [hr.1])))
          have hr_pos' : 0 < r := by linarith [hr.1]
          calc (cylRadialComp u r θ z * r⁻¹ ^ 2) ^ 2 * r
              = (cylRadialComp u r θ z ^ 2 * r) * (r⁻¹ ^ 2) ^ 2 := by ring
            _ ≤ (cylRadialComp u r θ z ^ 2 * r) * 1 :=
                mul_le_mul_of_nonneg_left hinv1 (mul_nonneg (sq_nonneg _) hr_pos'.le)
            _ = cylRadialComp u r θ z ^ 2 * r := mul_one _).trans
        h_radial_poin_E
    exact ((abs_boxIntP_mul_le_sqrt hR hFc.measurable (lift2D_measurable hΨr_m)
      (integrableOn_box3D_of_continuous (R := R)
        (h := fun r θ z ↦ (cylRadialComp u r θ z * invR r ^ 2) ^ 2) (hFc.pow 2))
      (lift2D_integrableOn_sq_box3D hΨr_sq)).trans
      (mul_le_mul (sqrt_boxIntP_sq_le_sqrt_div_r hR hFc hsq_le) hΨr_inf
        (Real.sqrt_nonneg _) (by positivity))).trans_eq
      (by
        rw [show Real.sqrt (2 / R) * Real.sqrt Eu * (K_inf * R) =
            K_inf * (Real.sqrt (2 / R) * R) * Real.sqrt Eu by ring,
          sqrt_two_div_mul_self hR_pos]; ring)
  have b5 : |T5| ≤
      2 * (Mu ^ 2 + Mb ^ 2) * Real.sqrt (2 * Real.pi) * CB * R ^ ((1 : ℝ) / 2) * Real.sqrt Eu := by
    dsimp only [T5]
    have hFc : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
        ((cylSwirlComp u q.1.1 q.1.2 q.2) ^ 2 - (cylSwirlComp b q.1.1 q.1.2 q.2) ^ 2) *
          invR q.1.1) :=
      ((huth_cd.continuous.pow 2).sub (hbth_cd.continuous.pow 2)).mul continuous_invR
    let M5 : ℝ := 2 * (Mu ^ 2 + Mb ^ 2) / R
    have hF_L2 : Real.sqrt (boxIntP R (fun r θ z ↦
        (((cylSwirlComp u r θ z) ^ 2 - (cylSwirlComp b r θ z) ^ 2) * invR r) ^ 2)) ≤
        M5 * Real.sqrt (2 * Real.pi) := by
      have hm := boxIntP_mono hR
        (f := fun r θ z ↦
          (((cylSwirlComp u r θ z) ^ 2 - (cylSwirlComp b r θ z) ^ 2) * invR r) ^ 2)
        (g := fun _ _ _ ↦ M5 ^ 2)
        (integrableOn_box3D_of_continuous (R := R)
          (h := fun r θ z ↦
            (((cylSwirlComp u r θ z) ^ 2 - (cylSwirlComp b r θ z) ^ 2) * invR r) ^ 2)
          (hFc.pow 2))
        (integrableOn_box3D_of_continuous (R := R) (h := fun _ _ _ ↦ M5 ^ 2) continuous_const)
        fun r hr θ _ z _ ↦ by
          have hr1 : 1 ≤ r := by linarith [hr.1, hR]
          have hr_pos' : 0 < r := by linarith
          have hR2_le : R / 2 ≤ r := by linarith [hr.1, hR]
          rw [← sq_abs, invR_eq_inv hr1, abs_mul, abs_of_nonneg (inv_nonneg.2 hr_pos'.le)]
          have hnum : |(cylSwirlComp u r θ z) ^ 2 - (cylSwirlComp b r θ z) ^ 2| ≤
              Mu ^ 2 + Mb ^ 2 := (abs_sub _ _).trans (by
            rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _),
              ← sq_abs (cylSwirlComp u r θ z), ← sq_abs (cylSwirlComp b r θ z)]
            exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) (abs_cylSwirlComp_le hu_le r θ z) 2)
              (pow_le_pow_left₀ (abs_nonneg _) (abs_cylSwirlComp_le hb_le r θ z) 2))
          exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (inv_nonneg.2 hr_pos'.le))
            ((mul_le_mul hnum
              ((inv_anti₀ (by linarith : 0 < R / 2) hR2_le).trans_eq (by rw [inv_div]))
              (inv_nonneg.2 hr_pos'.le) (by positivity)).trans_eq (by dsimp [M5]; ring)) 2
      simp only [boxIntP_def, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
      rw [show (R - (R - 1)) * (2 * Real.pi * (1 * M5 ^ 2)) =
        (M5 * Real.sqrt (2 * Real.pi)) ^ 2 by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring] at hm
      exact (Real.sqrt_le_sqrt hm).trans_eq (Real.sqrt_sq (by positivity))
    refine ((abs_boxIntP_mul_le_sqrt hR hFc.measurable (lift2D_measurable hΨr_m)
      (integrableOn_box3D_of_continuous (R := R)
        (h := fun r θ z ↦
          (((cylSwirlComp u r θ z) ^ 2 - (cylSwirlComp b r θ z) ^ 2) * invR r) ^ 2)
        (hFc.pow 2))
      (lift2D_integrableOn_sq_box3D hΨr_sq)).trans
      (mul_le_mul hF_L2 hΨr_en (Real.sqrt_nonneg _) (by positivity))).trans ?_
    have hinv1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hnn : 0 ≤ 2 * (Mu ^ 2 + Mb ^ 2) * Real.sqrt (2 * Real.pi) * CB *
        R ^ ((1 : ℝ) / 2) * Real.sqrt Eu := by positivity
    rw [show (M5 * Real.sqrt (2 * Real.pi)) * (CB * R ^ ((1 : ℝ) / 2) * Real.sqrt Eu) =
        R⁻¹ * (2 * (Mu ^ 2 + Mb ^ 2) * Real.sqrt (2 * Real.pi) * CB *
          R ^ ((1 : ℝ) / 2) * Real.sqrt Eu) by dsimp [M5]; ring]; nlinarith
  have b6 : |T6| ≤ 24 * K_inf * R ^ ((1 : ℝ) / 2) * Real.sqrt Eu := by
    dsimp only [T6]; rw [abs_neg]
    exact abs_swirl_theta_flux_le hu hR hK_inf_pos h_radial_poin_E hΨr_m hΨr_sq hΨr_inf
  have hadv2 {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
      (hw : ContDiff ℝ ∞ w) {Mw : ℝ} (hMw_pos : 0 < Mw) (hMw : ∀ x, ‖w x‖ ≤ Mw)
      {r : ℝ} (hr : 0 < r) (θ z : ℝ) :
      |cylRadialComp w r θ z * cylPartialR (cylRadialComp w) r θ z +
        cylAxialComp w r θ z * cylPartialZ (cylRadialComp w) r θ z| ≤
        2 * Mw * Real.sqrt (gradNormSq3 w (cylPoint r θ z)) := by
    have h1 := abs_add_le (cylRadialComp w r θ z * cylPartialR (cylRadialComp w) r θ z)
      (cylAxialComp w r θ z * cylPartialZ (cylRadialComp w) r θ z)
    rw [abs_mul, abs_mul] at h1
    linarith [mul_le_mul (abs_cylRadialComp_le hMw r θ z)
        (abs_cylPartialR_cylRadialComp_le hw hr θ z) (abs_nonneg _) hMw_pos.le,
      mul_le_mul (abs_cylAxialComp_le hMw r θ z)
        (abs_cylPartialZ_cylRadialComp_le hw hr θ z) (abs_nonneg _) hMw_pos.le]
  have b7 : |T7| ≤ 2 * Mu * Real.sqrt 2 * K_inf * R ^ ((1 : ℝ) / 2) * Real.sqrt Eu := by
    dsimp only [T7]; rw [abs_neg]
    exact abs_boxIntP_grad_bound hR hK_inf_pos.le hu
      ((hur_cd.continuous.mul hdr_ur.continuous).add (huz_cd.continuous.mul hdz_ur.continuous))
      (by positivity) (fun r hr θ _ z _ ↦ hadv2 hu hMu_pos hu_le (by linarith [hr.1]) θ z)
      hΨr_m hΨr_sq hΨr_inf
  have b8 : |T8| ≤ 2 * Mb * Real.sqrt 2 * K_inf * R ^ ((1 : ℝ) / 2) * Real.sqrt Eb :=
    abs_boxIntP_grad_bound hR hK_inf_pos.le hb
      ((hbr_cd.continuous.mul hdr_br.continuous).add (hbz_cd.continuous.mul hdz_br.continuous))
      (by positivity) (fun r hr θ _ z _ ↦ hadv2 hb hMb_pos hb_le (by linarith [hr.1]) θ z)
      hΨr_m hΨr_sq hΨr_inf
  set E_tot : ℝ := Real.sqrt (annulusDirichletEnergy u b R)
  rw [hJ31_eq]
  linarith [abs_sum8_le T1 T2 T3 T4 T5 T6 T7 T8,
    mul_sqrt_le_etot (by positivity) b1 hsqrt_Eu, mul_sqrt_le_etot (by positivity) b2 hsqrt_Eu,
    mul_sqrt_le_etot (by positivity) b3 hsqrt_Eu, mul_sqrt_le_etot (by positivity) b4 hsqrt_Eu,
    mul_sqrt_le_etot (by positivity) b5 hsqrt_Eu, mul_sqrt_le_etot (by positivity) b6 hsqrt_Eu,
    mul_sqrt_le_etot (by positivity) b7 hsqrt_Eu, mul_sqrt_le_etot (by positivity) b8 hsqrt_Eb,
    show Real.sqrt 2 * K_inf * R ^ ((1 : ℝ) / 2) * E_tot +
        Real.sqrt 2 * K_inf * R ^ ((1 : ℝ) / 2) * E_tot +
        Real.sqrt 2 * K_inf * R ^ ((1 : ℝ) / 2) * E_tot +
        Real.sqrt 2 * K_inf * R ^ ((1 : ℝ) / 2) * E_tot +
        2 * (Mu ^ 2 + Mb ^ 2) * Real.sqrt (2 * Real.pi) * CB * R ^ ((1 : ℝ) / 2) * E_tot +
        24 * K_inf * R ^ ((1 : ℝ) / 2) * E_tot +
        2 * Mu * Real.sqrt 2 * K_inf * R ^ ((1 : ℝ) / 2) * E_tot +
        2 * Mb * Real.sqrt 2 * K_inf * R ^ ((1 : ℝ) / 2) * E_tot =
        ((4 + 2 * Mu + 2 * Mb) * Real.sqrt 2 * K_inf + 24 * K_inf +
          2 * (Mu ^ 2 + Mb ^ 2) * Real.sqrt (2 * Real.pi) * CB) *
          R ^ ((1 : ℝ) / 2) * E_tot by ring]

private lemma abs_J32_case2_le
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ ∞ u) (hb : ContDiff ℝ ∞ b) (hp : ContDiff ℝ ∞ p)
    (hper_u : IsPeriodicInZ u) (hdiv_u : ∀ x, divergence3 u x = 0)
    (hmom : ∀ x, convective3 u u x + gradient3 p x - convective3 b b x - vecLaplacian3 u x = 0)
    (haxi_u : IsAxisymmetricCylComp (cylRadialComp u))
    {Mu Mb : ℝ} (hMu_pos : 0 < Mu) (hMb_pos : 0 < Mb)
    (hu_le : ∀ x, ‖u x‖ ≤ Mu) (hb_le : ∀ x, ‖b x‖ ≤ Mb)
    {R : ℝ} (hR : 2 ≤ R)
    (B : BogovskiiRect2DPair R (fun r z ↦ r * cylRadialComp u r 0 z)) :
    |boxIntP R (fun r θ z ↦ deriv (fun ζ ↦ p (cylPoint r θ ζ)) z * B.Ψz r z)| ≤
      ((3 + 3 * Mu + 3 * Mb) * Real.sqrt 2 *
          (Real.sqrt (2 * Real.pi) * bogovskiiFullConst * Mu)) *
        R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R) := by
  have hl_Ψz := B.l2_all.2.1
  have hl_dr_Ψz := B.l2_all.2.2.2.2.1
  have hl_dz_Ψz := B.l2_all.2.2.2.2.2
  have hΨz_m := hl_Ψz.1; have hΨz_sq := hl_Ψz.2.1
  have hdr_Ψz_m := hl_dr_Ψz.1; have hdr_Ψz_sq := hl_dr_Ψz.2.1
  have hdz_Ψz_m := hl_dz_Ψz.1; have hdz_Ψz_sq := hl_dz_Ψz.2.1
  obtain ⟨hΨz_inf, _⟩ := bogovskii_L2_and_energy_bounds hu hper_u hdiv_u haxi_u hu_le hR hl_Ψz
  obtain ⟨hdr_Ψz_inf, _⟩ := bogovskii_L2_and_energy_bounds hu hper_u hdiv_u haxi_u hu_le hR hl_dr_Ψz
  obtain ⟨hdz_Ψz_inf, _⟩ := bogovskii_L2_and_energy_bounds hu hper_u hdiv_u haxi_u hu_le hR hl_dz_Ψz
  have hCB_pos : 0 < bogovskiiFullConst := bogovskiiFullConst_pos
  set K_inf : ℝ := Real.sqrt (2 * Real.pi) * bogovskiiFullConst * Mu
  have hK_inf_pos : 0 < K_inf := by positivity
  obtain ⟨hsqrt_Eu, hsqrt_Eb⟩ := annulusDirichletEnergy_piecesP hu hb hR
  set Eu : ℝ := boxIntP R (fun r θ z ↦ gradNormSq3 u (cylPoint r θ z) * r)
  set Eb : ℝ := boxIntP R (fun r θ z ↦ gradNormSq3 b (cylPoint r θ z) * r)
  obtain ⟨_, _, huz_cd⟩ := contDiff_cylComps3 hu
  obtain ⟨_, _, hbz_cd⟩ := contDiff_cylComps3 hb
  obtain ⟨hdr_uz, hdth_uz, hdz_uz⟩ := contDiff_cylPartials huz_cd
  obtain ⟨hdr2_uz, _, _⟩ := contDiff_cylPartials hdr_uz
  obtain ⟨_, hdth2_uz, _⟩ := contDiff_cylPartials hdth_uz
  obtain ⟨_, _, hdz2_uz⟩ := contDiff_cylPartials hdz_uz
  let Z1 := -boxIntP R (fun r θ z ↦ cylPartialR (cylAxialComp u) r θ z * B.dr_Ψz r z)
  let Z2 := -boxIntP R (fun r θ z ↦ cylPartialZ (cylAxialComp u) r θ z * B.dz_Ψz r z)
  let Z3 := boxIntP R (fun r θ z ↦ (invR r * cylPartialR (cylAxialComp u) r θ z) * B.Ψz r z)
  let Z4 := -boxIntP R (fun r θ z ↦ cylAdvectionReg u (cylAxialComp u) r θ z * B.Ψz r z)
  let Z5 := boxIntP R (fun r θ z ↦ cylAdvectionReg b (cylAxialComp b) r θ z * B.Ψz r z)
  have hJ32_eq : boxIntP R (fun r θ z ↦ deriv (fun ζ ↦ p (cylPoint r θ ζ)) z * B.Ψz r z) =
      Z1 + Z2 + Z3 + Z4 + Z5 := by
    have hz (F : ℝ → ℝ → ℝ → ℝ)
        (hFc : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2)) :=
      integrableOn_cont_mul_2d_box3D R hFc hΨz_m hΨz_sq
    have hz1 := hz _ hdr2_uz.continuous; have hz2 := hz _ hdz2_uz.continuous
    have hz3 := hz
      (fun r θ z ↦ invR r ^ 2 * cylPartialTheta (cylPartialTheta (cylAxialComp u)) r θ z)
      ((continuous_invR.pow 2).mul hdth2_uz.continuous)
    have hz4 := hz (fun r θ z ↦ invR r * cylPartialR (cylAxialComp u) r θ z)
      (continuous_invR.mul hdr_uz.continuous)
    have hz5 := hz (fun r θ z ↦ -cylAdvectionReg u (cylAxialComp u) r θ z)
      (continuous_cylAdvectionReg hu huz_cd).neg
    have hz6 := hz _ (continuous_cylAdvectionReg hb hbz_cd)
    rw [boxIntP_congr R (g := fun r θ z ↦
        (cylPartialR (cylPartialR (cylAxialComp u)) r θ z * B.Ψz r z +
          cylPartialZ (cylPartialZ (cylAxialComp u)) r θ z * B.Ψz r z) +
        ((invR r ^ 2 * cylPartialTheta (cylPartialTheta (cylAxialComp u)) r θ z) * B.Ψz r z +
          (invR r * cylPartialR (cylAxialComp u) r θ z) * B.Ψz r z) +
        (-cylAdvectionReg u (cylAxialComp u) r θ z * B.Ψz r z +
          cylAdvectionReg b (cylAxialComp b) r θ z * B.Ψz r z))
        fun r hr θ _ z _ ↦ by
          have hr1 : 1 ≤ r := by linarith [hr.1, hR]
          have hm := cyl_momentum_axial hu hb hp hmom (by linarith : 0 < r) θ z
          rw [cylLaplacian_def] at hm
          rw [invR_eq_inv hr1, cylAdvectionReg_eq_of_one_le u _ hr1,
            cylAdvectionReg_eq_of_one_le b _ hr1]
          have hdp : deriv (fun ζ ↦ p (cylPoint r θ ζ)) z =
              cylPartialR (cylPartialR (cylAxialComp u)) r θ z +
              cylPartialZ (cylPartialZ (cylAxialComp u)) r θ z +
              r⁻¹ ^ 2 * cylPartialTheta (cylPartialTheta (cylAxialComp u)) r θ z +
              r⁻¹ * cylPartialR (cylAxialComp u) r θ z -
              cylAdvection u (cylAxialComp u) r θ z +
              cylAdvection b (cylAxialComp b) r θ z := by linarith
          rw [hdp]; ring,
      boxIntP_add hR ((hz1.add hz2).add (hz3.add hz4)) (hz5.add hz6),
      boxIntP_add hR (hz1.add hz2) (hz3.add hz4), boxIntP_add hR hz1 hz2,
      boxIntP_add hR hz3 hz4, boxIntP_add hR hz5 hz6,
      boxIntP_ibp_r hR hdr_uz hΨz_m hdr_Ψz_m hΨz_sq hdr_Ψz_sq
        (fun hH ↦ by simpa using B.ibp_deriv 1 0 hH),
      boxIntP_ibp_z hR hdz_uz hΨz_m hdz_Ψz_m hΨz_sq hdz_Ψz_sq
        (fun hH ↦ by simpa using B.ibp_deriv 1 1 hH),
      boxIntP_theta_laplacian_axial_eq_zero hR hu hΨz_m hΨz_sq, boxIntP_neg_left]
    dsimp only [Z1, Z2, Z3, Z4, Z5]; ring
  have bz1 : |Z1| ≤ Real.sqrt 2 * K_inf * R ^ ((1 : ℝ) / 2) * Real.sqrt Eu := by
    dsimp only [Z1]; rw [abs_neg]
    exact abs_boxIntP_axisDeriv_bound hR hK_inf_pos.le hu hdr_uz.continuous
      (fun h ↦ abs_cylPartialR_cylAxialComp_le hu h) hdr_Ψz_m hdr_Ψz_sq hdr_Ψz_inf
  have bz2 : |Z2| ≤ Real.sqrt 2 * K_inf * R ^ ((1 : ℝ) / 2) * Real.sqrt Eu := by
    dsimp only [Z2]; rw [abs_neg]
    exact abs_boxIntP_axisDeriv_bound hR hK_inf_pos.le hu hdz_uz.continuous
      (fun h ↦ abs_cylPartialZ_cylAxialComp_le hu h) hdz_Ψz_m hdz_Ψz_sq hdz_Ψz_inf
  have bz3 : |Z3| ≤ Real.sqrt 2 * K_inf * R ^ ((1 : ℝ) / 2) * Real.sqrt Eu := by
    simpa using abs_boxIntP_grad_bound hR hK_inf_pos.le hu (continuous_invR.mul hdr_uz.continuous)
      zero_le_one (fun r hr θ _ z _ ↦
        abs_invR_mul_grad_le hR (fun h ↦ abs_cylPartialR_cylAxialComp_le hu h) hr θ z)
      hΨz_m hΨz_sq hΨz_inf
  have hadv3 {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
      (hw : ContDiff ℝ ∞ w) {Mw : ℝ} (hMw_pos : 0 < Mw) (hMw : ∀ x, ‖w x‖ ≤ Mw)
      {r : ℝ} (hr : 1 ≤ r) (θ z : ℝ) :
      |cylAdvectionReg w (cylAxialComp w) r θ z| ≤
        3 * Mw * Real.sqrt (gradNormSq3 w (cylPoint r θ z)) := by
    have hr_pos' : 0 < r := by linarith
    rw [cylAdvectionReg_eq_of_one_le w _ hr, cylAdvection_def,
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
    linarith [mul_le_mul (abs_cylRadialComp_le hMw r θ z)
        (abs_cylPartialR_cylAxialComp_le hw hr_pos' θ z) (abs_nonneg _) hMw_pos.le,
      mul_le_mul (abs_cylSwirlComp_le hMw r θ z)
        (abs_inv_mul_cylPartialTheta_cylAxialComp_le hw hr_pos' θ z) (abs_nonneg _) hMw_pos.le,
      mul_le_mul (abs_cylAxialComp_le hMw r θ z)
        (abs_cylPartialZ_cylAxialComp_le hw hr_pos' θ z) (abs_nonneg _) hMw_pos.le]
  have bz4 : |Z4| ≤ 3 * Mu * Real.sqrt 2 * K_inf * R ^ ((1 : ℝ) / 2) * Real.sqrt Eu := by
    dsimp only [Z4]; rw [abs_neg]
    exact abs_boxIntP_grad_bound hR hK_inf_pos.le hu (continuous_cylAdvectionReg hu huz_cd)
      (by positivity) (fun r hr θ _ z _ ↦ hadv3 hu hMu_pos hu_le (by linarith [hr.1]) θ z)
      hΨz_m hΨz_sq hΨz_inf
  have bz5 : |Z5| ≤ 3 * Mb * Real.sqrt 2 * K_inf * R ^ ((1 : ℝ) / 2) * Real.sqrt Eb :=
    abs_boxIntP_grad_bound hR hK_inf_pos.le hb (continuous_cylAdvectionReg hb hbz_cd)
      (by positivity) (fun r hr θ _ z _ ↦ hadv3 hb hMb_pos hb_le (by linarith [hr.1]) θ z)
      hΨz_m hΨz_sq hΨz_inf
  set E_tot : ℝ := Real.sqrt (annulusDirichletEnergy u b R)
  rw [hJ32_eq]
  linarith [abs_sum5_le Z1 Z2 Z3 Z4 Z5,
    mul_sqrt_le_etot (by positivity) bz1 hsqrt_Eu, mul_sqrt_le_etot (by positivity) bz2 hsqrt_Eu,
    mul_sqrt_le_etot (by positivity) bz3 hsqrt_Eu, mul_sqrt_le_etot (by positivity) bz4 hsqrt_Eu,
    mul_sqrt_le_etot (by positivity) bz5 hsqrt_Eb,
    show Real.sqrt 2 * K_inf * R ^ ((1 : ℝ) / 2) * E_tot +
        Real.sqrt 2 * K_inf * R ^ ((1 : ℝ) / 2) * E_tot +
        Real.sqrt 2 * K_inf * R ^ ((1 : ℝ) / 2) * E_tot +
        3 * Mu * Real.sqrt 2 * K_inf * R ^ ((1 : ℝ) / 2) * E_tot +
        3 * Mb * Real.sqrt 2 * K_inf * R ^ ((1 : ℝ) / 2) * E_tot =
        ((3 + 3 * Mu + 3 * Mb) * Real.sqrt 2 * K_inf) * R ^ ((1 : ℝ) / 2) * E_tot by ring]

/-- **Pressure flux estimate `\eqref{eq: I3_estimate_case2}` in Case (ii)**:
for any smooth bounded `z`-periodic solution `(u, b, p)` to `\eqref{eq: MHD_Hall-MHD}` on
`ℝ² × 𝕋` with `(u^r, b^r)` axisymmetric, and any `pR : ℝ`, there exists a constant `C > 0`
independent of `R` such that for all `R ≥ 2`,
`|I₃(R)| ≤ C R^{1/2} ‖(∇u, ∇b)‖_{L^2(O_R)}`. -/
theorem pressure_flux_I3_case2_le {δ : ℝ}
    {u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsStationaryHallMHDSolution δ u b p)
    (haxi_u : IsAxisymmetricCylComp (cylRadialComp u))
    (haxi_b : IsAxisymmetricCylComp (cylRadialComp b))
    (pR : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ R : ℝ, 2 ≤ R →
        |energyFluxI3 u p pR R| ≤
          C * R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R) := by
  obtain ⟨hu, hb, hp, hu_bdd, hb_bdd, hper_u, _, hmom, _, hdiv⟩ := hsol
  obtain ⟨Mu, hMu_pos, hMu⟩ := hu_bdd.exists_pos_norm_le
  obtain ⟨Mb, hMb_pos, hMb⟩ := hb_bdd.exists_pos_norm_le
  have hu_le : ∀ x, ‖u x‖ ≤ Mu := fun x ↦ hMu (u x) ⟨x, rfl⟩
  have hb_le : ∀ x, ‖b x‖ ≤ Mb := fun x ↦ hMb (b x) ⟨x, rfl⟩
  set CB : ℝ := bogovskiiFullConst; have hCB_pos : 0 < CB := bogovskiiFullConst_pos
  set K_inf : ℝ := Real.sqrt (2 * Real.pi) * CB * Mu; have hK_inf_pos : 0 < K_inf := by positivity
  set C : ℝ :=
    (7 + 5 * Mu + 5 * Mb) * Real.sqrt 2 * K_inf + 24 * K_inf +
      2 * (Mu ^ 2 + Mb ^ 2) * Real.sqrt (2 * Real.pi) * CB
  refine ⟨C, by dsimp [C]; positivity, fun R hR ↦ ?_⟩
  let f : ℝ → ℝ → ℝ := fun r z ↦ r * cylRadialComp u r 0 z
  have hf_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ f q.1 q.2) :=
    contDiff_fst.mul (contDiff_cylRadialComp2D hu)
  have hf_mean : ∀ r ∈ Icc (R - 1) R, ∫ z in (0 : ℝ)..1, f r z = 0 := fun r hr ↦ by
    dsimp only [f]
    rw [intervalIntegral.integral_const_mul,
      zero_z_mean_cylRadialComp hu hper_u (fun x ↦ (hdiv x).1) (Or.inr haxi_u)
        (by linarith [hr.1]) 0, mul_zero]
  obtain ⟨B⟩ := exists_bogovskii_rect2D_pair hf_cd hf_mean
  obtain ⟨hl_Ψr, hl_Ψz, _⟩ := B.l2_all
  have hp_cd : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ p (cylPoint q.1.1 q.1.2 q.2)) :=
    hp.comp (contDiff_cylPointP (contDiff_fst.comp contDiff_fst)
      (contDiff_snd.comp contDiff_fst) contDiff_snd)
  obtain ⟨hpr_p, _, hpz_p⟩ := contDiff_cylPartials (g := fun r θ z ↦ p (cylPoint r θ z)) hp_cd
  have hI3_ibp : energyFluxI3 u p pR R =
      boxIntP R (fun r θ z ↦ deriv (fun ρ ↦ p (cylPoint ρ θ z)) r * B.Ψr r z) +
      boxIntP R (fun r θ z ↦ deriv (fun ζ ↦ p (cylPoint r θ ζ)) z * B.Ψz r z) := by
    rw [energyFluxI3_eq_polar hu hp pR hR,
      boxIntP_congr R (g := fun r θ z ↦ (p (cylPoint r θ z) - pR) * f r z)
        fun r hr θ _ z _ ↦ by dsimp only [f]; rw [haxi_u r (by linarith [hr.1]) 0 θ z],
      swap_r_theta_boxIntP hR (integrableOn_box3D_of_continuous (R := R)
        (h := fun r θ z ↦ (p (cylPoint r θ z) - pR) * f r z)
        ((hp_cd.continuous.sub continuous_const).mul
          (hf_cd.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))),
      ← intervalIntegral.integral_neg]
    have hslice (θ : ℝ) :
        -(∫ r in (R - 1)..R, ∫ z in (0 : ℝ)..1, (p (cylPoint r θ z) - pR) * f r z) =
        ∫ r in (R - 1)..R, ∫ z in (0 : ℝ)..1,
          (deriv (fun ρ ↦ p (cylPoint ρ θ z)) r * B.Ψr r z +
            deriv (fun ζ ↦ p (cylPoint r θ ζ)) z * B.Ψz r z) := by
      have hGp : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ p (cylPoint q.1 θ q.2) - pR) :=
        ((hp_cd.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)).sub
          contDiff_const).of_le (by simp)
      have hstep := B.ibp_div (G := fun r z ↦ p (cylPoint r θ z) - pR) hGp
      have hd1 (r z : ℝ) : deriv (fun ρ ↦ p (cylPoint ρ θ z) - pR) r =
          deriv (fun ρ ↦ p (cylPoint ρ θ z)) r := deriv_sub_const pR
      have hd2 (r z : ℝ) : deriv (fun ζ ↦ p (cylPoint r θ ζ) - pR) z =
          deriv (fun ζ ↦ p (cylPoint r θ ζ)) z := deriv_sub_const pR
      simp_rw [hd1, hd2] at hstep
      simp only [rectIntP_def] at hstep
      linarith
    simp_rw [hslice]
    have hintJ1 := integrableOn_cont_mul_2d_box3D R hpr_p.continuous hl_Ψr.1 hl_Ψr.2.1
    have hintJ2 := integrableOn_cont_mul_2d_box3D R hpz_p.continuous hl_Ψz.1 hl_Ψz.2.1
    rw [← boxIntP_add hR hintJ1 hintJ2, swap_r_theta_boxIntP hR (hintJ1.add hintJ2)]
  rw [hI3_ibp]
  linarith [abs_add_le
      (boxIntP R (fun r θ z ↦ deriv (fun ρ ↦ p (cylPoint ρ θ z)) r * B.Ψr r z))
      (boxIntP R (fun r θ z ↦ deriv (fun ζ ↦ p (cylPoint r θ ζ)) z * B.Ψz r z)),
    abs_J31_case2_le hu hb hp hper_u (fun x ↦ (hdiv x).1) hmom haxi_u haxi_b
      hMu_pos hMb_pos hu_le hb_le hR B,
    abs_J32_case2_le hu hb hp hper_u (fun x ↦ (hdiv x).1) hmom haxi_u
      hMu_pos hMb_pos hu_le hb_le hR B,
    show ((4 + 2 * Mu + 2 * Mb) * Real.sqrt 2 * K_inf + 24 * K_inf +
          2 * (Mu ^ 2 + Mb ^ 2) * Real.sqrt (2 * Real.pi) * CB) *
          R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R) +
        ((3 + 3 * Mu + 3 * Mb) * Real.sqrt 2 * K_inf) *
          R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R) =
        C * R ^ ((1 : ℝ) / 2) * Real.sqrt (annulusDirichletEnergy u b R) by
      dsimp only [C, K_inf, CB]; ring]

end TermEstimatesAndMainTheorem

end Papers.arxiv_2212_05809
