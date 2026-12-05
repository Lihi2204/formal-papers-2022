module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nataliya A. Balabanova, "A Hamiltonian approach for point vortices on non-orientable surfaces II:
the Klein bottle", arXiv:2202.06175v1, https://arxiv.org/abs/2202.06175.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Papers.arxiv_2202_06175.TwoVortexDynamics

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Closed Periodic Orbits in Regions I and II (Section 5, Theorem 5.3)

Formalization of closed periodic trajectories around every Region I ($\xi = 0$) and Region II
($\xi = \pm\pi$) collision singularity for Section 5 of `main.tex`
(`arXiv:2202.06175v1`, Theorem 5.3, lines 1027–1037):

- `twoVortex_regionI_periodic_orbit`: near every Region I collision singularity
  $y_0 = (k\pi\Gamma_2 + C) / (\Gamma_1 + \Gamma_2)$ on $\xi = 0$ (assuming $\Gamma_1, \Gamma_2
  \neq 0$ and $\Gamma_1 + \Gamma_2 \neq 0$), compact trapping in a logarithmic sublevel annulus
  plus polar de-rotation yields a global non-constant periodic `TwoVortexODESolution` with period
  $T > 0$ and conserved momentum $\Gamma_1 y_1 + \Gamma_2 y_2 = C$.
- `twoVortex_regionII_periodic_orbit`: corresponding periodic trajectories near every Region II
  opposite-copy singularity $y_0 = (k\pi\Gamma_2 - C) / (\Gamma_2 - \Gamma_1)$ on $\xi = \pm\pi$
  (assuming $\Gamma_1, \Gamma_2 \neq 0$ and $\Gamma_2 - \Gamma_1 \neq 0$).

## Main declarations

- `twoVortex_regionI_periodic_orbit`, `twoVortex_regionII_periodic_orbit`

## Source correspondence

- `main.tex` (`arXiv:2202.06175v1`), Section 5, Theorem 5.3
  (lines 1027–1037).

## Source discrepancies

None beyond those documented in `TwoVortexClassification.lean` and `README.md`.
-/

public section

noncomputable section

open Complex Filter Real Topology
open scoped ComplexConjugate Real UpperHalfPlane

namespace Papers.arxiv_2202_06175

/-! ### 1. Sheared Reduced Flow and Hamiltonian Gradient Identities -/

private def shearedReducedField (Γ₁ Γ₂ C ξ₀ α : ℝ) (hα : α ≠ 0) (y₀ : ℝ) (ζ : ℂ) : ℂ :=
  (shearEquiv α hα).symm
    (reducedField Γ₁ Γ₂ C (((ξ₀ : ℂ) + Complex.I * y₀) + shearEquiv α hα ζ))

private lemma contDiffOn_shearedReducedField {Γ₁ Γ₂ C ξ₀ α : ℝ} (hΓ₂ : Γ₂ ≠ 0) (hα : α ≠ 0)
    (y₀ : ℝ) {U : Set ℂ} (_hU : IsOpen U)
    (hdom : ∀ ζ ∈ U,
      ((ξ₀ : ℂ) + Complex.I * y₀) + shearEquiv α hα ζ ∈ reducedPhaseDomain Γ₁ Γ₂ C) :
    ContDiffOn ℝ 1 (shearedReducedField Γ₁ Γ₂ C ξ₀ α hα y₀) U := by
  let Φ := shearEquiv α hα
  let w₀ : ℂ := (ξ₀ : ℂ) + Complex.I * y₀
  have hmap : ContDiffOn ℝ 1 (fun ζ : ℂ ↦ w₀ + Φ ζ) U :=
    contDiffOn_const.add ((Φ : ℂ →L[ℝ] ℂ).contDiff.contDiffOn)
  exact (Φ.symm : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn
    ((contDiffOn_reducedField Γ₁ Γ₂ C hΓ₂).comp hmap fun ζ hζ ↦ hdom ζ hζ)

private lemma hasDerivAt_log_norm_dir {ζ e : ℂ} (hζ : ζ ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.log ‖ζ + t • e‖)
      ((ζ.re * e.re + ζ.im * e.im) / ‖ζ‖ ^ 2) 0 := by
  let q : ℝ → ℝ := fun t ↦ (ζ.re + t * e.re) ^ 2 + (ζ.im + t * e.im) ^ 2
  have hq0_pos : 0 < q 0 := by
    have hq_eq : q 0 = Complex.normSq ζ := by simp [q, Complex.normSq_apply, sq]
    rw [hq_eq]
    exact Complex.normSq_pos.mpr hζ
  have hre : HasDerivAt (fun t : ℝ ↦ ζ.re + t * e.re) e.re 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const e.re).const_add ζ.re)
  have him : HasDerivAt (fun t : ℝ ↦ ζ.im + t * e.im) e.im 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const e.im).const_add ζ.im)
  have hq : HasDerivAt q (2 * ζ.re * e.re + 2 * ζ.im * e.im) 0 := by
    have hd := (hre.pow 2).add (him.pow 2)
    refine hd.congr_deriv ?_
    simp
  have hlog : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log (q t))
      ((ζ.re * e.re + ζ.im * e.im) / ‖ζ‖ ^ 2) 0 := by
    have hd := (hq.log hq0_pos.ne').const_mul (1 / 2 : ℝ)
    refine hd.congr_deriv ?_
    have hq_norm : q 0 = ‖ζ‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [q, sq]
    rw [hq_norm]
    have hnorm0 : ‖ζ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hζ)
    field_simp [hnorm0]
  have hfun : (fun t : ℝ ↦ Real.log ‖ζ + t • e‖) = fun t ↦ (1 / 2 : ℝ) * Real.log (q t) := by
    ext t
    have hqt : q t = ‖ζ + t • e‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [q, Complex.real_smul, sq]
    rw [hqt, Real.log_pow]
    ring
  rwa [hfun]

private lemma analyticAt_log_norm_c {ζ : ℂ} (hζ : ζ ≠ 0) :
    AnalyticAt ℝ (fun u : ℂ ↦ Real.log ‖u‖) ζ := by
  let n₂ : ℂ → ℝ := fun u ↦ (Complex.reCLM u) ^ 2 + (Complex.imCLM u) ^ 2
  have hn₂ : AnalyticAt ℝ n₂ ζ :=
    ((Complex.reCLM.analyticAt ζ).pow 2).add ((Complex.imCLM.analyticAt ζ).pow 2)
  have hn₂_pos : 0 < n₂ ζ := by
    have heq : n₂ ζ = Complex.normSq ζ := by simp [n₂, Complex.normSq_apply, sq]
    rw [heq]; exact Complex.normSq_pos.mpr hζ
  have hfn : (fun u : ℂ ↦ (1 / 2 : ℝ) * Real.log (n₂ u)) = fun u ↦ Real.log ‖u‖ := by
    ext u
    have heq : n₂ u = ‖u‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [n₂, sq]
    rw [heq, Real.log_pow]; ring
  rw [← hfn]
  exact analyticAt_const.mul ((analyticAt_log hn₂_pos).comp hn₂)

private lemma sheared_decomp_deriv_identities {Γ₁ Γ₂ : ℝ} (hΓ₁ : Γ₁ ≠ 0) (hΓ₂ : Γ₂ ≠ 0)
    (C ξ₀ s α y₀ : ℝ) (hα : α ≠ 0) (hs : s = 1 ∨ s = -1)
    {r₀ : ℝ} {R : ℂ → ℝ} (hR_an : AnalyticOnNhd ℝ R (Metric.ball 0 r₀))
    (hdecomp : ∀ ζ ∈ Metric.ball (0 : ℂ) r₀ \ {0},
      ((ξ₀ : ℂ) + Complex.I * y₀) + shearEquiv α hα ζ ∈ reducedPhaseDomain Γ₁ Γ₂ C ∧
      s * kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C (ξ₀ + (shearEquiv α hα ζ).re)
          (y₀ + (shearEquiv α hα ζ).im) =
        -(Γ₁ * Γ₂ / (2 * π)) * Real.log ‖ζ‖ + R ζ)
    {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) r₀ \ {0}) :
    let v := shearedReducedField Γ₁ Γ₂ C ξ₀ α hα y₀ ζ
    let κ := α / (s * Γ₁)
    let c_ang := -(Γ₁ * Γ₂ / (2 * π)) * κ
    v.re = c_ang * (ζ.im / ‖ζ‖ ^ 2) + κ * fderiv ℝ R ζ Complex.I ∧
    v.im = -c_ang * (ζ.re / ‖ζ‖ ^ 2) - κ * fderiv ℝ R ζ 1 ∧
    ζ.re * v.im - ζ.im * v.re = -c_ang - κ * fderiv ℝ R ζ ζ ∧
    fderiv ℝ (fun u : ℂ ↦ -(Γ₁ * Γ₂ / (2 * π)) * Real.log ‖u‖ + R u) ζ v = 0 := by
  intro v κ c_ang
  have hball : ζ ∈ Metric.ball (0 : ℂ) r₀ := hζ.1
  have hζ0 : ζ ≠ 0 := by simpa [Set.mem_sdiff] using hζ.2
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hκ0 : κ ≠ 0 := div_ne_zero hα (mul_ne_zero hs0 hΓ₁)
  let ξζ : ℝ := ξ₀ + (shearEquiv α hα ζ).re
  let yζ : ℝ := y₀ + (shearEquiv α hα ζ).im
  have hw_eq :
      ((ξ₀ : ℂ) + Complex.I * y₀) + shearEquiv α hα ζ = (ξζ : ℂ) + Complex.I * (yζ : ℂ) := by
    apply Complex.ext <;> simp [ξζ, yζ]
  have hz2_eq : reducedZ₂ Γ₁ Γ₂ C (((ξ₀ : ℂ) + Complex.I * y₀) + shearEquiv α hα ζ) =
      Complex.I * (((C : ℂ) - (Γ₁ : ℂ) * (yζ : ℂ)) / (Γ₂ : ℂ)) := by
    rw [reducedZ₂_def]; apply Complex.ext <;> simp [yζ]
  have hnc : NonCollidingKleinComplex
      ![(ξζ : ℂ) + Complex.I * (yζ : ℂ), Complex.I * ((C - Γ₁ * yζ) / Γ₂)] := by
    have hdom := reducedPhaseDomain_iff.mp (hdecomp ζ hζ).1
    have harr : ![((ξ₀ : ℂ) + Complex.I * y₀) + shearEquiv α hα ζ,
          reducedZ₂ Γ₁ Γ₂ C (((ξ₀ : ℂ) + Complex.I * y₀) + shearEquiv α hα ζ)] =
        ![(ξζ : ℂ) + Complex.I * (yζ : ℂ), Complex.I * ((C - Γ₁ * yζ) / Γ₂)] := by
      ext i; fin_cases i
      · exact hw_eq
      · rw [hz2_eq]; push_cast; rfl
    rwa [← harr]
  have hR_fd : HasFDerivAt R (fderiv ℝ R ζ) ζ := (hR_an ζ hball).differentiableAt.hasFDerivAt
  have hopen : IsOpen (Metric.ball (0 : ℂ) r₀ \ {0}) :=
    Metric.isOpen_ball.sdiff isClosed_singleton
  have hev : ∀ᶠ u in 𝓝 ζ, u ∈ Metric.ball (0 : ℂ) r₀ \ {0} := hopen.mem_nhds hζ
  have hLHS_xi : HasDerivAt (fun t : ℝ ↦
      s * kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C
        (ξ₀ + (shearEquiv α hα (ζ + t • (1 : ℂ))).re)
        (y₀ + (shearEquiv α hα (ζ + t • (1 : ℂ))).im))
      (s * (-Γ₁ * twoVortexVelY₁ Γ₂ ((ξζ : ℂ) + Complex.I * yζ)
        (Complex.I * ((C - Γ₁ * yζ) / Γ₂)))) 0 := by
    have hd := (hasDerivAt_kleinTwoVortexReducedHamiltonian_xi Γ₁ hΓ₂ C ξζ yζ hnc).const_mul s
    have hshift : HasDerivAt (fun t : ℝ ↦ ξζ + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add ξζ
    have hd' : HasDerivAt (fun x : ℝ ↦ s * kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C x yζ)
        (s * (-Γ₁ * twoVortexVelY₁ Γ₂ ((ξζ : ℂ) + Complex.I * yζ)
          (Complex.I * ((C - Γ₁ * yζ) / Γ₂)))) (ξζ + 0) := by
      simpa [add_zero] using hd
    have hcomp := hd'.comp 0 hshift
    rw [mul_one] at hcomp
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    have hre : ξ₀ + (shearEquiv α hα (ζ + t • (1 : ℂ))).re = ξζ + t := by
      simp [ξζ, Complex.real_smul]; ring
    have him : y₀ + (shearEquiv α hα (ζ + t • (1 : ℂ))).im = yζ := by
      simp [yζ, Complex.real_smul]
    dsimp only [Function.comp_apply]
    rw [hre, him]
  have hRHS_xi : HasDerivAt (fun t : ℝ ↦
      -(Γ₁ * Γ₂ / (2 * π)) * Real.log ‖ζ + t • (1 : ℂ)‖ + R (ζ + t • (1 : ℂ)))
      (-(Γ₁ * Γ₂ / (2 * π)) * (ζ.re / ‖ζ‖ ^ 2) + fderiv ℝ R ζ 1) 0 := by
    have h1 := (hasDerivAt_log_norm_dir (e := (1 : ℂ)) hζ0).const_mul (-(Γ₁ * Γ₂ / (2 * π)))
    have hdir : HasDerivAt (fun t : ℝ ↦ ζ + t • (1 : ℂ)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (1 : ℂ)).const_add ζ
    have hfd' : HasFDerivAt R (fderiv ℝ R ζ) (ζ + (0 : ℝ) • (1 : ℂ)) := by simpa using hR_fd
    refine (h1.add (hfd'.comp_hasDerivAt 0 hdir)).congr_deriv ?_
    simp
  have hLHS_y : HasDerivAt (fun t : ℝ ↦
      s * kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C
        (ξ₀ + (shearEquiv α hα (ζ + t • Complex.I)).re)
        (y₀ + (shearEquiv α hα (ζ + t • Complex.I)).im))
      (s * (Γ₁ * (twoVortexVelX₁ Γ₁ Γ₂ ((ξζ : ℂ) + Complex.I * yζ)
          (Complex.I * ((C - Γ₁ * yζ) / Γ₂)) -
        twoVortexVelX₂ Γ₁ Γ₂ ((ξζ : ℂ) + Complex.I * yζ)
          (Complex.I * ((C - Γ₁ * yζ) / Γ₂)))) * (1 / α)) 0 := by
    have hd := (hasDerivAt_kleinTwoVortexReducedHamiltonian_y₁ Γ₁ hΓ₂ C ξζ yζ hnc).const_mul s
    have hshift : HasDerivAt (fun t : ℝ ↦ yζ + t / α) (1 / α) 0 := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id (0 : ℝ)).div_const α).const_add yζ
    have hd' : HasDerivAt (fun y : ℝ ↦ s * kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C ξζ y)
        (s * (Γ₁ * (twoVortexVelX₁ Γ₁ Γ₂ ((ξζ : ℂ) + Complex.I * yζ)
            (Complex.I * ((C - Γ₁ * yζ) / Γ₂)) -
          twoVortexVelX₂ Γ₁ Γ₂ ((ξζ : ℂ) + Complex.I * yζ)
            (Complex.I * ((C - Γ₁ * yζ) / Γ₂))))) (yζ + 0 / α) := by
      simpa [zero_div, add_zero] using hd
    have hcomp := hd'.comp 0 hshift
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    have hre : ξ₀ + (shearEquiv α hα (ζ + t • Complex.I)).re = ξζ := by
      simp [ξζ, Complex.real_smul]
    have him : y₀ + (shearEquiv α hα (ζ + t • Complex.I)).im = yζ + t / α := by
      simp [yζ, Complex.real_smul]; ring
    dsimp only [Function.comp_apply]
    rw [hre, him]
  have hRHS_y : HasDerivAt (fun t : ℝ ↦
      -(Γ₁ * Γ₂ / (2 * π)) * Real.log ‖ζ + t • Complex.I‖ + R (ζ + t • Complex.I))
      (-(Γ₁ * Γ₂ / (2 * π)) * (ζ.im / ‖ζ‖ ^ 2) + fderiv ℝ R ζ Complex.I) 0 := by
    have h1 := (hasDerivAt_log_norm_dir (e := Complex.I) hζ0).const_mul (-(Γ₁ * Γ₂ / (2 * π)))
    have hdir : HasDerivAt (fun t : ℝ ↦ ζ + t • Complex.I) Complex.I 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Complex.I).const_add ζ
    have hfd' : HasFDerivAt R (fderiv ℝ R ζ) (ζ + (0 : ℝ) • Complex.I) := by simpa using hR_fd
    refine (h1.add (hfd'.comp_hasDerivAt 0 hdir)).congr_deriv ?_
    simp
  have htend1 : Tendsto (fun t : ℝ ↦ ζ + t • (1 : ℂ)) (𝓝 0) (𝓝 ζ) := by
    have hc : ContinuousAt (fun t : ℝ ↦ ζ + t • (1 : ℂ)) 0 := by fun_prop
    simpa using hc.tendsto
  have heq_xi : (fun t : ℝ ↦ s * kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C
      (ξ₀ + (shearEquiv α hα (ζ + t • (1 : ℂ))).re)
      (y₀ + (shearEquiv α hα (ζ + t • (1 : ℂ))).im)) =ᶠ[𝓝 0]
      (fun t : ℝ ↦ -(Γ₁ * Γ₂ / (2 * π)) * Real.log ‖ζ + t • (1 : ℂ)‖ +
        R (ζ + t • (1 : ℂ))) := by
    filter_upwards [htend1.eventually hev] with t ht
    exact (hdecomp _ ht).2
  have htendI : Tendsto (fun t : ℝ ↦ ζ + t • Complex.I) (𝓝 0) (𝓝 ζ) := by
    have hc : ContinuousAt (fun t : ℝ ↦ ζ + t • Complex.I) 0 := by fun_prop
    simpa using hc.tendsto
  have heq_y : (fun t : ℝ ↦ s * kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C
      (ξ₀ + (shearEquiv α hα (ζ + t • Complex.I)).re)
      (y₀ + (shearEquiv α hα (ζ + t • Complex.I)).im)) =ᶠ[𝓝 0]
      (fun t : ℝ ↦ -(Γ₁ * Γ₂ / (2 * π)) * Real.log ‖ζ + t • Complex.I‖ +
        R (ζ + t • Complex.I)) := by
    filter_upwards [htendI.eventually hev] with t ht
    exact (hdecomp _ ht).2
  have huniq_xi := (hLHS_xi.congr_of_eventuallyEq heq_xi.symm).unique hRHS_xi
  have huniq_y := (hLHS_y.congr_of_eventuallyEq heq_y.symm).unique hRHS_y
  have hz2_eq_real : reducedZ₂ Γ₁ Γ₂ C (((ξ₀ : ℂ) + Complex.I * y₀) + shearEquiv α hα ζ) =
      Complex.I * ((C - Γ₁ * yζ) / Γ₂) := hz2_eq
  have hv_re : v.re = twoVortexVelX₁ Γ₁ Γ₂ ((ξζ : ℂ) + Complex.I * yζ)
        (Complex.I * ((C - Γ₁ * yζ) / Γ₂)) -
      twoVortexVelX₂ Γ₁ Γ₂ ((ξζ : ℂ) + Complex.I * yζ) (Complex.I * ((C - Γ₁ * yζ) / Γ₂)) := by
    dsimp only [v, shearedReducedField]
    rw [shearEquiv_symm_re, reducedField_re, hz2_eq_real, hw_eq]
  have hv_im : v.im = α * twoVortexVelY₁ Γ₂ ((ξζ : ℂ) + Complex.I * yζ)
      (Complex.I * ((C - Γ₁ * yζ) / Γ₂)) := by
    dsimp only [v, shearedReducedField]
    rw [shearEquiv_symm_im, reducedField_im, hz2_eq_real, hw_eq]
  have hv_re_eq : v.re = c_ang * (ζ.im / ‖ζ‖ ^ 2) + κ * fderiv ℝ R ζ Complex.I := by
    have hmul : (1 / κ) * v.re =
        -(Γ₁ * Γ₂ / (2 * π)) * (ζ.im / ‖ζ‖ ^ 2) + fderiv ℝ R ζ Complex.I := by
      calc (1 / κ) * v.re
          = s * (Γ₁ * v.re) * (1 / α) := by dsimp only [κ]; field_simp [hs0, hΓ₁, hα]
        _ = -(Γ₁ * Γ₂ / (2 * π)) * (ζ.im / ‖ζ‖ ^ 2) + fderiv ℝ R ζ Complex.I := by
            rw [hv_re]; exact huniq_y
    calc v.re = κ * ((1 / κ) * v.re) := by field_simp [hκ0]
      _ = c_ang * (ζ.im / ‖ζ‖ ^ 2) + κ * fderiv ℝ R ζ Complex.I := by
          rw [hmul]; dsimp only [c_ang]; ring
  have hv_im_eq : v.im = -c_ang * (ζ.re / ‖ζ‖ ^ 2) - κ * fderiv ℝ R ζ 1 := by
    have hmul : -(1 / κ) * v.im =
        -(Γ₁ * Γ₂ / (2 * π)) * (ζ.re / ‖ζ‖ ^ 2) + fderiv ℝ R ζ 1 := by
      calc -(1 / κ) * v.im
          = s * (-Γ₁ * (v.im / α)) := by dsimp only [κ]; field_simp [hs0, hΓ₁, hα]
        _ = -(Γ₁ * Γ₂ / (2 * π)) * (ζ.re / ‖ζ‖ ^ 2) + fderiv ℝ R ζ 1 := by
            rw [hv_im, mul_div_cancel_left₀ _ hα]; exact huniq_xi
    calc v.im = -κ * (-(1 / κ) * v.im) := by field_simp [hκ0]
      _ = -c_ang * (ζ.re / ‖ζ‖ ^ 2) - κ * fderiv ℝ R ζ 1 := by
          rw [hmul]; dsimp only [c_ang]; ring
  have hdecomp_vec :
      ∀ w : ℂ, fderiv ℝ R ζ w = w.re * fderiv ℝ R ζ 1 + w.im * fderiv ℝ R ζ Complex.I :=
    fun w ↦ by
      have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
        apply Complex.ext <;> simp [Complex.real_smul]
      calc fderiv ℝ R ζ w
          = fderiv ℝ R ζ (w.re • (1 : ℂ) + w.im • Complex.I) := by rw [← hw]
        _ = w.re * fderiv ℝ R ζ 1 + w.im * fderiv ℝ R ζ Complex.I := by
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hskew : ζ.re * v.im - ζ.im * v.re = -c_ang - κ * fderiv ℝ R ζ ζ := by
    rw [hv_im_eq, hv_re_eq, hdecomp_vec ζ]
    have hnorm : ζ.re ^ 2 + ζ.im ^ 2 = ‖ζ‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    have hnorm0 : ‖ζ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hζ0)
    field_simp [hnorm0]
    rw [← hnorm]; ring
  refine ⟨hv_re_eq, hv_im_eq, hskew, ?_⟩
  let g : ℂ → ℝ := fun u ↦ -(Γ₁ * Γ₂ / (2 * π)) * Real.log ‖u‖ + R u
  have hg_an : AnalyticAt ℝ g ζ :=
    (analyticAt_const.mul (analyticAt_log_norm_c hζ0)).add (hR_an ζ hball)
  have hg_fd : HasFDerivAt g (fderiv ℝ g ζ) ζ := hg_an.differentiableAt.hasFDerivAt
  have hg1 : fderiv ℝ g ζ 1 = -(Γ₁ * Γ₂ / (2 * π)) * (ζ.re / ‖ζ‖ ^ 2) + fderiv ℝ R ζ 1 := by
    have hdir : HasDerivAt (fun t : ℝ ↦ ζ + t • (1 : ℂ)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (1 : ℂ)).const_add ζ
    have hfd' : HasFDerivAt g (fderiv ℝ g ζ) (ζ + (0 : ℝ) • (1 : ℂ)) := by simpa using hg_fd
    have hcomp : HasDerivAt (g ∘ fun t : ℝ ↦ ζ + t • (1 : ℂ)) (fderiv ℝ g ζ 1) 0 :=
      (hfd'.comp_hasDerivAt 0 hdir).congr_deriv (by simp)
    exact hcomp.unique hRHS_xi
  have hgI : fderiv ℝ g ζ Complex.I =
      -(Γ₁ * Γ₂ / (2 * π)) * (ζ.im / ‖ζ‖ ^ 2) + fderiv ℝ R ζ Complex.I := by
    have hdir : HasDerivAt (fun t : ℝ ↦ ζ + t • Complex.I) Complex.I 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Complex.I).const_add ζ
    have hfd' : HasFDerivAt g (fderiv ℝ g ζ) (ζ + (0 : ℝ) • Complex.I) := by simpa using hg_fd
    have hcomp : HasDerivAt (g ∘ fun t : ℝ ↦ ζ + t • Complex.I) (fderiv ℝ g ζ Complex.I) 0 :=
      (hfd'.comp_hasDerivAt 0 hdir).congr_deriv (by simp)
    exact hcomp.unique hRHS_y
  have hv_dec : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  rw [hv_dec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hg1, hgI, hv_re_eq, hv_im_eq]
  dsimp only [c_ang]; ring

/-! ### 2. Compact Trapping, Polar De-Rotation, and Periodic Orbits -/

private lemma periodic_orbit_of_log_decomp {Γ₁ Γ₂ : ℝ} (hΓ₁ : Γ₁ ≠ 0) (hΓ₂ : Γ₂ ≠ 0)
    (C ξ₀ s α y₀ : ℝ) (hα : α ≠ 0) (hs : s = 1 ∨ s = -1)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {R : ℂ → ℝ} (hR_an : AnalyticOnNhd ℝ R (Metric.ball 0 r₀))
    (hdecomp : ∀ ζ ∈ Metric.ball (0 : ℂ) r₀ \ {0},
      ((ξ₀ : ℂ) + Complex.I * y₀) + shearEquiv α hα ζ ∈ reducedPhaseDomain Γ₁ Γ₂ C ∧
      s * kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C (ξ₀ + (shearEquiv α hα ζ).re)
          (y₀ + (shearEquiv α hα ζ).im) =
        -(Γ₁ * Γ₂ / (2 * π)) * Real.log ‖ζ‖ + R ζ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : TwoVortexODESolution Γ₁ Γ₂ (Set.Ici 0)) (T : ℝ),
      0 < T ∧
      (∀ t ∈ Set.Ici (0 : ℝ), S.xi (t + T) = S.xi t ∧ S.y₁ (t + T) = S.y₁ t ∧
        S.y₂ (t + T) = S.y₂ t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), Γ₁ * S.y₁ t + Γ₂ * S.y₂ t = C) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), |S.xi t - ξ₀| < ε ∧ |S.y₁ t - y₀| < ε) ∧
      (∃ t_half ∈ Set.Ioo (0 : ℝ) T, S.xi t_half < ξ₀ ∧ ξ₀ < S.xi 0) := by
  let K₀ : Set ℂ := Metric.closedBall 0 (min (r₀ / 2) 1)
  have hK₀_pos : 0 < min (r₀ / 2) 1 := lt_min (half_pos hr₀) zero_lt_one
  have hK₀_sub : K₀ ⊆ Metric.ball 0 r₀ := fun ζ hζ ↦ by
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hζ)
      (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀))
  have hK₀_compact : IsCompact K₀ := isCompact_closedBall 0 _
  obtain ⟨M₀_raw, hM₀_raw⟩ :=
    hK₀_compact.exists_bound_of_continuousOn (hR_an.continuousOn.mono hK₀_sub)
  have hDR_an : AnalyticOnNhd ℝ (fderiv ℝ R) (Metric.ball 0 r₀) :=
    hR_an.fderiv_of_isOpen Metric.isOpen_ball
  obtain ⟨M_raw, hM_raw⟩ :=
    hK₀_compact.exists_bound_of_continuousOn (hDR_an.continuousOn.mono hK₀_sub)
  let M₀ : ℝ := max M₀_raw 0
  let M : ℝ := max M_raw 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hR_bd : ∀ ζ ∈ K₀, |R ζ| ≤ M₀ := fun ζ hζ ↦
    le_trans (by simpa [Real.norm_eq_abs] using hM₀_raw ζ hζ) (le_max_left _ _)
  have hDR_bd : ∀ ζ ∈ K₀, ‖fderiv ℝ R ζ‖ ≤ M := fun ζ hζ ↦
    (hM_raw ζ hζ).trans (le_max_left _ _)
  let A : ℝ := |Γ₁ * Γ₂| / (2 * π)
  have hA_pos : 0 < A := div_pos (abs_pos.mpr (mul_ne_zero hΓ₁ hΓ₂)) (by positivity)
  let sgn : ℝ := if 0 < Γ₁ * Γ₂ then 1 else -1
  have hsgn_abs : sgn * (Γ₁ * Γ₂) = |Γ₁ * Γ₂| := by
    dsimp only [sgn]; split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · rw [not_lt] at h; rw [abs_of_nonpos h]; ring
  have hsgn_mul_A : sgn * -(Γ₁ * Γ₂ / (2 * π)) = -A := by
    dsimp only [A]
    calc sgn * -(Γ₁ * Γ₂ / (2 * π)) = -(sgn * (Γ₁ * Γ₂)) / (2 * π) := by ring
      _ = -|Γ₁ * Γ₂| / (2 * π) := by rw [hsgn_abs]
      _ = -(|Γ₁ * Γ₂| / (2 * π)) := by ring
  let κ : ℝ := α / (s * Γ₁)
  let c_ang : ℝ := -(Γ₁ * Γ₂ / (2 * π)) * κ
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hκ0 : κ ≠ 0 := div_ne_zero hα (mul_ne_zero hs0 hΓ₁)
  have hc_ang0 : c_ang ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hΓ₁ hΓ₂) (by positivity))) hκ0
  have hc_ang_abs : |c_ang| = A * |κ| := by
    dsimp only [c_ang, A]
    rw [abs_mul, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  let r₁ : ℝ := min (min (r₀ / 2) 1) (A / (2 * (M + 1)))
  have hr₁_pos : 0 < r₁ := lt_min hK₀_pos (div_pos hA_pos (by positivity))
  have hr₁_le_K₀ : r₁ ≤ min (r₀ / 2) 1 := min_le_left _ _
  let r_out : ℝ := min (r₁ / 2) (min (ε / 2) (ε * |α| / 2))
  have hr_out_pos : 0 < r_out :=
    lt_min (half_pos hr₁_pos) (lt_min (half_pos hε) (div_pos (mul_pos hε (abs_pos.mpr hα)) two_pos))
  have hr_out_lt_r₁ : r_out < r₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos)
  have hr_out_lt_eps : r_out < ε :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hε)
  have hr_out_lt_eps_alpha : r_out < ε * |α| :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
      (half_lt_self (mul_pos hε (abs_pos.mpr hα)))
  let r_init : ℝ := min (r_out / 2) (r_out * Real.exp (-(2 * M₀ + 1) / A))
  have hr_init_pos : 0 < r_init :=
    lt_min (half_pos hr_out_pos) (mul_pos hr_out_pos (Real.exp_pos _))
  have hr_init_lt_out : r_init < r_out := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_out_pos)
  let ζ₀ : ℂ := (r_init : ℂ)
  have hζ₀_norm : ‖ζ₀‖ = r_init := by
    simp [ζ₀, Complex.norm_real, Real.norm_of_nonneg hr_init_pos.le]
  let F : ℂ → ℝ := fun ζ ↦ -A * Real.log ‖ζ‖ + sgn * R ζ
  let r_in : ℝ := min (r_init / 2) (Real.exp (-(|F ζ₀| + M₀ + 1) / A))
  have hr_in_pos : 0 < r_in := lt_min (half_pos hr_init_pos) (Real.exp_pos _)
  have hr_in_lt_init : r_in < r_init := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_init_pos)
  let U : Set ℂ := Metric.ball (0 : ℂ) r₁ \ {0}
  let K : Set ℂ := Metric.closedBall (0 : ℂ) r_out \ Metric.ball (0 : ℂ) r_in
  have hU_open : IsOpen U := Metric.isOpen_ball.sdiff isClosed_singleton
  have hK_compact : IsCompact K := (isCompact_closedBall 0 r_out).diff Metric.isOpen_ball
  have hUK : K ⊆ U := fun ζ ⟨h1, h2⟩ ↦ by
    have hnorm_le : ‖ζ‖ ≤ r_out := by simpa using Metric.mem_closedBall.mp h1
    have hnorm_ge : r_in ≤ ‖ζ‖ := by
      have := mt Metric.mem_ball.mpr h2
      simpa using le_of_not_gt this
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_lt hnorm_le hr_out_lt_r₁
    · intro h0; subst h0; simp at hnorm_ge; linarith
  have hU_sub : U ⊆ Metric.ball 0 r₀ \ {0} := fun ζ ⟨h1, h2⟩ ↦
    ⟨Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp h1)
      (hr₁_le_K₀.trans (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀)).le)), h2⟩
  have hU_K₀ : ∀ ζ ∈ U, ζ ∈ K₀ := fun ζ hζ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hb : ‖ζ‖ < r₁ := by simpa [Metric.mem_ball, dist_zero_right] using hζ.1
    exact hb.le.trans hr₁_le_K₀
  let v := shearedReducedField Γ₁ Γ₂ C ξ₀ α hα y₀
  have hv_cd : ContDiffOn ℝ 1 v U := contDiffOn_shearedReducedField hΓ₂ hα y₀ hU_open
    fun ζ hζ ↦ (hdecomp ζ (hU_sub hζ)).1
  have hζ₀_K : ζ₀ ∈ K := ⟨by simpa [Metric.mem_closedBall, dist_zero_right, hζ₀_norm] using
    hr_init_lt_out.le, by simpa [Metric.mem_ball, dist_zero_right, hζ₀_norm] using hr_in_lt_init.le⟩
  have hζ₀_U : ζ₀ ∈ U := hUK hζ₀_K
  have hF_deriv_sol : ∀ (T : ℝ) (δ : ℝ → ℂ), 0 < T →
      (∀ t ∈ Set.Ico 0 T, δ t ∈ U ∧ HasDerivWithinAt δ (v (δ t)) (Set.Ici 0) t) →
      ∀ t ∈ Set.Ico 0 T, F (δ t) = F (δ 0) := fun T δ hT hδ t ht ↦ by
    have hconst : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt (fun u ↦ F (δ u)) 0 (Set.Ico 0 T) s := by
      intro u hu
      have hfd_raw := (sheared_decomp_deriv_identities hΓ₁ hΓ₂ C ξ₀ s α y₀ hα hs hR_an hdecomp
        (hU_sub (hδ u hu).1)).2.2.2
      have hF_eq : F = fun z : ℂ ↦ sgn * (-(Γ₁ * Γ₂ / (2 * π)) * Real.log ‖z‖ + R z) := by
        ext z
        dsimp only [F]
        calc -A * Real.log ‖z‖ + sgn * R z
            = (sgn * -(Γ₁ * Γ₂ / (2 * π))) * Real.log ‖z‖ + sgn * R z := by rw [hsgn_mul_A]
          _ = sgn * (-(Γ₁ * Γ₂ / (2 * π)) * Real.log ‖z‖ + R z) := by ring
      let g : ℂ → ℝ := fun z ↦ -(Γ₁ * Γ₂ / (2 * π)) * Real.log ‖z‖ + R z
      have hdu0 : δ u ≠ 0 := by simpa using (hδ u hu).1.2
      have hg_an : AnalyticAt ℝ g (δ u) :=
        (analyticAt_const.mul (analyticAt_log_norm_c hdu0)).add
          (hR_an (δ u) (hU_sub (hδ u hu).1).1)
      have hg_fd : HasFDerivAt g (fderiv ℝ g (δ u)) (δ u) := hg_an.differentiableAt.hasFDerivAt
      have hcomp := (hg_fd.const_smul sgn).comp_hasDerivWithinAt u
        ((hδ u hu).2.mono (Set.Ico_subset_Ici_self : Set.Ico (0 : ℝ) T ⊆ Set.Ici 0))
      rw [hF_eq]
      refine hcomp.congr_deriv ?_
      change sgn * fderiv ℝ g (δ u) (v (δ u)) = 0
      rw [show fderiv ℝ g (δ u) (v (δ u)) = 0 from hfd_raw, mul_zero]
    exact IsPreconnected.eq_of_hasDerivWithinAt_zero isPreconnected_Ico hconst ht ⟨le_rfl, hT⟩
  have htrap : ∀ (T : ℝ) (δ : ℝ → ℂ), 0 < T → δ 0 = ζ₀ →
      (∀ t ∈ Set.Ico 0 T, δ t ∈ U ∧ HasDerivWithinAt δ (v (δ t)) (Set.Ici 0) t) →
      ∀ t ∈ Set.Ico 0 T, δ t ∈ K := fun T δ hT hδ0 hδ t ht ↦ by
    have hFeq : F (δ t) = F ζ₀ := (hF_deriv_sol T δ hT hδ t ht).trans (by rw [hδ0])
    have hdt_U := (hδ t ht).1
    have hr_pos : 0 < ‖δ t‖ := norm_pos_iff.mpr (by simpa using hdt_U.2)
    have hR_t : |R (δ t)| ≤ M₀ := hR_bd (δ t) (hU_K₀ (δ t) hdt_U)
    have hR_0 : |R ζ₀| ≤ M₀ := hR_bd ζ₀ (hU_K₀ ζ₀ hζ₀_U)
    have hsgn_abs_val : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
    have hsgn_R_t : |sgn * R (δ t)| ≤ M₀ := by rwa [abs_mul, hsgn_abs_val, one_mul]
    have hsgn_R_0 : |sgn * R ζ₀| ≤ M₀ := by rwa [abs_mul, hsgn_abs_val, one_mul]
    have hlo_log : Real.log r_in ≤ Real.log ‖δ t‖ := by
      have h1 : -A * Real.log ‖δ t‖ ≤ |F ζ₀| + M₀ := by
        have h_eq : -A * Real.log ‖δ t‖ = F ζ₀ - sgn * R (δ t) := by
          dsimp only [F] at hFeq; linarith
        linarith [le_abs_self (F ζ₀), neg_le_abs (sgn * R (δ t))]
      have h2 : -(|F ζ₀| + M₀ + 1) / A < Real.log ‖δ t‖ := by
        have hlt : -A * Real.log ‖δ t‖ < |F ζ₀| + M₀ + 1 := by linarith
        have hdiv := div_lt_div_of_pos_right hlt hA_pos
        rw [show (-A * Real.log ‖δ t‖) / A = -Real.log ‖δ t‖ by field_simp [hA_pos.ne']] at hdiv
        linarith [show -((|F ζ₀| + M₀ + 1) / A) = -(|F ζ₀| + M₀ + 1) / A by ring]
      have hr_in_le : Real.log r_in ≤ -(|F ζ₀| + M₀ + 1) / A := by
        calc Real.log r_in ≤ Real.log (Real.exp (-(|F ζ₀| + M₀ + 1) / A)) :=
              Real.log_le_log hr_in_pos (min_le_right _ _)
          _ = -(|F ζ₀| + M₀ + 1) / A := Real.log_exp _
      linarith
    have hhi_log : Real.log ‖δ t‖ ≤ Real.log r_out := by
      have h1 : -A * Real.log ‖δ t‖ ≥ -A * Real.log r_init - 2 * M₀ := by
        have h_eq : -A * Real.log ‖δ t‖ = -A * Real.log r_init + sgn * R ζ₀ - sgn * R (δ t) := by
          dsimp only [F] at hFeq; rw [hζ₀_norm] at hFeq; linarith
        linarith [neg_abs_le (sgn * R ζ₀), le_abs_self (sgn * R (δ t))]
      have h2 : Real.log ‖δ t‖ < Real.log r_init + (2 * M₀ + 1) / A := by
        have hlt : -A * Real.log r_init - (2 * M₀ + 1) < -A * Real.log ‖δ t‖ := by linarith
        have hdiv := div_lt_div_of_pos_right hlt hA_pos
        rw [show (-A * Real.log ‖δ t‖) / A = -Real.log ‖δ t‖ by field_simp [hA_pos.ne'],
          show (-A * Real.log r_init - (2 * M₀ + 1)) / A =
            -Real.log r_init - (2 * M₀ + 1) / A by field_simp [hA_pos.ne']] at hdiv
        linarith
      have hr_init_le : Real.log r_init ≤ Real.log r_out - (2 * M₀ + 1) / A := by
        calc Real.log r_init ≤ Real.log (r_out * Real.exp (-(2 * M₀ + 1) / A)) :=
              Real.log_le_log hr_init_pos (min_le_right _ _)
          _ = Real.log r_out + -(2 * M₀ + 1) / A := by
              rw [Real.log_mul hr_out_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
          _ = Real.log r_out - (2 * M₀ + 1) / A := by ring
      linarith
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact (Real.log_le_log_iff hr_pos hr_out_pos).mp hhi_log
    · rw [Metric.mem_ball, dist_zero_right, not_lt]
      exact (Real.log_le_log_iff hr_in_pos hr_pos).mp hlo_log
  obtain ⟨γ, hγ0, hγ_sol, -⟩ :=
    ODE.existsUnique_globalForward_of_compactTrapping hU_open hv_cd hζ₀_U hK_compact hUK htrap
  let ω : ℂ → ℝ := fun ζ ↦ (ζ.re * (v ζ).im - ζ.im * (v ζ).re) / ‖ζ‖ ^ 2
  let s_ang : ℝ := if 0 < -c_ang then 1 else -1
  have hs_ang_abs : s_ang * (-c_ang) = |c_ang| := by
    dsimp only [s_ang]; split_ifs with h
    · rw [one_mul, ← abs_neg c_ang, abs_of_pos h]
    · rw [not_lt] at h; rw [← abs_neg c_ang, abs_of_nonpos h]; ring
  have hs_ang_sq : s_ang * s_ang = 1 := by dsimp only [s_ang]; split_ifs <;> norm_num
  let m_ω : ℝ := |c_ang| / (2 * r_out ^ 2)
  have hm_ω_pos : 0 < m_ω := div_pos (abs_pos.mpr hc_ang0) (by positivity)
  have hω_lb : ∀ ζ ∈ K, m_ω ≤ s_ang * ω ζ := fun ζ hζK ↦ by
    have hζU := hUK hζK
    have hskew := (sheared_decomp_deriv_identities hΓ₁ hΓ₂ C ξ₀ s α y₀ hα hs hR_an hdecomp
      (hU_sub hζU)).2.2.1
    have hnorm_le : ‖ζ‖ ≤ r_out := by simpa using Metric.mem_closedBall.mp hζK.1
    have hnorm_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr (by simpa using hζU.2)
    have hDR_ζ : |κ * fderiv ℝ R ζ ζ| ≤ |c_ang| / 2 := by
      have h1 : ‖fderiv ℝ R ζ‖ ≤ M := hDR_bd ζ (hU_K₀ ζ hζU)
      have hζ_norm : ‖ζ‖ < r₁ := by simpa [Metric.mem_ball, dist_zero_right] using hζU.1
      have h2 : |fderiv ℝ R ζ ζ| ≤ M * r₁ := by
        calc |fderiv ℝ R ζ ζ| = ‖fderiv ℝ R ζ ζ‖ := by simp
          _ ≤ ‖fderiv ℝ R ζ‖ * ‖ζ‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ M * r₁ := mul_le_mul h1 hζ_norm.le hnorm_pos.le hM_nn
      have hMr : M * r₁ ≤ A / 2 := by
        calc M * r₁ ≤ M * (A / (2 * (M + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM_nn
          _ = (M / (M + 1)) * (A / 2) := by field_simp
          _ ≤ 1 * (A / 2) := mul_le_mul_of_nonneg_right
              ((div_le_one (by positivity : 0 < M + 1)).mpr (by linarith)) (by positivity)
          _ = A / 2 := one_mul _
      calc |κ * fderiv ℝ R ζ ζ| = |κ| * |fderiv ℝ R ζ ζ| := abs_mul _ _
        _ ≤ |κ| * (M * r₁) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        _ ≤ |κ| * (A / 2) := mul_le_mul_of_nonneg_left hMr (abs_nonneg _)
        _ = |c_ang| / 2 := by rw [hc_ang_abs]; ring
    have hnum_lb : |c_ang| / 2 ≤ s_ang * (ζ.re * (v ζ).im - ζ.im * (v ζ).re) := by
      have heq : s_ang * (ζ.re * (v ζ).im - ζ.im * (v ζ).re) =
          |c_ang| - s_ang * (κ * fderiv ℝ R ζ ζ) := by
        rw [hskew, mul_sub, hs_ang_abs]
      have hs_abs : |s_ang * (κ * fderiv ℝ R ζ ζ)| ≤ |c_ang| / 2 := by
        have ha : |s_ang| = 1 := by dsimp only [s_ang]; split_ifs <;> norm_num
        rwa [abs_mul, ha, one_mul]
      linarith [le_abs_self (s_ang * (κ * fderiv ℝ R ζ ζ))]
    have hdiv_le : |c_ang| / 2 / r_out ^ 2 ≤
        (s_ang * (ζ.re * (v ζ).im - ζ.im * (v ζ).re)) / ‖ζ‖ ^ 2 :=
      (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hnorm_pos)
        (pow_le_pow_left₀ hnorm_pos.le hnorm_le 2)).trans
        (div_le_div_of_nonneg_right hnum_lb (sq_nonneg _))
    calc m_ω = |c_ang| / 2 / r_out ^ 2 := by dsimp only [m_ω]; ring
      _ ≤ s_ang * ω ζ := by simpa [ω, mul_div_assoc] using hdiv_le
  have hω_cont : ContinuousOn (fun t ↦ ω (γ t)) (Set.Ici 0) := by
    have hγ_cont : ContinuousOn γ (Set.Ici 0) := fun t ht ↦
      (hγ_sol t ht).2.2.continuousAt.continuousWithinAt
    have hvγ_cont : ContinuousOn (fun t ↦ v (γ t)) (Set.Ici 0) :=
      hv_cd.continuousOn.comp hγ_cont fun t ht ↦ (hγ_sol t ht).1
    have hnum : ContinuousOn (fun t ↦ (γ t).re * (v (γ t)).im - (γ t).im * (v (γ t)).re)
        (Set.Ici 0) :=
      ((Complex.continuous_re.comp_continuousOn hγ_cont).mul
        (Complex.continuous_im.comp_continuousOn hvγ_cont)).sub
        ((Complex.continuous_im.comp_continuousOn hγ_cont).mul
          (Complex.continuous_re.comp_continuousOn hvγ_cont))
    have hden : ContinuousOn (fun t ↦ ‖γ t‖ ^ 2) (Set.Ici 0) :=
      (continuous_norm.comp_continuousOn hγ_cont).pow 2
    exact hnum.div hden fun t ht ↦ pow_ne_zero 2
      (norm_ne_zero_iff.mpr (by simpa using (hγ_sol t ht).1.2))
  let ω_ext : ℝ → ℝ := fun t ↦ ω (γ (max t 0))
  have hω_ext_cont : Continuous ω_ext :=
    hω_cont.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
  let Θ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, ω_ext s
  have hΘ_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt Θ (ω (γ t)) t := fun t ht ↦ by
    have hd := (hω_ext_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
    have hmax : ω_ext t = ω (γ t) := by dsimp only [ω_ext]; rw [max_eq_left ht]
    rwa [hmax] at hd
  let u : ℝ → ℂ := fun t ↦ (γ t / ((‖γ t‖ : ℝ) : ℂ)) * cexp (-Complex.I * (Θ t : ℂ))
  have hu_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt u 0 t := fun t ht ↦ by
    have hγt_ne : γ t ≠ 0 := by simpa using (hγ_sol t ht).1.2
    have hnorm_pos : 0 < ‖γ t‖ := norm_pos_iff.mpr hγt_ne
    have hnorm_sq_ne : (γ t).re ^ 2 + (γ t).im ^ 2 ≠ 0 := by
      have heq : (γ t).re ^ 2 + (γ t).im ^ 2 = ‖γ t‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
      rw [heq]; exact pow_ne_zero 2 hnorm_pos.ne'
    have hd_γ := (hγ_sol t ht).2.2
    have hd_re : HasDerivAt (fun s ↦ (γ s).re) (v (γ t)).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd_γ
    have hd_im : HasDerivAt (fun s ↦ (γ s).im) (v (γ t)).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd_γ
    have hd_sq : HasDerivAt (fun s ↦ (γ s).re ^ 2 + (γ s).im ^ 2)
        (2 * (γ t).re * (v (γ t)).re + 2 * (γ t).im * (v (γ t)).im) t := by
      have hd := (hd_re.pow 2).add (hd_im.pow 2)
      refine hd.congr_deriv ?_; ring
    have hd_norm : HasDerivAt (fun s ↦ ‖γ s‖)
        (((γ t).re * (v (γ t)).re + (γ t).im * (v (γ t)).im) / ‖γ t‖) t := by
      have hfn : (fun s ↦ ‖γ s‖) = fun s ↦ Real.sqrt ((γ s).re ^ 2 + (γ s).im ^ 2) := by
        ext s; rw [Complex.norm_eq_sqrt_sq_add_sq]
      rw [hfn]
      have hs := hd_sq.sqrt hnorm_sq_ne
      refine hs.congr_deriv ?_
      rw [← Complex.norm_eq_sqrt_sq_add_sq]
      field_simp [hnorm_pos.ne']
    have hd_unit : HasDerivAt (fun s ↦ γ s / ((‖γ s‖ : ℝ) : ℂ))
        (Complex.I * (ω (γ t) : ℂ) * (γ t / ((‖γ t‖ : ℝ) : ℂ))) t := by
      have hd_q := hd_γ.div hd_norm.ofReal_comp (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')
      refine hd_q.congr_deriv ?_
      have hnorm_c0 : ((‖γ t‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
      dsimp only [ω]
      push_cast
      field_simp [hnorm_c0]
      have hsq : ((γ t).re : ℝ) ^ 2 + (γ t).im ^ 2 = ‖γ t‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
      simp only [← Complex.ofReal_pow]
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
        rw [← hsq]; ring
      · simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
        rw [← hsq]; ring
    have hd_exp : HasDerivAt (fun s ↦ cexp (-Complex.I * (Θ s : ℂ)))
        (cexp (-Complex.I * (Θ t : ℂ)) * (-Complex.I * (ω (γ t) : ℂ))) t :=
      ((hΘ_deriv t ht).ofReal_comp.const_mul (-Complex.I)).cexp
    refine (hd_unit.mul hd_exp).congr_deriv ?_
    ring
  have hu_const : ∀ t ∈ Set.Ici (0 : ℝ), u t = 1 := fun t ht ↦ by
    have hu_int := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr ↦ hu_deriv r (by rw [Set.uIcc_of_le ht] at hr; exact hr.1))
      (ContinuousOn.intervalIntegrable continuousOn_const)
    rw [intervalIntegral.integral_zero] at hu_int
    have hu0 : u 0 = 1 := by
      have hΘ0 : Θ 0 = 0 := by simp [Θ]
      simp [u, hΘ0, hγ0, ζ₀, abs_of_pos hr_init_pos, hr_init_pos.ne']
    have hdiff : u t - u 0 = 0 := hu_int.symm
    rw [sub_eq_zero.mp hdiff, hu0]
  have hγ_polar :
      ∀ t ∈ Set.Ici (0 : ℝ), γ t = ((‖γ t‖ : ℝ) : ℂ) * cexp (Complex.I * (Θ t : ℂ)) :=
    fun t ht ↦ by
      have hu1 := hu_const t ht
      have hnorm0 : ((‖γ t‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (norm_ne_zero_iff.mpr (by simpa using (hγ_sol t ht).1.2))
      calc γ t = ((‖γ t‖ : ℝ) : ℂ) * (u t * cexp (Complex.I * (Θ t : ℂ))) := by
            dsimp only [u]
            rw [mul_assoc _ (cexp (-Complex.I * (Θ t : ℂ))), ← Complex.exp_add]
            simp [mul_div_cancel₀ _ hnorm0]
        _ = ((‖γ t‖ : ℝ) : ℂ) * cexp (Complex.I * (Θ t : ℂ)) := by rw [hu1, one_mul]
  have hΘ_lb : ∀ t ∈ Set.Ici (0 : ℝ), m_ω * t ≤ s_ang * Θ t := fun t ht ↦ by
    have hle : ∫ r in (0 : ℝ)..t, m_ω ≤ ∫ r in (0 : ℝ)..t, s_ang * ω_ext r := by
      refine intervalIntegral.integral_mono_on ht
        (ContinuousOn.intervalIntegrable continuousOn_const)
        ((continuous_const.mul hω_ext_cont).intervalIntegrable 0 t) fun r hr ↦ ?_
      have hmax : ω_ext r = ω (γ r) := by dsimp only [ω_ext]; rw [max_eq_left hr.1]
      rw [hmax]
      exact hω_lb (γ r) (hγ_sol r hr.1).2.1
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_const_mul] at hle
    rw [mul_comm] at hle
    exact hle
  let T_hi : ℝ := (2 * π + 1) / m_ω
  have hT_hi_pos : 0 < T_hi := div_pos (by positivity) hm_ω_pos
  have hΘ_cont : Continuous (fun t ↦ s_ang * Θ t) :=
    continuous_const.mul (continuous_iff_continuousAt.mpr fun t ↦
      (hω_ext_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt)
  have hΘ_hi : 2 * π ≤ s_ang * Θ T_hi := by
    have h1 := hΘ_lb T_hi hT_hi_pos.le
    have h2 : m_ω * T_hi = 2 * π + 1 := mul_div_cancel₀ _ hm_ω_pos.ne'
    linarith
  obtain ⟨T, hT_mem, hT_eq⟩ := intermediate_value_Icc hT_hi_pos.le hΘ_cont.continuousOn
    (⟨by rw [show Θ 0 = 0 from intervalIntegral.integral_same, mul_zero]; positivity,
      hΘ_hi⟩ : 2 * π ∈ Set.Icc _ _)
  have hT_pos : 0 < T := lt_of_le_of_ne hT_mem.1 fun h0 ↦ by
    have h0' : s_ang * Θ 0 = 0 := by simp [Θ]
    linarith [h0 ▸ hT_eq, h0', Real.pi_pos]
  obtain ⟨t_half, ht_half_mem, ht_half_eq⟩ := intermediate_value_Icc hT_pos.le hΘ_cont.continuousOn
    (⟨by rw [show Θ 0 = 0 from intervalIntegral.integral_same, mul_zero]; positivity,
      by dsimp only at hT_eq; linarith [hT_eq, Real.pi_pos]⟩ : π ∈ Set.Icc _ _)
  have ht_half_Ioo : t_half ∈ Set.Ioo 0 T := by
    refine ⟨lt_of_le_of_ne ht_half_mem.1 fun h0 ↦ ?_, lt_of_le_of_ne ht_half_mem.2 fun h1 ↦ ?_⟩
    · have h0' : s_ang * Θ 0 = 0 := by simp [Θ]
      linarith [h0 ▸ ht_half_eq, h0', Real.pi_pos]
    · linarith [h1 ▸ ht_half_eq, hT_eq, Real.pi_pos]
  have hΘ_T_eq : Θ T = s_ang * (2 * π) := by
    dsimp only at hT_eq
    calc Θ T = s_ang * (s_ang * Θ T) := by rw [← mul_assoc, hs_ang_sq, one_mul]
      _ = s_ang * (2 * π) := by rw [hT_eq]
  have hΘ_half_eq : Θ t_half = s_ang * π := by
    dsimp only at ht_half_eq
    calc Θ t_half = s_ang * (s_ang * Θ t_half) := by rw [← mul_assoc, hs_ang_sq, one_mul]
      _ = s_ang * π := by rw [ht_half_eq]
  have hγT_real : γ T = ((‖γ T‖ : ℝ) : ℂ) := by
    conv_lhs => rw [hγ_polar T hT_pos.le, hΘ_T_eq]
    have hexp : cexp (Complex.I * ((s_ang * (2 * π) : ℝ) : ℂ)) = 1 := by
      dsimp only [s_ang]; split_ifs
      · rw [one_mul]; push_cast
        rw [show Complex.I * (2 * (π : ℂ)) = 2 * (π : ℂ) * Complex.I by ring,
          Complex.exp_two_pi_mul_I]
      · rw [show Complex.I * (((-1 : ℝ) * (2 * π) : ℝ) : ℂ) = -(2 * (π : ℂ) * Complex.I) by
          push_cast; ring, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
    push_cast at hexp ⊢; rw [hexp, mul_one]
  have hγ_half_real : γ t_half = -((‖γ t_half‖ : ℝ) : ℂ) := by
    conv_lhs => rw [hγ_polar t_half ht_half_Ioo.1.le, hΘ_half_eq]
    have hexp : cexp (Complex.I * ((s_ang * π : ℝ) : ℂ)) = -1 := by
      dsimp only [s_ang]; split_ifs
      · simpa [mul_comm] using Complex.exp_pi_mul_I
      · rw [show Complex.I * (((-1 : ℝ) * π : ℝ) : ℂ) = -((π : ℂ) * Complex.I) by
          push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    push_cast at hexp ⊢; rw [hexp]; ring
  have hF_anti : StrictAntiOn (fun r : ℝ ↦ F (r : ℂ)) (Set.Ioc 0 r₁) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 r₁) ?_ ?_
    · intro r hr
      have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) r₀ := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
        exact lt_of_le_of_lt hr.2 (lt_of_le_of_lt hr₁_le_K₀
          (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀)))
      have hc_log : ContinuousWithinAt (fun x : ℝ ↦ -A * Real.log x) (Set.Ioc 0 r₁) r :=
        (continuousAt_const.mul (Real.continuousAt_log hr.1.ne')).continuousWithinAt
      have hc_R : ContinuousWithinAt (fun x : ℝ ↦ sgn * R (x : ℂ)) (Set.Ioc 0 r₁) r :=
        ((continuousAt_const.mul ((hR_an (r : ℂ) hr_ball).continuousAt.comp
          Complex.continuous_ofReal.continuousAt))).continuousWithinAt
      exact (hc_log.add hc_R).congr (fun x hx ↦ by
        simp [F, Complex.norm_real, Real.norm_of_nonneg hx.1.le])
        (by simp [F, Complex.norm_real, Real.norm_of_nonneg hr.1.le])
    · intro r hr
      rw [interior_Ioc] at hr
      have hr_K₀ : (r : ℂ) ∈ K₀ := by
        rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
        exact hr.2.le.trans hr₁_le_K₀
      have hfd_R := (hR_an (r : ℂ) (hK₀_sub hr_K₀)).differentiableAt.hasFDerivAt
      have h_ofReal : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 r := by
        simpa using (hasDerivAt_id r).ofReal_comp
      have hR_deriv : HasDerivAt (fun x : ℝ ↦ R (x : ℂ)) (fderiv ℝ R (r : ℂ) 1) r :=
        hfd_R.comp_hasDerivAt r h_ofReal
      have hF_deriv : HasDerivAt (fun x : ℝ ↦ F (x : ℂ))
          (-A / r + sgn * fderiv ℝ R (r : ℂ) 1) r := by
        have hd_log := (Real.hasDerivAt_log hr.1.ne').const_mul (-A)
        have h_ev : (fun x : ℝ ↦ F (x : ℂ)) =ᶠ[𝓝 r]
            fun x : ℝ ↦ -A * Real.log x + sgn * R (x : ℂ) := by
          filter_upwards [Ioi_mem_nhds hr.1] with x hx
          simp [F, Complex.norm_real, Real.norm_of_nonneg hx.le]
        refine ((hd_log.add (hR_deriv.const_mul sgn)).congr_of_eventuallyEq h_ev).congr_deriv ?_
        ring
      rw [hF_deriv.deriv]
      have hs_abs : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
      have hbd1 : |sgn * fderiv ℝ R (r : ℂ) 1| ≤ M := by
        rw [abs_mul, hs_abs, one_mul]
        calc |fderiv ℝ R (r : ℂ) 1| = ‖fderiv ℝ R (r : ℂ) 1‖ := by simp
          _ ≤ ‖fderiv ℝ R (r : ℂ)‖ * ‖(1 : ℂ)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ M * 1 := mul_le_mul (hDR_bd (r : ℂ) hr_K₀) (by norm_num) (by norm_num) hM_nn
          _ = M := mul_one M
      have hMr : M < A / r := by
        have hr_le : r ≤ A / (2 * (M + 1)) := hr.2.le.trans (min_le_right _ _)
        have hr_pos : 0 < r := hr.1
        have hdiv : A / (2 * r) ≥ M + 1 := by
          rw [ge_iff_le, le_div_iff₀ (mul_pos two_pos hr_pos)]
          have hmul := (le_div_iff₀ (by positivity : 0 < 2 * (M + 1))).mp hr_le
          linarith
        have hhalf : A / (2 * r) < A / r := by
          rw [div_lt_div_iff₀ (mul_pos two_pos hr_pos) hr_pos]; nlinarith [hA_pos, hr_pos]
        linarith
      have hneg : -A / r = -(A / r) := by ring
      linarith [le_abs_self (sgn * fderiv ℝ R (r : ℂ) 1)]
  have hnorm_T_eq : ‖γ T‖ = r_init := by
    have hFT : F (γ T) = F ζ₀ := (hF_deriv_sol (T + 1) γ (by positivity)
      (fun t ht ↦ ⟨(hγ_sol t ht.1).1, (hγ_sol t ht.1).2.2.hasDerivWithinAt⟩)
      T ⟨hT_pos.le, lt_add_one T⟩).trans (by rw [hγ0])
    have hζ₀_eq : ζ₀ = ((r_init : ℝ) : ℂ) := rfl
    rw [hγT_real, hζ₀_eq] at hFT
    have hγT_ball : ‖γ T‖ < r₁ := by
      simpa [Metric.mem_ball, dist_zero_right] using (hγ_sol T hT_pos.le).1.1
    have hmem_T : ‖γ T‖ ∈ Set.Ioc 0 r₁ :=
      ⟨norm_pos_iff.mpr (by simpa using (hγ_sol T hT_pos.le).1.2), hγT_ball.le⟩
    have hmem_0 : r_init ∈ Set.Ioc 0 r₁ :=
      ⟨hr_init_pos, hr_init_lt_out.le.trans hr_out_lt_r₁.le⟩
    exact hF_anti.injOn hmem_T hmem_0 hFT
  have hγT_eq : γ T = γ 0 := by rw [hγT_real, hnorm_T_eq, hγ0]
  have hγ_per : ∀ t ∈ Set.Ici (0 : ℝ), γ (t + T) = γ t := by
    refine ODE.eqOn_Ici_of_contDiffOn_open hU_open hv_cd (γ₁ := fun t ↦ γ (t + T)) (γ₂ := γ)
      (fun t ht ↦ ?_) (fun t ht ↦ ⟨(hγ_sol t ht).1, (hγ_sol t ht).2.2.hasDerivWithinAt⟩)
      (by simpa using hγT_eq)
    have htT : t + T ∈ Set.Ici (0 : ℝ) := add_nonneg ht hT_pos.le
    have hcomp : HasDerivWithinAt (fun s ↦ γ (s + T)) (v (γ (t + T))) (Set.Ici 0) t := by
      have hd := (hγ_sol (t + T) htT).2.2.scomp t ((hasDerivAt_id' t).add_const T)
      rw [one_smul] at hd
      exact hd.hasDerivWithinAt
    exact ⟨(hγ_sol (t + T) htT).1, hcomp⟩
  let Φ := shearEquiv α hα
  let w₀ : ℂ := (ξ₀ : ℂ) + Complex.I * y₀
  let γ_red : ℝ → ℂ := fun t ↦ w₀ + Φ (γ t)
  have hγ_red : ∀ t ∈ Set.Ici (0 : ℝ),
      γ_red t ∈ reducedPhaseDomain Γ₁ Γ₂ C ∧
        HasDerivAt γ_red (reducedField Γ₁ Γ₂ C (γ_red t)) t :=
    fun t ht ↦ by
      refine ⟨(hdecomp (γ t) (hU_sub (hγ_sol t ht).1)).1, ?_⟩
      have hd := (Φ : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t (hγ_sol t ht).2.2
      refine (hd.const_add w₀).congr_deriv ?_
      change Φ (shearedReducedField Γ₁ Γ₂ C ξ₀ α hα y₀ (γ t)) =
        reducedField Γ₁ Γ₂ C (w₀ + Φ (γ t))
      dsimp only [shearedReducedField]
      exact Φ.apply_symm_apply _
  obtain ⟨S, hS_eq, -⟩ := twoVortexODESolution_of_reduced hΓ₂ hγ_red 0
  refine ⟨S, T, hT_pos, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have htT : t + T ∈ Set.Ici (0 : ℝ) := add_nonneg ht hT_pos.le
    have hp := hγ_per t ht
    have h1 := hS_eq t ht
    have h2 := hS_eq (t + T) htT
    have hxi : S.xi (t + T) = S.xi t := by
      rw [h2.2.2, h1.2.2]; dsimp only [γ_red]; rw [hp]
    have hy1 : S.y₁ (t + T) = S.y₁ t := by
      rw [h2.1, h1.1]; dsimp only [γ_red]; rw [hp]
    have hy2 : S.y₂ (t + T) = S.y₂ t := by
      rw [h2.2.1, h1.2.1]; dsimp only [γ_red]; rw [hp]
    exact ⟨hxi, hy1, hy2⟩
  · intro t ht
    have h1 := hS_eq t ht
    rw [h1.1, h1.2.1]; field_simp [hΓ₂]; ring
  · intro t ht
    have h1 := hS_eq t ht
    have hnorm_le : ‖γ t‖ ≤ r_out := by
      simpa using Metric.mem_closedBall.mp (hγ_sol t ht).2.1.1
    have hre : S.xi t - ξ₀ = (γ t).re := by
      rw [h1.2.2]; dsimp only [γ_red, w₀, Φ]; simp
    have him : S.y₁ t - y₀ = (γ t).im / α := by
      rw [h1.1]; dsimp only [γ_red, w₀, Φ]; simp
    refine ⟨?_, ?_⟩
    · rw [hre]
      exact lt_of_le_of_lt ((Complex.abs_re_le_norm (γ t)).trans hnorm_le) hr_out_lt_eps
    · rw [him, abs_div]
      have hdiv : |(γ t).im| / |α| ≤ r_out / |α| :=
        div_le_div_of_nonneg_right ((Complex.abs_im_le_norm (γ t)).trans hnorm_le) (abs_nonneg _)
      exact lt_of_le_of_lt hdiv ((div_lt_iff₀ (abs_pos.mpr hα)).mpr hr_out_lt_eps_alpha)
  · refine ⟨t_half, ht_half_Ioo, ?_, ?_⟩
    · have h1 := hS_eq t_half ht_half_Ioo.1.le
      have hnorm_half : 0 < ‖γ t_half‖ :=
        norm_pos_iff.mpr (by simpa using (hγ_sol t_half ht_half_Ioo.1.le).1.2)
      have hre_half : S.xi t_half - ξ₀ = -‖γ t_half‖ := by
        rw [h1.2.2]; dsimp only [γ_red, w₀, Φ]; rw [hγ_half_real]; simp
      linarith
    · have h0 := hS_eq 0 le_rfl
      have hre0 : S.xi 0 - ξ₀ = r_init := by
        rw [h0.2.2]; dsimp only [γ_red, w₀, Φ]; rw [hγ0]; simp [ζ₀]
      linarith

/-- Periodic orbits in Region I (Theorem 5.3, lines 1027–1037): near any Region I collision
singularity $y_0 = (k\pi\Gamma_2 + C) / (\Gamma_1 + \Gamma_2)$ on $\xi = 0$ (assuming
$\Gamma_1, \Gamma_2 \neq 0$ and $\Gamma_1 + \Gamma_2 \neq 0$), compact trapping inside every
$\varepsilon$-neighborhood yields a non-constant periodic reduced trajectory `TwoVortexODESolution`
with period $T > 0$ and conserved momentum $\Gamma_1 y_1 + \Gamma_2 y_2 = C$. -/
theorem twoVortex_regionI_periodic_orbit {Γ₁ Γ₂ : ℝ} (hΓ₁ : Γ₁ ≠ 0) (hΓ₂ : Γ₂ ≠ 0)
    (hsum : Γ₁ + Γ₂ ≠ 0) (C : ℝ) (k : ℤ) {ε : ℝ} (hε : 0 < ε) :
    let y₀ : ℝ := ((k : ℝ) * π * Γ₂ + C) / (Γ₁ + Γ₂)
    ∃ (S : TwoVortexODESolution Γ₁ Γ₂ (Set.Ici 0)) (T : ℝ),
      0 < T ∧
      (∀ t ∈ Set.Ici (0 : ℝ), S.xi (t + T) = S.xi t ∧ S.y₁ (t + T) = S.y₁ t ∧
        S.y₂ (t + T) = S.y₂ t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), Γ₁ * S.y₁ t + Γ₂ * S.y₂ t = C) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), |S.xi t| < ε ∧ |S.y₁ t - y₀| < ε) ∧
      (∃ t_half ∈ Set.Ioo (0 : ℝ) T, S.xi t_half < 0 ∧ 0 < S.xi 0) := by
  intro y₀
  let α : ℝ := (Γ₁ + Γ₂) / Γ₂
  have hα : α ≠ 0 := div_ne_zero hsum hΓ₂
  obtain ⟨r₀, hr₀, R, hR_an, _, hdecomp⟩ :=
    reducedHamiltonian_log_singularity_decomp hΓ₂ C k (ξ₀ := 0) (s := 1) (y₀ := y₀) hα
      (Or.inl ⟨rfl, rfl, hsum, rfl, rfl⟩)
  simpa using
    periodic_orbit_of_log_decomp hΓ₁ hΓ₂ C 0 1 α y₀ hα (Or.inl rfl) hr₀ hR_an hdecomp hε

/-- Periodic orbits in Region II (Theorem 5.3, lines 1027–1037): near any Region II opposite-copy
singularity $y_0 = (k\pi\Gamma_2 - C) / (\Gamma_2 - \Gamma_1)$ on $\xi = \pm\pi$ (assuming
$\Gamma_1, \Gamma_2 \neq 0$ and $\Gamma_2 - \Gamma_1 \neq 0$), compact trapping inside every
$\varepsilon$-neighborhood yields a non-constant periodic reduced trajectory `TwoVortexODESolution`
with period $T > 0$ and conserved momentum $\Gamma_1 y_1 + \Gamma_2 y_2 = C$. -/
theorem twoVortex_regionII_periodic_orbit {Γ₁ Γ₂ : ℝ} (hΓ₁ : Γ₁ ≠ 0) (hΓ₂ : Γ₂ ≠ 0)
    (hdiff : Γ₂ - Γ₁ ≠ 0) (C : ℝ) (k : ℤ) {ξ₀ : ℝ} (hξ : ξ₀ = π ∨ ξ₀ = -π)
    {ε : ℝ} (hε : 0 < ε) :
    let y₀ : ℝ := ((k : ℝ) * π * Γ₂ - C) / (Γ₂ - Γ₁)
    ∃ (S : TwoVortexODESolution Γ₁ Γ₂ (Set.Ici 0)) (T : ℝ),
      0 < T ∧
      (∀ t ∈ Set.Ici (0 : ℝ), S.xi (t + T) = S.xi t ∧ S.y₁ (t + T) = S.y₁ t ∧
        S.y₂ (t + T) = S.y₂ t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), Γ₁ * S.y₁ t + Γ₂ * S.y₂ t = C) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), |S.xi t - ξ₀| < ε ∧ |S.y₁ t - y₀| < ε) ∧
      (∃ t_half ∈ Set.Ioo (0 : ℝ) T, S.xi t_half < ξ₀ ∧ ξ₀ < S.xi 0) := by
  intro y₀
  let α : ℝ := (Γ₂ - Γ₁) / Γ₂
  have hα : α ≠ 0 := div_ne_zero hdiff hΓ₂
  obtain ⟨r₀, hr₀, R, hR_an, _, hdecomp⟩ :=
    reducedHamiltonian_log_singularity_decomp hΓ₂ C k (ξ₀ := ξ₀) (s := -1) (y₀ := y₀) hα
      (Or.inr ⟨hξ, rfl, hdiff, rfl, rfl⟩)
  exact periodic_orbit_of_log_decomp hΓ₁ hΓ₂ C ξ₀ (-1) α y₀ hα (Or.inr rfl) hr₀ hR_an hdecomp hε

end Papers.arxiv_2202_06175

end
