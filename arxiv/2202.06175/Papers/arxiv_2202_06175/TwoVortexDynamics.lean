module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nataliya A. Balabanova, "A Hamiltonian approach for point vortices on non-orientable surfaces II:
the Klein bottle", arXiv:2202.06175v1, https://arxiv.org/abs/2202.06175.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import PaperLib.Analysis.ODE.AutonomousFlow
public import Papers.arxiv_2202_06175.TwoVortexClassification

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Two-Vortex ODE Flow, Reduced Phase Space, and Region I/II Singularity Blowup (Section 5)

Formalization of the continuous-time Hamiltonian ODE flow, global conservation laws, reduced
cylindrical ODE lift, and logarithmic singularity structure in Regions I and II for Section 5 of
`main.tex` (`arXiv:2202.06175v1`, Theorem 5.3, lines 971–1044):

- `TwoVortexODESolution`: genuine differentiable two-vortex trajectories on an interval `J` staying
  in `NonCollidingKleinComplex`, with invariants `kleinMomentum_const`,
  `kleinTwoVortexHamiltonian_const`, `kleinTwoVortexReducedHamiltonian_const`, horizontal drift
  integrals `x₁_sub_eq_integral_velX₁`, `x₂_sub_eq_integral_velX₂`, `periodic_orbit_xDrift`,
  and the global $2$-ring relative equilibrium solution `twoVortexODESolution_nRing_witness`.
- `reducedPhaseDomain`, `reducedField`, and `twoVortexODESolution_of_reduced`: open reduced planar
  domain $(\xi, y_1) \in \mathbb{C}$, analytic/smooth reduced vector field $(\dot{\xi}, \dot{y}_1)$,
  and exact lift of reduced ODE trajectories to full `TwoVortexODESolution`s.
- `reducedHamiltonian_log_singularity_decomp`, `twoVortex_regionI_hamiltonian_tendsto_atTop`,
  and `twoVortex_regionII_hamiltonian_tendsto_atBot`: rigorous `dslope` + quasiperiodicity
  decomposition of $\pm \mathcal{H}_{\mathrm{red}}$ near every Lemma 5.2 singularity on
  $\xi = 0, \pm\pi$ as $-(\Gamma_1\Gamma_2 / (2\pi)) \log\|\zeta\| + R(\zeta)$ with analytic $R$.

## Main declarations

- `TwoVortexODESolution`, `kleinMomentum_const`, `kleinTwoVortexHamiltonian_const`,
  `kleinTwoVortexReducedHamiltonian_const`, `periodic_orbit_xDrift`,
  `twoVortex_nonzero_xDrift_of_velX₁_ne_zero`, `twoVortexODESolution_nRing_witness`
- `reducedZ₂`, `reducedZ₂_def`, `reducedPhaseDomain`, `isOpen_reducedPhaseDomain`,
  `reducedField`, `reducedField_def`, `analyticOnNhd_reducedField`, `contDiffOn_reducedField`,
  `twoVortexODESolution_of_reduced`
- `shearEquiv`, `reducedHamiltonian_log_singularity_decomp`,
  `twoVortex_regionI_hamiltonian_tendsto_atTop`, `twoVortex_regionII_hamiltonian_tendsto_atBot`

## Source correspondence

- `main.tex` (`arXiv:2202.06175v1`), Section 5 (lines 971–1044).

## Source discrepancies

None beyond those documented in `TwoVortexClassification.lean` and `README.md`.
-/

public section

noncomputable section

open Complex Filter Real Topology
open scoped ComplexConjugate Real UpperHalfPlane

namespace Papers.arxiv_2202_06175

/-! ### 1. Two-Vortex ODE Solutions, Invariants, and Global Relative Equilibrium -/

/-- A differentiable solution $(z_1(t), z_2(t)) = (x_1(t) + i y_1(t), x_2(t) + i y_2(t))$ on
`J : Set ℝ` to the Klein-bottle two-vortex equations of motion staying in
`NonCollidingKleinComplex`. -/
structure TwoVortexODESolution (Γ₁ Γ₂ : ℝ) (J : Set ℝ) where
  /-- Horizontal coordinate $x_1(t)$ of the first vortex. -/
  x₁ : ℝ → ℝ
  /-- Vertical coordinate $y_1(t)$ of the first vortex. -/
  y₁ : ℝ → ℝ
  /-- Horizontal coordinate $x_2(t)$ of the second vortex. -/
  x₂ : ℝ → ℝ
  /-- Vertical coordinate $y_2(t)$ of the second vortex. -/
  y₂ : ℝ → ℝ
  nonColliding : ∀ t ∈ J, NonCollidingKleinComplex
    ![((x₁ t : ℂ) + Complex.I * y₁ t), ((x₂ t : ℂ) + Complex.I * y₂ t)]
  hasDerivAt_x₁ : ∀ t ∈ J, HasDerivAt x₁ (twoVortexVelX₁ Γ₁ Γ₂
    ((x₁ t : ℂ) + Complex.I * y₁ t) ((x₂ t : ℂ) + Complex.I * y₂ t)) t
  hasDerivAt_y₁ : ∀ t ∈ J, HasDerivAt y₁ (twoVortexVelY₁ Γ₂
    ((x₁ t : ℂ) + Complex.I * y₁ t) ((x₂ t : ℂ) + Complex.I * y₂ t)) t
  hasDerivAt_x₂ : ∀ t ∈ J, HasDerivAt x₂ (twoVortexVelX₂ Γ₁ Γ₂
    ((x₁ t : ℂ) + Complex.I * y₁ t) ((x₂ t : ℂ) + Complex.I * y₂ t)) t
  hasDerivAt_y₂ : ∀ t ∈ J, HasDerivAt y₂ (twoVortexVelY₂ Γ₁
    ((x₁ t : ℂ) + Complex.I * y₁ t) ((x₂ t : ℂ) + Complex.I * y₂ t)) t

/-- First vortex complex coordinate along a `TwoVortexODESolution`. -/
@[expose] def TwoVortexODESolution.z₁ {Γ₁ Γ₂ : ℝ} {J : Set ℝ}
    (S : TwoVortexODESolution Γ₁ Γ₂ J) (t : ℝ) : ℂ :=
  (S.x₁ t : ℂ) + Complex.I * S.y₁ t

/-- Second vortex complex coordinate along a `TwoVortexODESolution`. -/
@[expose] def TwoVortexODESolution.z₂ {Γ₁ Γ₂ : ℝ} {J : Set ℝ}
    (S : TwoVortexODESolution Γ₁ Γ₂ J) (t : ℝ) : ℂ :=
  (S.x₂ t : ℂ) + Complex.I * S.y₂ t

/-- Relative horizontal separation $\xi(t) = x_1(t) - x_2(t)$ along a `TwoVortexODESolution`. -/
@[expose] def TwoVortexODESolution.xi {Γ₁ Γ₂ : ℝ} {J : Set ℝ}
    (S : TwoVortexODESolution Γ₁ Γ₂ J) (t : ℝ) : ℝ :=
  S.x₁ t - S.x₂ t

theorem TwoVortexODESolution.z₁_def {Γ₁ Γ₂ : ℝ} {J : Set ℝ}
    (S : TwoVortexODESolution Γ₁ Γ₂ J) (t : ℝ) :
    S.z₁ t = (S.x₁ t : ℂ) + Complex.I * S.y₁ t := rfl

theorem TwoVortexODESolution.z₂_def {Γ₁ Γ₂ : ℝ} {J : Set ℝ}
    (S : TwoVortexODESolution Γ₁ Γ₂ J) (t : ℝ) :
    S.z₂ t = (S.x₂ t : ℂ) + Complex.I * S.y₂ t := rfl

theorem TwoVortexODESolution.xi_def {Γ₁ Γ₂ : ℝ} {J : Set ℝ}
    (S : TwoVortexODESolution Γ₁ Γ₂ J) (t : ℝ) :
    S.xi t = S.x₁ t - S.x₂ t := rfl

@[simp]
theorem TwoVortexODESolution.z₁_re {Γ₁ Γ₂ : ℝ} {J : Set ℝ}
    (S : TwoVortexODESolution Γ₁ Γ₂ J) (t : ℝ) : (S.z₁ t).re = S.x₁ t := by
  simp [TwoVortexODESolution.z₁]

@[simp]
theorem TwoVortexODESolution.z₁_im {Γ₁ Γ₂ : ℝ} {J : Set ℝ}
    (S : TwoVortexODESolution Γ₁ Γ₂ J) (t : ℝ) : (S.z₁ t).im = S.y₁ t := by
  simp [TwoVortexODESolution.z₁]

@[simp]
theorem TwoVortexODESolution.z₂_re {Γ₁ Γ₂ : ℝ} {J : Set ℝ}
    (S : TwoVortexODESolution Γ₁ Γ₂ J) (t : ℝ) : (S.z₂ t).re = S.x₂ t := by
  simp [TwoVortexODESolution.z₂]

@[simp]
theorem TwoVortexODESolution.z₂_im {Γ₁ Γ₂ : ℝ} {J : Set ℝ}
    (S : TwoVortexODESolution Γ₁ Γ₂ J) (t : ℝ) : (S.z₂ t).im = S.y₂ t := by
  simp [TwoVortexODESolution.z₂]

theorem TwoVortexODESolution.hasDerivAt_z₁ {Γ₁ Γ₂ : ℝ} {J : Set ℝ}
    (S : TwoVortexODESolution Γ₁ Γ₂ J) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt S.z₁ (twoVortexVelZ₁ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t)) t := by
  have hfn : S.z₁ = fun s : ℝ ↦ (S.x₁ s : ℂ) + Complex.I * (S.y₁ s : ℂ) := rfl
  rw [hfn]
  exact (S.hasDerivAt_x₁ t ht).ofReal_comp.add
    ((S.hasDerivAt_y₁ t ht).ofReal_comp.const_mul Complex.I)

theorem TwoVortexODESolution.hasDerivAt_z₂ {Γ₁ Γ₂ : ℝ} {J : Set ℝ}
    (S : TwoVortexODESolution Γ₁ Γ₂ J) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt S.z₂ (twoVortexVelZ₂ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t)) t := by
  have hfn : S.z₂ = fun s : ℝ ↦ (S.x₂ s : ℂ) + Complex.I * (S.y₂ s : ℂ) := rfl
  rw [hfn]
  exact (S.hasDerivAt_x₂ t ht).ofReal_comp.add
    ((S.hasDerivAt_y₂ t ht).ofReal_comp.const_mul Complex.I)

/-- Conservation of the local $S^1$-momentum $C = \Gamma_1 y_1(t) + \Gamma_2 y_2(t)$ along any
`TwoVortexODESolution` on a convex interval `J`. -/
theorem TwoVortexODESolution.kleinMomentum_const {Γ₁ Γ₂ : ℝ} {J : Set ℝ} (hJ : Convex ℝ J)
    (S : TwoVortexODESolution Γ₁ Γ₂ J) {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    Γ₁ * S.y₁ t + Γ₂ * S.y₂ t = Γ₁ * S.y₁ t₀ + Γ₂ * S.y₂ t₀ := by
  have hsub : Set.uIcc t₀ t ⊆ J := hJ.ordConnected.uIcc_subset ht₀ ht
  let f : ℝ → ℝ := fun s ↦ kleinMomentum ![Γ₁, Γ₂] ![S.z₁ s, S.z₂ s]
  have hd : ∀ s ∈ Set.uIcc t₀ t, HasDerivAt f 0 s := fun s hs ↦ by
    have hsJ := hsub hs
    refine hasDerivAt_kleinMomentum_along_traj ![Γ₁, Γ₂] (fun r ↦ ![S.z₁ r, S.z₂ r]) s ?_
    intro k
    fin_cases k
    · simpa [TwoVortexODESolution.z₁, TwoVortexODESolution.z₂, twoVortexVelY₁_eq_vortexVelY Γ₁ Γ₂]
        using S.hasDerivAt_y₁ s hsJ
    · simpa [TwoVortexODESolution.z₁, TwoVortexODESolution.z₂, twoVortexVelY₂_eq_vortexVelY Γ₁ Γ₂]
        using S.hasDerivAt_y₂ s hsJ
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (ContinuousOn.intervalIntegrable continuousOn_const)
  rw [intervalIntegral.integral_zero] at hint
  have hval : ∀ r : ℝ, f r = Γ₁ * S.y₁ r + Γ₂ * S.y₂ r := fun r ↦ by
    simp [f, kleinMomentum_def, Fin.sum_univ_two]
  linarith [hval t, hval t₀]

/-- Conservation of energy $\mathcal{H}(z_1(t), z_2(t))$ along any `TwoVortexODESolution` on a
convex interval `J`. -/
theorem TwoVortexODESolution.kleinTwoVortexHamiltonian_const {Γ₁ Γ₂ : ℝ} {J : Set ℝ}
    (hJ : Convex ℝ J) (S : TwoVortexODESolution Γ₁ Γ₂ J) {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    kleinTwoVortexHamiltonian Γ₁ Γ₂ (S.z₁ t) (S.z₂ t) =
      kleinTwoVortexHamiltonian Γ₁ Γ₂ (S.z₁ t₀) (S.z₂ t₀) := by
  have hsub : Set.uIcc t₀ t ⊆ J := hJ.ordConnected.uIcc_subset ht₀ ht
  let f : ℝ → ℝ := fun s ↦ kleinHamiltonian ![Γ₁, Γ₂] ![S.z₁ s, S.z₂ s]
  have hd : ∀ s ∈ Set.uIcc t₀ t, HasDerivAt f 0 s := fun s hs ↦ by
    have hsJ := hsub hs
    refine hasDerivAt_kleinHamiltonian_along_traj ![Γ₁, Γ₂] (fun r ↦ ![S.z₁ r, S.z₂ r]) s
      (S.nonColliding s hsJ) ?_ ?_
    · intro k; fin_cases k
      · simpa [TwoVortexODESolution.z₁, TwoVortexODESolution.z₂, twoVortexVelX₁_eq_vortexVelX Γ₁ Γ₂]
          using S.hasDerivAt_x₁ s hsJ
      · simpa [TwoVortexODESolution.z₁, TwoVortexODESolution.z₂, twoVortexVelX₂_eq_vortexVelX Γ₁ Γ₂]
          using S.hasDerivAt_x₂ s hsJ
    · intro k; fin_cases k
      · simpa [TwoVortexODESolution.z₁, TwoVortexODESolution.z₂, twoVortexVelY₁_eq_vortexVelY Γ₁ Γ₂]
          using S.hasDerivAt_y₁ s hsJ
      · simpa [TwoVortexODESolution.z₁, TwoVortexODESolution.z₂, twoVortexVelY₂_eq_vortexVelY Γ₁ Γ₂]
          using S.hasDerivAt_y₂ s hsJ
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (ContinuousOn.intervalIntegrable continuousOn_const)
  rw [intervalIntegral.integral_zero] at hint
  have heq : ∀ r : ℝ, kleinTwoVortexHamiltonian Γ₁ Γ₂ (S.z₁ r) (S.z₂ r) = f r := fun r ↦ by
    simpa using (kleinTwoVortexHamiltonian_eq_kleinHamiltonian ![Γ₁, Γ₂] ![S.z₁ r, S.z₂ r]).symm
  linarith [heq t, heq t₀]

/-- Conservation of the reduced Hamiltonian along any `TwoVortexODESolution` on a convex
interval `J`. -/
theorem TwoVortexODESolution.kleinTwoVortexReducedHamiltonian_const {Γ₁ Γ₂ : ℝ} (hΓ₂ : Γ₂ ≠ 0)
    {J : Set ℝ} (hJ : Convex ℝ J) (S : TwoVortexODESolution Γ₁ Γ₂ J) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    let C := Γ₁ * S.y₁ t₀ + Γ₂ * S.y₂ t₀
    kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C (S.xi t) (S.y₁ t) =
      kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C (S.xi t₀) (S.y₁ t₀) := by
  intro C
  have hC : Γ₁ * S.y₁ t + Γ₂ * S.y₂ t = C := S.kleinMomentum_const hJ ht₀ ht
  have ht_eq := kleinTwoVortexReducedHamiltonian_eq (Γ₁ := Γ₁) hΓ₂ (S.x₁ t) (S.y₁ t)
    (S.x₂ t) (S.y₂ t)
  have ht₀_eq := kleinTwoVortexReducedHamiltonian_eq (Γ₁ := Γ₁) hΓ₂ (S.x₁ t₀) (S.y₁ t₀)
    (S.x₂ t₀) (S.y₂ t₀)
  dsimp only [C] at ht_eq
  rw [hC] at ht_eq
  rw [TwoVortexODESolution.xi, TwoVortexODESolution.xi, ht_eq, ht₀_eq]
  exact S.kleinTwoVortexHamiltonian_const hJ ht₀ ht

private lemma continuousOn_logDeriv_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {γ : ℝ → ℂ} {s : Set ℝ} (hγ : ContinuousOn γ s) (hne : ∀ t ∈ s, f (γ t) ≠ 0) :
    ContinuousOn (fun t ↦ logDeriv f (γ t)) s := by
  have hfun : (fun t ↦ logDeriv f (γ t)) = fun t ↦ deriv f (γ t) / f (γ t) :=
    funext fun t ↦ logDeriv_apply f (γ t)
  rw [hfun]
  have hd : Continuous (deriv f) :=
    continuous_iff_continuousAt.mpr fun z ↦ (hf.analyticAt z).deriv.continuousAt
  exact ((hd.continuousOn.comp hγ (Set.mapsTo_univ _ _)).div
    (hf.continuous.continuousOn.comp hγ (Set.mapsTo_univ _ _))) hne

theorem continuous_oneVortexVelX' (Γ : ℝ) : Continuous (oneVortexVelX Γ) := by
  have hfun : oneVortexVelX Γ =
      fun y : ℝ ↦ (Γ / (2 * π)) * (logDeriv tauTwo.thetaFour (2 * (y : ℂ))).re :=
    funext (oneVortexVelX_eq_thetaFour Γ)
  rw [hfun]
  have h4 : Continuous (fun y : ℝ ↦ logDeriv tauTwo.thetaFour (2 * (y : ℂ))) := by
    have hc : ContinuousOn (fun y : ℝ ↦ logDeriv tauTwo.thetaFour (2 * (y : ℂ))) Set.univ :=
      continuousOn_logDeriv_entire (UpperHalfPlane.differentiable_thetaFour tauTwo)
        (continuous_const.mul Complex.continuous_ofReal).continuousOn fun y _ ↦ by
          rw [show (2 : ℂ) * (y : ℂ) = ((2 * y : ℝ) : ℂ) by push_cast; ring]
          intro h0
          exact (UpperHalfPlane.thetaFour_real_pos (t := 2) (by norm_num) (2 * y)).1.ne' (by
            rw [show UpperHalfPlane.imagAxis 2 (by norm_num) = tauTwo from rfl, h0]; simp)
    exact continuousOn_univ.mp hc
  exact continuous_const.mul (Complex.continuous_re.comp h4)

theorem continuousOn_twoVortexVelX₁_traj {Γ₁ Γ₂ : ℝ} {J : Set ℝ}
    (S : TwoVortexODESolution Γ₁ Γ₂ J) {s : Set ℝ} (hs : s ⊆ J) :
    ContinuousOn (fun t ↦ twoVortexVelX₁ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t)) s := by
  have hcont1 : ContinuousOn S.z₁ s := ContinuousOn.congr (fun t ht ↦
    (S.hasDerivAt_z₁ (hs ht)).continuousAt.continuousWithinAt) fun _ _ ↦ rfl
  have hcont2 : ContinuousOn S.z₂ s := ContinuousOn.congr (fun t ht ↦
    (S.hasDerivAt_z₂ (hs ht)).continuousAt.continuousWithinAt) fun _ _ ↦ rfl
  have hnc : ∀ t ∈ s, tauHalf.thetaOne ((S.z₁ t - S.z₂ t) / 2) ≠ 0 ∧
      tauHalf.thetaTwo ((S.z₁ t - star (S.z₂ t)) / 2) ≠ 0 := fun t ht ↦ by
    have h := (nonCollidingKleinComplex_iff_theta _).mp (S.nonColliding t (hs ht))
    exact h 0 1 (by decide)
  have hld1 : ContinuousOn (fun t ↦ (logDeriv tauHalf.thetaOne ((S.z₁ t - S.z₂ t) / 2)).im) s :=
    Complex.continuous_im.comp_continuousOn <|
      continuousOn_logDeriv_entire (UpperHalfPlane.differentiable_thetaOne tauHalf)
        ((hcont1.sub hcont2).div_const 2) fun t ht ↦ (hnc t ht).1
  have hld2 : ContinuousOn
      (fun t ↦ (logDeriv tauHalf.thetaTwo ((S.z₁ t - star (S.z₂ t)) / 2)).im) s :=
    Complex.continuous_im.comp_continuousOn <|
      continuousOn_logDeriv_entire (UpperHalfPlane.differentiable_thetaTwo tauHalf)
        ((hcont1.sub (continuous_star.continuousOn.comp hcont2 (Set.mapsTo_univ _ _))).div_const 2)
        fun t ht ↦ (hnc t ht).2
  have hy1 : ContinuousOn (fun t ↦ (S.z₁ t).im) s :=
    Complex.continuous_im.comp_continuousOn hcont1
  have hy2 : ContinuousOn (fun t ↦ (S.z₂ t).im) s :=
    Complex.continuous_im.comp_continuousOn hcont2
  have hfn : (fun t ↦ twoVortexVelX₁ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t)) = fun t ↦
      (1 / (4 * π)) * Γ₂ * ((logDeriv tauHalf.thetaOne ((S.z₁ t - S.z₂ t) / 2)).im -
        (logDeriv tauHalf.thetaTwo ((S.z₁ t - star (S.z₂ t)) / 2)).im) -
      (1 / π ^ 2) * Γ₂ * (S.z₂ t).im + oneVortexVelX Γ₁ (S.z₁ t).im :=
    funext fun t ↦ twoVortexVelX₁_def Γ₁ Γ₂ (S.z₁ t) (S.z₂ t)
  rw [hfn]
  exact (((continuousOn_const.mul (hld1.sub hld2)).sub (continuousOn_const.mul hy2)).add
    ((continuous_oneVortexVelX' Γ₁).comp_continuousOn hy1))

theorem continuousOn_twoVortexVelX₂_traj {Γ₁ Γ₂ : ℝ} {J : Set ℝ}
    (S : TwoVortexODESolution Γ₁ Γ₂ J) {s : Set ℝ} (hs : s ⊆ J) :
    ContinuousOn (fun t ↦ twoVortexVelX₂ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t)) s := by
  let S' : TwoVortexODESolution Γ₂ Γ₁ J :=
    ⟨S.x₂, S.y₂, S.x₁, S.y₁,
      fun t ht ↦ by
        have h := (nonCollidingKleinComplex_iff _).mp (S.nonColliding t ht)
        rw [nonCollidingKleinComplex_iff]
        intro i j hij
        fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
        · exact h 1 0 (by decide)
        · exact h 0 1 (by decide),
      fun t ht ↦ by simpa [twoVortexVelX₁_def, twoVortexVelX₂_def] using S.hasDerivAt_x₂ t ht,
      fun t ht ↦ by simpa [twoVortexVelY₁_def, twoVortexVelY₂_def] using S.hasDerivAt_y₂ t ht,
      fun t ht ↦ by simpa [twoVortexVelX₁_def, twoVortexVelX₂_def] using S.hasDerivAt_x₁ t ht,
      fun t ht ↦ by simpa [twoVortexVelY₁_def, twoVortexVelY₂_def] using S.hasDerivAt_y₁ t ht⟩
  have heq : (fun t ↦ twoVortexVelX₂ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t)) =
      fun t ↦ twoVortexVelX₁ Γ₂ Γ₁ (S'.z₁ t) (S'.z₂ t) := by
    ext t; simp [S', TwoVortexODESolution.z₁, TwoVortexODESolution.z₂, twoVortexVelX₁_def,
      twoVortexVelX₂_def]
  rw [heq]
  exact continuousOn_twoVortexVelX₁_traj S' hs

/-- Fundamental theorem of calculus for the horizontal displacement $x_1(b) - x_1(a)$ along a
`TwoVortexODESolution`. -/
theorem TwoVortexODESolution.x₁_sub_eq_integral_velX₁ {Γ₁ Γ₂ : ℝ} {J : Set ℝ} (hJ : Convex ℝ J)
    (S : TwoVortexODESolution Γ₁ Γ₂ J) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) :
    S.x₁ b - S.x₁ a = ∫ t in a..b, twoVortexVelX₁ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t) := by
  have hsub := hJ.ordConnected.uIcc_subset ha hb
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ S.hasDerivAt_x₁ t (hsub ht))
    ((continuousOn_twoVortexVelX₁_traj S hsub).intervalIntegrable)).symm

/-- Fundamental theorem of calculus for the horizontal displacement $x_2(b) - x_2(a)$ along a
`TwoVortexODESolution`. -/
theorem TwoVortexODESolution.x₂_sub_eq_integral_velX₂ {Γ₁ Γ₂ : ℝ} {J : Set ℝ} (hJ : Convex ℝ J)
    (S : TwoVortexODESolution Γ₁ Γ₂ J) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) :
    S.x₂ b - S.x₂ a = ∫ t in a..b, twoVortexVelX₂ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t) := by
  have hsub := hJ.ordConnected.uIcc_subset ha hb
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ S.hasDerivAt_x₂ t (hsub ht))
    ((continuousOn_twoVortexVelX₂_traj S hsub).intervalIntegrable)).symm

/-- Equal net horizontal drift $\int_a^b \dot{x}_1\,\mathrm{d}t = \int_a^b \dot{x}_2\,\mathrm{d}t$
whenever the relative separation $\xi(t) = x_1(t) - x_2(t)$ returns to its initial value
(Theorem 5.3). -/
theorem TwoVortexODESolution.periodic_orbit_xDrift {Γ₁ Γ₂ : ℝ} {J : Set ℝ} (hJ : Convex ℝ J)
    (S : TwoVortexODESolution Γ₁ Γ₂ J) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J)
    (hper : S.xi b = S.xi a) :
    (∫ t in a..b, twoVortexVelX₁ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t)) =
      ∫ t in a..b, twoVortexVelX₂ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t) := by
  rw [← S.x₁_sub_eq_integral_velX₁ hJ ha hb, ← S.x₂_sub_eq_integral_velX₂ hJ ha hb]
  dsimp only [TwoVortexODESolution.xi] at hper
  linarith

/-- Nonzero initial horizontal velocity $\dot{x}_1(0) \neq 0$ along a forward
`TwoVortexODESolution` implies nonzero horizontal displacement $x_1(t) \neq x_1(0)$ and nonzero
horizontal drift integral $\int_0^t \dot{x}_1\,\mathrm{d}s \neq 0$ on $(0, T]$ for small $T > 0$. -/
theorem twoVortex_nonzero_xDrift_of_velX₁_ne_zero {Γ₁ Γ₂ : ℝ}
    (S : TwoVortexODESolution Γ₁ Γ₂ (Set.Ici 0))
    (hv₀ : twoVortexVelX₁ Γ₁ Γ₂ (S.z₁ 0) (S.z₂ 0) ≠ 0) :
    ∃ T > 0, ∀ t ∈ Set.Ioc (0 : ℝ) T,
      S.x₁ t ≠ S.x₁ 0 ∧ (∫ s in (0 : ℝ)..t, twoVortexVelX₁ Γ₁ Γ₂ (S.z₁ s) (S.z₂ s)) ≠ 0 := by
  let f : ℝ → ℝ := fun s ↦ twoVortexVelX₁ Γ₁ Γ₂ (S.z₁ s) (S.z₂ s)
  have hf_cont : ContinuousOn f (Set.Ici 0) :=
    continuousOn_twoVortexVelX₁_traj S (fun _ h ↦ h)
  have htend := (hf_cont 0 le_rfl).tendsto
  rw [Metric.tendsto_nhdsWithin_nhds] at htend
  obtain ⟨δ, hδ_pos, hδ⟩ := htend (|f 0| / 2) (half_pos (abs_pos.mpr hv₀))
  refine ⟨δ / 2, half_pos hδ_pos, fun t ht ↦ ?_⟩
  have hsub : Set.uIcc 0 t ⊆ Set.Ici 0 := by
    rw [Set.uIcc_of_le ht.1.le]
    exact fun s hs ↦ hs.1
  have hi : IntervalIntegrable f MeasureTheory.volume 0 t :=
    (continuousOn_twoVortexVelX₁_traj S hsub).intervalIntegrable
  have hclose : ∀ s ∈ Set.Icc (0 : ℝ) t, |f s - f 0| < |f 0| / 2 := fun s hs ↦ by
    have hs_dist : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      linarith [hs.2, ht.2]
    simpa [Real.dist_eq] using hδ hs.1 hs_dist
  have hint_ne : (∫ s in (0 : ℝ)..t, f s) ≠ 0 := by
    rcases lt_or_gt_of_ne hv₀ with hneg | hpos
    · have hhi : ∀ s ∈ Set.Icc (0 : ℝ) t, f s ≤ f 0 / 2 := fun s hs ↦ by
        have hc := hclose s hs
        rw [abs_of_neg hneg] at hc
        linarith [(abs_lt.mp hc).2]
      have hm := intervalIntegral.integral_mono_on ht.1.le hi
        (ContinuousOn.intervalIntegrable continuousOn_const) hhi
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
      have hprod : t * (f 0 / 2) < 0 := mul_neg_of_pos_of_neg ht.1 (by linarith)
      linarith
    · have hlo : ∀ s ∈ Set.Icc (0 : ℝ) t, f 0 / 2 ≤ f s := fun s hs ↦ by
        have hc := hclose s hs
        rw [abs_of_pos hpos] at hc
        linarith [(abs_lt.mp hc).1]
      have hm := intervalIntegral.integral_mono_on ht.1.le
        (ContinuousOn.intervalIntegrable continuousOn_const) hi hlo
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
      have hprod : 0 < t * (f 0 / 2) := mul_pos ht.1 (by linarith)
      linarith
  have hsub_eq := S.x₁_sub_eq_integral_velX₁ (convex_Ici 0) le_rfl ht.1.le
  exact ⟨fun h0 ↦ hint_ne (by rw [← hsub_eq, h0, sub_self]), hint_ne⟩

theorem twoVortexVelX₁_add_real (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) (θ : ℝ) :
    twoVortexVelX₁ Γ₁ Γ₂ (z₁ + θ) (z₂ + θ) = twoVortexVelX₁ Γ₁ Γ₂ z₁ z₂ := by
  rw [twoVortexVelX₁_def, twoVortexVelX₁_def]
  have h1 : (z₁ + (θ : ℂ) - (z₂ + (θ : ℂ))) / 2 = (z₁ - z₂) / 2 := by ring
  have h2 : (z₁ + (θ : ℂ) - star (z₂ + (θ : ℂ))) / 2 = (z₁ - star z₂) / 2 := by
    simp only [Complex.star_def, map_add, Complex.conj_ofReal]; ring
  rw [h1, h2]
  simp

theorem twoVortexVelX₂_add_real (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) (θ : ℝ) :
    twoVortexVelX₂ Γ₁ Γ₂ (z₁ + θ) (z₂ + θ) = twoVortexVelX₂ Γ₁ Γ₂ z₁ z₂ := by
  rw [twoVortexVelX₂_def, twoVortexVelX₂_def]
  have h1 : (z₂ + (θ : ℂ) - (z₁ + (θ : ℂ))) / 2 = (z₂ - z₁) / 2 := by ring
  have h2 : (z₂ + (θ : ℂ) - star (z₁ + (θ : ℂ))) / 2 = (z₂ - star z₁) / 2 := by
    simp only [Complex.star_def, map_add, Complex.conj_ofReal]; ring
  rw [h1, h2]
  simp

private lemma twoVortexVelY₁_add_real (Γ₂ : ℝ) (z₁ z₂ : ℂ) (θ : ℝ) :
    twoVortexVelY₁ Γ₂ (z₁ + θ) (z₂ + θ) = twoVortexVelY₁ Γ₂ z₁ z₂ := by
  rw [twoVortexVelY₁_def, twoVortexVelY₁_def]
  have h1 : (z₁ + (θ : ℂ) - (z₂ + (θ : ℂ))) / 2 = (z₁ - z₂) / 2 := by ring
  have h2 : (z₁ + (θ : ℂ) - star (z₂ + (θ : ℂ))) / 2 = (z₁ - star z₂) / 2 := by
    simp only [Complex.star_def, map_add, Complex.conj_ofReal]; ring
  rw [h1, h2]

private lemma twoVortexVelY₂_add_real (Γ₁ : ℝ) (z₁ z₂ : ℂ) (θ : ℝ) :
    twoVortexVelY₂ Γ₁ (z₁ + θ) (z₂ + θ) = twoVortexVelY₂ Γ₁ z₁ z₂ := by
  rw [twoVortexVelY₂_def, twoVortexVelY₂_def]
  have h1 : (z₂ + (θ : ℂ) - (z₁ + (θ : ℂ))) / 2 = (z₂ - z₁) / 2 := by ring
  have h2 : (z₂ + (θ : ℂ) - star (z₁ + (θ : ℂ))) / 2 = (z₂ - star z₁) / 2 := by
    simp only [Complex.star_def, map_add, Complex.conj_ofReal]; ring
  rw [h1, h2]

/-- Global `TwoVortexODESolution` witness on `Set.univ` realized by the $N = 2$ rigid
relative equilibrium (`nRing_relativeEquilibrium`). -/
theorem twoVortexODESolution_nRing_witness {y₀ : ℝ} (hy0 : 0 < y₀) (hy1 : y₀ < π / 2)
    (x₀ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    ∃ (S : TwoVortexODESolution Γ Γ Set.univ) (v₀ : ℝ),
      S.y₁ = (fun _ ↦ y₀) ∧ S.y₂ = (fun _ ↦ y₀) ∧
      (∀ t : ℝ, S.x₁ t = x₀ + v₀ * t ∧ S.x₂ t = x₀ + π + v₀ * t) := by
  obtain ⟨hnc0, _, _, hvy0, hvx0⟩ := nRing_relativeEquilibrium 2 hy0 hy1 x₀ hΓ
  let z₀ : Fin 2 → ℂ := fun k ↦ (x₀ + 2 * π * (k.1 : ℝ) / 2 : ℝ) + Complex.I * y₀
  let Γs : Fin 2 → ℝ := fun _ ↦ Γ
  let v₀ : ℝ := vortexVelX Γs z₀ 0
  have hΓs : Γs = ![Γ, Γ] := by ext i; fin_cases i <;> rfl
  have hz₀ : z₀ = ![z₀ 0, z₀ 1] := by ext i; fin_cases i <;> rfl
  have hvx1 : twoVortexVelX₁ Γ Γ (z₀ 0) (z₀ 1) = v₀ := by
    rw [twoVortexVelX₁_eq_vortexVelX, ← hΓs, ← hz₀]
  have hvx2 : twoVortexVelX₂ Γ Γ (z₀ 0) (z₀ 1) = v₀ := by
    rw [twoVortexVelX₂_eq_vortexVelX, ← hΓs, ← hz₀]; exact hvx0 1 0
  have hvy1 : twoVortexVelY₁ Γ (z₀ 0) (z₀ 1) = 0 := by
    rw [twoVortexVelY₁_eq_vortexVelY, ← hΓs, ← hz₀]; exact hvy0 0
  have hvy2 : twoVortexVelY₂ Γ (z₀ 0) (z₀ 1) = 0 := by
    rw [twoVortexVelY₂_eq_vortexVelY, ← hΓs, ← hz₀]; exact hvy0 1
  have hz_shift : ∀ t : ℝ,
      ![((x₀ + v₀ * t : ℝ) : ℂ) + Complex.I * y₀,
          ((x₀ + π + v₀ * t : ℝ) : ℂ) + Complex.I * y₀] =
        fun k : Fin 2 ↦ z₀ k + (v₀ * t : ℝ) := fun t ↦ by
    ext k; fin_cases k <;> simp [z₀] <;> ring
  refine ⟨⟨fun t ↦ x₀ + v₀ * t, fun _ ↦ y₀, fun t ↦ x₀ + π + v₀ * t, fun _ ↦ y₀,
    fun t _ ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ ?_⟩,
    v₀, rfl, rfl, fun _ ↦ ⟨rfl, rfl⟩⟩
  · rw [hz_shift t]
    exact nonCollidingKleinComplex_xShift hnc0 (v₀ * t)
  · have h1 : ((x₀ + v₀ * t : ℝ) : ℂ) + Complex.I * y₀ = z₀ 0 + (v₀ * t : ℝ) := by
      simp [z₀]; ring
    have h2 : ((x₀ + π + v₀ * t : ℝ) : ℂ) + Complex.I * y₀ = z₀ 1 + (v₀ * t : ℝ) := by
      simp [z₀]; ring
    rw [h1, h2, twoVortexVelX₁_add_real, hvx1]
    simpa using ((hasDerivAt_id' t).const_mul v₀).const_add x₀
  · have h1 : ((x₀ + v₀ * t : ℝ) : ℂ) + Complex.I * y₀ = z₀ 0 + (v₀ * t : ℝ) := by
      simp [z₀]; ring
    have h2 : ((x₀ + π + v₀ * t : ℝ) : ℂ) + Complex.I * y₀ = z₀ 1 + (v₀ * t : ℝ) := by
      simp [z₀]; ring
    rw [h1, h2, twoVortexVelY₁_add_real, hvy1]
    exact hasDerivAt_const t y₀
  · have h1 : ((x₀ + v₀ * t : ℝ) : ℂ) + Complex.I * y₀ = z₀ 0 + (v₀ * t : ℝ) := by
      simp [z₀]; ring
    have h2 : ((x₀ + π + v₀ * t : ℝ) : ℂ) + Complex.I * y₀ = z₀ 1 + (v₀ * t : ℝ) := by
      simp [z₀]; ring
    rw [h1, h2, twoVortexVelX₂_add_real, hvx2]
    simpa using ((hasDerivAt_id' t).const_mul v₀).const_add (x₀ + π)
  · have h1 : ((x₀ + v₀ * t : ℝ) : ℂ) + Complex.I * y₀ = z₀ 0 + (v₀ * t : ℝ) := by
      simp [z₀]; ring
    have h2 : ((x₀ + π + v₀ * t : ℝ) : ℂ) + Complex.I * y₀ = z₀ 1 + (v₀ * t : ℝ) := by
      simp [z₀]; ring
    rw [h1, h2, twoVortexVelY₂_add_real, hvy2]
    exact hasDerivAt_const t y₀

/-! ### 2. Reduced Cylindrical Phase Space, Analytic Vector Field, and Lift -/

/-- Second vortex coordinate on the reduced cylinder $(\xi, y_1) \in \mathbb{C}$ with
$y_2 = (C - \Gamma_1 y_1) / \Gamma_2$. -/
@[expose] def reducedZ₂ (Γ₁ Γ₂ C : ℝ) (w : ℂ) : ℂ :=
  Complex.I * (((C - Γ₁ * w.im) / Γ₂ : ℝ) : ℂ)

theorem reducedZ₂_def (Γ₁ Γ₂ C : ℝ) (w : ℂ) :
    reducedZ₂ Γ₁ Γ₂ C w = Complex.I * (((C - Γ₁ * w.im) / Γ₂ : ℝ) : ℂ) := rfl

@[simp]
theorem reducedZ₂_re (Γ₁ Γ₂ C : ℝ) (w : ℂ) : (reducedZ₂ Γ₁ Γ₂ C w).re = 0 := by
  simp [reducedZ₂]

@[simp]
theorem reducedZ₂_im (Γ₁ Γ₂ C : ℝ) (w : ℂ) :
    (reducedZ₂ Γ₁ Γ₂ C w).im = (C - Γ₁ * w.im) / Γ₂ := by
  simp [reducedZ₂]

/-- Open reduced phase domain of non-colliding reduced states $w = \xi + i y_1 \in \mathbb{C}$. -/
@[expose] def reducedPhaseDomain (Γ₁ Γ₂ C : ℝ) : Set ℂ :=
  {w : ℂ | NonCollidingKleinComplex ![w, reducedZ₂ Γ₁ Γ₂ C w]}

theorem reducedPhaseDomain_iff {Γ₁ Γ₂ C : ℝ} {w : ℂ} :
    w ∈ reducedPhaseDomain Γ₁ Γ₂ C ↔ NonCollidingKleinComplex ![w, reducedZ₂ Γ₁ Γ₂ C w] :=
  Iff.rfl

/-- Reduced vector field $(\dot{\xi}, \dot{y}_1) = (\dot{x}_1 - \dot{x}_2) + i\dot{y}_1$ on
`reducedPhaseDomain Γ₁ Γ₂ C`. -/
@[expose] def reducedField (Γ₁ Γ₂ C : ℝ) (w : ℂ) : ℂ :=
  ((twoVortexVelX₁ Γ₁ Γ₂ w (reducedZ₂ Γ₁ Γ₂ C w) -
      twoVortexVelX₂ Γ₁ Γ₂ w (reducedZ₂ Γ₁ Γ₂ C w) : ℝ) : ℂ) +
    Complex.I * ((twoVortexVelY₁ Γ₂ w (reducedZ₂ Γ₁ Γ₂ C w) : ℝ) : ℂ)

theorem reducedField_def (Γ₁ Γ₂ C : ℝ) (w : ℂ) :
    reducedField Γ₁ Γ₂ C w =
      ((twoVortexVelX₁ Γ₁ Γ₂ w (reducedZ₂ Γ₁ Γ₂ C w) -
          twoVortexVelX₂ Γ₁ Γ₂ w (reducedZ₂ Γ₁ Γ₂ C w) : ℝ) : ℂ) +
        Complex.I * ((twoVortexVelY₁ Γ₂ w (reducedZ₂ Γ₁ Γ₂ C w) : ℝ) : ℂ) := rfl

@[simp]
theorem reducedField_re (Γ₁ Γ₂ C : ℝ) (w : ℂ) :
    (reducedField Γ₁ Γ₂ C w).re =
      twoVortexVelX₁ Γ₁ Γ₂ w (reducedZ₂ Γ₁ Γ₂ C w) -
        twoVortexVelX₂ Γ₁ Γ₂ w (reducedZ₂ Γ₁ Γ₂ C w) := by
  simp [reducedField]

@[simp]
theorem reducedField_im (Γ₁ Γ₂ C : ℝ) (w : ℂ) :
    (reducedField Γ₁ Γ₂ C w).im = twoVortexVelY₁ Γ₂ w (reducedZ₂ Γ₁ Γ₂ C w) := by
  simp [reducedField]

theorem reducedPhaseDomain_iff_theta {Γ₁ Γ₂ C : ℝ} {w : ℂ} :
    w ∈ reducedPhaseDomain Γ₁ Γ₂ C ↔
      tauHalf.thetaOne ((w - reducedZ₂ Γ₁ Γ₂ C w) / 2) ≠ 0 ∧
        tauHalf.thetaTwo ((w - star (reducedZ₂ Γ₁ Γ₂ C w)) / 2) ≠ 0 := by
  rw [reducedPhaseDomain, Set.mem_ofPred_eq, nonCollidingKleinComplex_iff_theta]
  constructor
  · intro h; exact h 0 1 (by decide)
  · intro ⟨h1, h2⟩ i j hij
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    · exact ⟨h1, h2⟩
    · change tauHalf.thetaOne ((reducedZ₂ Γ₁ Γ₂ C w - w) / 2) ≠ 0 ∧
        tauHalf.thetaTwo ((reducedZ₂ Γ₁ Γ₂ C w - star w) / 2) ≠ 0
      refine ⟨?_, ?_⟩
      · rw [show (reducedZ₂ Γ₁ Γ₂ C w - w) / 2 = -((w - reducedZ₂ Γ₁ Γ₂ C w) / 2) by ring,
          UpperHalfPlane.thetaOne_neg, neg_ne_zero]
        exact h1
      · have hconj := UpperHalfPlane.thetaTwo_conj_of_re_eq_zero re_tauHalf
          ((w - star (reducedZ₂ Γ₁ Γ₂ C w)) / 2)
        have hst : star ((w - star (reducedZ₂ Γ₁ Γ₂ C w)) / 2) =
            -((reducedZ₂ Γ₁ Γ₂ C w - star w) / 2) := by
          simp only [Complex.star_def, map_div₀, map_sub, starRingEnd_self_apply, map_ofNat]
          ring
        rw [hst, UpperHalfPlane.thetaTwo_neg] at hconj
        intro h0
        have hs : star (tauHalf.thetaTwo ((w - star (reducedZ₂ Γ₁ Γ₂ C w)) / 2)) = 0 := by
          rw [hconj, h0]
        exact h2 (star_eq_zero.mp hs)

private lemma analyticAt_half_c {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {w : E} (hf : AnalyticAt ℝ f w) :
    AnalyticAt ℝ (fun u ↦ f u / 2) w := by
  have hfun : (fun u ↦ f u / 2) = fun u ↦ (1 / 2 : ℂ) * f u := by ext u; ring
  rw [hfun]
  exact analyticAt_const.mul hf

private lemma analyticAt_reducedZ₂ (Γ₁ Γ₂ C : ℝ) (w : ℂ) :
    AnalyticAt ℝ (reducedZ₂ Γ₁ Γ₂ C) w := by
  have hfun : (fun u : ℂ ↦ (C - Γ₁ * Complex.imCLM u) / Γ₂) =
      fun u : ℂ ↦ Γ₂⁻¹ * (C - Γ₁ * Complex.imCLM u) := by
    ext u; rw [div_eq_mul_inv, mul_comm]
  have hy2 : AnalyticAt ℝ (fun u : ℂ ↦ (C - Γ₁ * Complex.imCLM u) / Γ₂) w := by
    rw [hfun]
    exact analyticAt_const.mul
      (analyticAt_const.sub (analyticAt_const.mul (Complex.imCLM.analyticAt w)))
  exact analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp hy2)

/-- Openness of `reducedPhaseDomain Γ₁ Γ₂ C` in $\mathbb{C}$ (requires $\Gamma_2 \neq 0$). -/
theorem isOpen_reducedPhaseDomain (Γ₁ Γ₂ C : ℝ) (_hΓ₂ : Γ₂ ≠ 0) :
    IsOpen (reducedPhaseDomain Γ₁ Γ₂ C) := by
  have hsub : reducedPhaseDomain Γ₁ Γ₂ C =
      (fun w : ℂ ↦ tauHalf.thetaOne ((w - reducedZ₂ Γ₁ Γ₂ C w) / 2)) ⁻¹' {0}ᶜ ∩
        (fun w : ℂ ↦ tauHalf.thetaTwo ((w - star (reducedZ₂ Γ₁ Γ₂ C w)) / 2)) ⁻¹' {0}ᶜ := by
    ext w; simp [reducedPhaseDomain_iff_theta]
  rw [hsub]
  have hc1 : Continuous (fun w : ℂ ↦ tauHalf.thetaOne ((w - reducedZ₂ Γ₁ Γ₂ C w) / 2)) :=
    (UpperHalfPlane.differentiable_thetaOne tauHalf).continuous.comp
      ((continuous_id.sub (continuous_iff_continuousAt.mpr fun w ↦
        (analyticAt_reducedZ₂ Γ₁ Γ₂ C w).continuousAt)).div_const 2)
  have hc2 : Continuous
      (fun w : ℂ ↦ tauHalf.thetaTwo ((w - star (reducedZ₂ Γ₁ Γ₂ C w)) / 2)) :=
    (UpperHalfPlane.differentiable_thetaTwo tauHalf).continuous.comp
      ((continuous_id.sub (continuous_star.comp (continuous_iff_continuousAt.mpr fun w ↦
        (analyticAt_reducedZ₂ Γ₁ Γ₂ C w).continuousAt))).div_const 2)
  exact (isClosed_singleton.isOpen_compl.preimage hc1).inter
    (isClosed_singleton.isOpen_compl.preimage hc2)

private lemma analyticAt_logDeriv_entire_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) {L : E → ℂ} {w : E}
    (hL : AnalyticAt ℝ L w) (hf0 : f (L w) ≠ 0) :
    AnalyticAt ℝ (fun u ↦ logDeriv f (L u)) w := by
  have hfun : (fun u ↦ logDeriv f (L u)) = fun u ↦ deriv f (L u) / f (L u) :=
    funext fun u ↦ logDeriv_apply f (L u)
  rw [hfun]
  have hf_an : AnalyticAt ℝ f (L w) := (hf.analyticAt (L w)).restrictScalars
  have hfd_an : AnalyticAt ℝ (deriv f) (L w) := (hf.analyticAt (L w)).deriv.restrictScalars
  exact (hfd_an.comp hL).div (hf_an.comp hL) hf0

private lemma analyticAt_oneVortexVelX (Γ y : ℝ) : AnalyticAt ℝ (oneVortexVelX Γ) y := by
  have hfun : oneVortexVelX Γ =
      fun s : ℝ ↦ (Γ / (2 * π)) * (logDeriv tauTwo.thetaFour (2 * (s : ℂ))).re :=
    funext (oneVortexVelX_eq_thetaFour Γ)
  rw [hfun]
  have hL : AnalyticAt ℝ (fun s : ℝ ↦ (2 : ℂ) * Complex.ofRealCLM s) y :=
    analyticAt_const.mul (Complex.ofRealCLM.analyticAt y)
  have hne : tauTwo.thetaFour (2 * (y : ℂ)) ≠ 0 := by
    rw [show (2 : ℂ) * (y : ℂ) = ((2 * y : ℝ) : ℂ) by push_cast; ring]
    intro h0
    exact (UpperHalfPlane.thetaFour_real_pos (t := 2) (by norm_num) (2 * y)).1.ne' (by
      rw [show UpperHalfPlane.imagAxis 2 (by norm_num) = tauTwo from rfl, h0]; simp)
  exact analyticAt_const.mul ((Complex.reCLM.analyticAt _).comp
    (analyticAt_logDeriv_entire_comp (UpperHalfPlane.differentiable_thetaFour tauTwo) hL hne))

private lemma analyticAt_velX₂_reduced (Γ₁ Γ₂ C : ℝ) {w : ℂ}
    (hw : w ∈ reducedPhaseDomain Γ₁ Γ₂ C) :
    AnalyticAt ℝ (fun u ↦ twoVortexVelX₂ Γ₁ Γ₂ u (reducedZ₂ Γ₁ Γ₂ C u)) w := by
  obtain ⟨hne1, hne2⟩ := reducedPhaseDomain_iff_theta.mp hw
  have hz2 : AnalyticAt ℝ (reducedZ₂ Γ₁ Γ₂ C) w := analyticAt_reducedZ₂ Γ₁ Γ₂ C w
  have hne1' : tauHalf.thetaOne ((reducedZ₂ Γ₁ Γ₂ C w - w) / 2) ≠ 0 := by
    rw [show (reducedZ₂ Γ₁ Γ₂ C w - w) / 2 = -((w - reducedZ₂ Γ₁ Γ₂ C w) / 2) by ring,
      UpperHalfPlane.thetaOne_neg, neg_ne_zero]
    exact hne1
  have hne2' : tauHalf.thetaTwo ((reducedZ₂ Γ₁ Γ₂ C w - star w) / 2) ≠ 0 := by
    have hc := UpperHalfPlane.thetaTwo_conj_of_re_eq_zero re_tauHalf
      ((w - star (reducedZ₂ Γ₁ Γ₂ C w)) / 2)
    have hst : star ((w - star (reducedZ₂ Γ₁ Γ₂ C w)) / 2) =
        -((reducedZ₂ Γ₁ Γ₂ C w - star w) / 2) := by
      simp only [Complex.star_def, map_div₀, map_sub, starRingEnd_self_apply, map_ofNat]; ring
    rw [hst, UpperHalfPlane.thetaTwo_neg] at hc
    intro h0
    have hs : star (tauHalf.thetaTwo ((w - star (reducedZ₂ Γ₁ Γ₂ C w)) / 2)) = 0 := by
      rw [hc, h0]
    exact hne2 (star_eq_zero.mp hs)
  have hld1' := analyticAt_logDeriv_entire_comp (UpperHalfPlane.differentiable_thetaOne tauHalf)
    (analyticAt_half_c (hz2.sub analyticAt_id)) hne1'
  have hld2' := analyticAt_logDeriv_entire_comp (UpperHalfPlane.differentiable_thetaTwo tauHalf)
    (analyticAt_half_c (hz2.sub ((Complex.conjCLE : ℂ →L[ℝ] ℂ).analyticAt _))) hne2'
  have hy1 : AnalyticAt ℝ (fun u : ℂ ↦ (u : ℂ).im) w := Complex.imCLM.analyticAt w
  have hy2 : AnalyticAt ℝ (fun u ↦ (reducedZ₂ Γ₁ Γ₂ C u).im) w :=
    (Complex.imCLM.analyticAt _).comp hz2
  have hv1 : AnalyticAt ℝ (fun u ↦ oneVortexVelX Γ₂ (reducedZ₂ Γ₁ Γ₂ C u).im) w :=
    AnalyticAt.comp (g := oneVortexVelX Γ₂) (f := fun u ↦ (reducedZ₂ Γ₁ Γ₂ C u).im)
      (analyticAt_oneVortexVelX Γ₂ (reducedZ₂ Γ₁ Γ₂ C w).im) hy2
  exact (((analyticAt_const.mul (((Complex.imCLM.analyticAt _).comp hld1').sub
    ((Complex.imCLM.analyticAt _).comp hld2'))).sub (analyticAt_const.mul hy1)).add hv1)

/-- Real-analyticity of `reducedField Γ₁ Γ₂ C` on `reducedPhaseDomain Γ₁ Γ₂ C`
(requires $\Gamma_2 \neq 0$). -/
theorem analyticOnNhd_reducedField (Γ₁ Γ₂ C : ℝ) (_hΓ₂ : Γ₂ ≠ 0) :
    AnalyticOnNhd ℝ (reducedField Γ₁ Γ₂ C) (reducedPhaseDomain Γ₁ Γ₂ C) := by
  intro w hw
  obtain ⟨hne1, hne2⟩ := reducedPhaseDomain_iff_theta.mp hw
  have hz2 : AnalyticAt ℝ (reducedZ₂ Γ₁ Γ₂ C) w := analyticAt_reducedZ₂ Γ₁ Γ₂ C w
  have hld1 := analyticAt_logDeriv_entire_comp (UpperHalfPlane.differentiable_thetaOne tauHalf)
    (analyticAt_half_c (analyticAt_id.sub hz2)) hne1
  have hld2 := analyticAt_logDeriv_entire_comp (UpperHalfPlane.differentiable_thetaTwo tauHalf)
    (analyticAt_half_c (analyticAt_id.sub ((Complex.conjCLE : ℂ →L[ℝ] ℂ).analyticAt _ |>.comp hz2)))
    hne2
  have hy1 : AnalyticAt ℝ (fun u : ℂ ↦ (u : ℂ).im) w := Complex.imCLM.analyticAt w
  have hy2 : AnalyticAt ℝ (fun u ↦ (reducedZ₂ Γ₁ Γ₂ C u).im) w :=
    (Complex.imCLM.analyticAt _).comp hz2
  have hvx1 : AnalyticAt ℝ (fun u ↦ twoVortexVelX₁ Γ₁ Γ₂ u (reducedZ₂ Γ₁ Γ₂ C u)) w :=
    (((analyticAt_const.mul (((Complex.imCLM.analyticAt _).comp hld1).sub
      ((Complex.imCLM.analyticAt _).comp hld2))).sub (analyticAt_const.mul hy2)).add
      ((analyticAt_oneVortexVelX Γ₁ w.im).comp hy1))
  have hvx2 := analyticAt_velX₂_reduced Γ₁ Γ₂ C hw
  have hvy1 : AnalyticAt ℝ (fun u ↦ twoVortexVelY₁ Γ₂ u (reducedZ₂ Γ₁ Γ₂ C u)) w :=
    analyticAt_const.mul (((Complex.reCLM.analyticAt _).comp hld1).sub
      ((Complex.reCLM.analyticAt _).comp hld2))
  exact ((Complex.ofRealCLM.analyticAt _).comp (hvx1.sub hvx2)).add
    (analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp hvy1))

/-- $C^1$-smoothness of `reducedField Γ₁ Γ₂ C` on `reducedPhaseDomain Γ₁ Γ₂ C`
(requires $\Gamma_2 \neq 0$). -/
theorem contDiffOn_reducedField (Γ₁ Γ₂ C : ℝ) (hΓ₂ : Γ₂ ≠ 0) :
    ContDiffOn ℝ 1 (reducedField Γ₁ Γ₂ C) (reducedPhaseDomain Γ₁ Γ₂ C) :=
  (analyticOnNhd_reducedField Γ₁ Γ₂ C hΓ₂).contDiffOn_of_completeSpace

/-- Lift of a forward reduced ODE solution `γ : ℝ → ℂ` on `Ici 0` inside
`reducedPhaseDomain Γ₁ Γ₂ C` to a full `TwoVortexODESolution Γ₁ Γ₂ (Ici 0)` with
$C = \Gamma_1 y_1 + \Gamma_2 y_2$. -/
theorem twoVortexODESolution_of_reduced {Γ₁ Γ₂ C : ℝ} (hΓ₂ : Γ₂ ≠ 0) {γ : ℝ → ℂ}
    (hγ : ∀ t ∈ Set.Ici (0 : ℝ),
      γ t ∈ reducedPhaseDomain Γ₁ Γ₂ C ∧ HasDerivAt γ (reducedField Γ₁ Γ₂ C (γ t)) t)
    (x₂₀ : ℝ) :
    ∃ S : TwoVortexODESolution Γ₁ Γ₂ (Set.Ici 0),
      (∀ t ∈ Set.Ici (0 : ℝ), S.y₁ t = (γ t).im ∧ S.y₂ t = (C - Γ₁ * (γ t).im) / Γ₂ ∧
        S.xi t = (γ t).re) ∧ S.x₂ 0 = x₂₀ := by
  let F : ℝ → ℝ := fun s ↦ twoVortexVelX₂ Γ₁ Γ₂ (γ s) (reducedZ₂ Γ₁ Γ₂ C (γ s))
  let F_ext : ℝ → ℝ := fun s ↦ F (max s 0)
  have hγ_cont : ContinuousOn γ (Set.Ici 0) := fun t ht ↦
    (hγ t ht).2.continuousAt.continuousWithinAt
  have hF_dom : ContinuousOn (fun w ↦ twoVortexVelX₂ Γ₁ Γ₂ w (reducedZ₂ Γ₁ Γ₂ C w))
      (reducedPhaseDomain Γ₁ Γ₂ C) := fun w hw ↦
    (analyticAt_velX₂_reduced Γ₁ Γ₂ C hw).continuousAt.continuousWithinAt
  have hF_Ici : ContinuousOn F (Set.Ici 0) :=
    hF_dom.comp hγ_cont fun t ht ↦ (hγ t ht).1
  have hF_ext : Continuous F_ext :=
    hF_Ici.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
  let x₂ : ℝ → ℝ := fun t ↦ x₂₀ + ∫ s in (0 : ℝ)..t, F_ext s
  let x₁ : ℝ → ℝ := fun t ↦ (γ t).re + x₂ t
  let y₁ : ℝ → ℝ := fun t ↦ (γ t).im
  let y₂ : ℝ → ℝ := fun t ↦ (C - Γ₁ * (γ t).im) / Γ₂
  have hx₂_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt x₂ (F t) t := fun t ht ↦ by
    have hd := (hF_ext.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add x₂₀
    have hmax : F_ext t = F t := by dsimp only [F_ext]; rw [max_eq_left ht]
    rwa [hmax] at hd
  have hz_eq : ∀ t : ℝ,
      ((x₁ t : ℂ) + Complex.I * y₁ t) = γ t + (x₂ t : ℂ) ∧
        ((x₂ t : ℂ) + Complex.I * y₂ t) = reducedZ₂ Γ₁ Γ₂ C (γ t) + (x₂ t : ℂ) := fun t ↦ by
    constructor
    · apply Complex.ext <;> simp [x₁, y₁]
    · apply Complex.ext <;> simp [y₂, reducedZ₂]
  refine ⟨⟨x₁, y₁, x₂, y₂, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_,
      fun t ht ↦ ?_⟩, fun t _ ↦ ⟨rfl, rfl, by simp [TwoVortexODESolution.xi, x₁]⟩,
    by simp [x₂]⟩
  · have hnc := (hγ t ht).1
    rw [reducedPhaseDomain, Set.mem_ofPred_eq] at hnc
    have harr : ![((x₁ t : ℂ) + Complex.I * y₁ t), ((x₂ t : ℂ) + Complex.I * y₂ t)] =
        fun k : Fin 2 ↦ ![γ t, reducedZ₂ Γ₁ Γ₂ C (γ t)] k + (x₂ t : ℝ) := by
      ext k; fin_cases k <;> simp [(hz_eq t).1, (hz_eq t).2]
    simpa [harr] using nonCollidingKleinComplex_xShift hnc (x₂ t)
  · rw [(hz_eq t).1, (hz_eq t).2, twoVortexVelX₁_add_real]
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hγ t ht).2
    have hdr := hre.add (hx₂_deriv t ht)
    refine hdr.congr_deriv ?_
    dsimp only [F, reducedField]; simp
  · rw [(hz_eq t).1, (hz_eq t).2, twoVortexVelY₁_add_real]
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hγ t ht).2
    refine him.congr_deriv ?_
    dsimp only [reducedField]; simp
  · rw [(hz_eq t).1, (hz_eq t).2, twoVortexVelX₂_add_real]
    exact hx₂_deriv t ht
  · rw [(hz_eq t).1, (hz_eq t).2, twoVortexVelY₂_add_real]
    have hy1d : HasDerivAt y₁ (twoVortexVelY₁ Γ₂ (γ t) (reducedZ₂ Γ₁ Γ₂ C (γ t))) t := by
      have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hγ t ht).2
      refine him.congr_deriv ?_
      dsimp only [reducedField]; simp
    have hy2d : HasDerivAt y₂
        (-(Γ₁ / Γ₂) * twoVortexVelY₁ Γ₂ (γ t) (reducedZ₂ Γ₁ Γ₂ C (γ t))) t := by
      have hd := ((hy1d.const_mul Γ₁).const_sub C).div_const Γ₂
      refine hd.congr_deriv ?_
      ring
    have hsum := sum_mul_vortexVelY_eq_zero ![Γ₁, Γ₂] ![γ t, reducedZ₂ Γ₁ Γ₂ C (γ t)]
    rw [Fin.sum_univ_two, ← twoVortexVelY₁_eq_vortexVelY Γ₁ Γ₂,
      ← twoVortexVelY₂_eq_vortexVelY Γ₁ Γ₂] at hsum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
    have heq : twoVortexVelY₂ Γ₁ (γ t) (reducedZ₂ Γ₁ Γ₂ C (γ t)) =
        -(Γ₁ / Γ₂) * twoVortexVelY₁ Γ₂ (γ t) (reducedZ₂ Γ₁ Γ₂ C (γ t)) := by
      have hmul : Γ₂ * twoVortexVelY₂ Γ₁ (γ t) (reducedZ₂ Γ₁ Γ₂ C (γ t)) =
          Γ₂ * (-(Γ₁ / Γ₂) * twoVortexVelY₁ Γ₂ (γ t) (reducedZ₂ Γ₁ Γ₂ C (γ t))) := by
        field_simp [hΓ₂]; linarith
      exact mul_left_cancel₀ hΓ₂ hmul
    rwa [heq]

/-! ### 3. Region I/II Logarithmic Singularity Decomposition & Blowup (Lemma 5.2 / Theorem 5.3) -/

/-- Shear-rescaled coordinate isomorphism $\zeta = X + i Y \mapsto X + i (Y / \alpha)$
diagonalizing the singular argument near $\xi = 0, \pm\pi$ in Regions I and II. -/
@[expose] def shearEquiv (α : ℝ) (hα : α ≠ 0) : ℂ ≃L[ℝ] ℂ where
  toFun ζ := (ζ.re : ℂ) + Complex.I * ((ζ.im / α : ℝ) : ℂ)
  invFun w := (w.re : ℂ) + Complex.I * ((α * w.im : ℝ) : ℂ)
  map_add' x y := by apply Complex.ext <;> simp [add_div, mul_add]
  map_smul' r x := by
    apply Complex.ext
    · simp
    · simp; ring
  left_inv ζ := by
    apply Complex.ext
    · simp
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, zero_add]
      exact mul_div_cancel₀ _ hα
  right_inv w := by
    apply Complex.ext
    · simp
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, zero_add]
      exact mul_div_cancel_left₀ _ hα
  continuous_toFun := (Complex.ofRealCLM.continuous.comp Complex.reCLM.continuous).add
    (continuous_const.mul (Complex.ofRealCLM.continuous.comp
      (Complex.imCLM.continuous.div_const α)))
  continuous_invFun := (Complex.ofRealCLM.continuous.comp Complex.reCLM.continuous).add
    (continuous_const.mul (Complex.ofRealCLM.continuous.comp
      (continuous_const.mul Complex.imCLM.continuous)))

@[simp]
theorem shearEquiv_re (α : ℝ) (hα : α ≠ 0) (ζ : ℂ) : (shearEquiv α hα ζ).re = ζ.re := by
  simp [shearEquiv]

@[simp]
theorem shearEquiv_im (α : ℝ) (hα : α ≠ 0) (ζ : ℂ) : (shearEquiv α hα ζ).im = ζ.im / α := by
  simp [shearEquiv]

@[simp]
theorem shearEquiv_symm_re (α : ℝ) (hα : α ≠ 0) (w : ℂ) :
    ((shearEquiv α hα).symm w).re = w.re := by
  change (((w.re : ℝ) : ℂ) + Complex.I * ((α * w.im : ℝ) : ℂ)).re = w.re
  simp

@[simp]
theorem shearEquiv_symm_im (α : ℝ) (hα : α ≠ 0) (w : ℂ) :
    ((shearEquiv α hα).symm w).im = α * w.im := by
  change (((w.re : ℝ) : ℂ) + Complex.I * ((α * w.im : ℝ) : ℂ)).im = α * w.im
  simp

private lemma thetaOne_add_int_mul_pi_mul_tau_factor (τ : ℍ) (k : ℤ) :
    ∃ c a : ℂ, c ≠ 0 ∧ ∀ z : ℂ,
      τ.thetaOne (z + (k : ℂ) * π * (τ : ℂ)) = c * cexp (a * z) * τ.thetaOne z := by
  induction k using Int.induction_on with
  | zero => exact ⟨1, 0, one_ne_zero, fun z ↦ by simp⟩
  | succ m ih =>
    obtain ⟨c, a, hc, hrec⟩ := ih
    refine ⟨-c * cexp (-2 * Complex.I * ((m : ℂ) * π * (τ : ℂ)) - (π : ℂ) * Complex.I * (τ : ℂ)),
      a - 2 * Complex.I, mul_ne_zero (neg_ne_zero.mpr hc) (Complex.exp_ne_zero _), fun z ↦ ?_⟩
    have hshift : z + ((m + 1 : ℤ) : ℂ) * π * (τ : ℂ) =
        (z + ((m : ℤ) : ℂ) * π * (τ : ℂ)) + (π : ℂ) * (τ : ℂ) := by push_cast; ring
    rw [hshift, UpperHalfPlane.thetaOne_add_pi_mul_tau, hrec z]
    have hexp : cexp (-2 * Complex.I * (z + ((m : ℤ) : ℂ) * π * (τ : ℂ)) -
        (π : ℂ) * Complex.I * (τ : ℂ)) * cexp (a * z) =
        cexp (-2 * Complex.I * ((m : ℂ) * π * (τ : ℂ)) - (π : ℂ) * Complex.I * (τ : ℂ)) *
          cexp ((a - 2 * Complex.I) * z) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    calc -cexp (-2 * Complex.I * (z + ((m : ℤ) : ℂ) * π * (τ : ℂ)) -
            (π : ℂ) * Complex.I * (τ : ℂ)) * (c * cexp (a * z) * τ.thetaOne z)
        = -c * (cexp (-2 * Complex.I * (z + ((m : ℤ) : ℂ) * π * (τ : ℂ)) -
            (π : ℂ) * Complex.I * (τ : ℂ)) * cexp (a * z)) * τ.thetaOne z := by ring
      _ = (-c * cexp (-2 * Complex.I * ((m : ℂ) * π * (τ : ℂ)) -
            (π : ℂ) * Complex.I * (τ : ℂ))) * cexp ((a - 2 * Complex.I) * z) *
            τ.thetaOne z := by rw [hexp]; ring
  | pred m ih =>
    obtain ⟨c, a, hc, hrec⟩ := ih
    let k : ℤ := -(m : ℤ) - 1
    refine ⟨-c * cexp (2 * Complex.I * ((k : ℂ) * π * (τ : ℂ)) + (π : ℂ) * Complex.I * (τ : ℂ)),
      a + 2 * Complex.I, mul_ne_zero (neg_ne_zero.mpr hc) (Complex.exp_ne_zero _), fun z ↦ ?_⟩
    have hstep := UpperHalfPlane.thetaOne_add_pi_mul_tau τ (z + (k : ℂ) * π * (τ : ℂ))
    rw [show (z + (k : ℂ) * π * (τ : ℂ)) + (π : ℂ) * (τ : ℂ) =
        z + ((-(m : ℤ) : ℤ) : ℂ) * π * (τ : ℂ) by dsimp only [k]; push_cast; ring,
      hrec z] at hstep
    have heq := congrArg
      (· * (-cexp (2 * Complex.I * (z + (k : ℂ) * π * (τ : ℂ)) + (π : ℂ) * Complex.I * (τ : ℂ))))
      hstep.symm
    have hmul1 : -cexp (-2 * Complex.I * (z + (k : ℂ) * π * (τ : ℂ)) -
        (π : ℂ) * Complex.I * (τ : ℂ)) * τ.thetaOne (z + (k : ℂ) * π * (τ : ℂ)) *
        (-cexp (2 * Complex.I * (z + (k : ℂ) * π * (τ : ℂ)) + (π : ℂ) * Complex.I * (τ : ℂ))) =
        τ.thetaOne (z + (k : ℂ) * π * (τ : ℂ)) := by
      have hexp : cexp (-2 * Complex.I * (z + (k : ℂ) * π * (τ : ℂ)) -
          (π : ℂ) * Complex.I * (τ : ℂ)) *
          cexp (2 * Complex.I * (z + (k : ℂ) * π * (τ : ℂ)) +
            (π : ℂ) * Complex.I * (τ : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      calc -cexp (-2 * Complex.I * (z + (k : ℂ) * π * (τ : ℂ)) -
              (π : ℂ) * Complex.I * (τ : ℂ)) * τ.thetaOne (z + (k : ℂ) * π * (τ : ℂ)) *
            (-cexp (2 * Complex.I * (z + (k : ℂ) * π * (τ : ℂ)) +
              (π : ℂ) * Complex.I * (τ : ℂ)))
          = (cexp (-2 * Complex.I * (z + (k : ℂ) * π * (τ : ℂ)) -
              (π : ℂ) * Complex.I * (τ : ℂ)) *
              cexp (2 * Complex.I * (z + (k : ℂ) * π * (τ : ℂ)) +
                (π : ℂ) * Complex.I * (τ : ℂ))) *
            τ.thetaOne (z + (k : ℂ) * π * (τ : ℂ)) := by ring
        _ = τ.thetaOne (z + (k : ℂ) * π * (τ : ℂ)) := by rw [hexp, one_mul]
    rw [hmul1] at heq
    have hexp2 : cexp (a * z) * cexp (2 * Complex.I * (z + (k : ℂ) * π * (τ : ℂ)) +
        (π : ℂ) * Complex.I * (τ : ℂ)) =
        cexp (2 * Complex.I * ((k : ℂ) * π * (τ : ℂ)) + (π : ℂ) * Complex.I * (τ : ℂ)) *
          cexp ((a + 2 * Complex.I) * z) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    calc τ.thetaOne (z + (k : ℂ) * π * (τ : ℂ))
        = c * cexp (a * z) * τ.thetaOne z *
            (-cexp (2 * Complex.I * (z + (k : ℂ) * π * (τ : ℂ)) +
              (π : ℂ) * Complex.I * (τ : ℂ))) := heq
      _ = -c * (cexp (a * z) * cexp (2 * Complex.I * (z + (k : ℂ) * π * (τ : ℂ)) +
            (π : ℂ) * Complex.I * (τ : ℂ))) * τ.thetaOne z := by ring
      _ = (-c * cexp (2 * Complex.I * ((k : ℂ) * π * (τ : ℂ)) +
            (π : ℂ) * Complex.I * (τ : ℂ))) * cexp ((a + 2 * Complex.I) * z) *
            τ.thetaOne z := by rw [hexp2]; ring

private lemma analyticAt_log_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℂ} {x : E} (hg : AnalyticAt ℝ g x) (h0 : g x ≠ 0) :
    AnalyticAt ℝ (fun u ↦ Real.log ‖g u‖) x := by
  let n₂ : E → ℝ := fun u ↦ (Complex.reCLM (g u)) ^ 2 + (Complex.imCLM (g u)) ^ 2
  have hn₂ : AnalyticAt ℝ n₂ x :=
    ((Complex.reCLM.analyticAt _ |>.comp hg).pow 2).add
      ((Complex.imCLM.analyticAt _ |>.comp hg).pow 2)
  have hpos : 0 < n₂ x := by
    have heq : n₂ x = Complex.normSq (g x) := by simp [n₂, Complex.normSq_apply, sq]
    rw [heq]
    exact Complex.normSq_pos.mpr h0
  have hlog : AnalyticAt ℝ (fun u ↦ (1 / 2 : ℝ) * Real.log (n₂ u)) x :=
    analyticAt_const.mul ((analyticAt_log hpos).comp hn₂)
  have hfun : (fun u ↦ (1 / 2 : ℝ) * Real.log (n₂ u)) = fun u ↦ Real.log ‖g u‖ := by
    ext u
    have heq : n₂ u = ‖g u‖ ^ 2 := by
      dsimp only [n₂]
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    rw [heq, Real.log_pow]; ring
  rwa [hfun] at hlog

private lemma kleinRobinTerm_analyticAt (y : ℝ) : AnalyticAt ℝ kleinRobinTerm y := by
  have hfun : kleinRobinTerm =
      fun s : ℝ ↦ Real.log ‖tauTwo.thetaFour (2 * (s : ℂ))‖ + Real.log 2 / 2 :=
    funext kleinRobinTerm_eq_thetaFour
  rw [hfun]
  have hne : tauTwo.thetaFour (2 * (y : ℂ)) ≠ 0 := by
    rw [show (2 : ℂ) * (y : ℂ) = ((2 * y : ℝ) : ℂ) by push_cast; ring]
    intro h0
    exact (UpperHalfPlane.thetaFour_real_pos (t := 2) (by norm_num) (2 * y)).1.ne' (by
      rw [show UpperHalfPlane.imagAxis 2 (by norm_num) = tauTwo from rfl, h0]; simp)
  have hth : AnalyticAt ℝ (fun s : ℝ ↦ tauTwo.thetaFour (2 * (s : ℂ))) y :=
    ((UpperHalfPlane.differentiable_thetaFour tauTwo).analyticAt _).restrictScalars.comp
      (analyticAt_const.mul (Complex.ofRealCLM.analyticAt y))
  exact (analyticAt_log_norm hth hne).add analyticAt_const

private lemma thetaOne_pi_div_two_add_imag_ne_zero (t : ℝ) :
    tauHalf.thetaOne ((π / 2 : ℂ) + Complex.I * t) ≠ 0 ∧
      tauHalf.thetaOne (-(π / 2 : ℂ) + Complex.I * t) ≠ 0 := by
  have h0 := UpperHalfPlane.thetaOne_imag_sub_pi_div_two_ne_zero re_tauHalf t
  have hneg : -(π / 2 : ℂ) + Complex.I * (t : ℂ) = Complex.I * (t : ℂ) - (π : ℂ) / 2 := by ring
  have hpos : (π / 2 : ℂ) + Complex.I * (t : ℂ) = (Complex.I * (t : ℂ) - (π : ℂ) / 2) + π := by
    ring
  rw [hneg, hpos, UpperHalfPlane.thetaOne_add_pi, neg_ne_zero]
  exact ⟨h0, h0⟩

private lemma thetaTwo_imag_ne_zero' (t : ℝ) :
    tauHalf.thetaTwo (Complex.I * (t : ℂ)) ≠ 0 := by
  rw [UpperHalfPlane.thetaTwo_def, show Complex.I * (t : ℂ) + (π : ℂ) / 2 =
    (Complex.I * (t : ℂ) - (π : ℂ) / 2) + π by ring, UpperHalfPlane.thetaOne_add_pi, neg_ne_zero]
  exact UpperHalfPlane.thetaOne_imag_sub_pi_div_two_ne_zero re_tauHalf t

/-- Exact logarithmic singularity decomposition of $s \cdot \mathcal{H}_{\mathrm{red}}$ near any
Lemma 5.2 collision point:
- Region I (`ξ₀ = 0`, `s = 1`, $y_0 = (k\pi\Gamma_2 + C)/(\Gamma_1 + \Gamma_2)$,
  $\alpha = (\Gamma_1 + \Gamma_2)/\Gamma_2 \neq 0$), or
- Region II (`ξ₀ = ±π`, `s = -1`, $y_0 = (k\pi\Gamma_2 - C)/(\Gamma_2 - \Gamma_1)$,
  $\alpha = (\Gamma_2 - \Gamma_1)/\Gamma_2 \neq 0$).
On a neighborhood `Metric.ball 0 r₀`, $s \cdot \mathcal{H}_{\mathrm{red}}(w_0 + \Phi \zeta) =
-(\Gamma_1\Gamma_2 / (2\pi)) \log\|\zeta\| + R(\zeta)$ with $R$ real-analytic and $C^1$. -/
theorem reducedHamiltonian_log_singularity_decomp {Γ₁ Γ₂ : ℝ} (hΓ₂ : Γ₂ ≠ 0) (C : ℝ) (k : ℤ)
    {ξ₀ s α y₀ : ℝ} (hα : α ≠ 0)
    (hcase : (ξ₀ = 0 ∧ s = 1 ∧ Γ₁ + Γ₂ ≠ 0 ∧ α = (Γ₁ + Γ₂) / Γ₂ ∧
        y₀ = ((k : ℝ) * π * Γ₂ + C) / (Γ₁ + Γ₂)) ∨
      ((ξ₀ = π ∨ ξ₀ = -π) ∧ s = -1 ∧ Γ₂ - Γ₁ ≠ 0 ∧ α = (Γ₂ - Γ₁) / Γ₂ ∧
        y₀ = ((k : ℝ) * π * Γ₂ - C) / (Γ₂ - Γ₁))) :
    let w₀ : ℂ := (ξ₀ : ℂ) + Complex.I * y₀
    let Φ := shearEquiv α hα
    ∃ r₀ > 0, ∃ R : ℂ → ℝ,
      AnalyticOnNhd ℝ R (Metric.ball 0 r₀) ∧
      ContDiffOn ℝ 1 R (Metric.ball 0 r₀) ∧
      ∀ ζ ∈ Metric.ball (0 : ℂ) r₀ \ {0},
        w₀ + Φ ζ ∈ reducedPhaseDomain Γ₁ Γ₂ C ∧
        s * kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C (ξ₀ + (Φ ζ).re) (y₀ + (Φ ζ).im) =
          -(Γ₁ * Γ₂ / (2 * π)) * Real.log ‖ζ‖ + R ζ := by
  intro w₀ Φ
  obtain ⟨c, a, hc_ne, hfac⟩ := thetaOne_add_int_mul_pi_mul_tau_factor tauHalf k
  let g₁ : ℂ → ℂ := fun ζ ↦ (1 / 2 : ℂ) * dslope tauHalf.thetaOne 0 (ζ / 2)
  have hg₁_an : ∀ ζ : ℂ, AnalyticAt ℝ g₁ ζ := fun ζ ↦
    analyticAt_const.mul
      ((((UpperHalfPlane.differentiable_thetaOne tauHalf).analyticAt _).dslope
        0).restrictScalars.comp (analyticAt_half_c analyticAt_id))
  have hg₁_0 : g₁ 0 ≠ 0 := by
    simp only [g₁, zero_div, dslope_same]
    exact mul_ne_zero (by norm_num) (UpperHalfPlane.deriv_thetaOne_zero_ne_zero tauHalf)
  have hθ1_slope : ∀ ζ : ℂ, tauHalf.thetaOne (ζ / 2) = ζ * g₁ ζ := fun ζ ↦ by
    have hsm := sub_smul_dslope_of_zero (UpperHalfPlane.thetaOne_zero tauHalf) (ζ / 2)
    rw [sub_zero, smul_eq_mul] at hsm
    dsimp only [g₁]; linear_combination hsm.symm
  let wfn : ℂ → ℂ := fun ζ ↦ w₀ + Φ ζ
  let L₁ : ℂ → ℂ := fun ζ ↦ (wfn ζ - reducedZ₂ Γ₁ Γ₂ C (wfn ζ)) / 2
  let L₂ : ℂ → ℂ := fun ζ ↦ (wfn ζ - star (reducedZ₂ Γ₁ Γ₂ C (wfn ζ))) / 2
  have hwfn_an : ∀ ζ : ℂ, AnalyticAt ℝ wfn ζ := fun ζ ↦
    analyticAt_const.add ((Φ : ℂ →L[ℝ] ℂ).analyticAt ζ)
  have hL1_an : ∀ ζ : ℂ, AnalyticAt ℝ L₁ ζ := fun ζ ↦
    analyticAt_half_c ((hwfn_an ζ).sub ((analyticAt_reducedZ₂ Γ₁ Γ₂ C _).comp (hwfn_an ζ)))
  have hL2_an : ∀ ζ : ℂ, AnalyticAt ℝ L₂ ζ := fun ζ ↦
    analyticAt_half_c ((hwfn_an ζ).sub
      (((Complex.conjCLE : ℂ →L[ℝ] ℂ).analyticAt _).comp
        ((analyticAt_reducedZ₂ Γ₁ Γ₂ C _).comp (hwfn_an ζ))))
  have hrob₁_an : ∀ ζ : ℂ, AnalyticAt ℝ (fun u ↦ kleinRobinTerm (wfn u).im) ζ := fun ζ ↦
    (kleinRobinTerm_analyticAt _).comp ((Complex.imCLM.analyticAt _).comp (hwfn_an ζ))
  have hrob₂_an : ∀ ζ : ℂ, AnalyticAt ℝ (fun u ↦ kleinRobinTerm (reducedZ₂ Γ₁ Γ₂ C (wfn u)).im) ζ :=
    fun ζ ↦ (kleinRobinTerm_analyticAt _).comp
      ((Complex.imCLM.analyticAt _).comp ((analyticAt_reducedZ₂ Γ₁ Γ₂ C _).comp (hwfn_an ζ)))
  have hyy_an : ∀ ζ : ℂ, AnalyticAt ℝ
      (fun u ↦ (1 / π ^ 2) * (Γ₁ * Γ₂) * ((wfn u).im * (reducedZ₂ Γ₁ Γ₂ C (wfn u)).im)) ζ :=
    fun ζ ↦ analyticAt_const.mul
      (((Complex.imCLM.analyticAt _).comp (hwfn_an ζ)).mul
        ((Complex.imCLM.analyticAt _).comp ((analyticAt_reducedZ₂ Γ₁ Γ₂ C _).comp (hwfn_an ζ))))
  have hk_tau_re : ((k : ℂ) * π * (tauHalf : ℂ)).re = 0 := by
    rw [coe_tauHalf]
    have hz : (k : ℂ) * π * (Complex.I * (1 / 2 : ℝ)) =
        Complex.I * (((k : ℝ) * π / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hz]; simp
  have hk_tau_im : ((k : ℂ) * π * (tauHalf : ℂ)).im = (k : ℝ) * π / 2 := by
    rw [coe_tauHalf]
    have hz : (k : ℂ) * π * (Complex.I * (1 / 2 : ℝ)) =
        Complex.I * (((k : ℝ) * π / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hz]; simp
  have hdiv2 : ∀ z : ℂ, (z / 2).im = z.im / 2 := fun z ↦ by
    rw [show (z / 2 : ℂ) = z / ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]
  rcases hcase with ⟨rfl, rfl, hsum, hα_eq, hy₀_eq⟩ |
      ⟨hξ, rfl, hdiff, hα_eq, hy₀_eq⟩
  · have hL1_eq : ∀ ζ : ℂ, L₁ ζ = ζ / 2 + (k : ℂ) * π * (tauHalf : ℂ) := fun ζ ↦ by
      have hy0_rel : y₀ - (C - Γ₁ * y₀) / Γ₂ = (k : ℝ) * π := by
        have hmul : (Γ₁ + Γ₂) * y₀ = (k : ℝ) * π * Γ₂ + C := by
          rw [hy₀_eq, mul_div_cancel₀ _ hsum]
        field_simp [hΓ₂]; linarith
      apply Complex.ext
      · simp [L₁, wfn, w₀, Φ, reducedZ₂]
      · dsimp only [L₁, wfn, w₀, Φ, reducedZ₂]
        rw [hdiv2, Complex.add_im (ζ / 2), hdiv2, hk_tau_im]
        simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, shearEquiv_im,
          zero_mul, one_mul, zero_add]
        have heq_im : (y₀ + ζ.im / α - (C - Γ₁ * (y₀ + ζ.im / α)) / Γ₂) / 2 =
            ζ.im / 2 + (k : ℝ) * π / 2 := by
          rw [← hy0_rel, hα_eq]
          field_simp [hΓ₂, hsum]; ring
        linarith
    let F : ℂ → ℂ := fun ζ ↦ c * cexp (a * (ζ / 2)) * g₁ ζ
    have hF_an : ∀ ζ : ℂ, AnalyticAt ℝ F ζ := fun ζ ↦
      (analyticAt_const.mul ((Complex.differentiable_exp.analyticAt _).restrictScalars.comp
        (analyticAt_const.mul (analyticAt_half_c analyticAt_id)))).mul (hg₁_an ζ)
    have hF_0 : F 0 ≠ 0 := by
      simp only [F, zero_div, mul_zero, Complex.exp_zero, mul_one]
      exact mul_ne_zero hc_ne hg₁_0
    have hF_eq : ∀ ζ : ℂ, tauHalf.thetaOne (L₁ ζ) = F ζ * ζ := fun ζ ↦ by
      rw [hL1_eq ζ, hfac (ζ / 2), hθ1_slope ζ]
      simp only [F]; ring
    have hL2_0 : tauHalf.thetaTwo (L₂ 0) ≠ 0 := by
      have harg : L₂ 0 = Complex.I * (((y₀ + (C - Γ₁ * y₀) / Γ₂) / 2 : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [L₂, wfn, w₀, Φ, reducedZ₂]
        · simp [L₂, wfn, w₀, Φ, reducedZ₂]
      rw [harg]
      exact thetaTwo_imag_ne_zero' _
    have hθ2_an : ∀ ζ : ℂ, AnalyticAt ℝ (fun u ↦ tauHalf.thetaTwo (L₂ u)) ζ := fun ζ ↦
      ((UpperHalfPlane.differentiable_thetaTwo tauHalf).analyticAt _).restrictScalars.comp
        (hL2_an ζ)
    have hnhd : ∀ᶠ ζ in 𝓝 (0 : ℂ), F ζ ≠ 0 ∧ tauHalf.thetaTwo (L₂ ζ) ≠ 0 :=
      ((hF_an 0).continuousAt.eventually_ne hF_0).and
        ((hθ2_an 0).continuousAt.eventually_ne hL2_0)
    obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.mp hnhd
    let R : ℂ → ℝ := fun ζ ↦
      -(1 / (2 * π)) * (Γ₁ * Γ₂) * Real.log ‖F ζ‖ +
        (1 / (2 * π)) * (Γ₁ * Γ₂) * Real.log ‖tauHalf.thetaTwo (L₂ ζ)‖ -
        (1 / π ^ 2) * (Γ₁ * Γ₂) * ((wfn ζ).im * (reducedZ₂ Γ₁ Γ₂ C (wfn ζ)).im) +
        (1 / (4 * π)) * Γ₁ ^ 2 * kleinRobinTerm (wfn ζ).im +
        (1 / (4 * π)) * Γ₂ ^ 2 * kleinRobinTerm (reducedZ₂ Γ₁ Γ₂ C (wfn ζ)).im
    have hR_an : AnalyticOnNhd ℝ R (Metric.ball 0 r₀) := fun ζ hζ ↦ by
      have hne := hball (by simpa [Metric.mem_ball] using hζ)
      exact (((((analyticAt_const.mul (analyticAt_log_norm (hF_an ζ) hne.1)).add
        (analyticAt_const.mul (analyticAt_log_norm (hθ2_an ζ) hne.2))).sub
        (hyy_an ζ)).add (analyticAt_const.mul (hrob₁_an ζ))).add
        (analyticAt_const.mul (hrob₂_an ζ)))
    refine ⟨r₀, hr₀, R, hR_an, hR_an.contDiffOn_of_completeSpace, fun ζ ⟨hζ_ball, hζ0⟩ ↦ ?_⟩
    have hne := hball (by simpa [Metric.mem_ball] using hζ_ball)
    have him1 : (wfn ζ).im = y₀ + (Φ ζ).im := by simp [wfn, w₀]
    refine ⟨?_, ?_⟩
    · change wfn ζ ∈ reducedPhaseDomain Γ₁ Γ₂ C
      rw [reducedPhaseDomain_iff_theta]
      refine ⟨?_, hne.2⟩
      change tauHalf.thetaOne (L₁ ζ) ≠ 0
      rw [hF_eq ζ]
      exact mul_ne_zero hne.1 hζ0
    · simp only [one_mul, kleinTwoVortexReducedHamiltonian_def, kleinTwoVortexHamiltonian_def]
      have hsub1 :
          ((((0 : ℝ) + (Φ ζ).re : ℝ) : ℂ) + Complex.I * ((y₀ + (Φ ζ).im : ℝ) : ℂ) -
            Complex.I * (((C : ℂ) - (Γ₁ : ℂ) * ((y₀ + (Φ ζ).im : ℝ) : ℂ)) / (Γ₂ : ℂ))) / 2 =
          L₁ ζ := by
        dsimp only [L₁, wfn, w₀, reducedZ₂]; apply Complex.ext <;> simp
      have hsub2 :
          ((((0 : ℝ) + (Φ ζ).re : ℝ) : ℂ) + Complex.I * ((y₀ + (Φ ζ).im : ℝ) : ℂ) -
            star (Complex.I * (((C : ℂ) - (Γ₁ : ℂ) * ((y₀ + (Φ ζ).im : ℝ) : ℂ)) / (Γ₂ : ℂ)))) /
            2 = L₂ ζ := by
        dsimp only [L₂, wfn, w₀, reducedZ₂]; apply Complex.ext <;> simp
      have him_a : (((0 : ℝ) + (Φ ζ).re : ℝ) : ℂ).im +
          (Complex.I * ((y₀ + (Φ ζ).im : ℝ) : ℂ)).im = (wfn ζ).im := by
        simp [him1]
      have him_b :
          (Complex.I * (((C : ℂ) - (Γ₁ : ℂ) * ((y₀ + (Φ ζ).im : ℝ) : ℂ)) / (Γ₂ : ℂ))).im =
          (reducedZ₂ Γ₁ Γ₂ C (wfn ζ)).im := by
        dsimp only [reducedZ₂, wfn, w₀]; simp
      rw [hsub1, hsub2]
      simp only [Complex.add_im]
      rw [him_a, him_b]
      rw [hF_eq ζ, norm_mul,
        Real.log_mul (norm_ne_zero_iff.mpr hne.1) (norm_ne_zero_iff.mpr hζ0)]
      simp_rw [← kleinRobinTerm_def]; dsimp only [R]; ring
  · have hL2_eq : ∀ ζ : ℂ, L₂ ζ = ((ξ₀ : ℂ) + ζ) / 2 + (k : ℂ) * π * (tauHalf : ℂ) := fun ζ ↦ by
      have hy0_rel : y₀ + (C - Γ₁ * y₀) / Γ₂ = (k : ℝ) * π := by
        have hmul : (Γ₂ - Γ₁) * y₀ = (k : ℝ) * π * Γ₂ - C := by
          rw [hy₀_eq, mul_div_cancel₀ _ hdiff]
        field_simp [hΓ₂]; linarith
      apply Complex.ext
      · simp [L₂, wfn, w₀, Φ, reducedZ₂]
      · dsimp only [L₂, wfn, w₀, Φ, reducedZ₂]
        rw [hdiv2, Complex.add_im ((↑ξ₀ + ζ) / 2), hdiv2, hk_tau_im]
        simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, shearEquiv_im,
          Complex.star_def, Complex.conj_im, zero_mul, one_mul, zero_add]
        have heq_im : (y₀ + ζ.im / α - -((C - Γ₁ * (y₀ + ζ.im / α)) / Γ₂)) / 2 =
            ζ.im / 2 + (k : ℝ) * π / 2 := by
          rw [← hy0_rel, hα_eq]
          field_simp [hΓ₂, hdiff]; ring
        linarith
    let σ : ℂ := if ξ₀ = π then -1 else 1
    have hσ_ne : σ ≠ 0 := by dsimp only [σ]; split_ifs <;> norm_num
    let F : ℂ → ℂ := fun ζ ↦ σ * (c * cexp (a * (ζ / 2)) * g₁ ζ)
    have hF_an : ∀ ζ : ℂ, AnalyticAt ℝ F ζ := fun ζ ↦
      analyticAt_const.mul ((analyticAt_const.mul
        ((Complex.differentiable_exp.analyticAt _).restrictScalars.comp
          (analyticAt_const.mul (analyticAt_half_c analyticAt_id)))).mul (hg₁_an ζ))
    have hF_0 : F 0 ≠ 0 := by
      simp only [F, zero_div, mul_zero, Complex.exp_zero, mul_one]
      exact mul_ne_zero hσ_ne (mul_ne_zero hc_ne hg₁_0)
    have hF_eq : ∀ ζ : ℂ, tauHalf.thetaTwo (L₂ ζ) = F ζ * ζ := fun ζ ↦ by
      rw [hL2_eq ζ, UpperHalfPlane.thetaTwo_def]
      rcases hξ with rfl | rfl
      · have hσ : σ = -1 := by simp [σ]
        rw [show ((π : ℂ) + ζ) / 2 + (k : ℂ) * π * (tauHalf : ℂ) + (π : ℂ) / 2 =
            (ζ / 2 + (k : ℂ) * π * (tauHalf : ℂ)) + π by ring,
          UpperHalfPlane.thetaOne_add_pi, hfac (ζ / 2), hθ1_slope ζ]
        simp only [F, hσ]; ring
      · have hσ : σ = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith [Real.pi_pos])
        rw [show (((-π : ℝ) : ℂ) + ζ) / 2 + (k : ℂ) * π * (tauHalf : ℂ) + (π : ℂ) / 2 =
            ζ / 2 + (k : ℂ) * π * (tauHalf : ℂ) by push_cast; ring,
          hfac (ζ / 2), hθ1_slope ζ]
        simp only [F, hσ]; ring
    have hL1_0 : tauHalf.thetaOne (L₁ 0) ≠ 0 := by
      have harg : L₁ 0 = (ξ₀ : ℂ) / 2 +
          Complex.I * (((y₀ - (C - Γ₁ * y₀) / Γ₂) / 2 : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [L₁, wfn, w₀, Φ, reducedZ₂]
        · simp [L₁, wfn, w₀, Φ, reducedZ₂]
      rw [harg]
      rcases hξ with rfl | rfl
      · simpa using (thetaOne_pi_div_two_add_imag_ne_zero ((y₀ - (C - Γ₁ * y₀) / Γ₂) / 2)).1
      · simpa [neg_div] using
          (thetaOne_pi_div_two_add_imag_ne_zero ((y₀ - (C - Γ₁ * y₀) / Γ₂) / 2)).2
    have hθ1_an : ∀ ζ : ℂ, AnalyticAt ℝ (fun u ↦ tauHalf.thetaOne (L₁ u)) ζ := fun ζ ↦
      ((UpperHalfPlane.differentiable_thetaOne tauHalf).analyticAt _).restrictScalars.comp
        (hL1_an ζ)
    have hnhd : ∀ᶠ ζ in 𝓝 (0 : ℂ), tauHalf.thetaOne (L₁ ζ) ≠ 0 ∧ F ζ ≠ 0 :=
      ((hθ1_an 0).continuousAt.eventually_ne hL1_0).and
        ((hF_an 0).continuousAt.eventually_ne hF_0)
    obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.mp hnhd
    let R : ℂ → ℝ := fun ζ ↦
      (1 / (2 * π)) * (Γ₁ * Γ₂) * Real.log ‖tauHalf.thetaOne (L₁ ζ)‖ -
        (1 / (2 * π)) * (Γ₁ * Γ₂) * Real.log ‖F ζ‖ +
        (1 / π ^ 2) * (Γ₁ * Γ₂) * ((wfn ζ).im * (reducedZ₂ Γ₁ Γ₂ C (wfn ζ)).im) -
        (1 / (4 * π)) * Γ₁ ^ 2 * kleinRobinTerm (wfn ζ).im -
        (1 / (4 * π)) * Γ₂ ^ 2 * kleinRobinTerm (reducedZ₂ Γ₁ Γ₂ C (wfn ζ)).im
    have hR_an : AnalyticOnNhd ℝ R (Metric.ball 0 r₀) := fun ζ hζ ↦ by
      have hne := hball (by simpa [Metric.mem_ball] using hζ)
      exact (((((analyticAt_const.mul (analyticAt_log_norm (hθ1_an ζ) hne.1)).sub
        (analyticAt_const.mul (analyticAt_log_norm (hF_an ζ) hne.2))).add
        (hyy_an ζ)).sub (analyticAt_const.mul (hrob₁_an ζ))).sub
        (analyticAt_const.mul (hrob₂_an ζ)))
    refine ⟨r₀, hr₀, R, hR_an, hR_an.contDiffOn_of_completeSpace, fun ζ ⟨hζ_ball, hζ0⟩ ↦ ?_⟩
    have hne := hball (by simpa [Metric.mem_ball] using hζ_ball)
    have him1 : (wfn ζ).im = y₀ + (Φ ζ).im := by simp [wfn, w₀]
    refine ⟨?_, ?_⟩
    · change wfn ζ ∈ reducedPhaseDomain Γ₁ Γ₂ C
      rw [reducedPhaseDomain_iff_theta]
      refine ⟨hne.1, ?_⟩
      change tauHalf.thetaTwo (L₂ ζ) ≠ 0
      rw [hF_eq ζ]
      exact mul_ne_zero hne.2 hζ0
    · simp only [kleinTwoVortexReducedHamiltonian_def, kleinTwoVortexHamiltonian_def]
      have hsub1 :
          (((ξ₀ + (Φ ζ).re : ℝ) : ℂ) + Complex.I * ((y₀ + (Φ ζ).im : ℝ) : ℂ) -
            Complex.I * (((C : ℂ) - (Γ₁ : ℂ) * ((y₀ + (Φ ζ).im : ℝ) : ℂ)) / (Γ₂ : ℂ))) / 2 =
          L₁ ζ := by
        dsimp only [L₁, wfn, w₀, reducedZ₂]; apply Complex.ext <;> simp
      have hsub2 :
          (((ξ₀ + (Φ ζ).re : ℝ) : ℂ) + Complex.I * ((y₀ + (Φ ζ).im : ℝ) : ℂ) -
            star (Complex.I * (((C : ℂ) - (Γ₁ : ℂ) * ((y₀ + (Φ ζ).im : ℝ) : ℂ)) / (Γ₂ : ℂ)))) /
            2 = L₂ ζ := by
        dsimp only [L₂, wfn, w₀, reducedZ₂]; apply Complex.ext <;> simp
      have him_a : ((ξ₀ + (Φ ζ).re : ℝ) : ℂ).im +
          (Complex.I * ((y₀ + (Φ ζ).im : ℝ) : ℂ)).im = (wfn ζ).im := by
        simp [him1]
      have him_b :
          (Complex.I * (((C : ℂ) - (Γ₁ : ℂ) * ((y₀ + (Φ ζ).im : ℝ) : ℂ)) / (Γ₂ : ℂ))).im =
          (reducedZ₂ Γ₁ Γ₂ C (wfn ζ)).im := by
        dsimp only [reducedZ₂, wfn, w₀]; simp
      rw [hsub1, hsub2]
      simp only [Complex.add_im]
      rw [him_a, him_b]
      rw [hF_eq ζ, norm_mul,
        Real.log_mul (norm_ne_zero_iff.mpr hne.2) (norm_ne_zero_iff.mpr hζ0)]
      simp_rw [← kleinRobinTerm_def]; dsimp only [R]; ring

/-- Region I logarithmic blowup (`Theorem 5.3`): when $\Gamma_1\Gamma_2 > 0$,
$\mathcal{H}_{\mathrm{red}} \to +\infty$ at every Region I collision singularity on $\xi = 0$. -/
theorem twoVortex_regionI_hamiltonian_tendsto_atTop {Γ₁ Γ₂ : ℝ} (hΓ₂ : Γ₂ ≠ 0)
    (hsum : Γ₁ + Γ₂ ≠ 0) (hpos : 0 < Γ₁ * Γ₂) (C : ℝ) (k : ℤ) :
    let y₀ : ℝ := ((k : ℝ) * π * Γ₂ + C) / (Γ₁ + Γ₂)
    let Φ := shearEquiv ((Γ₁ + Γ₂) / Γ₂) (div_ne_zero hsum hΓ₂)
    Filter.Tendsto
      (fun ζ : ℂ ↦ kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C (Φ ζ).re (y₀ + (Φ ζ).im))
      (𝓝[≠] 0) Filter.atTop := by
  intro y₀ Φ
  obtain ⟨r₀, hr₀, R, hR_an, _, hdecomp⟩ := reducedHamiltonian_log_singularity_decomp hΓ₂ C k
    (ξ₀ := 0) (s := 1) (y₀ := y₀) (div_ne_zero hsum hΓ₂)
    (Or.inl ⟨rfl, rfl, hsum, rfl, rfl⟩)
  have hlog : Filter.Tendsto (fun ζ : ℂ ↦ -(Γ₁ * Γ₂ / (2 * π)) * Real.log ‖ζ‖)
      (𝓝[≠] 0) Filter.atTop := by
    have hnorm : Filter.Tendsto (fun ζ : ℂ ↦ ‖ζ‖) (𝓝[≠] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_norm_zero.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun ζ hζ ↦ norm_pos_iff.mpr hζ⟩
    exact (Real.tendsto_log_nhdsGT_zero.comp hnorm).const_mul_atBot_of_neg
      (neg_neg_of_pos (div_pos hpos (by positivity)))
  have hR0 : Filter.Tendsto R (𝓝[≠] 0) (𝓝 (R 0)) :=
    (hR_an 0 (Metric.mem_ball_self hr₀)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : (fun ζ : ℂ ↦ -(Γ₁ * Γ₂ / (2 * π)) * Real.log ‖ζ‖ + R ζ) =ᶠ[𝓝[≠] 0]
      fun ζ : ℂ ↦ kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C (Φ ζ).re (y₀ + (Φ ζ).im) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hr₀),
      self_mem_nhdsWithin] with ζ hζ_ball hζ0
    have hd := (hdecomp ζ ⟨hζ_ball, hζ0⟩).2
    simpa [Φ, y₀] using hd.symm
  exact (hlog.atTop_add hR0).congr' hev

/-- Region II logarithmic trough (`Theorem 5.3`): when $\Gamma_1\Gamma_2 > 0$,
$\mathcal{H}_{\mathrm{red}} \to -\infty$ at every Region II opposite-copy collision singularity on
$\xi = \pm\pi$. -/
theorem twoVortex_regionII_hamiltonian_tendsto_atBot {Γ₁ Γ₂ : ℝ} (hΓ₂ : Γ₂ ≠ 0)
    (hdiff : Γ₂ - Γ₁ ≠ 0) (hpos : 0 < Γ₁ * Γ₂) (C : ℝ) (k : ℤ) {ξ₀ : ℝ}
    (hξ : ξ₀ = π ∨ ξ₀ = -π) :
    let y₀ : ℝ := ((k : ℝ) * π * Γ₂ - C) / (Γ₂ - Γ₁)
    let Φ := shearEquiv ((Γ₂ - Γ₁) / Γ₂) (div_ne_zero hdiff hΓ₂)
    Filter.Tendsto
      (fun ζ : ℂ ↦ kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C (ξ₀ + (Φ ζ).re) (y₀ + (Φ ζ).im))
      (𝓝[≠] 0) Filter.atBot := by
  intro y₀ Φ
  obtain ⟨r₀, hr₀, R, hR_an, _, hdecomp⟩ := reducedHamiltonian_log_singularity_decomp hΓ₂ C k
    (ξ₀ := ξ₀) (s := -1) (y₀ := y₀) (div_ne_zero hdiff hΓ₂)
    (Or.inr ⟨hξ, rfl, hdiff, rfl, rfl⟩)
  have hlog : Filter.Tendsto (fun ζ : ℂ ↦ -(Γ₁ * Γ₂ / (2 * π)) * Real.log ‖ζ‖)
      (𝓝[≠] 0) Filter.atTop := by
    have hnorm : Filter.Tendsto (fun ζ : ℂ ↦ ‖ζ‖) (𝓝[≠] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_norm_zero.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun ζ hζ ↦ norm_pos_iff.mpr hζ⟩
    exact (Real.tendsto_log_nhdsGT_zero.comp hnorm).const_mul_atBot_of_neg
      (neg_neg_of_pos (div_pos hpos (by positivity)))
  have hR0 : Filter.Tendsto R (𝓝[≠] 0) (𝓝 (R 0)) :=
    (hR_an 0 (Metric.mem_ball_self hr₀)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : (fun ζ : ℂ ↦ -(Γ₁ * Γ₂ / (2 * π)) * Real.log ‖ζ‖ + R ζ) =ᶠ[𝓝[≠] 0]
      fun ζ : ℂ ↦ -kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C (ξ₀ + (Φ ζ).re) (y₀ + (Φ ζ).im) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hr₀),
      self_mem_nhdsWithin] with ζ hζ_ball hζ0
    have hd := (hdecomp ζ ⟨hζ_ball, hζ0⟩).2
    simpa [Φ, y₀] using hd.symm
  exact Filter.tendsto_neg_atTop_iff.mp ((hlog.atTop_add hR0).congr' hev)

end Papers.arxiv_2202_06175

end
