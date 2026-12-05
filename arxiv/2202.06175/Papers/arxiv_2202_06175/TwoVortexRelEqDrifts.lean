module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nataliya A. Balabanova, "A Hamiltonian approach for point vortices on non-orientable surfaces II:
the Klein bottle", arXiv:2202.06175v1, https://arxiv.org/abs/2202.06175.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Papers.arxiv_2202_06175.TwoVortexDrifts

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# $\xi = 0$ Relative Equilibria and Nearby Nonzero Drift Integrals (Section 5)

Formalization of the $\xi = 0$ relative equilibrium family, its strictly positive-velocity witness,
and persistence of nonzero horizontal drift integrals for nearby trajectories in Section 5 of
`main.tex` (`arXiv:2202.06175v1`, Theorem 5.3, lines 1027–1044):

- `twoVortex_relEq_xi_zero_exists` and `twoVortex_relEq_xi_zero_witness`: exact $\xi = 0$ relative
  equilibria $(z_1, z_2) = (x_0 + v_0 t + i y_1, x_0 + v_0 t + i(y_1 + \pi/2))$ for $\Gamma_1 =
  \Gamma_2 = \Gamma \neq 0$, moving with $v_0 = v_1(\Gamma, y_1) + v_1(\Gamma, y_1 + \pi/4)$, and
  strictly positive velocity $v_0 > 0$ at $\Gamma = 1, y_1 = \pi/12$ ($C = 2\pi/3$).
- `twoVortex_near_relEq_nonzero_xDrift`: genuine trajectories starting and staying near any
  nonzero-velocity relative equilibrium on $\xi = 0$ (over any prescribed horizon $[0, T]$, $T > 0$)
  exhibit nonzero horizontal drift integrals $\int_0^T \dot{x}_k\,\mathrm{d}t \neq 0$.

## Main declarations

- `twoVortex_relEq_xi_zero_exists`, `oneVortexVelX_one_twelfth_pos`,
  `twoVortex_relEq_xi_zero_witness`
- `twoVortex_near_relEq_nonzero_xDrift`

## Source correspondence

- `main.tex` (`arXiv:2202.06175v1`), Section 5, Theorem 5.3
  (lines 1027–1044).

## Source discrepancies

None beyond those documented in `TwoVortexClassification.lean` and `README.md`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Topology
open scoped ComplexConjugate Real UpperHalfPlane

namespace Papers.arxiv_2202_06175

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

private lemma nonCollidingKleinComplex_imag_half_pi (y : ℝ) :
    NonCollidingKleinComplex ![Complex.I * (y : ℂ), Complex.I * ((y + π / 2 : ℝ) : ℂ)] := by
  rw [nonCollidingKleinComplex_iff]
  have him_ne : ∀ (a b : ℝ), a - b = π / 2 ∨ a - b = -(π / 2) →
      coordToTorus (Complex.I * (a : ℂ)) ≠ coordToTorus (Complex.I * (b : ℂ)) := fun a b hab h ↦ by
    rw [coordToTorus_eq_iff] at h
    obtain ⟨p, q, hpq⟩ := h
    have him : a - b = π * (q : ℝ) := by simpa using congrArg Complex.im hpq
    rcases hab with hab | hab
    · have h2 : (2 * q : ℤ) = 1 := by
        exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero (by linarith : (2 * (q : ℝ)) * π = 1 * π)
      omega
    · have h2 : (2 * q : ℤ) = -1 := by
        exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero (by linarith : (2 * (q : ℝ)) * π = -1 * π)
      omega
  have hmu_ne : ∀ (a b : ℝ),
      coordToTorus (Complex.I * (a : ℂ)) ≠ muTorus (coordToTorus (Complex.I * (b : ℂ))) :=
    fun a b h ↦ by
      rw [muTorus_coordToTorus, coordToTorus_eq_iff] at h
      obtain ⟨p, q, hpq⟩ := h
      have hre : -π = 2 * π * (p : ℝ) := by simpa [muComplex_re] using congrArg Complex.re hpq
      have h2 : (2 * p : ℤ) = -1 := by
        exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero (by linarith : (2 * (p : ℝ)) * π = -1 * π)
      omega
  intro i j hij
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  · exact ⟨him_ne _ _ (Or.inr (by ring)), hmu_ne _ _⟩
  · exact ⟨him_ne _ _ (Or.inl (by ring)), hmu_ne _ _⟩

private lemma logDeriv_thetaOne_I_mul_pi_div_four' :
    logDeriv tauHalf.thetaOne (Complex.I * ((π / 4 : ℝ) : ℂ)) = -Complex.I := by
  let w₀ : ℂ := -Complex.I * ((π / 4 : ℝ) : ℂ)
  have hw₀_ne : tauHalf.thetaOne w₀ ≠ 0 := by
    intro h0
    rw [UpperHalfPlane.thetaOne_eq_zero_iff, PeriodPair.mem_lattice] at h0
    obtain ⟨m, n, hmn⟩ := h0
    simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one,
      coe_tauHalf] at hmn
    have him := congrArg Complex.im hmn
    have h1 : (w₀ / (π : ℂ)).im = -1 / 4 := by
      have hdiv : w₀ / (π : ℂ) = ((-1 / 4 : ℝ) : ℂ) * Complex.I := by
        dsimp only [w₀]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
      rw [hdiv]; simp
    have h2 : ((m : ℂ) * (Complex.I * (1 / 2 : ℝ)) + (n : ℂ)).im = (m : ℝ) * (1 / 2) := by simp
    rw [h1, h2] at him
    have hm2 : 2 * m = -1 := by exact_mod_cast (by linarith : (2 * (m : ℝ)) = -1)
    omega
  have hshift := UpperHalfPlane.logDeriv_thetaOne_add_pi_mul_tau tauHalf hw₀_ne
  have harg_shift : w₀ + (π : ℂ) * (tauHalf : ℂ) = -w₀ := by
    dsimp only [w₀]; rw [coe_tauHalf]; push_cast; ring
  rw [harg_shift, UpperHalfPlane.logDeriv_thetaOne_neg] at hshift
  have hval : logDeriv tauHalf.thetaOne w₀ = Complex.I := by
    linear_combination (1 / 2 : ℂ) * hshift.symm
  rw [show Complex.I * ((π / 4 : ℝ) : ℂ) = -w₀ by dsimp only [w₀]; ring,
    UpperHalfPlane.logDeriv_thetaOne_neg, hval]

private lemma twoVortexVelX_xi_zero_half_pi (Γ y₁ : ℝ) :
    twoVortexVelX₁ Γ Γ (Complex.I * y₁) (Complex.I * ((y₁ + π / 2 : ℝ) : ℂ)) =
        oneVortexVelX Γ y₁ + oneVortexVelX Γ (y₁ + π / 4) ∧
      twoVortexVelX₂ Γ Γ (Complex.I * y₁) (Complex.I * ((y₁ + π / 2 : ℝ) : ℂ)) =
        oneVortexVelX Γ y₁ + oneVortexVelX Γ (y₁ + π / 4) := by
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hlog2 : ∀ u : ℝ, (logDeriv tauHalf.thetaTwo (Complex.I * (u : ℂ))).im =
      (logDeriv tauHalf.thetaOne (Complex.I * (u : ℂ) - (π : ℂ) / 2)).im := fun u ↦ by
    have hfun : (tauHalf.thetaOne ∘ fun z : ℂ ↦ z + (π : ℂ) / 2) = tauHalf.thetaTwo :=
      funext fun z ↦ (UpperHalfPlane.thetaTwo_def tauHalf z).symm
    have hshift : logDeriv tauHalf.thetaOne (Complex.I * (u : ℂ) + (π : ℂ) / 2) =
        logDeriv tauHalf.thetaTwo (Complex.I * (u : ℂ)) := by
      have hcomp := (UpperHalfPlane.differentiable_thetaOne tauHalf
        (Complex.I * (u : ℂ) + π / 2)).hasDerivAt.scomp (Complex.I * (u : ℂ))
        ((hasDerivAt_id' _).add_const ((π : ℂ) / 2))
      rw [hfun, one_smul] at hcomp
      have hd := hcomp.unique (UpperHalfPlane.differentiable_thetaTwo tauHalf _).hasDerivAt
      rw [logDeriv_apply, logDeriv_apply, hd, UpperHalfPlane.thetaTwo_def]
    rw [← hshift, show Complex.I * (u : ℂ) + (π : ℂ) / 2 =
      (Complex.I * (u : ℂ) - (π : ℂ) / 2) + (π : ℂ) by ring,
      UpperHalfPlane.logDeriv_thetaOne_add_pi]
  have h1v_eq : ∀ u : ℝ, oneVortexVelX Γ u =
      -(Γ / (4 * π)) * (logDeriv tauHalf.thetaOne (Complex.I * (u : ℂ) - (π : ℂ) / 2)).im -
        (1 / π ^ 2) * Γ * u := fun u ↦ by
    rw [oneVortexVelX_def, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      show (4 * (u : ℂ) / (π : ℂ)).re = 4 * u / π by
        rw [show 4 * (u : ℂ) / (π : ℂ) = ((4 * u / π : ℝ) : ℂ) by push_cast; ring,
          Complex.ofReal_re]]
    field_simp [hpi]; ring
  have hIpi4_pos : (logDeriv tauHalf.thetaOne (Complex.I * ((π / 4 : ℝ) : ℂ))).im = -1 := by
    rw [logDeriv_thetaOne_I_mul_pi_div_four']; simp
  have hIpi4_neg : (logDeriv tauHalf.thetaOne (-Complex.I * ((π / 4 : ℝ) : ℂ))).im = 1 := by
    rw [show -Complex.I * ((π / 4 : ℝ) : ℂ) = -(Complex.I * ((π / 4 : ℝ) : ℂ)) by ring,
      UpperHalfPlane.logDeriv_thetaOne_neg, logDeriv_thetaOne_I_mul_pi_div_four']
    simp
  constructor
  · rw [twoVortexVelX₁_def]
    have ha1 : (Complex.I * (y₁ : ℂ) - Complex.I * ((y₁ + π / 2 : ℝ) : ℂ)) / 2 =
        -Complex.I * ((π / 4 : ℝ) : ℂ) := by push_cast; ring
    have ha2 : (Complex.I * (y₁ : ℂ) - star (Complex.I * ((y₁ + π / 2 : ℝ) : ℂ))) / 2 =
        Complex.I * ((y₁ + π / 4 : ℝ) : ℂ) := by
      simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast; ring
    have him1 : (Complex.I * (y₁ : ℂ)).im = y₁ := by simp
    have him2 : (Complex.I * ((y₁ + π / 2 : ℝ) : ℂ)).im = y₁ + π / 2 := by simp
    rw [ha1, ha2, hIpi4_neg, hlog2, him1, him2, h1v_eq (y₁ + π / 4)]
    field_simp [hpi]; ring
  · rw [twoVortexVelX₂_def]
    have ha1 : (Complex.I * ((y₁ + π / 2 : ℝ) : ℂ) - Complex.I * (y₁ : ℂ)) / 2 =
        Complex.I * ((π / 4 : ℝ) : ℂ) := by push_cast; ring
    have ha2 : (Complex.I * ((y₁ + π / 2 : ℝ) : ℂ) - star (Complex.I * (y₁ : ℂ))) / 2 =
        Complex.I * ((y₁ + π / 4 : ℝ) : ℂ) := by
      simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast; ring
    have him1 : (Complex.I * (y₁ : ℂ)).im = y₁ := by simp
    have him2 : (Complex.I * ((y₁ + π / 2 : ℝ) : ℂ)).im = y₁ + π / 2 := by simp
    rw [ha1, ha2, hIpi4_pos, hlog2, him1, him2, oneVortexVelX_periodic, h1v_eq (y₁ + π / 4)]
    field_simp [hpi]; ring

/-- Family of exact relative equilibria on the line $\xi = x_1 - x_2 = 0$ (Theorem 5.3,
line 1041): for any equal circulations $\Gamma_1 = \Gamma_2 = \Gamma \neq 0$ and any $x_0, y_1 \in
\mathbb{R}$, the configuration $(x_0 + i y_1,\, x_0 + i(y_1 + \pi/2))$ generates a global
relative equilibrium `TwoVortexODESolution Γ Γ Set.univ` moving horizontally with velocity
$v_0 = v_1(\Gamma, y_1) + v_1(\Gamma, y_1 + \pi/4)$. -/
theorem twoVortex_relEq_xi_zero_exists (x₀ y₁ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    let v₀ : ℝ := oneVortexVelX Γ y₁ + oneVortexVelX Γ (y₁ + π / 4)
    ∃ S : TwoVortexODESolution Γ Γ Set.univ,
      (∀ t : ℝ, S.xi t = 0 ∧ S.y₁ t = y₁ ∧ S.y₂ t = y₁ + π / 2 ∧
        S.x₁ t = x₀ + v₀ * t ∧ S.x₂ t = x₀ + v₀ * t) ∧
      (∀ t : ℝ, twoVortexVelX₁ Γ Γ (S.z₁ t) (S.z₂ t) = v₀ ∧
        twoVortexVelX₂ Γ Γ (S.z₁ t) (S.z₂ t) = v₀) := by
  intro v₀
  have hy1_at_0 :
      twoVortexVelY₁ Γ (Complex.I * (y₁ : ℂ)) (Complex.I * ((y₁ + π / 2 : ℝ) : ℂ)) = 0 := by
    have hk := singleVortexVerticalFlowKernel_eq_zero_of_xi_eq_int_mul_pi 0 y₁ (y₁ + π / 2) (by
      convert nonCollidingKleinComplex_imag_half_pi y₁ using 1
      ext i; fin_cases i <;> [simp; rfl])
    rw [show (Complex.I * (y₁ : ℂ)) = (((0 : ℝ) : ℂ) + Complex.I * y₁) by simp,
      twoVortexVelY₁_eq_kernel]
    have hk0 : singleVortexVerticalFlowKernel 0 y₁ (y₁ + π / 2) = 0 := by
      simpa using hk
    rw [hk0, mul_zero]
  let S : TwoVortexODESolution Γ Γ Set.univ :=
    { x₁ := fun t ↦ x₀ + v₀ * t
      y₁ := fun _ ↦ y₁
      x₂ := fun t ↦ x₀ + v₀ * t
      y₂ := fun _ ↦ y₁ + π / 2
      nonColliding := fun t _ ↦ by
        have hnc := nonCollidingKleinComplex_xShift (nonCollidingKleinComplex_imag_half_pi y₁)
          (x₀ + v₀ * t)
        convert hnc using 1
        ext i; fin_cases i <;> simp <;> ring
      hasDerivAt_x₁ := fun t _ ↦ by
        have hz1 : ((x₀ + v₀ * t : ℝ) : ℂ) + Complex.I * y₁ =
            Complex.I * (y₁ : ℂ) + ((x₀ + v₀ * t : ℝ) : ℂ) := by ring
        have hz2 : ((x₀ + v₀ * t : ℝ) : ℂ) + Complex.I * ((y₁ + π / 2 : ℝ) : ℂ) =
            Complex.I * ((y₁ + π / 2 : ℝ) : ℂ) + ((x₀ + v₀ * t : ℝ) : ℂ) := by ring
        rw [hz1, hz2, twoVortexVelX₁_add_real, (twoVortexVelX_xi_zero_half_pi Γ y₁).1]
        simpa using ((hasDerivAt_id' t).const_mul v₀).const_add x₀
      hasDerivAt_y₁ := fun t _ ↦ by
        have hz1 : ((x₀ + v₀ * t : ℝ) : ℂ) + Complex.I * y₁ =
            Complex.I * (y₁ : ℂ) + ((x₀ + v₀ * t : ℝ) : ℂ) := by ring
        have hz2 : ((x₀ + v₀ * t : ℝ) : ℂ) + Complex.I * ((y₁ + π / 2 : ℝ) : ℂ) =
            Complex.I * ((y₁ + π / 2 : ℝ) : ℂ) + ((x₀ + v₀ * t : ℝ) : ℂ) := by ring
        rw [hz1, hz2, twoVortexVelY₁_add_real, hy1_at_0]
        exact hasDerivAt_const t y₁
      hasDerivAt_x₂ := fun t _ ↦ by
        have hz1 : ((x₀ + v₀ * t : ℝ) : ℂ) + Complex.I * y₁ =
            Complex.I * (y₁ : ℂ) + ((x₀ + v₀ * t : ℝ) : ℂ) := by ring
        have hz2 : ((x₀ + v₀ * t : ℝ) : ℂ) + Complex.I * ((y₁ + π / 2 : ℝ) : ℂ) =
            Complex.I * ((y₁ + π / 2 : ℝ) : ℂ) + ((x₀ + v₀ * t : ℝ) : ℂ) := by ring
        rw [hz1, hz2, twoVortexVelX₂_add_real, (twoVortexVelX_xi_zero_half_pi Γ y₁).2]
        simpa using ((hasDerivAt_id' t).const_mul v₀).const_add x₀
      hasDerivAt_y₂ := fun t _ ↦ by
        have hsum := sum_mul_vortexVelY_eq_zero ![Γ, Γ]
          ![(((x₀ + v₀ * t : ℝ) : ℂ) + Complex.I * y₁),
            (((x₀ + v₀ * t : ℝ) : ℂ) + Complex.I * ((y₁ + π / 2 : ℝ) : ℂ))]
        rw [Fin.sum_univ_two, ← twoVortexVelY₁_eq_vortexVelY Γ Γ,
          ← twoVortexVelY₂_eq_vortexVelY Γ Γ] at hsum
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
        have hy1_0 : twoVortexVelY₁ Γ (((x₀ + v₀ * t : ℝ) : ℂ) + Complex.I * y₁)
            (((x₀ + v₀ * t : ℝ) : ℂ) + Complex.I * ((y₁ + π / 2 : ℝ) : ℂ)) = 0 := by
          have hz1 : ((x₀ + v₀ * t : ℝ) : ℂ) + Complex.I * y₁ =
              Complex.I * (y₁ : ℂ) + ((x₀ + v₀ * t : ℝ) : ℂ) := by ring
          have hz2 : ((x₀ + v₀ * t : ℝ) : ℂ) + Complex.I * ((y₁ + π / 2 : ℝ) : ℂ) =
              Complex.I * ((y₁ + π / 2 : ℝ) : ℂ) + ((x₀ + v₀ * t : ℝ) : ℂ) := by ring
          rw [hz1, hz2, twoVortexVelY₁_add_real, hy1_at_0]
        rw [hy1_0, mul_zero, zero_add] at hsum
        have hy2_0 := (mul_eq_zero.mp hsum).resolve_left hΓ
        rw [hy2_0]
        exact hasDerivAt_const t (y₁ + π / 2) }
  refine ⟨S, fun t ↦ ⟨by simp [S, TwoVortexODESolution.xi_def], rfl, rfl, rfl, rfl⟩, fun t ↦ ?_⟩
  have hz1 : S.z₁ t = Complex.I * (y₁ : ℂ) + ((x₀ + v₀ * t : ℝ) : ℂ) := by
    simp [TwoVortexODESolution.z₁_def, S]; ring
  have hz2 : S.z₂ t = Complex.I * ((y₁ + π / 2 : ℝ) : ℂ) + ((x₀ + v₀ * t : ℝ) : ℂ) := by
    simp [TwoVortexODESolution.z₂_def, S]; ring
  rw [hz1, hz2, twoVortexVelX₁_add_real, twoVortexVelX₂_add_real]
  exact twoVortexVelX_xi_zero_half_pi Γ y₁

/-- Strict positivity of the $\xi = 0$ relative equilibrium velocity at $\Gamma = 1$ and
$y_1 = \pi / 12$. -/
theorem oneVortexVelX_one_twelfth_pos :
    0 < oneVortexVelX 1 (π / 12) + oneVortexVelX 1 (π / 12 + π / 4) := by
  have htsum : ∀ y : ℝ, oneVortexVelX 1 y =
      (1 / (2 * π)) * (4 * Real.sin (4 * y) * ∑' n : ℕ,
        Real.exp (-((2 * (n : ℝ) + 1) * Real.pi * 2)) /
          (1 - 2 * Real.exp (-((2 * (n : ℝ) + 1) * Real.pi * 2)) * Real.cos (4 * y) +
            Real.exp (-2 * ((2 * (n : ℝ) + 1) * Real.pi * 2)))) := fun y ↦ by
    rw [oneVortexVelX_eq_thetaFour,
      show (2 : ℂ) * (y : ℂ) = ((2 * y : ℝ) : ℂ) by push_cast; ring,
      show tauTwo = UpperHalfPlane.imagAxis 2 (by norm_num) from rfl,
      UpperHalfPlane.logDeriv_thetaFour_imag_eq_tsum (t := 2) (by norm_num) (2 * y),
      Complex.ofReal_re, show 2 * (2 * y) = 4 * y by ring]
  let r : ℕ → ℝ := fun n ↦ Real.exp (-((2 * (n : ℝ) + 1) * Real.pi * 2))
  let a : ℕ → ℝ := fun n ↦ r n / (1 - r n + (r n) ^ 2)
  let b : ℕ → ℝ := fun n ↦ r n / (1 + r n + (r n) ^ 2)
  have hr_bounds : ∀ n : ℕ, 0 < r n ∧ r n ≤ Real.exp (-2 * π) := fun n ↦ by
    refine ⟨Real.exp_pos _, Real.exp_le_exp.mpr ?_⟩
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith [Real.pi_pos]
  have hr_lt_one : Real.exp (-2 * π) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hr_sum : ∀ n : ℕ, r n ≤ Real.exp (-2 * π) ^ n * Real.exp (-2 * π) := fun n ↦ by
    dsimp only [r]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  let M_d : ℝ := (1 - Real.exp (-2 * π)) ^ 2
  have hMd_pos : 0 < M_d := sq_pos_of_pos (sub_pos.mpr hr_lt_one)
  have hsum_a : Summable a := by
    have hgeom : Summable fun n : ℕ ↦ (Real.exp (-2 * π) / M_d) * Real.exp (-2 * π) ^ n :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt_one).mul_left _
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hgeom
    · have := (hr_bounds n).1
      exact div_nonneg this.le (by nlinarith [sq_nonneg (r n - 1 / 2)])
    · have hrn := hr_bounds n
      have hden : M_d ≤ 1 - r n + (r n) ^ 2 := by
        dsimp only [M_d]
        have h1 : 1 - r n + (r n) ^ 2 = (1 - r n) ^ 2 + r n := by ring
        have h2 : 1 - Real.exp (-2 * π) ≤ 1 - r n := by linarith [hrn.2]
        nlinarith [sub_pos.mpr hr_lt_one, hrn.1]
      calc r n / (1 - r n + (r n) ^ 2)
          ≤ (Real.exp (-2 * π) ^ n * Real.exp (-2 * π)) / M_d :=
            div_le_div₀ (by positivity) (hr_sum n) hMd_pos hden
        _ = (Real.exp (-2 * π) / M_d) * Real.exp (-2 * π) ^ n := by ring
  have hsum_b : Summable b := by
    have hgeom : Summable fun n : ℕ ↦ (Real.exp (-2 * π) / M_d) * Real.exp (-2 * π) ^ n :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt_one).mul_left _
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hgeom
    · have := (hr_bounds n).1
      exact div_nonneg this.le (by positivity)
    · have hrn := hr_bounds n
      have hden : M_d ≤ 1 + r n + (r n) ^ 2 := by
        dsimp only [M_d]
        have h1 : 1 - Real.exp (-2 * π) ≤ 1 := by linarith [Real.exp_pos (-2 * π)]
        nlinarith [sub_pos.mpr hr_lt_one, hrn.1]
      calc r n / (1 + r n + (r n) ^ 2)
          ≤ (Real.exp (-2 * π) ^ n * Real.exp (-2 * π)) / M_d :=
            div_le_div₀ (by positivity) (hr_sum n) hMd_pos hden
        _ = (Real.exp (-2 * π) / M_d) * Real.exp (-2 * π) ^ n := by ring
  have hlt_tsum : ∑' n : ℕ, b n < ∑' n : ℕ, a n := by
    refine hsum_b.tsum_lt_tsum (i := 0) (fun n ↦ ?_) ?_ hsum_a
    · have hrn := hr_bounds n
      exact div_le_div_of_nonneg_left hrn.1.le (by nlinarith [sq_nonneg (r n - 1 / 2)])
        (by linarith [hrn.1])
    · have hr0 := (hr_bounds 0).1
      exact div_lt_div_of_pos_left hr0 (by nlinarith [sq_nonneg (r 0 - 1 / 2)])
        (by linarith)
  have hsin1 : Real.sin (4 * (π / 12)) = Real.sin (π / 3) := by ring_nf
  have hcos1 : Real.cos (4 * (π / 12)) = 1 / 2 := by
    rw [show 4 * (π / 12) = π / 3 by ring, Real.cos_pi_div_three]
  have hsin2 : Real.sin (4 * (π / 12 + π / 4)) = -Real.sin (π / 3) := by
    rw [show 4 * (π / 12 + π / 4) = π / 3 + π by ring, Real.sin_add_pi]
  have hcos2 : Real.cos (4 * (π / 12 + π / 4)) = -(1 / 2) := by
    rw [show 4 * (π / 12 + π / 4) = π / 3 + π by ring, Real.cos_add_pi, Real.cos_pi_div_three]
  have hsin_pos : 0 < Real.sin (π / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have heq_a : (∑' n : ℕ, Real.exp (-((2 * (n : ℝ) + 1) * Real.pi * 2)) /
      (1 - 2 * Real.exp (-((2 * (n : ℝ) + 1) * Real.pi * 2)) * Real.cos (4 * (π / 12)) +
        Real.exp (-2 * ((2 * (n : ℝ) + 1) * Real.pi * 2)))) = ∑' n : ℕ, a n := by
    refine tsum_congr fun n ↦ ?_
    rw [hcos1]
    have hexp : Real.exp (-2 * ((2 * (n : ℝ) + 1) * Real.pi * 2)) = (r n) ^ 2 := by
      dsimp only [r]; rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hexp]; dsimp only [a, r]; ring
  have heq_b : (∑' n : ℕ, Real.exp (-((2 * (n : ℝ) + 1) * Real.pi * 2)) /
      (1 - 2 * Real.exp (-((2 * (n : ℝ) + 1) * Real.pi * 2)) * Real.cos (4 * (π / 12 + π / 4)) +
        Real.exp (-2 * ((2 * (n : ℝ) + 1) * Real.pi * 2)))) = ∑' n : ℕ, b n := by
    refine tsum_congr fun n ↦ ?_
    rw [hcos2]
    have hexp : Real.exp (-2 * ((2 * (n : ℝ) + 1) * Real.pi * 2)) = (r n) ^ 2 := by
      dsimp only [r]; rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hexp]; dsimp only [b, r]; ring
  rw [htsum (π / 12), htsum (π / 12 + π / 4), hsin1, hsin2, heq_a, heq_b]
  have hpos_coeff : 0 < (1 / (2 * π)) * (4 * Real.sin (π / 3)) := by positivity
  nlinarith

/-- Explicit unconditional witness of a $\xi = 0$ relative equilibrium with strictly positive
horizontal drift ($\Gamma_1 = \Gamma_2 = 1$, $y_1 = \pi/12$, $y_2 = 7\pi/12$, $C = 2\pi/3$;
Theorem 5.3, line 1041). -/
theorem twoVortex_relEq_xi_zero_witness :
    ∃ (S : TwoVortexODESolution 1 1 Set.univ) (v₀ : ℝ),
      0 < v₀ ∧
      (∀ t : ℝ, S.xi t = 0 ∧ S.y₁ t = π / 12 ∧ S.y₂ t = 7 * π / 12 ∧
        S.x₁ t = v₀ * t ∧ S.x₂ t = v₀ * t) ∧
      ∀ T > 0, (∫ t in (0 : ℝ)..T, twoVortexVelX₁ 1 1 (S.z₁ t) (S.z₂ t)) = v₀ * T ∧
        0 < ∫ t in (0 : ℝ)..T, twoVortexVelX₁ 1 1 (S.z₁ t) (S.z₂ t) := by
  obtain ⟨S, htraj, hvel⟩ := twoVortex_relEq_xi_zero_exists 0 (π / 12) one_ne_zero
  refine ⟨S, oneVortexVelX 1 (π / 12) + oneVortexVelX 1 (π / 12 + π / 4),
    oneVortexVelX_one_twelfth_pos, fun t ↦ ?_, fun T hT ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := htraj t
    exact ⟨h1, h2, by linarith, by linarith, by linarith⟩
  · have hcongr : Set.EqOn (fun t ↦ twoVortexVelX₁ 1 1 (S.z₁ t) (S.z₂ t))
        (fun _ ↦ oneVortexVelX 1 (π / 12) + oneVortexVelX 1 (π / 12 + π / 4))
        (Set.uIcc 0 T) := fun t _ ↦ (hvel t).1
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, mul_comm T _]
    exact ⟨rfl, mul_pos oneVortexVelX_one_twelfth_pos hT⟩

private lemma continuousOn_velX₂_reduced_Icc {Γ₁ Γ₂ C T : ℝ} {γ : ℝ → ℂ}
    (hγ : ∀ t ∈ Set.Icc (0 : ℝ) T,
      γ t ∈ reducedPhaseDomain Γ₁ Γ₂ C ∧ HasDerivAt γ (reducedField Γ₁ Γ₂ C (γ t)) t) :
    ContinuousOn (fun s ↦ twoVortexVelX₂ Γ₁ Γ₂ (γ s) (reducedZ₂ Γ₁ Γ₂ C (γ s)))
      (Set.Icc 0 T) := by
  have hγ_cont : ContinuousOn γ (Set.Icc 0 T) := fun t ht ↦
    (hγ t ht).2.continuousAt.continuousWithinAt
  intro t ht
  have hw := hγ t ht
  have hw_nc := (reducedPhaseDomain_iff_theta.mp hw.1)
  have hdz2 : ContinuousAt (reducedZ₂ Γ₁ Γ₂ C) (γ t) := by
    have heq : reducedZ₂ Γ₁ Γ₂ C =
        fun u : ℂ ↦ Complex.I * (((C - Γ₁ * u.im) / Γ₂ : ℝ) : ℂ) :=
      funext fun u ↦ reducedZ₂_def Γ₁ Γ₂ C u
    rw [heq]
    exact ((Complex.continuous_ofReal.comp (((continuous_const.sub
      (continuous_const.mul Complex.continuous_im)).div_const Γ₂))).const_mul
      Complex.I).continuousAt
  have hne1' : tauHalf.thetaOne ((reducedZ₂ Γ₁ Γ₂ C (γ t) - γ t) / 2) ≠ 0 := by
    rw [show (reducedZ₂ Γ₁ Γ₂ C (γ t) - γ t) / 2 =
      -((γ t - reducedZ₂ Γ₁ Γ₂ C (γ t)) / 2) by ring,
      UpperHalfPlane.thetaOne_neg, neg_ne_zero]
    exact hw_nc.1
  have hne2' : tauHalf.thetaTwo ((reducedZ₂ Γ₁ Γ₂ C (γ t) - star (γ t)) / 2) ≠ 0 := by
    have hc := UpperHalfPlane.thetaTwo_conj_of_re_eq_zero re_tauHalf
      ((γ t - star (reducedZ₂ Γ₁ Γ₂ C (γ t))) / 2)
    have hst : star ((γ t - star (reducedZ₂ Γ₁ Γ₂ C (γ t))) / 2) =
        -((reducedZ₂ Γ₁ Γ₂ C (γ t) - star (γ t)) / 2) := by
      simp only [Complex.star_def, map_div₀, map_sub, starRingEnd_self_apply, map_ofNat]; ring
    rw [hst, UpperHalfPlane.thetaTwo_neg] at hc
    intro h0
    have hs : star (tauHalf.thetaTwo ((γ t - star (reducedZ₂ Γ₁ Γ₂ C (γ t))) / 2)) = 0 := by
      rw [hc, h0]
    exact hw_nc.2 (star_eq_zero.mp hs)
  have ht1 : ContinuousAt (fun u ↦ (logDeriv tauHalf.thetaOne
      ((reducedZ₂ Γ₁ Γ₂ C u - u) / 2)).im) (γ t) := by
    let g₁ : ℂ → ℂ := fun u ↦ (reducedZ₂ Γ₁ Γ₂ C u - u) / 2
    have hg₁ : ContinuousAt g₁ (γ t) := (hdz2.sub continuousAt_id).div_const 2
    have han := (UpperHalfPlane.differentiable_thetaOne tauHalf).analyticAt (g₁ (γ t))
    have hld : ContinuousAt (fun w ↦ logDeriv tauHalf.thetaOne w) (g₁ (γ t)) :=
      (han.deriv.continuousAt.div han.continuousAt hne1').congr
        (Eventually.of_forall fun w ↦ (logDeriv_apply tauHalf.thetaOne w).symm)
    exact Complex.continuous_im.continuousAt.comp (hld.comp hg₁)
  have ht2 : ContinuousAt (fun u ↦ (logDeriv tauHalf.thetaTwo
      ((reducedZ₂ Γ₁ Γ₂ C u - star u) / 2)).im) (γ t) := by
    let g₂ : ℂ → ℂ := fun u ↦ (reducedZ₂ Γ₁ Γ₂ C u - star u) / 2
    have hg₂ : ContinuousAt g₂ (γ t) := (hdz2.sub continuous_star.continuousAt).div_const 2
    have han := (UpperHalfPlane.differentiable_thetaTwo tauHalf).analyticAt (g₂ (γ t))
    have hld : ContinuousAt (fun w ↦ logDeriv tauHalf.thetaTwo w) (g₂ (γ t)) :=
      (han.deriv.continuousAt.div han.continuousAt hne2').congr
        (Eventually.of_forall fun w ↦ (logDeriv_apply tauHalf.thetaTwo w).symm)
    exact Complex.continuous_im.continuousAt.comp (hld.comp hg₂)
  have h1v : ContinuousAt (fun u : ℂ ↦ oneVortexVelX Γ₂ (reducedZ₂ Γ₁ Γ₂ C u).im) (γ t) :=
    (continuous_oneVortexVelX' Γ₂).continuousAt.comp
      (Complex.continuous_im.continuousAt.comp hdz2)
  have hfn : (fun u ↦ twoVortexVelX₂ Γ₁ Γ₂ u (reducedZ₂ Γ₁ Γ₂ C u)) = fun u ↦
      (1 / (4 * π)) * Γ₁ * ((logDeriv tauHalf.thetaOne ((reducedZ₂ Γ₁ Γ₂ C u - u) / 2)).im -
        (logDeriv tauHalf.thetaTwo ((reducedZ₂ Γ₁ Γ₂ C u - star u) / 2)).im) -
      (1 / π ^ 2) * Γ₁ * u.im + oneVortexVelX Γ₂ (reducedZ₂ Γ₁ Γ₂ C u).im :=
    funext fun u ↦ twoVortexVelX₂_def Γ₁ Γ₂ u (reducedZ₂ Γ₁ Γ₂ C u)
  have hca : ContinuousAt (fun u ↦ twoVortexVelX₂ Γ₁ Γ₂ u (reducedZ₂ Γ₁ Γ₂ C u)) (γ t) := by
    rw [hfn]
    exact (((continuousAt_const.mul (ht1.sub ht2)).sub
      (continuousAt_const.mul Complex.continuous_im.continuousAt)).add h1v)
  exact hca.continuousWithinAt.comp (hγ_cont t ht) (fun _ _ ↦ Set.mem_univ _)

private lemma twoVortexODESolution_of_reduced_Icc {Γ₁ Γ₂ C T : ℝ} (hΓ₂ : Γ₂ ≠ 0) (hT : 0 < T)
    {γ : ℝ → ℂ}
    (hγ : ∀ t ∈ Set.Icc (0 : ℝ) T,
      γ t ∈ reducedPhaseDomain Γ₁ Γ₂ C ∧ HasDerivAt γ (reducedField Γ₁ Γ₂ C (γ t)) t)
    (x₂₀ : ℝ) :
    ∃ S : TwoVortexODESolution Γ₁ Γ₂ (Set.Icc 0 T),
      (∀ t ∈ Set.Icc (0 : ℝ) T, S.y₁ t = (γ t).im ∧ S.y₂ t = (C - Γ₁ * (γ t).im) / Γ₂ ∧
        S.xi t = (γ t).re) ∧ S.x₂ 0 = x₂₀ := by
  let F : ℝ → ℝ := fun s ↦ twoVortexVelX₂ Γ₁ Γ₂ (γ s) (reducedZ₂ Γ₁ Γ₂ C (γ s))
  let F_ext : ℝ → ℝ := fun s ↦ F (max 0 (min s T))
  have hF_Icc : ContinuousOn F (Set.Icc 0 T) := continuousOn_velX₂_reduced_Icc hγ
  have hF_ext : Continuous F_ext :=
    hF_Icc.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
      fun s ↦ ⟨le_max_left 0 _, max_le hT.le (min_le_right s T)⟩
  let x₂ : ℝ → ℝ := fun t ↦ x₂₀ + ∫ s in (0 : ℝ)..t, F_ext s
  let x₁ : ℝ → ℝ := fun t ↦ (γ t).re + x₂ t
  let y₁ : ℝ → ℝ := fun t ↦ (γ t).im
  let y₂ : ℝ → ℝ := fun t ↦ (C - Γ₁ * (γ t).im) / Γ₂
  have hx₂_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt x₂ (F t) t := fun t ht ↦ by
    have hd := (hF_ext.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add x₂₀
    have hmax : F_ext t = F t := by
      dsimp only [F_ext]; rw [min_eq_left ht.2, max_eq_right ht.1]
    rwa [hmax] at hd
  have hz_eq : ∀ t : ℝ,
      ((x₁ t : ℂ) + Complex.I * y₁ t) = γ t + (x₂ t : ℂ) ∧
        ((x₂ t : ℂ) + Complex.I * y₂ t) = reducedZ₂ Γ₁ Γ₂ C (γ t) + (x₂ t : ℂ) := fun t ↦ by
    constructor
    · apply Complex.ext <;> simp [x₁, y₁]
    · apply Complex.ext <;> simp [y₂, reducedZ₂_def]
  refine ⟨⟨x₁, y₁, x₂, y₂, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_,
      fun t ht ↦ ?_⟩, fun t _ ↦ ⟨rfl, rfl, by simp [TwoVortexODESolution.xi_def, x₁]⟩,
    by simp [x₂]⟩
  · have hnc := reducedPhaseDomain_iff.mp (hγ t ht).1
    have harr : ![((x₁ t : ℂ) + Complex.I * y₁ t), ((x₂ t : ℂ) + Complex.I * y₂ t)] =
        fun k : Fin 2 ↦ ![γ t, reducedZ₂ Γ₁ Γ₂ C (γ t)] k + (x₂ t : ℝ) := by
      ext k; fin_cases k <;> simp [(hz_eq t).1, (hz_eq t).2]
    simpa [harr] using nonCollidingKleinComplex_xShift hnc (x₂ t)
  · rw [(hz_eq t).1, (hz_eq t).2, twoVortexVelX₁_add_real]
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hγ t ht).2
    have hdr := hre.add (hx₂_deriv t ht)
    refine hdr.congr_deriv ?_
    dsimp only [F]; simp [reducedField_re]
  · rw [(hz_eq t).1, (hz_eq t).2, twoVortexVelY₁_add_real]
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hγ t ht).2
    refine him.congr_deriv ?_
    simp [reducedField_im]
  · rw [(hz_eq t).1, (hz_eq t).2, twoVortexVelX₂_add_real]
    exact hx₂_deriv t ht
  · rw [(hz_eq t).1, (hz_eq t).2, twoVortexVelY₂_add_real]
    have hy1d : HasDerivAt y₁ (twoVortexVelY₁ Γ₂ (γ t) (reducedZ₂ Γ₁ Γ₂ C (γ t))) t := by
      have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hγ t ht).2
      refine him.congr_deriv ?_
      simp [reducedField_im]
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

/-- Motion near relative equilibria on $\xi = 0$ (Theorem 5.3, line 1041):
for any nonzero-velocity relative equilibrium $(0, y_0)$ in `reducedPhaseDomain Γ₁ Γ₂ C` with
$\dot{x}_1 = \dot{x}_2 = v_0 \neq 0$, and any prescribed time horizon $T > 0$, there exists a
neighborhood `Metric.ball (Complex.I * y₀) δ` such that every initial state $w_1$ in that
neighborhood generates a `TwoVortexODESolution` on $[0, T]$ with momentum $C$, and every solution
staying near $(0, y_0)$ on $[0, T]$ has strictly nonzero horizontal drift integrals
$\int_0^T \dot{x}_1\,\mathrm{d}t \neq 0$ and $\int_0^T \dot{x}_2\,\mathrm{d}t \neq 0$. -/
theorem twoVortex_near_relEq_nonzero_xDrift {Γ₁ Γ₂ C y₀ T : ℝ} (hΓ₂ : Γ₂ ≠ 0) (hT : 0 < T)
    (hw₀ : (Complex.I * (y₀ : ℂ)) ∈ reducedPhaseDomain Γ₁ Γ₂ C)
    (hrel : reducedField Γ₁ Γ₂ C (Complex.I * (y₀ : ℂ)) = 0)
    (hv₀ : twoVortexVelX₁ Γ₁ Γ₂ (Complex.I * (y₀ : ℂ))
      (reducedZ₂ Γ₁ Γ₂ C (Complex.I * (y₀ : ℂ))) ≠ 0) :
    let w₀ : ℂ := Complex.I * (y₀ : ℂ)
    ∃ δ > 0, ∃ r > 0,
      Metric.closedBall w₀ r ⊆ reducedPhaseDomain Γ₁ Γ₂ C ∧
      (∀ w₁ ∈ Metric.ball w₀ δ, ∃ S : TwoVortexODESolution Γ₁ Γ₂ (Set.Icc 0 T),
        S.x₂ 0 = 0 ∧ (S.xi 0 : ℂ) + Complex.I * S.y₁ 0 = w₁ ∧
        Γ₁ * S.y₁ 0 + Γ₂ * S.y₂ 0 = C ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, (S.xi t : ℂ) + Complex.I * S.y₁ t ∈ Metric.ball w₀ r) ∧
        (∫ t in (0 : ℝ)..T, twoVortexVelX₁ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t)) ≠ 0 ∧
        (∫ t in (0 : ℝ)..T, twoVortexVelX₂ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t)) ≠ 0) ∧
      (∀ (S : TwoVortexODESolution Γ₁ Γ₂ (Set.Icc 0 T)),
        Γ₁ * S.y₁ 0 + Γ₂ * S.y₂ 0 = C →
        (∀ t ∈ Set.Icc (0 : ℝ) T, (S.xi t : ℂ) + Complex.I * S.y₁ t ∈ Metric.ball w₀ r) →
        (∫ t in (0 : ℝ)..T, twoVortexVelX₁ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t)) ≠ 0 ∧
        (∫ t in (0 : ℝ)..T, twoVortexVelX₂ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t)) ≠ 0) := by
  intro w₀
  let v₀ : ℝ := twoVortexVelX₁ Γ₁ Γ₂ w₀ (reducedZ₂ Γ₁ Γ₂ C w₀)
  have hv_eq : twoVortexVelX₂ Γ₁ Γ₂ w₀ (reducedZ₂ Γ₁ Γ₂ C w₀) = v₀ := by
    have hre := congrArg Complex.re hrel
    rw [reducedField_re, Complex.zero_re] at hre
    dsimp only [v₀]; linarith
  obtain ⟨r_dom, hr_dom, hball_dom⟩ :=
    Metric.isOpen_iff.mp (isOpen_reducedPhaseDomain Γ₁ Γ₂ C hΓ₂) w₀ hw₀
  have hcont₁ : ContinuousAt (fun w : ℂ ↦ twoVortexVelX₁ Γ₁ Γ₂ w (reducedZ₂ Γ₁ Γ₂ C w)) w₀ := by
    have hc_re : ContinuousOn (fun w ↦ twoVortexVelX₁ Γ₁ Γ₂ w (reducedZ₂ Γ₁ Γ₂ C w))
        (reducedPhaseDomain Γ₁ Γ₂ C) := by
      intro w hw
      have hw_nc := (reducedPhaseDomain_iff_theta.mp hw)
      have hdz2 : ContinuousAt (reducedZ₂ Γ₁ Γ₂ C) w := by
        have heq : reducedZ₂ Γ₁ Γ₂ C =
            fun u : ℂ ↦ Complex.I * (((C - Γ₁ * u.im) / Γ₂ : ℝ) : ℂ) :=
          funext fun u ↦ reducedZ₂_def Γ₁ Γ₂ C u
        rw [heq]
        exact ((Complex.continuous_ofReal.comp (((continuous_const.sub
          (continuous_const.mul Complex.continuous_im)).div_const Γ₂))).const_mul
          Complex.I).continuousAt
      have ht1 : ContinuousAt (fun u ↦ (logDeriv tauHalf.thetaOne
          ((u - reducedZ₂ Γ₁ Γ₂ C u) / 2)).im) w := by
        let g₁ : ℂ → ℂ := fun u ↦ (u - reducedZ₂ Γ₁ Γ₂ C u) / 2
        have hg₁ : ContinuousAt g₁ w := (continuousAt_id.sub hdz2).div_const 2
        have han := (UpperHalfPlane.differentiable_thetaOne tauHalf).analyticAt (g₁ w)
        have hld : ContinuousAt (fun z ↦ logDeriv tauHalf.thetaOne z) (g₁ w) :=
          (han.deriv.continuousAt.div han.continuousAt hw_nc.1).congr
            (Eventually.of_forall fun z ↦ (logDeriv_apply tauHalf.thetaOne z).symm)
        exact Complex.continuous_im.continuousAt.comp (hld.comp hg₁)
      have ht2 : ContinuousAt (fun u ↦ (logDeriv tauHalf.thetaTwo
          ((u - star (reducedZ₂ Γ₁ Γ₂ C u)) / 2)).im) w := by
        let g₂ : ℂ → ℂ := fun u ↦ (u - star (reducedZ₂ Γ₁ Γ₂ C u)) / 2
        have hg₂ : ContinuousAt g₂ w :=
          (continuousAt_id.sub (continuous_star.continuousAt.comp hdz2)).div_const 2
        have han := (UpperHalfPlane.differentiable_thetaTwo tauHalf).analyticAt (g₂ w)
        have hld : ContinuousAt (fun z ↦ logDeriv tauHalf.thetaTwo z) (g₂ w) :=
          (han.deriv.continuousAt.div han.continuousAt hw_nc.2).congr
            (Eventually.of_forall fun z ↦ (logDeriv_apply tauHalf.thetaTwo z).symm)
        exact Complex.continuous_im.continuousAt.comp (hld.comp hg₂)
      have h1v : ContinuousAt (fun u : ℂ ↦ oneVortexVelX Γ₁ u.im) w :=
        (continuous_oneVortexVelX' Γ₁).continuousAt.comp Complex.continuous_im.continuousAt
      have hfn : (fun u ↦ twoVortexVelX₁ Γ₁ Γ₂ u (reducedZ₂ Γ₁ Γ₂ C u)) = fun u ↦
          (1 / (4 * π)) * Γ₂ * ((logDeriv tauHalf.thetaOne ((u - reducedZ₂ Γ₁ Γ₂ C u) / 2)).im -
            (logDeriv tauHalf.thetaTwo ((u - star (reducedZ₂ Γ₁ Γ₂ C u)) / 2)).im) -
          (1 / π ^ 2) * Γ₂ * (reducedZ₂ Γ₁ Γ₂ C u).im + oneVortexVelX Γ₁ u.im :=
        funext fun u ↦ twoVortexVelX₁_def Γ₁ Γ₂ u (reducedZ₂ Γ₁ Γ₂ C u)
      have hca : ContinuousAt (fun u ↦ twoVortexVelX₁ Γ₁ Γ₂ u (reducedZ₂ Γ₁ Γ₂ C u)) w := by
        rw [hfn]
        exact (((continuousAt_const.mul (ht1.sub ht2)).sub (continuousAt_const.mul
          (Complex.continuous_im.continuousAt.comp hdz2))).add h1v)
      exact hca.continuousWithinAt
    exact (hc_re w₀ hw₀).continuousAt ((isOpen_reducedPhaseDomain Γ₁ Γ₂ C hΓ₂).mem_nhds hw₀)
  have hcont₂ : ContinuousAt (fun w : ℂ ↦ twoVortexVelX₂ Γ₁ Γ₂ w (reducedZ₂ Γ₁ Γ₂ C w)) w₀ := by
    have hsub : (fun w : ℂ ↦ twoVortexVelX₂ Γ₁ Γ₂ w (reducedZ₂ Γ₁ Γ₂ C w)) =
        fun w ↦ twoVortexVelX₁ Γ₁ Γ₂ w (reducedZ₂ Γ₁ Γ₂ C w) - (reducedField Γ₁ Γ₂ C w).re := by
      ext w; simp [reducedField_re]
    rw [hsub]
    exact hcont₁.sub (Complex.continuous_re.continuousAt.comp
      (analyticOnNhd_reducedField Γ₁ Γ₂ C hΓ₂ w₀ hw₀).continuousAt)
  rw [Metric.continuousAt_iff] at hcont₁ hcont₂
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := hcont₁ (|v₀| / 2) (half_pos (abs_pos.mpr hv₀))
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := hcont₂ (|v₀| / 2) (half_pos (abs_pos.mpr hv₀))
  let r : ℝ := min (r_dom / 2) (min r₁ r₂)
  have hr_pos : 0 < r := lt_min (half_pos hr_dom) (lt_min hr₁_pos hr₂_pos)
  have hr_ball_dom : Metric.closedBall w₀ r ⊆ reducedPhaseDomain Γ₁ Γ₂ C := fun w hw ↦
    hball_dom (lt_of_le_of_lt (Metric.mem_closedBall.mp hw)
      (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_dom)))
  have hdrift_of_ball : ∀ S : TwoVortexODESolution Γ₁ Γ₂ (Set.Icc 0 T),
      Γ₁ * S.y₁ 0 + Γ₂ * S.y₂ 0 = C →
      (∀ t ∈ Set.Icc (0 : ℝ) T, (S.xi t : ℂ) + Complex.I * S.y₁ t ∈ Metric.ball w₀ r) →
      (∫ t in (0 : ℝ)..T, twoVortexVelX₁ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t)) ≠ 0 ∧
        (∫ t in (0 : ℝ)..T, twoVortexVelX₂ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t)) ≠ 0 := by
    intro S hC0 hSball
    have hclose1 : ∀ t ∈ Set.Icc (0 : ℝ) T,
        |twoVortexVelX₁ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t) - v₀| < |v₀| / 2 := fun t ht ↦ by
      have hz1 : S.z₁ t = ((S.xi t : ℂ) + Complex.I * S.y₁ t) + (S.x₂ t : ℝ) := by
        simp [TwoVortexODESolution.z₁_def, TwoVortexODESolution.xi_def]; ring
      have hz2 : S.z₂ t = reducedZ₂ Γ₁ Γ₂ C ((S.xi t : ℂ) + Complex.I * S.y₁ t) +
          (S.x₂ t : ℝ) := by
        have hC := S.kleinMomentum_const (convex_Icc 0 T) ⟨le_rfl, hT.le⟩ ht
        have hy₂ : (C - Γ₁ * S.y₁ t) / Γ₂ = S.y₂ t := by
          field_simp [hΓ₂]; linarith
        simp [TwoVortexODESolution.z₂_def, reducedZ₂_def, hy₂]; ring
      rw [hz1, hz2, twoVortexVelX₁_add_real]
      exact hr₁ (lt_of_lt_of_le (Metric.mem_ball.mp (hSball t ht))
        ((min_le_right _ _).trans (min_le_left _ _)))
    have hclose2 : ∀ t ∈ Set.Icc (0 : ℝ) T,
        |twoVortexVelX₂ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t) - v₀| < |v₀| / 2 := fun t ht ↦ by
      have hz1 : S.z₁ t = ((S.xi t : ℂ) + Complex.I * S.y₁ t) + (S.x₂ t : ℝ) := by
        simp [TwoVortexODESolution.z₁_def, TwoVortexODESolution.xi_def]; ring
      have hz2 : S.z₂ t = reducedZ₂ Γ₁ Γ₂ C ((S.xi t : ℂ) + Complex.I * S.y₁ t) +
          (S.x₂ t : ℝ) := by
        have hC := S.kleinMomentum_const (convex_Icc 0 T) ⟨le_rfl, hT.le⟩ ht
        have hy₂ : (C - Γ₁ * S.y₁ t) / Γ₂ = S.y₂ t := by
          field_simp [hΓ₂]; linarith
        simp [TwoVortexODESolution.z₂_def, reducedZ₂_def, hy₂]; ring
      rw [hz1, hz2, twoVortexVelX₂_add_real]
      have h2 := hr₂ (lt_of_lt_of_le (Metric.mem_ball.mp (hSball t ht))
        ((min_le_right _ _).trans (min_le_right _ _)))
      simpa only [Real.dist_eq, hv_eq] using h2
    have hne1 := nonzero_xDrift_of_close_linear (c₁ := 1) (c₂ := 0) hT hv₀
      (continuousOn_twoVortexVelX₁_traj S (fun _ h ↦ h))
      (continuousOn_twoVortexVelX₁_traj S (fun _ h ↦ h)) rfl
      (fun t ht ↦ by simpa using hclose1 t ht)
    have hne2 := nonzero_xDrift_of_close_linear (c₁ := 1) (c₂ := 0) hT hv₀
      (continuousOn_twoVortexVelX₂_traj S (fun _ h ↦ h))
      (continuousOn_twoVortexVelX₂_traj S (fun _ h ↦ h)) rfl
      (fun t ht ↦ by simpa using hclose2 t ht)
    exact ⟨hne1, hne2⟩
  let U : Set ℂ := Metric.ball w₀ r
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hU_sub : U ⊆ reducedPhaseDomain Γ₁ Γ₂ C :=
    fun w hw ↦ hr_ball_dom (Metric.ball_subset_closedBall hw)
  have hv_cd : ContDiffOn ℝ 1 (reducedField Γ₁ Γ₂ C) U :=
    (contDiffOn_reducedField Γ₁ Γ₂ C hΓ₂).mono hU_sub
  have hDF_cont :
      ContinuousOn (fderiv ℝ (reducedField Γ₁ Γ₂ C)) (Metric.closedBall w₀ (r / 2)) :=
    ((contDiffOn_reducedField Γ₁ Γ₂ C hΓ₂).continuousOn_fderiv_of_isOpen
      (isOpen_reducedPhaseDomain Γ₁ Γ₂ C hΓ₂) le_rfl).mono
      (fun w hw ↦ hr_ball_dom (Metric.closedBall_subset_closedBall (half_le_self hr_pos.le) hw))
  obtain ⟨L_raw, hL_raw⟩ :=
    (isCompact_closedBall w₀ (r / 2)).exists_bound_of_continuousOn hDF_cont
  let L : ℝ := max L_raw 0
  have hL_nn : 0 ≤ L := le_max_right _ _
  have hLip : ∀ w ∈ Metric.closedBall w₀ (r / 2),
      ‖reducedField Γ₁ Γ₂ C w‖ ≤ L * ‖w - w₀‖ := by
    intro w hw
    have hconv : Convex ℝ (Metric.closedBall w₀ (r / 2)) := convex_closedBall w₀ (r / 2)
    have hdiff : ∀ z ∈ Metric.closedBall w₀ (r / 2),
        DifferentiableAt ℝ (reducedField Γ₁ Γ₂ C) z := fun z hz ↦
      (analyticOnNhd_reducedField Γ₁ Γ₂ C hΓ₂ z (hr_ball_dom
        (Metric.closedBall_subset_closedBall (half_le_self hr_pos.le) hz))).differentiableAt
    have hbd : ∀ z ∈ Metric.closedBall w₀ (r / 2),
        ‖fderiv ℝ (reducedField Γ₁ Γ₂ C) z‖ ≤ L := fun z hz ↦
      (hL_raw z hz).trans (le_max_left _ _)
    have hmv := hconv.norm_image_sub_le_of_norm_fderiv_le hdiff hbd
      (Metric.mem_closedBall_self (half_pos hr_pos).le) hw
    rwa [hrel, sub_zero] at hmv
  let δ : ℝ := (r / 4) * Real.exp (-(L + 1) * T)
  have hδ_pos : 0 < δ := mul_pos (by positivity) (Real.exp_pos _)
  refine ⟨δ, hδ_pos, r, hr_pos, hr_ball_dom, fun w₁ hw₁ ↦ ?_, hdrift_of_ball⟩
  have hw₁_U : w₁ ∈ U := by
    rw [Metric.mem_ball] at hw₁ ⊢
    have hle : Real.exp (-(L + 1) * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hδ_lt : δ < r := by
      dsimp only [δ]
      calc (r / 4) * Real.exp (-(L + 1) * T) ≤ (r / 4) * 1 :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ < r := by linarith
    exact lt_trans hw₁ hδ_lt
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, _, _, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open hU_open hv_cd hw₁_U
  let W : ℝ → ℝ := fun t ↦ Real.exp (-2 * (L + 1) * t) * ‖γ t - w₀‖ ^ 2
  have hW_le_of_bound : ∀ {T₁ : ℝ}, 0 < T₁ → Set.Ico 0 T₁ ⊆ J →
      (∀ s ∈ Set.Ico 0 T₁, ‖γ s - w₀‖ ≤ r / 2) →
      ∀ s ∈ Set.Ico 0 T₁, W s ≤ W 0 := fun {T₁} _ hsub hbd_r ↦ by
    let W' : ℝ → ℝ := fun s ↦ Real.exp (-2 * (L + 1) * s) *
      (-2 * (L + 1) * ‖γ s - w₀‖ ^ 2 +
        2 * @inner ℝ ℂ _ (γ s - w₀) (reducedField Γ₁ Γ₂ C (γ s)))
    refine ODE.le_of_hasDerivWithinAt_nonpos_of_gt (y := W) (y' := W') (T := T₁) (B := W 0)
      (fun s hs ↦ (((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousAt).mul
        (((hγ_sol s (hsub hs)).2.continuousAt.sub
          continuousAt_const).norm.pow 2)).continuousWithinAt) ?_ le_rfl ?_
    · intro s hs
      have hd_diff : HasDerivAt (fun u ↦ γ u - w₀) (reducedField Γ₁ Γ₂ C (γ s)) s :=
        (hγ_sol s (hsub hs)).2.sub_const w₀
      have hd_sq : HasDerivAt (fun u ↦ ‖γ u - w₀‖ ^ 2)
          (2 * @inner ℝ ℂ _ (γ s - w₀) (reducedField Γ₁ Γ₂ C (γ s))) s := by
        have hsq : HasDerivAt (fun u ↦ ‖γ u - w₀‖ ^ 2)
            (@inner ℝ ℂ _ (γ s - w₀) (reducedField Γ₁ Γ₂ C (γ s)) +
              @inner ℝ ℂ _ (reducedField Γ₁ Γ₂ C (γ s)) (γ s - w₀)) s := by
          simpa only [real_inner_self_eq_norm_sq] using HasDerivAt.inner ℝ hd_diff hd_diff
        exact hsq.congr_deriv
          (by rw [real_inner_comm (reducedField Γ₁ Γ₂ C (γ s)) (γ s - w₀), two_mul])
      have hd_exp : HasDerivAt (fun u ↦ Real.exp (-2 * (L + 1) * u))
          (-2 * (L + 1) * Real.exp (-2 * (L + 1) * s)) s :=
        (((hasDerivAt_id' s).const_mul (-2 * (L + 1))).exp).congr_deriv (by ring)
      exact (hd_exp.mul hd_sq).hasDerivWithinAt.congr_deriv (by dsimp only [W']; ring)
    · intro s hs _
      have hin : @inner ℝ ℂ _ (γ s - w₀) (reducedField Γ₁ Γ₂ C (γ s)) ≤
          ‖γ s - w₀‖ * ‖reducedField Γ₁ Γ₂ C (γ s)‖ := real_inner_le_norm _ _
      have hfl := hLip (γ s) (Metric.mem_closedBall.mpr (Complex.dist_eq (γ s) w₀ ▸ hbd_r s hs))
      have hin_le : @inner ℝ ℂ _ (γ s - w₀) (reducedField Γ₁ Γ₂ C (γ s)) ≤
          L * ‖γ s - w₀‖ ^ 2 := by
        calc @inner ℝ ℂ _ (γ s - w₀) (reducedField Γ₁ Γ₂ C (γ s))
            ≤ ‖γ s - w₀‖ * ‖reducedField Γ₁ Γ₂ C (γ s)‖ := hin
          _ ≤ ‖γ s - w₀‖ * (L * ‖γ s - w₀‖) :=
              mul_le_mul_of_nonneg_left hfl (norm_nonneg _)
          _ = L * ‖γ s - w₀‖ ^ 2 := by ring
      have h0 : -2 * (L + 1) * ‖γ s - w₀‖ ^ 2 +
          2 * @inner ℝ ℂ _ (γ s - w₀) (reducedField Γ₁ Γ₂ C (γ s)) ≤ 0 := by
        nlinarith [sq_nonneg ‖γ s - w₀‖]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h0
  have hW0_norm : ‖γ 0 - w₀‖ ≤ r / 4 := by
    rw [hγ0]
    have hle : Real.exp (-(L + 1) * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc ‖w₁ - w₀‖ ≤ δ := Complex.dist_eq w₁ w₀ ▸ (Metric.mem_ball.mp hw₁).le
      _ = (r / 4) * Real.exp (-(L + 1) * T) := rfl
      _ ≤ (r / 4) * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = r / 4 := mul_one _
  have hnorm_bound_on : ∀ {T₁ : ℝ}, 0 < T₁ → T₁ ≤ T → Set.Ico 0 T₁ ⊆ J →
      ∀ t ∈ Set.Ico 0 T₁, ‖γ t - w₀‖ ≤ r / 4 := fun {T₁} hT₁ hT₁_le hsub ↦ by
    have hlt_r2 : ∀ t ∈ Set.Ico 0 T₁, ‖γ t - w₀‖ < r / 2 := fun t ht ↦ by
      by_contra hge
      rw [not_lt] at hge
      let S_bad : Set ℝ := {s ∈ Set.Ico 0 T₁ | r / 2 ≤ ‖γ s - w₀‖}
      have hSne : S_bad.Nonempty := ⟨t, ht, hge⟩
      have hS_bdd : BddBelow S_bad := ⟨0, fun s hs ↦ hs.1.1⟩
      let s₀ : ℝ := sInf S_bad
      have hs₀_mem_Icc : s₀ ∈ Set.Icc 0 t :=
        ⟨le_csInf hSne fun s hs ↦ hs.1.1, csInf_le hS_bdd ⟨ht, hge⟩⟩
      have hs₀_Ico : s₀ ∈ Set.Ico 0 T₁ := ⟨hs₀_mem_Icc.1, lt_of_le_of_lt hs₀_mem_Icc.2 ht.2⟩
      have hs₀_J : s₀ ∈ J := hsub hs₀_Ico
      have hs₀_pos : 0 < s₀ := by
        by_contra h0
        have h0_eq : s₀ = 0 := le_antisymm (not_lt.mp h0) hs₀_mem_Icc.1
        have hcont0 : ContinuousAt (fun s ↦ ‖γ s - w₀‖) 0 :=
          ((hγ_sol 0 h0J).2.continuousAt.sub continuousAt_const).norm
        have hlt_nhd : ∀ᶠ s in 𝓝 0, ‖γ s - w₀‖ < r / 2 :=
          hcont0.eventually (Iio_mem_nhds (by linarith))
        rw [Metric.eventually_nhds_iff] at hlt_nhd
        obtain ⟨d, hd_pos, hd⟩ := hlt_nhd
        have hs₀_lt : sInf S_bad < min d T₁ := by
          change s₀ < min d T₁; rw [h0_eq]; exact lt_min hd_pos hT₁
        obtain ⟨s, hs_bad, hs_lt⟩ := exists_lt_of_csInf_lt hSne hs₀_lt
        have hdist : dist s 0 < d := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hs_bad.1.1]
          exact lt_of_lt_of_le hs_lt (min_le_left _ _)
        linarith [hd hdist, hs_bad.2]
      have hbefore : ∀ s ∈ Set.Ico 0 s₀, ‖γ s - w₀‖ ≤ r / 2 := fun s hs ↦ by
        by_contra hs_gt
        have hs_bad : s ∈ S_bad := ⟨⟨hs.1, lt_trans hs.2 hs₀_Ico.2⟩, (not_le.mp hs_gt).le⟩
        exact (not_lt.mpr (csInf_le hS_bdd hs_bad)) hs.2
      have hW_dec : W s₀ ≤ W 0 := by
        have hsub0 : Set.Ico 0 s₀ ⊆ J := fun s hs ↦ hsub ⟨hs.1, lt_trans hs.2 hs₀_Ico.2⟩
        have hle_on := hW_le_of_bound hs₀_pos hsub0 hbefore
        have hW_cont : ContinuousAt W s₀ :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.mul
            (((hγ_sol s₀ hs₀_J).2.continuousAt.sub continuousAt_const).norm.pow 2)
        exact le_of_tendsto (hW_cont.tendsto.mono_left nhdsWithin_le_nhds) (by
          filter_upwards [Ioo_mem_nhdsLT hs₀_pos] with s hs
          exact hle_on s ⟨hs.1.le, hs.2⟩)
      have hs₀_ge : r / 2 ≤ ‖γ s₀ - w₀‖ := by
        have hcont_s0 : ContinuousAt (fun s ↦ ‖γ s - w₀‖) s₀ :=
          ((hγ_sol s₀ hs₀_J).2.continuousAt.sub continuousAt_const).norm
        by_contra hlt
        obtain ⟨d, hd_pos, hd⟩ := Metric.eventually_nhds_iff.mp
          (hcont_s0.eventually (Iio_mem_nhds (not_le.mp hlt)))
        obtain ⟨s, hs_bad, hs_lt⟩ := exists_lt_of_csInf_lt hSne (lt_add_of_pos_right s₀ hd_pos)
        have hs_dist : dist s s₀ < d := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hS_bdd hs_bad))]
          linarith
        linarith [hd hs_dist, hs_bad.2]
      have hW_s₀ : ‖γ s₀ - w₀‖ ^ 2 ≤ Real.exp (2 * (L + 1) * s₀) * ‖w₁ - w₀‖ ^ 2 := by
        have h0 : W 0 = ‖w₁ - w₀‖ ^ 2 := by simp [W, hγ0]
        rw [h0] at hW_dec
        dsimp only [W] at hW_dec
        have heq : Real.exp (2 * (L + 1) * s₀) * (Real.exp (-2 * (L + 1) * s₀) *
            ‖γ s₀ - w₀‖ ^ 2) = ‖γ s₀ - w₀‖ ^ 2 := by
          rw [← mul_assoc, ← Real.exp_add,
            show 2 * (L + 1) * s₀ + -2 * (L + 1) * s₀ = 0 by ring, Real.exp_zero, one_mul]
        rw [← heq]
        exact mul_le_mul_of_nonneg_left hW_dec (Real.exp_pos _).le
      have hpow_exp : Real.exp (2 * (L + 1) * s₀) ≤ (Real.exp ((L + 1) * T)) ^ 2 := by
        rw [← Real.exp_nat_mul]
        simp only [Nat.cast_ofNat]
        exact Real.exp_le_exp.mpr (by
          have : s₀ ≤ T := hs₀_Ico.2.le.trans hT₁_le
          nlinarith [hL_nn])
      have hbd_sq : ‖γ s₀ - w₀‖ ^ 2 ≤ (r / 4) ^ 2 := by
        have h1 : Real.exp ((L + 1) * T) * ‖w₁ - w₀‖ ≤ r / 4 := by
          have hδ' : ‖w₁ - w₀‖ ≤ δ := Complex.dist_eq w₁ w₀ ▸ (Metric.mem_ball.mp hw₁).le
          calc Real.exp ((L + 1) * T) * ‖w₁ - w₀‖
              ≤ Real.exp ((L + 1) * T) * ((r / 4) * Real.exp (-(L + 1) * T)) :=
                mul_le_mul_of_nonneg_left hδ' (Real.exp_pos _).le
            _ = (r / 4) * (Real.exp ((L + 1) * T) * Real.exp (-(L + 1) * T)) := by ring
            _ = r / 4 := by
              rw [← Real.exp_add, show (L + 1) * T + -(L + 1) * T = 0 by ring,
                Real.exp_zero, mul_one]
        have h2 : Real.exp (2 * (L + 1) * s₀) * ‖w₁ - w₀‖ ^ 2 ≤
            (Real.exp ((L + 1) * T) * ‖w₁ - w₀‖) ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right hpow_exp (sq_nonneg _)
        have hnonneg : -(r / 4) ≤ Real.exp ((L + 1) * T) * ‖w₁ - w₀‖ := by
          linarith [hr_pos.le,
            mul_nonneg (Real.exp_pos ((L + 1) * T)).le (norm_nonneg (w₁ - w₀))]
        have h3 : (Real.exp ((L + 1) * T) * ‖w₁ - w₀‖) ^ 2 ≤ (r / 4) ^ 2 :=
          sq_le_sq' hnonneg h1
        exact hW_s₀.trans (h2.trans h3)
      nlinarith
    intro t ht
    have hW_dec := hW_le_of_bound hT₁ hsub (fun s hs ↦ (hlt_r2 s hs).le) t ht
    have hW_t : ‖γ t - w₀‖ ^ 2 ≤ Real.exp (2 * (L + 1) * t) * ‖w₁ - w₀‖ ^ 2 := by
      have h0 : W 0 = ‖w₁ - w₀‖ ^ 2 := by simp [W, hγ0]
      rw [h0] at hW_dec
      dsimp only [W] at hW_dec
      have heq : Real.exp (2 * (L + 1) * t) * (Real.exp (-2 * (L + 1) * t) *
          ‖γ t - w₀‖ ^ 2) = ‖γ t - w₀‖ ^ 2 := by
        rw [← mul_assoc, ← Real.exp_add,
          show 2 * (L + 1) * t + -2 * (L + 1) * t = 0 by ring, Real.exp_zero, one_mul]
      rw [← heq]
      exact mul_le_mul_of_nonneg_left hW_dec (Real.exp_pos _).le
    have hpow_exp : Real.exp (2 * (L + 1) * t) ≤ (Real.exp ((L + 1) * T)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      simp only [Nat.cast_ofNat]
      exact Real.exp_le_exp.mpr (by
        have : t ≤ T := ht.2.le.trans hT₁_le
        nlinarith [hL_nn, ht.1])
    have h1 : Real.exp ((L + 1) * T) * ‖w₁ - w₀‖ ≤ r / 4 := by
      have hδ' : ‖w₁ - w₀‖ ≤ δ := Complex.dist_eq w₁ w₀ ▸ (Metric.mem_ball.mp hw₁).le
      calc Real.exp ((L + 1) * T) * ‖w₁ - w₀‖
          ≤ Real.exp ((L + 1) * T) * ((r / 4) * Real.exp (-(L + 1) * T)) :=
            mul_le_mul_of_nonneg_left hδ' (Real.exp_pos _).le
        _ = (r / 4) * (Real.exp ((L + 1) * T) * Real.exp (-(L + 1) * T)) := by ring
        _ = r / 4 := by
          rw [← Real.exp_add, show (L + 1) * T + -(L + 1) * T = 0 by ring,
            Real.exp_zero, mul_one]
    have h2 : Real.exp (2 * (L + 1) * t) * ‖w₁ - w₀‖ ^ 2 ≤
        (Real.exp ((L + 1) * T) * ‖w₁ - w₀‖) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hpow_exp (sq_nonneg _)
    have hnonneg : -(r / 4) ≤ Real.exp ((L + 1) * T) * ‖w₁ - w₀‖ := by
      linarith [hr_pos.le,
        mul_nonneg (Real.exp_pos ((L + 1) * T)).le (norm_nonneg (w₁ - w₀))]
    have h3 : (Real.exp ((L + 1) * T) * ‖w₁ - w₀‖) ^ 2 ≤ (r / 4) ^ 2 :=
      sq_le_sq' hnonneg h1
    have hsq_le : ‖γ t - w₀‖ ^ 2 ≤ (r / 4) ^ 2 := hW_t.trans (h2.trans h3)
    by_contra hgt
    rw [not_le] at hgt
    nlinarith [norm_nonneg (γ t - w₀)]
  have hIcc_sub : Set.Icc 0 T ⊆ J := by
    by_contra hnot
    rw [Set.not_subset] at hnot
    obtain ⟨t_bad, ht_bad, ht_bad_not⟩ := hnot
    have hBdd : BddAbove J := ⟨t_bad, fun t ht ↦ by
      by_contra hlt
      exact ht_bad_not (hJ_ord.out h0J ht ⟨ht_bad.1, (not_le.mp hlt).le⟩)⟩
    have hsSup_pos : 0 < sSup J := by
      obtain ⟨r_J, hr_J, hball_J⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
      have hmem : r_J / 2 ∈ J := hball_J (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr_J)]
        exact half_lt_self hr_J)
      exact lt_of_lt_of_le (half_pos hr_J) (le_csSup hBdd hmem)
    have hsSup_le_T : sSup J ≤ T :=
      (csSup_le (Set.nonempty_of_mem h0J) fun t ht ↦ by
        by_contra hlt
        exact ht_bad_not (hJ_ord.out h0J ht ⟨ht_bad.1, (not_le.mp hlt).le⟩)).trans ht_bad.2
    have hIco_sub : Set.Ico 0 (sSup J) ⊆ J := fun s hs ↦ by
      obtain ⟨t₁, ht₁, hst₁⟩ := exists_lt_of_lt_csSup (Set.nonempty_of_mem h0J) hs.2
      exact hJ_ord.out h0J ht₁ ⟨hs.1, hst₁.le⟩
    have htrap := hnorm_bound_on hsSup_pos hsSup_le_T hIco_sub
    have hesc := hescape hBdd (Metric.closedBall w₀ (r / 4)) (isCompact_closedBall _ _)
      (Metric.closedBall_subset_ball (by linarith))
    obtain ⟨s, hs_esc, hs_Ioo⟩ := (hesc.and (Ioo_mem_nhdsLT hsSup_pos)).exists
    exact hs_esc (Metric.mem_closedBall.mpr (Complex.dist_eq (γ s) w₀ ▸
      htrap s ⟨hs_Ioo.1.le, hs_Ioo.2⟩))
  have hIco_bd := hnorm_bound_on hT le_rfl (fun t ht ↦ hIcc_sub ⟨ht.1, ht.2.le⟩)
  have hT_bd : ‖γ T - w₀‖ ≤ r / 4 := by
    have hcont_T : ContinuousAt (fun t ↦ ‖γ t - w₀‖) T :=
      ((hγ_sol T (hIcc_sub ⟨hT.le, le_rfl⟩)).2.continuousAt.sub continuousAt_const).norm
    exact le_of_tendsto (hcont_T.tendsto.mono_left nhdsWithin_le_nhds) (by
      filter_upwards [Ioo_mem_nhdsLT hT] with s hs
      exact hIco_bd s ⟨hs.1.le, hs.2⟩)
  have hball_Icc : ∀ t ∈ Set.Icc (0 : ℝ) T, γ t ∈ Metric.ball w₀ r := fun t ht ↦ by
    rw [Metric.mem_ball, Complex.dist_eq]
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · linarith
    · exact lt_of_le_of_lt (hIco_bd t ⟨ht.1, hlt⟩) (by linarith)
  obtain ⟨S, hS_eq, hS_x2⟩ := twoVortexODESolution_of_reduced_Icc hΓ₂ hT
    (fun t ht ↦ ⟨hU_sub (hγ_sol t (hIcc_sub ht)).1, (hγ_sol t (hIcc_sub ht)).2⟩) 0
  have hS_w1 : (S.xi 0 : ℂ) + Complex.I * S.y₁ 0 = w₁ := by
    have h0 := hS_eq 0 ⟨le_rfl, hT.le⟩
    rw [h0.2.2, h0.1, mul_comm Complex.I _, Complex.re_add_im, hγ0]
  have hS_C : Γ₁ * S.y₁ 0 + Γ₂ * S.y₂ 0 = C := by
    have h0 := hS_eq 0 ⟨le_rfl, hT.le⟩
    rw [h0.1, h0.2.1]; field_simp [hΓ₂]; ring
  have hS_ball : ∀ t ∈ Set.Icc (0 : ℝ) T, (S.xi t : ℂ) + Complex.I * S.y₁ t ∈ Metric.ball w₀ r :=
    fun t ht ↦ by
      have ht' := hS_eq t ht
      rw [ht'.2.2, ht'.1, mul_comm Complex.I _, Complex.re_add_im]
      exact hball_Icc t ht
  exact ⟨S, hS_x2, hS_w1, hS_C, hS_ball, hdrift_of_ball S hS_C hS_ball⟩

end Papers.arxiv_2202_06175

end
