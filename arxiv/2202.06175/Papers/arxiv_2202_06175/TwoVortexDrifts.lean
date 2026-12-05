module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nataliya A. Balabanova, "A Hamiltonian approach for point vortices on non-orientable surfaces II:
the Klein bottle", arXiv:2202.06175v1, https://arxiv.org/abs/2202.06175.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Papers.arxiv_2202_06175.TwoVortexPeriodic

/-!
# Horizontal Drift Integrals in Regions I and II (Section 5)

Formalization of the nonzero horizontal translational drift integrals along Region I and Region II
periodic orbits in Section 5 of `main.tex`
(`arXiv:2202.06175v1`, Theorem 5.3, lines 1027–1037):

- `twoVortex_regionI_nonzero_xDrift` and `twoVortex_regionI_nonzero_xDrift_momentum`: periodic
  Region I trajectories around $y_0 = (k\pi\Gamma_2 + C)/(\Gamma_1 + \Gamma_2)$ carry equal
  nonzero horizontal drift integrals $\int_0^T \dot{x}_1\,\mathrm{d}t =
  \int_0^T \dot{x}_2\,\mathrm{d}t \neq 0$ whenever $v_1(\Gamma_1 + \Gamma_2, y_0) \neq 0$ (or for
  $k = 0$ with $y_0 \in [-\pi/2, \pi/2]$ whenever
  $C \notin \{0, \pm\frac{\pi}{4}(\Gamma_1 + \Gamma_2), \pm\frac{\pi}{2}(\Gamma_1 + \Gamma_2)\}$).
- `twoVortex_regionII_nonzero_xDrift` and `twoVortex_regionII_nonzero_xDrift_momentum`: periodic
  Region II trajectories around opposite-copy singularities on $\xi = \pm\pi$ carry equal nonzero
  horizontal drift integrals whenever $v_1(\Gamma_1 - \Gamma_2, y_0) \neq 0$ (for $k = 0$ with
  $y_0 \in [-\pi/2, \pi/2]$, whenever
  $C \notin \{0, \pm\frac{\pi}{4}(\Gamma_1 - \Gamma_2), \pm\frac{\pi}{2}(\Gamma_1 - \Gamma_2)\}$).

## Main declarations

- `nonzero_xDrift_of_close_linear`
- `twoVortex_regionI_nonzero_xDrift`, `twoVortex_regionI_nonzero_xDrift_momentum`
- `twoVortex_regionII_nonzero_xDrift`, `twoVortex_regionII_nonzero_xDrift_momentum`

## Source correspondence

- `main.tex` (`arXiv:2202.06175v1`), Section 5, Theorem 5.3
  (lines 1027–1037).

## Source discrepancies

None beyond those documented in `TwoVortexClassification.lean` and `README.md`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Topology
open scoped ComplexConjugate Real UpperHalfPlane

namespace Papers.arxiv_2202_06175

/-! ### 1. Lattice Periodicity of Two-Vortex Horizontal Velocities -/

private lemma int_shift_eq_real' (F : ℤ → ℝ) (hstep : ∀ r : ℤ, F (r + 1) = F r) (m : ℤ) :
    F m = F 0 := by
  induction m using Int.induction_on with
  | zero => rfl
  | succ k ih => simpa [Int.natCast_add] using (hstep k).trans ih
  | pred k ih =>
    have hs := hstep (-(k : ℤ) - 1)
    rw [show (-(k : ℤ) - 1) + 1 = -(k : ℤ) by ring] at hs
    exact hs.symm.trans ih

private lemma logDeriv_thetaOne_sub_pi_mul_tau {w : ℂ} (hw : tauHalf.thetaOne w ≠ 0) :
    logDeriv tauHalf.thetaOne (w - (π : ℂ) * (tauHalf : ℂ)) =
      2 * Complex.I + logDeriv tauHalf.thetaOne w := by
  have hne : tauHalf.thetaOne (w - (π : ℂ) * (tauHalf : ℂ)) ≠ 0 := by
    intro h0
    apply hw
    rw [show w = (w - (π : ℂ) * (tauHalf : ℂ)) + (π : ℂ) * (tauHalf : ℂ) by ring,
      UpperHalfPlane.thetaOne_add_pi_mul_tau, h0, mul_zero]
  have hsh := UpperHalfPlane.logDeriv_thetaOne_add_pi_mul_tau tauHalf hne
  rw [show (w - (π : ℂ) * (tauHalf : ℂ)) + (π : ℂ) * (tauHalf : ℂ) = w by ring] at hsh
  linear_combination -hsh

private lemma logDeriv_thetaTwo_add_pi_mul_tau' {w : ℂ} (hw : tauHalf.thetaTwo w ≠ 0) :
    logDeriv tauHalf.thetaTwo (w + (π : ℂ) * (tauHalf : ℂ)) =
      -2 * Complex.I + logDeriv tauHalf.thetaTwo w := by
  have hfun : (tauHalf.thetaOne ∘ fun u : ℂ ↦ u + (π : ℂ) / 2) = tauHalf.thetaTwo :=
    funext fun u ↦ (UpperHalfPlane.thetaTwo_def tauHalf u).symm
  have hshift : ∀ z : ℂ, logDeriv tauHalf.thetaOne (z + (π : ℂ) / 2) =
      logDeriv tauHalf.thetaTwo z := fun z ↦ by
    have hcomp := (UpperHalfPlane.differentiable_thetaOne tauHalf (z + π / 2)).hasDerivAt.scomp z
      ((hasDerivAt_id' z).add_const ((π : ℂ) / 2))
    rw [hfun, one_smul] at hcomp
    have hderiv := hcomp.unique (UpperHalfPlane.differentiable_thetaTwo tauHalf z).hasDerivAt
    rw [logDeriv_apply, logDeriv_apply, hderiv, UpperHalfPlane.thetaTwo_def]
  have hw1 : tauHalf.thetaOne (w + (π : ℂ) / 2) ≠ 0 := by rwa [← UpperHalfPlane.thetaTwo_def]
  rw [← hshift, ← hshift,
    show w + (π : ℂ) * (tauHalf : ℂ) + (π : ℂ) / 2 =
      (w + (π : ℂ) / 2) + (π : ℂ) * (tauHalf : ℂ) by ring,
    UpperHalfPlane.logDeriv_thetaOne_add_pi_mul_tau tauHalf hw1]

private lemma logDeriv_thetaTwo_sub_pi_mul_tau' {w : ℂ} (hw : tauHalf.thetaTwo w ≠ 0) :
    logDeriv tauHalf.thetaTwo (w - (π : ℂ) * (tauHalf : ℂ)) =
      2 * Complex.I + logDeriv tauHalf.thetaTwo w := by
  have hne : tauHalf.thetaTwo (w - (π : ℂ) * (tauHalf : ℂ)) ≠ 0 := by
    intro h0
    apply hw
    rw [UpperHalfPlane.thetaTwo_def,
      show w + (π : ℂ) / 2 =
        ((w - (π : ℂ) * (tauHalf : ℂ)) + (π : ℂ) / 2) + (π : ℂ) * (tauHalf : ℂ) by ring,
      UpperHalfPlane.thetaOne_add_pi_mul_tau, ← UpperHalfPlane.thetaTwo_def, h0, mul_zero]
  have hsh := logDeriv_thetaTwo_add_pi_mul_tau' hne
  rw [show (w - (π : ℂ) * (tauHalf : ℂ)) + (π : ℂ) * (tauHalf : ℂ) = w by ring] at hsh
  linear_combination -hsh

private lemma logDeriv_thetaOne_add_pi_c (w : ℂ) :
    logDeriv tauHalf.thetaOne (w + (π : ℂ)) = logDeriv tauHalf.thetaOne w :=
  UpperHalfPlane.logDeriv_thetaOne_add_pi tauHalf w

private lemma logDeriv_thetaTwo_add_pi_c (w : ℂ) :
    logDeriv tauHalf.thetaTwo (w + (π : ℂ)) = logDeriv tauHalf.thetaTwo w := by
  have hfun : (tauHalf.thetaOne ∘ fun u : ℂ ↦ u + (π : ℂ) / 2) = tauHalf.thetaTwo :=
    funext fun u ↦ (UpperHalfPlane.thetaTwo_def tauHalf u).symm
  have hshift : ∀ z : ℂ, logDeriv tauHalf.thetaOne (z + (π : ℂ) / 2) =
      logDeriv tauHalf.thetaTwo z := fun z ↦ by
    have hcomp := (UpperHalfPlane.differentiable_thetaOne tauHalf (z + π / 2)).hasDerivAt.scomp z
      ((hasDerivAt_id' z).add_const ((π : ℂ) / 2))
    rw [hfun, one_smul] at hcomp
    have hderiv := hcomp.unique (UpperHalfPlane.differentiable_thetaTwo tauHalf z).hasDerivAt
    rw [logDeriv_apply, logDeriv_apply, hderiv, UpperHalfPlane.thetaTwo_def]
  rw [← hshift, ← hshift, show w + (π : ℂ) + (π : ℂ) / 2 = (w + (π : ℂ) / 2) + (π : ℂ) by ring,
    logDeriv_thetaOne_add_pi_c]

private lemma twoVortexVelX_add_two_pi_second (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) (m : ℤ) :
    twoVortexVelX₁ Γ₁ Γ₂ z₁ (z₂ + 2 * (π : ℂ) * m) = twoVortexVelX₁ Γ₁ Γ₂ z₁ z₂ ∧
      twoVortexVelX₂ Γ₁ Γ₂ z₁ (z₂ + 2 * (π : ℂ) * m) = twoVortexVelX₂ Γ₁ Γ₂ z₁ z₂ := by
  have hstep : ∀ (f : ℂ → ℝ), (∀ w, f (w + 2 * (π : ℂ)) = f w) →
      ∀ w, f (w + 2 * (π : ℂ) * (m : ℂ)) = f w := fun f hf w ↦
    by simpa using int_shift_eq_real' (fun r ↦ f (w + 2 * (π : ℂ) * (r : ℂ))) (fun r ↦ by
      rw [show w + 2 * (π : ℂ) * ((r + 1 : ℤ) : ℂ) =
        (w + 2 * (π : ℂ) * (r : ℂ)) + 2 * (π : ℂ) by push_cast; ring]
      exact hf _) m
  have h1 : ∀ w : ℂ, twoVortexVelX₁ Γ₁ Γ₂ z₁ (w + 2 * (π : ℂ)) = twoVortexVelX₁ Γ₁ Γ₂ z₁ w := by
    intro w
    rw [twoVortexVelX₁_def, twoVortexVelX₁_def]
    have ha1 : (z₁ - (w + 2 * (π : ℂ))) / 2 = (z₁ - w) / 2 + (-1 : ℤ) * (π : ℂ) := by ring
    have ha2 : (z₁ - star (w + 2 * (π : ℂ))) / 2 =
        (z₁ - star w) / 2 + (-1 : ℤ) * (π : ℂ) := by
      simp only [Complex.star_def, map_add, map_mul, map_ofNat, Complex.conj_ofReal]
      ring
    have him : (w + 2 * (π : ℂ)).im = w.im := by simp
    have hs1 : ∀ u : ℂ, logDeriv tauHalf.thetaOne (u + (-1 : ℤ) * (π : ℂ)) =
        logDeriv tauHalf.thetaOne u := fun u ↦ by
      have h := logDeriv_thetaOne_add_pi_c (u + (-1 : ℤ) * (π : ℂ))
      rw [show u + (-1 : ℤ) * (π : ℂ) + (π : ℂ) = u by push_cast; ring] at h
      exact h.symm
    have hs2 : ∀ u : ℂ, logDeriv tauHalf.thetaTwo (u + (-1 : ℤ) * (π : ℂ)) =
        logDeriv tauHalf.thetaTwo u := fun u ↦ by
      have h := logDeriv_thetaTwo_add_pi_c (u + (-1 : ℤ) * (π : ℂ))
      rw [show u + (-1 : ℤ) * (π : ℂ) + (π : ℂ) = u by push_cast; ring] at h
      exact h.symm
    rw [ha1, ha2, hs1, hs2, him]
  have h2 : ∀ w : ℂ, twoVortexVelX₂ Γ₁ Γ₂ z₁ (w + 2 * (π : ℂ)) = twoVortexVelX₂ Γ₁ Γ₂ z₁ w := by
    intro w
    rw [twoVortexVelX₂_def, twoVortexVelX₂_def]
    have ha1 : ((w + 2 * (π : ℂ)) - z₁) / 2 = (w - z₁) / 2 + (π : ℂ) := by ring
    have ha2 : ((w + 2 * (π : ℂ)) - star z₁) / 2 = (w - star z₁) / 2 + (π : ℂ) := by ring
    have him : (w + 2 * (π : ℂ)).im = w.im := by simp
    rw [ha1, ha2, logDeriv_thetaOne_add_pi_c, logDeriv_thetaTwo_add_pi_c, him]
  exact ⟨hstep _ h1 z₂, hstep _ h2 z₂⟩

private lemma nonColliding_add_two_pi_second {z₁ z₂ : ℂ} (m : ℤ)
    (hz : NonCollidingKleinComplex ![z₁, z₂]) :
    NonCollidingKleinComplex ![z₁, z₂ + 2 * (π : ℂ) * m] := by
  rw [nonCollidingKleinComplex_iff] at hz ⊢
  have heq : coordToTorus (z₂ + 2 * (π : ℂ) * m) = coordToTorus z₂ := by
    rw [coordToTorus_eq_iff]; exact ⟨m, 0, by ring⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  · simpa [heq] using hz 0 1 (by decide)
  · simpa [heq] using hz 1 0 (by decide)

private lemma twoVortexVelX_add_I_mul_pi_second {Γ₁ Γ₂ : ℝ} {z₁ z₂ : ℂ}
    (hz : NonCollidingKleinComplex ![z₁, z₂]) :
    twoVortexVelX₁ Γ₁ Γ₂ z₁ (z₂ + Complex.I * (π : ℂ)) = twoVortexVelX₁ Γ₁ Γ₂ z₁ z₂ ∧
      twoVortexVelX₂ Γ₁ Γ₂ z₁ (z₂ + Complex.I * (π : ℂ)) = twoVortexVelX₂ Γ₁ Γ₂ z₁ z₂ := by
  have hnc := (nonCollidingKleinComplex_iff_theta _).mp hz
  have h01 := hnc 0 1 (by decide)
  have h10 := hnc 1 0 (by decide)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h01 h10
  have hpt : Complex.I * (π : ℂ) / 2 = (π : ℂ) * (tauHalf : ℂ) := by
    rw [coe_tauHalf]; push_cast; ring
  constructor
  · rw [twoVortexVelX₁_def, twoVortexVelX₁_def]
    have ha1 : (z₁ - (z₂ + Complex.I * (π : ℂ))) / 2 =
        (z₁ - z₂) / 2 - (π : ℂ) * (tauHalf : ℂ) := by rw [← hpt]; ring
    have ha2 : (z₁ - star (z₂ + Complex.I * (π : ℂ))) / 2 =
        (z₁ - star z₂) / 2 + (π : ℂ) * (tauHalf : ℂ) := by
      simp only [Complex.star_def, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [← hpt]; ring
    have him : (z₂ + Complex.I * (π : ℂ)).im = z₂.im + π := by simp
    rw [ha1, ha2, logDeriv_thetaOne_sub_pi_mul_tau h01.1,
      logDeriv_thetaTwo_add_pi_mul_tau' h01.2, Complex.add_im, Complex.add_im, him]
    have hi2 : (2 * Complex.I).im = 2 := by simp
    have hi_neg2 : (-2 * Complex.I).im = -2 := by simp
    rw [hi2, hi_neg2]
    field_simp [Real.pi_ne_zero]
    ring
  · rw [twoVortexVelX₂_def, twoVortexVelX₂_def]
    have ha1 : ((z₂ + Complex.I * (π : ℂ)) - z₁) / 2 =
        (z₂ - z₁) / 2 + (π : ℂ) * (tauHalf : ℂ) := by rw [← hpt]; ring
    have ha2 : ((z₂ + Complex.I * (π : ℂ)) - star z₁) / 2 =
        (z₂ - star z₁) / 2 + (π : ℂ) * (tauHalf : ℂ) := by rw [← hpt]; ring
    have him : (z₂ + Complex.I * (π : ℂ)).im = z₂.im + π := by simp
    have hper : oneVortexVelX Γ₂ (z₂.im + π) = oneVortexVelX Γ₂ z₂.im := by
      rw [show z₂.im + π = (z₂.im + π / 2) + π / 2 by ring,
        oneVortexVelX_periodic, oneVortexVelX_periodic]
    rw [ha1, ha2, UpperHalfPlane.logDeriv_thetaOne_add_pi_mul_tau tauHalf h10.1,
      logDeriv_thetaTwo_add_pi_mul_tau' h10.2, Complex.add_im, Complex.add_im, him, hper]
    simp

private lemma twoVortexVelX_add_I_mul_int_pi_second {Γ₁ Γ₂ : ℝ} {z₁ z₂ : ℂ}
    (hz : NonCollidingKleinComplex ![z₁, z₂]) (k : ℤ) :
    twoVortexVelX₁ Γ₁ Γ₂ z₁ (z₂ + Complex.I * ((k : ℝ) * π : ℝ)) =
        twoVortexVelX₁ Γ₁ Γ₂ z₁ z₂ ∧
      twoVortexVelX₂ Γ₁ Γ₂ z₁ (z₂ + Complex.I * ((k : ℝ) * π : ℝ)) =
        twoVortexVelX₂ Γ₁ Γ₂ z₁ z₂ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    have hnc_m : NonCollidingKleinComplex ![z₁, z₂ + Complex.I * ((m : ℝ) * π : ℝ)] := by
      have hup := nonCollidingKleinComplex_yShift hz 1 m
      convert hup using 1
      ext i; fin_cases i <;> [simp; (simp; push_cast; ring)]
    have hstep := twoVortexVelX_add_I_mul_pi_second (Γ₁ := Γ₁) (Γ₂ := Γ₂) hnc_m
    have harg : z₂ + Complex.I * (((m + 1 : ℤ) : ℝ) * π : ℝ) =
        (z₂ + Complex.I * ((m : ℝ) * π : ℝ)) + Complex.I * (π : ℂ) := by
      push_cast; ring
    rw [harg]
    exact ⟨hstep.1.trans ih.1, hstep.2.trans ih.2⟩
  | pred m ih =>
    let w : ℂ := z₂ + Complex.I * (((-(m : ℤ) - 1 : ℤ) : ℝ) * π : ℝ)
    have hnc_m : NonCollidingKleinComplex ![z₁, w] := by
      have hup := nonCollidingKleinComplex_yShift hz 1 (-(m : ℤ) - 1)
      convert hup using 1
      ext i; fin_cases i <;> [simp; (dsimp only [w]; simp; push_cast; ring)]
    have hstep := twoVortexVelX_add_I_mul_pi_second (Γ₁ := Γ₁) (Γ₂ := Γ₂) hnc_m
    have harg : w + Complex.I * (π : ℂ) = z₂ + Complex.I * (((-(m : ℤ) : ℤ) : ℝ) * π : ℝ) := by
      dsimp only [w]; push_cast; ring
    rw [harg] at hstep
    exact ⟨hstep.1.symm.trans ih.1, hstep.2.symm.trans ih.2⟩

/-! ### 2. Nonzero Horizontal Drift Integrals in Regions I and II (Theorem 5.3) -/

/-- Auxiliary nonzero integral lemma: if $f_1, f_2$ are continuous on $[0, T]$ with equal
integrals and $c_1 f_1(t) + c_2 f_2(t)$ stays within $|V_0|/2$ of $V_0 \neq 0$, then
$\int_0^T f_1(t)\,\mathrm{d}t \neq 0$. -/
theorem nonzero_xDrift_of_close_linear {c₁ c₂ V₀ T : ℝ} (hT : 0 < T) (hV₀ : V₀ ≠ 0)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : ContinuousOn f₁ (Set.Icc 0 T)) (hf₂ : ContinuousOn f₂ (Set.Icc 0 T))
    (heq : (∫ t in (0 : ℝ)..T, f₁ t) = ∫ t in (0 : ℝ)..T, f₂ t)
    (hclose : ∀ t ∈ Set.Icc (0 : ℝ) T, |c₁ * f₁ t + c₂ * f₂ t - V₀| < |V₀| / 2) :
    (∫ t in (0 : ℝ)..T, f₁ t) ≠ 0 := by
  have hi₁ : IntervalIntegrable f₁ MeasureTheory.volume 0 T :=
    (Set.uIcc_of_le hT.le ▸ hf₁).intervalIntegrable
  have hi₂ : IntervalIntegrable f₂ MeasureTheory.volume 0 T :=
    (Set.uIcc_of_le hT.le ▸ hf₂).intervalIntegrable
  have hi_comb : IntervalIntegrable (fun t ↦ c₁ * f₁ t + c₂ * f₂ t) MeasureTheory.volume 0 T :=
    (hi₁.const_mul c₁).add (hi₂.const_mul c₂)
  have hint_comb : (∫ t in (0 : ℝ)..T, c₁ * f₁ t + c₂ * f₂ t) =
      (c₁ + c₂) * ∫ t in (0 : ℝ)..T, f₁ t := by
    rw [intervalIntegral.integral_add (hi₁.const_mul c₁) (hi₂.const_mul c₂),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← heq]
    ring
  intro hz
  rw [hz, mul_zero] at hint_comb
  rcases lt_or_gt_of_ne hV₀ with hV_neg | hV_pos
  · have hhi : ∀ t ∈ Set.Icc (0 : ℝ) T, c₁ * f₁ t + c₂ * f₂ t ≤ V₀ / 2 := fun t ht ↦ by
      have hc := hclose t ht
      rw [abs_of_neg hV_neg] at hc
      linarith [(abs_lt.mp hc).2]
    have hm := intervalIntegral.integral_mono_on hT.le hi_comb
      (ContinuousOn.intervalIntegrable continuousOn_const) hhi
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, hint_comb] at hm
    nlinarith
  · have hlo : ∀ t ∈ Set.Icc (0 : ℝ) T, V₀ / 2 ≤ c₁ * f₁ t + c₂ * f₂ t := fun t ht ↦ by
      have hc := hclose t ht
      rw [abs_of_pos hV_pos] at hc
      linarith [(abs_lt.mp hc).1]
    have hm := intervalIntegral.integral_mono_on hT.le
      (ContinuousOn.intervalIntegrable continuousOn_const) hi_comb hlo
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, hint_comb] at hm
    nlinarith

/-- Nonzero horizontal drift along Region I periodic orbits (Theorem 5.3, lines 1031–1037):
near any Region I collision singularity $y_0 = (k\pi\Gamma_2 + C) / (\Gamma_1 + \Gamma_2)$ with
$\Gamma_1, \Gamma_2 \neq 0$, $\Gamma_1 + \Gamma_2 \neq 0$, and non-vanishing solitary-vortex
velocity $v_1(\Gamma_1 + \Gamma_2, y_0) \neq 0$, there exists a periodic `TwoVortexODESolution`
of period $T > 0$ whose net horizontal drift integrals are equal and strictly nonzero:
$$\int_0^T \dot{x}_1\,\mathrm{d}t = \int_0^T \dot{x}_2\,\mathrm{d}t \neq 0.$$ -/
theorem twoVortex_regionI_nonzero_xDrift {Γ₁ Γ₂ : ℝ} (hΓ₁ : Γ₁ ≠ 0) (hΓ₂ : Γ₂ ≠ 0)
    (hsum : Γ₁ + Γ₂ ≠ 0) (C : ℝ) (k : ℤ)
    (hvel : oneVortexVelX (Γ₁ + Γ₂) (((k : ℝ) * π * Γ₂ + C) / (Γ₁ + Γ₂)) ≠ 0) :
    ∃ (S : TwoVortexODESolution Γ₁ Γ₂ (Set.Ici 0)) (T : ℝ),
      0 < T ∧
      (∀ t ∈ Set.Ici (0 : ℝ), S.xi (t + T) = S.xi t ∧ S.y₁ (t + T) = S.y₁ t ∧
        S.y₂ (t + T) = S.y₂ t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), Γ₁ * S.y₁ t + Γ₂ * S.y₂ t = C) ∧
      (∃ t_half ∈ Set.Ioo (0 : ℝ) T, S.xi t_half < 0 ∧ 0 < S.xi 0) ∧
      (∫ t in (0 : ℝ)..T, twoVortexVelX₁ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t)) =
        (∫ t in (0 : ℝ)..T, twoVortexVelX₂ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t)) ∧
      (∫ t in (0 : ℝ)..T, twoVortexVelX₁ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t)) ≠ 0 := by
  let y₀ : ℝ := ((k : ℝ) * π * Γ₂ + C) / (Γ₁ + Γ₂)
  let V₀ : ℝ := (Γ₁ + Γ₂) * oneVortexVelX (Γ₁ + Γ₂) y₀
  have hV₀ : V₀ ≠ 0 := mul_ne_zero hsum hvel
  have hlim := twoVortex_closePair_velX_limit Γ₁ Γ₂ 0 y₀
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim
  obtain ⟨δ, hδ_pos, hδ⟩ := hlim (|V₀| / 2) (half_pos (abs_pos.mpr hV₀))
  let ε : ℝ := δ / (2 * (2 + |Γ₁ / Γ₂|))
  have hε_pos : 0 < ε := div_pos hδ_pos (by positivity)
  obtain ⟨S, T, hT_pos, hper, hmom, hball, hosc⟩ :=
    twoVortex_regionI_periodic_orbit hΓ₁ hΓ₂ hsum C k hε_pos
  have heq_drift := S.periodic_orbit_xDrift (convex_Ici 0) le_rfl hT_pos.le
    (by simpa using (hper 0 le_rfl).1)
  have hclose : ∀ t ∈ Set.Icc (0 : ℝ) T,
      |Γ₁ * twoVortexVelX₁ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t) +
        Γ₂ * twoVortexVelX₂ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t) - V₀| < |V₀| / 2 := fun t ht ↦ by
    have ht0 : t ∈ Set.Ici (0 : ℝ) := ht.1
    let p : ℂ × ℂ :=
      (((S.xi t : ℝ) : ℂ) + Complex.I * S.y₁ t,
        Complex.I * ((S.y₂ t + (k : ℝ) * π : ℝ) : ℂ))
    have h0 := nonCollidingKleinComplex_xShift (S.nonColliding t ht0) (-(S.x₂ t))
    have harr : (fun i : Fin 2 ↦ ![((S.x₁ t : ℂ) + Complex.I * S.y₁ t),
        ((S.x₂ t : ℂ) + Complex.I * S.y₂ t)] i + (-(S.x₂ t) : ℝ)) =
        ![((S.xi t : ℂ) + Complex.I * S.y₁ t), Complex.I * (S.y₂ t : ℂ)] := by
      ext i; fin_cases i
      · simp [TwoVortexODESolution.xi_def]; ring
      · simp
    rw [harr] at h0
    have hp_nc : NonCollidingKleinComplex ![p.1, p.2] := by
      have hy := nonCollidingKleinComplex_yShift h0 1 k
      convert hy using 1
      ext i; fin_cases i <;> [simp [p]; (dsimp only [p]; simp; push_cast; ring)]
    have hvel_eq : Γ₁ * twoVortexVelX₁ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t) +
        Γ₂ * twoVortexVelX₂ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t) =
        Γ₁ * twoVortexVelX₁ Γ₁ Γ₂ p.1 p.2 + Γ₂ * twoVortexVelX₂ Γ₁ Γ₂ p.1 p.2 := by
      have hx1 : twoVortexVelX₁ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t) =
          twoVortexVelX₁ Γ₁ Γ₂ ((S.xi t : ℂ) + Complex.I * S.y₁ t) (Complex.I * S.y₂ t) := by
        have hz1 : S.z₁ t = ((S.xi t : ℂ) + Complex.I * S.y₁ t) + (S.x₂ t : ℝ) := by
          simp [TwoVortexODESolution.z₁_def, TwoVortexODESolution.xi_def]; ring
        have hz2 : S.z₂ t = Complex.I * (S.y₂ t : ℂ) + (S.x₂ t : ℝ) := by
          simp [TwoVortexODESolution.z₂_def]; ring
        rw [hz1, hz2, twoVortexVelX₁_add_real]
      have hx2 : twoVortexVelX₂ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t) =
          twoVortexVelX₂ Γ₁ Γ₂ ((S.xi t : ℂ) + Complex.I * S.y₁ t) (Complex.I * S.y₂ t) := by
        have hz1 : S.z₁ t = ((S.xi t : ℂ) + Complex.I * S.y₁ t) + (S.x₂ t : ℝ) := by
          simp [TwoVortexODESolution.z₁_def, TwoVortexODESolution.xi_def]; ring
        have hz2 : S.z₂ t = Complex.I * (S.y₂ t : ℂ) + (S.x₂ t : ℝ) := by
          simp [TwoVortexODESolution.z₂_def]; ring
        rw [hz1, hz2, twoVortexVelX₂_add_real]
      have hsh := twoVortexVelX_add_I_mul_int_pi_second (Γ₁ := Γ₁) (Γ₂ := Γ₂) h0 k
      have heq_p2 : Complex.I * (S.y₂ t : ℂ) + Complex.I * ((k : ℝ) * π : ℝ) = p.2 := by
        dsimp only [p]; push_cast; ring
      rw [hx1, hx2, ← hsh.1, ← hsh.2, heq_p2]
    have hdist1 : dist p.1 ((0 : ℝ) + Complex.I * y₀) < δ := by
      have hdiff : p.1 - ((0 : ℝ) + Complex.I * y₀) =
          (S.xi t : ℂ) + Complex.I * ((S.y₁ t - y₀ : ℝ) : ℂ) := by
        dsimp only [p]; push_cast; ring
      rw [Complex.dist_eq, hdiff]
      calc ‖(S.xi t : ℂ) + Complex.I * ((S.y₁ t - y₀ : ℝ) : ℂ)‖
          ≤ ‖(S.xi t : ℂ)‖ + ‖Complex.I * ((S.y₁ t - y₀ : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = |S.xi t| + |S.y₁ t - y₀| := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
              Complex.norm_real, Real.norm_eq_abs]
        _ < ε + ε := add_lt_add (hball t ht0).1 (hball t ht0).2
        _ ≤ δ := by
            dsimp only [ε]
            have hpos_d : 0 < 2 + |Γ₁ / Γ₂| := by positivity
            have h1 : (2 : ℝ) ≤ 2 + |Γ₁ / Γ₂| := by linarith [abs_nonneg (Γ₁ / Γ₂)]
            rw [show δ / (2 * (2 + |Γ₁ / Γ₂|)) + δ / (2 * (2 + |Γ₁ / Γ₂|)) =
              δ / (2 + |Γ₁ / Γ₂|) by field_simp; ring]
            exact div_le_self hδ_pos.le (by linarith)
    have hdist2 : dist p.2 ((0 : ℝ) + Complex.I * y₀) < δ := by
      have hy₂_diff : S.y₂ t + (k : ℝ) * π - y₀ = -(Γ₁ / Γ₂) * (S.y₁ t - y₀) := by
        have h1 := hmom t ht0
        have h2 : (Γ₁ + Γ₂) * y₀ = (k : ℝ) * π * Γ₂ + C := by
          dsimp only [y₀]; exact mul_div_cancel₀ _ hsum
        field_simp [hΓ₂]; linarith
      have hdiff : p.2 - ((0 : ℝ) + Complex.I * y₀) =
          Complex.I * ((S.y₂ t + (k : ℝ) * π - y₀ : ℝ) : ℂ) := by
        dsimp only [p]; push_cast; ring
      rw [Complex.dist_eq, hdiff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, hy₂_diff, abs_mul, abs_neg]
      calc |Γ₁ / Γ₂| * |S.y₁ t - y₀| ≤ |Γ₁ / Γ₂| * ε :=
            mul_le_mul_of_nonneg_left (hball t ht0).2.le (abs_nonneg _)
        _ < δ := by
            dsimp only [ε]
            rw [show |Γ₁ / Γ₂| * (δ / (2 * (2 + |Γ₁ / Γ₂|))) =
              (|Γ₁ / Γ₂| / (2 * (2 + |Γ₁ / Γ₂|))) * δ by ring]
            have hfrac : |Γ₁ / Γ₂| / (2 * (2 + |Γ₁ / Γ₂|)) < 1 := by
              rw [div_lt_one (by positivity)]; linarith [abs_nonneg (Γ₁ / Γ₂)]
            exact mul_lt_of_lt_one_left hδ_pos hfrac
    have hdp := hδ hp_nc (by rw [Prod.dist_eq]; exact max_lt hdist1 hdist2)
    rw [Real.dist_eq, ← hvel_eq] at hdp
    exact hdp
  have hne := nonzero_xDrift_of_close_linear hT_pos hV₀
    (continuousOn_twoVortexVelX₁_traj S (fun t ht ↦ ht.1))
    (continuousOn_twoVortexVelX₂_traj S (fun t ht ↦ ht.1))
    heq_drift hclose
  exact ⟨S, T, hT_pos, hper, hmom, hosc, heq_drift, hne⟩

/-- Stationary-momentum version of `twoVortex_regionI_nonzero_xDrift` ($k = 0$, $y_0 \in
[-\pi/2, \pi/2]$; Theorem 5.3, line 1036): whenever
$C = (\Gamma_1 + \Gamma_2) y_0 \notin \{0, \pm\frac{\pi}{4}(\Gamma_1 + \Gamma_2),
\pm\frac{\pi}{2}(\Gamma_1 + \Gamma_2)\}$, Region I periodic orbits have equal nonzero horizontal
drift integrals. -/
theorem twoVortex_regionI_nonzero_xDrift_momentum {Γ₁ Γ₂ : ℝ} (hΓ₁ : Γ₁ ≠ 0) (hΓ₂ : Γ₂ ≠ 0)
    (hsum : Γ₁ + Γ₂ ≠ 0) {y₀ : ℝ} (hy₀_lo : -(π / 2) ≤ y₀) (hy₀_hi : y₀ ≤ π / 2)
    (hC_ne : let C := (Γ₁ + Γ₂) * y₀
      C ≠ 0 ∧ C ≠ (π / 4) * (Γ₁ + Γ₂) ∧ C ≠ -(π / 4) * (Γ₁ + Γ₂) ∧
        C ≠ (π / 2) * (Γ₁ + Γ₂) ∧ C ≠ -(π / 2) * (Γ₁ + Γ₂)) :
    let C := (Γ₁ + Γ₂) * y₀
    ∃ (S : TwoVortexODESolution Γ₁ Γ₂ (Set.Ici 0)) (T : ℝ),
      0 < T ∧
      (∀ t ∈ Set.Ici (0 : ℝ), S.xi (t + T) = S.xi t ∧ S.y₁ (t + T) = S.y₁ t ∧
        S.y₂ (t + T) = S.y₂ t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), Γ₁ * S.y₁ t + Γ₂ * S.y₂ t = C) ∧
      (∃ t_half ∈ Set.Ioo (0 : ℝ) T, S.xi t_half < 0 ∧ 0 < S.xi 0) ∧
      (∫ t in (0 : ℝ)..T, twoVortexVelX₁ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t)) =
        (∫ t in (0 : ℝ)..T, twoVortexVelX₂ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t)) ∧
      (∫ t in (0 : ℝ)..T, twoVortexVelX₁ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t)) ≠ 0 := by
  intro C
  have hy_eq : (((0 : ℤ) : ℝ) * π * Γ₂ + C) / (Γ₁ + Γ₂) = y₀ := by
    dsimp only [C]; simp [mul_div_cancel_left₀ _ hsum]
  have hvel : oneVortexVelX (Γ₁ + Γ₂) ((((0 : ℤ) : ℝ) * π * Γ₂ + C) / (Γ₁ + Γ₂)) ≠ 0 := by
    rw [hy_eq]
    intro h0
    have hstat := (twoVortex_stationary_pair_momentum_iff hsum hy₀_lo hy₀_hi).mp
      (mul_eq_zero_of_right _ h0)
    rcases hstat with h | h | h | h | h
    · exact hC_ne.1 h
    · exact hC_ne.2.1 h
    · exact hC_ne.2.2.1 h
    · exact hC_ne.2.2.2.1 h
    · exact hC_ne.2.2.2.2 h
  exact twoVortex_regionI_nonzero_xDrift hΓ₁ hΓ₂ hsum C 0 hvel

/-- Nonzero horizontal drift along Region II periodic orbits (Theorem 5.3, lines 1031–1037):
near any Region II opposite-copy singularity $y_0 = (k\pi\Gamma_2 - C) / (\Gamma_2 - \Gamma_1)$ on
$\xi = \pm\pi$ with $\Gamma_1, \Gamma_2 \neq 0$, $\Gamma_2 - \Gamma_1 \neq 0$, and
$v_1(\Gamma_1 - \Gamma_2, y_0) \neq 0$, there exists a periodic `TwoVortexODESolution` of period
$T > 0$ whose net horizontal drift integrals are equal and strictly nonzero. -/
theorem twoVortex_regionII_nonzero_xDrift {Γ₁ Γ₂ : ℝ} (hΓ₁ : Γ₁ ≠ 0) (hΓ₂ : Γ₂ ≠ 0)
    (hdiff : Γ₂ - Γ₁ ≠ 0) (C : ℝ) (k : ℤ) {ξ₀ : ℝ} (hξ : ξ₀ = π ∨ ξ₀ = -π)
    (hvel : oneVortexVelX (Γ₁ - Γ₂) (((k : ℝ) * π * Γ₂ - C) / (Γ₂ - Γ₁)) ≠ 0) :
    ∃ (S : TwoVortexODESolution Γ₁ Γ₂ (Set.Ici 0)) (T : ℝ),
      0 < T ∧
      (∀ t ∈ Set.Ici (0 : ℝ), S.xi (t + T) = S.xi t ∧ S.y₁ (t + T) = S.y₁ t ∧
        S.y₂ (t + T) = S.y₂ t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), Γ₁ * S.y₁ t + Γ₂ * S.y₂ t = C) ∧
      (∃ t_half ∈ Set.Ioo (0 : ℝ) T, S.xi t_half < ξ₀ ∧ ξ₀ < S.xi 0) ∧
      (∫ t in (0 : ℝ)..T, twoVortexVelX₁ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t)) =
        (∫ t in (0 : ℝ)..T, twoVortexVelX₂ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t)) ∧
      (∫ t in (0 : ℝ)..T, twoVortexVelX₁ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t)) ≠ 0 := by
  let y₀ : ℝ := ((k : ℝ) * π * Γ₂ - C) / (Γ₂ - Γ₁)
  have hdiff' : Γ₁ - Γ₂ ≠ 0 := fun h ↦ hdiff (by linarith)
  let V₀ : ℝ := (Γ₁ - Γ₂) * oneVortexVelX (Γ₁ - Γ₂) y₀
  have hV₀ : V₀ ≠ 0 := mul_ne_zero hdiff' hvel
  have hlim := twoVortex_oppositePair_velX_limit Γ₁ Γ₂ ξ₀ y₀
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim
  obtain ⟨δ, hδ_pos, hδ⟩ := hlim (|V₀| / 2) (half_pos (abs_pos.mpr hV₀))
  let ε : ℝ := δ / (2 * (2 + |Γ₁ / Γ₂|))
  have hε_pos : 0 < ε := div_pos hδ_pos (by positivity)
  obtain ⟨S, T, hT_pos, hper, hmom, hball, hosc⟩ :=
    twoVortex_regionII_periodic_orbit hΓ₁ hΓ₂ hdiff C k hξ hε_pos
  have heq_drift := S.periodic_orbit_xDrift (convex_Ici 0) le_rfl hT_pos.le
    (by simpa using (hper 0 le_rfl).1)
  let m₂ : ℤ := if ξ₀ = π then 1 else 0
  have hm₂ : ((ξ₀ + π : ℝ) : ℂ) = 2 * (π : ℂ) * (m₂ : ℂ) := by
    rcases hξ with rfl | rfl
    · simp [m₂]; ring
    · dsimp only [m₂]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith [Real.pi_pos])]
      simp
  have hclose : ∀ t ∈ Set.Icc (0 : ℝ) T,
      |Γ₁ * twoVortexVelX₁ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t) +
        (-Γ₂) * twoVortexVelX₂ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t) - V₀| < |V₀| / 2 := fun t ht ↦ by
    have ht0 : t ∈ Set.Ici (0 : ℝ) := ht.1
    let p : ℂ × ℂ :=
      (((S.xi t : ℝ) : ℂ) + Complex.I * S.y₁ t,
        ((ξ₀ + π : ℝ) : ℂ) + Complex.I * ((S.y₂ t - (k : ℝ) * π : ℝ) : ℂ))
    have h0 := nonCollidingKleinComplex_xShift (S.nonColliding t ht0) (-(S.x₂ t))
    have harr : (fun i : Fin 2 ↦ ![((S.x₁ t : ℂ) + Complex.I * S.y₁ t),
        ((S.x₂ t : ℂ) + Complex.I * S.y₂ t)] i + (-(S.x₂ t) : ℝ)) =
        ![((S.xi t : ℂ) + Complex.I * S.y₁ t), Complex.I * (S.y₂ t : ℂ)] := by
      ext i; fin_cases i
      · simp [TwoVortexODESolution.xi_def]; ring
      · simp
    rw [harr] at h0
    have hy := nonCollidingKleinComplex_yShift h0 1 (-k)
    have h_mid : NonCollidingKleinComplex
        ![((S.xi t : ℂ) + Complex.I * S.y₁ t),
          Complex.I * ((S.y₂ t - (k : ℝ) * π : ℝ) : ℂ)] := by
      convert hy using 1
      ext i; fin_cases i <;> [simp; (simp; push_cast; ring)]
    have hp_nc : NonCollidingKleinComplex ![p.1, p.2] := by
      have h2 := nonColliding_add_two_pi_second m₂ h_mid
      have heq_p2 : Complex.I * ((S.y₂ t - (k : ℝ) * π : ℝ) : ℂ) + 2 * (π : ℂ) * m₂ = p.2 := by
        dsimp only [p]; rw [hm₂]; ring
      rwa [heq_p2] at h2
    have hvel_eq : Γ₁ * twoVortexVelX₁ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t) +
        (-Γ₂) * twoVortexVelX₂ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t) =
        Γ₁ * twoVortexVelX₁ Γ₁ Γ₂ p.1 p.2 - Γ₂ * twoVortexVelX₂ Γ₁ Γ₂ p.1 p.2 := by
      have hx1 : twoVortexVelX₁ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t) =
          twoVortexVelX₁ Γ₁ Γ₂ ((S.xi t : ℂ) + Complex.I * S.y₁ t) (Complex.I * S.y₂ t) := by
        have hz1 : S.z₁ t = ((S.xi t : ℂ) + Complex.I * S.y₁ t) + (S.x₂ t : ℝ) := by
          simp [TwoVortexODESolution.z₁_def, TwoVortexODESolution.xi_def]; ring
        have hz2 : S.z₂ t = Complex.I * (S.y₂ t : ℂ) + (S.x₂ t : ℝ) := by
          simp [TwoVortexODESolution.z₂_def]; ring
        rw [hz1, hz2, twoVortexVelX₁_add_real]
      have hx2 : twoVortexVelX₂ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t) =
          twoVortexVelX₂ Γ₁ Γ₂ ((S.xi t : ℂ) + Complex.I * S.y₁ t) (Complex.I * S.y₂ t) := by
        have hz1 : S.z₁ t = ((S.xi t : ℂ) + Complex.I * S.y₁ t) + (S.x₂ t : ℝ) := by
          simp [TwoVortexODESolution.z₁_def, TwoVortexODESolution.xi_def]; ring
        have hz2 : S.z₂ t = Complex.I * (S.y₂ t : ℂ) + (S.x₂ t : ℝ) := by
          simp [TwoVortexODESolution.z₂_def]; ring
        rw [hz1, hz2, twoVortexVelX₂_add_real]
      have hsh_y := twoVortexVelX_add_I_mul_int_pi_second (Γ₁ := Γ₁) (Γ₂ := Γ₂) h0 (-k)
      have hsh_x := twoVortexVelX_add_two_pi_second Γ₁ Γ₂
        ((S.xi t : ℂ) + Complex.I * S.y₁ t) (Complex.I * ((S.y₂ t - (k : ℝ) * π : ℝ) : ℂ)) m₂
      have heq_y : Complex.I * (S.y₂ t : ℂ) + Complex.I * (((-k : ℤ) : ℝ) * π : ℝ) =
          Complex.I * ((S.y₂ t - (k : ℝ) * π : ℝ) : ℂ) := by
        push_cast; ring
      have heq_p2 : Complex.I * ((S.y₂ t - (k : ℝ) * π : ℝ) : ℂ) + 2 * (π : ℂ) * m₂ = p.2 := by
        dsimp only [p]; rw [hm₂]; ring
      rw [heq_y] at hsh_y
      rw [hx1, hx2, ← hsh_y.1, ← hsh_y.2, ← hsh_x.1, ← hsh_x.2, heq_p2]
      ring
    have hdist1 : dist p.1 ((ξ₀ : ℝ) + Complex.I * y₀) < δ := by
      have hdiff : p.1 - ((ξ₀ : ℝ) + Complex.I * y₀) =
          ((S.xi t - ξ₀ : ℝ) : ℂ) + Complex.I * ((S.y₁ t - y₀ : ℝ) : ℂ) := by
        dsimp only [p]; push_cast; ring
      rw [Complex.dist_eq, hdiff]
      calc ‖((S.xi t - ξ₀ : ℝ) : ℂ) + Complex.I * ((S.y₁ t - y₀ : ℝ) : ℂ)‖
          ≤ ‖((S.xi t - ξ₀ : ℝ) : ℂ)‖ + ‖Complex.I * ((S.y₁ t - y₀ : ℝ) : ℂ)‖ :=
            norm_add_le _ _
        _ = |S.xi t - ξ₀| + |S.y₁ t - y₀| := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
              Complex.norm_real, Real.norm_eq_abs]
        _ < ε + ε := add_lt_add (hball t ht0).1 (hball t ht0).2
        _ ≤ δ := by
            dsimp only [ε]
            have hpos_d : 0 < 2 + |Γ₁ / Γ₂| := by positivity
            rw [show δ / (2 * (2 + |Γ₁ / Γ₂|)) + δ / (2 * (2 + |Γ₁ / Γ₂|)) =
              δ / (2 + |Γ₁ / Γ₂|) by field_simp; ring]
            exact div_le_self hδ_pos.le (by linarith [abs_nonneg (Γ₁ / Γ₂)])
    have hdist2 : dist p.2 (muComplex ((ξ₀ : ℝ) + Complex.I * y₀)) < δ := by
      have hy₂_diff : S.y₂ t - (k : ℝ) * π + y₀ = -(Γ₁ / Γ₂) * (S.y₁ t - y₀) := by
        have h1 := hmom t ht0
        have h2 : (Γ₂ - Γ₁) * y₀ = (k : ℝ) * π * Γ₂ - C := by
          dsimp only [y₀]; exact mul_div_cancel₀ _ hdiff
        field_simp [hΓ₂]; linarith
      have hdiff : p.2 - muComplex ((ξ₀ : ℝ) + Complex.I * y₀) =
          Complex.I * ((S.y₂ t - (k : ℝ) * π + y₀ : ℝ) : ℂ) := by
        dsimp only [p]
        simp only [muComplex_def, Complex.star_def, map_add, map_mul, Complex.conj_ofReal,
          Complex.conj_I]
        push_cast; ring
      rw [Complex.dist_eq, hdiff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, hy₂_diff, abs_mul, abs_neg]
      calc |Γ₁ / Γ₂| * |S.y₁ t - y₀| ≤ |Γ₁ / Γ₂| * ε :=
            mul_le_mul_of_nonneg_left (hball t ht0).2.le (abs_nonneg _)
        _ < δ := by
            dsimp only [ε]
            rw [show |Γ₁ / Γ₂| * (δ / (2 * (2 + |Γ₁ / Γ₂|))) =
              (|Γ₁ / Γ₂| / (2 * (2 + |Γ₁ / Γ₂|))) * δ by ring]
            have hfrac : |Γ₁ / Γ₂| / (2 * (2 + |Γ₁ / Γ₂|)) < 1 := by
              rw [div_lt_one (by positivity)]; linarith [abs_nonneg (Γ₁ / Γ₂)]
            exact mul_lt_of_lt_one_left hδ_pos hfrac
    have hdp := hδ hp_nc (by rw [Prod.dist_eq]; exact max_lt hdist1 hdist2)
    rw [Real.dist_eq, ← hvel_eq] at hdp
    exact hdp
  have hne := nonzero_xDrift_of_close_linear hT_pos hV₀
    (continuousOn_twoVortexVelX₁_traj S (fun t ht ↦ ht.1))
    (continuousOn_twoVortexVelX₂_traj S (fun t ht ↦ ht.1))
    heq_drift hclose
  exact ⟨S, T, hT_pos, hper, hmom, hosc, heq_drift, hne⟩

/-- Stationary-momentum version of `twoVortex_regionII_nonzero_xDrift` ($k = 0$, $y_0 \in
[-\pi/2, \pi/2]$; Theorem 5.3, line 1036, see `README.md` `## Formalization Notes`): whenever
$C = (\Gamma_1 - \Gamma_2) y_0 \notin \{0, \pm\frac{\pi}{4}(\Gamma_1 - \Gamma_2),
\pm\frac{\pi}{2}(\Gamma_1 - \Gamma_2)\}$, Region II periodic orbits have equal nonzero horizontal
drift integrals. -/
theorem twoVortex_regionII_nonzero_xDrift_momentum {Γ₁ Γ₂ : ℝ} (hΓ₁ : Γ₁ ≠ 0) (hΓ₂ : Γ₂ ≠ 0)
    (hdiff : Γ₂ - Γ₁ ≠ 0) {ξ₀ : ℝ} (hξ : ξ₀ = π ∨ ξ₀ = -π)
    {y₀ : ℝ} (hy₀_lo : -(π / 2) ≤ y₀) (hy₀_hi : y₀ ≤ π / 2)
    (hC_ne : let C := (Γ₁ - Γ₂) * y₀
      C ≠ 0 ∧ C ≠ (π / 4) * (Γ₁ - Γ₂) ∧ C ≠ -(π / 4) * (Γ₁ - Γ₂) ∧
        C ≠ (π / 2) * (Γ₁ - Γ₂) ∧ C ≠ -(π / 2) * (Γ₁ - Γ₂)) :
    let C := (Γ₁ - Γ₂) * y₀
    ∃ (S : TwoVortexODESolution Γ₁ Γ₂ (Set.Ici 0)) (T : ℝ),
      0 < T ∧
      (∀ t ∈ Set.Ici (0 : ℝ), S.xi (t + T) = S.xi t ∧ S.y₁ (t + T) = S.y₁ t ∧
        S.y₂ (t + T) = S.y₂ t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), Γ₁ * S.y₁ t + Γ₂ * S.y₂ t = C) ∧
      (∃ t_half ∈ Set.Ioo (0 : ℝ) T, S.xi t_half < ξ₀ ∧ ξ₀ < S.xi 0) ∧
      (∫ t in (0 : ℝ)..T, twoVortexVelX₁ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t)) =
        (∫ t in (0 : ℝ)..T, twoVortexVelX₂ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t)) ∧
      (∫ t in (0 : ℝ)..T, twoVortexVelX₁ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t)) ≠ 0 := by
  intro C
  have hdiff' : Γ₁ - Γ₂ ≠ 0 := fun h ↦ hdiff (by linarith)
  have hy_eq : (((0 : ℤ) : ℝ) * π * Γ₂ - C) / (Γ₂ - Γ₁) = y₀ := by
    dsimp only [C]; field_simp [hdiff]; ring
  have hvel : oneVortexVelX (Γ₁ - Γ₂) ((((0 : ℤ) : ℝ) * π * Γ₂ - C) / (Γ₂ - Γ₁)) ≠ 0 := by
    rw [hy_eq]
    intro h0
    have hstat := (twoVortex_stationary_oppositePair_momentum_iff hdiff' hy₀_lo hy₀_hi).mp
      (mul_eq_zero_of_right _ h0)
    rcases hstat with h | h | h | h | h
    · exact hC_ne.1 h
    · exact hC_ne.2.1 h
    · exact hC_ne.2.2.1 h
    · exact hC_ne.2.2.2.1 h
    · exact hC_ne.2.2.2.2 h
  exact twoVortex_regionII_nonzero_xDrift hΓ₁ hΓ₂ hdiff C 0 hξ hvel

end Papers.arxiv_2202_06175

end
