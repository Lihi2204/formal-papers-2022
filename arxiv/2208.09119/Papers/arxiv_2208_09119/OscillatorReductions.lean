module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Carles Tardío Pi, Jorge A. Castillo Medina, and
Pablo Padilla Longoria, "Synchronization Fronts in a Spatially Extended System of Hybrid
Rayleigh-van der Pol Oscillators", arXiv:2208.09119 (v1), https://arxiv.org/abs/2208.09119.
Original paper copyright (c) 2022 Carles Tardío Pi, Jorge A. Castillo Medina, and Pablo Padilla
Longoria, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2208_09119.Defs
public import PaperLib.Dynamics.Flow.LimitCycle.Lienard
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Oscillator Reductions, Stuart–Landau Envelope Dynamics, and Continuum Limits

This module formalizes the mathematical derivations in Section 2 of Carles Tardío Pi,
Jorge A. Castillo Medina, and Pablo Padilla Longoria, *Synchronization Fronts in a Spatially
Extended System of Hybrid Rayleigh-van der Pol Oscillators* (`arXiv:2208.09119v1`):

1. **Harmonic solutions and Liénard limit-cycle bridges** (`\label{vdppol0}`, lines 110–153):
exact harmonic wave solutions at $\varepsilon = 0$ and along
   the balanced Rayleigh–van der Pol locus $\delta = 1/\omega_0^2$, plus equivalences with
   `Dynamics.IsLienardSecondOrderSol` and Burton–Graef limit-cycle admissibility.
2. **Rotating-frame ansatz and Stuart–Landau limit cycle** (`\label{vdp1}`, lines 116–135):
   complex-conjugate cancellation in `rotatingFrameWave`, phase-space norm identity
   `norm_sq_complexAmplitude`, exact radial derivative, closed-form logistic radial solution, and
   global attraction to the limit cycle $\|\alpha(t)\|^2 = 1$ for $\varepsilon > 0$.
3. **1D and 3D discrete-to-continuum Laplacian limits** (lines 171–178, 226–245): second-order
   convergence of the centered 1D second difference, `Lattice.discreteLaplacian`, and
   `DiscreteBox.discreteLaplacian` on `Fin 3 → ℤ` to the continuum second derivative and
   `Laplacian.laplacian`.
4. **Spatially homogeneous reduction, network linearization, and Erratum 1 counterexamples**
   (lines 140, 181, 186, 248–275): equivalence between spatially constant 1D PDE solutions and
   `IsHomogeneousRvdPSol`, linear network decoupling at $\varepsilon = 0$, and concrete positive
   counterexamples separating the unfactored sign/scaling variants from `\label{eq1}`.
-/

public section

open InnerProductSpace Laplacian PaperLib
open scoped Topology

namespace Papers.arxiv_2208_09119

/-! ### 1. Harmonic solutions and Liénard limit-cycle bridges -/

private lemma hasDerivAt_sin_mul_add (ω₀ φ t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (ω₀ * s + φ)) (ω₀ * Real.cos (ω₀ * t + φ)) t := by
  have hlin : HasDerivAt (fun s ↦ ω₀ * s + φ) ω₀ t := by
    simpa using ((hasDerivAt_id t).const_mul ω₀).add_const φ
  have h := (Real.hasDerivAt_sin (ω₀ * t + φ)).comp t hlin
  change HasDerivAt (fun s ↦ Real.sin (ω₀ * s + φ)) (Real.cos (ω₀ * t + φ) * ω₀) t at h
  rwa [mul_comm] at h

private lemma hasDerivAt_mul_cos_mul_add (ω₀ φ t : ℝ) :
    HasDerivAt (fun s ↦ ω₀ * Real.cos (ω₀ * s + φ)) (-ω₀ ^ 2 * Real.sin (ω₀ * t + φ)) t := by
  have hlin : HasDerivAt (fun s ↦ ω₀ * s + φ) ω₀ t := by
    simpa using ((hasDerivAt_id t).const_mul ω₀).add_const φ
  have h := ((Real.hasDerivAt_cos (ω₀ * t + φ)).comp t hlin).const_mul ω₀
  change HasDerivAt (fun s ↦ ω₀ * Real.cos (ω₀ * s + φ))
    (ω₀ * (-Real.sin (ω₀ * t + φ) * ω₀)) t at h
  have hval : ω₀ * (-Real.sin (ω₀ * t + φ) * ω₀) = -ω₀ ^ 2 * Real.sin (ω₀ * t + φ) := by ring
  rwa [hval] at h

/-- At zero damping parameter $\varepsilon = 0$, the harmonic wave
$t \mapsto \sin(\omega_0 t + \varphi)$ is a global solution of the van der Pol ODE. -/
theorem isVanDerPolSol_sin_add (ω₀ φ : ℝ) :
    IsVanDerPolSol ω₀ 0 (fun t ↦ Real.sin (ω₀ * t + φ)) := by
  rw [isVanDerPolSol_iff]
  refine ⟨fun t ↦ ω₀ * Real.cos (ω₀ * t + φ), hasDerivAt_sin_mul_add ω₀ φ, fun t ↦ ?_⟩
  simpa [vanDerPolRHS_zero_damping] using hasDerivAt_mul_cos_mul_add ω₀ φ t

/-- At zero damping parameter $\varepsilon = 0$, the harmonic wave
$t \mapsto \sin(\omega_0 t + \varphi)$ is a global solution of the Rayleigh ODE. -/
theorem isRayleighSol_sin_add (ω₀ φ : ℝ) :
    IsRayleighSol ω₀ 0 (fun t ↦ Real.sin (ω₀ * t + φ)) := by
  rw [isRayleighSol_iff]
  refine ⟨fun t ↦ ω₀ * Real.cos (ω₀ * t + φ), hasDerivAt_sin_mul_add ω₀ φ, fun t ↦ ?_⟩
  simpa [rayleighRHS_zero_damping] using hasDerivAt_mul_cos_mul_add ω₀ φ t

/-- When $\omega_0 \neq 0$ and $\delta = 1 / \omega_0^2$, the unit-amplitude harmonic wave
$t \mapsto \sin(\omega_0 t + \varphi)$ is an exact global solution of the hybrid
Rayleigh–van der Pol ODE for every damping parameter $\varepsilon \in \mathbb{R}$. -/
theorem isHybridRvdPSol_sin_add {ω₀ : ℝ} (hω : ω₀ ≠ 0) (ε φ : ℝ) :
    IsHybridRvdPSol ω₀ ε (1 / ω₀ ^ 2) (fun t ↦ Real.sin (ω₀ * t + φ)) := by
  rw [isHybridRvdPSol_iff]
  refine ⟨fun t ↦ ω₀ * Real.cos (ω₀ * t + φ), hasDerivAt_sin_mul_add ω₀ φ, fun t ↦ ?_⟩
  have hcos : 1 / ω₀ ^ 2 * (ω₀ * Real.cos (ω₀ * t + φ)) ^ 2 = Real.cos (ω₀ * t + φ) ^ 2 := by
    field_simp [hω]
  have hdamp :
      1 - Real.sin (ω₀ * t + φ) ^ 2 - 1 / ω₀ ^ 2 * (ω₀ * Real.cos (ω₀ * t + φ)) ^ 2 = 0 := by
    linarith [Real.sin_sq_add_cos_sq (ω₀ * t + φ)]
  have hrhs :
      hybridRvdPRHS ω₀ ε (1 / ω₀ ^ 2) (Real.sin (ω₀ * t + φ)) (ω₀ * Real.cos (ω₀ * t + φ)) =
        -ω₀ ^ 2 * Real.sin (ω₀ * t + φ) := by
    simp only [hybridRvdPRHS_def, hdamp]
    ring
  rw [hrhs]
  exact hasDerivAt_mul_cos_mul_add ω₀ φ t

/-- At unit natural frequency $\omega_0 = 1$, global solutions of `IsVanDerPolSol` coincide with
global Liénard second-order solutions for `Dynamics.vanDerPolDamping ε` and linear restoring
force `id`. -/
theorem isVanDerPolSol_one_iff_lienard (ε : ℝ) (u : ℝ → ℝ) :
    IsVanDerPolSol 1 ε u ↔
      Dynamics.IsLienardSecondOrderSol (Dynamics.vanDerPolDamping ε) id u := by
  simp only [isVanDerPolSol_iff, Dynamics.isLienardSecondOrderSol_iff,
    vanDerPolRHS_def, Dynamics.vanDerPolDamping_apply, id_eq]
  constructor
  · rintro ⟨v, hu, hv⟩
    refine ⟨v, hu, fun t ↦ ?_⟩
    convert hv t using 2
    ring
  · rintro ⟨v, hu, hv⟩
    refine ⟨v, hu, fun t ↦ ?_⟩
    convert hv t using 2
    ring

/-- At unit natural frequency $\omega_0 = 1$, global solutions of `IsHybridRvdPSol` with
velocity-damping ratio $\nu$ coincide with global Liénard second-order solutions for the
velocity-dependent damping $p \mapsto \varepsilon (p_1^2 + \nu p_2^2 - 1)$ and restoring force
`id`. -/
theorem isHybridRvdPSol_one_iff_lienard (ε ν : ℝ) (u : ℝ → ℝ) :
    IsHybridRvdPSol 1 ε ν u ↔
      Dynamics.IsLienardSecondOrderSol (fun p ↦ ε * (p.1 ^ 2 + ν * p.2 ^ 2 - 1)) id u := by
  simp only [isHybridRvdPSol_iff, Dynamics.isLienardSecondOrderSol_iff,
    hybridRvdPRHS_def, id_eq]
  constructor
  · rintro ⟨v, hu, hv⟩
    refine ⟨v, hu, fun t ↦ ?_⟩
    convert hv t using 2
    ring
  · rintro ⟨v, hu, hv⟩
    refine ⟨v, hu, fun t ↦ ?_⟩
    convert hv t using 2
    ring

/-- For non-negative velocity-damping ratio $\nu \ge 0$, the hybrid Rayleigh–van der Pol Liénard
system satisfies the Burton–Graef limit-cycle hypotheses if and only if $\varepsilon > 0$. -/
theorem isBurtonGraefLienard_hybridRvdP_iff (ε : ℝ) {ν : ℝ} (hν : 0 ≤ ν) :
    Dynamics.IsBurtonGraefLienard (fun p ↦ ε * (p.1 ^ 2 + ν * p.2 ^ 2 - 1)) id ↔ 0 < ε :=
  Dynamics.isBurtonGraefLienard_rayleighVanDerPol_iff hν

/-! ### 2. Rotating-frame ansatz and Stuart–Landau limit cycle -/

/-- The rotating-frame wave `rotatingFrameWave ω₀ α t` simplifies to
$2 \sqrt{2}\,\mathrm{Re}(\alpha(t) e^{i\omega_0 t})$ because the two conjugate terms have equal
real parts. -/
theorem rotatingFrameWave_eq_two_sqrt_two_mul_re (ω₀ : ℝ) (α : ℝ → ℂ) (t : ℝ) :
    rotatingFrameWave ω₀ α t =
      2 * Real.sqrt 2 * (α t * Complex.exp (Complex.I * (ω₀ * t))).re := by
  rw [rotatingFrameWave_def]
  have hconj :
      starRingEnd ℂ (α t) * Complex.exp (-Complex.I * (ω₀ * t)) =
        starRingEnd ℂ (α t * Complex.exp (Complex.I * (ω₀ * t))) := by
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I]
    simp
  rw [hconj, Complex.add_re, Complex.conj_re]
  ring

/-- Coercing `rotatingFrameWave ω₀ α t` to $\mathbb{C}$ recovers the conjugate-symmetric rotating
frame expression $\sqrt{2}(\alpha(t) e^{i\omega_0 t} + \overline{\alpha(t)} e^{-i\omega_0 t})$. -/
theorem coe_rotatingFrameWave (ω₀ : ℝ) (α : ℝ → ℂ) (t : ℝ) :
    (rotatingFrameWave ω₀ α t : ℂ) =
      (Real.sqrt 2 : ℂ) *
        (α t * Complex.exp (Complex.I * (ω₀ * t)) +
          starRingEnd ℂ (α t) * Complex.exp (-Complex.I * (ω₀ * t))) := by
  rw [rotatingFrameWave_eq_two_sqrt_two_mul_re]
  have hconj :
      starRingEnd ℂ (α t) * Complex.exp (-Complex.I * (ω₀ * t)) =
        starRingEnd ℂ (α t * Complex.exp (Complex.I * (ω₀ * t))) := by
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I]
    simp
  rw [hconj]
  set z : ℂ := α t * Complex.exp (Complex.I * (ω₀ * t))
  have hsum : z + starRingEnd ℂ z = ((2 * z.re : ℝ) : ℂ) := by
    rw [Complex.add_conj]
  rw [hsum]
  simp only [Complex.ofReal_mul]
  ring

/-- Evaluating `rotatingFrameWave ω₀` on a stationary unit-modulus envelope
$t \mapsto e^{i\theta}$ produces the pure harmonic oscillation
$2 \sqrt{2} \cos(\omega_0 t + \theta)$. -/
theorem rotatingFrameWave_exp_I_mul (ω₀ θ t : ℝ) :
    rotatingFrameWave ω₀ (fun _ ↦ Complex.exp (Complex.I * θ)) t =
      2 * Real.sqrt 2 * Real.cos (ω₀ * t + θ) := by
  rw [rotatingFrameWave_eq_two_sqrt_two_mul_re, ← Complex.exp_add]
  have harg : Complex.I * (θ : ℂ) + Complex.I * (↑ω₀ * ↑t) =
      ((ω₀ * t + θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
    Complex.mul_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- The squared complex norm of `complexAmplitude u v` equals $2(u^2 + v^2)$. -/
theorem norm_sq_complexAmplitude (u v : ℝ) :
    ‖complexAmplitude u v‖ ^ 2 = 2 * (u ^ 2 + v ^ 2) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, complexAmplitude_re, complexAmplitude_im]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- The Stuart–Landau vector field vanishes at $z \in \mathbb{C}$ if and only if
$\varepsilon = 0$, $\|z\|^2 = 1$, or $z = 0$. -/
theorem stuartLandauRHS_eq_zero_iff (ε : ℝ) (z : ℂ) :
    stuartLandauRHS ε z = 0 ↔ ε = 0 ∨ ‖z‖ ^ 2 = 1 ∨ z = 0 := by
  rw [stuartLandauRHS_def, mul_eq_zero, Complex.ofReal_eq_zero, mul_eq_zero, div_eq_zero_iff]
  simp only [OfNat.ofNat_ne_zero, or_false, sub_eq_zero, eq_comm (a := (1 : ℝ)), or_assoc]

/-- A constant envelope $t \mapsto z$ solves `IsStuartLandauSol ε` if and only if
`stuartLandauRHS ε z = 0`. -/
theorem isStuartLandauSol_const_iff (ε : ℝ) (z : ℂ) :
    IsStuartLandauSol ε (fun _ ↦ z) ↔ stuartLandauRHS ε z = 0 := by
  rw [isStuartLandauSol_iff]
  refine ⟨fun h ↦ (h 0).unique (hasDerivAt_const (0 : ℝ) z), fun h t ↦ ?_⟩
  rw [h]
  exact hasDerivAt_const t z

/-- Every constant unit-circle state $t \mapsto e^{i\theta}$ is an equilibrium solution of the
Stuart–Landau envelope equation for any $\varepsilon \in \mathbb{R}$. -/
theorem isStuartLandauSol_exp_I_mul (ε θ : ℝ) :
    IsStuartLandauSol ε (fun _ ↦ Complex.exp (Complex.I * θ)) := by
  rw [isStuartLandauSol_const_iff, stuartLandauRHS_eq_zero_iff]
  right; left
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I, one_pow]

/-- Along any global solution $\alpha$ of the Stuart–Landau ODE, the squared amplitude
$t \mapsto \|\alpha(t)\|^2$ satisfies $\frac{d}{dt}\|\alpha(t)\|^2 =
\varepsilon (1 - \|\alpha(t)\|^2) \|\alpha(t)\|^2$. -/
theorem IsStuartLandauSol.hasDerivAt_norm_sq {ε : ℝ} {α : ℝ → ℂ}
    (hα : IsStuartLandauSol ε α) (t : ℝ) :
    HasDerivAt (fun s ↦ ‖α s‖ ^ 2) (ε * (1 - ‖α t‖ ^ 2) * ‖α t‖ ^ 2) t := by
  have hd := (isStuartLandauSol_iff.mp hα t).norm_sq
  have hval : 2 * @inner ℝ ℂ _ (α t) (stuartLandauRHS ε (α t)) =
      ε * (1 - ‖α t‖ ^ 2) * ‖α t‖ ^ 2 := by
    rw [stuartLandauRHS_def, ← Complex.real_smul, inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  rwa [hval] at hd

private lemma IsStuartLandauSol.norm_sq_pos {ε : ℝ} {α : ℝ → ℂ}
    (hα : IsStuartLandauSol ε α) (h0 : α 0 ≠ 0) (t : ℝ) :
    0 < ‖α t‖ ^ 2 := by
  set r : ℝ → ℝ := fun s ↦ ‖α s‖ ^ 2
  have hr_deriv : ∀ s, HasDerivAt r (ε * (1 - r s) * r s) s := hα.hasDerivAt_norm_sq
  have hr_cont : Continuous r :=
    continuous_iff_continuousAt.mpr fun s ↦ (hr_deriv s).differentiableAt.continuousAt
  set A : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, ε * (1 - r τ)
  have hA_deriv : ∀ s, HasDerivAt A (ε * (1 - r s)) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right
      ((continuous_const.mul (continuous_const.sub hr_cont)).intervalIntegrable 0 s)
      ((continuous_const.mul (continuous_const.sub hr_cont)).stronglyMeasurableAtFilter _ _)
      (continuous_const.mul (continuous_const.sub hr_cont)).continuousAt
  set g : ℝ → ℝ := fun s ↦ r s * Real.exp (-A s)
  have hg_deriv : ∀ s, HasDerivAt g 0 s := by
    intro s
    have hexp : HasDerivAt (fun τ ↦ Real.exp (-A τ)) (-(ε * (1 - r s)) * Real.exp (-A s)) s := by
      have h := (hA_deriv s).neg.exp
      change HasDerivAt (fun τ ↦ Real.exp (-A τ)) (Real.exp (-A s) * -(ε * (1 - r s))) s at h
      rwa [mul_comm] at h
    have hprod := (hr_deriv s).mul hexp
    have hzero : ε * (1 - r s) * r s * Real.exp (-A s) +
        r s * (-(ε * (1 - r s)) * Real.exp (-A s)) = 0 := by ring
    rwa [hzero] at hprod
  have hg_const : g t = g 0 := is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
    (fun s ↦ (hg_deriv s).deriv) t 0
  have hA0 : A 0 = 0 := intervalIntegral.integral_same
  have hg0 : g 0 = r 0 := by simp [g, hA0]
  have hr0 : 0 < r 0 := sq_pos_of_pos (norm_pos_iff.mpr h0)
  have hgt_pos : 0 < g t := by linarith
  have hexp_pos : 0 < Real.exp (-A t) := Real.exp_pos (-A t)
  exact pos_of_mul_pos_left hgt_pos hexp_pos.le

/-- Exact closed-form logistic radial trajectory for nonzero solutions of the Stuart–Landau
envelope ODE when $\varepsilon \ge 0$ and $t \ge 0$. -/
theorem IsStuartLandauSol.norm_sq_eq {ε : ℝ} {α : ℝ → ℂ}
    (hα : IsStuartLandauSol ε α) (hε : 0 ≤ ε) {t : ℝ} (ht : 0 ≤ t) (h0 : α 0 ≠ 0) :
    ‖α t‖ ^ 2 = (‖α 0‖ ^ 2 * Real.exp (ε * t)) /
      (‖α 0‖ ^ 2 * Real.exp (ε * t) + (1 - ‖α 0‖ ^ 2)) := by
  set r : ℝ → ℝ := fun s ↦ ‖α s‖ ^ 2
  have hr_deriv : ∀ s, HasDerivAt r (ε * (1 - r s) * r s) s := hα.hasDerivAt_norm_sq
  have hr_pos : ∀ s, 0 < r s := hα.norm_sq_pos h0
  set h : ℝ → ℝ := fun s ↦ ((r s)⁻¹ - 1) * Real.exp (ε * s)
  have hh_deriv : ∀ s, HasDerivAt h 0 s := by
    intro s
    have hinv : HasDerivAt (fun τ ↦ (r τ)⁻¹ - 1) (-(ε * (1 - r s) * r s) / r s ^ 2) s :=
      ((hr_deriv s).inv (hr_pos s).ne').sub_const 1
    have hlin : HasDerivAt (fun τ ↦ ε * τ) ε s := by
      simpa using (hasDerivAt_id s).const_mul ε
    have hexp : HasDerivAt (fun τ ↦ Real.exp (ε * τ)) (ε * Real.exp (ε * s)) s := by
      have hd := hlin.exp
      change HasDerivAt (fun τ ↦ Real.exp (ε * τ)) (Real.exp (ε * s) * ε) s at hd
      rwa [mul_comm] at hd
    have hprod := hinv.mul hexp
    have hrs : r s ≠ 0 := (hr_pos s).ne'
    have hzero : -(ε * (1 - r s) * r s) / r s ^ 2 * Real.exp (ε * s) +
        ((r s)⁻¹ - 1) * (ε * Real.exp (ε * s)) = 0 := by
      field_simp [hrs]
      ring
    rwa [hzero] at hprod
  have hh_const : h t = h 0 := is_const_of_deriv_eq_zero (fun s ↦ (hh_deriv s).differentiableAt)
    (fun s ↦ (hh_deriv s).deriv) t 0
  have hh0 : h 0 = (r 0)⁻¹ - 1 := by simp [h]
  have hrt : r t ≠ 0 := (hr_pos t).ne'
  have hr0 : r 0 ≠ 0 := (hr_pos 0).ne'
  have hexp_ne : Real.exp (ε * t) ≠ 0 := Real.exp_ne_zero _
  have hden_pos : 0 < r 0 * Real.exp (ε * t) + (1 - r 0) := by
    have h1 : 1 ≤ Real.exp (ε * t) := Real.one_le_exp (mul_nonneg hε ht)
    have hr0_pos : 0 < r 0 := hr_pos 0
    nlinarith
  have hden_ne : r 0 * Real.exp (ε * t) + (1 - r 0) ≠ 0 := hden_pos.ne'
  have hrel : ((r t)⁻¹ - 1) * Real.exp (ε * t) = (r 0)⁻¹ - 1 := hh_const.trans hh0
  have hrel' : (1 - r t) * Real.exp (ε * t) * r 0 = r t * (1 - r 0) := by
    field_simp [hrt, hr0, hexp_ne] at hrel
    exact hrel
  change r t = (r 0 * Real.exp (ε * t)) / (r 0 * Real.exp (ε * t) + (1 - r 0))
  rw [eq_div_iff hden_ne]
  linear_combination -hrel'

/-- For $\varepsilon > 0$, every nonzero Stuart–Landau trajectory approaches the unit circle
$\|\alpha(t)\|^2 = 1$ as $t \to +\infty$. -/
theorem IsStuartLandauSol.tendsto_norm_sq_atTop {ε : ℝ} {α : ℝ → ℂ}
    (hα : IsStuartLandauSol ε α) (hε : 0 < ε) (h0 : α 0 ≠ 0) :
    Filter.Tendsto (fun t ↦ ‖α t‖ ^ 2) Filter.atTop (nhds 1) := by
  set r₀ : ℝ := ‖α 0‖ ^ 2
  have hr₀_ne : r₀ ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h0)
  have hexp_neg : Filter.Tendsto (fun t ↦ Real.exp (-ε * t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hε) Filter.tendsto_id)
  have hden : Filter.Tendsto (fun t ↦ r₀ + (1 - r₀) * Real.exp (-ε * t))
      Filter.atTop (nhds r₀) := by
    simpa using (tendsto_const_nhds (x := r₀)).add
      ((tendsto_const_nhds (x := 1 - r₀)).mul hexp_neg)
  have hquot : Filter.Tendsto (fun t ↦ r₀ / (r₀ + (1 - r₀) * Real.exp (-ε * t)))
      Filter.atTop (nhds 1) := by
    have hd := (tendsto_const_nhds (x := r₀)).div hden hr₀_ne
    rw [div_self hr₀_ne] at hd
    exact hd
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  rw [hα.norm_sq_eq hε.le ht h0]
  have hexp_ne : Real.exp (ε * t) ≠ 0 := Real.exp_ne_zero _
  have hmul : Real.exp (ε * t) * Real.exp (-ε * t) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  calc
    r₀ / (r₀ + (1 - r₀) * Real.exp (-ε * t))
        = (r₀ * Real.exp (ε * t)) /
            ((r₀ + (1 - r₀) * Real.exp (-ε * t)) * Real.exp (ε * t)) := by
          rw [mul_div_mul_right _ _ hexp_ne]
    _ = (r₀ * Real.exp (ε * t)) / (r₀ * Real.exp (ε * t) + (1 - r₀)) := by
          congr 1
          calc
            (r₀ + (1 - r₀) * Real.exp (-ε * t)) * Real.exp (ε * t)
                = r₀ * Real.exp (ε * t) +
                    (1 - r₀) * (Real.exp (ε * t) * Real.exp (-ε * t)) := by
                  ring
            _ = r₀ * Real.exp (ε * t) + (1 - r₀) := by rw [hmul, mul_one]

/-- Non-stationary positive-damping non-vacuity witness for the Stuart–Landau envelope ODE:
at $\varepsilon = 1$, the real logistic trajectory
$\alpha(t) = (1 + e^{-t})^{-1/2}$ starts at $\|\alpha(0)\|^2 = 1/2 \neq 1$, satisfies
$\dot{\alpha}(t) = \frac{1}{2}(1 - \|\alpha(t)\|^2)\alpha(t)$ for all $t \in \mathbb{R}$, and
converges in squared norm to the unit circle $\|\alpha(t)\|^2 \to 1$ as $t \to +\infty$. -/
theorem exists_isStuartLandauSol_nonstationary_tendsto :
    ∃ (ε : ℝ) (α : ℝ → ℂ),
      0 < ε ∧ α 0 ≠ 0 ∧ ‖α 0‖ ^ 2 ≠ 1 ∧
      IsStuartLandauSol ε α ∧
      Filter.Tendsto (fun t ↦ ‖α t‖ ^ 2) Filter.atTop (nhds 1) := by
  let g : ℝ → ℝ := fun t ↦ (Real.sqrt (1 + Real.exp (-t)))⁻¹
  let α : ℝ → ℂ := fun t ↦ (g t : ℂ)
  have hu_pos : ∀ t : ℝ, 0 < 1 + Real.exp (-t) := fun t ↦ by
    linarith [Real.exp_pos (-t)]
  have hsqrt_pos : ∀ t : ℝ, 0 < Real.sqrt (1 + Real.exp (-t)) := fun t ↦
    Real.sqrt_pos.mpr (hu_pos t)
  have hnorm_sq : ∀ t : ℝ, ‖α t‖ ^ 2 = (1 + Real.exp (-t))⁻¹ := by
    intro t
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (hu_pos t).le]
  have hα0 : α 0 ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact inv_ne_zero (hsqrt_pos 0).ne'
  have hα0_sq : ‖α 0‖ ^ 2 ≠ 1 := by
    rw [hnorm_sq 0]
    norm_num
  have hsol : IsStuartLandauSol 1 α := by
    rw [isStuartLandauSol_iff]
    intro t
    have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) t :=
      (hasDerivAt_id' t).neg
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      have hd := hneg.exp
      change HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * -1) t at hd
      rwa [mul_neg_one] at hd
    have hu : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using hexp.const_add (1 : ℝ)
    have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 + Real.exp (-s)))
        (-Real.exp (-t) / (2 * Real.sqrt (1 + Real.exp (-t)))) t :=
      hu.sqrt (hu_pos t).ne'
    have hg : HasDerivAt g
        (-(-Real.exp (-t) / (2 * Real.sqrt (1 + Real.exp (-t)))) /
          (Real.sqrt (1 + Real.exp (-t))) ^ 2) t :=
      hsqrt.inv (hsqrt_pos t).ne'
    have hderiv_eq :
        -(-Real.exp (-t) / (2 * Real.sqrt (1 + Real.exp (-t)))) /
            (Real.sqrt (1 + Real.exp (-t))) ^ 2 =
          (1 / 2 * (1 - ‖α t‖ ^ 2)) * g t := by
      rw [hnorm_sq t]
      have hs : Real.sqrt (1 + Real.exp (-t)) ≠ 0 := (hsqrt_pos t).ne'
      have hu0 : 1 + Real.exp (-t) ≠ 0 := (hu_pos t).ne'
      have hsq : Real.sqrt (1 + Real.exp (-t)) ^ 2 = 1 + Real.exp (-t) :=
        Real.sq_sqrt (hu_pos t).le
      change -(-Real.exp (-t) / (2 * Real.sqrt (1 + Real.exp (-t)))) /
          (Real.sqrt (1 + Real.exp (-t))) ^ 2 =
        (1 / 2 * (1 - (1 + Real.exp (-t))⁻¹)) * (Real.sqrt (1 + Real.exp (-t)))⁻¹
      rw [hsq]
      field_simp [hs, hu0]
      ring
    rw [hderiv_eq] at hg
    have hcomp := hg.ofReal_comp
    have hrhs :
        ((((1 / 2 * (1 - ‖α t‖ ^ 2)) * g t : ℝ) : ℂ)) = stuartLandauRHS 1 (α t) := by
      rw [stuartLandauRHS_def]
      simp only [Complex.ofReal_mul]
      rfl
    rwa [hrhs] at hcomp
  exact ⟨1, α, zero_lt_one, hα0, hα0_sq, hsol, hsol.tendsto_norm_sq_atTop zero_lt_one hα0⟩

/-! ### 3. 1D and 3D discrete-to-continuum Laplacian limits -/

private lemma tendsto_slope_deriv_add_sub {u : ℝ → ℝ} {x : ℝ}
    (hdu : DifferentiableAt ℝ (deriv u) x) :
    Filter.Tendsto
      (fun h : ℝ ↦ (deriv u (x + h) - deriv u (x - h)) / (2 * h))
      (nhdsWithin 0 {0}ᶜ) (nhds (deriv (deriv u) x)) := by
  have hplus : Filter.Tendsto (fun h : ℝ ↦ h⁻¹ • (deriv u (x + h) - deriv u x))
      (nhdsWithin 0 {0}ᶜ) (nhds (deriv (deriv u) x)) :=
    hasDerivAt_iff_tendsto_slope_zero.mp hdu.hasDerivAt
  have hneg_tendsto :
      Filter.Tendsto (fun h : ℝ ↦ -h) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using
        ((continuous_neg (G := ℝ)).continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds
    · filter_upwards [(self_mem_nhdsWithin : ({0}ᶜ : Set ℝ) ∈ nhdsWithin (0 : ℝ) {0}ᶜ)] with h hh
      exact neg_ne_zero.mpr hh
  have hminus : Filter.Tendsto (fun h : ℝ ↦ (-h)⁻¹ • (deriv u (x - h) - deriv u x))
      (nhdsWithin 0 {0}ᶜ) (nhds (deriv (deriv u) x)) := by
    have hc := hplus.comp hneg_tendsto
    simp only [Function.comp_def, ← sub_eq_add_neg] at hc
    exact hc
  have havg : Filter.Tendsto
      (fun h : ℝ ↦ (1 / 2 : ℝ) * (h⁻¹ • (deriv u (x + h) - deriv u x) +
        (-h)⁻¹ • (deriv u (x - h) - deriv u x)))
      (nhdsWithin 0 {0}ᶜ) (nhds (deriv (deriv u) x)) := by
    have hm := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (hplus.add hminus)
    have hval : (1 / 2 : ℝ) * (deriv (deriv u) x + deriv (deriv u) x) = deriv (deriv u) x := by ring
    rw [hval] at hm
    exact hm
  refine havg.congr' ?_
  filter_upwards [(self_mem_nhdsWithin : ({0}ᶜ : Set ℝ) ∈ nhdsWithin (0 : ℝ) {0}ᶜ)] with h hh
  simp only [smul_eq_mul]
  field_simp [hh]
  ring

/-- Centered second-order difference quotient convergence to the second derivative for $C^2$
functions on $\mathbb{R}$. -/
theorem tendsto_secondDiff_deriv2 {u : ℝ → ℝ} {x : ℝ} (hu : ContDiffAt ℝ 2 u x) :
    Filter.Tendsto (fun h : ℝ ↦ (u (x + h) - 2 * u x + u (x - h)) / h ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (deriv (deriv u) x)) := by
  obtain ⟨s, hs_nhds, hs_cd⟩ := hu.contDiffOn (m := 2) (by norm_num) (by simp)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hs_nhds
  have hu_diff_ball : ∀ y ∈ Metric.ball x δ, DifferentiableAt ℝ u y := fun y hy ↦
    ((hs_cd.differentiableOn (by norm_num)).mono hball).differentiableAt
      (IsOpen.mem_nhds Metric.isOpen_ball hy)
  have hdu_cd : ContDiffAt ℝ 1 (deriv u) x := by
    have hfd : ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ u y 1) x :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffAt (x := x)
        (hu.fderiv_right (m := 1) (by norm_num))
    simpa [fderiv_apply_one_eq_deriv] using hfd
  have hdu0 : DifferentiableAt ℝ (deriv u) x := hdu_cd.differentiableAt (by norm_num)
  have hf_deriv : ∀ h ∈ Set.Ioo (-δ) δ,
      HasDerivAt (fun t ↦ u (x + t) - 2 * u x + u (x - t))
        (deriv u (x + h) - deriv u (x - h)) h := by
    intro h hh
    have hy1 : x + h ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_lt]
      exact hh
    have hy2 : x - h ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_lt]
      exact hh
    have hd1 : HasDerivAt (fun t ↦ u (x + t)) (deriv u (x + h)) h := by
      have hc := (hu_diff_ball (x + h) hy1).hasDerivAt.comp h ((hasDerivAt_id h).const_add x)
      change HasDerivAt (fun t ↦ u (x + t)) (deriv u (x + h) * 1) h at hc
      rwa [mul_one] at hc
    have hd2 : HasDerivAt (fun t ↦ u (x - t)) (-deriv u (x - h)) h := by
      have hc := (hu_diff_ball (x - h) hy2).hasDerivAt.comp h ((hasDerivAt_id h).const_sub x)
      change HasDerivAt (fun t ↦ u (x - t)) (deriv u (x - h) * -1) h at hc
      rwa [mul_neg_one] at hc
    have htot := (hd1.sub (hasDerivAt_const h (2 * u x))).add hd2
    change HasDerivAt (fun t ↦ u (x + t) - 2 * u x + u (x - t))
      (deriv u (x + h) - 0 + -deriv u (x - h)) h at htot
    have hval : deriv u (x + h) - 0 + -deriv u (x - h) = deriv u (x + h) - deriv u (x - h) := by
      ring
    rwa [hval] at htot
  have hg_deriv : ∀ h : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * h) h := fun h ↦ by
    simpa using hasDerivAt_pow 2 h
  have hf0 : Filter.Tendsto (fun t ↦ u (x + t) - 2 * u x + u (x - t)) (nhds 0) (nhds 0) := by
    have hc := (hu_diff_ball x (Metric.mem_ball_self hδ_pos)).continuousAt
    have hadd : ContinuousAt (fun t : ℝ ↦ x + t) 0 :=
      (continuous_const.add continuous_id).continuousAt
    have hsub : ContinuousAt (fun t : ℝ ↦ x - t) 0 :=
      (continuous_const.sub continuous_id).continuousAt
    have h1 : Filter.Tendsto (fun t ↦ u (x + t)) (nhds 0) (nhds (u x)) := by
      have hxadd : x + (0 : ℝ) = x := add_zero x
      have hc0 : ContinuousAt u (x + (0 : ℝ)) := by rwa [hxadd]
      have hcomp := hc0.tendsto.comp hadd.tendsto
      change Filter.Tendsto (fun t ↦ u (x + t)) (nhds 0) (nhds (u (x + 0))) at hcomp
      rwa [hxadd] at hcomp
    have h2 : Filter.Tendsto (fun t ↦ u (x - t)) (nhds 0) (nhds (u x)) := by
      have hxsub : x - (0 : ℝ) = x := sub_zero x
      have hc0 : ContinuousAt u (x - (0 : ℝ)) := by rwa [hxsub]
      have hcomp := hc0.tendsto.comp hsub.tendsto
      change Filter.Tendsto (fun t ↦ u (x - t)) (nhds 0) (nhds (u (x - 0))) at hcomp
      rwa [hxsub] at hcomp
    have htot := (h1.sub (tendsto_const_nhds (x := 2 * u x))).add h2
    have hval : u x - 2 * u x + u x = 0 := by ring
    rw [hval] at htot
    exact htot
  have hg0 : Filter.Tendsto (fun t : ℝ ↦ t ^ 2) (nhds 0) (nhds 0) := by
    simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto
  have hslope := tendsto_slope_deriv_add_sub hdu0
  have hright : Filter.Tendsto (fun h : ℝ ↦ (u (x + h) - 2 * u x + u (x - h)) / h ^ 2)
      (𝓝[>] (0 : ℝ)) (nhds (deriv (deriv u) x)) :=
    HasDerivAt.lhopital_zero_right_on_Ioo hδ_pos
      (fun h hh ↦ hf_deriv h ⟨by linarith [hh.1], hh.2⟩)
      (fun h _ ↦ hg_deriv h)
      (fun h hh ↦ mul_ne_zero two_ne_zero hh.1.ne')
      (hf0.mono_left nhdsWithin_le_nhds)
      (hg0.mono_left nhdsWithin_le_nhds)
      (hslope.mono_left (nhdsWithin_mono 0 fun _ hh ↦ ne_of_gt hh))
  have hleft : Filter.Tendsto (fun h : ℝ ↦ (u (x + h) - 2 * u x + u (x - h)) / h ^ 2)
      (𝓝[<] (0 : ℝ)) (nhds (deriv (deriv u) x)) :=
    HasDerivAt.lhopital_zero_left_on_Ioo (neg_lt_zero.mpr hδ_pos)
      (fun h hh ↦ hf_deriv h ⟨hh.1, by linarith [hh.2]⟩)
      (fun h _ ↦ hg_deriv h)
      (fun h hh ↦ mul_ne_zero two_ne_zero hh.2.ne)
      (hf0.mono_left nhdsWithin_le_nhds)
      (hg0.mono_left nhdsWithin_le_nhds)
      (hslope.mono_left (nhdsWithin_mono 0 fun _ hh ↦ ne_of_lt hh))
  change Filter.Tendsto (fun h : ℝ ↦ (u (x + h) - 2 * u x + u (x - h)) / h ^ 2)
    (𝓝[≠] (0 : ℝ)) (nhds (deriv (deriv u) x))
  rw [← nhdsLT_sup_nhdsGT]
  exact hleft.sup hright

/-- Scaling `Lattice.discreteLaplacian` by $1 / h^2$ on step-$h$ samples of a $C^2$ function on
$\mathbb{R}$ converges to the second derivative as $h \to 0$ in $\{0\}^c$. -/
theorem tendsto_latticeDiscreteLaplacian_deriv2 {u : ℝ → ℝ} {x : ℝ} (hu : ContDiffAt ℝ 2 u x) :
    Filter.Tendsto
      (fun h : ℝ ↦ Lattice.discreteLaplacian (fun i : ℤ ↦ u (x + (i : ℝ) * h)) 0 / h ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (deriv (deriv u) x)) := by
  refine (tendsto_secondDiff_deriv2 hu).congr fun h ↦ ?_
  simp only [Lattice.discreteLaplacian_def, zero_add, zero_sub, Int.cast_one, Int.cast_neg,
    Int.cast_zero, one_mul, neg_one_mul, zero_mul, add_zero, zsmul_eq_mul, Int.cast_ofNat,
    ← sub_eq_add_neg]

private lemma discreteLaplacian3D_sample_eq (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (h : ℝ) :
    DiscreteBox.discreteLaplacian
      (fun p : Fin 3 → ℤ ↦
        u (x + ∑ a : Fin 3, ((p a : ℝ) * h) • EuclideanSpace.single a (1 : ℝ))) 0 =
      ∑ a : Fin 3,
        (u (x + h • EuclideanSpace.single a (1 : ℝ)) - 2 * u x +
          u (x - h • EuclideanSpace.single a (1 : ℝ))) := by
  rw [DiscreteBox.discreteLaplacian_eq_sum_sub]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h0 :
      (∑ b : Fin 3, (((0 : Fin 3 → ℤ) b : ℝ) * h) • EuclideanSpace.single b (1 : ℝ)) = 0 := by
    simp
  have hplus :
      (∑ b : Fin 3, (((0 + Pi.single a (1 : ℤ) : Fin 3 → ℤ) b : ℝ) * h) •
        EuclideanSpace.single b (1 : ℝ)) = h • EuclideanSpace.single a (1 : ℝ) := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      simp [hba]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  have hminus :
      (∑ b : Fin 3, (((0 - Pi.single a (1 : ℤ) : Fin 3 → ℤ) b : ℝ) * h) •
        EuclideanSpace.single b (1 : ℝ)) = -(h • EuclideanSpace.single a (1 : ℝ)) := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      simp [hba]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  rw [h0, hplus, hminus, add_zero, ← sub_eq_add_neg]
  ring

private lemma deriv2_line_slice_eq_fderiv {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : ContDiffAt ℝ 2 u x) (v : EuclideanSpace ℝ (Fin 3)) :
    deriv (deriv (fun s : ℝ ↦ u (x + s • v))) 0 =
      fderiv ℝ (fun y ↦ fderiv ℝ u y v) x v := by
  obtain ⟨U, hU_nhds, hU_cd⟩ := hu.contDiffOn (m := 2) (by norm_num) (by simp)
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  have hu_diff : ∀ y ∈ Metric.ball x r, DifferentiableAt ℝ u y := fun y hy ↦
    ((hU_cd.differentiableOn (by norm_num)).mono hball).differentiableAt
      (IsOpen.mem_nhds Metric.isOpen_ball hy)
  have hline_deriv : ∀ᶠ s in nhds (0 : ℝ),
      deriv (fun t : ℝ ↦ u (x + t • v)) s = fderiv ℝ u (x + s • v) v := by
    have hcont : ContinuousAt (fun s : ℝ ↦ x + s • v) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hmem : ∀ᶠ s in nhds (0 : ℝ), x + s • v ∈ Metric.ball x r := by
      have hb : Metric.ball x r ∈ nhds (x + (0 : ℝ) • v) := by
        simpa using Metric.ball_mem_nhds x hr_pos
      exact hcont.preimage_mem_nhds hb
    filter_upwards [hmem] with s hs
    have hray : HasDerivAt (fun t : ℝ ↦ x + t • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add x
    exact ((hu_diff (x + s • v) hs).hasFDerivAt.comp_hasDerivAt s hray).deriv
  rw [Filter.EventuallyEq.deriv_eq hline_deriv]
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have heval_diff : DifferentiableAt ℝ (fun y ↦ fderiv ℝ u y v) x :=
    (ContinuousLinearMap.apply ℝ ℝ v).differentiableAt.comp x hfderiv_diff
  have hx0 : x + (0 : ℝ) • v = x := by simp
  have heval_diff0 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ u y v) (x + (0 : ℝ) • v) := by
    rwa [hx0]
  have hray0 : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hd0 := (heval_diff0.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hray0).deriv
  rwa [hx0] at hd0

/-- Scaling `DiscreteBox.discreteLaplacian` by $1 / h^2$ on step-$h$ samples of a $C^2$ function on
$\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`) converges to `Laplacian.laplacian u x` as $h \to 0$
in $\{0\}^c$. -/
theorem tendsto_discreteLaplacian3D_laplacian {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : ContDiffAt ℝ 2 u x) :
    Filter.Tendsto
      (fun h : ℝ ↦
        DiscreteBox.discreteLaplacian
          (fun p : Fin 3 → ℤ ↦
            u (x + ∑ a : Fin 3, ((p a : ℝ) * h) • EuclideanSpace.single a (1 : ℝ))) 0 / h ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (Laplacian.laplacian u x)) := by
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hlap : Laplacian.laplacian u x =
      ∑ a : Fin 3, fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single a (1 : ℝ))) x
        (EuclideanSpace.single a (1 : ℝ)) := by
    have h1 := TauCeti.laplacian_eq_sum_fderiv_fderiv_apply
      (EuclideanSpace.basisFun (Fin 3) ℝ) hfderiv_diff
    simpa [EuclideanSpace.basisFun_apply] using h1
  rw [hlap]
  have hterm : ∀ a : Fin 3,
      Filter.Tendsto
        (fun h : ℝ ↦
          (u (x + h • EuclideanSpace.single a (1 : ℝ)) - 2 * u x +
            u (x - h • EuclideanSpace.single a (1 : ℝ))) / h ^ 2)
        (nhdsWithin 0 {0}ᶜ)
        (nhds (fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single a (1 : ℝ))) x
          (EuclideanSpace.single a (1 : ℝ)))) := by
    intro a
    set v := EuclideanSpace.single a (1 : ℝ)
    have hslice_cd : ContDiffAt ℝ 2 (fun s : ℝ ↦ u (x + s • v)) 0 := by
      have hray_cd : ContDiff ℝ 2 (fun s : ℝ ↦ x + s • v) :=
        contDiff_const.add (contDiff_id.smul contDiff_const)
      have hu0 : ContDiffAt ℝ 2 u (x + (0 : ℝ) • v) := by simpa using hu
      exact hu0.comp (0 : ℝ) hray_cd.contDiffAt
    have hlim := tendsto_secondDiff_deriv2 hslice_cd
    rw [deriv2_line_slice_eq_fderiv hu v] at hlim
    refine hlim.congr fun h ↦ ?_
    simp [sub_eq_add_neg, neg_smul]
  have hsum := ((hterm 0).add (hterm 1)).add (hterm 2)
  have hsum' : Filter.Tendsto
      (fun h : ℝ ↦
        ∑ a : Fin 3,
          (u (x + h • EuclideanSpace.single a (1 : ℝ)) - 2 * u x +
            u (x - h • EuclideanSpace.single a (1 : ℝ))) / h ^ 2)
      (nhdsWithin 0 {0}ᶜ)
      (nhds
        (∑ a : Fin 3, fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single a (1 : ℝ))) x
          (EuclideanSpace.single a (1 : ℝ)))) := by
    simpa only [Fin.sum_univ_three] using hsum
  refine hsum'.congr fun h ↦ ?_
  rw [discreteLaplacian3D_sample_eq, Finset.sum_div]

/-! ### 4. Spatially homogeneous reduction, network linearization, and Erratum 1 counterexamples -/

/-- A spatially constant field $(x, t) \mapsto u(t)$ solves the 1D continuum hybrid
Rayleigh–van der Pol PDE if and only if $u$ solves the spatially homogeneous ODE
`IsHomogeneousRvdPSol ω₀ ε δ μ u`. -/
theorem isHybridRvdPPDE1D_const_space_iff (ω₀ ε δ μ : ℝ) (u : ℝ → ℝ) :
    IsHybridRvdPPDE1D ω₀ ε δ μ (fun _ t ↦ u t) ↔ IsHomogeneousRvdPSol ω₀ ε δ μ u := by
  rw [isHybridRvdPPDE1D_iff, isHomogeneousRvdPSol_iff]
  constructor
  · rintro ⟨u_t, u_tt, u_x, u_xx, hu_t, hu_tt, hu_x, hu_xx, hpde⟩
    refine ⟨fun t ↦ u_t 0 t, fun t ↦ hu_t 0 t, fun t ↦ ?_⟩
    have hux_zero : ∀ x s, u_x x s = 0 := fun x s ↦
      (hu_x x s).unique (hasDerivAt_const x (u s))
    have huxx_zero : u_xx 0 t = 0 := by
      have hconst : HasDerivAt (fun y : ℝ ↦ u_x y t) 0 0 := by
        simpa [hux_zero] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      exact (hu_xx 0 t).unique hconst
    have h0 := hpde 0 t
    rw [huxx_zero] at h0
    convert hu_tt 0 t using 1
    rw [h0]
    simp only [hybridRvdPRHS_def]
    ring
  · rintro ⟨v, huv, hvv⟩
    refine ⟨fun _ t ↦ v t,
      fun _ t ↦ -(ω₀ ^ 2 - 2 * μ) * u t + ε * (1 - (u t) ^ 2 - δ * (v t) ^ 2) * v t,
      fun _ _ ↦ 0, fun _ _ ↦ 0,
      fun _ t ↦ huv t, fun _ t ↦ hvv t,
      fun x t ↦ hasDerivAt_const x (u t), fun x _ ↦ hasDerivAt_const x 0,
      fun _ t ↦ ?_⟩
    simp only [hybridRvdPRHS_def]
    ring

/-- Setting $\varepsilon = 0$ and $\delta = 0$ in the coupled hybrid Rayleigh–van der Pol network
right-hand side recovers the linear harmonic network acceleration $-\omega^2 u_i +
  \mu \sum_j a_{ij} u_j$. -/
theorem hybridRvdP_network_linearize {N : ℕ} (ω μ : ℝ) (a : Matrix (Fin N) (Fin N) ℝ)
    (u v : Fin N → ℝ) (i : Fin N) :
    hybridRvdPRHS ω 0 0 (u i) (v i) + μ * ∑ j : Fin N, a i j * u j =
      -ω ^ 2 * u i + μ * ∑ j : Fin N, a i j * u j := by
  simp [hybridRvdPRHS_def]

/-- Concrete positive-parameter counterexample showing that the unfactored equation printed in
`\label{equation2}` (`unfactoredHybridRvdPRHS`) differs from the factored hybrid oscillator
(`\label{eq1}`, `hybridRvdPRHS`) at $(\omega_0, \varepsilon, \delta, u, v) = (1, 1, 1, 0, 1)$. -/
theorem erratum1_counterexample_unfactored :
    unfactoredHybridRvdPRHS 1 1 1 0 1 ≠ hybridRvdPRHS 1 1 1 0 1 := by
  simp only [unfactoredHybridRvdPRHS_def, hybridRvdPRHS_def]
  norm_num

/-- Concrete positive-parameter counterexample showing that the unfactored intermediate equation
printed on line 181 (`line181HybridRvdPRHS`) differs from the factored hybrid oscillator
(`\label{eq1}`, `hybridRvdPRHS`) at $(\omega_0, \varepsilon, \delta, u, v) = (1, 2, 1, 0, 1)$. -/
theorem erratum1_counterexample_line181 :
    line181HybridRvdPRHS 1 2 1 0 1 ≠ hybridRvdPRHS 1 2 1 0 1 := by
  simp only [line181HybridRvdPRHS_def, hybridRvdPRHS_def]
  norm_num

end Papers.arxiv_2208_09119
