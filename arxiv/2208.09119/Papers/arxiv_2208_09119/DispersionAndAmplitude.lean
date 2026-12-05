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

public import Papers.arxiv_2208_09119.TravellingWaves
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Dispersion Kinematics, Amplitude-Parametrized Wave Families, and Non-Superposition

This module formalizes Sections 4 and 5 (`\label{eq3}`, lines 451–474) of Carles Tardío Pi,
Jorge A. Castillo Medina, and Pablo Padilla Longoria, *Synchronization Fronts in a Spatially
Extended System of Hybrid Rayleigh-van der Pol Oscillators* (`arXiv:2208.09119v1`):

1. **Phase velocity, linear dispersion, and undistorted propagation** (Section 4, line 451):
   phase velocity $v_{\mathrm{p}} = \omega_0 / k$, linear dispersion $\omega(k) = v_{\mathrm{p}} k$,
   group velocity $v_{\mathrm{g}}(k) = \omega'(k)$, equality $v_{\mathrm{p}} = v_{\mathrm{g}} =
   \omega_0 / \sqrt{2}$, undistorted Galilean shift invariance $u(x - v_{\mathrm{p}}\tau, t + \tau)
   = u(x, t)$, and spatial periodicity with wavelength $\lambda = \sqrt{2}\pi$.
2. **Amplitude-parametrized PDE and squared-amplitude repair** (Section 4,
   lines 456–463): exact classification showing that $u(x, t) = A \sin(\omega_0 t + \sqrt{2}\,x)$
   solves the linear-$A$ equation $u_{tt} = -\omega_0^2 u + \varepsilon(A - u^2 - u_t^2 /
   \omega_0^2) u_t + 2\mu u + \mu u_{xx}$ if and only if $A = 0$ or $A = 1$, an explicit
   positive-parameter counterexample (`erratum5_counterexample_amplitude`), and the exact
   repaired family with parameter $A^2$ (equivalently $u = \sqrt{A}\,\sin(\omega_0 t + \sqrt{2}\,x)$
   for $A \ge 0$).
3. **Failure of linear superposition, zero-damping linearity, and joint witness** (Section 5,
   line 472): proofs that neither $u_+ + u_+$ nor $u_+ + u_-$ solves the 1D hybrid
   Rayleigh–van der Pol PDE for $\omega_0 \neq 0, \varepsilon \neq 0$, sharpness via linear
   superposition and scalar homogeneity at $\varepsilon = 0$, and a joint non-vacuity witness on
   $(\omega_0, \varepsilon, \delta, \mu) = (2, 1, 1/4, \sqrt{2})$.
-/

public section

namespace Papers.arxiv_2208_09119

/-! ### 1. Phase velocity, group velocity, and undistorted wave kinematics -/

/-- Phase velocity $v_{\mathrm{p}} = \omega_0 / k$ of a harmonic wave with angular frequency
$\omega_0$ and wavenumber $k$. -/
noncomputable def phaseVelocity (ω₀ k : ℝ) : ℝ :=
  ω₀ / k

/-- Definitional unfolding of `phaseVelocity`. -/
theorem phaseVelocity_def (ω₀ k : ℝ) :
    phaseVelocity ω₀ k = ω₀ / k := by
  rfl

/-- Phase velocity $v_{\mathrm{p}} = \omega_0 / \sqrt{2}$ of the 1D harmonic travelling wave at
wavenumber $k = \sqrt{2}$. -/
theorem phaseVelocity_sqrt_two (ω₀ : ℝ) :
    phaseVelocity ω₀ (Real.sqrt 2) = ω₀ / Real.sqrt 2 := by
  rfl

/-- Linear dispersion relation $\omega(k) = v_{\mathrm{p}} k$ with constant phase velocity
$v_{\mathrm{p}}$. -/
def linearDispersion (vp k : ℝ) : ℝ :=
  vp * k

/-- Definitional unfolding of `linearDispersion`. -/
theorem linearDispersion_def (vp k : ℝ) :
    linearDispersion vp k = vp * k := by
  rfl

/-- Group velocity $v_{\mathrm{g}}(k) = \omega'(k)$ associated to a dispersion relation
$\omega : \mathbb{R} \to \mathbb{R}$ at wavenumber $k$. -/
noncomputable def groupVelocity (ω : ℝ → ℝ) (k : ℝ) : ℝ :=
  deriv ω k

/-- Definitional unfolding of `groupVelocity`. -/
theorem groupVelocity_def (ω : ℝ → ℝ) (k : ℝ) :
    groupVelocity ω k = deriv ω k := by
  rfl

/-- The group velocity of a linear dispersion branch $\omega(k) = v_{\mathrm{p}} k$ equals the
constant phase velocity $v_{\mathrm{p}}$ at every wavenumber $k$. -/
@[simp, grind =]
theorem groupVelocity_linearDispersion (vp k : ℝ) :
    groupVelocity (linearDispersion vp) k = vp := by
  rw [groupVelocity_def, show linearDispersion vp = fun y ↦ vp * y from
    funext (linearDispersion_def vp)]
  exact (((hasDerivAt_id' k).const_mul vp).congr_deriv (mul_one vp)).deriv

/-- Evaluating the linear dispersion relation with phase velocity $\omega_0 / \sqrt{2}$ at
wavenumber $k = \sqrt{2}$ recovers $\omega_0$. -/
theorem linearDispersion_phaseVelocity_sqrt_two (ω₀ : ℝ) :
    linearDispersion (phaseVelocity ω₀ (Real.sqrt 2)) (Real.sqrt 2) = ω₀ := by
  rw [linearDispersion_def, phaseVelocity_def, div_mul_cancel₀ ω₀ (Real.sqrt_pos.2 two_pos).ne']

/-- At wavenumber $k = \sqrt{2}$, the phase velocity $v_{\mathrm{p}} = \omega_0 / \sqrt{2}$ equals
the group velocity of the corresponding linear dispersion branch
$\omega(k) = v_{\mathrm{p}} k$. -/
theorem phaseVelocity_eq_groupVelocity_sqrt_two (ω₀ : ℝ) :
    phaseVelocity ω₀ (Real.sqrt 2) =
      groupVelocity (linearDispersion (phaseVelocity ω₀ (Real.sqrt 2))) (Real.sqrt 2) :=
  (groupVelocity_linearDispersion _ _).symm

/-- Undistorted translation identity for `travellingWave1D` at $k = \sqrt{2}$: advancing
time by $\tau$ and shifting space by $-v_{\mathrm{p}} \tau$ leaves the wave profile invariant. -/
theorem travellingWave1D_undistorted_shift (ω₀ x t τ : ℝ) :
    travellingWave1D ω₀ (Real.sqrt 2) (x - phaseVelocity ω₀ (Real.sqrt 2) * τ) (t + τ) =
      travellingWave1D ω₀ (Real.sqrt 2) x t := by
  have hsqrt : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  simp only [travellingWave1D_def, phaseVelocity_def]
  congr 1
  field_simp [hsqrt]
  ring

/-- Spatial periodicity of `travellingWave1D` at wavenumber $k = \sqrt{2}$ with wavelength
$\lambda = 2\pi / \sqrt{2} = \sqrt{2}\pi$. -/
theorem travellingWave1D_space_periodic (ω₀ t : ℝ) :
    Function.Periodic (fun x ↦ travellingWave1D ω₀ (Real.sqrt 2) x t) (Real.sqrt 2 * Real.pi) := by
  intro x
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
  have hphase : ω₀ * t + Real.sqrt 2 * (x + Real.sqrt 2 * Real.pi) =
      (ω₀ * t + Real.sqrt 2 * x) + 2 * Real.pi := by
    calc
      ω₀ * t + Real.sqrt 2 * (x + Real.sqrt 2 * Real.pi)
          = ω₀ * t + Real.sqrt 2 * x + (Real.sqrt 2 * Real.sqrt 2) * Real.pi := by ring
      _ = (ω₀ * t + Real.sqrt 2 * x) + 2 * Real.pi := by rw [hsq]
  simp only [travellingWave1D_def, hphase, Real.sin_add_two_pi]

/-! ### 2. Amplitude-parametrized PDE and squared-amplitude wave family -/

/-- Amplitude-scaled 1D harmonic travelling wave $u(x, t) = A \sin(\omega_0 t + k x)$. -/
noncomputable def scaledTravellingWave1D (A ω₀ k x t : ℝ) : ℝ :=
  A * Real.sin (ω₀ * t + k * x)

/-- Definitional unfolding of `scaledTravellingWave1D`. -/
theorem scaledTravellingWave1D_def (A ω₀ k x t : ℝ) :
    scaledTravellingWave1D A ω₀ k x t = A * Real.sin (ω₀ * t + k * x) := by
  rfl

/-- At zero amplitude $A = 0$, the scaled travelling wave vanishes identically. -/
@[simp, grind =]
theorem scaledTravellingWave1D_zero (ω₀ k x t : ℝ) :
    scaledTravellingWave1D 0 ω₀ k x t = 0 := by
  simp [scaledTravellingWave1D_def]

/-- At unit amplitude $A = 1$, `scaledTravellingWave1D` reduces to `travellingWave1D`. -/
@[simp, grind =]
theorem scaledTravellingWave1D_one (ω₀ k x t : ℝ) :
    scaledTravellingWave1D 1 ω₀ k x t = travellingWave1D ω₀ k x t := by
  simp [scaledTravellingWave1D_def, travellingWave1D_def]

private lemma isAmplitudeRvdPPDE1D_scaled_iff_aux {ω₀ : ℝ} (hω : ω₀ ≠ 0) (ε C B μ k : ℝ) :
    IsAmplitudeRvdPPDE1D ω₀ ε C μ (scaledTravellingWave1D B ω₀ k) ↔
      ε * (C - B ^ 2) * B = 0 ∧ B * μ * (2 - k ^ 2) = 0 := by
  rw [isAmplitudeRvdPPDE1D_iff]
  have hω2 : ω₀ ^ 2 ≠ 0 := pow_ne_zero 2 hω
  have hut0 : ∀ x t, HasDerivAt (scaledTravellingWave1D B ω₀ k x)
      (B * ω₀ * Real.cos (ω₀ * t + k * x)) t := by
    intro x t
    have hfun : (fun s ↦ B * travellingWave1D ω₀ k x s) = scaledTravellingWave1D B ω₀ k x := by
      ext s
      rw [travellingWave1D_def, scaledTravellingWave1D_def]
    rw [← hfun]
    exact ((hasDerivAt_travellingWave1D_time ω₀ k x t).const_mul B).congr_deriv (by ring)
  have hutt0 : ∀ x t, HasDerivAt (fun s ↦ B * ω₀ * Real.cos (ω₀ * s + k * x))
      (-B * ω₀ ^ 2 * Real.sin (ω₀ * t + k * x)) t := by
    intro x t
    have hfun : (fun s ↦ B * ω₀ * Real.cos (ω₀ * s + k * x)) =
        fun s ↦ B * (ω₀ * Real.cos (ω₀ * s + k * x)) := funext fun _ ↦ mul_assoc _ _ _
    rw [hfun]
    exact ((hasDerivAt_travellingWave1D_time_second ω₀ k x t).const_mul B).congr_deriv (by ring)
  have hux0 : ∀ x t, HasDerivAt (fun y ↦ scaledTravellingWave1D B ω₀ k y t)
      (B * k * Real.cos (ω₀ * t + k * x)) x := by
    intro x t
    have hfun : (fun y ↦ B * travellingWave1D ω₀ k y t) =
        fun y ↦ scaledTravellingWave1D B ω₀ k y t := by
      ext y
      rw [travellingWave1D_def, scaledTravellingWave1D_def]
    rw [← hfun]
    exact ((hasDerivAt_travellingWave1D_space ω₀ k x t).const_mul B).congr_deriv (by ring)
  have huxx0 : ∀ x t, HasDerivAt (fun y ↦ B * k * Real.cos (ω₀ * t + k * y))
      (-B * k ^ 2 * Real.sin (ω₀ * t + k * x)) x := by
    intro x t
    have hfun : (fun y ↦ B * k * Real.cos (ω₀ * t + k * y)) =
        fun y ↦ B * (k * Real.cos (ω₀ * t + k * y)) := funext fun _ ↦ mul_assoc _ _ _
    rw [hfun]
    exact ((hasDerivAt_travellingWave1D_space_second ω₀ k x t).const_mul B).congr_deriv (by ring)
  have hrhs : ∀ ξ, amplitudeRvdPRHS ω₀ ε C (B * Real.sin ξ) (B * ω₀ * Real.cos ξ) =
      -B * ω₀ ^ 2 * Real.sin ξ + ε * (C - B ^ 2) * B * ω₀ * Real.cos ξ := by
    intro ξ
    have hsq : C - (B * Real.sin ξ) ^ 2 - (B * ω₀ * Real.cos ξ) ^ 2 / ω₀ ^ 2 = C - B ^ 2 := by
      calc
        C - (B * Real.sin ξ) ^ 2 - (B * ω₀ * Real.cos ξ) ^ 2 / ω₀ ^ 2
            = C - B ^ 2 * (Real.sin ξ ^ 2 + Real.cos ξ ^ 2) := by
          field_simp [hω2]
          ring
        _ = C - B ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
    rw [amplitudeRvdPRHS_def, hsq]
    ring
  constructor
  · rintro ⟨u_t, u_tt, u_x, u_xx, hut, hutt, hux, huxx, hpde⟩
    have hut_eq : ∀ x t, u_t x t = B * ω₀ * Real.cos (ω₀ * t + k * x) := fun x t ↦
      (hut x t).unique (hut0 x t)
    have hutt_eq : ∀ x t, u_tt x t = -B * ω₀ ^ 2 * Real.sin (ω₀ * t + k * x) := by
      intro x t
      have hfun : u_t x = fun s ↦ B * ω₀ * Real.cos (ω₀ * s + k * x) := funext (hut_eq x)
      exact (hfun ▸ hutt x t).unique (hutt0 x t)
    have hux_eq : ∀ x t, u_x x t = B * k * Real.cos (ω₀ * t + k * x) := fun x t ↦
      (hux x t).unique (hux0 x t)
    have huxx_eq : ∀ x t, u_xx x t = -B * k ^ 2 * Real.sin (ω₀ * t + k * x) := by
      intro x t
      have hfun : (fun y ↦ u_x y t) = fun y ↦ B * k * Real.cos (ω₀ * t + k * y) :=
        funext fun y ↦ hux_eq y t
      exact (hfun ▸ huxx x t).unique (huxx0 x t)
    have heq : ∀ x t, ε * (C - B ^ 2) * B * ω₀ * Real.cos (ω₀ * t + k * x) +
        B * μ * (2 - k ^ 2) * Real.sin (ω₀ * t + k * x) = 0 := by
      intro x t
      have hp := hpde x t
      rw [hut_eq, hutt_eq, huxx_eq, scaledTravellingWave1D_def, hrhs] at hp
      linarith
    constructor
    · have h0 := heq 0 0
      simp only [mul_zero, add_zero, Real.cos_zero, Real.sin_zero, mul_one] at h0
      exact mul_right_cancel₀ hω (by linarith)
    · let t₀ : ℝ := Real.pi / (2 * ω₀)
      have hphase : ω₀ * t₀ + k * 0 = Real.pi / 2 := by
        dsimp only [t₀]
        field_simp [hω]
        ring
      have h1 := heq 0 t₀
      rw [hphase, Real.cos_pi_div_two, Real.sin_pi_div_two] at h1
      linarith
  · rintro ⟨h1, h2⟩
    refine ⟨fun x t ↦ B * ω₀ * Real.cos (ω₀ * t + k * x),
      fun x t ↦ -B * ω₀ ^ 2 * Real.sin (ω₀ * t + k * x),
      fun x t ↦ B * k * Real.cos (ω₀ * t + k * x),
      fun x t ↦ -B * k ^ 2 * Real.sin (ω₀ * t + k * x),
      hut0, hutt0, hux0, huxx0, fun x t ↦ ?_⟩
    rw [scaledTravellingWave1D_def, hrhs]
    linear_combination -(ω₀ * Real.cos (ω₀ * t + k * x)) * h1 -
      Real.sin (ω₀ * t + k * x) * h2

/-- When $\omega_0 \neq 0$ and $\varepsilon \neq 0$, the scaled wave
$u(x, t) = A \sin(\omega_0 t + \sqrt{2}\,x)$ solves the amplitude-parametrized PDE
$u_{tt} = -\omega_0^2 u + \varepsilon(A - u^2 - u_t^2 / \omega_0^2) u_t + 2\mu u + \mu u_{xx}$
if and only if $A = 0$ or $A = 1$. -/
theorem isAmplitudeRvdPPDE1D_scaled_sqrt_two_iff {ω₀ ε : ℝ} (hω : ω₀ ≠ 0) (hε : ε ≠ 0)
    (A μ : ℝ) :
    IsAmplitudeRvdPPDE1D ω₀ ε A μ (scaledTravellingWave1D A ω₀ (Real.sqrt 2)) ↔
      A = 0 ∨ A = 1 := by
  rw [isAmplitudeRvdPPDE1D_scaled_iff_aux hω]
  simp only [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2), sub_self, mul_zero, and_true]
  constructor
  · intro h
    have hA : (A - A ^ 2) * A = 0 := by
      have h' : ε * ((A - A ^ 2) * A) = 0 := by linear_combination h
      exact (mul_eq_zero.1 h').resolve_left hε
    rcases mul_eq_zero.1 hA with hsub | rfl
    · have hfac : A * (1 - A) = 0 := by linear_combination hsub
      rcases mul_eq_zero.1 hfac with rfl | h1
      · exact Or.inl rfl
      · exact Or.inr (by linarith)
    · exact Or.inl rfl
  · rintro (rfl | rfl) <;> ring

/-- Counterexample with strictly positive parameters $(\omega_0, \varepsilon, A, \mu)$ and
$A \neq 1$ showing that $u(x, t) = A \sin(\omega_0 t + \sqrt{2}\,x)$ fails to solve the linear-$A$
amplitude-parametrized PDE. -/
theorem erratum5_counterexample_amplitude :
    ∃ (ω₀ ε A μ : ℝ), 0 < ω₀ ∧ 0 < ε ∧ 0 < A ∧ A ≠ 1 ∧ 0 < μ ∧
      ¬ IsAmplitudeRvdPPDE1D ω₀ ε A μ (scaledTravellingWave1D A ω₀ (Real.sqrt 2)) := by
  refine ⟨1, 1, 2, 1, one_pos, one_pos, two_pos, by norm_num, one_pos, ?_⟩
  rw [isAmplitudeRvdPPDE1D_scaled_sqrt_two_iff one_ne_zero one_ne_zero]
  norm_num

/-- With squared amplitude parameter $A^2$ in the reaction term, the scaled wave
$u(x, t) = A \sin(\omega_0 t + k x)$ solves `IsAmplitudeRvdPPDE1D` for $\omega_0 \neq 0$
if and only if $A = 0$, $\mu = 0$, $k = \sqrt{2}$, or $k = -\sqrt{2}$. -/
theorem isAmplitudeRvdPPDE1D_sq_iff {ω₀ : ℝ} (hω : ω₀ ≠ 0) (ε A μ k : ℝ) :
    IsAmplitudeRvdPPDE1D ω₀ ε (A ^ 2) μ (scaledTravellingWave1D A ω₀ k) ↔
      A = 0 ∨ μ = 0 ∨ k = Real.sqrt 2 ∨ k = -Real.sqrt 2 := by
  rw [isAmplitudeRvdPPDE1D_scaled_iff_aux hω]
  have hk : 2 - k ^ 2 = 0 ↔ k = Real.sqrt 2 ∨ k = -Real.sqrt 2 := by
    have h2 : (2 : ℝ) = Real.sqrt 2 ^ 2 := (Real.sq_sqrt (by positivity)).symm
    rw [sub_eq_zero, eq_comm]
    nth_rw 1 [h2]
    exact sq_eq_sq_iff_eq_or_eq_neg
  simp only [sub_self, mul_zero, zero_mul, true_and, mul_assoc, mul_eq_zero, hk]

/-- For every $\omega_0 \neq 0$ and all $A, \varepsilon, \mu \in \mathbb{R}$, the scaled wave
$u(x, t) = A \sin(\omega_0 t + \sqrt{2}\,x)$ solves `IsAmplitudeRvdPPDE1D` with amplitude
parameter $A^2$. -/
theorem isAmplitudeRvdPPDE1D_sq_sqrt_two {ω₀ : ℝ} (hω : ω₀ ≠ 0) (ε A μ : ℝ) :
    IsAmplitudeRvdPPDE1D ω₀ ε (A ^ 2) μ (scaledTravellingWave1D A ω₀ (Real.sqrt 2)) :=
  (isAmplitudeRvdPPDE1D_sq_iff hω ε A μ (Real.sqrt 2)).2 (Or.inr (Or.inr (Or.inl rfl)))

/-- For every $\omega_0 \neq 0$, $A \ge 0$, and $\varepsilon, \mu \in \mathbb{R}$, the harmonic
wave $u(x, t) = \sqrt{A}\,\sin(\omega_0 t + \sqrt{2}\,x)$ solves `IsAmplitudeRvdPPDE1D`
with parameter $A$. -/
theorem isAmplitudeRvdPPDE1D_sqrt_amp {ω₀ A : ℝ} (hω : ω₀ ≠ 0) (hA : 0 ≤ A) (ε μ : ℝ) :
    IsAmplitudeRvdPPDE1D ω₀ ε A μ (scaledTravellingWave1D (Real.sqrt A) ω₀ (Real.sqrt 2)) := by
  nth_rw 1 [← Real.sq_sqrt hA]
  exact isAmplitudeRvdPPDE1D_sq_sqrt_two hω ε (Real.sqrt A) μ

/-! ### 3. Failure of linear superposition and joint intended-domain witness -/

/-- Failure of linear superposition for identical harmonic fronts: when $\omega_0 \neq 0$ and
$\varepsilon \neq 0$, the sum of `travellingWave1D` at $k = \sqrt{2}$ with itself does not
solve the 1D hybrid Rayleigh–van der Pol PDE at $\delta = 1 / \omega_0^2$. -/
theorem not_isHybridRvdPPDE1D_add_self {ω₀ ε : ℝ} (hω : ω₀ ≠ 0) (hε : ε ≠ 0) (μ : ℝ) :
    ¬ IsHybridRvdPPDE1D ω₀ ε (1 / ω₀ ^ 2) μ
        (fun x t ↦ travellingWave1D ω₀ (Real.sqrt 2) x t +
          travellingWave1D ω₀ (Real.sqrt 2) x t) := by
  have hfun : (fun x t ↦ travellingWave1D ω₀ (Real.sqrt 2) x t +
        travellingWave1D ω₀ (Real.sqrt 2) x t) =
      scaledTravellingWave1D 2 ω₀ (Real.sqrt 2) := by
    ext x t
    rw [travellingWave1D_def, scaledTravellingWave1D_def, two_mul]
  rw [hfun, ← isAmplitudeRvdPPDE1D_one_iff, isAmplitudeRvdPPDE1D_scaled_iff_aux hω]
  rintro ⟨h1, _⟩
  have hε0 : ε * (-6) = 0 := by linear_combination h1
  exact hε ((mul_eq_zero.1 hε0).resolve_right (by norm_num))

/-- Failure of linear superposition for counter-propagating harmonic fronts: although both
$\sin(\omega_0 t + \sqrt{2}\,x)$ and $\sin(\omega_0 t - \sqrt{2}\,x)$ solve the 1D hybrid
Rayleigh–van der Pol PDE at $\delta = 1 / \omega_0^2$, their sum fails to solve the PDE whenever
$\omega_0 \neq 0$ and $\varepsilon \neq 0$. -/
theorem not_isHybridRvdPPDE1D_counterpropagating_sum {ω₀ ε : ℝ} (hω : ω₀ ≠ 0) (hε : ε ≠ 0)
    (μ : ℝ) :
    ¬ IsHybridRvdPPDE1D ω₀ ε (1 / ω₀ ^ 2) μ
        (fun x t ↦ travellingWave1D ω₀ (Real.sqrt 2) x t +
          travellingWave1D ω₀ (-Real.sqrt 2) x t) := by
  rw [isHybridRvdPPDE1D_iff]
  rintro ⟨u_t, u_tt, u_x, u_xx, hut, hutt, hux, huxx, hpde⟩
  have hw_x0 : ∀ t, travellingWave1D ω₀ (Real.sqrt 2) 0 t +
      travellingWave1D ω₀ (-Real.sqrt 2) 0 t = 2 * Real.sin (ω₀ * t) := by
    intro t
    simp only [travellingWave1D_def, mul_zero, add_zero]
    ring
  have hut_0 : ∀ t, u_t 0 t = 2 * ω₀ * Real.cos (ω₀ * t) := by
    intro t
    have hfun : (fun s ↦ travellingWave1D ω₀ (Real.sqrt 2) 0 s +
        travellingWave1D ω₀ (-Real.sqrt 2) 0 s) = fun s ↦ 2 * Real.sin (ω₀ * s) := funext hw_x0
    have hd : HasDerivAt (fun s ↦ 2 * Real.sin (ω₀ * s)) (2 * ω₀ * Real.cos (ω₀ * t)) t :=
      ((((hasDerivAt_id' t).const_mul ω₀).sin).const_mul 2).congr_deriv (by ring)
    exact (hfun ▸ hut 0 t).unique hd
  have hutt_00 : u_tt 0 0 = 0 := by
    have hfun : u_t 0 = fun s ↦ 2 * ω₀ * Real.cos (ω₀ * s) := funext hut_0
    have hd : HasDerivAt (fun s ↦ 2 * ω₀ * Real.cos (ω₀ * s)) 0 0 := by
      have hc := (((hasDerivAt_id' (0 : ℝ)).const_mul ω₀).cos).const_mul (2 * ω₀)
      exact hc.congr_deriv (by simp)
    exact (hfun ▸ hutt 0 0).unique hd
  have hw_t0 : ∀ y, travellingWave1D ω₀ (Real.sqrt 2) y 0 +
      travellingWave1D ω₀ (-Real.sqrt 2) y 0 = 0 := by
    intro y
    simp [travellingWave1D_def, neg_mul]
  have hux_t0 : ∀ y, u_x y 0 = 0 := by
    intro y
    have hfun : (fun z ↦ travellingWave1D ω₀ (Real.sqrt 2) z 0 +
        travellingWave1D ω₀ (-Real.sqrt 2) z 0) = fun _ ↦ 0 := funext hw_t0
    exact (hfun ▸ hux y 0).unique (hasDerivAt_const y (0 : ℝ))
  have huxx_00 : u_xx 0 0 = 0 := by
    have hfun : (fun y ↦ u_x y 0) = fun _ ↦ 0 := funext hux_t0
    exact (hfun ▸ huxx 0 0).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hp0 := hpde 0 0
  rw [hw_x0 0, mul_zero, Real.sin_zero, mul_zero, hut_0 0, mul_zero, Real.cos_zero, mul_one,
    hutt_00, huxx_00, hybridRvdPRHS_def] at hp0
  have hω2 : ω₀ ^ 2 ≠ 0 := pow_ne_zero 2 hω
  have hcalc : -ω₀ ^ 2 * 0 + ε * (1 - 0 ^ 2 - 1 / ω₀ ^ 2 * (2 * ω₀) ^ 2) * (2 * ω₀) +
      2 * μ * 0 + μ * 0 = -6 * ε * ω₀ := by
    field_simp [hω2]
    ring
  rw [hcalc] at hp0
  have hmul : (-6 * ε) * ω₀ = 0 := by linarith
  have h6ε : -6 * ε = 0 := (mul_eq_zero.1 hmul).resolve_right hω
  exact hε ((mul_eq_zero.1 h6ε).resolve_left (by norm_num))

/-- Linear superposition at zero damping ($\varepsilon = 0$): when $\varepsilon = 0$, the 1D hybrid
Rayleigh–van der Pol PDE reduces to the linear wave equation
$u_{tt} = -\omega_0^2 u + 2\mu u + \mu u_{xx}$, so the pointwise sum of any two solutions is again
a solution, demonstrating sharpness of the $\varepsilon \neq 0$ hypothesis in
`not_isHybridRvdPPDE1D_add_self` and `not_isHybridRvdPPDE1D_counterpropagating_sum`. -/
theorem isHybridRvdPPDE1D_add_of_zero_damping {ω₀ δ μ : ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : IsHybridRvdPPDE1D ω₀ 0 δ μ u) (hv : IsHybridRvdPPDE1D ω₀ 0 δ μ v) :
    IsHybridRvdPPDE1D ω₀ 0 δ μ (fun x t ↦ u x t + v x t) := by
  rw [isHybridRvdPPDE1D_iff] at hu hv ⊢
  rcases hu with ⟨u_t, u_tt, u_x, u_xx, hut, hutt, hux, huxx, hpde_u⟩
  rcases hv with ⟨v_t, v_tt, v_x, v_xx, hvt, hvtt, hvx, hvxx, hpde_v⟩
  refine ⟨fun x t ↦ u_t x t + v_t x t,
    fun x t ↦ u_tt x t + v_tt x t,
    fun x t ↦ u_x x t + v_x x t,
    fun x t ↦ u_xx x t + v_xx x t,
    fun x t ↦ (hut x t).add (hvt x t),
    fun x t ↦ (hutt x t).add (hvtt x t),
    fun x t ↦ (hux x t).add (hvx x t),
    fun x t ↦ (huxx x t).add (hvxx x t),
    fun x t ↦ ?_⟩
  have hpu := hpde_u x t
  have hpv := hpde_v x t
  simp only [hybridRvdPRHS_zero_damping] at hpu hpv ⊢
  linarith

/-- Scalar homogeneity at zero damping ($\varepsilon = 0$): when $\varepsilon = 0$, every constant
scalar multiple $c \cdot u$ of a solution to the 1D hybrid Rayleigh–van der Pol PDE is again a
solution. -/
theorem isHybridRvdPPDE1D_smul_of_zero_damping {ω₀ δ μ : ℝ} (c : ℝ) {u : ℝ → ℝ → ℝ}
    (hu : IsHybridRvdPPDE1D ω₀ 0 δ μ u) :
    IsHybridRvdPPDE1D ω₀ 0 δ μ (fun x t ↦ c * u x t) := by
  rw [isHybridRvdPPDE1D_iff] at hu ⊢
  rcases hu with ⟨u_t, u_tt, u_x, u_xx, hut, hutt, hux, huxx, hpde⟩
  refine ⟨fun x t ↦ c * u_t x t,
    fun x t ↦ c * u_tt x t,
    fun x t ↦ c * u_x x t,
    fun x t ↦ c * u_xx x t,
    fun x t ↦ (hut x t).const_mul c,
    fun x t ↦ (hutt x t).const_mul c,
    fun x t ↦ (hux x t).const_mul c,
    fun x t ↦ (huxx x t).const_mul c,
    fun x t ↦ ?_⟩
  have hp := hpde x t
  simp only [hybridRvdPRHS_zero_damping] at hp ⊢
  linear_combination c * hp

/-- When $\omega_0 \neq 0$ and $\varepsilon = 0$, the counter-propagating sum
$\sin(\omega_0 t + \sqrt{2}\,x) + \sin(\omega_0 t - \sqrt{2}\,x)$ solves `IsHybridRvdPPDE1D` at
$\delta = 1 / \omega_0^2$, witnessing the sharpness of $\varepsilon \neq 0$ in
`not_isHybridRvdPPDE1D_counterpropagating_sum`. -/
theorem isHybridRvdPPDE1D_counterpropagating_sum_zero_damping {ω₀ : ℝ} (hω : ω₀ ≠ 0) (μ : ℝ) :
    IsHybridRvdPPDE1D ω₀ 0 (1 / ω₀ ^ 2) μ
      (fun x t ↦ travellingWave1D ω₀ (Real.sqrt 2) x t +
        travellingWave1D ω₀ (-Real.sqrt 2) x t) :=
  isHybridRvdPPDE1D_add_of_zero_damping
    (isHybridRvdPPDE1D_travellingWave1D_sqrt_two hω 0 μ)
    (isHybridRvdPPDE1D_travellingWave1D_neg_sqrt_two hω 0 μ)

/-- Joint non-vacuity witness on the numerical-simulation parameter tuple
$(\omega_0, \varepsilon, \delta, \mu) = (2, 1, 1/4, \sqrt{2})$ simultaneously inhabiting the 1D
co- and counter-propagating harmonic front solutions with positive undistorted phase velocity,
failure of linear superposition, the 3D isotropic diagonal plane-wave solution paired with failure
of the coordinate-axis $\sqrt{2}$ plane wave, and the spatially homogeneous oscillation with
frequency $\sqrt{\omega_0^2 - 2\mu}$. -/
theorem exists_intended_domain_travelling_front :
    ∃ (ω₀ ε δ μ : ℝ),
      0 < ω₀ ∧ 0 < ε ∧ 0 < μ ∧ δ = 1 / ω₀ ^ 2 ∧ 2 * μ < ω₀ ^ 2 ∧
      0 < phaseVelocity ω₀ (Real.sqrt 2) ∧
      travellingWave1D ω₀ (Real.sqrt 2) 0 (Real.pi / (2 * ω₀)) ≠
        travellingWave1D ω₀ (Real.sqrt 2) 0 0 ∧
      IsHybridRvdPPDE1D ω₀ ε δ μ (travellingWave1D ω₀ (Real.sqrt 2)) ∧
      IsHybridRvdPPDE1D ω₀ ε δ μ (travellingWave1D ω₀ (-Real.sqrt 2)) ∧
      ¬ IsHybridRvdPPDE1D ω₀ ε δ μ
          (fun x t ↦ travellingWave1D ω₀ (Real.sqrt 2) x t +
            travellingWave1D ω₀ (-Real.sqrt 2) x t) ∧
      IsHybridRvdPPDE3D ω₀ ε δ μ (planeWave3D ω₀ (diagonalWavevec3D (Real.sqrt 2))) ∧
      ¬ IsHybridRvdPPDE3D ω₀ ε δ μ (planeWave3D ω₀ (xAxisWavevec3D (Real.sqrt 2))) ∧
      IsHomogeneousRvdPSol ω₀ ε (1 / (Real.sqrt (ω₀ ^ 2 - 2 * μ)) ^ 2) μ
        (fun t ↦ Real.sin (Real.sqrt (ω₀ ^ 2 - 2 * μ) * t)) := by
  refine ⟨2, 1, 1 / 4, Real.sqrt 2, two_pos, one_pos, Real.sqrt_pos.2 two_pos, by norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hlt : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' two_pos]
      norm_num
    linarith
  · rw [phaseVelocity_def]
    positivity
  · have hphase : (2 : ℝ) * (Real.pi / (2 * 2)) + Real.sqrt 2 * 0 = Real.pi / 2 := by ring
    rw [travellingWave1D_zero_zero, travellingWave1D_def, hphase, Real.sin_pi_div_two]
    exact one_ne_zero
  · simpa [show (1 : ℝ) / 4 = 1 / 2 ^ 2 by norm_num] using
      isHybridRvdPPDE1D_travellingWave1D_sqrt_two (two_ne_zero) 1 (Real.sqrt 2)
  · simpa [show (1 : ℝ) / 4 = 1 / 2 ^ 2 by norm_num] using
      isHybridRvdPPDE1D_travellingWave1D_neg_sqrt_two (two_ne_zero) 1 (Real.sqrt 2)
  · simpa [show (1 : ℝ) / 4 = 1 / 2 ^ 2 by norm_num] using
      not_isHybridRvdPPDE1D_counterpropagating_sum (two_ne_zero) one_ne_zero (Real.sqrt 2)
  · rw [show (1 : ℝ) / 4 = 1 / 2 ^ 2 by norm_num,
      isHybridRvdPPDE3D_planeWave3D_diagonal_iff two_ne_zero]
    exact Or.inr (Or.inl rfl)
  · simpa [show (1 : ℝ) / 4 = 1 / 2 ^ 2 by norm_num] using
      not_isHybridRvdPPDE3D_xAxis_sqrt_two (ε := 1) two_ne_zero (Real.sqrt_pos.2 two_pos).ne'
  · have hlt : 2 * Real.sqrt 2 < (2 : ℝ) ^ 2 := by
      have h2 : Real.sqrt 2 < 2 := by
        rw [Real.sqrt_lt' two_pos]
        norm_num
      linarith
    exact isHomogeneousRvdPSol_sin_sqrt (ε := 1) hlt

end Papers.arxiv_2208_09119
