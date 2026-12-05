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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Travelling Waves, 3D Plane Waves, and Spatially Homogeneous Oscillations

This module formalizes the exact harmonic wave reductions in Section 2 (lines 189–261) of Carles
Tardío Pi, Jorge A. Castillo Medina, and Pablo Padilla Longoria, *Synchronization Fronts in a
Spatially Extended System of Hybrid Rayleigh-van der Pol Oscillators* (`arXiv:2208.09119v1`):

1. **1D harmonic travelling waves** (`\label{substitute}`, lines 189–216):
   exact partial derivatives of $u(x, t) = \sin(\omega_0 t + k x)$, vanishing of the hybrid
   damping term at $\delta = 1 / \omega_0^2$, the PDE residual $\mu (2 - k^2) \sin(\omega_0 t + k
   x)$,
   and the exact dispersion characterization $\mu = 0 \lor k = \pm\sqrt{2}$ independent of
   $\varepsilon$.
2. **3D Euclidean plane waves and isotropic vs. uniaxial wavevectors** (`\label{laplace}`,
   lines 241–247): spatial smoothness and Laplacian $-\|k\|^2 u$ of
   $u(x, t) = \sin(\omega_0 t + \langle k, x \rangle)$ on `EuclideanSpace ℝ (Fin 3)`, the 3D
   dispersion condition $\mu = 0 \lor \|k\|^2 = 6$, recovery of $\kappa = \pm\sqrt{2}$ for the
   isotropic diagonal wavevector $k = (\kappa, \kappa, \kappa)$, and refutation of the uniaxial
   1D-embedded wavevector $k = (\sqrt{2}, 0, 0)$ for $\mu \neq 0$.
3. **Spatially homogeneous harmonic reduction** (lines 248–261): exact dispersion relation
   $\Omega^2 = \omega_0^2 - 2\mu$ for $u(t) = \sin(\Omega t)$ at $\delta = 1 / \Omega^2$, and
   refutation of the unsquared expression $\Omega = \sqrt{\omega_0 - 2\mu}$ printed in line 260
   when $\omega_0 \neq 1$.
-/

public section

open InnerProductSpace Laplacian

namespace Papers.arxiv_2208_09119

/-! ### 1. 1D harmonic travelling waves -/

/-- Harmonic travelling wave $u(x, t) = \sin(\omega_0 t + k x)$ with angular frequency $\omega_0$
and wavenumber $k$. -/
noncomputable def travellingWave1D (ω₀ k x t : ℝ) : ℝ :=
  Real.sin (ω₀ * t + k * x)

/-- Definitional unfolding of `travellingWave1D`. -/
theorem travellingWave1D_def (ω₀ k x t : ℝ) :
    travellingWave1D ω₀ k x t = Real.sin (ω₀ * t + k * x) := by
  rfl

/-- At $(x, t) = (0, 0)$, the harmonic travelling wave vanishes. -/
@[simp, grind =]
theorem travellingWave1D_zero_zero (ω₀ k : ℝ) :
    travellingWave1D ω₀ k 0 0 = 0 := by
  simp [travellingWave1D_def]

/-- First time derivative $\partial_t u(x, t) = \omega_0 \cos(\omega_0 t + k x)$ of the 1D
harmonic travelling wave (`\label{substitute}`, line 195). -/
theorem hasDerivAt_travellingWave1D_time (ω₀ k x t : ℝ) :
    HasDerivAt (travellingWave1D ω₀ k x) (ω₀ * Real.cos (ω₀ * t + k * x)) t := by
  have hphase : HasDerivAt (fun s ↦ ω₀ * s + k * x) ω₀ t := by
    simpa using ((hasDerivAt_id' t).const_mul ω₀).add_const (k * x)
  have hsin := hphase.sin
  have hfun : (fun s ↦ Real.sin (ω₀ * s + k * x)) = travellingWave1D ω₀ k x := by
    funext s
    rfl
  rw [hfun] at hsin
  convert hsin using 1
  ring

/-- Second time derivative $\partial_{tt} u(x, t) = -\omega_0^2 \sin(\omega_0 t + k x)$ of the 1D
harmonic travelling wave (`\label{substitute}`, line 195). -/
theorem hasDerivAt_travellingWave1D_time_second (ω₀ k x t : ℝ) :
    HasDerivAt (fun s ↦ ω₀ * Real.cos (ω₀ * s + k * x))
      (-ω₀ ^ 2 * Real.sin (ω₀ * t + k * x)) t := by
  have hphase : HasDerivAt (fun s ↦ ω₀ * s + k * x) ω₀ t := by
    simpa using ((hasDerivAt_id' t).const_mul ω₀).add_const (k * x)
  have hcos := hphase.cos.const_mul ω₀
  convert hcos using 1
  ring

/-- First spatial derivative $\partial_x u(x, t) = k \cos(\omega_0 t + k x)$ of the 1D harmonic
travelling wave (correcting the symbol typo $u_x = a\cos\xi$ in line 201 of
`arXiv:2208.09119v1`). -/
theorem hasDerivAt_travellingWave1D_space (ω₀ k x t : ℝ) :
    HasDerivAt (fun y ↦ travellingWave1D ω₀ k y t) (k * Real.cos (ω₀ * t + k * x)) x := by
  have hphase : HasDerivAt (fun y ↦ ω₀ * t + k * y) k x := by
    simpa using (((hasDerivAt_id' x).const_mul k).const_add (ω₀ * t))
  have hsin := hphase.sin
  have hfun : (fun y ↦ Real.sin (ω₀ * t + k * y)) = fun y ↦ travellingWave1D ω₀ k y t := by
    funext y
    rfl
  rw [hfun] at hsin
  convert hsin using 1
  ring

/-- Second spatial derivative $\partial_{xx} u(x, t) = -k^2 \sin(\omega_0 t + k x)$ of the 1D
harmonic travelling wave (`\label{substitute}`, line 201). -/
theorem hasDerivAt_travellingWave1D_space_second (ω₀ k x t : ℝ) :
    HasDerivAt (fun y ↦ k * Real.cos (ω₀ * t + k * y))
      (-k ^ 2 * Real.sin (ω₀ * t + k * x)) x := by
  have hphase : HasDerivAt (fun y ↦ ω₀ * t + k * y) k x := by
    simpa using (((hasDerivAt_id' x).const_mul k).const_add (ω₀ * t))
  have hcos := hphase.cos.const_mul k
  convert hcos using 1
  ring

/-- At $\delta = 1 / \omega_0^2$ ($\omega_0 \neq 0$), evaluating `hybridRvdPRHS` on the harmonic
quadrature pair $(\sin\xi, \omega_0\cos\xi)$ annihilates the nonlinear damping term via
$\sin^2\xi + \cos^2\xi =
  1$, leaving $-\omega_0^2 \sin\xi$ for every $\varepsilon \in \mathbb{R}$. -/
theorem hybridRvdPRHS_sin_cos {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (ε ξ : ℝ) :
    hybridRvdPRHS ω₀ ε (1 / ω₀ ^ 2) (Real.sin ξ) (ω₀ * Real.cos ξ) =
      -ω₀ ^ 2 * Real.sin ξ := by
  simp only [hybridRvdPRHS_def]
  have hcancel : (1 / ω₀ ^ 2) * (ω₀ * Real.cos ξ) ^ 2 = Real.cos ξ ^ 2 := by
    field_simp
  rw [hcancel]
  have hpyth : 1 - Real.sin ξ ^ 2 - Real.cos ξ ^ 2 = 0 := by
    linarith [Real.sin_sq_add_cos_sq ξ]
  rw [hpyth]
  ring

/-- Exact residual of the 1D hybrid Rayleigh–van der Pol PDE
at $\delta = 1 / \omega_0^2$ ($\omega_0 \neq 0$) evaluated on $u(x, t) = \sin(\omega_0 t + k x)$:
$(\mathrm{RHS} - u_{tt})(x, t) = \mu (2 - k^2) \sin(\omega_0 t + k x)$. -/
theorem travellingWave1D_pde_residual {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (ε μ k x t : ℝ) :
    hybridRvdPRHS ω₀ ε (1 / ω₀ ^ 2) (travellingWave1D ω₀ k x t)
        (ω₀ * Real.cos (ω₀ * t + k * x)) +
      2 * μ * travellingWave1D ω₀ k x t +
      μ * (-k ^ 2 * Real.sin (ω₀ * t + k * x)) -
      (-ω₀ ^ 2 * Real.sin (ω₀ * t + k * x)) =
      μ * (2 - k ^ 2) * Real.sin (ω₀ * t + k * x) := by
  rw [travellingWave1D_def, hybridRvdPRHS_sin_cos hω₀]
  ring

/-- Exact characterization of harmonic travelling-wave solutions $u(x, t) = \sin(\omega_0 t + k x)$
to the 1D hybrid Rayleigh–van der Pol PDE at $\delta = 1 / \omega_0^2$ ($\omega_0 \neq 0$):
$u$ is a global solution if and only if $\mu = 0$ or $k = \pm\sqrt{2}$, independently of
$\varepsilon$. -/
theorem isHybridRvdPPDE1D_travellingWave1D_iff {ω₀ ε μ k : ℝ} (hω₀ : ω₀ ≠ 0) :
    IsHybridRvdPPDE1D ω₀ ε (1 / ω₀ ^ 2) μ (travellingWave1D ω₀ k) ↔
      μ = 0 ∨ k = Real.sqrt 2 ∨ k = -Real.sqrt 2 := by
  rw [isHybridRvdPPDE1D_iff]
  constructor
  · rintro ⟨u_t, u_tt, u_x, u_xx, ht, htt, hx, hxx, hpde⟩
    have hut_eq : ∀ x t, u_t x t = ω₀ * Real.cos (ω₀ * t + k * x) := fun x t ↦
      (ht x t).unique (hasDerivAt_travellingWave1D_time ω₀ k x t)
    have hutt_eq : ∀ x t, u_tt x t = -ω₀ ^ 2 * Real.sin (ω₀ * t + k * x) := by
      intro x t
      have htt' : HasDerivAt (fun s ↦ ω₀ * Real.cos (ω₀ * s + k * x)) (u_tt x t) t := by
        have hfun : (fun s ↦ ω₀ * Real.cos (ω₀ * s + k * x)) = u_t x := by
          funext s
          exact (hut_eq x s).symm
        rw [hfun]
        exact htt x t
      exact htt'.unique (hasDerivAt_travellingWave1D_time_second ω₀ k x t)
    have hux_eq : ∀ x t, u_x x t = k * Real.cos (ω₀ * t + k * x) := fun x t ↦
      (hx x t).unique (hasDerivAt_travellingWave1D_space ω₀ k x t)
    have huxx_eq : ∀ x t, u_xx x t = -k ^ 2 * Real.sin (ω₀ * t + k * x) := by
      intro x t
      have hxx' : HasDerivAt (fun y ↦ k * Real.cos (ω₀ * t + k * y)) (u_xx x t) x := by
        have hfun : (fun y ↦ k * Real.cos (ω₀ * t + k * y)) = fun y ↦ u_x y t := by
          funext y
          exact (hux_eq y t).symm
        rw [hfun]
        exact hxx x t
      exact hxx'.unique (hasDerivAt_travellingWave1D_space_second ω₀ k x t)
    have hres_zero : ∀ x t, μ * (2 - k ^ 2) * Real.sin (ω₀ * t + k * x) = 0 := by
      intro x t
      have h1 := hpde x t
      rw [hutt_eq x t, hut_eq x t, huxx_eq x t] at h1
      have h2 := travellingWave1D_pde_residual hω₀ ε μ k x t
      linarith
    have hpeak := hres_zero 0 (Real.pi / (2 * ω₀))
    have harg : ω₀ * (Real.pi / (2 * ω₀)) + k * 0 = Real.pi / 2 := by
      simp only [mul_zero, add_zero]
      field_simp
    rw [harg, Real.sin_pi_div_two, mul_one] at hpeak
    rcases mul_eq_zero.mp hpeak with hμ | hk2
    · exact Or.inl hμ
    · right
      have hsq : k ^ 2 = (Real.sqrt 2) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        linarith
      have hfac : (k - Real.sqrt 2) * (k + Real.sqrt 2) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hsub | hadd
      · exact Or.inl (sub_eq_zero.mp hsub)
      · exact Or.inr (eq_neg_of_add_eq_zero_left hadd)
  · intro hcond
    refine ⟨fun x t ↦ ω₀ * Real.cos (ω₀ * t + k * x),
      fun x t ↦ -ω₀ ^ 2 * Real.sin (ω₀ * t + k * x),
      fun x t ↦ k * Real.cos (ω₀ * t + k * x),
      fun x t ↦ -k ^ 2 * Real.sin (ω₀ * t + k * x),
      fun x t ↦ hasDerivAt_travellingWave1D_time ω₀ k x t,
      fun x t ↦ hasDerivAt_travellingWave1D_time_second ω₀ k x t,
      fun x t ↦ hasDerivAt_travellingWave1D_space ω₀ k x t,
      fun x t ↦ hasDerivAt_travellingWave1D_space_second ω₀ k x t, ?_⟩
    intro x t
    have hvanish : μ * (2 - k ^ 2) = 0 := by
      rcases hcond with rfl | rfl | rfl
      · ring
      · rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      · rw [neg_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        ring
    have h2 := travellingWave1D_pde_residual hω₀ ε μ k x t
    rw [hvanish, zero_mul] at h2
    linarith

/-- Forward-propagating travelling wave $u(x, t) = \sin(\omega_0 t + \sqrt{2}\,x)$ solves the 1D
hybrid Rayleigh–van der Pol PDE at $\delta = 1 / \omega_0^2$ for all $\varepsilon, \mu \in
\mathbb{R}$
(`\label{solucion}`, line 212). -/
theorem isHybridRvdPPDE1D_travellingWave1D_sqrt_two {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (ε μ : ℝ) :
    IsHybridRvdPPDE1D ω₀ ε (1 / ω₀ ^ 2) μ (travellingWave1D ω₀ (Real.sqrt 2)) :=
  (isHybridRvdPPDE1D_travellingWave1D_iff hω₀).mpr (Or.inr (Or.inl rfl))

/-- Backward-propagating travelling wave $u(x, t) = \sin(\omega_0 t - \sqrt{2}\,x)$ solves the 1D
hybrid Rayleigh–van der Pol PDE at $\delta = 1 / \omega_0^2$ for all
$\varepsilon, \mu \in \mathbb{R}$. -/
theorem isHybridRvdPPDE1D_travellingWave1D_neg_sqrt_two {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (ε μ : ℝ) :
    IsHybridRvdPPDE1D ω₀ ε (1 / ω₀ ^ 2) μ (travellingWave1D ω₀ (-Real.sqrt 2)) :=
  (isHybridRvdPPDE1D_travellingWave1D_iff hω₀).mpr (Or.inr (Or.inr rfl))

/-! ### 2. 3D Euclidean plane waves and isotropic vs. uniaxial wavevectors -/

/-- Three-dimensional Euclidean plane wave $u(x, t) = \sin(\omega_0 t + \langle k, x \rangle)$ with
angular frequency $\omega_0 \in \mathbb{R}$ and wavevector $k \in \mathbb{R}^3$. -/
noncomputable def planeWave3D (ω₀ : ℝ) (k x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  Real.sin (ω₀ * t + inner ℝ k x)

/-- Definitional unfolding of `planeWave3D`. -/
theorem planeWave3D_def (ω₀ : ℝ) (k x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    planeWave3D ω₀ k x t = Real.sin (ω₀ * t + inner ℝ k x) := by
  rfl

/-- At $(x, t) = (0, 0)$, the 3D Euclidean plane wave vanishes. -/
@[simp, grind =]
theorem planeWave3D_zero_zero (ω₀ : ℝ) (k : EuclideanSpace ℝ (Fin 3)) :
    planeWave3D ω₀ k 0 0 = 0 := by
  simp [planeWave3D_def]

private noncomputable def innerCLM (k : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))) k

private theorem innerCLM_apply (k x : EuclideanSpace ℝ (Fin 3)) :
    innerCLM k x = inner ℝ k x :=
  InnerProductSpace.toDual_apply_apply

/-- For fixed $\omega_0$, $k$, and $t$, the spatial profile
$x \mapsto \mathrm{planeWave3D}\,\omega_0\,k\,x\,t$ is smooth of arbitrary order
$n \in \mathbb{N}_\infty^\omega$. -/
theorem contDiff_planeWave3D_space {n : WithTop ℕ∞} (ω₀ : ℝ)
    (k : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    ContDiff ℝ n (fun x ↦ planeWave3D ω₀ k x t) := by
  have hlin : ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin 3) ↦ innerCLM k x) :=
    (innerCLM k).contDiff
  have hphase : ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin 3) ↦ ω₀ * t + inner ℝ k x) := by
    simpa only [innerCLM_apply] using contDiff_const.add hlin
  exact Real.contDiff_sin.comp hphase

private theorem hasFDerivAt_planeWave3D_space
    (ω₀ : ℝ) (k x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasFDerivAt (fun y ↦ planeWave3D ω₀ k y t)
      (Real.cos (ω₀ * t + inner ℝ k x) • innerCLM k) x := by
  have hphase : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ω₀ * t + inner ℝ k y)
      (innerCLM k) x := by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ innerCLM k y) (innerCLM k) x :=
      (innerCLM k).hasFDerivAt
    simpa only [innerCLM_apply] using h1.const_add (ω₀ * t)
  have hsin := hphase.sin
  have hfun : (fun y ↦ Real.sin (ω₀ * t + inner ℝ k y)) = fun y ↦ planeWave3D ω₀ k y t := by
    funext y
    rfl
  rw [hfun] at hsin
  exact hsin

private theorem hasFDerivAt_fderiv_planeWave3D_space
    (ω₀ : ℝ) (k x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasFDerivAt (fderiv ℝ (fun y ↦ planeWave3D ω₀ k y t))
      (((-Real.sin (ω₀ * t + inner ℝ k x)) • innerCLM k).smulRight (innerCLM k)) x := by
  have hfderiv_eq : fderiv ℝ (fun y ↦ planeWave3D ω₀ k y t) =
      fun y ↦ Real.cos (ω₀ * t + inner ℝ k y) • innerCLM k := by
    funext y
    exact (hasFDerivAt_planeWave3D_space ω₀ k y t).fderiv
  rw [hfderiv_eq]
  have hphase : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ω₀ * t + inner ℝ k y)
      (innerCLM k) x := by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ innerCLM k y) (innerCLM k) x :=
      (innerCLM k).hasFDerivAt
    simpa only [innerCLM_apply] using h1.const_add (ω₀ * t)
  exact hphase.cos.smul_const (innerCLM k)

/-- Spatial Laplacian of the 3D plane wave:
$\Delta_x \sin(\omega_0 t + \langle k, x \rangle) =
  -\|k\|^2 \sin(\omega_0 t + \langle k, x \rangle)$. -/
theorem laplacian_planeWave3D (ω₀ : ℝ) (k x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    Laplacian.laplacian (fun y ↦ planeWave3D ω₀ k y t) x =
      -‖k‖ ^ 2 * planeWave3D ω₀ k x t := by
  rw [TauCeti.laplacian_eq_traceL, TauCeti.traceL_apply,
    (hasFDerivAt_fderiv_planeWave3D_space ω₀ k x t).fderiv]
  set b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 3))
  have hterm : ∀ i,
      (((-Real.sin (ω₀ * t + inner ℝ k x)) • innerCLM k).smulRight (innerCLM k)) (b i) (b i) =
        -Real.sin (ω₀ * t + inner ℝ k x) * ‖inner ℝ (b i) k‖ ^ 2 := by
    intro i
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
      innerCLM_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    rw [real_inner_comm k (b i)]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [b.sum_sq_norm_inner_right k, planeWave3D_def]
  ring

/-- Exact characterization of 3D plane-wave solutions
$u(x, t) = \sin(\omega_0 t + \langle k, x \rangle)$ to the 3D continuum hybrid Rayleigh–van der Pol
PDE (`\label{laplace}`, line 242) at $\delta = 1 / \omega_0^2$ ($\omega_0 \neq 0$): $u$ is a global
solution if and only if $\mu = 0$ or $\|k\|^2 = 6$. -/
theorem isHybridRvdPPDE3D_planeWave3D_iff {ω₀ ε μ : ℝ} (hω₀ : ω₀ ≠ 0)
    (k : EuclideanSpace ℝ (Fin 3)) :
    IsHybridRvdPPDE3D ω₀ ε (1 / ω₀ ^ 2) μ (planeWave3D ω₀ k) ↔
      μ = 0 ∨ ‖k‖ ^ 2 = 6 := by
  rw [isHybridRvdPPDE3D_iff]
  have ht_deriv : ∀ x t,
      HasDerivAt (planeWave3D ω₀ k x) (ω₀ * Real.cos (ω₀ * t + inner ℝ k x)) t := by
    intro x t
    have h1 := hasDerivAt_travellingWave1D_time ω₀ 1 (inner ℝ k x) t
    have hfun : travellingWave1D ω₀ 1 (inner ℝ k x) = planeWave3D ω₀ k x := by
      funext s
      simp [travellingWave1D_def, planeWave3D_def]
    rw [hfun, one_mul] at h1
    exact h1
  have htt_deriv : ∀ x t,
      HasDerivAt (fun s ↦ ω₀ * Real.cos (ω₀ * s + inner ℝ k x))
        (-ω₀ ^ 2 * Real.sin (ω₀ * t + inner ℝ k x)) t := by
    intro x t
    simpa using hasDerivAt_travellingWave1D_time_second ω₀ 1 (inner ℝ k x) t
  constructor
  · rintro ⟨_, u_t, u_tt, ht, htt, hpde⟩
    have hut_eq : ∀ x t, u_t x t = ω₀ * Real.cos (ω₀ * t + inner ℝ k x) := fun x t ↦
      (ht x t).unique (ht_deriv x t)
    have hutt_eq : ∀ x t, u_tt x t = -ω₀ ^ 2 * Real.sin (ω₀ * t + inner ℝ k x) := by
      intro x t
      have htt' : HasDerivAt (fun s ↦ ω₀ * Real.cos (ω₀ * s + inner ℝ k x)) (u_tt x t) t := by
        have hfun : (fun s ↦ ω₀ * Real.cos (ω₀ * s + inner ℝ k x)) = u_t x := by
          funext s
          exact (hut_eq x s).symm
        rw [hfun]
        exact htt x t
      exact htt'.unique (htt_deriv x t)
    have hres_zero : ∀ x t, μ * (6 - ‖k‖ ^ 2) * Real.sin (ω₀ * t + inner ℝ k x) = 0 := by
      intro x t
      have h1 := hpde x t
      rw [hutt_eq x t, hut_eq x t, laplacian_planeWave3D, planeWave3D_def,
        hybridRvdPRHS_sin_cos hω₀] at h1
      linarith
    have hpeak := hres_zero 0 (Real.pi / (2 * ω₀))
    have harg : ω₀ * (Real.pi / (2 * ω₀)) + inner ℝ k 0 = Real.pi / 2 := by
      simp only [inner_zero_right, add_zero]
      field_simp
    rw [harg, Real.sin_pi_div_two, mul_one] at hpeak
    rcases mul_eq_zero.mp hpeak with hμ | hk6
    · exact Or.inl hμ
    · exact Or.inr (by linarith)
  · intro hcond
    refine ⟨fun t ↦ contDiff_planeWave3D_space ω₀ k t,
      fun x t ↦ ω₀ * Real.cos (ω₀ * t + inner ℝ k x),
      fun x t ↦ -ω₀ ^ 2 * Real.sin (ω₀ * t + inner ℝ k x),
      ht_deriv, htt_deriv, ?_⟩
    intro x t
    rw [laplacian_planeWave3D, planeWave3D_def, hybridRvdPRHS_sin_cos hω₀]
    have hvanish : μ * (6 - ‖k‖ ^ 2) = 0 := by
      rcases hcond with rfl | hk6
      · ring
      · rw [hk6]
        ring
    have hrel :
        -ω₀ ^ 2 * Real.sin (ω₀ * t + inner ℝ k x) +
          6 * μ * Real.sin (ω₀ * t + inner ℝ k x) +
          μ * (-‖k‖ ^ 2 * Real.sin (ω₀ * t + inner ℝ k x)) =
          -ω₀ ^ 2 * Real.sin (ω₀ * t + inner ℝ k x) +
            μ * (6 - ‖k‖ ^ 2) * Real.sin (ω₀ * t + inner ℝ k x) := by
      ring
    rw [hrel, hvanish]
    ring

/-- Isotropic diagonal wavevector $k = (\kappa, \kappa, \kappa) \in \mathbb{R}^3$. -/
noncomputable def diagonalWavevec3D (κ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun _ : Fin 3 ↦ κ)

/-- Definitional unfolding of `diagonalWavevec3D`. -/
theorem diagonalWavevec3D_def (κ : ℝ) :
    diagonalWavevec3D κ = WithLp.toLp 2 (fun _ : Fin 3 ↦ κ) := by
  rfl

/-- Every coordinate of `diagonalWavevec3D κ` equals $\kappa$. -/
@[simp, grind =]
theorem diagonalWavevec3D_apply (κ : ℝ) (i : Fin 3) :
    diagonalWavevec3D κ i = κ := by
  rfl

/-- Squared Euclidean norm $\|(\kappa, \kappa, \kappa)\|^2 = 3 \kappa^2$. -/
theorem norm_sq_diagonalWavevec3D (κ : ℝ) :
    ‖diagonalWavevec3D κ‖ ^ 2 = 3 * κ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [diagonalWavevec3D_apply, Real.norm_eq_abs, sq_abs]
  ring

/-- Spatial Laplacian of the isotropic diagonal 3D plane wave equals $-3 \kappa^2 u$
(matching $-3 k^2 \sin(\xi)$ in line 246 of `arXiv:2208.09119v1`). -/
theorem laplacian_planeWave3D_diagonal
    (ω₀ κ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    Laplacian.laplacian (fun y ↦ planeWave3D ω₀ (diagonalWavevec3D κ) y t) x =
      -3 * κ ^ 2 * planeWave3D ω₀ (diagonalWavevec3D κ) x t := by
  rw [laplacian_planeWave3D, norm_sq_diagonalWavevec3D]
  ring

/-- For the isotropic diagonal wavevector $k = (\kappa, \kappa, \kappa)$, the 3D plane wave
solves the 3D hybrid Rayleigh–van der Pol PDE at $\delta = 1 / \omega_0^2$ ($\omega_0 \neq 0$)
if and only if $\mu = 0$ or $\kappa = \pm\sqrt{2}$ (recovering $\kappa = \sqrt{6/3} = \sqrt{2}$ in
line 246 of `arXiv:2208.09119v1`). -/
theorem isHybridRvdPPDE3D_planeWave3D_diagonal_iff {ω₀ ε μ κ : ℝ} (hω₀ : ω₀ ≠ 0) :
    IsHybridRvdPPDE3D ω₀ ε (1 / ω₀ ^ 2) μ (planeWave3D ω₀ (diagonalWavevec3D κ)) ↔
      μ = 0 ∨ κ = Real.sqrt 2 ∨ κ = -Real.sqrt 2 := by
  rw [isHybridRvdPPDE3D_planeWave3D_iff hω₀, norm_sq_diagonalWavevec3D]
  constructor
  · rintro (hμ | h3k)
    · exact Or.inl hμ
    · right
      have hsq : κ ^ 2 = (Real.sqrt 2) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        linarith
      have hfac : (κ - Real.sqrt 2) * (κ + Real.sqrt 2) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hsub | hadd
      · exact Or.inl (sub_eq_zero.mp hsub)
      · exact Or.inr (eq_neg_of_add_eq_zero_left hadd)
  · rintro (hμ | rfl | rfl)
    · exact Or.inl hμ
    · right
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    · right
      rw [neg_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring

/-- Uniaxial $x_0$-axis wavevector $k = (\kappa, 0, 0) \in \mathbb{R}^3$. -/
noncomputable def xAxisWavevec3D (κ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (Pi.single (0 : Fin 3) κ)

/-- Definitional unfolding of `xAxisWavevec3D`. -/
theorem xAxisWavevec3D_def (κ : ℝ) :
    xAxisWavevec3D κ = WithLp.toLp 2 (Pi.single (0 : Fin 3) κ) := by
  rfl

/-- Squared Euclidean norm $\|(\kappa, 0, 0)\|^2 = \kappa^2$. -/
theorem norm_sq_xAxisWavevec3D (κ : ℝ) :
    ‖xAxisWavevec3D κ‖ ^ 2 = κ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [xAxisWavevec3D_def]

/-- A 3D plane wave with uniaxial wavevector $k = (\kappa, 0, 0)$ reduces to the 1D travelling
wave $\sin(\omega_0 t + \kappa x_0)$. -/
theorem planeWave3D_xAxisWavevec3D_eq
    (ω₀ κ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    planeWave3D ω₀ (xAxisWavevec3D κ) x t = travellingWave1D ω₀ κ (x 0) t := by
  simp [planeWave3D_def, travellingWave1D_def, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_three, xAxisWavevec3D_def, mul_comm]

/-- For the uniaxial wavevector $k = (\kappa, 0, 0)$, the 3D plane wave solves the 3D hybrid
Rayleigh–van der Pol PDE at $\delta = 1 / \omega_0^2$ ($\omega_0 \neq 0$) if and only if
$\mu = 0$ or $\kappa = \pm\sqrt{6}$. -/
theorem isHybridRvdPPDE3D_planeWave3D_xAxis_iff {ω₀ ε μ κ : ℝ} (hω₀ : ω₀ ≠ 0) :
    IsHybridRvdPPDE3D ω₀ ε (1 / ω₀ ^ 2) μ (planeWave3D ω₀ (xAxisWavevec3D κ)) ↔
      μ = 0 ∨ κ = Real.sqrt 6 ∨ κ = -Real.sqrt 6 := by
  rw [isHybridRvdPPDE3D_planeWave3D_iff hω₀, norm_sq_xAxisWavevec3D]
  constructor
  · rintro (hμ | hk6)
    · exact Or.inl hμ
    · right
      have hsq : κ ^ 2 = (Real.sqrt 6) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
        exact hk6
      have hfac : (κ - Real.sqrt 6) * (κ + Real.sqrt 6) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hsub | hadd
      · exact Or.inl (sub_eq_zero.mp hsub)
      · exact Or.inr (eq_neg_of_add_eq_zero_left hadd)
  · rintro (hμ | rfl | rfl)
    · exact Or.inl hμ
    · exact Or.inr (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6))
    · exact Or.inr (by rw [neg_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)])

/-- For $\omega_0 \neq 0$ and $\mu \neq 0$, the uniaxial wavevector $k = (\sqrt{2}, 0, 0)$ does
**not** solve the 3D hybrid Rayleigh–van der Pol PDE at $\delta = 1 / \omega_0^2$. -/
theorem not_isHybridRvdPPDE3D_xAxis_sqrt_two {ω₀ ε μ : ℝ} (hω₀ : ω₀ ≠ 0) (hμ : μ ≠ 0) :
    ¬ IsHybridRvdPPDE3D ω₀ ε (1 / ω₀ ^ 2) μ
      (planeWave3D ω₀ (xAxisWavevec3D (Real.sqrt 2))) := by
  rw [isHybridRvdPPDE3D_planeWave3D_xAxis_iff hω₀]
  rintro (rfl | hpos | hneg)
  · exact hμ rfl
  · have hsq := congrArg (fun z : ℝ ↦ z ^ 2) hpos
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)] at hsq
    norm_num at hsq
  · have hsq := congrArg (fun z : ℝ ↦ z ^ 2) hneg
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), neg_sq,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)] at hsq
    norm_num at hsq

/-- Explicit positive-parameter counterexample showing that the 1D wavenumber $k = \sqrt{2}$
along a single coordinate axis $(\sqrt{2}, 0, 0)$ fails to solve the 3D PDE,
whereas the isotropic wavevector $(\sqrt{2}, \sqrt{2}, \sqrt{2})$ succeeds. -/
theorem erratum2_counterexample_planeWave3D :
    ∃ (ω₀ ε μ : ℝ), 0 < ω₀ ∧ 0 < ε ∧ 0 < μ ∧
      ¬ IsHybridRvdPPDE3D ω₀ ε (1 / ω₀ ^ 2) μ
        (planeWave3D ω₀ (xAxisWavevec3D (Real.sqrt 2))) :=
  ⟨1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one,
    not_isHybridRvdPPDE3D_xAxis_sqrt_two one_ne_zero one_ne_zero⟩

/-! ### 3. Spatially homogeneous harmonic reduction -/

/-- Exact dispersion characterization for spatially homogeneous harmonic solutions
$u(t) = \sin(\Omega t)$ ($\Omega \neq 0$) of $u_{tt} = -(\omega_0^2 - 2\mu) u +
\varepsilon(1 - u^2 - \delta u_t^2) u_t$ at $\delta = 1 / \Omega^2$: $u$ is a global solution if
and only if $\Omega^2 = \omega_0^2 - 2\mu$, independently of $\varepsilon$. -/
theorem isHomogeneousRvdPSol_sin_iff {ω₀ ε Ω μ : ℝ} (hΩ : Ω ≠ 0) :
    IsHomogeneousRvdPSol ω₀ ε (1 / Ω ^ 2) μ (fun t ↦ Real.sin (Ω * t)) ↔
      Ω ^ 2 = ω₀ ^ 2 - 2 * μ := by
  rw [isHomogeneousRvdPSol_iff]
  have ht_deriv : ∀ t, HasDerivAt (fun s ↦ Real.sin (Ω * s)) (Ω * Real.cos (Ω * t)) t := by
    intro t
    have h1 := hasDerivAt_travellingWave1D_time Ω 0 0 t
    have hfun : travellingWave1D Ω 0 0 = fun s ↦ Real.sin (Ω * s) := by
      funext s
      simp [travellingWave1D_def]
    rw [hfun, zero_mul, add_zero] at h1
    exact h1
  have htt_deriv : ∀ t, HasDerivAt (fun s ↦ Ω * Real.cos (Ω * s))
      (-Ω ^ 2 * Real.sin (Ω * t)) t := by
    intro t
    simpa using hasDerivAt_travellingWave1D_time_second Ω 0 0 t
  constructor
  · rintro ⟨v, hv, hvv⟩
    have hv_eq : ∀ t, v t = Ω * Real.cos (Ω * t) := fun t ↦
      (hv t).unique (ht_deriv t)
    have hvv_eq : ∀ t, HasDerivAt (fun s ↦ Ω * Real.cos (Ω * s))
        (-(ω₀ ^ 2 - 2 * μ) * Real.sin (Ω * t) +
          ε * (1 - Real.sin (Ω * t) ^ 2 - (1 / Ω ^ 2) * (Ω * Real.cos (Ω * t)) ^ 2) *
            (Ω * Real.cos (Ω * t))) t := by
      intro t
      have h1 := hvv t
      have hfun : v = fun s ↦ Ω * Real.cos (Ω * s) := funext hv_eq
      rw [hfun] at h1
      exact h1
    have hres_zero : ∀ t, (ω₀ ^ 2 - 2 * μ - Ω ^ 2) * Real.sin (Ω * t) = 0 := by
      intro t
      have hode := (hvv_eq t).unique (htt_deriv t)
      have hcancel : (1 / Ω ^ 2) * (Ω * Real.cos (Ω * t)) ^ 2 = Real.cos (Ω * t) ^ 2 := by
        field_simp
      rw [hcancel] at hode
      have hpyth : 1 - Real.sin (Ω * t) ^ 2 - Real.cos (Ω * t) ^ 2 = 0 := by
        linarith [Real.sin_sq_add_cos_sq (Ω * t)]
      rw [hpyth] at hode
      linarith
    have hpeak := hres_zero (Real.pi / (2 * Ω))
    have harg : Ω * (Real.pi / (2 * Ω)) = Real.pi / 2 := by
      field_simp
    rw [harg, Real.sin_pi_div_two, mul_one] at hpeak
    linarith
  · intro hdisp
    refine ⟨fun t ↦ Ω * Real.cos (Ω * t), ht_deriv, ?_⟩
    intro t
    have hcancel : (1 / Ω ^ 2) * (Ω * Real.cos (Ω * t)) ^ 2 = Real.cos (Ω * t) ^ 2 := by
      field_simp
    rw [hcancel]
    have hpyth : 1 - Real.sin (Ω * t) ^ 2 - Real.cos (Ω * t) ^ 2 = 0 := by
      linarith [Real.sin_sq_add_cos_sq (Ω * t)]
    rw [hpyth]
    have hrhs : -(ω₀ ^ 2 - 2 * μ) * Real.sin (Ω * t) + ε * 0 * (Ω * Real.cos (Ω * t)) =
        -Ω ^ 2 * Real.sin (Ω * t) := by
      rw [← hdisp]
      ring
    rw [hrhs]
    exact htt_deriv t

/-- For $2\mu < \omega_0^2$, the exact harmonic mode $u(t) = \sin(\sqrt{\omega_0^2 - 2\mu}\,t)$
at $\delta = 1 / (\sqrt{\omega_0^2 - 2\mu})^2$ solves the spatially homogeneous hybrid
Rayleigh–van der Pol ODE for all $\varepsilon \in \mathbb{R}$. -/
theorem isHomogeneousRvdPSol_sin_sqrt {ω₀ ε μ : ℝ} (h : 2 * μ < ω₀ ^ 2) :
    IsHomogeneousRvdPSol ω₀ ε (1 / (Real.sqrt (ω₀ ^ 2 - 2 * μ)) ^ 2) μ
      (fun t ↦ Real.sin (Real.sqrt (ω₀ ^ 2 - 2 * μ) * t)) := by
  have hpos : 0 < ω₀ ^ 2 - 2 * μ := sub_pos.mpr h
  have hΩ : Real.sqrt (ω₀ ^ 2 - 2 * μ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  exact (isHomogeneousRvdPSol_sin_iff hΩ).mpr (Real.sq_sqrt hpos.le)

/-- Counterexample refuting the unsquared formula $\Omega = \sqrt{\omega_0 - 2\mu}$ printed in
line 260 of `arXiv:2208.09119v1`: at $(\omega_0, \varepsilon, \mu) = (3, 1, 1)$, we have
$\omega_0 - 2\mu = 1 > 0$, yet $\Omega = 1$ fails $\Omega^2 = \omega_0^2 - 2\mu = 7$. -/
theorem erratum3_counterexample_homogeneous :
    ∃ (ω₀ ε μ : ℝ), 0 < ω₀ ∧ 0 < ε ∧ 0 < μ ∧ 0 < ω₀ - 2 * μ ∧
      ¬ IsHomogeneousRvdPSol ω₀ ε (1 / (Real.sqrt (ω₀ - 2 * μ)) ^ 2) μ
        (fun t ↦ Real.sin (Real.sqrt (ω₀ - 2 * μ) * t)) := by
  refine ⟨3, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hsqrt : Real.sqrt ((3 : ℝ) - 2 * 1) = 1 := by norm_num
  rw [hsqrt, isHomogeneousRvdPSol_sin_iff one_ne_zero]
  norm_num

end Papers.arxiv_2208_09119
