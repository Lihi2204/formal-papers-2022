module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Duchemin, Jens Eggers, "MARS : a
   Method for the Adaptive Removal of Stiffness in PDEs", arXiv:2207.10646,
   https://arxiv.org/abs/2207.10646, DOI: https://doi.org/10.1016/j.jcp.2022.111624. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Two-Dimensional Kuramoto–Sivashinsky Equation and Bilinear Error Interpolation

Formalization of Section 4 of Duchemin and Eggers (2022), *MARS: a Method for the
Adaptive Removal of Stiffness in PDEs* (`arXiv:2207.10646`), covering the 2D
Kuramoto–Sivashinsky evolution equation with zero-mean nonlinearity on `[0, 2 * π]^2`,
centered finite-difference spatial discretization and discrete bi-Laplacian factorization,
2D frozen-coefficient von Neumann stability analysis and small-wavenumber asymptotics, and 2D
bilinear error interpolation stencils with parity-sublattice and Fourier symbol analysis.

## Main declarations

* `ksDomainMean`, `ksGradSq`, `ksNonlinearOp`, `ksLaplacian`, `ksBiharmonic`,
  `ksContinuumRhs`: spatial average on `[0, 2 * π]^2`, gradient squared norm, zero-mean
  nonlinearity, continuum Laplacian and bi-Laplacian, and 2D Kuramoto–Sivashinsky RHS.
* `ksDomainMean_ksNonlinearOp_eq_zero`: zero-mean property of `ksNonlinearOp u` when
  `ksGradSq u` is interval-integrable on `[0, 2 * π]^2`.
* `ksLaplacianDiscrete`, `ksBiharmonicDiscrete`, `ksLinearizedDiscrete`,
  `ksBiharmonicDiscrete_eq_iterated_laplacian`: centered 5-point discrete Laplacian, 9-point
  discrete bi-Laplacian, full linearized discrete operator `-Δ_h - ν Δ_h^2`, and composition
  identity on `ZMod Nx × ZMod Ny`.
* `ksEigenvalue`, `ksBiharmonicDiscrete_fourier_mode`, `ksLinearizedDiscrete_fourier_mode`:
  discrete von Neumann eigenvalues of `-ν Δ_h^2` and `-Δ_h - ν Δ_h^2` on integer Fourier modes.
* `ksEigenvalueAsymptote`, `ksEigenvalue_eq_sq`, `ksEigenvalue_nonneg`,
  `ksEigenvalue_le_asymptote`, `tendsto_ksEigenvalue_div_asymptote`,
  `ks_initial_damping_sufficient`, `ks_explicit_cutoff_of_asymptote`: small-wavenumber asymptote
  `ν * (kx^2 + ky^2)^2`, exact sine-squared factorization, global bound `e ≤ e_s`, punctured
  small-`(kx, ky)` asymptotic ratio limit `e / e_s → 1`, and stability threshold corollaries.
* `bilinearDiamond2D`, `bilinearDiagonal2D`, `bilinearDiamond2D_affine`,
  `bilinearDiagonal2D_affine`, `bilinearDiagonal2D_parity_decoupled`, `ksCheckerboard`,
  `sub_bilinearDiagonal2D_checkerboard`, `sub_bilinearDiamond2D_checkerboard`,
  `bilinearDiamond2DComplex`, `bilinearDiagonal2DComplex`,
  `sub_bilinearDiamond2DComplex_fourier_mode`, `sub_bilinearDiagonal2DComplex_fourier_mode`,
  `bilinearDiamond2D_gain_nyquist`, `bilinearDiamond2D_gain_le`: real and complex 2D bilinear
  interpolation stencils, affine exactness, parity decoupling, checkerboard non-degeneracy, and
  2D Fourier residual symbol bounds.

## Source correspondence

* Equation `KS` (`Stiff.tex`, lines 783–799): `ksDomainMean`, `ksGradSq`, `ksNonlinearOp`,
  `ksLaplacian`, `ksBiharmonic`, `ksContinuumRhs`, `ksDomainMean_ksNonlinearOp_eq_zero`.
* Equation `growth_KS` (`Stiff.tex`, lines 803–830): `ksLaplacianDiscrete`,
  `ksBiharmonicDiscrete`, `ksLinearizedDiscrete`, `ksBiharmonicDiscrete_eq_iterated_laplacian`,
  `ksEigenvalue`, `ksBiharmonicDiscrete_fourier_mode`, `ksLinearizedDiscrete_fourier_mode`.
* Equation `smallk_KS` (`Stiff.tex`, lines 832–845): `ksEigenvalueAsymptote`,
  `ksEigenvalue_eq_sq`, `ksEigenvalue_nonneg`, `ksEigenvalue_le_asymptote`,
  `tendsto_ksEigenvalue_div_asymptote`, `ks_initial_damping_sufficient`,
  `ks_explicit_cutoff_of_asymptote`.
* Equation `bilint` and Figure `bilint.pdf` (`Stiff.tex`, lines 851–871):
  `bilinearDiamond2D`, `bilinearDiagonal2D`, `bilinearDiamond2D_affine`,
  `bilinearDiagonal2D_affine`, `bilinearDiagonal2D_parity_decoupled`, `ksCheckerboard`,
  `sub_bilinearDiagonal2D_checkerboard`, `sub_bilinearDiamond2D_checkerboard`,
  `bilinearDiamond2DComplex`, `bilinearDiagonal2DComplex`,
  `sub_bilinearDiamond2DComplex_fourier_mode`, `sub_bilinearDiagonal2DComplex_fourier_mode`,
  `bilinearDiamond2D_gain_nyquist`, `bilinearDiamond2D_gain_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_10646

section ContinuumEquation

/-- Spatial mean of a scalar field `g : ℝ → ℝ → ℝ` over `[0, 2 * π]^2`. -/
@[expose] noncomputable def ksDomainMean (g : ℝ → ℝ → ℝ) : ℝ :=
  (1 / (4 * Real.pi ^ 2)) *
    ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), g x y

@[simp]
theorem ksDomainMean_apply (g : ℝ → ℝ → ℝ) :
    ksDomainMean g =
      (1 / (4 * Real.pi ^ 2)) *
        ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), g x y :=
  rfl

/-- Squared Euclidean norm of the spatial gradient `|∇u|^2 = (∂_x u)^2 + (∂_y u)^2`. -/
@[expose] noncomputable def ksGradSq (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun s ↦ u s y) x ^ 2 + deriv (fun t ↦ u x t) y ^ 2

@[simp]
theorem ksGradSq_apply (u : ℝ → ℝ → ℝ) (x y : ℝ) :
    ksGradSq u x y = deriv (fun s ↦ u s y) x ^ 2 + deriv (fun t ↦ u x t) y ^ 2 :=
  rfl

/-- Zero-mean nonlinear operator
`𝒩(u) = (1 / 2) * (|∇u|^2 - (1 / (4 * π^2)) ∫_0^{2π} ∫_0^{2π} |∇u|^2 dx dy)`
in the 2D Kuramoto–Sivashinsky equation. -/
@[expose] noncomputable def ksNonlinearOp (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (ksGradSq u x y - ksDomainMean (ksGradSq u))

@[simp]
theorem ksNonlinearOp_apply (u : ℝ → ℝ → ℝ) (x y : ℝ) :
    ksNonlinearOp u x y = (1 / 2 : ℝ) * (ksGradSq u x y - ksDomainMean (ksGradSq u)) :=
  rfl

/-- Two-dimensional continuum Laplacian `Δu = ∂_x^2 u + ∂_y^2 u`. -/
@[expose] noncomputable def ksLaplacian (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun s ↦ deriv (fun r ↦ u r y) s) x +
    deriv (fun t ↦ deriv (fun r ↦ u x r) t) y

@[simp]
theorem ksLaplacian_apply (u : ℝ → ℝ → ℝ) (x y : ℝ) :
    ksLaplacian u x y =
      deriv (fun s ↦ deriv (fun r ↦ u r y) s) x +
        deriv (fun t ↦ deriv (fun r ↦ u x r) t) y :=
  rfl

/-- Two-dimensional continuum bi-Laplacian `Δ^2 u = Δ(Δu)`. -/
@[expose] noncomputable def ksBiharmonic (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  ksLaplacian (ksLaplacian u) x y

@[simp]
theorem ksBiharmonic_apply (u : ℝ → ℝ → ℝ) (x y : ℝ) :
    ksBiharmonic u x y = ksLaplacian (ksLaplacian u) x y :=
  rfl

/-- Right-hand side `-𝒩(u) - Δu - ν Δ^2 u` of the 2D Kuramoto–Sivashinsky equation. -/
@[expose] noncomputable def ksContinuumRhs (nu : ℝ) (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  -ksNonlinearOp u x y - ksLaplacian u x y - nu * ksBiharmonic u x y

@[simp]
theorem ksContinuumRhs_apply (nu : ℝ) (u : ℝ → ℝ → ℝ) (x y : ℝ) :
    ksContinuumRhs nu u x y =
      -ksNonlinearOp u x y - ksLaplacian u x y - nu * ksBiharmonic u x y :=
  rfl

/-- Subtracting a spatial constant `c` shifts the spatial mean on `[0, 2 * π]^2` by `-c`. -/
theorem ksDomainMean_sub_const {g : ℝ → ℝ → ℝ} (c : ℝ)
    (hy : ∀ x, IntervalIntegrable (g x) MeasureTheory.volume 0 (2 * Real.pi))
    (hx : IntervalIntegrable
      (fun x ↦ ∫ y in (0 : ℝ)..(2 * Real.pi), g x y) MeasureTheory.volume 0 (2 * Real.pi)) :
    ksDomainMean (fun x y ↦ g x y - c) = ksDomainMean g - c := by
  have hinner : (fun x ↦ ∫ y in (0 : ℝ)..(2 * Real.pi), (g x y - c)) =
      fun x ↦ (∫ y in (0 : ℝ)..(2 * Real.pi), g x y) - c * (2 * Real.pi) := by
    ext x
    rw [intervalIntegral.integral_sub (hy x) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  rw [ksDomainMean_apply, ksDomainMean_apply, hinner,
    intervalIntegral.integral_sub hx intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [Real.pi_ne_zero]
  ring

/-- The nonlinear operator `ksNonlinearOp u` has zero spatial mean over `[0, 2 * π]^2`
whenever `ksGradSq u` is interval-integrable in both coordinates. -/
theorem ksDomainMean_ksNonlinearOp_eq_zero {u : ℝ → ℝ → ℝ}
    (hy : ∀ x, IntervalIntegrable (ksGradSq u x) MeasureTheory.volume 0 (2 * Real.pi))
    (hx : IntervalIntegrable
      (fun x ↦ ∫ y in (0 : ℝ)..(2 * Real.pi), ksGradSq u x y)
      MeasureTheory.volume 0 (2 * Real.pi)) :
    ksDomainMean (ksNonlinearOp u) = 0 := by
  have hfactor : (fun x ↦ ∫ y in (0 : ℝ)..(2 * Real.pi), ksNonlinearOp u x y) =
      fun x ↦ (1 / 2 : ℝ) *
        ∫ y in (0 : ℝ)..(2 * Real.pi), (ksGradSq u x y - ksDomainMean (ksGradSq u)) := by
    ext x
    simp only [ksNonlinearOp_apply, intervalIntegral.integral_const_mul]
  rw [ksDomainMean_apply, hfactor, intervalIntegral.integral_const_mul, ← mul_assoc,
    mul_comm _ (1 / 2 : ℝ), mul_assoc, ← ksDomainMean_apply,
    ksDomainMean_sub_const _ hy hx, sub_self, mul_zero]

/-- Continuous fields `ksGradSq u` yield a zero-mean nonlinear term `ksNonlinearOp u`. -/
theorem ksDomainMean_ksNonlinearOp_eq_zero_of_continuous {u : ℝ → ℝ → ℝ}
    (hcont : Continuous (Function.uncurry (ksGradSq u))) :
    ksDomainMean (ksNonlinearOp u) = 0 := by
  have hy : ∀ x, IntervalIntegrable (ksGradSq u x) MeasureTheory.volume 0 (2 * Real.pi) :=
    fun x ↦ (hcont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi)
  have hxcont : Continuous (fun x ↦ ∫ y in (0 : ℝ)..(2 * Real.pi), ksGradSq u x y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont 0 (2 * Real.pi)
  exact ksDomainMean_ksNonlinearOp_eq_zero hy (hxcont.intervalIntegrable 0 (2 * Real.pi))

end ContinuumEquation

section DiscreteOperators

/-- Second-order centered 5-point discrete Laplacian on a periodic 2D grid
`ZMod Nx × ZMod Ny` with grid spacings `dx` and `dy`. -/
@[expose] noncomputable def ksLaplacianDiscrete {Nx Ny : ℕ} (dx dy : ℝ)
    (u : ZMod Nx → ZMod Ny → ℂ) (jx : ZMod Nx) (jy : ZMod Ny) : ℂ :=
  (u (jx + 1) jy - 2 * u jx jy + u (jx - 1) jy) / (dx : ℂ) ^ 2 +
    (u jx (jy + 1) - 2 * u jx jy + u jx (jy - 1)) / (dy : ℂ) ^ 2

@[simp]
theorem ksLaplacianDiscrete_apply {Nx Ny : ℕ} (dx dy : ℝ)
    (u : ZMod Nx → ZMod Ny → ℂ) (jx : ZMod Nx) (jy : ZMod Ny) :
    ksLaplacianDiscrete dx dy u jx jy =
      (u (jx + 1) jy - 2 * u jx jy + u (jx - 1) jy) / (dx : ℂ) ^ 2 +
        (u jx (jy + 1) - 2 * u jx jy + u jx (jy - 1)) / (dy : ℂ) ^ 2 :=
  rfl

/-- Second-order centered 9-point discrete bi-Laplacian on `ZMod Nx × ZMod Ny`
with grid spacings `dx` and `dy`. -/
@[expose] noncomputable def ksBiharmonicDiscrete {Nx Ny : ℕ} (dx dy : ℝ)
    (u : ZMod Nx → ZMod Ny → ℂ) (jx : ZMod Nx) (jy : ZMod Ny) : ℂ :=
  ((u (jx - 2) jy - 4 * u (jx - 1) jy + 6 * u jx jy -
      4 * u (jx + 1) jy + u (jx + 2) jy) / (dx : ℂ) ^ 4) +
    ((u jx (jy - 2) - 4 * u jx (jy - 1) + 6 * u jx jy -
        4 * u jx (jy + 1) + u jx (jy + 2)) / (dy : ℂ) ^ 4) +
    2 * ((u (jx + 1) (jy + 1) - 2 * u jx (jy + 1) + u (jx - 1) (jy + 1) -
        2 * (u (jx + 1) jy - 2 * u jx jy + u (jx - 1) jy) +
        (u (jx + 1) (jy - 1) - 2 * u jx (jy - 1) + u (jx - 1) (jy - 1))) /
      ((dx : ℂ) ^ 2 * (dy : ℂ) ^ 2))

@[simp]
theorem ksBiharmonicDiscrete_apply {Nx Ny : ℕ} (dx dy : ℝ)
    (u : ZMod Nx → ZMod Ny → ℂ) (jx : ZMod Nx) (jy : ZMod Ny) :
    ksBiharmonicDiscrete dx dy u jx jy =
      ((u (jx - 2) jy - 4 * u (jx - 1) jy + 6 * u jx jy -
          4 * u (jx + 1) jy + u (jx + 2) jy) / (dx : ℂ) ^ 4) +
        ((u jx (jy - 2) - 4 * u jx (jy - 1) + 6 * u jx jy -
            4 * u jx (jy + 1) + u jx (jy + 2)) / (dy : ℂ) ^ 4) +
        2 * ((u (jx + 1) (jy + 1) - 2 * u jx (jy + 1) + u (jx - 1) (jy + 1) -
            2 * (u (jx + 1) jy - 2 * u jx jy + u (jx - 1) jy) +
            (u (jx + 1) (jy - 1) - 2 * u jx (jy - 1) + u (jx - 1) (jy - 1))) /
          ((dx : ℂ) ^ 2 * (dy : ℂ) ^ 2)) :=
  rfl

/-- Full linearized discrete Kuramoto–Sivashinsky operator `-Δ_h u - ν Δ_h^2 u`
on `ZMod Nx × ZMod Ny` with grid spacings `dx` and `dy`. -/
@[expose] noncomputable def ksLinearizedDiscrete {Nx Ny : ℕ} (dx dy nu : ℝ)
    (u : ZMod Nx → ZMod Ny → ℂ) (jx : ZMod Nx) (jy : ZMod Ny) : ℂ :=
  -ksLaplacianDiscrete dx dy u jx jy - (nu : ℂ) * ksBiharmonicDiscrete dx dy u jx jy

@[simp]
theorem ksLinearizedDiscrete_apply {Nx Ny : ℕ} (dx dy nu : ℝ)
    (u : ZMod Nx → ZMod Ny → ℂ) (jx : ZMod Nx) (jy : ZMod Ny) :
    ksLinearizedDiscrete dx dy nu u jx jy =
      -ksLaplacianDiscrete dx dy u jx jy - (nu : ℂ) * ksBiharmonicDiscrete dx dy u jx jy :=
  rfl

/-- The 9-point discrete bi-Laplacian equals the square (two-fold composition) of the
5-point discrete Laplacian on `ZMod Nx × ZMod Ny`. -/
theorem ksBiharmonicDiscrete_eq_iterated_laplacian {Nx Ny : ℕ} (dx dy : ℝ)
    (u : ZMod Nx → ZMod Ny → ℂ) (jx : ZMod Nx) (jy : ZMod Ny) :
    ksBiharmonicDiscrete dx dy u jx jy =
      ksLaplacianDiscrete dx dy (ksLaplacianDiscrete dx dy u) jx jy := by
  have h1 : jx + 1 - 1 = jx ∧ jx - 1 + 1 = jx ∧ jx + 1 + 1 = jx + 2 ∧ jx - 1 - 1 = jx - 2 := by
    refine ⟨by ring, by ring, by ring, by ring⟩
  have h2 : jy + 1 - 1 = jy ∧ jy - 1 + 1 = jy ∧ jy + 1 + 1 = jy + 2 ∧ jy - 1 - 1 = jy - 2 := by
    refine ⟨by ring, by ring, by ring, by ring⟩
  have h3 : (dx : ℂ) ^ 2 * (dx : ℂ) ^ 2 = (dx : ℂ) ^ 4 ∧
      (dy : ℂ) ^ 2 * (dy : ℂ) ^ 2 = (dy : ℂ) ^ 4 ∧
      (dy : ℂ) ^ 2 * (dx : ℂ) ^ 2 = (dx : ℂ) ^ 2 * (dy : ℂ) ^ 2 := by
    refine ⟨by ring, by ring, by ring⟩
  simp only [ksBiharmonicDiscrete_apply, ksLaplacianDiscrete_apply,
    h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2,
    add_div, sub_div, mul_div_assoc, div_div, h3.1, h3.2.1, h3.2.2]
  ring

private lemma ksLaplacianDiscrete_const_mul {Nx Ny : ℕ} (dx dy : ℝ) (c : ℂ)
    (u : ZMod Nx → ZMod Ny → ℂ) (jx : ZMod Nx) (jy : ZMod Ny) :
    ksLaplacianDiscrete dx dy (fun ix iy ↦ c * u ix iy) jx jy =
      c * ksLaplacianDiscrete dx dy u jx jy := by
  simp only [ksLaplacianDiscrete_apply]; ring

/-- Discrete von Neumann growth eigenvalue `e(kx, ky)` of the 2D fourth-order
Kuramoto–Sivashinsky operator `ν Δ_h^2` on a grid with spacings `dx` and `dy`. -/
@[expose] noncomputable def ksEigenvalue (nu dx dy kx ky : ℝ) : ℝ :=
  nu * ((2 * Real.cos (2 * kx * dx) - 8 * Real.cos (kx * dx) + 6) / dx ^ 4 +
    (2 * Real.cos (2 * ky * dy) - 8 * Real.cos (ky * dy) + 6) / dy ^ 4 +
    2 * ((2 * Real.cos (kx * dx + ky * dy) - 4 * Real.cos (ky * dy) +
      2 * Real.cos (kx * dx - ky * dy) - 4 * Real.cos (kx * dx) + 4) /
      (dx ^ 2 * dy ^ 2)))

@[simp]
theorem ksEigenvalue_apply (nu dx dy kx ky : ℝ) :
    ksEigenvalue nu dx dy kx ky =
      nu * ((2 * Real.cos (2 * kx * dx) - 8 * Real.cos (kx * dx) + 6) / dx ^ 4 +
        (2 * Real.cos (2 * ky * dy) - 8 * Real.cos (ky * dy) + 6) / dy ^ 4 +
        2 * ((2 * Real.cos (kx * dx + ky * dy) - 4 * Real.cos (ky * dy) +
          2 * Real.cos (kx * dx - ky * dy) - 4 * Real.cos (kx * dx) + 4) /
          (dx ^ 2 * dy ^ 2))) :=
  rfl

private lemma fourier_mode_shift_1d {N : ℕ} [NeZero N] (k m : ℤ) (j : ZMod N) :
    let d := 2 * Real.pi / (N : ℝ)
    Complex.exp (Complex.I * (k : ℂ) * ((j + (m : ZMod N)).val : ℂ) * (d : ℂ)) =
      Complex.exp (Complex.I * (k : ℂ) * (j.val : ℂ) * (d : ℂ)) *
        Complex.exp (((m : ℂ) * (k : ℂ) * (d : ℂ)) * Complex.I) := by
  intro d
  have hmod : ((j + (m : ZMod N)).val : ℤ) ≡ (j.val : ℤ) + m [ZMOD (N : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]; simp
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod.symm
  have hval : ((j + (m : ZMod N)).val : ℂ) = (j.val : ℂ) + (m : ℂ) + (N : ℂ) * (q : ℂ) := by
    have hq' : ((j + (m : ZMod N)).val : ℤ) = (j.val : ℤ) + m + (N : ℤ) * q := by linarith
    exact_mod_cast hq'
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hper_arg : Complex.I * (k : ℂ) * ((N : ℂ) * (q : ℂ)) * (d : ℂ) =
      ((k * q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    dsimp only [d]; push_cast; field_simp [hN0]
  have hper : Complex.exp (Complex.I * (k : ℂ) * ((N : ℂ) * (q : ℂ)) * (d : ℂ)) = 1 := by
    rw [hper_arg]; exact Complex.exp_int_mul_two_pi_mul_I (k * q)
  rw [hval]
  have hexp : Complex.I * (k : ℂ) * ((j.val : ℂ) + (m : ℂ) + (N : ℂ) * (q : ℂ)) * (d : ℂ) =
      Complex.I * (k : ℂ) * (j.val : ℂ) * (d : ℂ) +
        ((m : ℂ) * (k : ℂ) * (d : ℂ)) * Complex.I +
        Complex.I * (k : ℂ) * ((N : ℂ) * (q : ℂ)) * (d : ℂ) := by ring
  rw [hexp, Complex.exp_add, Complex.exp_add, hper, mul_one]

private noncomputable def ksFourierMode {Nx Ny : ℕ} (kx ky : ℤ)
    (ix : ZMod Nx) (iy : ZMod Ny) : ℂ :=
  Complex.exp (Complex.I *
    ((kx : ℂ) * (ix.val : ℂ) * ((2 * Real.pi / (Nx : ℝ) : ℝ) : ℂ) +
      (ky : ℂ) * (iy.val : ℂ) * ((2 * Real.pi / (Ny : ℝ) : ℝ) : ℂ)))

private lemma ksFourierMode_shift_xy {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (kx ky sx sy : ℤ) (jx : ZMod Nx) (jy : ZMod Ny) :
    ksFourierMode kx ky (jx + (sx : ZMod Nx)) (jy + (sy : ZMod Ny)) =
      ksFourierMode kx ky jx jy *
        Complex.exp (((sx : ℂ) * (kx : ℂ) * ((2 * Real.pi / (Nx : ℝ) : ℝ) : ℂ)) * Complex.I) *
        Complex.exp (((sy : ℂ) * (ky : ℂ) * ((2 * Real.pi / (Ny : ℝ) : ℝ) : ℂ)) * Complex.I) := by
  have hsplit : ∀ (ix : ZMod Nx) (iy : ZMod Ny), ksFourierMode kx ky ix iy =
      Complex.exp (Complex.I * (kx : ℂ) * (ix.val : ℂ) * ((2 * Real.pi / (Nx : ℝ) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (ky : ℂ) * (iy.val : ℂ) * ((2 * Real.pi / (Ny : ℝ) : ℝ) : ℂ)) := by
    intro ix iy; dsimp only [ksFourierMode]; rw [← Complex.exp_add]; congr 1; ring
  rw [hsplit, hsplit jx jy, fourier_mode_shift_1d kx sx jx, fourier_mode_shift_1d ky sy jy]
  ring

private lemma exp_I_add_exp_neg_I (θ : ℂ) :
    Complex.exp (θ * Complex.I) + Complex.exp (-(θ * Complex.I)) = 2 * Complex.cos θ := by
  simp only [Complex.cos, neg_mul]; ring

private lemma two_cos_sub_one_eq_neg_four_sin_sq (theta : ℝ) :
    2 * (Real.cos theta - 1) = -(4 * Real.sin (theta / 2) ^ 2) := by
  have h1 := Real.cos_two_mul (theta / 2)
  have h2 := Real.sin_sq_add_cos_sq (theta / 2)
  rw [mul_div_cancel₀ theta (two_ne_zero' ℝ)] at h1
  linarith

private lemma ksFourierMode_add_x {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (kx ky : ℤ) (jx : ZMod Nx) (jy : ZMod Ny) :
    ksFourierMode kx ky (jx + 1) jy =
      ksFourierMode kx ky jx jy *
        Complex.exp (((kx : ℂ) * ((2 * Real.pi / (Nx : ℝ) : ℝ) : ℂ)) * Complex.I) := by
  simpa [sub_eq_add_neg] using ksFourierMode_shift_xy kx ky 1 0 jx jy

private lemma ksFourierMode_sub_x {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (kx ky : ℤ) (jx : ZMod Nx) (jy : ZMod Ny) :
    ksFourierMode kx ky (jx - 1) jy =
      ksFourierMode kx ky jx jy *
        Complex.exp (-(((kx : ℂ) * ((2 * Real.pi / (Nx : ℝ) : ℝ) : ℂ)) * Complex.I)) := by
  simpa [sub_eq_add_neg] using ksFourierMode_shift_xy kx ky (-1) 0 jx jy

private lemma ksFourierMode_add_y {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (kx ky : ℤ) (jx : ZMod Nx) (jy : ZMod Ny) :
    ksFourierMode kx ky jx (jy + 1) =
      ksFourierMode kx ky jx jy *
        Complex.exp (((ky : ℂ) * ((2 * Real.pi / (Ny : ℝ) : ℝ) : ℂ)) * Complex.I) := by
  simpa [sub_eq_add_neg] using ksFourierMode_shift_xy kx ky 0 1 jx jy

private lemma ksFourierMode_sub_y {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (kx ky : ℤ) (jx : ZMod Nx) (jy : ZMod Ny) :
    ksFourierMode kx ky jx (jy - 1) =
      ksFourierMode kx ky jx jy *
        Complex.exp (-(((ky : ℂ) * ((2 * Real.pi / (Ny : ℝ) : ℝ) : ℂ)) * Complex.I)) := by
  simpa [sub_eq_add_neg] using ksFourierMode_shift_xy kx ky 0 (-1) jx jy

private lemma fourier_mode_2d_laplacian {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (kx ky : ℤ) (jx : ZMod Nx) (jy : ZMod Ny) :
    ksLaplacianDiscrete (2 * Real.pi / (Nx : ℝ)) (2 * Real.pi / (Ny : ℝ))
      (ksFourierMode kx ky) jx jy =
      ((2 * (Real.cos ((kx : ℝ) * (2 * Real.pi / (Nx : ℝ))) - 1) /
          (2 * Real.pi / (Nx : ℝ)) ^ 2 +
        2 * (Real.cos ((ky : ℝ) * (2 * Real.pi / (Ny : ℝ))) - 1) /
          (2 * Real.pi / (Ny : ℝ)) ^ 2 : ℝ) : ℂ) * ksFourierMode kx ky jx jy := by
  set dx : ℝ := 2 * Real.pi / (Nx : ℝ)
  set dy : ℝ := 2 * Real.pi / (Ny : ℝ)
  have hdx : ksFourierMode kx ky (jx + 1) jy - 2 * ksFourierMode kx ky jx jy +
      ksFourierMode kx ky (jx - 1) jy =
      2 * (Complex.cos ((kx : ℂ) * (dx : ℂ)) - 1) * ksFourierMode kx ky jx jy := by
    rw [ksFourierMode_add_x, ksFourierMode_sub_x]
    linear_combination (ksFourierMode kx ky jx jy) * exp_I_add_exp_neg_I ((kx : ℂ) * (dx : ℂ))
  have hdy : ksFourierMode kx ky jx (jy + 1) - 2 * ksFourierMode kx ky jx jy +
      ksFourierMode kx ky jx (jy - 1) =
      2 * (Complex.cos ((ky : ℂ) * (dy : ℂ)) - 1) * ksFourierMode kx ky jx jy := by
    rw [ksFourierMode_add_y, ksFourierMode_sub_y]
    linear_combination (ksFourierMode kx ky jx jy) * exp_I_add_exp_neg_I ((ky : ℂ) * (dy : ℂ))
  rw [ksLaplacianDiscrete_apply, hdx, hdy]; push_cast; ring

private lemma ksEigenvalue_eq_laplacian_sq (nu dx dy kx ky : ℝ) :
    ksEigenvalue nu dx dy kx ky =
      nu * (2 * (Real.cos (kx * dx) - 1) / dx ^ 2 +
        2 * (Real.cos (ky * dy) - 1) / dy ^ 2) ^ 2 := by
  have hcosx : 2 * Real.cos (2 * kx * dx) - 8 * Real.cos (kx * dx) + 6 =
      (2 * (Real.cos (kx * dx) - 1)) ^ 2 := by
    rw [show 2 * kx * dx = 2 * (kx * dx) by ring, Real.cos_two_mul]; ring
  have hcosy : 2 * Real.cos (2 * ky * dy) - 8 * Real.cos (ky * dy) + 6 =
      (2 * (Real.cos (ky * dy) - 1)) ^ 2 := by
    rw [show 2 * ky * dy = 2 * (ky * dy) by ring, Real.cos_two_mul]; ring
  have hcosxy : 2 * Real.cos (kx * dx + ky * dy) - 4 * Real.cos (ky * dy) +
      2 * Real.cos (kx * dx - ky * dy) - 4 * Real.cos (kx * dx) + 4 =
      (2 * (Real.cos (kx * dx) - 1)) * (2 * (Real.cos (ky * dy) - 1)) := by
    rw [Real.cos_add, Real.cos_sub]; ring
  have hsqx : (2 * (Real.cos (kx * dx) - 1) / dx ^ 2) ^ 2 =
      (2 * (Real.cos (kx * dx) - 1)) ^ 2 / dx ^ 4 := by rw [div_pow]; ring
  have hsqy : (2 * (Real.cos (ky * dy) - 1) / dy ^ 2) ^ 2 =
      (2 * (Real.cos (ky * dy) - 1)) ^ 2 / dy ^ 4 := by rw [div_pow]; ring
  rw [ksEigenvalue_apply, hcosx, hcosy, hcosxy, ← hsqx, ← hsqy, ← div_mul_div_comm]
  ring

/-- On a periodic 2D grid `ZMod Nx × ZMod Ny` (`[NeZero Nx]`, `[NeZero Ny]`) with
`dx = 2 * π / Nx` and `dy = 2 * π / Ny`, each integer Fourier mode
`u(ix, iy) = exp(i * (kx * ix.val * dx + ky * iy.val * dy))` is an eigenfunction of
`-ν Δ_h^2` with eigenvalue `-ksEigenvalue nu dx dy kx ky`. -/
theorem ksBiharmonicDiscrete_fourier_mode {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (nu : ℝ) (kx ky : ℤ) (jx : ZMod Nx) (jy : ZMod Ny) :
    let dx := 2 * Real.pi / (Nx : ℝ); let dy := 2 * Real.pi / (Ny : ℝ)
    let u : ZMod Nx → ZMod Ny → ℂ := fun ix iy ↦
      Complex.exp (Complex.I * ((kx : ℂ) * (ix.val : ℂ) * (dx : ℂ) +
        (ky : ℂ) * (iy.val : ℂ) * (dy : ℂ)))
    (-(nu : ℂ) * ksBiharmonicDiscrete dx dy u jx jy =
      -(ksEigenvalue nu dx dy kx ky : ℂ) * u jx jy) := by
  intro dx dy u
  change -(nu : ℂ) * ksBiharmonicDiscrete dx dy (ksFourierMode kx ky) jx jy =
    -(ksEigenvalue nu dx dy (kx : ℝ) (ky : ℝ) : ℂ) * ksFourierMode kx ky jx jy
  let mu : ℝ := 2 * (Real.cos ((kx : ℝ) * dx) - 1) / dx ^ 2 +
    2 * (Real.cos ((ky : ℝ) * dy) - 1) / dy ^ 2
  have hlap : ∀ (ix : ZMod Nx) (iy : ZMod Ny),
      ksLaplacianDiscrete dx dy (ksFourierMode kx ky) ix iy =
        (mu : ℂ) * ksFourierMode kx ky ix iy := fun ix iy ↦ fourier_mode_2d_laplacian kx ky ix iy
  have hbi : ksBiharmonicDiscrete dx dy (ksFourierMode kx ky) jx jy =
      ((mu ^ 2 : ℝ) : ℂ) * ksFourierMode kx ky jx jy := by
    rw [ksBiharmonicDiscrete_eq_iterated_laplacian,
      show ksLaplacianDiscrete dx dy (ksFourierMode (Nx := Nx) (Ny := Ny) kx ky) =
        fun ix iy ↦ (mu : ℂ) * ksFourierMode kx ky ix iy from funext fun ix ↦ funext (hlap ix),
      ksLaplacianDiscrete_const_mul, hlap]
    push_cast; ring
  rw [hbi]
  have hreal : -(nu * mu ^ 2) = -ksEigenvalue nu dx dy kx ky := by rw [ksEigenvalue_eq_laplacian_sq]
  have hcast : -(nu : ℂ) * (((mu ^ 2 : ℝ) : ℂ) * ksFourierMode kx ky jx jy) =
      ((-(nu * mu ^ 2) : ℝ) : ℂ) * ksFourierMode kx ky jx jy := by push_cast; ring
  rw [hcast, hreal, Complex.ofReal_neg]

/-- On `ZMod Nx × ZMod Ny` (`[NeZero Nx]`, `[NeZero Ny]`) with `dx = 2 * π / Nx` and
`dy = 2 * π / Ny`, each integer Fourier mode
`u(ix, iy) = exp(i * (kx * ix.val * dx + ky * iy.val * dy))` is an eigenfunction of the full
linearized discrete operator `-Δ_h - ν Δ_h^2` with eigenvalue
`4 * sin^2(kx * dx / 2) / dx^2 + 4 * sin^2(ky * dy / 2) / dy^2 - e(kx, ky)`. -/
theorem ksLinearizedDiscrete_fourier_mode {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (nu : ℝ) (kx ky : ℤ) (jx : ZMod Nx) (jy : ZMod Ny) :
    let dx := 2 * Real.pi / (Nx : ℝ); let dy := 2 * Real.pi / (Ny : ℝ)
    let u : ZMod Nx → ZMod Ny → ℂ := fun ix iy ↦
      Complex.exp (Complex.I * ((kx : ℂ) * (ix.val : ℂ) * (dx : ℂ) +
        (ky : ℂ) * (iy.val : ℂ) * (dy : ℂ)))
    ksLinearizedDiscrete dx dy nu u jx jy =
      ((4 * Real.sin ((kx : ℝ) * dx / 2) ^ 2 / dx ^ 2 +
          4 * Real.sin ((ky : ℝ) * dy / 2) ^ 2 / dy ^ 2 -
          ksEigenvalue nu dx dy kx ky : ℝ) : ℂ) * u jx jy := by
  intro dx dy u
  have hu : u = ksFourierMode kx ky := rfl
  have hlap := fourier_mode_2d_laplacian (Nx := Nx) (Ny := Ny) kx ky jx jy
  have hbi := ksBiharmonicDiscrete_fourier_mode (Nx := Nx) (Ny := Ny) nu kx ky jx jy
  dsimp only at hlap hbi
  change -(nu : ℂ) * ksBiharmonicDiscrete dx dy (ksFourierMode kx ky) jx jy =
    -(ksEigenvalue nu dx dy kx ky : ℂ) * ksFourierMode kx ky jx jy at hbi
  rw [ksLinearizedDiscrete_apply, hu, sub_eq_add_neg, ← neg_mul, hlap, hbi,
    two_cos_sub_one_eq_neg_four_sin_sq ((kx : ℝ) * dx),
    two_cos_sub_one_eq_neg_four_sin_sq ((ky : ℝ) * dy)]
  dsimp only [dx, dy]
  push_cast
  ring

end DiscreteOperators

section StabilityBounds

/-- Small-wavenumber continuum asymptote `e_s(kx, ky) = ν * (kx^2 + ky^2)^2` of the
2D Kuramoto–Sivashinsky bi-Laplacian eigenvalue. -/
@[expose] def ksEigenvalueAsymptote (nu kx ky : ℝ) : ℝ :=
  nu * (kx ^ 2 + ky ^ 2) ^ 2

@[simp]
theorem ksEigenvalueAsymptote_apply (nu kx ky : ℝ) :
    ksEigenvalueAsymptote nu kx ky = nu * (kx ^ 2 + ky ^ 2) ^ 2 :=
  rfl

/-- Exact half-angle sine-squared factorization of the discrete 2D Kuramoto–Sivashinsky
von Neumann eigenvalue. -/
theorem ksEigenvalue_eq_sq (nu dx dy kx ky : ℝ) :
    ksEigenvalue nu dx dy kx ky =
      nu * (4 * Real.sin (kx * dx / 2) ^ 2 / dx ^ 2 +
        4 * Real.sin (ky * dy / 2) ^ 2 / dy ^ 2) ^ 2 := by
  rw [ksEigenvalue_eq_laplacian_sq,
    two_cos_sub_one_eq_neg_four_sin_sq (kx * dx),
    two_cos_sub_one_eq_neg_four_sin_sq (ky * dy)]
  congr 1; ring

/-- For `ν ≥ 0`, the discrete von Neumann eigenvalue `ksEigenvalue nu dx dy kx ky` is
non-negative for all grid spacings `dx, dy` and wavenumbers `kx, ky`. -/
theorem ksEigenvalue_nonneg {nu : ℝ} (hnu : 0 ≤ nu) (dx dy kx ky : ℝ) :
    0 ≤ ksEigenvalue nu dx dy kx ky := by
  rw [ksEigenvalue_eq_sq]; positivity

/-- For `ν ≥ 0`, `dx > 0`, and `dy > 0`, the discrete von Neumann eigenvalue
`ksEigenvalue nu dx dy kx ky` never exceeds its small-wavenumber continuum asymptote
`ksEigenvalueAsymptote nu kx ky`. -/
theorem ksEigenvalue_le_asymptote {nu dx dy : ℝ}
    (hnu : 0 ≤ nu) (hdx : 0 < dx) (hdy : 0 < dy) (kx ky : ℝ) :
    ksEigenvalue nu dx dy kx ky ≤ ksEigenvalueAsymptote nu kx ky := by
  have hsin : ∀ k d : ℝ, 0 < d → 4 * Real.sin (k * d / 2) ^ 2 / d ^ 2 ≤ k ^ 2 := by
    intro k d hd
    have hsq : Real.sin (k * d / 2) ^ 2 ≤ (k * d / 2) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    calc 4 * Real.sin (k * d / 2) ^ 2 / d ^ 2
        ≤ 4 * (k * d / 2) ^ 2 / d ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = k ^ 2 := by field_simp [hd.ne']; ring
  have hsum_le := add_le_add (hsin kx dx hdx) (hsin ky dy hdy)
  rw [ksEigenvalue_eq_sq, ksEigenvalueAsymptote_apply]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum_le 2) hnu

private lemma four_sin_sq_div_sq_ge {k d : ℝ} (hd : 0 < d) (hsmall : |k * d / 2| ≤ 1) :
    k ^ 2 * (1 - k ^ 2 * d ^ 2 / 12) ≤ 4 * Real.sin (k * d / 2) ^ 2 / d ^ 2 := by
  have hθ : ∀ θ : ℝ, |θ| ≤ 1 → θ ^ 2 * (1 - θ ^ 2 / 3) ≤ Real.sin θ ^ 2 := by
    intro θ hθ1
    rcases lt_trichotomy θ 0 with hneg | rfl | hpos
    · have hpos' : 0 < -θ := neg_pos.mpr hneg
      have hle' : -θ ≤ 1 := by rwa [abs_of_neg hneg] at hθ1
      have hcube := Real.sin_gt_sub_cube hpos'
      have hnonneg : 0 ≤ -θ - (-θ) ^ 3 / 6 := by nlinarith [sq_nonneg θ]
      have hsq : (-θ - (-θ) ^ 3 / 6) ^ 2 ≤ Real.sin (-θ) ^ 2 :=
        pow_le_pow_left₀ hnonneg hcube.le 2
      rw [Real.sin_neg] at hsq
      nlinarith [sq_nonneg (θ ^ 3)]
    · simp
    · have hle' : θ ≤ 1 := by rwa [abs_of_pos hpos] at hθ1
      have hcube := Real.sin_gt_sub_cube hpos
      have hnonneg : 0 ≤ θ - θ ^ 3 / 6 := by nlinarith [sq_nonneg θ]
      have hsq : (θ - θ ^ 3 / 6) ^ 2 ≤ Real.sin θ ^ 2 :=
        pow_le_pow_left₀ hnonneg hcube.le 2
      nlinarith [sq_nonneg (θ ^ 3)]
  have hbase := hθ (k * d / 2) hsmall
  calc k ^ 2 * (1 - k ^ 2 * d ^ 2 / 12)
      = 4 * ((k * d / 2) ^ 2 * (1 - (k * d / 2) ^ 2 / 3)) / d ^ 2 := by
        field_simp [hd.ne']; ring
    _ ≤ 4 * Real.sin (k * d / 2) ^ 2 / d ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Small-wavenumber punctured-neighborhood asymptotic limit `e(kx, ky) / e_s(kx, ky) → 1`
as `(kx, ky) → (0, 0)` with `(kx, ky) ≠ (0, 0)` for `ν > 0`, `dx > 0`, `dy > 0`. -/
theorem tendsto_ksEigenvalue_div_asymptote {nu dx dy : ℝ}
    (hnu : 0 < nu) (hdx : 0 < dx) (hdy : 0 < dy) :
    Filter.Tendsto
      (fun p : ℝ × ℝ ↦ ksEigenvalue nu dx dy p.1 p.2 / ksEigenvalueAsymptote nu p.1 p.2)
      (nhdsWithin (0, 0) {(0, 0)}ᶜ) (nhds 1) := by
  let S : ℝ × ℝ → ℝ := fun p ↦
    4 * Real.sin (p.1 * dx / 2) ^ 2 / dx ^ 2 + 4 * Real.sin (p.2 * dy / 2) ^ 2 / dy ^ 2
  let Q : ℝ × ℝ → ℝ := fun p ↦ S p / (p.1 ^ 2 + p.2 ^ 2)
  let c : ℝ := max (dx ^ 2 / 12) (dy ^ 2 / 12)
  have hr2_pos : ∀ p : ℝ × ℝ, p ∈ ({(0, 0)}ᶜ : Set (ℝ × ℝ)) → 0 < p.1 ^ 2 + p.2 ^ 2 := by
    intro p hp0
    have hne : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
      by_contra h; push Not at h; exact hp0 (Prod.ext h.1 h.2)
    rcases hne with h1 | h2 <;> positivity
  have hbox : ∀ᶠ p : ℝ × ℝ in nhdsWithin (0, 0) {(0, 0)}ᶜ,
      |p.1 * dx / 2| < 1 ∧ |p.2 * dy / 2| < 1 := by
    refine nhdsWithin_le_nhds (Filter.Eventually.and ?_ ?_)
    · have hc : Continuous (fun p : ℝ × ℝ ↦ |p.1 * dx / 2|) := by fun_prop
      exact (hc.tendsto (0, 0)).eventually_lt tendsto_const_nhds (by simp)
    · have hc : Continuous (fun p : ℝ × ℝ ↦ |p.2 * dy / 2|) := by fun_prop
      exact (hc.tendsto (0, 0)).eventually_lt tendsto_const_nhds (by simp)
  have hlow_ev : ∀ᶠ p : ℝ × ℝ in nhdsWithin (0, 0) {(0, 0)}ᶜ,
      1 - c * (p.1 ^ 2 + p.2 ^ 2) ≤ Q p := by
    filter_upwards [hbox, self_mem_nhdsWithin] with p ⟨hx1, hy1⟩ hp0
    have hr2 := hr2_pos p hp0
    have hSx := four_sin_sq_div_sq_ge hdx hx1.le
    have hSy := four_sin_sq_div_sq_ge hdy hy1.le
    have hcx : dx ^ 2 / 12 ≤ c := le_max_left _ _
    have hcy : dy ^ 2 / 12 ≤ c := le_max_right _ _
    have h1 : p.1 ^ 2 * (1 - c * (p.1 ^ 2 + p.2 ^ 2)) ≤ p.1 ^ 2 * (1 - p.1 ^ 2 * dx ^ 2 / 12) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg p.1, sq_nonneg p.2]) (sq_nonneg p.1)
    have h2 : p.2 ^ 2 * (1 - c * (p.1 ^ 2 + p.2 ^ 2)) ≤ p.2 ^ 2 * (1 - p.2 ^ 2 * dy ^ 2 / 12) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg p.1, sq_nonneg p.2]) (sq_nonneg p.2)
    refine (le_div_iff₀ hr2).mpr ?_
    dsimp only [S]; linarith
  have hhigh_ev : ∀ᶠ p : ℝ × ℝ in nhdsWithin (0, 0) {(0, 0)}ᶜ, Q p ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with p hp0
    have hr2 := hr2_pos p hp0
    have hsin : ∀ k d : ℝ, 0 < d → 4 * Real.sin (k * d / 2) ^ 2 / d ^ 2 ≤ k ^ 2 := by
      intro k d hd
      have hsq : Real.sin (k * d / 2) ^ 2 ≤ (k * d / 2) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
      calc 4 * Real.sin (k * d / 2) ^ 2 / d ^ 2
          ≤ 4 * (k * d / 2) ^ 2 / d ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = k ^ 2 := by field_simp [hd.ne']; ring
    exact (div_le_one hr2).mpr (add_le_add (hsin p.1 dx hdx) (hsin p.2 dy hdy))
  have hlow_lim : Filter.Tendsto (fun p : ℝ × ℝ ↦ 1 - c * (p.1 ^ 2 + p.2 ^ 2))
      (nhdsWithin (0, 0) {(0, 0)}ᶜ) (nhds 1) := by
    have hc : Continuous (fun p : ℝ × ℝ ↦ 1 - c * (p.1 ^ 2 + p.2 ^ 2)) := by fun_prop
    simpa using (hc.tendsto (0, 0)).mono_left nhdsWithin_le_nhds
  have hQ : Filter.Tendsto Q (nhdsWithin (0, 0) {(0, 0)}ᶜ) (nhds 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds hlow_ev hhigh_ev
  have hQ2 : Filter.Tendsto (fun p : ℝ × ℝ ↦ Q p ^ 2)
      (nhdsWithin (0, 0) {(0, 0)}ᶜ) (nhds 1) := by
    simpa using hQ.pow 2
  refine hQ2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp0
  have hr2 := (hr2_pos p hp0).ne'
  dsimp only [Q, S]
  rw [ksEigenvalue_eq_sq, ksEigenvalueAsymptote_apply, div_pow]
  field_simp [hnu.ne', hr2]

/-- Initializing the damping spectrum at `(2 / 3) * e_s(kx, ky)` provides a conservative
upper bound on the second-order stability threshold `(2 / 3) * e(kx, ky)` across all modes. -/
theorem ks_initial_damping_sufficient {nu dx dy : ℝ}
    (hnu : 0 ≤ nu) (hdx : 0 < dx) (hdy : 0 < dy) (kx ky : ℝ) :
    (2 / 3 : ℝ) * ksEigenvalue nu dx dy kx ky ≤
      (2 / 3 : ℝ) * ksEigenvalueAsymptote nu kx ky := by
  linarith [ksEigenvalue_le_asymptote hnu hdx hdy kx ky]

/-- Any mode lying below the asymptotic explicit stability boundary
`ksEigenvalueAsymptote nu kx ky < 2 / dt` also satisfies the exact discrete explicit
stability bound `ksEigenvalue nu dx dy kx ky < 2 / dt`. -/
theorem ks_explicit_cutoff_of_asymptote {nu dx dy dt kx ky : ℝ}
    (hnu : 0 ≤ nu) (hdx : 0 < dx) (hdy : 0 < dy)
    (hcut : ksEigenvalueAsymptote nu kx ky < 2 / dt) :
    ksEigenvalue nu dx dy kx ky < 2 / dt :=
  lt_of_le_of_lt (ksEigenvalue_le_asymptote hnu hdx hdy kx ky) hcut

end StabilityBounds

section BilinearInterpolation

/-- Diamond 4-neighbor bilinear interpolation
`Ē(jx, jy) = (1 / 4) * (E(jx, jy - 1) + E(jx + 1, jy) + E(jx, jy + 1) + E(jx - 1, jy))`
used for 2D error estimation. -/
@[expose] noncomputable def bilinearDiamond2D {Nx Ny : ℕ} (E : ZMod Nx → ZMod Ny → ℝ)
    (jx : ZMod Nx) (jy : ZMod Ny) : ℝ :=
  (1 / 4 : ℝ) * (E jx (jy - 1) + E (jx + 1) jy + E jx (jy + 1) + E (jx - 1) jy)

@[simp]
theorem bilinearDiamond2D_apply {Nx Ny : ℕ} (E : ZMod Nx → ZMod Ny → ℝ)
    (jx : ZMod Nx) (jy : ZMod Ny) :
    bilinearDiamond2D E jx jy =
      (1 / 4 : ℝ) * (E jx (jy - 1) + E (jx + 1) jy + E jx (jy + 1) + E (jx - 1) jy) :=
  rfl

/-- Diagonal 4-neighbor bilinear interpolation
`(1 / 4) * (E(jx + 1, jy - 1) + E(jx + 1, jy + 1) + E(jx - 1, jy + 1) + E(jx - 1, jy - 1))`. -/
@[expose] noncomputable def bilinearDiagonal2D {Nx Ny : ℕ} (E : ZMod Nx → ZMod Ny → ℝ)
    (jx : ZMod Nx) (jy : ZMod Ny) : ℝ :=
  (1 / 4 : ℝ) *
    (E (jx + 1) (jy - 1) + E (jx + 1) (jy + 1) + E (jx - 1) (jy + 1) + E (jx - 1) (jy - 1))

@[simp]
theorem bilinearDiagonal2D_apply {Nx Ny : ℕ} (E : ZMod Nx → ZMod Ny → ℝ)
    (jx : ZMod Nx) (jy : ZMod Ny) :
    bilinearDiagonal2D E jx jy =
      (1 / 4 : ℝ) *
        (E (jx + 1) (jy - 1) + E (jx + 1) (jy + 1) +
          E (jx - 1) (jy + 1) + E (jx - 1) (jy - 1)) :=
  rfl

/-- Diamond bilinear interpolation reproduces affine functions `a * x + b * y + c`
sampled on the 3×3 stencil centered at `(jx, jy)`. -/
theorem bilinearDiamond2D_affine {Nx Ny : ℕ} (E : ZMod Nx → ZMod Ny → ℝ)
    (jx : ZMod Nx) (jy : ZMod Ny) (a b c x y dx dy : ℝ)
    (hE : ∀ sx sy : ℤ, |sx| ≤ 1 → |sy| ≤ 1 →
      E (jx + sx) (jy + sy) = a * (x + (sx : ℝ) * dx) + b * (y + (sy : ℝ) * dy) + c) :
    bilinearDiamond2D E jx jy = a * x + b * y + c := by
  have h1 := hE 0 (-1) (by norm_num) (by norm_num)
  have h2 := hE 1 0 (by norm_num) (by norm_num)
  have h3 := hE 0 1 (by norm_num) (by norm_num)
  have h4 := hE (-1) 0 (by norm_num) (by norm_num)
  simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, add_zero, ← sub_eq_add_neg] at h1 h2 h3 h4
  rw [bilinearDiamond2D_apply, h1, h2, h3, h4]; ring

/-- Diagonal bilinear interpolation reproduces affine functions `a * x + b * y + c`
sampled on the 3×3 stencil centered at `(jx, jy)`. -/
theorem bilinearDiagonal2D_affine {Nx Ny : ℕ} (E : ZMod Nx → ZMod Ny → ℝ)
    (jx : ZMod Nx) (jy : ZMod Ny) (a b c x y dx dy : ℝ)
    (hE : ∀ sx sy : ℤ, |sx| ≤ 1 → |sy| ≤ 1 →
      E (jx + sx) (jy + sy) = a * (x + (sx : ℝ) * dx) + b * (y + (sy : ℝ) * dy) + c) :
    bilinearDiagonal2D E jx jy = a * x + b * y + c := by
  have h1 := hE 1 (-1) (by norm_num) (by norm_num)
  have h2 := hE 1 1 (by norm_num) (by norm_num)
  have h3 := hE (-1) 1 (by norm_num) (by norm_num)
  have h4 := hE (-1) (-1) (by norm_num) (by norm_num)
  simp only [Int.cast_one, Int.cast_neg, ← sub_eq_add_neg] at h1 h2 h3 h4
  rw [bilinearDiagonal2D_apply, h1, h2, h3, h4]; ring

private lemma zmod_add_one_val_mod_two {N : ℕ} (hN : Even N) (j : ZMod N) :
    (j + 1).val % 2 = (j.val + 1) % 2 := by
  cases N with
  | zero =>
    let jz : ℤ := j
    change Int.natAbs (jz + 1) % 2 = (Int.natAbs jz + 1) % 2; omega
  | succ n =>
    rw [ZMod.val_add, ZMod.val_one'' (by have := even_iff_two_dvd.mp hN; omega)]
    exact Nat.mod_mod_of_dvd (j.val + 1) (even_iff_two_dvd.mp hN)

private lemma zmod_sub_one_val_mod_two {N : ℕ} (hN : Even N) (j : ZMod N) :
    (j - 1).val % 2 = (j.val + 1) % 2 := by
  have h := zmod_add_one_val_mod_two hN (j - 1); rw [sub_add_cancel] at h; omega

private lemma zmod_diag_parity {Nx Ny : ℕ} (hNx : Even Nx) (hNy : Even Ny)
    (jx : ZMod Nx) (jy : ZMod Ny) :
    ((jx + 1).val + (jy - 1).val) % 2 = (jx.val + jy.val) % 2 ∧
    ((jx + 1).val + (jy + 1).val) % 2 = (jx.val + jy.val) % 2 ∧
    ((jx - 1).val + (jy + 1).val) % 2 = (jx.val + jy.val) % 2 ∧
    ((jx - 1).val + (jy - 1).val) % 2 = (jx.val + jy.val) % 2 := by
  have hxp := zmod_add_one_val_mod_two hNx jx; have hxm := zmod_sub_one_val_mod_two hNx jx
  have hyp := zmod_add_one_val_mod_two hNy jy; have hym := zmod_sub_one_val_mod_two hNy jy
  omega

private lemma zmod_diamond_parity {Nx Ny : ℕ} (hNx : Even Nx) (hNy : Even Ny)
    (jx : ZMod Nx) (jy : ZMod Ny) :
    (jx.val + (jy - 1).val) % 2 = (jx.val + jy.val + 1) % 2 ∧
    ((jx + 1).val + jy.val) % 2 = (jx.val + jy.val + 1) % 2 ∧
    (jx.val + (jy + 1).val) % 2 = (jx.val + jy.val + 1) % 2 ∧
    ((jx - 1).val + jy.val) % 2 = (jx.val + jy.val + 1) % 2 := by
  have hxp := zmod_add_one_val_mod_two hNx jx; have hxm := zmod_sub_one_val_mod_two hNx jx
  have hyp := zmod_add_one_val_mod_two hNy jy; have hym := zmod_sub_one_val_mod_two hNy jy
  omega

/-- **Parity decoupling of diagonal bilinear interpolation**: when `Nx` and `Ny` are even,
`bilinearDiagonal2D E jx jy` depends exclusively on nodes `(ix, iy)` in the same parity
sublattice `(ix.val + iy.val) % 2 = (jx.val + jy.val) % 2`. -/
theorem bilinearDiagonal2D_parity_decoupled {Nx Ny : ℕ} (hNx : Even Nx) (hNy : Even Ny)
    (E₁ E₂ : ZMod Nx → ZMod Ny → ℝ) (jx : ZMod Nx) (jy : ZMod Ny)
    (hpar : ∀ ix iy, (ix.val + iy.val) % 2 = (jx.val + jy.val) % 2 → E₁ ix iy = E₂ ix iy) :
    bilinearDiagonal2D E₁ jx jy = bilinearDiagonal2D E₂ jx jy := by
  obtain ⟨h1, h2, h3, h4⟩ := zmod_diag_parity hNx hNy jx jy
  rw [bilinearDiagonal2D_apply, bilinearDiagonal2D_apply,
    hpar _ _ h1, hpar _ _ h2, hpar _ _ h3, hpar _ _ h4]

/-- Grid-scale alternating checkerboard mode `(-1)^(ix.val + iy.val)` on `ZMod Nx × ZMod Ny`. -/
@[expose] def ksCheckerboard {Nx Ny : ℕ} (ix : ZMod Nx) (iy : ZMod Ny) : ℝ :=
  (-1 : ℝ) ^ (ix.val + iy.val)

@[simp]
theorem ksCheckerboard_apply {Nx Ny : ℕ} (ix : ZMod Nx) (iy : ZMod Ny) :
    ksCheckerboard ix iy = (-1 : ℝ) ^ (ix.val + iy.val) :=
  rfl

private lemma neg_one_pow_eq_of_mod_two_eq {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, h]
  simp [pow_add, pow_mul]

/-- Diagonal bilinear interpolation reproduces the alternating checkerboard mode exactly,
leaving zero interpolation residual `E - Ē_diag = 0` on alternating grid-scale noise. -/
theorem sub_bilinearDiagonal2D_checkerboard {Nx Ny : ℕ} (hNx : Even Nx) (hNy : Even Ny)
    (jx : ZMod Nx) (jy : ZMod Ny) :
    ksCheckerboard jx jy - bilinearDiagonal2D ksCheckerboard jx jy = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := zmod_diag_parity hNx hNy jx jy
  simp only [bilinearDiagonal2D_apply, ksCheckerboard_apply,
    neg_one_pow_eq_of_mod_two_eq h1, neg_one_pow_eq_of_mod_two_eq h2,
    neg_one_pow_eq_of_mod_two_eq h3, neg_one_pow_eq_of_mod_two_eq h4]
  ring

/-- Diamond bilinear interpolation inverts the sign of the alternating checkerboard mode,
producing a non-zero interpolation residual `E - Ē = 2 * E ≠ 0` that detects grid-scale
checkerboard instability. -/
theorem sub_bilinearDiamond2D_checkerboard {Nx Ny : ℕ} (hNx : Even Nx) (hNy : Even Ny)
    (jx : ZMod Nx) (jy : ZMod Ny) :
    ksCheckerboard jx jy - bilinearDiamond2D ksCheckerboard jx jy =
      2 * ksCheckerboard jx jy ∧
      ksCheckerboard jx jy - bilinearDiamond2D ksCheckerboard jx jy ≠ 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := zmod_diamond_parity hNx hNy jx jy
  have hres : ksCheckerboard jx jy - bilinearDiamond2D ksCheckerboard jx jy =
      2 * ksCheckerboard jx jy := by
    simp only [bilinearDiamond2D_apply, ksCheckerboard_apply,
      neg_one_pow_eq_of_mod_two_eq h1, neg_one_pow_eq_of_mod_two_eq h2,
      neg_one_pow_eq_of_mod_two_eq h3, neg_one_pow_eq_of_mod_two_eq h4, pow_succ]
    ring
  refine ⟨hres, ?_⟩
  rw [hres, ksCheckerboard_apply]; positivity

/-- Complex-valued diamond 4-neighbor bilinear interpolation
`Ē(jx, jy) = (1 / 4) * (E(jx, jy - 1) + E(jx + 1, jy) + E(jx, jy + 1) + E(jx - 1, jy))`
on `ZMod Nx × ZMod Ny`. -/
@[expose] noncomputable def bilinearDiamond2DComplex {Nx Ny : ℕ} (E : ZMod Nx → ZMod Ny → ℂ)
    (jx : ZMod Nx) (jy : ZMod Ny) : ℂ :=
  (1 / 4 : ℂ) * (E jx (jy - 1) + E (jx + 1) jy + E jx (jy + 1) + E (jx - 1) jy)

@[simp]
theorem bilinearDiamond2DComplex_apply {Nx Ny : ℕ} (E : ZMod Nx → ZMod Ny → ℂ)
    (jx : ZMod Nx) (jy : ZMod Ny) :
    bilinearDiamond2DComplex E jx jy =
      (1 / 4 : ℂ) * (E jx (jy - 1) + E (jx + 1) jy + E jx (jy + 1) + E (jx - 1) jy) :=
  rfl

/-- Complex-valued diagonal 4-neighbor bilinear interpolation
`(1 / 4) * (E(jx + 1, jy - 1) + E(jx + 1, jy + 1) + E(jx - 1, jy + 1) + E(jx - 1, jy - 1))`
on `ZMod Nx × ZMod Ny`. -/
@[expose] noncomputable def bilinearDiagonal2DComplex {Nx Ny : ℕ} (E : ZMod Nx → ZMod Ny → ℂ)
    (jx : ZMod Nx) (jy : ZMod Ny) : ℂ :=
  (1 / 4 : ℂ) *
    (E (jx + 1) (jy - 1) + E (jx + 1) (jy + 1) + E (jx - 1) (jy + 1) + E (jx - 1) (jy - 1))

@[simp]
theorem bilinearDiagonal2DComplex_apply {Nx Ny : ℕ} (E : ZMod Nx → ZMod Ny → ℂ)
    (jx : ZMod Nx) (jy : ZMod Ny) :
    bilinearDiagonal2DComplex E jx jy =
      (1 / 4 : ℂ) *
        (E (jx + 1) (jy - 1) + E (jx + 1) (jy + 1) +
          E (jx - 1) (jy + 1) + E (jx - 1) (jy - 1)) :=
  rfl

/-- On a periodic 2D grid `ZMod Nx × ZMod Ny` (`[NeZero Nx]`, `[NeZero Ny]`) with
`dx = 2 * π / Nx` and `dy = 2 * π / Ny`, the interpolation residual `u - Ē_diamond(u)` on a 2D
Fourier mode `u(ix, iy) = exp(i * (kx * ix.val * dx + ky * iy.val * dy))` has exact symbol
`sin^2(kx * dx / 2) + sin^2(ky * dy / 2)`. -/
theorem sub_bilinearDiamond2DComplex_fourier_mode {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (kx ky : ℤ) (jx : ZMod Nx) (jy : ZMod Ny) :
    let dx := 2 * Real.pi / (Nx : ℝ); let dy := 2 * Real.pi / (Ny : ℝ)
    let u : ZMod Nx → ZMod Ny → ℂ := fun ix iy ↦
      Complex.exp (Complex.I * ((kx : ℂ) * (ix.val : ℂ) * (dx : ℂ) +
        (ky : ℂ) * (iy.val : ℂ) * (dy : ℂ)))
    u jx jy - bilinearDiamond2DComplex u jx jy =
      ((Real.sin ((kx : ℝ) * dx / 2) ^ 2 + Real.sin ((ky : ℝ) * dy / 2) ^ 2 : ℝ) : ℂ) *
        u jx jy := by
  intro dx dy u
  change ksFourierMode kx ky jx jy - bilinearDiamond2DComplex (ksFourierMode kx ky) jx jy =
    ((Real.sin ((kx : ℝ) * dx / 2) ^ 2 + Real.sin ((ky : ℝ) * dy / 2) ^ 2 : ℝ) : ℂ) *
      ksFourierMode kx ky jx jy
  have hsum : ksFourierMode kx ky jx (jy - 1) + ksFourierMode kx ky (jx + 1) jy +
      ksFourierMode kx ky jx (jy + 1) + ksFourierMode kx ky (jx - 1) jy =
      (2 * Complex.cos ((kx : ℂ) * (dx : ℂ)) + 2 * Complex.cos ((ky : ℂ) * (dy : ℂ))) *
        ksFourierMode kx ky jx jy := by
    rw [ksFourierMode_add_x, ksFourierMode_sub_x, ksFourierMode_add_y, ksFourierMode_sub_y]
    linear_combination (ksFourierMode kx ky jx jy) *
      (exp_I_add_exp_neg_I ((kx : ℂ) * (dx : ℂ)) + exp_I_add_exp_neg_I ((ky : ℂ) * (dy : ℂ)))
  have htrig : (1 - (Real.cos ((kx : ℝ) * dx) + Real.cos ((ky : ℝ) * dy)) / 2 : ℝ) =
      Real.sin ((kx : ℝ) * dx / 2) ^ 2 + Real.sin ((ky : ℝ) * dy / 2) ^ 2 := by
    have hx := two_cos_sub_one_eq_neg_four_sin_sq ((kx : ℝ) * dx)
    have hy := two_cos_sub_one_eq_neg_four_sin_sq ((ky : ℝ) * dy)
    linarith
  rw [bilinearDiamond2DComplex_apply, hsum, ← htrig]
  push_cast
  ring

/-- On a periodic 2D grid `ZMod Nx × ZMod Ny` (`[NeZero Nx]`, `[NeZero Ny]`) with
`dx = 2 * π / Nx` and `dy = 2 * π / Ny`, the interpolation residual `u - Ē_diag(u)` on a 2D
Fourier mode `u(ix, iy) = exp(i * (kx * ix.val * dx + ky * iy.val * dy))` has exact symbol
`1 - cos(kx * dx) * cos(ky * dy)`. -/
theorem sub_bilinearDiagonal2DComplex_fourier_mode {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (kx ky : ℤ) (jx : ZMod Nx) (jy : ZMod Ny) :
    let dx := 2 * Real.pi / (Nx : ℝ); let dy := 2 * Real.pi / (Ny : ℝ)
    let u : ZMod Nx → ZMod Ny → ℂ := fun ix iy ↦
      Complex.exp (Complex.I * ((kx : ℂ) * (ix.val : ℂ) * (dx : ℂ) +
        (ky : ℂ) * (iy.val : ℂ) * (dy : ℂ)))
    u jx jy - bilinearDiagonal2DComplex u jx jy =
      ((1 - Real.cos ((kx : ℝ) * dx) * Real.cos ((ky : ℝ) * dy) : ℝ) : ℂ) * u jx jy := by
  intro dx dy u
  change ksFourierMode kx ky jx jy - bilinearDiagonal2DComplex (ksFourierMode kx ky) jx jy =
    ((1 - Real.cos ((kx : ℝ) * dx) * Real.cos ((ky : ℝ) * dy) : ℝ) : ℂ) *
      ksFourierMode kx ky jx jy
  set ex : ℂ := Complex.exp (((kx : ℂ) * (dx : ℂ)) * Complex.I)
  set enx : ℂ := Complex.exp (-(((kx : ℂ) * (dx : ℂ)) * Complex.I))
  set ey : ℂ := Complex.exp (((ky : ℂ) * (dy : ℂ)) * Complex.I)
  set eny : ℂ := Complex.exp (-(((ky : ℂ) * (dy : ℂ)) * Complex.I))
  have hpm : ksFourierMode kx ky (jx + 1) (jy - 1) = ksFourierMode kx ky jx jy * ex * eny := by
    simpa [dx, dy, ex, eny, sub_eq_add_neg] using ksFourierMode_shift_xy kx ky 1 (-1) jx jy
  have hpp : ksFourierMode kx ky (jx + 1) (jy + 1) = ksFourierMode kx ky jx jy * ex * ey := by
    simpa [dx, dy, ex, ey, sub_eq_add_neg] using ksFourierMode_shift_xy kx ky 1 1 jx jy
  have hmp : ksFourierMode kx ky (jx - 1) (jy + 1) = ksFourierMode kx ky jx jy * enx * ey := by
    simpa [dx, dy, enx, ey, sub_eq_add_neg] using ksFourierMode_shift_xy kx ky (-1) 1 jx jy
  have hmm : ksFourierMode kx ky (jx - 1) (jy - 1) = ksFourierMode kx ky jx jy * enx * eny := by
    simpa [dx, dy, enx, eny, sub_eq_add_neg] using ksFourierMode_shift_xy kx ky (-1) (-1) jx jy
  have hprod : (ex + enx) * (ey + eny) =
      4 * Complex.cos ((kx : ℂ) * (dx : ℂ)) * Complex.cos ((ky : ℂ) * (dy : ℂ)) := by
    rw [exp_I_add_exp_neg_I ((kx : ℂ) * (dx : ℂ)), exp_I_add_exp_neg_I ((ky : ℂ) * (dy : ℂ))]
    ring
  rw [bilinearDiagonal2DComplex_apply, hpm, hpp, hmp, hmm]
  have hfact : ksFourierMode kx ky jx jy * ex * eny + ksFourierMode kx ky jx jy * ex * ey +
      ksFourierMode kx ky jx jy * enx * ey + ksFourierMode kx ky jx jy * enx * eny =
      ksFourierMode kx ky jx jy * ((ex + enx) * (ey + eny)) := by ring
  rw [hfact, hprod]
  push_cast
  ring

/-- At the 2D Nyquist mode `(kx, ky) = (Mx, My)` on an even grid `(Nx, Ny) = (2 * Mx, 2 * My)`
(`Mx, My ≥ 1`), the diamond residual gain equals `2` whereas the diagonal residual gain vanishes
(`0`). -/
theorem bilinearDiamond2D_gain_nyquist {Mx My : ℕ} (hMx : 1 ≤ Mx) (hMy : 1 ≤ My) :
    let dx := 2 * Real.pi / ((2 * Mx : ℕ) : ℝ)
    let dy := 2 * Real.pi / ((2 * My : ℕ) : ℝ)
    Real.sin ((Mx : ℝ) * dx / 2) ^ 2 + Real.sin ((My : ℝ) * dy / 2) ^ 2 = 2 ∧
      1 - Real.cos ((Mx : ℝ) * dx) * Real.cos ((My : ℝ) * dy) = 0 := by
  intro dx dy
  have hMx0 : (Mx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hMy0 : (My : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hargx : (Mx : ℝ) * dx = Real.pi := by
    dsimp only [dx]; push_cast; field_simp [hMx0]
  have hargy : (My : ℝ) * dy = Real.pi := by
    dsimp only [dy]; push_cast; field_simp [hMy0]
  rw [hargx, hargy, Real.sin_pi_div_two, Real.cos_pi]
  norm_num

/-- Upper bound `sin^2(θx) + sin^2(θy) ≤ θx^2 + θy^2` showing `O(|k|^2)` suppression of
resolved low-wavenumber modes by the diamond bilinear interpolation residual. -/
theorem bilinearDiamond2D_gain_le (θx θy : ℝ) :
    Real.sin θx ^ 2 + Real.sin θy ^ 2 ≤ θx ^ 2 + θy ^ 2 := by
  have hx : Real.sin θx ^ 2 ≤ θx ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  have hy : Real.sin θy ^ 2 ≤ θy ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  exact add_le_add hx hy

end BilinearInterpolation

end Papers.arxiv_2207_10646
