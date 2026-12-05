module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Chertock, Shaoshuai Chu, Michael
   Herty, Alexander Kurganov, Maria Lukacova-Medvidova, "Local Characteristic Decomposition
   Based Central-Upwind Scheme", arXiv:2206.08803, https://arxiv.org/abs/2206.08803, DOI:
   https://doi.org/10.1016/j.jcp.2022.111718. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2206_08803.CentralUpwind2D

/-!
# $y$-Direction LCD Matrices and Reconstruction for the 2-D Euler Equations

Formalization of the $y$-direction eigenstructure, interface-averaged states, and North/South
local characteristic decomposition (LCD) piecewise linear interface reconstructions at
$(x_j, y_{k+1/2})$ from Appendix B (`\label{appb}`, lines `966`–`968`) of Chertock, Chu, Herty,
Kurganov, and Lukáčová-Medviďová (`arXiv:2206.08803`).

## Main declarations

- `Papers.arxiv_2206_08803.eulerYRightEig2D`, `Papers.arxiv_2206_08803.eulerYRightEig2D_def`,
  `Papers.arxiv_2206_08803.eulerYRightEig2D_apply`,
  `Papers.arxiv_2206_08803.eulerYInverse2D`, `Papers.arxiv_2206_08803.eulerYInverse2D_def`,
  `Papers.arxiv_2206_08803.eulerYInverse2D_mul_eulerYRightEig2D`,
  `Papers.arxiv_2206_08803.eulerYRightEig2D_mul_eulerYInverse2D`: explicit $y$-direction
  right eigenvector matrix $R_{j,k+1/2}$, explicit closed-form inverse $R^{-1}_{j,k+1/2}$,
  definitional/entrywise API lemmas, and two-sided inverse identities
  $R^{-1}_{j,k+1/2} R_{j,k+1/2} = I_4$ and $R_{j,k+1/2} R^{-1}_{j,k+1/2} = I_4$.
- `Papers.arxiv_2206_08803.eulerAvgRho2DY`, `Papers.arxiv_2206_08803.eulerAvgVelX2DY`,
  `Papers.arxiv_2206_08803.eulerAvgVelY2DY`, `Papers.arxiv_2206_08803.eulerAvgPress2DY`,
  `Papers.arxiv_2206_08803.eulerAvgPress2DY_def`,
  `Papers.arxiv_2206_08803.eulerAvgEnergy2DY`,
  `Papers.arxiv_2206_08803.eulerAvgEnthalpy2DY`,
  `Papers.arxiv_2206_08803.eulerAvgSoundSpeed2DY`,
  `Papers.arxiv_2206_08803.eulerAvgSoundSpeed2DY_def`: symmetric $y$-direction interface
  averages $(\hat{\rho}, \hat{u}, \hat{v}, \hat{p}, \hat{E}, \hat{H}, \hat{c})$ across
  $(x_j, y_{k+1/2})$ and their definitional API lemmas.
- `Papers.arxiv_2206_08803.eulerAvgYEig2D_inv`,
  `Papers.arxiv_2206_08803.eulerLcdStateNorth2D`,
  `Papers.arxiv_2206_08803.eulerLcdStateSouth2D`,
  `Papers.arxiv_2206_08803.eulerLcdStateNorth2D_const`,
  `Papers.arxiv_2206_08803.eulerLcdStateSouth2D_const`,
  `Papers.arxiv_2206_08803.eulerLcdStateNorth2D_affine`,
  `Papers.arxiv_2206_08803.eulerLcdStateSouth2D_affine`: two-sided invertibility of the
  interface-averaged $y$-eigenvector matrices and 2-D Euler LCD North/South reconstructions with
  constant-state preservation and second-order affine profile exactness.

## Source correspondence

- `Chertock-Chu-Herty-Kurganov-Lukacova.tex` (`\label{appb}`,
  lines `966`–`968`, symmetric $y$-direction counterpart of lines `985`–`1036`):
  - $y$-eigenvector matrices $R_{j,k+1/2}$ and $R^{-1}_{j,k+1/2}$: `eulerYRightEig2D`,
    `eulerYRightEig2D_def`, `eulerYRightEig2D_apply`, `eulerYInverse2D`, `eulerYInverse2D_def`,
    `eulerYInverse2D_mul_eulerYRightEig2D`, `eulerYRightEig2D_mul_eulerYInverse2D`.
  - Interface averages across $(x_j, y_{k+1/2})$: `eulerAvgRho2DY`, `eulerAvgVelX2DY`,
    `eulerAvgVelY2DY`, `eulerAvgPress2DY`, `eulerAvgPress2DY_def`, `eulerAvgEnergy2DY`,
    `eulerAvgEnthalpy2DY`, `eulerAvgSoundSpeed2DY`, `eulerAvgSoundSpeed2DY_def`.
  - 2-D LCD North/South interface reconstructions $\mathbf{U}^{\mathrm{N}}_{j,k}$ and
    $\mathbf{U}^{\mathrm{S}}_{j,k+1}$: `eulerLcdStateNorth2D`, `eulerLcdStateSouth2D`,
    `eulerLcdStateNorth2D_const`, `eulerLcdStateSouth2D_const`, `eulerLcdStateNorth2D_affine`,
    `eulerLcdStateSouth2D_affine`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_08803

open NumericalAnalysis.FiniteVolume

section EulerEigenvectors2DY

/-- Right eigenvector matrix $R_{j,k+1/2}$ for the 2-D Euler $y$-Jacobian $\widehat{B}_{j,k+1/2}$.
-/
noncomputable def eulerYRightEig2D (u v H c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 0, 2 => 1
    | 0, 3 => 1
    | 1, 0 => u
    | 1, 1 => 1
    | 1, 2 => u
    | 1, 3 => u
    | 2, 0 => v - c
    | 2, 1 => 0
    | 2, 2 => v
    | 2, 3 => v + c
    | 3, 0 => H - v * c
    | 3, 1 => u
    | 3, 2 => (u ^ 2 + v ^ 2) / 2
    | 3, 3 => H + v * c

theorem eulerYRightEig2D_def (u v H c : ℝ) :
    eulerYRightEig2D u v H c =
      Matrix.of fun i j : Fin 4 ↦
        match i, j with
        | 0, 0 => 1
        | 0, 1 => 0
        | 0, 2 => 1
        | 0, 3 => 1
        | 1, 0 => u
        | 1, 1 => 1
        | 1, 2 => u
        | 1, 3 => u
        | 2, 0 => v - c
        | 2, 1 => 0
        | 2, 2 => v
        | 2, 3 => v + c
        | 3, 0 => H - v * c
        | 3, 1 => u
        | 3, 2 => (u ^ 2 + v ^ 2) / 2
        | 3, 3 => H + v * c := rfl

@[simp, grind =]
theorem eulerYRightEig2D_apply (u v H c : ℝ) (i j : Fin 4) :
    eulerYRightEig2D u v H c i j =
      match i, j with
      | 0, 0 => 1
      | 0, 1 => 0
      | 0, 2 => 1
      | 0, 3 => 1
      | 1, 0 => u
      | 1, 1 => 1
      | 1, 2 => u
      | 1, 3 => u
      | 2, 0 => v - c
      | 2, 1 => 0
      | 2, 2 => v
      | 2, 3 => v + c
      | 3, 0 => H - v * c
      | 3, 1 => u
      | 3, 2 => (u ^ 2 + v ^ 2) / 2
      | 3, 3 => H + v * c := rfl

/-- Explicit left eigenvector (inverse) matrix $R^{-1}_{j,k+1/2}$ for the 2-D Euler $y$-Jacobian
with $\hat{\phi} = 2\hat{H} - \hat{u}^2 - \hat{v}^2$. -/
noncomputable def eulerYInverse2D (u v H c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let phi := 2 * H - u ^ 2 - v ^ 2
  (1 / phi) • Matrix.of fun i j : Fin 4 ↦
    match i, j with
    | 0, 0 => (u ^ 2 + v ^ 2) / 2 + v * phi / (2 * c)
    | 0, 1 => -u
    | 0, 2 => -v - phi / (2 * c)
    | 0, 3 => 1
    | 1, 0 => -(u * phi)
    | 1, 1 => phi
    | 1, 2 => 0
    | 1, 3 => 0
    | 2, 0 => 2 * phi - 2 * H
    | 2, 1 => 2 * u
    | 2, 2 => 2 * v
    | 2, 3 => -2
    | 3, 0 => (u ^ 2 + v ^ 2) / 2 - v * phi / (2 * c)
    | 3, 1 => -u
    | 3, 2 => -v + phi / (2 * c)
    | 3, 3 => 1

theorem eulerYInverse2D_def (u v H c : ℝ) :
    eulerYInverse2D u v H c =
      let phi := 2 * H - u ^ 2 - v ^ 2
      (1 / phi) • Matrix.of fun i j : Fin 4 ↦
        match i, j with
        | 0, 0 => (u ^ 2 + v ^ 2) / 2 + v * phi / (2 * c)
        | 0, 1 => -u
        | 0, 2 => -v - phi / (2 * c)
        | 0, 3 => 1
        | 1, 0 => -(u * phi)
        | 1, 1 => phi
        | 1, 2 => 0
        | 1, 3 => 0
        | 2, 0 => 2 * phi - 2 * H
        | 2, 1 => 2 * u
        | 2, 2 => 2 * v
        | 2, 3 => -2
        | 3, 0 => (u ^ 2 + v ^ 2) / 2 - v * phi / (2 * c)
        | 3, 1 => -u
        | 3, 2 => -v + phi / (2 * c)
        | 3, 3 => 1 := rfl

/-- Left inverse identity $R_{j,k+1/2}^{-1} R_{j,k+1/2} = I_4$ for the 2-D Euler $y$-eigenvector
matrices whenever $\phi = 2H - u^2 - v^2 \neq 0$ and $c \neq 0$. -/
theorem eulerYInverse2D_mul_eulerYRightEig2D {u v H c : ℝ}
    (hphi : 2 * H - u ^ 2 - v ^ 2 ≠ 0) (hc : c ≠ 0) :
    eulerYInverse2D u v H c * eulerYRightEig2D u v H c = 1 := by
  have hphi' : H * 2 - u ^ 2 - v ^ 2 ≠ 0 := fun h ↦ hphi (by linarith)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [eulerYInverse2D, eulerYRightEig2D, Matrix.smul_apply,
      Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.one_apply, smul_eq_mul] <;>
    norm_num <;>
    field_simp [hphi, hphi', hc] <;>
    ring

/-- Right inverse identity $R_{j,k+1/2} R_{j,k+1/2}^{-1} = I_4$ for the 2-D Euler $y$-eigenvector
matrices whenever $\phi = 2H - u^2 - v^2 \neq 0$ and $c \neq 0$. -/
theorem eulerYRightEig2D_mul_eulerYInverse2D {u v H c : ℝ}
    (hphi : 2 * H - u ^ 2 - v ^ 2 ≠ 0) (hc : c ≠ 0) :
    eulerYRightEig2D u v H c * eulerYInverse2D u v H c = 1 := by
  have hphi' : H * 2 - u ^ 2 - v ^ 2 ≠ 0 := fun h ↦ hphi (by linarith)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [eulerYInverse2D, eulerYRightEig2D, Matrix.smul_apply,
      Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.one_apply, smul_eq_mul] <;>
    norm_num <;>
    field_simp [hphi, hphi', hc] <;>
    ring

end EulerEigenvectors2DY

section EulerAveragesAndReconstruction2DY

/-- Interface-averaged density $\hat{\rho} = \frac{\overline{\rho}_{j,k} +
\overline{\rho}_{j,k+1}}{2}$ across $(x_j, y_{k+1/2})$. -/
noncomputable def eulerAvgRho2DY (UB UT : Fin 4 → ℝ) : ℝ :=
  (UB 0 + UT 0) / 2

/-- Interface-averaged $x$-velocity $\hat{u} = \frac{u_{j,k} + u_{j,k+1}}{2}$ across
$(x_j, y_{k+1/2})$. -/
noncomputable def eulerAvgVelX2DY (UB UT : Fin 4 → ℝ) : ℝ :=
  (UB 1 / UB 0 + UT 1 / UT 0) / 2

/-- Interface-averaged $y$-velocity $\hat{v} = \frac{v_{j,k} + v_{j,k+1}}{2}$ across
$(x_j, y_{k+1/2})$. -/
noncomputable def eulerAvgVelY2DY (UB UT : Fin 4 → ℝ) : ℝ :=
  (UB 2 / UB 0 + UT 2 / UT 0) / 2

/-- Interface-averaged pressure $\hat{p} = \frac{p_{j,k} + p_{j,k+1}}{2}$ across
$(x_j, y_{k+1/2})$. -/
noncomputable def eulerAvgPress2DY (γ : ℝ) (UB UT : Fin 4 → ℝ) : ℝ :=
  let pB := (γ - 1) * (UB 3 - (1 / 2 : ℝ) * UB 0 * ((UB 1 / UB 0) ^ 2 + (UB 2 / UB 0) ^ 2))
  let pT := (γ - 1) * (UT 3 - (1 / 2 : ℝ) * UT 0 * ((UT 1 / UT 0) ^ 2 + (UT 2 / UT 0) ^ 2))
  (pB + pT) / 2

/-- Interface-averaged total energy
$\hat{E} = \frac{\hat{p}}{\gamma - 1} + \frac{\hat{\rho}}{2}(\hat{u}^2 + \hat{v}^2)$
across $(x_j, y_{k+1/2})$. -/
noncomputable def eulerAvgEnergy2DY (γ : ℝ) (UB UT : Fin 4 → ℝ) : ℝ :=
  eulerAvgPress2DY γ UB UT / (γ - 1) +
    (1 / 2 : ℝ) * eulerAvgRho2DY UB UT *
      ((eulerAvgVelX2DY UB UT) ^ 2 + (eulerAvgVelY2DY UB UT) ^ 2)

/-- Interface-averaged total specific enthalpy
$\hat{H} = \frac{\hat{E} + \hat{p}}{\hat{\rho}}$ across $(x_j, y_{k+1/2})$. -/
noncomputable def eulerAvgEnthalpy2DY (γ : ℝ) (UB UT : Fin 4 → ℝ) : ℝ :=
  (eulerAvgEnergy2DY γ UB UT + eulerAvgPress2DY γ UB UT) / eulerAvgRho2DY UB UT

/-- Interface-averaged acoustic speed $\hat{c} = \sqrt{\gamma \hat{p} / \hat{\rho}}$ across
$(x_j, y_{k+1/2})$. -/
noncomputable def eulerAvgSoundSpeed2DY (γ : ℝ) (UB UT : Fin 4 → ℝ) : ℝ :=
  Real.sqrt (γ * eulerAvgPress2DY γ UB UT / eulerAvgRho2DY UB UT)

theorem eulerAvgRho2DY_def (UB UT : Fin 4 → ℝ) :
    eulerAvgRho2DY UB UT = (UB 0 + UT 0) / 2 := rfl

theorem eulerAvgVelX2DY_def (UB UT : Fin 4 → ℝ) :
    eulerAvgVelX2DY UB UT = (UB 1 / UB 0 + UT 1 / UT 0) / 2 := rfl

theorem eulerAvgVelY2DY_def (UB UT : Fin 4 → ℝ) :
    eulerAvgVelY2DY UB UT = (UB 2 / UB 0 + UT 2 / UT 0) / 2 := rfl

theorem eulerAvgPress2DY_def (γ : ℝ) (UB UT : Fin 4 → ℝ) :
    eulerAvgPress2DY γ UB UT =
      ((γ - 1) * (UB 3 - (1 / 2 : ℝ) * UB 0 * ((UB 1 / UB 0) ^ 2 + (UB 2 / UB 0) ^ 2)) +
        (γ - 1) * (UT 3 - (1 / 2 : ℝ) * UT 0 * ((UT 1 / UT 0) ^ 2 + (UT 2 / UT 0) ^ 2))) /
          2 := rfl

theorem eulerAvgEnergy2DY_def (γ : ℝ) (UB UT : Fin 4 → ℝ) :
    eulerAvgEnergy2DY γ UB UT =
      eulerAvgPress2DY γ UB UT / (γ - 1) +
        (1 / 2 : ℝ) * eulerAvgRho2DY UB UT *
          ((eulerAvgVelX2DY UB UT) ^ 2 + (eulerAvgVelY2DY UB UT) ^ 2) := rfl

theorem eulerAvgEnthalpy2DY_def (γ : ℝ) (UB UT : Fin 4 → ℝ) :
    eulerAvgEnthalpy2DY γ UB UT =
      (eulerAvgEnergy2DY γ UB UT + eulerAvgPress2DY γ UB UT) / eulerAvgRho2DY UB UT := rfl

theorem eulerAvgSoundSpeed2DY_def (γ : ℝ) (UB UT : Fin 4 → ℝ) :
    eulerAvgSoundSpeed2DY γ UB UT =
      Real.sqrt (γ * eulerAvgPress2DY γ UB UT / eulerAvgRho2DY UB UT) := rfl

theorem eulerAvgSoundSpeed2DY_sq {γ : ℝ} {UB UT : Fin 4 → ℝ}
    (hpos : 0 ≤ γ * eulerAvgPress2DY γ UB UT / eulerAvgRho2DY UB UT) :
    eulerAvgSoundSpeed2DY γ UB UT ^ 2 = γ * eulerAvgPress2DY γ UB UT / eulerAvgRho2DY UB UT :=
  Real.sq_sqrt hpos

theorem eulerAvgSoundSpeed2DY_ne_zero {γ : ℝ} {UB UT : Fin 4 → ℝ}
    (hpos : 0 < γ * eulerAvgPress2DY γ UB UT / eulerAvgRho2DY UB UT) :
    eulerAvgSoundSpeed2DY γ UB UT ≠ 0 :=
  ne_of_gt (Real.sqrt_pos.mpr hpos)

/-- 2-D Euler LCD North-side reconstructed state $\mathbf{U}^{\mathrm{N}}_{j,k}$ at
$(x_j, y_{k+1/2})$ using the $y$-direction eigenvector matrices $R_{j,k+1/2}, R^{-1}_{j,k+1/2}$
evaluated at the interface averages $(\hat{u}, \hat{v}, \hat{H}, \hat{c})$. -/
noncomputable def eulerLcdStateNorth2D (γ dy : ℝ) (Ubar : ℤ → ℤ → (Fin 4 → ℝ)) (j k : ℤ) :
    Fin 4 → ℝ :=
  let uHat := eulerAvgVelX2DY (Ubar j k) (Ubar j (k + 1))
  let vHat := eulerAvgVelY2DY (Ubar j k) (Ubar j (k + 1))
  let hHat := eulerAvgEnthalpy2DY γ (Ubar j k) (Ubar j (k + 1))
  let cHat := eulerAvgSoundSpeed2DY γ (Ubar j k) (Ubar j (k + 1))
  lcdStateNorth2D dy (eulerYRightEig2D uHat vHat hHat cHat)
    (eulerYInverse2D uHat vHat hHat cHat) Ubar j k

/-- 2-D Euler LCD South-side reconstructed state $\mathbf{U}^{\mathrm{S}}_{j,k+1}$ at
$(x_j, y_{k+1/2})$ using the $y$-direction eigenvector matrices $R_{j,k+1/2}, R^{-1}_{j,k+1/2}$
evaluated at the interface averages $(\hat{u}, \hat{v}, \hat{H}, \hat{c})$. -/
noncomputable def eulerLcdStateSouth2D (γ dy : ℝ) (Ubar : ℤ → ℤ → (Fin 4 → ℝ)) (j k : ℤ) :
    Fin 4 → ℝ :=
  let uHat := eulerAvgVelX2DY (Ubar j k) (Ubar j (k + 1))
  let vHat := eulerAvgVelY2DY (Ubar j k) (Ubar j (k + 1))
  let hHat := eulerAvgEnthalpy2DY γ (Ubar j k) (Ubar j (k + 1))
  let cHat := eulerAvgSoundSpeed2DY γ (Ubar j k) (Ubar j (k + 1))
  lcdStateSouth2D dy (eulerYRightEig2D uHat vHat hHat cHat)
    (eulerYInverse2D uHat vHat hHat cHat) Ubar j k

/-- Two-sided invertibility of the interface-averaged 2-D Euler $y$-eigenvector matrices. -/
theorem eulerAvgYEig2D_inv {γ : ℝ} (hγ : γ ≠ 0) (hγ1 : γ - 1 ≠ 0) {UB UT : Fin 4 → ℝ}
    (hρ : eulerAvgRho2DY UB UT ≠ 0)
    (hc2_pos : 0 < γ * eulerAvgPress2DY γ UB UT / eulerAvgRho2DY UB UT) :
    let uHat := eulerAvgVelX2DY UB UT
    let vHat := eulerAvgVelY2DY UB UT
    let hHat := eulerAvgEnthalpy2DY γ UB UT
    let cHat := eulerAvgSoundSpeed2DY γ UB UT
    eulerYRightEig2D uHat vHat hHat cHat * eulerYInverse2D uHat vHat hHat cHat = 1 ∧
      eulerYInverse2D uHat vHat hHat cHat * eulerYRightEig2D uHat vHat hHat cHat = 1 := by
  dsimp only
  have hp_ne : eulerAvgPress2DY γ UB UT ≠ 0 := by
    intro hp0
    rw [hp0, mul_zero, zero_div] at hc2_pos
    exact lt_irrefl 0 hc2_pos
  have hphi_eq : 2 * eulerAvgEnthalpy2DY γ UB UT -
      eulerAvgVelX2DY UB UT ^ 2 - eulerAvgVelY2DY UB UT ^ 2 =
      2 * γ * eulerAvgPress2DY γ UB UT / ((γ - 1) * eulerAvgRho2DY UB UT) := by
    rw [eulerAvgEnthalpy2DY_def, eulerAvgEnergy2DY_def]
    field_simp [hρ, hγ1]
    ring
  have hphi : 2 * eulerAvgEnthalpy2DY γ UB UT -
      eulerAvgVelX2DY UB UT ^ 2 - eulerAvgVelY2DY UB UT ^ 2 ≠ 0 := by
    rw [hphi_eq]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hγ) hp_ne) (mul_ne_zero hγ1 hρ)
  have hc : eulerAvgSoundSpeed2DY γ UB UT ≠ 0 := eulerAvgSoundSpeed2DY_ne_zero hc2_pos
  exact ⟨eulerYRightEig2D_mul_eulerYInverse2D hphi hc,
    eulerYInverse2D_mul_eulerYRightEig2D hphi hc⟩

/-- Constant-state preservation for 2-D Euler LCD North/South interface reconstructions. -/
theorem eulerLcdStateNorth2D_const {γ : ℝ} (hγ : γ ≠ 0) (hγ1 : γ - 1 ≠ 0) (dy : ℝ)
    {c : Fin 4 → ℝ} (hρ : eulerAvgRho2DY c c ≠ 0)
    (hc2_pos : 0 < γ * eulerAvgPress2DY γ c c / eulerAvgRho2DY c c) (j k : ℤ) :
    eulerLcdStateNorth2D γ dy (fun _ _ ↦ c) j k = c :=
  lcdStateNorth2D_const (eulerAvgYEig2D_inv hγ hγ1 hρ hc2_pos).1 c j k

theorem eulerLcdStateSouth2D_const {γ : ℝ} (hγ : γ ≠ 0) (hγ1 : γ - 1 ≠ 0) (dy : ℝ)
    {c : Fin 4 → ℝ} (hρ : eulerAvgRho2DY c c ≠ 0)
    (hc2_pos : 0 < γ * eulerAvgPress2DY γ c c / eulerAvgRho2DY c c) (j k : ℤ) :
    eulerLcdStateSouth2D γ dy (fun _ _ ↦ c) j k = c :=
  lcdStateSouth2D_const (eulerAvgYEig2D_inv hγ hγ1 hρ hc2_pos).1 c j k

/-- Second-order exactness of 2-D Euler LCD North/South interface reconstructions on $y$-affine
profiles $(m, n) \mapsto y_n \cdot \mathbf{s} + \mathbf{c}$. -/
theorem eulerLcdStateNorth2D_affine {γ : ℝ} (hγ : γ ≠ 0) (hγ1 : γ - 1 ≠ 0) {dy : ℝ}
    (hdy : dy ≠ 0) (s c : Fin 4 → ℝ) (j k : ℤ)
    (hρ : eulerAvgRho2DY (cellCenter dy k • s + c) (cellCenter dy (k + 1) • s + c) ≠ 0)
    (hc2_pos : 0 < γ *
      eulerAvgPress2DY γ (cellCenter dy k • s + c) (cellCenter dy (k + 1) • s + c) /
      eulerAvgRho2DY (cellCenter dy k • s + c) (cellCenter dy (k + 1) • s + c)) :
    eulerLcdStateNorth2D γ dy (fun _ n ↦ cellCenter dy n • s + c) j k =
      cellRightEdge dy k • s + c :=
  lcdStateNorth2D_affine hdy (eulerAvgYEig2D_inv hγ hγ1 hρ hc2_pos).1 s c j k

theorem eulerLcdStateSouth2D_affine {γ : ℝ} (hγ : γ ≠ 0) (hγ1 : γ - 1 ≠ 0) {dy : ℝ}
    (hdy : dy ≠ 0) (s c : Fin 4 → ℝ) (j k : ℤ)
    (hρ : eulerAvgRho2DY (cellCenter dy k • s + c) (cellCenter dy (k + 1) • s + c) ≠ 0)
    (hc2_pos : 0 < γ *
      eulerAvgPress2DY γ (cellCenter dy k • s + c) (cellCenter dy (k + 1) • s + c) /
      eulerAvgRho2DY (cellCenter dy k • s + c) (cellCenter dy (k + 1) • s + c)) :
    eulerLcdStateSouth2D γ dy (fun _ n ↦ cellCenter dy n • s + c) j k =
      cellRightEdge dy k • s + c :=
  lcdStateSouth2D_affine hdy (eulerAvgYEig2D_inv hγ hγ1 hρ hc2_pos).1 s c j k

/-- Intended-domain non-vacuity witness for `eulerAvgYEig2D_inv` and `eulerLcdStateNorth2D_const`
on physical 2-D ideal-gas states ($\gamma = 7/5$, $\mathbf{U}_B = (1, 0, 2, 9/2)^T$,
$\mathbf{U}_T = (2, -2, 2, 9/2)^T$). -/
theorem euler2DY_intended_domain_witness :
    let γ : ℝ := 7 / 5
    let UB : Fin 4 → ℝ := ![1, 0, 2, 9 / 2]
    let UT : Fin 4 → ℝ := ![2, -2, 2, 9 / 2]
    let uHat := eulerAvgVelX2DY UB UT
    let vHat := eulerAvgVelY2DY UB UT
    let hHat := eulerAvgEnthalpy2DY γ UB UT
    let cHat := eulerAvgSoundSpeed2DY γ UB UT
    (eulerYRightEig2D uHat vHat hHat cHat * eulerYInverse2D uHat vHat hHat cHat = 1 ∧
      eulerYInverse2D uHat vHat hHat cHat * eulerYRightEig2D uHat vHat hHat cHat = 1) ∧
    eulerLcdStateNorth2D γ (1 / 10) (fun _ _ ↦ UB) 0 0 = UB := by
  dsimp only
  have hρ_avg : eulerAvgRho2DY ![1, 0, 2, 9 / 2] ![2, -2, 2, 9 / 2] ≠ 0 := by
    simp only [eulerAvgRho2DY, Matrix.cons_val_zero]; norm_num
  have hc2_avg : 0 < (7 / 5 : ℝ) *
      eulerAvgPress2DY (7 / 5) ![1, 0, 2, 9 / 2] ![2, -2, 2, 9 / 2] /
      eulerAvgRho2DY ![1, 0, 2, 9 / 2] ![2, -2, 2, 9 / 2] := by
    simp only [eulerAvgPress2DY, eulerAvgRho2DY, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num
  have hρ_c : eulerAvgRho2DY ![1, 0, 2, 9 / 2] ![1, 0, 2, 9 / 2] ≠ 0 := by
    simp only [eulerAvgRho2DY, Matrix.cons_val_zero]; norm_num
  have hc2_c : 0 < (7 / 5 : ℝ) *
      eulerAvgPress2DY (7 / 5) ![1, 0, 2, 9 / 2] ![1, 0, 2, 9 / 2] /
      eulerAvgRho2DY ![1, 0, 2, 9 / 2] ![1, 0, 2, 9 / 2] := by
    simp only [eulerAvgPress2DY, eulerAvgRho2DY, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num
  exact ⟨eulerAvgYEig2D_inv (by norm_num) (by norm_num) hρ_avg hc2_avg,
    eulerLcdStateNorth2D_const (by norm_num) (by norm_num) (1 / 10) hρ_c hc2_c 0 0⟩

end EulerAveragesAndReconstruction2DY

end Papers.arxiv_2206_08803
