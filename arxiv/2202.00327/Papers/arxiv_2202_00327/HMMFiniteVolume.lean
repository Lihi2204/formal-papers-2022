module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Chertock, P. Degond, G. Dimarco, M.
   Lukáčová-Medviďová, A. Ruhi, "On a hybrid continuum-kinetic model for complex fluids",
   arXiv:2202.00327v1, https://arxiv.org/abs/2202.00327v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.Weno
public import PaperLib.NumericalAnalysis.FiniteVolume.RiemannSolver
public import Papers.arxiv_2202_00327.ContinuumModels

import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# 2D Finite-Volume HMM/NS Schemes, Face Gradients, WENO3, and Benchmarks (arXiv:2202.00327)

Formalization of the 2D finite-volume discretization for the hybrid multiscale model (`HMM`) and
isentropic Navier--Stokes (`NS`) equations, discrete corner and trapezoidal face velocity gradients,
third-order WENO3 reconstruction coupling, and Section 4.3--4.5 numerical benchmark setups from
Chertock--Degond--Dimarco--Lukacova-Medvid'ova--Ruhi, *On a hybrid continuum-kinetic model for
complex fluids* (`Hybrid_complex_fluids_submitted.tex`,
lines 950--1254).

## Main declarations

- **2D uniform grid geometry**: `fvGridDx`, `fvGridDy`, `fvGridDx_pos`, `fvGridDy_pos`,
  `fvCellCenter2D`, `fvFaceCenterX2D`, `fvFaceCenterY2D`, `fvCorner2D`, `fvCellCenter2D_mem_Icc`.
- **2D Rusanov fluxes, `F[m]`, and conservative maps**: `rusanovInterfaceSpeed`,
  `rusanovFluxX2D`, `rusanovFluxY2D`, `rusanovFluxX2D_eq_rusanovFlux`,
  `rusanovFluxX2D_eq_laxFriedrichsFlux`, `rusanovFluxX2D_eq_hllFlux`,
  `rusanovFluxY2D_eq_rusanovFlux`, `rusanovFluxY2D_eq_laxFriedrichsFlux`,
  `rusanovFluxY2D_eq_hllFlux`, `fvExplicitOp2D`, `fvExplicitOp2D_eq_conservativeUpdate`,
  `fvExplicitOp2D_const`, `sum_periodic_fvExplicitOp2D`, `sum_fin_periodic_fvExplicitOp2D`,
  `hmmVelocityOfState2D`, `hmmConsFluxX2D`, `hmmConsFluxY2D`, `hmmConsFluxX2D_hmmState2D`,
  `hmmConsFluxY2D_hmmState2D`.
- **Gradients, viscous stresses, and `HMM`/`NS` updates**: `cornerVelGrad2D`, `faceVelGradX2D`,
  `faceVelGradY2D`, `faceVelGradX2D_eq_half_sum`, `faceVelGradY2D_eq_half_sum`,
  `cornerVelGrad2D_const`, `faceVelGradX2D_const`, `faceVelGradY2D_const`,
  `cornerVelGrad2D_quadratic`, `cornerVelGrad2D_bilinear`, `faceVelGradX2D_quadratic`,
  `faceVelGradX2D_bilinear`, `faceVelGradY2D_quadratic`, `faceVelGradY2D_bilinear`,
  `discreteHmmStressX2D`, `discreteHmmStressY2D`, `discreteNsStressX2D`, `discreteNsStressY2D`,
  `discreteHmmStressX2D_const`, `discreteHmmStressY2D_const`, `discreteNsStressX2D_const`,
  `discreteNsStressY2D_const`, `discreteHmmStressX2D_affine_eq_hmmStress2D`,
  `discreteHmmStressY2D_affine_eq_hmmStress2D`, `discreteNsStressX2D_affine_eq_nsStress2D`,
  `discreteNsStressY2D_affine_eq_nsStress2D`, `hmmUpdate2D`, `hmmUpdate2D_const`,
  `sum_periodic_hmmUpdate2D`, `sum_fin_periodic_hmmUpdate2D`, `nsUpdate2D`, `nsUpdate2D_const`,
  `sum_periodic_nsUpdate2D`, `sum_fin_periodic_nsUpdate2D`.
- **WENO3 reconstruction coupling**: `weno3RusanovFluxX2D`, `weno3RusanovFluxY2D`,
  `weno3ConservativeOp2D`, `weno3RusanovFluxX2D_const`, `weno3RusanovFluxY2D_const`,
  `weno3ConservativeOp2D_const`, `weno3RusanovFluxX2D_affine`, `weno3RusanovFluxY2D_affine`,
  `weno3ConservativeOp2D_affine_linear`, `sum_periodic_weno3ConservativeOp2D`,
  `sum_fin_periodic_weno3ConservativeOp2D`.
- **Benchmarks (`oscill`, `Couette`, `Vortex`) & witness**: `oscillInitDensity`,
  `oscillInitVelocity`, `oscillInitDensity_bounds`, `oscillInitDensity_pos`,
  `oscillInitDensity_periodic_x`, `oscillInitDensity_periodic_y`, `oscillGridSpacing`,
  `couetteInitDensity`, `couetteInitVelocity`, `couetteInitDensity_bounds`,
  `couetteInitDensity_pos`, `couetteInitDensity_periodic_x`, `couetteInitVelocity_periodic_x`,
  `couetteInitVelocity_bottom_zero`, `couetteInitVelocity_top_normal`,
  `couetteInitVelocity_top_tangential_zero`, `couetteTopWallLiteralLine1147`,
  `erratum_line1147_couette_wall_bc`, `vortexInitDensity`, `vortexInitVelocity`,
  `vortexInitDensity_bounds`, `vortexInitDensity_pos`, `vortexInitVelocity_periodic_x`,
  `vortexInitVelocity_periodic_y`, `spaceDiv_vortexInitVelocity_eq_zero`,
  `witness_hmmUpdate2D_conservation`.

## Source correspondence

Corresponds to `Hybrid_complex_fluids_submitted.tex` (lines
950--1254): Sec. 4.2 (`\label{Euler_eq}`, `\label{eq:euler_sys}`, `\label{eqn.tauVisc}`,
`\eqref{eq:q3d}`--`\eqref{eq:q3d1}`, `\eqref{eqn.rhomult}`, `\eqref{eqn_momx}`, `\eqref{eqn_momy}`,
`\eqref{eqn.face_grad}`), Sec. 4.2.1 (`\label{NS1}`, `\label{NS}`, `\label{eq:S}`,
`\label{eqn.tauNS}`), Sec. 4.3 (`\label{oscill}`), Sec. 4.4 (`\label{Couette}`), Sec. 4.5
(`\label{Vortex}`).

## Formalization notes

- **Lines 1018--1024 (`(eqn_momx)`/`(eqn_momy)`, typographic note in
  `README.md#formalization-notes`)**: Printed
  momentum updates omit $\tau_{\mathrm{HMM}}$ scaling the viscous stress flux differences compared
  to `\eqref{eq:euler_sys}`; `hmmUpdate2D` restores $\tau_{\mathrm{HMM}}$ (and uses $(u_x, u_y)$).
- **Lines 1031--1032 (`\eqref{eqn.face_grad}`, typographic note in
  `README.md#formalization-notes`)**: Printed face
  gradient repeats the same two corners twice inside $\frac{1}{4}(\cdots)$; `faceVelGradX2D`
  formalizes the literal 4-term formula and `faceVelGradX2D_eq_half_sum` equates it to the 2-term
  midpoint average.
- **Line 1147 (perturbed Couette top-wall BC, `README.md#formalization-notes` §8)**: Line 1137
  specifies no-slip
  ($u_y = 0$ normal), line 1142 sets $u_x(x, 2, 0) = 2 + 0.25\sin(8\pi x)$, $u_y(x, 2, 0) = 0$, and
  line 1145 states oscillatory $x$-velocity, yet line 1147 prints
  $u_y(x, 2, t) = 1 + 0.25\sin(8\pi x)$. `erratum_line1147_couette_wall_bc` proves
  `couetteTopWallLiteralLine1147 x ∈ [0.75, 1.25]` (never $0$) and
  `couetteInitVelocity x 2 0 - couetteTopWallLiteralLine1147 x = 1`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2202_00327

/-! ### 1. 2D Uniform Grid Geometry (Lines 985--992) -/

section UniformGrid2D

/-- Uniform $x$-cell spacing $\Delta x = (x_{\max} - x_{\min}) / N_x$. -/
def fvGridDx (xMin xMax : ℝ) (Nx : ℕ) : ℝ := (xMax - xMin) / (Nx : ℝ)
theorem fvGridDx_def (xMin xMax : ℝ) (Nx : ℕ) :
    fvGridDx xMin xMax Nx = (xMax - xMin) / (Nx : ℝ) := rfl
/-- Positivity of `fvGridDx` for $x_{\min} < x_{\max}$ and $N_x > 0$. -/
theorem fvGridDx_pos {xMin xMax : ℝ} (hx : xMin < xMax) {Nx : ℕ} (hNx : 0 < Nx) :
    0 < fvGridDx xMin xMax Nx := div_pos (sub_pos.mpr hx) (Nat.cast_pos.mpr hNx)
/-- Non-vanishing of `fvGridDx` for $x_{\min} \ne x_{\max}$ and $N_x > 0$. -/
theorem fvGridDx_ne_zero {xMin xMax : ℝ} (hx : xMin ≠ xMax) {Nx : ℕ} (hNx : 0 < Nx) :
    fvGridDx xMin xMax Nx ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr hx.symm) (Nat.cast_ne_zero.mpr hNx.ne')
/-- Uniform $y$-cell spacing $\Delta y = (y_{\max} - y_{\min}) / N_y$. -/
def fvGridDy (yMin yMax : ℝ) (Ny : ℕ) : ℝ := (yMax - yMin) / (Ny : ℝ)
theorem fvGridDy_def (yMin yMax : ℝ) (Ny : ℕ) :
    fvGridDy yMin yMax Ny = (yMax - yMin) / (Ny : ℝ) := rfl
/-- Positivity of `fvGridDy` for $y_{\min} < y_{\max}$ and $N_y > 0$. -/
theorem fvGridDy_pos {yMin yMax : ℝ} (hy : yMin < yMax) {Ny : ℕ} (hNy : 0 < Ny) :
    0 < fvGridDy yMin yMax Ny := div_pos (sub_pos.mpr hy) (Nat.cast_pos.mpr hNy)
/-- Non-vanishing of `fvGridDy` for $y_{\min} \ne y_{\max}$ and $N_y > 0$. -/
theorem fvGridDy_ne_zero {yMin yMax : ℝ} (hy : yMin ≠ yMax) {Ny : ℕ} (hNy : 0 < Ny) :
    fvGridDy yMin yMax Ny ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr hy.symm) (Nat.cast_ne_zero.mpr hNy.ne')

/-- Cell center $\mathbf{x}_{i,j} = (x_i, y_j)$ on $[x_{\min}, x_{\max}] \times
[y_{\min}, y_{\max}]$ ($N_x \times N_y$ cells), bridged to
`NumericalAnalysis.FiniteVolume.cellCenter`. -/
def fvCellCenter2D (xMin xMax yMin yMax : ℝ) (Nx Ny : ℕ) (i j : ℤ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![xMin + fvGridDx xMin xMax Nx / 2 +
      NumericalAnalysis.FiniteVolume.cellCenter (fvGridDx xMin xMax Nx) i,
    yMin + fvGridDy yMin yMax Ny / 2 +
      NumericalAnalysis.FiniteVolume.cellCenter (fvGridDy yMin yMax Ny) j]
theorem fvCellCenter2D_def (xMin xMax yMin yMax : ℝ) (Nx Ny : ℕ) (i j : ℤ) :
    fvCellCenter2D xMin xMax yMin yMax Nx Ny i j = WithLp.toLp 2
      ![xMin + fvGridDx xMin xMax Nx / 2 +
          NumericalAnalysis.FiniteVolume.cellCenter (fvGridDx xMin xMax Nx) i,
        yMin + fvGridDy yMin yMax Ny / 2 +
          NumericalAnalysis.FiniteVolume.cellCenter (fvGridDy yMin yMax Ny) j] := rfl
@[simp, grind =] theorem fvCellCenter2D_apply_zero (xMin xMax yMin yMax : ℝ) (Nx Ny : ℕ)
    (i j : ℤ) : fvCellCenter2D xMin xMax yMin yMax Nx Ny i j 0 = xMin + fvGridDx xMin xMax Nx / 2 +
      NumericalAnalysis.FiniteVolume.cellCenter (fvGridDx xMin xMax Nx) i := rfl
@[simp, grind =] theorem fvCellCenter2D_apply_one (xMin xMax yMin yMax : ℝ) (Nx Ny : ℕ)
    (i j : ℤ) : fvCellCenter2D xMin xMax yMin yMax Nx Ny i j 1 = yMin + fvGridDy yMin yMax Ny / 2 +
      NumericalAnalysis.FiniteVolume.cellCenter (fvGridDy yMin yMax Ny) j := rfl

/-- Interior cell-center enclosure in $[x_{\min}, x_{\max}] \times [y_{\min}, y_{\max}]$ for
$0 \le i < N_x$, $0 \le j < N_y$ (`0 < Nx`, `0 < Ny`). -/
theorem fvCellCenter2D_mem_Icc {xMin xMax yMin yMax : ℝ} (hx : xMin ≤ xMax) (hy : yMin ≤ yMax)
    {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) {i j : ℤ}
    (hi0 : 0 ≤ i) (hiN : i < Nx) (hj0 : 0 ≤ j) (hjN : j < Ny) :
    fvCellCenter2D xMin xMax yMin yMax Nx Ny i j 0 ∈ Set.Icc xMin xMax ∧
      fvCellCenter2D xMin xMax yMin yMax Nx Ny i j 1 ∈ Set.Icc yMin yMax := by
  have hbound : ∀ (a b : ℝ) (N : ℕ) (k : ℤ), a ≤ b → 0 < N → 0 ≤ k → k < N →
      a + (b - a) / N / 2 + NumericalAnalysis.FiniteVolume.cellCenter ((b - a) / N) k ∈
        Set.Icc a b := fun a b N k hab hN hk0 hkN ↦ by
    have hd : 0 ≤ (b - a) / N := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N)
    have hmul : (N : ℝ) * ((b - a) / N) = b - a :=
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')
    have hk_le : (k : ℝ) + 1 / 2 ≤ N := by
      have hk1 : (k : ℝ) + 1 ≤ N := by exact_mod_cast (show k + 1 ≤ (N : ℤ) by omega)
      linarith
    have hk_ge : (0 : ℝ) ≤ (k : ℝ) + 1 / 2 := by
      have hk0' : (0 : ℝ) ≤ k := by exact_mod_cast hk0
      linarith
    rw [NumericalAnalysis.FiniteVolume.cellCenter_def, Set.mem_Icc,
      show a + (b - a) / N / 2 + (k : ℝ) * ((b - a) / N) =
        a + ((k : ℝ) + 1 / 2) * ((b - a) / N) by ring]
    exact ⟨by linarith [mul_nonneg hk_ge hd], by linarith [mul_le_mul_of_nonneg_right hk_le hd]⟩
  exact ⟨hbound xMin xMax Nx i hx hNx hi0 hiN, hbound yMin yMax Ny j hy hNy hj0 hjN⟩

/-- 2D $x$-interface face center $\mathbf{x}_{i+1/2,j} = (\frac{1}{2}(x_i + x_{i+1}), y_j)$. -/
def fvFaceCenterX2D (xMin xMax yMin yMax : ℝ) (Nx Ny : ℕ) (i j : ℤ) :
    EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(fvCellCenter2D xMin xMax yMin yMax Nx Ny i j 0 +
      fvCellCenter2D xMin xMax yMin yMax Nx Ny (i + 1) j 0) / 2,
    fvCellCenter2D xMin xMax yMin yMax Nx Ny i j 1]
theorem fvFaceCenterX2D_def (xMin xMax yMin yMax : ℝ) (Nx Ny : ℕ) (i j : ℤ) :
    fvFaceCenterX2D xMin xMax yMin yMax Nx Ny i j = WithLp.toLp 2
      ![(fvCellCenter2D xMin xMax yMin yMax Nx Ny i j 0 +
          fvCellCenter2D xMin xMax yMin yMax Nx Ny (i + 1) j 0) / 2,
        fvCellCenter2D xMin xMax yMin yMax Nx Ny i j 1] := rfl
@[simp, grind =] theorem fvFaceCenterX2D_apply_zero (xMin xMax yMin yMax : ℝ) (Nx Ny : ℕ)
    (i j : ℤ) : fvFaceCenterX2D xMin xMax yMin yMax Nx Ny i j 0 = xMin + fvGridDx xMin xMax Nx / 2 +
      NumericalAnalysis.FiniteVolume.cellRightEdge (fvGridDx xMin xMax Nx) i := by
  simp only [fvFaceCenterX2D_def, Matrix.cons_val_zero, fvCellCenter2D_apply_zero,
    NumericalAnalysis.FiniteVolume.cellCenter_def,
    NumericalAnalysis.FiniteVolume.cellRightEdge_def, Int.cast_add, Int.cast_one]; ring
@[simp, grind =] theorem fvFaceCenterX2D_apply_one (xMin xMax yMin yMax : ℝ) (Nx Ny : ℕ)
    (i j : ℤ) : fvFaceCenterX2D xMin xMax yMin yMax Nx Ny i j 1 = yMin + fvGridDy yMin yMax Ny / 2 +
      NumericalAnalysis.FiniteVolume.cellCenter (fvGridDy yMin yMax Ny) j := rfl
/-- 2D $y$-interface face center $\mathbf{x}_{i,j+1/2} = (x_i, \frac{1}{2}(y_j + y_{j+1}))$. -/
def fvFaceCenterY2D (xMin xMax yMin yMax : ℝ) (Nx Ny : ℕ) (i j : ℤ) :
    EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![fvCellCenter2D xMin xMax yMin yMax Nx Ny i j 0,
    (fvCellCenter2D xMin xMax yMin yMax Nx Ny i j 1 +
      fvCellCenter2D xMin xMax yMin yMax Nx Ny i (j + 1) 1) / 2]
theorem fvFaceCenterY2D_def (xMin xMax yMin yMax : ℝ) (Nx Ny : ℕ) (i j : ℤ) :
    fvFaceCenterY2D xMin xMax yMin yMax Nx Ny i j = WithLp.toLp 2
      ![fvCellCenter2D xMin xMax yMin yMax Nx Ny i j 0,
        (fvCellCenter2D xMin xMax yMin yMax Nx Ny i j 1 +
          fvCellCenter2D xMin xMax yMin yMax Nx Ny i (j + 1) 1) / 2] := rfl
@[simp, grind =] theorem fvFaceCenterY2D_apply_zero (xMin xMax yMin yMax : ℝ) (Nx Ny : ℕ)
    (i j : ℤ) : fvFaceCenterY2D xMin xMax yMin yMax Nx Ny i j 0 = xMin + fvGridDx xMin xMax Nx / 2 +
      NumericalAnalysis.FiniteVolume.cellCenter (fvGridDx xMin xMax Nx) i := rfl
@[simp, grind =] theorem fvFaceCenterY2D_apply_one (xMin xMax yMin yMax : ℝ) (Nx Ny : ℕ)
    (i j : ℤ) : fvFaceCenterY2D xMin xMax yMin yMax Nx Ny i j 1 = yMin + fvGridDy yMin yMax Ny / 2 +
      NumericalAnalysis.FiniteVolume.cellRightEdge (fvGridDy yMin yMax Ny) j := by
  simp only [fvFaceCenterY2D_def, Matrix.cons_val_one, Matrix.cons_val_zero,
    fvCellCenter2D_apply_one, NumericalAnalysis.FiniteVolume.cellCenter_def,
    NumericalAnalysis.FiniteVolume.cellRightEdge_def, Int.cast_add, Int.cast_one]; ring
/-- 2D cell corner $\mathbf{x}_{i+1/2,j+1/2}$. -/
def fvCorner2D (xMin xMax yMin yMax : ℝ) (Nx Ny : ℕ) (i j : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(fvCellCenter2D xMin xMax yMin yMax Nx Ny i j 0 +
      fvCellCenter2D xMin xMax yMin yMax Nx Ny (i + 1) j 0) / 2,
    (fvCellCenter2D xMin xMax yMin yMax Nx Ny i j 1 +
      fvCellCenter2D xMin xMax yMin yMax Nx Ny i (j + 1) 1) / 2]
theorem fvCorner2D_def (xMin xMax yMin yMax : ℝ) (Nx Ny : ℕ) (i j : ℤ) :
    fvCorner2D xMin xMax yMin yMax Nx Ny i j = WithLp.toLp 2
      ![(fvCellCenter2D xMin xMax yMin yMax Nx Ny i j 0 +
          fvCellCenter2D xMin xMax yMin yMax Nx Ny (i + 1) j 0) / 2,
        (fvCellCenter2D xMin xMax yMin yMax Nx Ny i j 1 +
          fvCellCenter2D xMin xMax yMin yMax Nx Ny i (j + 1) 1) / 2] := rfl
@[simp, grind =] theorem fvCorner2D_apply_zero (xMin xMax yMin yMax : ℝ) (Nx Ny : ℕ) (i j : ℤ) :
    fvCorner2D xMin xMax yMin yMax Nx Ny i j 0 = xMin + fvGridDx xMin xMax Nx / 2 +
      NumericalAnalysis.FiniteVolume.cellRightEdge (fvGridDx xMin xMax Nx) i := by
  simpa [fvCorner2D_def, fvFaceCenterX2D_def] using
    fvFaceCenterX2D_apply_zero xMin xMax yMin yMax Nx Ny i j
@[simp, grind =] theorem fvCorner2D_apply_one (xMin xMax yMin yMax : ℝ) (Nx Ny : ℕ) (i j : ℤ) :
    fvCorner2D xMin xMax yMin yMax Nx Ny i j 1 = yMin + fvGridDy yMin yMax Ny / 2 +
      NumericalAnalysis.FiniteVolume.cellRightEdge (fvGridDy yMin yMax Ny) j := by
  simpa [fvCorner2D_def, fvFaceCenterY2D_def] using
    fvFaceCenterY2D_apply_one xMin xMax yMin yMax Nx Ny i j

end UniformGrid2D

/-! ### 2. 2D Rusanov Fluxes, Explicit Operator `F[m]`, and Conservative State/Flux Maps -/

section RusanovAndExplicitOp

/-- Rusanov interface maximum wave speed $|\lambda^{\max}| = \max(|\lambda_L|, |\lambda_R|)$. -/
def rusanovInterfaceSpeed (lamL lamR : ℝ) : ℝ := max |lamL| |lamR|
theorem rusanovInterfaceSpeed_def (lamL lamR : ℝ) :
    rusanovInterfaceSpeed lamL lamR = max |lamL| |lamR| := rfl
/-- Self-argument simplification `rusanovInterfaceSpeed lam lam = |lam|`. -/
@[simp, grind =] theorem rusanovInterfaceSpeed_self (lam : ℝ) :
    rusanovInterfaceSpeed lam lam = |lam| := max_self |lam|
/-- Nonnegativity of `rusanovInterfaceSpeed`. -/
theorem rusanovInterfaceSpeed_nonneg (lamL lamR : ℝ) : 0 ≤ rusanovInterfaceSpeed lamL lamR :=
  le_max_of_le_left (abs_nonneg lamL)

/-- 2D Rusanov numerical flux $f_{i+1/2,j}^m$ (`\eqref{eq:q3d}`). -/
def rusanovFluxX2D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (lamX : ℤ → ℤ → ℝ) (m : ℤ → ℤ → E) (i j : ℤ) : E :=
  (1 / 2 : ℝ) • (f (m (i + 1) j) + f (m i j)) -
    ((1 / 2 : ℝ) * rusanovInterfaceSpeed (lamX (i + 1) j) (lamX i j)) • (m (i + 1) j - m i j)
theorem rusanovFluxX2D_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (lamX : ℤ → ℤ → ℝ) (m : ℤ → ℤ → E) (i j : ℤ) : rusanovFluxX2D f lamX m i j =
      (1 / 2 : ℝ) • (f (m (i + 1) j) + f (m i j)) -
        ((1 / 2 : ℝ) * rusanovInterfaceSpeed (lamX (i + 1) j) (lamX i j)) • (m (i + 1) j - m i j) :=
  rfl
/-- 2D Rusanov numerical flux $g_{i,j+1/2}^m$ (`\eqref{eq:q3d1}`). -/
def rusanovFluxY2D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (lamY : ℤ → ℤ → ℝ) (m : ℤ → ℤ → E) (i j : ℤ) : E :=
  (1 / 2 : ℝ) • (g (m i (j + 1)) + g (m i j)) -
    ((1 / 2 : ℝ) * rusanovInterfaceSpeed (lamY i (j + 1)) (lamY i j)) • (m i (j + 1) - m i j)
theorem rusanovFluxY2D_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (lamY : ℤ → ℤ → ℝ) (m : ℤ → ℤ → E) (i j : ℤ) : rusanovFluxY2D g lamY m i j =
      (1 / 2 : ℝ) • (g (m i (j + 1)) + g (m i j)) -
        ((1 / 2 : ℝ) * rusanovInterfaceSpeed (lamY i (j + 1)) (lamY i j)) • (m i (j + 1) - m i j) :=
  rfl
@[simp] theorem rusanovFluxX2D_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (lamX : ℤ → ℤ → ℝ) (c : E) (i j : ℤ) :
    rusanovFluxX2D f lamX (fun _ _ ↦ c) i j = f c := by
  rw [rusanovFluxX2D_def, sub_self, smul_zero, sub_zero, smul_add, ← add_smul]; norm_num
@[simp] theorem rusanovFluxY2D_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (lamY : ℤ → ℤ → ℝ) (c : E) (i j : ℤ) :
    rusanovFluxY2D g lamY (fun _ _ ↦ c) i j = g c := by
  rw [rusanovFluxY2D_def, sub_self, smul_zero, sub_zero, smul_add, ← add_smul]; norm_num

/-- Bridge from `rusanovFluxX2D` to `laxFriedrichsFlux` over any real module `E`. -/
theorem rusanovFluxX2D_eq_laxFriedrichsFlux {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (lamX : ℤ → ℤ → ℝ) (m : ℤ → ℤ → E) (i j : ℤ) :
    rusanovFluxX2D f lamX m i j = NumericalAnalysis.FiniteVolume.laxFriedrichsFlux f
      (rusanovInterfaceSpeed (lamX (i + 1) j) (lamX i j)) (m i j) (m (i + 1) j) := by
  rw [rusanovFluxX2D_def, NumericalAnalysis.FiniteVolume.laxFriedrichsFlux_def]; module
/-- Bridge from `rusanovFluxY2D` to `laxFriedrichsFlux` over any real module `E`. -/
theorem rusanovFluxY2D_eq_laxFriedrichsFlux {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (lamY : ℤ → ℤ → ℝ) (m : ℤ → ℤ → E) (i j : ℤ) :
    rusanovFluxY2D g lamY m i j = NumericalAnalysis.FiniteVolume.laxFriedrichsFlux g
      (rusanovInterfaceSpeed (lamY i (j + 1)) (lamY i j)) (m i j) (m i (j + 1)) := by
  rw [rusanovFluxY2D_def, NumericalAnalysis.FiniteVolume.laxFriedrichsFlux_def]; module
/-- Scalar bridge from `rusanovFluxX2D` to `rusanovFlux`. -/
theorem rusanovFluxX2D_eq_rusanovFlux (f : ℝ → ℝ) (lamX : ℤ → ℤ → ℝ) (m : ℤ → ℤ → ℝ) (i j : ℤ) :
    rusanovFluxX2D f lamX m i j =
      rusanovFlux f (rusanovInterfaceSpeed (lamX (i + 1) j) (lamX i j)) (m i j) (m (i + 1) j) := by
  rw [rusanovFluxX2D_eq_laxFriedrichsFlux,
    NumericalAnalysis.FiniteVolume.laxFriedrichsFlux_eq_rusanovFlux]
/-- Scalar bridge from `rusanovFluxY2D` to `rusanovFlux`. -/
theorem rusanovFluxY2D_eq_rusanovFlux (g : ℝ → ℝ) (lamY : ℤ → ℤ → ℝ) (m : ℤ → ℤ → ℝ) (i j : ℤ) :
    rusanovFluxY2D g lamY m i j =
      rusanovFlux g (rusanovInterfaceSpeed (lamY i (j + 1)) (lamY i j)) (m i j) (m i (j + 1)) := by
  rw [rusanovFluxY2D_eq_laxFriedrichsFlux,
    NumericalAnalysis.FiniteVolume.laxFriedrichsFlux_eq_rusanovFlux]
/-- Bridge from `rusanovFluxX2D` to symmetric `hllFlux (-α) α` whenever `0 < α`. -/
theorem rusanovFluxX2D_eq_hllFlux {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (lamX : ℤ → ℤ → ℝ) (m : ℤ → ℤ → E) (i j : ℤ)
    (hα : 0 < rusanovInterfaceSpeed (lamX (i + 1) j) (lamX i j)) :
    let α := rusanovInterfaceSpeed (lamX (i + 1) j) (lamX i j)
    rusanovFluxX2D f lamX m i j = NumericalAnalysis.FiniteVolume.hllFlux (-α) α
      (m i j) (m (i + 1) j) (f (m i j)) (f (m (i + 1) j)) := by
  rw [rusanovFluxX2D_eq_laxFriedrichsFlux,
    ← NumericalAnalysis.FiniteVolume.hllFlux_symm_eq_laxFriedrichsFlux f hα]
/-- Bridge from `rusanovFluxY2D` to symmetric `hllFlux (-α) α` whenever `0 < α`. -/
theorem rusanovFluxY2D_eq_hllFlux {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (lamY : ℤ → ℤ → ℝ) (m : ℤ → ℤ → E) (i j : ℤ)
    (hα : 0 < rusanovInterfaceSpeed (lamY i (j + 1)) (lamY i j)) :
    let α := rusanovInterfaceSpeed (lamY i (j + 1)) (lamY i j)
    rusanovFluxY2D g lamY m i j = NumericalAnalysis.FiniteVolume.hllFlux (-α) α
      (m i j) (m i (j + 1)) (g (m i j)) (g (m i (j + 1))) := by
  rw [rusanovFluxY2D_eq_laxFriedrichsFlux,
    ← NumericalAnalysis.FiniteVolume.hllFlux_symm_eq_laxFriedrichsFlux g hα]

/-- Generic 2D explicit finite-volume operator `F[m_{i,j}^n]` (`lines 995--998`). -/
def fvExplicitOp2D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt dx dy : ℝ) (f g : E → E) (lamX lamY : ℤ → ℤ → ℝ) (m : ℤ → ℤ → E) (i j : ℤ) : E :=
  m i j - (dt / dx) • (rusanovFluxX2D f lamX m i j - rusanovFluxX2D f lamX m (i - 1) j) -
    (dt / dy) • (rusanovFluxY2D g lamY m i j - rusanovFluxY2D g lamY m i (j - 1))
theorem fvExplicitOp2D_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt dx dy : ℝ) (f g : E → E) (lamX lamY : ℤ → ℤ → ℝ) (m : ℤ → ℤ → E) (i j : ℤ) :
    fvExplicitOp2D dt dx dy f g lamX lamY m i j =
      m i j - (dt / dx) • (rusanovFluxX2D f lamX m i j - rusanovFluxX2D f lamX m (i - 1) j) -
        (dt / dy) • (rusanovFluxY2D g lamY m i j - rusanovFluxY2D g lamY m i (j - 1)) := rfl
/-- Bridge from `fvExplicitOp2D` to iterated 1D `NumericalAnalysis.FiniteVolume.conservativeUpdate`.
-/
theorem fvExplicitOp2D_eq_conservativeUpdate {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt dx dy : ℝ) (f g : E → E) (lamX lamY : ℤ → ℤ → ℝ) (m : ℤ → ℤ → E) (i j : ℤ) :
    fvExplicitOp2D dt dx dy f g lamX lamY m i j =
      NumericalAnalysis.FiniteVolume.conservativeUpdate dt dy
        (fun j' ↦ NumericalAnalysis.FiniteVolume.conservativeUpdate dt dx
          (fun i' ↦ m i' j') (fun i' ↦ rusanovFluxX2D f lamX m i' j') i)
        (fun j' ↦ rusanovFluxY2D g lamY m i j') j := by
  rw [fvExplicitOp2D_def, NumericalAnalysis.FiniteVolume.conservativeUpdate_def,
    NumericalAnalysis.FiniteVolume.conservativeUpdate_def]
@[simp] theorem fvExplicitOp2D_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt dx dy : ℝ) (f g : E → E) (lamX lamY : ℤ → ℤ → ℝ) (c : E) (i j : ℤ) :
    fvExplicitOp2D dt dx dy f g lamX lamY (fun _ _ ↦ c) i j = c := by
  rw [fvExplicitOp2D_def, rusanovFluxX2D_const, rusanovFluxX2D_const, rusanovFluxY2D_const,
    rusanovFluxY2D_const, sub_self, sub_self, smul_zero, smul_zero, sub_zero, sub_zero]

private lemma sum_Icc_sub_pred_periodic {E : Type*} [AddCommGroup E]
    (F : ℤ → E) {N : ℕ} (hN : 0 < N) (hper : ∀ k : ℤ, F (k + N) = F k) :
    ∑ k ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 1), (F k - F (k - 1)) = 0 := by
  rw [NumericalAnalysis.FiniteVolume.sum_Icc_sub_pred_int F (by omega),
    show (N : ℤ) - 1 = (-1 : ℤ) + (N : ℤ) by omega,
    show (0 : ℤ) - 1 = (-1 : ℤ) by omega, hper (-1), sub_self]

private lemma sum_fin_eq_sum_Icc {E : Type*} [AddCommMonoid E] (N : ℕ) (f : ℤ → E) :
    ∑ i : Fin N, f (i : ℤ) = ∑ i ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 1), f i :=
  Finset.sum_bij (fun i _ ↦ (i : ℤ))
    (fun i _ ↦ Finset.mem_Icc.mpr ⟨Int.natCast_nonneg _, by omega⟩)
    (fun _ _ _ _ hab ↦ Fin.ext (Int.ofNat.inj hab))
    (fun x hx ↦ ⟨⟨x.toNat, by rw [Finset.mem_Icc] at hx; omega⟩, Finset.mem_univ _,
      by rw [Finset.mem_Icc] at hx; exact Int.toNat_of_nonneg hx.1⟩) (fun _ _ ↦ rfl)

private lemma sum_fin_2d_eq_sum_Icc {E : Type*} [AddCommMonoid E] (Nx Ny : ℕ) (F : ℤ → ℤ → E) :
    ∑ i : Fin Nx, ∑ j : Fin Ny, F (i : ℤ) (j : ℤ) =
      ∑ i ∈ Finset.Icc (0 : ℤ) ((Nx : ℤ) - 1),
        ∑ j ∈ Finset.Icc (0 : ℤ) ((Ny : ℤ) - 1), F i j := by
  have hinner : ∑ i : Fin Nx, ∑ j : Fin Ny, F (i : ℤ) (j : ℤ) =
      ∑ i : Fin Nx, ∑ j ∈ Finset.Icc (0 : ℤ) ((Ny : ℤ) - 1), F (i : ℤ) j :=
    Finset.sum_congr rfl fun i _ ↦ sum_fin_eq_sum_Icc Ny (F (i : ℤ))
  rw [hinner, sum_fin_eq_sum_Icc Nx (fun i ↦ ∑ j ∈ Finset.Icc (0 : ℤ) ((Ny : ℤ) - 1), F i j)]

private lemma sum_2d_conservative_diff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt dx dy : ℝ) {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) (m fx fy : ℤ → ℤ → E)
    (hfx : ∀ i j, fx (i + Nx) j = fx i j) (hfy : ∀ i j, fy i (j + Ny) = fy i j) :
    ∑ i ∈ Finset.Icc (0 : ℤ) ((Nx : ℤ) - 1), ∑ j ∈ Finset.Icc (0 : ℤ) ((Ny : ℤ) - 1),
        (m i j - (dt / dx) • (fx i j - fx (i - 1) j) - (dt / dy) • (fy i j - fy i (j - 1))) =
      ∑ i ∈ Finset.Icc (0 : ℤ) ((Nx : ℤ) - 1), ∑ j ∈ Finset.Icc (0 : ℤ) ((Ny : ℤ) - 1), m i j := by
  have hy0 : ∀ i, ∑ j ∈ Finset.Icc (0 : ℤ) ((Ny : ℤ) - 1),
      (m i j - (dt / dx) • (fx i j - fx (i - 1) j) - (dt / dy) • (fy i j - fy i (j - 1))) =
      ∑ j ∈ Finset.Icc (0 : ℤ) ((Ny : ℤ) - 1), (m i j - (dt / dx) • (fx i j - fx (i - 1) j)) :=
    fun i ↦ by rw [Finset.sum_sub_distrib, ← Finset.smul_sum,
      sum_Icc_sub_pred_periodic (fun j ↦ fy i j) hNy (hfy i), smul_zero, sub_zero]
  have hx0 : ∑ i ∈ Finset.Icc (0 : ℤ) ((Nx : ℤ) - 1),
      ∑ j ∈ Finset.Icc (0 : ℤ) ((Ny : ℤ) - 1), (fx i j - fx (i - 1) j) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ ↦ sum_Icc_sub_pred_periodic (fun i ↦ fx i j) hNx (hfx · j)
  simp_rw [hy0, Finset.sum_sub_distrib, ← Finset.smul_sum, hx0, smul_zero, sub_zero]

/-- Exact 2D periodic discrete conservation for `fvExplicitOp2D` over
`Icc 0 (Nx - 1) × Icc 0 (Ny - 1)` (`0 < Nx`, `0 < Ny`). -/
theorem sum_periodic_fvExplicitOp2D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt dx dy : ℝ) {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (f g : E → E) {lamX lamY : ℤ → ℤ → ℝ} {m : ℤ → ℤ → E}
    (hmx : ∀ i j, m (i + Nx) j = m i j) (hmy : ∀ i j, m i (j + Ny) = m i j)
    (hlx : ∀ i j, lamX (i + Nx) j = lamX i j) (hly : ∀ i j, lamY i (j + Ny) = lamY i j) :
    ∑ i ∈ Finset.Icc (0 : ℤ) ((Nx : ℤ) - 1), ∑ j ∈ Finset.Icc (0 : ℤ) ((Ny : ℤ) - 1),
        fvExplicitOp2D dt dx dy f g lamX lamY m i j =
      ∑ i ∈ Finset.Icc (0 : ℤ) ((Nx : ℤ) - 1),
        ∑ j ∈ Finset.Icc (0 : ℤ) ((Ny : ℤ) - 1), m i j := by
  simp_rw [fvExplicitOp2D_def]
  refine sum_2d_conservative_diff dt dx dy hNx hNy m
    (rusanovFluxX2D f lamX m) (rusanovFluxY2D g lamY m) (fun i j ↦ ?_) (fun i j ↦ ?_)
  · simp only [rusanovFluxX2D_def, show i + Nx + 1 = (i + 1) + Nx by ring, hmx, hlx]
  · simp only [rusanovFluxY2D_def, show j + Ny + 1 = (j + 1) + Ny by ring, hmy, hly]

/-- Exact 2D periodic discrete conservation for `fvExplicitOp2D` over `Fin Nx × Fin Ny`
(`0 < Nx`, `0 < Ny`). -/
theorem sum_fin_periodic_fvExplicitOp2D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt dx dy : ℝ) {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (f g : E → E) {lamX lamY : ℤ → ℤ → ℝ} {m : ℤ → ℤ → E}
    (hmx : ∀ i j, m (i + Nx) j = m i j) (hmy : ∀ i j, m i (j + Ny) = m i j)
    (hlx : ∀ i j, lamX (i + Nx) j = lamX i j) (hly : ∀ i j, lamY i (j + Ny) = lamY i j) :
    ∑ i : Fin Nx, ∑ j : Fin Ny, fvExplicitOp2D dt dx dy f g lamX lamY m (i : ℤ) (j : ℤ) =
      ∑ i : Fin Nx, ∑ j : Fin Ny, m (i : ℤ) (j : ℤ) := by
  rw [sum_fin_2d_eq_sum_Icc, sum_fin_2d_eq_sum_Icc]
  exact sum_periodic_fvExplicitOp2D dt dx dy hNx hNy f g hmx hmy hlx hly

/-- Velocity recovery $\mathbf{u} = (\rho u_x, \rho u_y) / \rho$ from $Q = (\rho, \rho u_x,
\rho u_y)^T$, guarded at $\rho = 0$. -/
def hmmVelocityOfState2D (Q : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun k : Fin 2 ↦
  if Q 0 = 0 then 0 else match k with | 0 => Q 1 / Q 0 | 1 => Q 2 / Q 0
theorem hmmVelocityOfState2D_def (Q : Fin 3 → ℝ) : hmmVelocityOfState2D Q = WithLp.toLp 2
    fun k : Fin 2 ↦ if Q 0 = 0 then 0 else match k with | 0 => Q 1 / Q 0 | 1 => Q 2 / Q 0 := rfl
/-- Left-inverse recovery of velocity `u` from `hmmState2D ρ u` when `ρ ≠ 0`. -/
@[simp, grind =] theorem hmmVelocityOfState2D_hmmState2D {ρ : ℝ} (hρ : ρ ≠ 0)
    (u : EuclideanSpace ℝ (Fin 2)) : hmmVelocityOfState2D (hmmState2D ρ u) = u := by
  ext k; fin_cases k <;> simp [hmmVelocityOfState2D_def, hρ, mul_div_cancel_left₀]
/-- Conservative 2D $x$-flux map $F(Q)$ (`\eqref{eq:euler_sys}`) on $Q = (\rho, \rho u_x,
\rho u_y)^T$, guarded at $\rho = 0$. -/
def hmmConsFluxX2D (R T : ℝ) (Q : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => Q 1 | 1 => if Q 0 = 0 then 0 else Q 1 ^ 2 / Q 0 + idealGasPressure R T (Q 0)
  | 2 => if Q 0 = 0 then 0 else Q 1 * Q 2 / Q 0
@[simp, grind =] theorem hmmConsFluxX2D_zero (R T : ℝ) (Q : Fin 3 → ℝ) :
    hmmConsFluxX2D R T Q 0 = Q 1 := rfl
@[simp, grind =] theorem hmmConsFluxX2D_one (R T : ℝ) (Q : Fin 3 → ℝ) : hmmConsFluxX2D R T Q 1 =
    if Q 0 = 0 then 0 else Q 1 ^ 2 / Q 0 + idealGasPressure R T (Q 0) := rfl
@[simp, grind =] theorem hmmConsFluxX2D_two (R T : ℝ) (Q : Fin 3 → ℝ) :
    hmmConsFluxX2D R T Q 2 = if Q 0 = 0 then 0 else Q 1 * Q 2 / Q 0 := rfl
/-- Exact agreement between `hmmConsFluxX2D R T (hmmState2D ρ u)` and `hmmFluxX2D R T ρ u`. -/
@[simp, grind =] theorem hmmConsFluxX2D_hmmState2D (R T ρ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    hmmConsFluxX2D R T (hmmState2D ρ u) = hmmFluxX2D R T ρ u := by
  ext k; by_cases hρ : ρ = 0
  · subst hρ; fin_cases k <;> simp
  · fin_cases k <;> simp [hρ] <;> field_simp
/-- Conservative 2D $y$-flux map $G(Q)$ (`\eqref{eq:euler_sys}`) on $Q = (\rho, \rho u_x,
\rho u_y)^T$, guarded at $\rho = 0$. -/
def hmmConsFluxY2D (R T : ℝ) (Q : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => Q 2 | 1 => if Q 0 = 0 then 0 else Q 2 * Q 1 / Q 0
  | 2 => if Q 0 = 0 then 0 else Q 2 ^ 2 / Q 0 + idealGasPressure R T (Q 0)
@[simp, grind =] theorem hmmConsFluxY2D_zero (R T : ℝ) (Q : Fin 3 → ℝ) :
    hmmConsFluxY2D R T Q 0 = Q 2 := rfl
@[simp, grind =] theorem hmmConsFluxY2D_one (R T : ℝ) (Q : Fin 3 → ℝ) :
    hmmConsFluxY2D R T Q 1 = if Q 0 = 0 then 0 else Q 2 * Q 1 / Q 0 := rfl
@[simp, grind =] theorem hmmConsFluxY2D_two (R T : ℝ) (Q : Fin 3 → ℝ) : hmmConsFluxY2D R T Q 2 =
    if Q 0 = 0 then 0 else Q 2 ^ 2 / Q 0 + idealGasPressure R T (Q 0) := rfl
/-- Exact agreement between `hmmConsFluxY2D R T (hmmState2D ρ u)` and `hmmFluxY2D R T ρ u`. -/
@[simp, grind =] theorem hmmConsFluxY2D_hmmState2D (R T ρ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    hmmConsFluxY2D R T (hmmState2D ρ u) = hmmFluxY2D R T ρ u := by
  ext k; by_cases hρ : ρ = 0
  · subst hρ; fin_cases k <;> simp
  · fin_cases k <;> simp [hρ] <;> field_simp

end RusanovAndExplicitOp

/-! ### 3. Discrete Corner & Face Velocity Gradients, Viscous Stresses, and `HMM`/`NS` Updates -/

section DiscreteVelocityGradientsAndStress

/-- Discrete 2D velocity gradient $\nabla_{\mathbf{x}} \mathbf{u}_{i+1/2,j+1/2}$ at cell corner
$(i + 1/2, j + 1/2)$ (`lines 1037--1044`) with $(k, l)$ entry approximating $\partial_{x_l} u_k$. -/
def cornerVelGrad2D (dx dy : ℝ) (u : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) (i j : ℤ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun k l ↦ match l with
    | 0 => (1 / 2 : ℝ) *
        ((u (i + 1) j k - u i j k) / dx + (u (i + 1) (j + 1) k - u i (j + 1) k) / dx)
    | 1 => (1 / 2 : ℝ) *
        ((u i (j + 1) k - u i j k) / dy + (u (i + 1) (j + 1) k - u (i + 1) j k) / dy)
theorem cornerVelGrad2D_def (dx dy : ℝ) (u : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) (i j : ℤ) :
    cornerVelGrad2D dx dy u i j = Matrix.of fun k l ↦ match l with
      | 0 => (1 / 2 : ℝ) *
          ((u (i + 1) j k - u i j k) / dx + (u (i + 1) (j + 1) k - u i (j + 1) k) / dx)
      | 1 => (1 / 2 : ℝ) *
          ((u i (j + 1) k - u i j k) / dy + (u (i + 1) (j + 1) k - u (i + 1) j k) / dy) := rfl
@[simp, grind =] theorem cornerVelGrad2D_apply_zero (dx dy : ℝ)
    (u : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) (i j : ℤ) (k : Fin 2) :
    cornerVelGrad2D dx dy u i j k 0 = (1 / 2 : ℝ) *
      ((u (i + 1) j k - u i j k) / dx + (u (i + 1) (j + 1) k - u i (j + 1) k) / dx) := rfl
@[simp, grind =] theorem cornerVelGrad2D_apply_one (dx dy : ℝ)
    (u : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) (i j : ℤ) (k : Fin 2) :
    cornerVelGrad2D dx dy u i j k 1 = (1 / 2 : ℝ) *
      ((u i (j + 1) k - u i j k) / dy + (u (i + 1) (j + 1) k - u (i + 1) j k) / dy) := rfl
/-- Bridge expressing `cornerVelGrad2D` via `NumericalAnalysis.FiniteVolume.forwardDiff`. -/
theorem cornerVelGrad2D_eq_avg_forwardDiff (dx dy : ℝ) (u : ℤ → ℤ → EuclideanSpace ℝ (Fin 2))
    (i j : ℤ) (k : Fin 2) :
    cornerVelGrad2D dx dy u i j k 0 = (1 / 2 : ℝ) *
      (NumericalAnalysis.FiniteVolume.forwardDiff dx (fun a ↦ u a j k) i +
        NumericalAnalysis.FiniteVolume.forwardDiff dx (fun a ↦ u a (j + 1) k) i) ∧
    cornerVelGrad2D dx dy u i j k 1 = (1 / 2 : ℝ) *
      (NumericalAnalysis.FiniteVolume.forwardDiff dy (fun b ↦ u i b k) j +
        NumericalAnalysis.FiniteVolume.forwardDiff dy (fun b ↦ u (i + 1) b k) j) := by
  constructor <;> simp [NumericalAnalysis.FiniteVolume.forwardDiff_def, inv_mul_eq_div]

/-- Trapezoidal $x$-face velocity gradient $\nabla_{\mathbf{x}} \mathbf{u}_{i+1/2,j}$
(`\eqref{eqn.face_grad}`, lines 1031--1032) using the literal 4-term corner average. -/
def faceVelGradX2D (dx dy : ℝ) (u : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) (i j : ℤ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 4 : ℝ) • (cornerVelGrad2D dx dy u i (j - 1) + cornerVelGrad2D dx dy u i j +
    cornerVelGrad2D dx dy u i (j - 1) + cornerVelGrad2D dx dy u i j)
theorem faceVelGradX2D_def (dx dy : ℝ) (u : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) (i j : ℤ) :
    faceVelGradX2D dx dy u i j = (1 / 4 : ℝ) • (cornerVelGrad2D dx dy u i (j - 1) +
      cornerVelGrad2D dx dy u i j + cornerVelGrad2D dx dy u i (j - 1) +
      cornerVelGrad2D dx dy u i j) := rfl
/-- Reduction of the literal 4-term average `faceVelGradX2D` to the 2-term midpoint average. -/
theorem faceVelGradX2D_eq_half_sum (dx dy : ℝ) (u : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) (i j : ℤ) :
    faceVelGradX2D dx dy u i j =
      (1 / 2 : ℝ) • (cornerVelGrad2D dx dy u i (j - 1) + cornerVelGrad2D dx dy u i j) := by
  ext k l; simp only [faceVelGradX2D_def, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
@[simp, grind =] theorem faceVelGradX2D_apply (dx dy : ℝ)
    (u : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) (i j : ℤ) (k l : Fin 2) :
    faceVelGradX2D dx dy u i j k l =
      (1 / 2 : ℝ) * (cornerVelGrad2D dx dy u i (j - 1) k l + cornerVelGrad2D dx dy u i j k l) := by
  rw [faceVelGradX2D_eq_half_sum]; simp [smul_eq_mul]

/-- Trapezoidal $y$-face velocity gradient $\nabla_{\mathbf{x}} \mathbf{u}_{i,j+1/2}$. -/
def faceVelGradY2D (dx dy : ℝ) (u : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) (i j : ℤ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 4 : ℝ) • (cornerVelGrad2D dx dy u (i - 1) j + cornerVelGrad2D dx dy u i j +
    cornerVelGrad2D dx dy u (i - 1) j + cornerVelGrad2D dx dy u i j)
theorem faceVelGradY2D_def (dx dy : ℝ) (u : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) (i j : ℤ) :
    faceVelGradY2D dx dy u i j = (1 / 4 : ℝ) • (cornerVelGrad2D dx dy u (i - 1) j +
      cornerVelGrad2D dx dy u i j + cornerVelGrad2D dx dy u (i - 1) j +
      cornerVelGrad2D dx dy u i j) := rfl
/-- Reduction of `faceVelGradY2D` to the 2-term midpoint average. -/
theorem faceVelGradY2D_eq_half_sum (dx dy : ℝ) (u : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) (i j : ℤ) :
    faceVelGradY2D dx dy u i j =
      (1 / 2 : ℝ) • (cornerVelGrad2D dx dy u (i - 1) j + cornerVelGrad2D dx dy u i j) := by
  ext k l; simp only [faceVelGradY2D_def, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
@[simp, grind =] theorem faceVelGradY2D_apply (dx dy : ℝ)
    (u : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) (i j : ℤ) (k l : Fin 2) :
    faceVelGradY2D dx dy u i j k l =
      (1 / 2 : ℝ) * (cornerVelGrad2D dx dy u (i - 1) j k l + cornerVelGrad2D dx dy u i j k l) := by
  rw [faceVelGradY2D_eq_half_sum]; simp [smul_eq_mul]

@[simp] theorem cornerVelGrad2D_const (dx dy : ℝ) (u₀ : EuclideanSpace ℝ (Fin 2)) (i j : ℤ) :
    cornerVelGrad2D dx dy (fun _ _ ↦ u₀) i j = 0 := by ext k l; fin_cases l <;> simp
@[simp] theorem faceVelGradX2D_const (dx dy : ℝ) (u₀ : EuclideanSpace ℝ (Fin 2)) (i j : ℤ) :
    faceVelGradX2D dx dy (fun _ _ ↦ u₀) i j = 0 := by
  rw [faceVelGradX2D_eq_half_sum, cornerVelGrad2D_const, cornerVelGrad2D_const, add_zero, smul_zero]
@[simp] theorem faceVelGradY2D_const (dx dy : ℝ) (u₀ : EuclideanSpace ℝ (Fin 2)) (i j : ℤ) :
    faceVelGradY2D dx dy (fun _ _ ↦ u₀) i j = 0 := by
  rw [faceVelGradY2D_eq_half_sum, cornerVelGrad2D_const, cornerVelGrad2D_const, add_zero, smul_zero]

/-- Exactness of `cornerVelGrad2D` on arbitrary bivariate quadratic polynomials at
$(x_{i+1/2}, y_{j+1/2})$ ($\Delta x \ne 0$, $\Delta y \ne 0$). -/
theorem cornerVelGrad2D_quadratic {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0) (x₀ y₀ : ℝ)
    (c₀ a b p d q : Fin 2 → ℝ) (i j : ℤ) (k : Fin 2) :
    (let u : ℤ → ℤ → EuclideanSpace ℝ (Fin 2) := fun i' j' ↦ WithLp.toLp 2 fun m : Fin 2 ↦
      c₀ m + a m * (x₀ + (i' : ℝ) * dx) + b m * (y₀ + (j' : ℝ) * dy) +
        p m * (x₀ + (i' : ℝ) * dx) ^ 2 + d m * (x₀ + (i' : ℝ) * dx) * (y₀ + (j' : ℝ) * dy) +
        q m * (y₀ + (j' : ℝ) * dy) ^ 2
     cornerVelGrad2D dx dy u i j k 0 = a k + 2 * p k * (x₀ + ((i : ℝ) + 1 / 2) * dx) +
        d k * (y₀ + ((j : ℝ) + 1 / 2) * dy) ∧
      cornerVelGrad2D dx dy u i j k 1 = b k + d k * (x₀ + ((i : ℝ) + 1 / 2) * dx) +
        2 * q k * (y₀ + ((j : ℝ) + 1 / 2) * dy)) := by
  dsimp only; refine ⟨?_, ?_⟩
  · simp only [cornerVelGrad2D_apply_zero, Int.cast_add, Int.cast_one]; field_simp [hdx]; ring
  · simp only [cornerVelGrad2D_apply_one, Int.cast_add, Int.cast_one]; field_simp [hdy]; ring
/-- Exactness of `cornerVelGrad2D` on arbitrary bilinear fields at $(x_{i+1/2}, y_{j+1/2})$. -/
theorem cornerVelGrad2D_bilinear {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0) (x₀ y₀ : ℝ)
    (c₀ a b d : Fin 2 → ℝ) (i j : ℤ) (k : Fin 2) :
    (let u : ℤ → ℤ → EuclideanSpace ℝ (Fin 2) := fun i' j' ↦ WithLp.toLp 2 fun m : Fin 2 ↦
      c₀ m + a m * (x₀ + (i' : ℝ) * dx) + b m * (y₀ + (j' : ℝ) * dy) +
        d m * (x₀ + (i' : ℝ) * dx) * (y₀ + (j' : ℝ) * dy)
     cornerVelGrad2D dx dy u i j k 0 = a k + d k * (y₀ + ((j : ℝ) + 1 / 2) * dy) ∧
      cornerVelGrad2D dx dy u i j k 1 = b k + d k * (x₀ + ((i : ℝ) + 1 / 2) * dx)) := by
  simpa using cornerVelGrad2D_quadratic hdx hdy x₀ y₀ c₀ a b 0 d 0 i j k
/-- Exactness of `faceVelGradX2D` on arbitrary bivariate quadratic polynomials at $(x_{i+1/2}, y_j)$
($\Delta x \ne 0$, $\Delta y \ne 0$). -/
theorem faceVelGradX2D_quadratic {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0) (x₀ y₀ : ℝ)
    (c₀ a b p d q : Fin 2 → ℝ) (i j : ℤ) (k : Fin 2) :
    (let u : ℤ → ℤ → EuclideanSpace ℝ (Fin 2) := fun i' j' ↦ WithLp.toLp 2 fun m : Fin 2 ↦
      c₀ m + a m * (x₀ + (i' : ℝ) * dx) + b m * (y₀ + (j' : ℝ) * dy) +
        p m * (x₀ + (i' : ℝ) * dx) ^ 2 + d m * (x₀ + (i' : ℝ) * dx) * (y₀ + (j' : ℝ) * dy) +
        q m * (y₀ + (j' : ℝ) * dy) ^ 2
     faceVelGradX2D dx dy u i j k 0 =
        a k + 2 * p k * (x₀ + ((i : ℝ) + 1 / 2) * dx) + d k * (y₀ + (j : ℝ) * dy) ∧
      faceVelGradX2D dx dy u i j k 1 =
        b k + d k * (x₀ + ((i : ℝ) + 1 / 2) * dx) + 2 * q k * (y₀ + (j : ℝ) * dy)) := by
  dsimp only
  have hlo := cornerVelGrad2D_quadratic hdx hdy x₀ y₀ c₀ a b p d q i (j - 1) k
  have hhi := cornerVelGrad2D_quadratic hdx hdy x₀ y₀ c₀ a b p d q i j k
  simp only [faceVelGradX2D_apply]
  exact ⟨by rw [hlo.1, hhi.1, Int.cast_sub, Int.cast_one]; ring,
    by rw [hlo.2, hhi.2, Int.cast_sub, Int.cast_one]; ring⟩
/-- Exactness of `faceVelGradX2D` on arbitrary bilinear fields at $(x_{i+1/2}, y_j)$. -/
theorem faceVelGradX2D_bilinear {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0) (x₀ y₀ : ℝ)
    (c₀ a b d : Fin 2 → ℝ) (i j : ℤ) (k : Fin 2) :
    (let u : ℤ → ℤ → EuclideanSpace ℝ (Fin 2) := fun i' j' ↦ WithLp.toLp 2 fun m : Fin 2 ↦
      c₀ m + a m * (x₀ + (i' : ℝ) * dx) + b m * (y₀ + (j' : ℝ) * dy) +
        d m * (x₀ + (i' : ℝ) * dx) * (y₀ + (j' : ℝ) * dy)
     faceVelGradX2D dx dy u i j k 0 = a k + d k * (y₀ + (j : ℝ) * dy) ∧
      faceVelGradX2D dx dy u i j k 1 = b k + d k * (x₀ + ((i : ℝ) + 1 / 2) * dx)) := by
  simpa using faceVelGradX2D_quadratic hdx hdy x₀ y₀ c₀ a b 0 d 0 i j k
/-- Exactness of `faceVelGradY2D` on arbitrary bivariate quadratic polynomials at $(x_i, y_{j+1/2})$
($\Delta x \ne 0$, $\Delta y \ne 0$). -/
theorem faceVelGradY2D_quadratic {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0) (x₀ y₀ : ℝ)
    (c₀ a b p d q : Fin 2 → ℝ) (i j : ℤ) (k : Fin 2) :
    (let u : ℤ → ℤ → EuclideanSpace ℝ (Fin 2) := fun i' j' ↦ WithLp.toLp 2 fun m : Fin 2 ↦
      c₀ m + a m * (x₀ + (i' : ℝ) * dx) + b m * (y₀ + (j' : ℝ) * dy) +
        p m * (x₀ + (i' : ℝ) * dx) ^ 2 + d m * (x₀ + (i' : ℝ) * dx) * (y₀ + (j' : ℝ) * dy) +
        q m * (y₀ + (j' : ℝ) * dy) ^ 2
     faceVelGradY2D dx dy u i j k 0 =
        a k + 2 * p k * (x₀ + (i : ℝ) * dx) + d k * (y₀ + ((j : ℝ) + 1 / 2) * dy) ∧
      faceVelGradY2D dx dy u i j k 1 =
        b k + d k * (x₀ + (i : ℝ) * dx) + 2 * q k * (y₀ + ((j : ℝ) + 1 / 2) * dy)) := by
  dsimp only
  have hlo := cornerVelGrad2D_quadratic hdx hdy x₀ y₀ c₀ a b p d q (i - 1) j k
  have hhi := cornerVelGrad2D_quadratic hdx hdy x₀ y₀ c₀ a b p d q i j k
  simp only [faceVelGradY2D_apply]
  exact ⟨by rw [hlo.1, hhi.1, Int.cast_sub, Int.cast_one]; ring,
    by rw [hlo.2, hhi.2, Int.cast_sub, Int.cast_one]; ring⟩
/-- Exactness of `faceVelGradY2D` on arbitrary bilinear fields at $(x_i, y_{j+1/2})$. -/
theorem faceVelGradY2D_bilinear {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0) (x₀ y₀ : ℝ)
    (c₀ a b d : Fin 2 → ℝ) (i j : ℤ) (k : Fin 2) :
    (let u : ℤ → ℤ → EuclideanSpace ℝ (Fin 2) := fun i' j' ↦ WithLp.toLp 2 fun m : Fin 2 ↦
      c₀ m + a m * (x₀ + (i' : ℝ) * dx) + b m * (y₀ + (j' : ℝ) * dy) +
        d m * (x₀ + (i' : ℝ) * dx) * (y₀ + (j' : ℝ) * dy)
     faceVelGradY2D dx dy u i j k 0 = a k + d k * (y₀ + ((j : ℝ) + 1 / 2) * dy) ∧
      faceVelGradY2D dx dy u i j k 1 = b k + d k * (x₀ + (i : ℝ) * dx)) := by
  simpa using faceVelGradY2D_quadratic hdx hdy x₀ y₀ c₀ a b 0 d 0 i j k
/-- Discrete `HMM` viscous stress tensor $\xi_{i+1/2,j}$ (`\eqref{eqn.tauVisc}`) on $(i+1/2, j)$.
-/
def discreteHmmStressX2D (dx dy : ℝ) (ρ : ℤ → ℤ → ℝ)
    (u : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) (i j : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let ρf := (ρ i j + ρ (i + 1) j) / 2; let gu := faceVelGradX2D dx dy u i j
  let gm := faceVelGradX2D dx dy (fun a b ↦ ρ a b • u a b) i j
  Matrix.of fun k l ↦ match k, l with
    | 0, 0 => 4 * ρf * gu 0 0 + gm 0 0 + gm 1 1 | 0, 1 => 2 * ρf * (gu 0 1 + gu 1 0)
    | 1, 0 => 2 * ρf * (gu 0 1 + gu 1 0) | 1, 1 => 4 * ρf * gu 1 1 + gm 1 1 + gm 0 0
theorem discreteHmmStressX2D_def (dx dy : ℝ) (ρ : ℤ → ℤ → ℝ)
    (u : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) (i j : ℤ) : discreteHmmStressX2D dx dy ρ u i j =
      let ρf := (ρ i j + ρ (i + 1) j) / 2; let gu := faceVelGradX2D dx dy u i j
      let gm := faceVelGradX2D dx dy (fun a b ↦ ρ a b • u a b) i j
      Matrix.of fun k l ↦ match k, l with
        | 0, 0 => 4 * ρf * gu 0 0 + gm 0 0 + gm 1 1 | 0, 1 => 2 * ρf * (gu 0 1 + gu 1 0)
        | 1, 0 => 2 * ρf * (gu 0 1 + gu 1 0) | 1, 1 => 4 * ρf * gu 1 1 + gm 1 1 + gm 0 0 := rfl
/-- Discrete `HMM` viscous stress tensor $\xi_{i,j+1/2}$ (`\eqref{eqn.tauVisc}`) on $(i, j+1/2)$.
-/
def discreteHmmStressY2D (dx dy : ℝ) (ρ : ℤ → ℤ → ℝ)
    (u : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) (i j : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let ρf := (ρ i j + ρ i (j + 1)) / 2; let gu := faceVelGradY2D dx dy u i j
  let gm := faceVelGradY2D dx dy (fun a b ↦ ρ a b • u a b) i j
  Matrix.of fun k l ↦ match k, l with
    | 0, 0 => 4 * ρf * gu 0 0 + gm 0 0 + gm 1 1 | 0, 1 => 2 * ρf * (gu 0 1 + gu 1 0)
    | 1, 0 => 2 * ρf * (gu 0 1 + gu 1 0) | 1, 1 => 4 * ρf * gu 1 1 + gm 1 1 + gm 0 0
theorem discreteHmmStressY2D_def (dx dy : ℝ) (ρ : ℤ → ℤ → ℝ)
    (u : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) (i j : ℤ) : discreteHmmStressY2D dx dy ρ u i j =
      let ρf := (ρ i j + ρ i (j + 1)) / 2; let gu := faceVelGradY2D dx dy u i j
      let gm := faceVelGradY2D dx dy (fun a b ↦ ρ a b • u a b) i j
      Matrix.of fun k l ↦ match k, l with
        | 0, 0 => 4 * ρf * gu 0 0 + gm 0 0 + gm 1 1 | 0, 1 => 2 * ρf * (gu 0 1 + gu 1 0)
        | 1, 0 => 2 * ρf * (gu 0 1 + gu 1 0) | 1, 1 => 4 * ρf * gu 1 1 + gm 1 1 + gm 0 0 := rfl
/-- Discrete `NS` viscous stress tensor $\xi^{\mathrm{NS}}_{i+1/2,j}$ (`\eqref{eqn.tauNS}`). -/
def discreteNsStressX2D (dx dy : ℝ) (ρ : ℤ → ℤ → ℝ)
    (u : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) (i j : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let ρf := (ρ i j + ρ (i + 1) j) / 2; let gu := faceVelGradX2D dx dy u i j
  Matrix.of fun k l ↦ match k, l with
    | 0, 0 => 2 * ρf * gu 0 0 | 0, 1 => ρf * (gu 0 1 + gu 1 0)
    | 1, 0 => ρf * (gu 0 1 + gu 1 0) | 1, 1 => 2 * ρf * gu 1 1
theorem discreteNsStressX2D_def (dx dy : ℝ) (ρ : ℤ → ℤ → ℝ)
    (u : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) (i j : ℤ) : discreteNsStressX2D dx dy ρ u i j =
      let ρf := (ρ i j + ρ (i + 1) j) / 2; let gu := faceVelGradX2D dx dy u i j
      Matrix.of fun k l ↦ match k, l with
        | 0, 0 => 2 * ρf * gu 0 0 | 0, 1 => ρf * (gu 0 1 + gu 1 0)
        | 1, 0 => ρf * (gu 0 1 + gu 1 0) | 1, 1 => 2 * ρf * gu 1 1 := rfl
/-- Discrete `NS` viscous stress tensor $\xi^{\mathrm{NS}}_{i,j+1/2}$ (`\eqref{eqn.tauNS}`). -/
def discreteNsStressY2D (dx dy : ℝ) (ρ : ℤ → ℤ → ℝ)
    (u : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) (i j : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let ρf := (ρ i j + ρ i (j + 1)) / 2; let gu := faceVelGradY2D dx dy u i j
  Matrix.of fun k l ↦ match k, l with
    | 0, 0 => 2 * ρf * gu 0 0 | 0, 1 => ρf * (gu 0 1 + gu 1 0)
    | 1, 0 => ρf * (gu 0 1 + gu 1 0) | 1, 1 => 2 * ρf * gu 1 1
theorem discreteNsStressY2D_def (dx dy : ℝ) (ρ : ℤ → ℤ → ℝ)
    (u : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)) (i j : ℤ) : discreteNsStressY2D dx dy ρ u i j =
      let ρf := (ρ i j + ρ i (j + 1)) / 2; let gu := faceVelGradY2D dx dy u i j
      Matrix.of fun k l ↦ match k, l with
        | 0, 0 => 2 * ρf * gu 0 0 | 0, 1 => ρf * (gu 0 1 + gu 1 0)
        | 1, 0 => ρf * (gu 0 1 + gu 1 0) | 1, 1 => 2 * ρf * gu 1 1 := rfl
@[simp] theorem discreteHmmStressX2D_const (dx dy ρ₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin 2))
    (i j : ℤ) : discreteHmmStressX2D dx dy (fun _ _ ↦ ρ₀) (fun _ _ ↦ u₀) i j = 0 := by
  ext k l; rw [discreteHmmStressX2D_def, show (fun _ _ : ℤ ↦ ρ₀ • u₀) = fun _ _ ↦ ρ₀ • u₀ from rfl,
    faceVelGradX2D_const]; fin_cases k <;> fin_cases l <;> simp
@[simp] theorem discreteHmmStressY2D_const (dx dy ρ₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin 2))
    (i j : ℤ) : discreteHmmStressY2D dx dy (fun _ _ ↦ ρ₀) (fun _ _ ↦ u₀) i j = 0 := by
  ext k l; rw [discreteHmmStressY2D_def, show (fun _ _ : ℤ ↦ ρ₀ • u₀) = fun _ _ ↦ ρ₀ • u₀ from rfl,
    faceVelGradY2D_const]; fin_cases k <;> fin_cases l <;> simp
@[simp] theorem discreteNsStressX2D_const (dx dy : ℝ) (ρ : ℤ → ℤ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin 2)) (i j : ℤ) :
    discreteNsStressX2D dx dy ρ (fun _ _ ↦ u₀) i j = 0 := by
  ext k l; rw [discreteNsStressX2D_def, faceVelGradX2D_const]; fin_cases k <;> fin_cases l <;> simp
@[simp] theorem discreteNsStressY2D_const (dx dy : ℝ) (ρ : ℤ → ℤ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin 2)) (i j : ℤ) :
    discreteNsStressY2D dx dy ρ (fun _ _ ↦ u₀) i j = 0 := by
  ext k l; rw [discreteNsStressY2D_def, faceVelGradY2D_const]; fin_cases k <;> fin_cases l <;> simp

private lemma spacePartial_quad_2d (l : Fin 2) (c₀ a b p d q : ℝ)
    (pt : ℝ × EuclideanSpace ℝ (Fin 2)) :
    spacePartial l (fun r : ℝ × EuclideanSpace ℝ (Fin 2) ↦ c₀ + a * r.2 0 + b * r.2 1 +
        p * (r.2 0) ^ 2 + d * r.2 0 * r.2 1 + q * (r.2 1) ^ 2) pt = match l with
      | 0 => a + 2 * p * pt.2 0 + d * pt.2 1 | 1 => b + d * pt.2 0 + 2 * q * pt.2 1 := by
  let f₀ := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 pt.2 (0 : Fin 2)
  let f₁ := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 pt.2 (1 : Fin 2)
  have hf := ((((((hasFDerivAt_const c₀ pt.2).add (f₀.const_mul a)).add
    (f₁.const_mul b)).add ((f₀.pow 2).const_mul p)).add
    ((f₀.const_mul d).mul f₁)).add ((f₁.pow 2).const_mul q))
  have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ c₀ + a * (pt.1, y).2 0 + b * (pt.1, y).2 1 +
      p * (pt.1, y).2 0 ^ 2 + d * (pt.1, y).2 0 * (pt.1, y).2 1 + q * (pt.1, y).2 1 ^ 2) =
      ((((((fun _ ↦ c₀) + fun y ↦ a * y 0) + fun y ↦ b * y 1) + fun y ↦ p * y 0 ^ 2) +
        (fun y ↦ d * y 0) * fun y ↦ y 1) + fun y ↦ q * y 1 ^ 2) := rfl
  rw [spacePartial_def, heq, hf.fderiv]; fin_cases l <;> simp <;> ring

private lemma spacePartial_affine_vec_2d (c₀ a b : Fin 2 → ℝ) (pt : ℝ × EuclideanSpace ℝ (Fin 2))
    (k l : Fin 2) : spacePartial l (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (WithLp.toLp 2
        (fun m : Fin 2 ↦ c₀ m + a m * q.2 0 + b m * q.2 1) : EuclideanSpace ℝ (Fin 2)) k) pt =
      match l with | 0 => a k | 1 => b k := by
  simpa using spacePartial_quad_2d l (c₀ k) (a k) (b k) 0 0 0 pt

private lemma spaceDiv_prod_affine_2d (r₀ rx ry : ℝ) (c₀ a b : Fin 2 → ℝ)
    (pt : ℝ × EuclideanSpace ℝ (Fin 2)) :
    spaceDiv (fun r : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (r₀ + rx * r.2 0 + ry * r.2 1) •
        WithLp.toLp 2 (fun m : Fin 2 ↦ c₀ m + a m * r.2 0 + b m * r.2 1)) pt =
      (r₀ * a 0 + rx * c₀ 0 + 2 * (rx * a 0) * pt.2 0 + (rx * b 0 + ry * a 0) * pt.2 1) +
        (r₀ * b 1 + ry * c₀ 1 + (rx * b 1 + ry * a 1) * pt.2 0 + 2 * (ry * b 1) * pt.2 1) := by
  have h : ∀ m : Fin 2, (fun r : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      ((r₀ + rx * r.2 0 + ry * r.2 1) •
        WithLp.toLp 2 (fun k : Fin 2 ↦ c₀ k + a k * r.2 0 + b k * r.2 1)) m) =
      fun r ↦ r₀ * c₀ m + (r₀ * a m + rx * c₀ m) * r.2 0 + (r₀ * b m + ry * c₀ m) * r.2 1 +
        (rx * a m) * (r.2 0) ^ 2 + (rx * b m + ry * a m) * r.2 0 * r.2 1 +
        (ry * b m) * (r.2 1) ^ 2 := fun m ↦ by ext r; simp; ring
  rw [spaceDiv_def, Fin.sum_univ_two, h 0, h 1, spacePartial_quad_2d, spacePartial_quad_2d]

private lemma prod_affine_grid_eq (dx dy x₀ y₀ r₀ rx ry : ℝ) (c₀ a b : Fin 2 → ℝ) :
    (fun i' j' : ℤ ↦ (r₀ + rx * (x₀ + (i' : ℝ) * dx) + ry * (y₀ + (j' : ℝ) * dy)) •
        WithLp.toLp 2 fun k : Fin 2 ↦
          c₀ k + a k * (x₀ + (i' : ℝ) * dx) + b k * (y₀ + (j' : ℝ) * dy)) =
      fun i' j' : ℤ ↦ WithLp.toLp 2 fun k : Fin 2 ↦ r₀ * c₀ k +
        (r₀ * a k + rx * c₀ k) * (x₀ + (i' : ℝ) * dx) +
        (r₀ * b k + ry * c₀ k) * (y₀ + (j' : ℝ) * dy) + (rx * a k) * (x₀ + (i' : ℝ) * dx) ^ 2 +
        (rx * b k + ry * a k) * (x₀ + (i' : ℝ) * dx) * (y₀ + (j' : ℝ) * dy) +
        (ry * b k) * (y₀ + (j' : ℝ) * dy) ^ 2 := by
  ext i' j' k; simp only [PiLp.smul_apply, smul_eq_mul]; ring

private lemma discreteHmmStress_affine_core (ρf r₀ rx ry px py : ℝ) (c₀ a b : Fin 2 → ℝ)
    (t : ℝ) (gu gm : Matrix (Fin 2) (Fin 2) ℝ)
    (hρf : ρf = r₀ + rx * px + ry * py)
    (hgu : ∀ k l : Fin 2, gu k l = match l with | 0 => a k | 1 => b k)
    (hgm0 : gm 0 0 = r₀ * a 0 + rx * c₀ 0 + 2 * (rx * a 0) * px + (rx * b 0 + ry * a 0) * py)
    (hgm1 : gm 1 1 = r₀ * b 1 + ry * c₀ 1 + (rx * b 1 + ry * a 1) * px + 2 * (ry * b 1) * py) :
    (Matrix.of fun k l ↦ match k, l with
        | 0, 0 => 4 * ρf * gu 0 0 + gm 0 0 + gm 1 1 | 0, 1 => 2 * ρf * (gu 0 1 + gu 1 0)
        | 1, 0 => 2 * ρf * (gu 0 1 + gu 1 0) | 1, 1 => 4 * ρf * gu 1 1 + gm 1 1 + gm 0 0) =
      hmmStress2D (fun p ↦ r₀ + rx * p.2 0 + ry * p.2 1)
        (fun p ↦ WithLp.toLp 2 fun m : Fin 2 ↦ c₀ m + a m * p.2 0 + b m * p.2 1)
        (t, WithLp.toLp 2 ![px, py]) := by
  ext k l; rw [hmmStress2D_apply, hmmViscousStress_apply]; dsimp only [Matrix.of_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hρf, hgu 0 0, hgu 0 1, hgu 1 0, hgu 1 1,
    hgm0, hgm1, spacePartial_affine_vec_2d, spaceDiv_prod_affine_2d]
  match k, l with
  | 0, 0 => simp only [ite_true, one_mul]; ring
  | 0, 1 => simp only [(by decide : ¬((0 : Fin 2) = 1)), ite_false, one_mul]; ring
  | 1, 0 => simp only [(by decide : ¬((1 : Fin 2) = 0)), ite_false, one_mul]; ring
  | 1, 1 => simp only [ite_true, one_mul]; ring

private lemma discreteNsStress_affine_core (ρf r₀ rx ry px py : ℝ) (c₀ a b : Fin 2 → ℝ)
    (t : ℝ) (gu : Matrix (Fin 2) (Fin 2) ℝ) (hρf : ρf = r₀ + rx * px + ry * py)
    (hgu : ∀ k l : Fin 2, gu k l = match l with | 0 => a k | 1 => b k) :
    (Matrix.of fun k l ↦ match k, l with
        | 0, 0 => 2 * ρf * gu 0 0 | 0, 1 => ρf * (gu 0 1 + gu 1 0)
        | 1, 0 => ρf * (gu 0 1 + gu 1 0) | 1, 1 => 2 * ρf * gu 1 1) =
      nsStress2D (fun p ↦ r₀ + rx * p.2 0 + ry * p.2 1)
        (fun p ↦ WithLp.toLp 2 fun m : Fin 2 ↦ c₀ m + a m * p.2 0 + b m * p.2 1)
        (t, WithLp.toLp 2 ![px, py]) := by
  ext k l; rw [nsStress2D_apply, nsViscousStress_apply]; dsimp only [Matrix.of_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hρf, hgu 0 0, hgu 0 1, hgu 1 0, hgu 1 1,
    spacePartial_affine_vec_2d]
  match k, l with
  | 0, 0 => simp only [one_mul]; ring
  | 0, 1 => simp only [one_mul]
  | 1, 0 => simp only [one_mul]; ring
  | 1, 1 => simp only [one_mul]; ring

/-- Exact agreement between `discreteHmmStressX2D` and `hmmStress2D` at $\mathbf{x}_{i+1/2,j}$
for arbitrary affine density and velocity fields ($\Delta x \ne 0$, $\Delta y \ne 0$). -/
theorem discreteHmmStressX2D_affine_eq_hmmStress2D {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (x₀ y₀ t r₀ rx ry : ℝ) (c₀ a b : Fin 2 → ℝ) (i j : ℤ) :
    (let ρCont : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ r₀ + rx * p.2 0 + ry * p.2 1
     let uCont : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p ↦
       WithLp.toLp 2 fun m : Fin 2 ↦ c₀ m + a m * p.2 0 + b m * p.2 1
     let grid : ℤ → ℤ → EuclideanSpace ℝ (Fin 2) := fun i' j' ↦
       WithLp.toLp 2 ![x₀ + (i' : ℝ) * dx, y₀ + (j' : ℝ) * dy]
     let xFace : EuclideanSpace ℝ (Fin 2) :=
       WithLp.toLp 2 ![x₀ + ((i : ℝ) + 1 / 2) * dx, y₀ + (j : ℝ) * dy]
     discreteHmmStressX2D dx dy (fun i' j' ↦ ρCont (t, grid i' j'))
       (fun i' j' ↦ uCont (t, grid i' j')) i j = hmmStress2D ρCont uCont (t, xFace)) := by
  dsimp only; rw [discreteHmmStressX2D_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine discreteHmmStress_affine_core _ r₀ rx ry (x₀ + ((i : ℝ) + 1 / 2) * dx)
    (y₀ + (j : ℝ) * dy) c₀ a b t _ _ (by simp [Int.cast_add, Int.cast_one]; ring)
    (fun k l ↦ by
      have hq := faceVelGradX2D_bilinear hdx hdy x₀ y₀ c₀ a b 0 i j k
      fin_cases l <;> [simpa using hq.1; simpa using hq.2]) ?_ ?_
  · rw [congrArg (fun v ↦ faceVelGradX2D dx dy v i j 0 0) (prod_affine_grid_eq ..)]
    exact (faceVelGradX2D_quadratic hdx hdy x₀ y₀ _ _ _ _ _ _ i j 0).1
  · rw [congrArg (fun v ↦ faceVelGradX2D dx dy v i j 1 1) (prod_affine_grid_eq ..)]
    exact (faceVelGradX2D_quadratic hdx hdy x₀ y₀ _ _ _ _ _ _ i j 1).2

/-- Exact agreement between `discreteHmmStressY2D` and `hmmStress2D` at $\mathbf{x}_{i,j+1/2}$
for arbitrary affine density and velocity fields ($\Delta x \ne 0$, $\Delta y \ne 0$). -/
theorem discreteHmmStressY2D_affine_eq_hmmStress2D {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (x₀ y₀ t r₀ rx ry : ℝ) (c₀ a b : Fin 2 → ℝ) (i j : ℤ) :
    (let ρCont : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ r₀ + rx * p.2 0 + ry * p.2 1
     let uCont : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p ↦
       WithLp.toLp 2 fun m : Fin 2 ↦ c₀ m + a m * p.2 0 + b m * p.2 1
     let grid : ℤ → ℤ → EuclideanSpace ℝ (Fin 2) := fun i' j' ↦
       WithLp.toLp 2 ![x₀ + (i' : ℝ) * dx, y₀ + (j' : ℝ) * dy]
     let yFace : EuclideanSpace ℝ (Fin 2) :=
       WithLp.toLp 2 ![x₀ + (i : ℝ) * dx, y₀ + ((j : ℝ) + 1 / 2) * dy]
     discreteHmmStressY2D dx dy (fun i' j' ↦ ρCont (t, grid i' j'))
       (fun i' j' ↦ uCont (t, grid i' j')) i j = hmmStress2D ρCont uCont (t, yFace)) := by
  dsimp only; rw [discreteHmmStressY2D_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine discreteHmmStress_affine_core _ r₀ rx ry (x₀ + (i : ℝ) * dx)
    (y₀ + ((j : ℝ) + 1 / 2) * dy) c₀ a b t _ _ (by simp [Int.cast_add, Int.cast_one]; ring)
    (fun k l ↦ by
      have hq := faceVelGradY2D_bilinear hdx hdy x₀ y₀ c₀ a b 0 i j k
      fin_cases l <;> [simpa using hq.1; simpa using hq.2]) ?_ ?_
  · rw [congrArg (fun v ↦ faceVelGradY2D dx dy v i j 0 0) (prod_affine_grid_eq ..)]
    exact (faceVelGradY2D_quadratic hdx hdy x₀ y₀ _ _ _ _ _ _ i j 0).1
  · rw [congrArg (fun v ↦ faceVelGradY2D dx dy v i j 1 1) (prod_affine_grid_eq ..)]
    exact (faceVelGradY2D_quadratic hdx hdy x₀ y₀ _ _ _ _ _ _ i j 1).2

/-- Exact agreement between `discreteNsStressX2D` and `nsStress2D` at $\mathbf{x}_{i+1/2,j}$
for arbitrary affine density and velocity fields ($\Delta x \ne 0$, $\Delta y \ne 0$). -/
theorem discreteNsStressX2D_affine_eq_nsStress2D {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (x₀ y₀ t r₀ rx ry : ℝ) (c₀ a b : Fin 2 → ℝ) (i j : ℤ) :
    (let ρCont : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ r₀ + rx * p.2 0 + ry * p.2 1
     let uCont : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p ↦
       WithLp.toLp 2 fun m : Fin 2 ↦ c₀ m + a m * p.2 0 + b m * p.2 1
     let grid : ℤ → ℤ → EuclideanSpace ℝ (Fin 2) := fun i' j' ↦
       WithLp.toLp 2 ![x₀ + (i' : ℝ) * dx, y₀ + (j' : ℝ) * dy]
     let xFace : EuclideanSpace ℝ (Fin 2) :=
       WithLp.toLp 2 ![x₀ + ((i : ℝ) + 1 / 2) * dx, y₀ + (j : ℝ) * dy]
     discreteNsStressX2D dx dy (fun i' j' ↦ ρCont (t, grid i' j'))
       (fun i' j' ↦ uCont (t, grid i' j')) i j = nsStress2D ρCont uCont (t, xFace)) := by
  dsimp only; rw [discreteNsStressX2D_def]
  exact discreteNsStress_affine_core _ r₀ rx ry (x₀ + ((i : ℝ) + 1 / 2) * dx)
    (y₀ + (j : ℝ) * dy) c₀ a b t _ (by simp [Int.cast_add, Int.cast_one]; ring)
    (fun k l ↦ by
      have hq := faceVelGradX2D_bilinear hdx hdy x₀ y₀ c₀ a b 0 i j k
      fin_cases l <;> [simpa using hq.1; simpa using hq.2])

/-- Exact agreement between `discreteNsStressY2D` and `nsStress2D` at $\mathbf{x}_{i,j+1/2}$
for arbitrary affine density and velocity fields ($\Delta x \ne 0$, $\Delta y \ne 0$). -/
theorem discreteNsStressY2D_affine_eq_nsStress2D {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (x₀ y₀ t r₀ rx ry : ℝ) (c₀ a b : Fin 2 → ℝ) (i j : ℤ) :
    (let ρCont : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ r₀ + rx * p.2 0 + ry * p.2 1
     let uCont : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p ↦
       WithLp.toLp 2 fun m : Fin 2 ↦ c₀ m + a m * p.2 0 + b m * p.2 1
     let grid : ℤ → ℤ → EuclideanSpace ℝ (Fin 2) := fun i' j' ↦
       WithLp.toLp 2 ![x₀ + (i' : ℝ) * dx, y₀ + (j' : ℝ) * dy]
     let yFace : EuclideanSpace ℝ (Fin 2) :=
       WithLp.toLp 2 ![x₀ + (i : ℝ) * dx, y₀ + ((j : ℝ) + 1 / 2) * dy]
     discreteNsStressY2D dx dy (fun i' j' ↦ ρCont (t, grid i' j'))
       (fun i' j' ↦ uCont (t, grid i' j')) i j = nsStress2D ρCont uCont (t, yFace)) := by
  dsimp only; rw [discreteNsStressY2D_def]
  exact discreteNsStress_affine_core _ r₀ rx ry (x₀ + (i : ℝ) * dx)
    (y₀ + ((j : ℝ) + 1 / 2) * dy) c₀ a b t _ (by simp [Int.cast_add, Int.cast_one]; ring)
    (fun k l ↦ by
      have hq := faceVelGradY2D_bilinear hdx hdy x₀ y₀ c₀ a b 0 i j k
      fin_cases l <;> [simpa using hq.1; simpa using hq.2])

/-- Explicit 2D finite-volume `HMM` time step (`\eqref{eqn.rhomult}`, `\eqref{eqn_momx}`,
`\eqref{eqn_momy}` with $\tau_{\mathrm{HMM}}$ from `\eqref{eq:euler_sys}`). -/
def hmmUpdate2D (τ_hmm R T dt dx dy : ℝ) (lamX lamY : ℤ → ℤ → ℝ)
    (Q : ℤ → ℤ → Fin 3 → ℝ) (i j : ℤ) : Fin 3 → ℝ :=
  let ρ := fun a b ↦ Q a b 0; let u := fun a b ↦ hmmVelocityOfState2D (Q a b)
  let hyp := fvExplicitOp2D dt dx dy (hmmConsFluxX2D R T) (hmmConsFluxY2D R T) lamX lamY Q i j
  let ξx := discreteHmmStressX2D dx dy ρ u; let ξy := discreteHmmStressY2D dx dy ρ u
  fun k ↦ match k with
    | 0 => hyp 0
    | 1 => hyp 1 + τ_hmm * ((dt / dx) * (ξx i j 0 0 - ξx (i - 1) j 0 0) +
        (dt / dy) * (ξy i j 1 0 - ξy i (j - 1) 1 0))
    | 2 => hyp 2 + τ_hmm * ((dt / dx) * (ξx i j 0 1 - ξx (i - 1) j 0 1) +
        (dt / dy) * (ξy i j 1 1 - ξy i (j - 1) 1 1))
theorem hmmUpdate2D_def (τ_hmm R T dt dx dy : ℝ) (lamX lamY : ℤ → ℤ → ℝ)
    (Q : ℤ → ℤ → Fin 3 → ℝ) (i j : ℤ) : hmmUpdate2D τ_hmm R T dt dx dy lamX lamY Q i j =
      let ρ := fun a b ↦ Q a b 0; let u := fun a b ↦ hmmVelocityOfState2D (Q a b)
      let hyp := fvExplicitOp2D dt dx dy (hmmConsFluxX2D R T) (hmmConsFluxY2D R T) lamX lamY Q i j
      let ξx := discreteHmmStressX2D dx dy ρ u; let ξy := discreteHmmStressY2D dx dy ρ u
      fun k ↦ match k with
        | 0 => hyp 0
        | 1 => hyp 1 + τ_hmm * ((dt / dx) * (ξx i j 0 0 - ξx (i - 1) j 0 0) +
            (dt / dy) * (ξy i j 1 0 - ξy i (j - 1) 1 0))
        | 2 => hyp 2 + τ_hmm * ((dt / dx) * (ξx i j 0 1 - ξx (i - 1) j 0 1) +
            (dt / dy) * (ξy i j 1 1 - ξy i (j - 1) 1 1)) := rfl
@[simp, grind =] theorem hmmUpdate2D_zero (τ_hmm R T dt dx dy : ℝ) (lamX lamY : ℤ → ℤ → ℝ)
    (Q : ℤ → ℤ → Fin 3 → ℝ) (i j : ℤ) : hmmUpdate2D τ_hmm R T dt dx dy lamX lamY Q i j 0 =
      fvExplicitOp2D dt dx dy (hmmConsFluxX2D R T) (hmmConsFluxY2D R T) lamX lamY Q i j 0 := rfl
@[simp] theorem hmmUpdate2D_const (τ_hmm R T dt dx dy : ℝ) (lamX lamY : ℤ → ℤ → ℝ)
    (q₀ : Fin 3 → ℝ) (i j : ℤ) :
    hmmUpdate2D τ_hmm R T dt dx dy lamX lamY (fun _ _ ↦ q₀) i j = q₀ := by
  ext k; rw [hmmUpdate2D_def]; fin_cases k
  · simp
  · simp [discreteHmmStressX2D_const, discreteHmmStressY2D_const]
  · simp [discreteHmmStressX2D_const, discreteHmmStressY2D_const]

/-- Explicit 2D finite-volume isentropic Navier--Stokes time step (`Section 4.2.1`). -/
def nsUpdate2D (eps R T dt dx dy : ℝ) (lamX lamY : ℤ → ℤ → ℝ)
    (Q : ℤ → ℤ → Fin 3 → ℝ) (i j : ℤ) : Fin 3 → ℝ :=
  let ρ := fun a b ↦ Q a b 0; let u := fun a b ↦ hmmVelocityOfState2D (Q a b)
  let hyp := fvExplicitOp2D dt dx dy (hmmConsFluxX2D R T) (hmmConsFluxY2D R T) lamX lamY Q i j
  let ξx := discreteNsStressX2D dx dy ρ u; let ξy := discreteNsStressY2D dx dy ρ u
  fun k ↦ match k with
    | 0 => hyp 0
    | 1 => hyp 1 + (eps * R * T) * ((dt / dx) * (ξx i j 0 0 - ξx (i - 1) j 0 0) +
        (dt / dy) * (ξy i j 1 0 - ξy i (j - 1) 1 0))
    | 2 => hyp 2 + (eps * R * T) * ((dt / dx) * (ξx i j 0 1 - ξx (i - 1) j 0 1) +
        (dt / dy) * (ξy i j 1 1 - ξy i (j - 1) 1 1))
theorem nsUpdate2D_def (eps R T dt dx dy : ℝ) (lamX lamY : ℤ → ℤ → ℝ)
    (Q : ℤ → ℤ → Fin 3 → ℝ) (i j : ℤ) : nsUpdate2D eps R T dt dx dy lamX lamY Q i j =
      let ρ := fun a b ↦ Q a b 0; let u := fun a b ↦ hmmVelocityOfState2D (Q a b)
      let hyp := fvExplicitOp2D dt dx dy (hmmConsFluxX2D R T) (hmmConsFluxY2D R T) lamX lamY Q i j
      let ξx := discreteNsStressX2D dx dy ρ u; let ξy := discreteNsStressY2D dx dy ρ u
      fun k ↦ match k with
        | 0 => hyp 0
        | 1 => hyp 1 + (eps * R * T) * ((dt / dx) * (ξx i j 0 0 - ξx (i - 1) j 0 0) +
            (dt / dy) * (ξy i j 1 0 - ξy i (j - 1) 1 0))
        | 2 => hyp 2 + (eps * R * T) * ((dt / dx) * (ξx i j 0 1 - ξx (i - 1) j 0 1) +
            (dt / dy) * (ξy i j 1 1 - ξy i (j - 1) 1 1)) := rfl
@[simp, grind =] theorem nsUpdate2D_zero (eps R T dt dx dy : ℝ) (lamX lamY : ℤ → ℤ → ℝ)
    (Q : ℤ → ℤ → Fin 3 → ℝ) (i j : ℤ) : nsUpdate2D eps R T dt dx dy lamX lamY Q i j 0 =
      fvExplicitOp2D dt dx dy (hmmConsFluxX2D R T) (hmmConsFluxY2D R T) lamX lamY Q i j 0 := rfl
@[simp] theorem nsUpdate2D_const (eps R T dt dx dy : ℝ) (lamX lamY : ℤ → ℤ → ℝ)
    (q₀ : Fin 3 → ℝ) (i j : ℤ) :
    nsUpdate2D eps R T dt dx dy lamX lamY (fun _ _ ↦ q₀) i j = q₀ := by
  ext k; rw [nsUpdate2D_def]; fin_cases k
  · simp
  · simp [discreteNsStressX2D_const, discreteNsStressY2D_const]
  · simp [discreteNsStressX2D_const, discreteNsStressY2D_const]

private lemma faceVelGradX2D_periodic_x {dx dy : ℝ} {Nx : ℕ}
    {u : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)} (hux : ∀ i j, u (i + Nx) j = u i j) (i j : ℤ) :
    faceVelGradX2D dx dy u (i + Nx) j = faceVelGradX2D dx dy u i j := by
  have hc : ∀ a b, cornerVelGrad2D dx dy u (a + Nx) b = cornerVelGrad2D dx dy u a b := fun a b ↦ by
    ext k l; fin_cases l <;>
      simp [show a + (Nx : ℤ) + 1 = (a + 1) + (Nx : ℤ) by ring, hux]
  rw [faceVelGradX2D_eq_half_sum, faceVelGradX2D_eq_half_sum, hc, hc]

private lemma faceVelGradY2D_periodic_y {dx dy : ℝ} {Ny : ℕ}
    {u : ℤ → ℤ → EuclideanSpace ℝ (Fin 2)} (huy : ∀ i j, u i (j + Ny) = u i j) (i j : ℤ) :
    faceVelGradY2D dx dy u i (j + Ny) = faceVelGradY2D dx dy u i j := by
  have hc : ∀ a b, cornerVelGrad2D dx dy u a (b + Ny) = cornerVelGrad2D dx dy u a b := fun a b ↦ by
    ext k l; fin_cases l <;>
      simp [show b + (Ny : ℤ) + 1 = (b + 1) + (Ny : ℤ) by ring, huy]
  rw [faceVelGradY2D_eq_half_sum, faceVelGradY2D_eq_half_sum, hc, hc]

private lemma sum_periodic_viscous_system {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (c dt dx dy : ℝ) (hyp Q : ℤ → ℤ → Fin 3 → ℝ) (ξx ξy : ℤ → ℤ → Matrix (Fin 2) (Fin 2) ℝ)
    (hhyp : ∑ i ∈ Finset.Icc (0 : ℤ) ((Nx : ℤ) - 1),
        ∑ j ∈ Finset.Icc (0 : ℤ) ((Ny : ℤ) - 1), hyp i j =
      ∑ i ∈ Finset.Icc (0 : ℤ) ((Nx : ℤ) - 1), ∑ j ∈ Finset.Icc (0 : ℤ) ((Ny : ℤ) - 1), Q i j)
    (hξx : ∀ i j, ξx (i + Nx) j = ξx i j) (hξy : ∀ i j, ξy i (j + Ny) = ξy i j) :
    ∑ i ∈ Finset.Icc (0 : ℤ) ((Nx : ℤ) - 1), ∑ j ∈ Finset.Icc (0 : ℤ) ((Ny : ℤ) - 1),
        (fun k : Fin 3 ↦ match k with
          | 0 => hyp i j 0
          | 1 => hyp i j 1 + c * ((dt / dx) * (ξx i j 0 0 - ξx (i - 1) j 0 0) +
              (dt / dy) * (ξy i j 1 0 - ξy i (j - 1) 1 0))
          | 2 => hyp i j 2 + c * ((dt / dx) * (ξx i j 0 1 - ξx (i - 1) j 0 1) +
              (dt / dy) * (ξy i j 1 1 - ξy i (j - 1) 1 1))) =
      ∑ i ∈ Finset.Icc (0 : ℤ) ((Nx : ℤ) - 1), ∑ j ∈ Finset.Icc (0 : ℤ) ((Ny : ℤ) - 1), Q i j := by
  have hstep : ∀ l : Fin 2, ∑ i ∈ Finset.Icc (0 : ℤ) ((Nx : ℤ) - 1),
      ∑ j ∈ Finset.Icc (0 : ℤ) ((Ny : ℤ) - 1), (hyp i j l.succ +
        c * ((dt / dx) * (ξx i j 0 l - ξx (i - 1) j 0 l) +
          (dt / dy) * (ξy i j 1 l - ξy i (j - 1) 1 l))) =
      ∑ i ∈ Finset.Icc (0 : ℤ) ((Nx : ℤ) - 1),
        ∑ j ∈ Finset.Icc (0 : ℤ) ((Ny : ℤ) - 1), Q i j l.succ := fun l ↦ by
    have hhyp_l := congrArg (fun v : Fin 3 → ℝ ↦ v l.succ) hhyp
    simp only [Finset.sum_apply] at hhyp_l
    have hy : ∀ i, ∑ j ∈ Finset.Icc (0 : ℤ) ((Ny : ℤ) - 1), (hyp i j l.succ +
        c * ((dt / dx) * (ξx i j 0 l - ξx (i - 1) j 0 l) +
          (dt / dy) * (ξy i j 1 l - ξy i (j - 1) 1 l))) =
        ∑ j ∈ Finset.Icc (0 : ℤ) ((Ny : ℤ) - 1),
          (hyp i j l.succ + c * ((dt / dx) * (ξx i j 0 l - ξx (i - 1) j 0 l))) := fun i ↦ by
      have hy0 := sum_Icc_sub_pred_periodic (fun j ↦ ξy i j 1 l) hNy (fun j ↦ by rw [hξy])
      simp_rw [mul_add, ← add_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hy0, mul_zero,
        add_zero]
    have hx0 : ∑ i ∈ Finset.Icc (0 : ℤ) ((Nx : ℤ) - 1),
        ∑ j ∈ Finset.Icc (0 : ℤ) ((Ny : ℤ) - 1), (ξx i j 0 l - ξx (i - 1) j 0 l) = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ ↦
        sum_Icc_sub_pred_periodic (fun i ↦ ξx i j 0 l) hNx (fun i ↦ by rw [hξx])
    simp_rw [hy, Finset.sum_add_distrib, ← Finset.mul_sum, hx0, mul_zero, add_zero, hhyp_l]
  ext k; simp only [Finset.sum_apply]; fin_cases k
  · simpa [Finset.sum_apply] using congrArg (fun v : Fin 3 → ℝ ↦ v 0) hhyp
  · exact hstep 0
  · exact hstep 1

/-- Exact 2D periodic discrete conservation of mass, $x$-momentum, and $y$-momentum for
`hmmUpdate2D` on `Icc 0 (Nx - 1) × Icc 0 (Ny - 1)` (`0 < Nx`, `0 < Ny`). -/
theorem sum_periodic_hmmUpdate2D (τ_hmm R T dt dx dy : ℝ)
    {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) {lamX lamY : ℤ → ℤ → ℝ} {Q : ℤ → ℤ → Fin 3 → ℝ}
    (hQx : ∀ i j, Q (i + Nx) j = Q i j) (hQy : ∀ i j, Q i (j + Ny) = Q i j)
    (hlx : ∀ i j, lamX (i + Nx) j = lamX i j) (hly : ∀ i j, lamY i (j + Ny) = lamY i j) :
    ∑ i ∈ Finset.Icc (0 : ℤ) ((Nx : ℤ) - 1), ∑ j ∈ Finset.Icc (0 : ℤ) ((Ny : ℤ) - 1),
        hmmUpdate2D τ_hmm R T dt dx dy lamX lamY Q i j =
      ∑ i ∈ Finset.Icc (0 : ℤ) ((Nx : ℤ) - 1),
        ∑ j ∈ Finset.Icc (0 : ℤ) ((Ny : ℤ) - 1), Q i j := by
  refine sum_periodic_viscous_system hNx hNy τ_hmm dt dx dy _ Q _ _
    (sum_periodic_fvExplicitOp2D dt dx dy hNx hNy (hmmConsFluxX2D R T) (hmmConsFluxY2D R T)
      hQx hQy hlx hly) (fun i j ↦ ?_) (fun i j ↦ ?_)
  · rw [discreteHmmStressX2D_def, discreteHmmStressX2D_def,
      show i + (Nx : ℤ) + 1 = (i + 1) + (Nx : ℤ) by ring, hQx, hQx,
      faceVelGradX2D_periodic_x (fun a b ↦ by rw [hQx]),
      faceVelGradX2D_periodic_x (fun a b ↦ by rw [hQx])]
  · rw [discreteHmmStressY2D_def, discreteHmmStressY2D_def,
      show j + (Ny : ℤ) + 1 = (j + 1) + (Ny : ℤ) by ring, hQy, hQy,
      faceVelGradY2D_periodic_y (fun a b ↦ by rw [hQy]),
      faceVelGradY2D_periodic_y (fun a b ↦ by rw [hQy])]

/-- Exact 2D periodic discrete conservation for `hmmUpdate2D` over `Fin Nx × Fin Ny`
(`0 < Nx`, `0 < Ny`). -/
theorem sum_fin_periodic_hmmUpdate2D (τ_hmm R T dt dx dy : ℝ)
    {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) {lamX lamY : ℤ → ℤ → ℝ} {Q : ℤ → ℤ → Fin 3 → ℝ}
    (hQx : ∀ i j, Q (i + Nx) j = Q i j) (hQy : ∀ i j, Q i (j + Ny) = Q i j)
    (hlx : ∀ i j, lamX (i + Nx) j = lamX i j) (hly : ∀ i j, lamY i (j + Ny) = lamY i j) :
    ∑ i : Fin Nx, ∑ j : Fin Ny, hmmUpdate2D τ_hmm R T dt dx dy lamX lamY Q (i : ℤ) (j : ℤ) =
      ∑ i : Fin Nx, ∑ j : Fin Ny, Q (i : ℤ) (j : ℤ) := by
  rw [sum_fin_2d_eq_sum_Icc, sum_fin_2d_eq_sum_Icc]
  exact sum_periodic_hmmUpdate2D τ_hmm R T dt dx dy hNx hNy hQx hQy hlx hly

/-- Exact 2D periodic discrete conservation of mass, $x$-momentum, and $y$-momentum for
`nsUpdate2D` on `Icc 0 (Nx - 1) × Icc 0 (Ny - 1)` (`0 < Nx`, `0 < Ny`). -/
theorem sum_periodic_nsUpdate2D (eps R T dt dx dy : ℝ)
    {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) {lamX lamY : ℤ → ℤ → ℝ} {Q : ℤ → ℤ → Fin 3 → ℝ}
    (hQx : ∀ i j, Q (i + Nx) j = Q i j) (hQy : ∀ i j, Q i (j + Ny) = Q i j)
    (hlx : ∀ i j, lamX (i + Nx) j = lamX i j) (hly : ∀ i j, lamY i (j + Ny) = lamY i j) :
    ∑ i ∈ Finset.Icc (0 : ℤ) ((Nx : ℤ) - 1), ∑ j ∈ Finset.Icc (0 : ℤ) ((Ny : ℤ) - 1),
        nsUpdate2D eps R T dt dx dy lamX lamY Q i j =
      ∑ i ∈ Finset.Icc (0 : ℤ) ((Nx : ℤ) - 1),
        ∑ j ∈ Finset.Icc (0 : ℤ) ((Ny : ℤ) - 1), Q i j := by
  refine sum_periodic_viscous_system hNx hNy (eps * R * T) dt dx dy _ Q _ _
    (sum_periodic_fvExplicitOp2D dt dx dy hNx hNy (hmmConsFluxX2D R T) (hmmConsFluxY2D R T)
      hQx hQy hlx hly) (fun i j ↦ ?_) (fun i j ↦ ?_)
  · rw [discreteNsStressX2D_def, discreteNsStressX2D_def,
      show i + (Nx : ℤ) + 1 = (i + 1) + (Nx : ℤ) by ring, hQx, hQx,
      faceVelGradX2D_periodic_x (fun a b ↦ by rw [hQx])]
  · rw [discreteNsStressY2D_def, discreteNsStressY2D_def,
      show j + (Ny : ℤ) + 1 = (j + 1) + (Ny : ℤ) by ring, hQy, hQy,
      faceVelGradY2D_periodic_y (fun a b ↦ by rw [hQy])]

/-- Exact 2D periodic discrete conservation for `nsUpdate2D` over `Fin Nx × Fin Ny`
(`0 < Nx`, `0 < Ny`). -/
theorem sum_fin_periodic_nsUpdate2D (eps R T dt dx dy : ℝ)
    {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) {lamX lamY : ℤ → ℤ → ℝ} {Q : ℤ → ℤ → Fin 3 → ℝ}
    (hQx : ∀ i j, Q (i + Nx) j = Q i j) (hQy : ∀ i j, Q i (j + Ny) = Q i j)
    (hlx : ∀ i j, lamX (i + Nx) j = lamX i j) (hly : ∀ i j, lamY i (j + Ny) = lamY i j) :
    ∑ i : Fin Nx, ∑ j : Fin Ny, nsUpdate2D eps R T dt dx dy lamX lamY Q (i : ℤ) (j : ℤ) =
      ∑ i : Fin Nx, ∑ j : Fin Ny, Q (i : ℤ) (j : ℤ) := by
  rw [sum_fin_2d_eq_sum_Icc, sum_fin_2d_eq_sum_Icc]
  exact sum_periodic_nsUpdate2D eps R T dt dx dy hNx hNy hQx hQy hlx hly

end DiscreteVelocityGradientsAndStress

/-! ### 4. WENO3 Reconstruction Coupling (Lines 1045--1048, 1074--1076) -/

section Weno3Coupling

/-- 2D Rusanov $x$-flux coupled with third-order WENO3 interface reconstruction (`lines 1045--1048`)
using `NumericalAnalysis.weno3ReconPos`, `NumericalAnalysis.weno3ReconNeg`, and `rusanovFlux`. -/
def weno3RusanovFluxX2D (ε : ℝ) (f : ℝ → ℝ) (lamX : ℤ → ℤ → ℝ)
    (m : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  rusanovFlux f (rusanovInterfaceSpeed (lamX (i + 1) j) (lamX i j))
    (NumericalAnalysis.weno3ReconPos ε (m (i - 1) j) (m i j) (m (i + 1) j))
    (NumericalAnalysis.weno3ReconNeg ε (m i j) (m (i + 1) j) (m (i + 2) j))
theorem weno3RusanovFluxX2D_def (ε : ℝ) (f : ℝ → ℝ) (lamX : ℤ → ℤ → ℝ)
    (m : ℤ → ℤ → ℝ) (i j : ℤ) : weno3RusanovFluxX2D ε f lamX m i j =
      rusanovFlux f (rusanovInterfaceSpeed (lamX (i + 1) j) (lamX i j))
        (NumericalAnalysis.weno3ReconPos ε (m (i - 1) j) (m i j) (m (i + 1) j))
        (NumericalAnalysis.weno3ReconNeg ε (m i j) (m (i + 1) j) (m (i + 2) j)) := rfl
/-- 2D Rusanov $y$-flux coupled with third-order WENO3 interface reconstruction (`lines 1045--1048`)
using `NumericalAnalysis.weno3ReconPos`, `NumericalAnalysis.weno3ReconNeg`, and `rusanovFlux`. -/
def weno3RusanovFluxY2D (ε : ℝ) (g : ℝ → ℝ) (lamY : ℤ → ℤ → ℝ)
    (m : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  rusanovFlux g (rusanovInterfaceSpeed (lamY i (j + 1)) (lamY i j))
    (NumericalAnalysis.weno3ReconPos ε (m i (j - 1)) (m i j) (m i (j + 1)))
    (NumericalAnalysis.weno3ReconNeg ε (m i j) (m i (j + 1)) (m i (j + 2)))
theorem weno3RusanovFluxY2D_def (ε : ℝ) (g : ℝ → ℝ) (lamY : ℤ → ℤ → ℝ)
    (m : ℤ → ℤ → ℝ) (i j : ℤ) : weno3RusanovFluxY2D ε g lamY m i j =
      rusanovFlux g (rusanovInterfaceSpeed (lamY i (j + 1)) (lamY i j))
        (NumericalAnalysis.weno3ReconPos ε (m i (j - 1)) (m i j) (m i (j + 1)))
        (NumericalAnalysis.weno3ReconNeg ε (m i j) (m i (j + 1)) (m i (j + 2))) := rfl
/-- 2D conservative explicit finite-volume operator with third-order WENO3 Rusanov fluxes. -/
def weno3ConservativeOp2D (ε dt dx dy : ℝ) (f g : ℝ → ℝ)
    (lamX lamY : ℤ → ℤ → ℝ) (m : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  m i j - (dt / dx) *
      (weno3RusanovFluxX2D ε f lamX m i j - weno3RusanovFluxX2D ε f lamX m (i - 1) j) -
    (dt / dy) * (weno3RusanovFluxY2D ε g lamY m i j - weno3RusanovFluxY2D ε g lamY m i (j - 1))
theorem weno3ConservativeOp2D_def (ε dt dx dy : ℝ) (f g : ℝ → ℝ)
    (lamX lamY : ℤ → ℤ → ℝ) (m : ℤ → ℤ → ℝ) (i j : ℤ) :
    weno3ConservativeOp2D ε dt dx dy f g lamX lamY m i j = m i j - (dt / dx) *
      (weno3RusanovFluxX2D ε f lamX m i j - weno3RusanovFluxX2D ε f lamX m (i - 1) j) -
      (dt / dy) * (weno3RusanovFluxY2D ε g lamY m i j - weno3RusanovFluxY2D ε g lamY m i (j - 1)) :=
  rfl
/-- Bridge from `weno3ConservativeOp2D` to iterated 1D
`NumericalAnalysis.FiniteVolume.conservativeUpdate`. -/
theorem weno3ConservativeOp2D_eq_conservativeUpdate (ε dt dx dy : ℝ) (f g : ℝ → ℝ)
    (lamX lamY : ℤ → ℤ → ℝ) (m : ℤ → ℤ → ℝ) (i j : ℤ) :
    weno3ConservativeOp2D ε dt dx dy f g lamX lamY m i j =
      NumericalAnalysis.FiniteVolume.conservativeUpdate dt dy
        (fun j' ↦ NumericalAnalysis.FiniteVolume.conservativeUpdate dt dx
          (fun i' ↦ m i' j') (fun i' ↦ weno3RusanovFluxX2D ε f lamX m i' j') i)
        (fun j' ↦ weno3RusanovFluxY2D ε g lamY m i j') j := by
  rw [weno3ConservativeOp2D_def, NumericalAnalysis.FiniteVolume.conservativeUpdate_def,
    NumericalAnalysis.FiniteVolume.conservativeUpdate_def]
  simp only [smul_eq_mul]
@[simp] theorem weno3RusanovFluxX2D_const {ε : ℝ} (hε : 0 < ε) (f : ℝ → ℝ)
    (lamX : ℤ → ℤ → ℝ) (c : ℝ) (i j : ℤ) :
    weno3RusanovFluxX2D ε f lamX (fun _ _ ↦ c) i j = f c := by
  rw [weno3RusanovFluxX2D_def, NumericalAnalysis.weno3ReconPos_const hε,
    NumericalAnalysis.weno3ReconNeg_const hε, rusanovFlux_diag]
@[simp] theorem weno3RusanovFluxY2D_const {ε : ℝ} (hε : 0 < ε) (g : ℝ → ℝ)
    (lamY : ℤ → ℤ → ℝ) (c : ℝ) (i j : ℤ) :
    weno3RusanovFluxY2D ε g lamY (fun _ _ ↦ c) i j = g c := by
  rw [weno3RusanovFluxY2D_def, NumericalAnalysis.weno3ReconPos_const hε,
    NumericalAnalysis.weno3ReconNeg_const hε, rusanovFlux_diag]
@[simp] theorem weno3ConservativeOp2D_const {ε : ℝ} (hε : 0 < ε) (dt dx dy : ℝ) (f g : ℝ → ℝ)
    (lamX lamY : ℤ → ℤ → ℝ) (c : ℝ) (i j : ℤ) :
    weno3ConservativeOp2D ε dt dx dy f g lamX lamY (fun _ _ ↦ c) i j = c := by
  simp [weno3ConservativeOp2D_def, hε]

private lemma weno3_rusanov_line_affine {ε : ℝ} (hε : 0 < ε) (f : ℝ → ℝ) (α c step : ℝ)
    (v : ℤ → ℝ) (hv : ∀ k : ℤ, v k = c + (k : ℝ) * step) (k : ℤ) :
    rusanovFlux f α (NumericalAnalysis.weno3ReconPos ε (v (k - 1)) (v k) (v (k + 1)))
      (NumericalAnalysis.weno3ReconNeg ε (v k) (v (k + 1)) (v (k + 2))) =
      f (c + ((k : ℝ) + 1 / 2) * step) := by
  have h1 : v (k - 1) = v k - step := by simp only [hv, Int.cast_sub, Int.cast_one]; ring
  have h2 : v (k + 1) = v k + step := by simp only [hv, Int.cast_add, Int.cast_one]; ring
  have h3 : v k = v (k + 1) - step := by simp only [hv, Int.cast_add, Int.cast_one]; ring
  have h4 : v (k + 2) = v (k + 1) + step := by simp only [hv, Int.cast_add, Int.cast_ofNat]; ring
  have hPos : NumericalAnalysis.weno3ReconPos ε (v (k - 1)) (v k) (v (k + 1)) = v k + step / 2 := by
    rw [h1, h2, NumericalAnalysis.weno3ReconPos_affine hε]
  have hNeg : NumericalAnalysis.weno3ReconNeg ε (v k) (v (k + 1)) (v (k + 2)) = v k + step / 2 := by
    rw [h3, h4, NumericalAnalysis.weno3ReconNeg_affine hε, hv (k + 1)]
    simp only [Int.cast_add, Int.cast_one]; ring
  rw [hPos, hNeg, rusanovFlux_diag, hv k]; congr 1; ring

/-- Exact interface flux evaluation of `weno3RusanovFluxX2D` on any affine scalar field (`0 < ε`).
-/
theorem weno3RusanovFluxX2D_affine {ε : ℝ} (hε : 0 < ε) (f : ℝ → ℝ) (lamX : ℤ → ℤ → ℝ)
    (dx dy x₀ y₀ c₀ a b : ℝ) (i j : ℤ) :
    (let m : ℤ → ℤ → ℝ := fun i' j' ↦ c₀ + a * (x₀ + (i' : ℝ) * dx) + b * (y₀ + (j' : ℝ) * dy)
     weno3RusanovFluxX2D ε f lamX m i j =
       f (c₀ + a * (x₀ + ((i : ℝ) + 1 / 2) * dx) + b * (y₀ + (j : ℝ) * dy))) := by
  dsimp only
  have h := weno3_rusanov_line_affine hε f (rusanovInterfaceSpeed (lamX (i + 1) j) (lamX i j))
    (c₀ + a * x₀ + b * (y₀ + (j : ℝ) * dy)) (a * dx)
    (fun i' ↦ c₀ + a * (x₀ + (i' : ℝ) * dx) + b * (y₀ + (j : ℝ) * dy)) (fun k ↦ by ring) i
  rw [weno3RusanovFluxX2D_def, h]; congr 1; ring
/-- Exact interface flux evaluation of `weno3RusanovFluxY2D` on any affine scalar field (`0 < ε`).
-/
theorem weno3RusanovFluxY2D_affine {ε : ℝ} (hε : 0 < ε) (g : ℝ → ℝ) (lamY : ℤ → ℤ → ℝ)
    (dx dy x₀ y₀ c₀ a b : ℝ) (i j : ℤ) :
    (let m : ℤ → ℤ → ℝ := fun i' j' ↦ c₀ + a * (x₀ + (i' : ℝ) * dx) + b * (y₀ + (j' : ℝ) * dy)
     weno3RusanovFluxY2D ε g lamY m i j =
       g (c₀ + a * (x₀ + (i : ℝ) * dx) + b * (y₀ + ((j : ℝ) + 1 / 2) * dy))) := by
  dsimp only
  have h := weno3_rusanov_line_affine hε g (rusanovInterfaceSpeed (lamY i (j + 1)) (lamY i j))
    (c₀ + a * (x₀ + (i : ℝ) * dx) + b * y₀) (b * dy)
    (fun j' ↦ c₀ + a * (x₀ + (i : ℝ) * dx) + b * (y₀ + (j' : ℝ) * dy)) (fun k ↦ by ring) j
  rw [weno3RusanovFluxY2D_def, h]; congr 1; ring
/-- Affine exactness of `weno3ConservativeOp2D` for linear scalar fluxes (`0 < ε`, `dx ≠ 0`,
`dy ≠ 0`). -/
theorem weno3ConservativeOp2D_affine_linear {ε : ℝ} (hε : 0 < ε) (dt : ℝ)
    {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0) (vx vy cf cg x₀ y₀ c₀ a b : ℝ)
    (lamX lamY : ℤ → ℤ → ℝ) (i j : ℤ) :
    (let m : ℤ → ℤ → ℝ := fun i' j' ↦ c₀ + a * (x₀ + (i' : ℝ) * dx) + b * (y₀ + (j' : ℝ) * dy)
     weno3ConservativeOp2D ε dt dx dy (fun u ↦ vx * u + cf) (fun u ↦ vy * u + cg)
       lamX lamY m i j = m i j - dt * (vx * a + vy * b)) := by
  dsimp only
  rw [weno3ConservativeOp2D_def,
    weno3RusanovFluxX2D_affine hε (fun u ↦ vx * u + cf) lamX dx dy x₀ y₀ c₀ a b i j,
    weno3RusanovFluxX2D_affine hε (fun u ↦ vx * u + cf) lamX dx dy x₀ y₀ c₀ a b (i - 1) j,
    weno3RusanovFluxY2D_affine hε (fun u ↦ vy * u + cg) lamY dx dy x₀ y₀ c₀ a b i j,
    weno3RusanovFluxY2D_affine hε (fun u ↦ vy * u + cg) lamY dx dy x₀ y₀ c₀ a b i (j - 1)]
  simp only [Int.cast_sub, Int.cast_one]; field_simp [hdx, hdy]; ring
/-- Exact 2D periodic discrete mass conservation for `weno3ConservativeOp2D` over
`Icc 0 (Nx - 1) × Icc 0 (Ny - 1)` (`0 < Nx`, `0 < Ny`). -/
theorem sum_periodic_weno3ConservativeOp2D (ε dt dx dy : ℝ)
    {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) (f g : ℝ → ℝ) {lamX lamY m : ℤ → ℤ → ℝ}
    (hmx : ∀ i j, m (i + Nx) j = m i j) (hmy : ∀ i j, m i (j + Ny) = m i j)
    (hlx : ∀ i j, lamX (i + Nx) j = lamX i j) (hly : ∀ i j, lamY i (j + Ny) = lamY i j) :
    ∑ i ∈ Finset.Icc (0 : ℤ) ((Nx : ℤ) - 1), ∑ j ∈ Finset.Icc (0 : ℤ) ((Ny : ℤ) - 1),
        weno3ConservativeOp2D ε dt dx dy f g lamX lamY m i j =
      ∑ i ∈ Finset.Icc (0 : ℤ) ((Nx : ℤ) - 1),
        ∑ j ∈ Finset.Icc (0 : ℤ) ((Ny : ℤ) - 1), m i j := by
  simp_rw [weno3ConservativeOp2D_def, ← smul_eq_mul]
  refine sum_2d_conservative_diff dt dx dy hNx hNy m
    (weno3RusanovFluxX2D ε f lamX m) (weno3RusanovFluxY2D ε g lamY m) (fun i j ↦ ?_) (fun i j ↦ ?_)
  · simp only [weno3RusanovFluxX2D_def, show i + (Nx : ℤ) - 1 = (i - 1) + (Nx : ℤ) by ring,
      show i + (Nx : ℤ) + 1 = (i + 1) + (Nx : ℤ) by ring,
      show i + (Nx : ℤ) + 2 = (i + 2) + (Nx : ℤ) by ring, hmx, hlx]
  · simp only [weno3RusanovFluxY2D_def, show j + (Ny : ℤ) - 1 = (j - 1) + (Ny : ℤ) by ring,
      show j + (Ny : ℤ) + 1 = (j + 1) + (Ny : ℤ) by ring,
      show j + (Ny : ℤ) + 2 = (j + 2) + (Ny : ℤ) by ring, hmy, hly]
/-- Exact 2D periodic discrete mass conservation for `weno3ConservativeOp2D` over
`Fin Nx × Fin Ny` (`0 < Nx`, `0 < Ny`). -/
theorem sum_fin_periodic_weno3ConservativeOp2D (ε dt dx dy : ℝ)
    {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) (f g : ℝ → ℝ) {lamX lamY m : ℤ → ℤ → ℝ}
    (hmx : ∀ i j, m (i + Nx) j = m i j) (hmy : ∀ i j, m i (j + Ny) = m i j)
    (hlx : ∀ i j, lamX (i + Nx) j = lamX i j) (hly : ∀ i j, lamY i (j + Ny) = lamY i j) :
    ∑ i : Fin Nx, ∑ j : Fin Ny,
        weno3ConservativeOp2D ε dt dx dy f g lamX lamY m (i : ℤ) (j : ℤ) =
      ∑ i : Fin Nx, ∑ j : Fin Ny, m (i : ℤ) (j : ℤ) := by
  rw [sum_fin_2d_eq_sum_Icc, sum_fin_2d_eq_sum_Icc]
  exact sum_periodic_weno3ConservativeOp2D ε dt dx dy hNx hNy f g hmx hmy hlx hly

end Weno3Coupling

/-! ### 5. Section 4.3--4.5 Benchmarks (`oscill`, `Couette`, `Vortex`) & $4 \times 4$ Witness -/

section NumericalBenchmarks

private lemma abs_cos_mul_sin_le_one (θ φ : ℝ) : |Real.cos θ * Real.sin φ| ≤ 1 := by
  rw [abs_mul]
  calc |Real.cos θ| * |Real.sin φ| ≤ 1 * 1 :=
        mul_le_mul (Real.abs_cos_le_one θ) (Real.abs_sin_le_one φ) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Section 4.3 (`\label{oscill}`, line 1087) initial density
$\rho(x, y, 0) = 1 + 0.2 \cos(10 \pi x) \sin(12 \pi y)$ on $\Omega = [0, 1] \times [0, 2]$. -/
def oscillInitDensity (x y : ℝ) : ℝ :=
  1 + 0.2 * Real.cos (10 * Real.pi * x) * Real.sin (12 * Real.pi * y)
theorem oscillInitDensity_def (x y : ℝ) :
    oscillInitDensity x y = 1 + 0.2 * Real.cos (10 * Real.pi * x) * Real.sin (12 * Real.pi * y) :=
  rfl
/-- Section 4.3 (`\label{oscill}`, line 1087) initial velocity $\mathbf{u}(x, y, 0) = (1, 0)$. -/
def oscillInitVelocity : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ WithLp.toLp 2 ![1, 0]
theorem oscillInitVelocity_def (x y : ℝ) : oscillInitVelocity x y = WithLp.toLp 2 ![1, 0] := rfl
/-- Density bounds $0.8 \le \rho(x, y, 0) \le 1.2$ for the Section 4.3 oscillating fluid test. -/
theorem oscillInitDensity_bounds (x y : ℝ) :
    0.8 ≤ oscillInitDensity x y ∧ oscillInitDensity x y ≤ 1.2 := by
  have h := abs_le.mp (abs_cos_mul_sin_le_one (10 * Real.pi * x) (12 * Real.pi * y))
  rw [oscillInitDensity_def]; constructor <;> linarith
/-- Strict positivity of `oscillInitDensity` everywhere on $\mathbb{R}^2$. -/
theorem oscillInitDensity_pos (x y : ℝ) : 0 < oscillInitDensity x y :=
  lt_of_lt_of_le (by norm_num) (oscillInitDensity_bounds x y).1
/-- $1$-periodicity in $x$ of `oscillInitDensity`. -/
theorem oscillInitDensity_periodic_x (x y : ℝ) :
    oscillInitDensity (x + 1) y = oscillInitDensity x y := by
  rw [oscillInitDensity_def, oscillInitDensity_def,
    show 10 * Real.pi * (x + 1) = 10 * Real.pi * x + ((5 : ℕ) : ℝ) * (2 * Real.pi) by
      push_cast; ring, Real.cos_periodic.nat_mul 5]
/-- $2$-periodicity in $y$ of `oscillInitDensity`. -/
theorem oscillInitDensity_periodic_y (x y : ℝ) :
    oscillInitDensity x (y + 2) = oscillInitDensity x y := by
  rw [oscillInitDensity_def, oscillInitDensity_def,
    show 12 * Real.pi * (y + 2) = 12 * Real.pi * y + ((12 : ℕ) : ℝ) * (2 * Real.pi) by
      push_cast; ring, Real.sin_periodic.nat_mul 12]
/-- Section 4.3 (`\label{oscill}`, lines 1079--1081, 1092) $64 \times 128$ square mesh on
$[0, 1] \times [0, 2]$ ($\Delta x = \Delta y = 1 / 64$) and $\tau_{\mathrm{HMM}} = \tau / 3$. -/
theorem oscillGridSpacing (τ : ℝ) :
    fvGridDx 0 1 64 = 1 / 64 ∧ fvGridDy 0 2 128 = 1 / 64 ∧ (τ / 3) * 3 = τ :=
  ⟨by rw [fvGridDx_def]; norm_num, by rw [fvGridDy_def]; norm_num, by ring⟩

/-- Section 4.4 (`\label{Couette}`, line 1142) initial density
$\rho(x, y, 0) = 1 + 0.2 \cos(10 \pi x) \sin(12 \pi y)$ on $\Omega = [0, 1] \times [0, 2]$. -/
def couetteInitDensity (x y : ℝ) : ℝ :=
  1 + 0.2 * Real.cos (10 * Real.pi * x) * Real.sin (12 * Real.pi * y)
theorem couetteInitDensity_def (x y : ℝ) :
    couetteInitDensity x y = 1 + 0.2 * Real.cos (10 * Real.pi * x) * Real.sin (12 * Real.pi * y) :=
  rfl
/-- Section 4.4 (`\label{Couette}`, line 1142) initial velocity
$\mathbf{u}(x, y, 0) = (y(1 + 0.125 \sin(8 \pi x)), 0)$. -/
def couetteInitVelocity (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![y * (1 + 0.125 * Real.sin (8 * Real.pi * x)), 0]
theorem couetteInitVelocity_def (x y : ℝ) :
    couetteInitVelocity x y = WithLp.toLp 2 ![y * (1 + 0.125 * Real.sin (8 * Real.pi * x)), 0] :=
  rfl
@[simp, grind =] theorem couetteInitVelocity_apply_zero (x y : ℝ) :
    couetteInitVelocity x y 0 = y * (1 + 0.125 * Real.sin (8 * Real.pi * x)) := rfl
@[simp, grind =] theorem couetteInitVelocity_apply_one (x y : ℝ) :
    couetteInitVelocity x y 1 = 0 := rfl
/-- Density bounds $0.8 \le \rho(x, y, 0) \le 1.2$ for the Section 4.4 Couette flow test. -/
theorem couetteInitDensity_bounds (x y : ℝ) :
    0.8 ≤ couetteInitDensity x y ∧ couetteInitDensity x y ≤ 1.2 := oscillInitDensity_bounds x y
/-- Strict positivity of `couetteInitDensity` everywhere on $\mathbb{R}^2$. -/
theorem couetteInitDensity_pos (x y : ℝ) : 0 < couetteInitDensity x y := oscillInitDensity_pos x y
/-- $1$-periodicity in $x$ of `couetteInitDensity`. -/
theorem couetteInitDensity_periodic_x (x y : ℝ) :
    couetteInitDensity (x + 1) y = couetteInitDensity x y := oscillInitDensity_periodic_x x y
/-- $1$-periodicity in $x$ of `couetteInitVelocity`. -/
theorem couetteInitVelocity_periodic_x (x y : ℝ) :
    couetteInitVelocity (x + 1) y = couetteInitVelocity x y := by
  have hsin : Real.sin (8 * Real.pi * (x + 1)) = Real.sin (8 * Real.pi * x) := by
    rw [show 8 * Real.pi * (x + 1) = 8 * Real.pi * x + ((4 : ℕ) : ℝ) * (2 * Real.pi) by
      push_cast; ring, Real.sin_periodic.nat_mul 4]
  ext k; fin_cases k <;> simp [hsin]
/-- Bottom-wall no-slip boundary value $\mathbf{u}(x, 0, 0) = \mathbf{0}$. -/
theorem couetteInitVelocity_bottom_zero (x : ℝ) : couetteInitVelocity x 0 = 0 := by
  ext k; fin_cases k <;> simp
/-- Top-wall no-slip normal velocity $u_y(x, 2, 0) = 0$. -/
theorem couetteInitVelocity_top_normal (x : ℝ) : couetteInitVelocity x 2 1 = 0 := rfl
/-- Top-wall initial tangential velocity $u_x(0, 2, 0) = 2$ at $x = 0$. -/
theorem couetteInitVelocity_top_tangential_zero : couetteInitVelocity 0 2 0 = 2 := by
  simp only [couetteInitVelocity_apply_zero, mul_zero, Real.sin_zero]; norm_num

/-- Literal printed top-wall formula at line 1147 of `Hybrid_complex_fluids_submitted.tex`:
$u_y(x, 2, t) = 1 + 0.25 \sin(8 \pi x)$. -/
def couetteTopWallLiteralLine1147 (x : ℝ) : ℝ := 1 + 0.25 * Real.sin (8 * Real.pi * x)
theorem couetteTopWallLiteralLine1147_def (x : ℝ) :
    couetteTopWallLiteralLine1147 x = 1 + 0.25 * Real.sin (8 * Real.pi * x) := rfl

/-- **Line 1147 Couette top-wall boundary condition note**: `couetteTopWallLiteralLine1147 x`
lies in $[0.75, 1.25]$ (violating no-slip normal $u_y = 0$ everywhere), equals $1$ at $x = 0$
(disagreeing with $u_x(0, 2, 0) = 2$), and differs everywhere by $1$ from
`couetteInitVelocity x 2 0`. -/
theorem erratum_line1147_couette_wall_bc :
    (∀ x : ℝ, 0.75 ≤ couetteTopWallLiteralLine1147 x ∧ couetteTopWallLiteralLine1147 x ≤ 1.25) ∧
      (∀ x : ℝ, couetteTopWallLiteralLine1147 x ≠ 0) ∧
      couetteTopWallLiteralLine1147 0 = 1 ∧ couetteInitVelocity 0 2 0 = 2 ∧
      couetteTopWallLiteralLine1147 0 ≠ couetteInitVelocity 0 2 0 ∧
      (∀ x : ℝ, couetteInitVelocity x 2 0 - couetteTopWallLiteralLine1147 x = 1) := by
  have hbnd : ∀ x : ℝ,
      0.75 ≤ couetteTopWallLiteralLine1147 x ∧ couetteTopWallLiteralLine1147 x ≤ 1.25 := fun x ↦ by
    have hs := abs_le.mp (Real.abs_sin_le_one (8 * Real.pi * x))
    rw [couetteTopWallLiteralLine1147_def]; constructor <;> linarith
  refine ⟨hbnd, fun x h0 ↦ by linarith [(hbnd x).1], ?_, couetteInitVelocity_top_tangential_zero,
    ?_, fun x ↦ ?_⟩
  · simp [couetteTopWallLiteralLine1147_def]
  · simp [couetteTopWallLiteralLine1147_def]
  · rw [couetteInitVelocity_apply_zero, couetteTopWallLiteralLine1147_def]; ring

/-- Section 4.5 (`\label{Vortex}`, line 1217) Taylor--Green initial density
$\rho(x, y, 0) = 1 + 0.1 \cos(8 \pi x) \sin(8 \pi y)$ on $\Omega = [0, 2\pi]^2$. -/
def vortexInitDensity (x y : ℝ) : ℝ :=
  1 + 0.1 * Real.cos (8 * Real.pi * x) * Real.sin (8 * Real.pi * y)
theorem vortexInitDensity_def (x y : ℝ) :
    vortexInitDensity x y = 1 + 0.1 * Real.cos (8 * Real.pi * x) * Real.sin (8 * Real.pi * y) := rfl
/-- Section 4.5 (`\label{Vortex}`, line 1217) Taylor--Green initial velocity
$\mathbf{u}(x, y, 0) = (\cos x \sin y, -\cos y \sin x)$. -/
def vortexInitVelocity (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos x * Real.sin y, -(Real.cos y * Real.sin x)]
theorem vortexInitVelocity_def (x y : ℝ) :
    vortexInitVelocity x y = WithLp.toLp 2 ![Real.cos x * Real.sin y, -(Real.cos y * Real.sin x)] :=
  rfl
@[simp, grind =] theorem vortexInitVelocity_apply_zero (x y : ℝ) :
    vortexInitVelocity x y 0 = Real.cos x * Real.sin y := rfl
@[simp, grind =] theorem vortexInitVelocity_apply_one (x y : ℝ) :
    vortexInitVelocity x y 1 = -(Real.cos y * Real.sin x) := rfl
/-- Density bounds $0.9 \le \rho(x, y, 0) \le 1.1$ for the Section 4.5 Taylor--Green vortex test.
-/
theorem vortexInitDensity_bounds (x y : ℝ) :
    0.9 ≤ vortexInitDensity x y ∧ vortexInitDensity x y ≤ 1.1 := by
  have h := abs_le.mp (abs_cos_mul_sin_le_one (8 * Real.pi * x) (8 * Real.pi * y))
  rw [vortexInitDensity_def]; constructor <;> linarith
/-- Strict positivity of `vortexInitDensity` everywhere on $\mathbb{R}^2$. -/
theorem vortexInitDensity_pos (x y : ℝ) : 0 < vortexInitDensity x y :=
  lt_of_lt_of_le (by norm_num) (vortexInitDensity_bounds x y).1
/-- $2\pi$-periodicity in $x$ of `vortexInitVelocity`. -/
theorem vortexInitVelocity_periodic_x (x y : ℝ) :
    vortexInitVelocity (x + 2 * Real.pi) y = vortexInitVelocity x y := by
  ext k; fin_cases k <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
/-- $2\pi$-periodicity in $y$ of `vortexInitVelocity`. -/
theorem vortexInitVelocity_periodic_y (x y : ℝ) :
    vortexInitVelocity x (y + 2 * Real.pi) = vortexInitVelocity x y := by
  ext k; fin_cases k <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma spacePartial_trig_2d (idx j : Fin 2) {h : ℝ → ℝ} {h' : ℝ}
    (p : ℝ × EuclideanSpace ℝ (Fin 2)) (hh : HasDerivAt h h' (p.2 idx)) :
    spacePartial j (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ h (q.2 idx)) p =
      if j = idx then h' else 0 := by
  have hfd := hh.comp_hasFDerivAt p.2 (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 p.2 idx)
  rw [spacePartial_def, show (fun y : EuclideanSpace ℝ (Fin 2) ↦ h (y idx)) =
      h ∘ (fun y ↦ y idx) from rfl, hfd.fderiv]
  by_cases hji : j = idx
  · subst hji; simp
  · simp [hji, EuclideanSpace.single, Ne.symm hji]

/-- Exact divergence-free property $\nabla_{\mathbf{x}} \cdot \mathbf{u}_{\mathrm{vortex}} = 0$
everywhere on $\mathbb{R} \times \mathbb{R}^2$ via `ContinuumModels.spaceDiv`. -/
theorem spaceDiv_vortexInitVelocity_eq_zero (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    spaceDiv (fun q ↦ vortexInitVelocity (q.2 0) (q.2 1)) p = 0 := by
  have hd : ∀ (f : ℝ → ℝ) (m : Fin 2), Differentiable ℝ f →
      DifferentiableAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ f (q.2 m)) p := fun f m hf ↦ by
    change DifferentiableAt ℝ (f ∘ ((fun y : EuclideanSpace ℝ (Fin 2) ↦ y m) ∘ Prod.snd)) p
    exact (hf _).comp p ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 p.2 m).differentiableAt.comp
      p differentiableAt_snd)
  have hc0 := hd Real.cos 0 Real.differentiable_cos
  have hs1 := hd Real.sin 1 Real.differentiable_sin
  have hc1 := hd Real.cos 1 Real.differentiable_cos
  have hs0 := hd Real.sin 0 Real.differentiable_sin
  rw [spaceDiv_def, Fin.sum_univ_two]
  change spacePartial 0 (fun q ↦ Real.cos (q.2 0) * Real.sin (q.2 1)) p +
      spacePartial 1 (fun q ↦ -(Real.cos (q.2 1) * Real.sin (q.2 0))) p = 0
  rw [spacePartial_mul 0 hc0 hs1,
    show (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ -(Real.cos (q.2 1) * Real.sin (q.2 0))) =
      fun q ↦ (-1 : ℝ) • (Real.cos (q.2 1) * Real.sin (q.2 0)) from by ext q; simp,
    spacePartial_const_smul 1 (-1 : ℝ) (hc1.fun_mul hs0), spacePartial_mul 1 hc1 hs0,
    spacePartial_trig_2d 0 0 p (Real.hasDerivAt_cos (p.2 0)),
    spacePartial_trig_2d 1 0 p (Real.hasDerivAt_sin (p.2 1)),
    spacePartial_trig_2d 1 1 p (Real.hasDerivAt_cos (p.2 1)),
    spacePartial_trig_2d 0 1 p (Real.hasDerivAt_sin (p.2 0))]
  simp; ring

/-- **Non-vacuous $4 \times 4$ periodic `hmmUpdate2D` step witness**:
on a non-constant $4 \times 4$ periodic grid with positive density $\rho \in \{1, 2\}$, nonzero
velocity $\mathbf{u}$, nonzero discrete viscous stress `discreteHmmStressX2D`, and nontrivial
state update (`Q₁ 0 0 ≠ Q₀ 0 0`), `hmmUpdate2D` conserves total mass, $x$-momentum, and
$y$-momentum identically across all $16$ cells. -/
theorem witness_hmmUpdate2D_conservation :
    (let ρ₀ : ℤ → ℤ → ℝ := fun i j ↦ if i % 4 = 0 ∧ j % 4 = 0 then 2 else 1
     let u₀ : ℤ → ℤ → EuclideanSpace ℝ (Fin 2) := fun i j ↦
       WithLp.toLp 2 ![if i % 4 = 1 then (1 : ℝ) else 0, if j % 4 = 1 then (1 : ℝ) else 0]
     let Q₀ : ℤ → ℤ → Fin 3 → ℝ := fun i j ↦ hmmState2D (ρ₀ i j) (u₀ i j)
     let lam0 : ℤ → ℤ → ℝ := fun _ _ ↦ 2
     let Q₁ := hmmUpdate2D (1 / 3) 1 1 (1 / 100) 1 1 lam0 lam0 Q₀
     (∀ i j, 0 < Q₀ i j 0) ∧ Q₀ 0 0 ≠ Q₀ 1 0 ∧ discreteHmmStressX2D 1 1 ρ₀ u₀ 0 0 ≠ 0 ∧
       Q₁ 0 0 ≠ Q₀ 0 0 ∧
       ∑ i ∈ Finset.Icc (0 : ℤ) 3, ∑ j ∈ Finset.Icc (0 : ℤ) 3, Q₁ i j =
         ∑ i ∈ Finset.Icc (0 : ℤ) 3, ∑ j ∈ Finset.Icc (0 : ℤ) 3, Q₀ i j) := by
  dsimp only
  have hρ_pos : ∀ i j : ℤ, 0 < (if i % 4 = 0 ∧ j % 4 = 0 then (2 : ℝ) else 1) := fun i j ↦ by
    split_ifs <;> norm_num
  have hQx : ∀ i j : ℤ,
      hmmState2D (if (i + (4 : ℕ)) % 4 = 0 ∧ j % 4 = 0 then (2 : ℝ) else 1)
        (WithLp.toLp 2 ![if (i + (4 : ℕ)) % 4 = 1 then (1 : ℝ) else 0,
          if j % 4 = 1 then (1 : ℝ) else 0]) =
      hmmState2D (if i % 4 = 0 ∧ j % 4 = 0 then (2 : ℝ) else 1)
        (WithLp.toLp 2 ![if i % 4 = 1 then (1 : ℝ) else 0,
          if j % 4 = 1 then (1 : ℝ) else 0]) := fun i j ↦ by
    have hmod : (i + (4 : ℕ)) % 4 = i % 4 := by omega
    rw [hmod]
  have hQy : ∀ i j : ℤ,
      hmmState2D (if i % 4 = 0 ∧ (j + (4 : ℕ)) % 4 = 0 then (2 : ℝ) else 1)
        (WithLp.toLp 2 ![if i % 4 = 1 then (1 : ℝ) else 0,
          if (j + (4 : ℕ)) % 4 = 1 then (1 : ℝ) else 0]) =
      hmmState2D (if i % 4 = 0 ∧ j % 4 = 0 then (2 : ℝ) else 1)
        (WithLp.toLp 2 ![if i % 4 = 1 then (1 : ℝ) else 0,
          if j % 4 = 1 then (1 : ℝ) else 0]) := fun i j ↦ by
    have hmod : (j + (4 : ℕ)) % 4 = j % 4 := by omega
    rw [hmod]
  refine ⟨fun i j ↦ hρ_pos i j, ?_, ?_, ?_, ?_⟩
  · intro h; have h0 := congrArg (fun v : Fin 3 → ℝ ↦ v 0) h
    simp only [hmmState2D_zero] at h0; norm_num at h0
  · intro h; have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    rw [discreteHmmStressX2D_def] at h00; dsimp only [Matrix.of_apply] at h00
    rw [faceVelGradX2D_apply, cornerVelGrad2D_apply_zero, cornerVelGrad2D_apply_zero,
      faceVelGradX2D_apply, cornerVelGrad2D_apply_zero, cornerVelGrad2D_apply_zero,
      faceVelGradX2D_apply, cornerVelGrad2D_apply_one, cornerVelGrad2D_apply_one] at h00
    norm_num at h00
  · intro h; have h0 := congrArg (fun v : Fin 3 → ℝ ↦ v 0) h
    rw [hmmUpdate2D_zero, fvExplicitOp2D_def] at h0
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, rusanovFluxX2D_def, rusanovFluxY2D_def,
      rusanovInterfaceSpeed_self, hmmState2D_zero] at h0
    norm_num at h0
  · have hcons := sum_periodic_hmmUpdate2D (1 / 3) 1 1 (1 / 100) 1 1 (by decide : 0 < 4)
      (by decide : 0 < 4) (lamX := fun _ _ ↦ 2) (lamY := fun _ _ ↦ 2)
      (Q := fun i j ↦ hmmState2D (if i % 4 = 0 ∧ j % 4 = 0 then (2 : ℝ) else 1)
        (WithLp.toLp 2 ![if i % 4 = 1 then (1 : ℝ) else 0, if j % 4 = 1 then (1 : ℝ) else 0]))
      hQx hQy (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    rw [show ((4 : ℕ) : ℤ) - 1 = 3 by norm_num] at hcons; exact hcons

end NumericalBenchmarks

end Papers.arxiv_2202_00327
