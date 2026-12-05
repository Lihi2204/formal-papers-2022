module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpit Babbar, Sudarshan Kumar Kenettinkara,
   Praveen Chandrashekar, "Lax-Wendroff flux reconstruction method for hyperbolic conservation
   laws", arXiv:2207.02954, https://arxiv.org/abs/2207.02954, DOI:
   https://doi.org/10.1016/j.jcp.2022.111423. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_02954.NumericalFluxAndFaceEval
public import Papers.arxiv_2207_02954.TimeAverageAndConservation
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Fourier Stability Analysis in 1-D for LWFR (`D1` and `D2`)

1-D time-average matrix $T(\sigma)$, `D1`/`D2` stencil matrices and `lwfrUpdate` equivalence
(`\label{eq:laup}`), amplification matrix $H(\sigma, \kappa)$ with Fourier mode evolution,
`IsFourierStable1D`, and exact `[0, 1]` CFL theorems (`N = 0` Radau; `N = 1` GLL + $g_2$ + `D2`).

## Main declarations

* `lwTimeAvgMatrix`, `lwTimeAvgMatrix_mulVec_const`, `d1LeftMat`–`d2RightMat`,
  `lwfrUpdate_linear_d1_eq_stencil`, `lwfrUpdate_linear_d2_eq_stencil`.
* `fourierAmpMatrix1D`, `stencil_step_fourier_mode`, `one_mem_spectrum_fourierAmpMatrix1D_zero`,
  `IsFourierStable1D`, `isFourierStable1D_iff_forall`.
* `isFourierStable1D_radau_zero_d2_iff`, `isFourierStable1D_radau_zero_d1_iff`,
  `gll_one_g2_d2_spectrum_one`, `isFourierStable1D_gll_one_g2_d2_iff`.
-/

@[expose] public section
open scoped Matrix Polynomial
namespace Papers.arxiv_2207_02954

/-! ### 1. 1D Linear Time-Average Matrix `T(σ)` -/
section TimeAverageMatrix

/-- Linear-advection time-average matrix $T(\sigma) = \sum_{m=0}^N \frac{1}{(m+1)!}(-\sigma D)^m$
for solution nodes `ξ : Fin (N + 1) → ℝ` and CFL number `σ`. -/
noncomputable def lwTimeAvgMatrix {N : ℕ} (ξ : Fin (N + 1) → ℝ) (σ : ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  ∑ m ∈ Finset.range (N + 1), (((m + 1).factorial : ℝ)⁻¹) • (-σ • Lagrange.derivMatrix ξ) ^ m
theorem lwTimeAvgMatrix_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (σ : ℝ) : lwTimeAvgMatrix ξ σ =
    ∑ m ∈ Finset.range (N + 1), (((m + 1).factorial : ℝ)⁻¹) • (-σ • Lagrange.derivMatrix ξ) ^ m :=
  rfl
@[simp, grind =] theorem lwTimeAvgMatrix_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (σ : ℝ)
    (i j : Fin (N + 1)) : lwTimeAvgMatrix ξ σ i j = ∑ m ∈ Finset.range (N + 1),
      (((m + 1).factorial : ℝ)⁻¹) * ((-σ • Lagrange.derivMatrix ξ) ^ m) i j := by
  simp [lwTimeAvgMatrix_def, Matrix.sum_apply, smul_eq_mul]
/-- At zero CFL number `σ = 0`, `lwTimeAvgMatrix` reduces to the identity matrix. -/
@[simp] theorem lwTimeAvgMatrix_zero_cfl {N : ℕ} (ξ : Fin (N + 1) → ℝ) :
    lwTimeAvgMatrix ξ 0 = 1 := by rw [lwTimeAvgMatrix_def, Finset.sum_range_succ']; simp
/-- At polynomial degree `N = 0`, `lwTimeAvgMatrix` is identically `1`. -/
@[simp] theorem lwTimeAvgMatrix_zero_deg (ξ : Fin 1 → ℝ) (σ : ℝ) :
    lwTimeAvgMatrix (N := 0) ξ σ = 1 := by simp [lwTimeAvgMatrix_def]

/-- `alwN1TimeAvgSol` linear-flux consistency with `lwTimeAvgMatrix` at `σ = a * dt / dx`. -/
theorem alwN1TimeAvgSol_linear_eq_lwTimeAvgMatrix (ξ : Fin 2 → ℝ) (dx dt a : ℝ) (u : Fin 2 → ℝ) :
    alwN1TimeAvgSol ξ dx dt (fun v ↦ a * v) u = lwTimeAvgMatrix ξ (a * dt / dx) *ᵥ u := by
  rw [alwN1TimeAvgSol_linear, lwTimeAvgMatrix_def]; simp_rw [one_div]
/-- `alwN1TimeAvgFlux` linear-flux consistency with `lwTimeAvgMatrix` at `σ = a * dt / dx`. -/
theorem alwN1TimeAvgFlux_linear_eq_lwTimeAvgMatrix (ξ : Fin 2 → ℝ) (dx dt a : ℝ) (u : Fin 2 → ℝ) :
    alwN1TimeAvgFlux ξ dx dt (fun v ↦ a * v) u = a • (lwTimeAvgMatrix ξ (a * dt / dx) *ᵥ u) := by
  rw [alwN1TimeAvgFlux_linear, alwN1TimeAvgSol_linear_eq_lwTimeAvgMatrix]
/-- `alwN2TimeAvgSol` linear-flux consistency with `lwTimeAvgMatrix` at `σ = a * dt / dx`. -/
theorem alwN2TimeAvgSol_linear_eq_lwTimeAvgMatrix (ξ : Fin 3 → ℝ) (dx dt a : ℝ) (u : Fin 3 → ℝ) :
    alwN2TimeAvgSol ξ dx dt (fun v ↦ a * v) u = lwTimeAvgMatrix ξ (a * dt / dx) *ᵥ u := by
  rw [alwN2TimeAvgSol_linear, lwTimeAvgMatrix_def]; simp_rw [one_div]
/-- `alwN2TimeAvgFlux` linear-flux consistency with `lwTimeAvgMatrix` at `σ = a * dt / dx`. -/
theorem alwN2TimeAvgFlux_linear_eq_lwTimeAvgMatrix (ξ : Fin 3 → ℝ) (dx dt a : ℝ) (u : Fin 3 → ℝ) :
    alwN2TimeAvgFlux ξ dx dt (fun v ↦ a * v) u = a • (lwTimeAvgMatrix ξ (a * dt / dx) *ᵥ u) := by
  rw [alwN2TimeAvgFlux_linear, alwN2TimeAvgSol_linear_eq_lwTimeAvgMatrix]
/-- `alwN3TimeAvgSol` linear-flux consistency with `lwTimeAvgMatrix` at `σ = a * dt / dx`. -/
theorem alwN3TimeAvgSol_linear_eq_lwTimeAvgMatrix (ξ : Fin 4 → ℝ) (dx dt a : ℝ) (u : Fin 4 → ℝ) :
    alwN3TimeAvgSol ξ dx dt (fun v ↦ a * v) u = lwTimeAvgMatrix ξ (a * dt / dx) *ᵥ u := by
  rw [alwN3TimeAvgSol_linear, lwTimeAvgMatrix_def]; simp_rw [one_div]
/-- `alwN3TimeAvgFlux` linear-flux consistency with `lwTimeAvgMatrix` at `σ = a * dt / dx`. -/
theorem alwN3TimeAvgFlux_linear_eq_lwTimeAvgMatrix (ξ : Fin 4 → ℝ) (dx dt a : ℝ) (u : Fin 4 → ℝ) :
    alwN3TimeAvgFlux ξ dx dt (fun v ↦ a * v) u = a • (lwTimeAvgMatrix ξ (a * dt / dx) *ᵥ u) := by
  rw [alwN3TimeAvgFlux_linear, alwN3TimeAvgSol_linear_eq_lwTimeAvgMatrix]
/-- `alwN4TimeAvgSol` linear-flux consistency with `lwTimeAvgMatrix` at `σ = a * dt / dx`. -/
theorem alwN4TimeAvgSol_linear_eq_lwTimeAvgMatrix (ξ : Fin 5 → ℝ) (dx dt a : ℝ) (u : Fin 5 → ℝ) :
    alwN4TimeAvgSol ξ dx dt (fun v ↦ a * v) u = lwTimeAvgMatrix ξ (a * dt / dx) *ᵥ u := by
  rw [alwN4TimeAvgSol_linear, lwTimeAvgMatrix_def]; simp_rw [one_div]
/-- `alwN4TimeAvgFlux` linear-flux consistency with `lwTimeAvgMatrix` at `σ = a * dt / dx`. -/
theorem alwN4TimeAvgFlux_linear_eq_lwTimeAvgMatrix (ξ : Fin 5 → ℝ) (dx dt a : ℝ) (u : Fin 5 → ℝ) :
    alwN4TimeAvgFlux ξ dx dt (fun v ↦ a * v) u = a • (lwTimeAvgMatrix ξ (a * dt / dx) *ᵥ u) := by
  rw [alwN4TimeAvgFlux_linear, alwN4TimeAvgSol_linear_eq_lwTimeAvgMatrix]

/-- Constant vectors are invariant under `lwTimeAvgMatrix` whenever `ξ` is injective. -/
theorem lwTimeAvgMatrix_mulVec_const {N : ℕ} {ξ : Fin (N + 1) → ℝ} (hξ : Function.Injective ξ)
    (σ c : ℝ) : lwTimeAvgMatrix ξ σ *ᵥ (fun _ ↦ c) = fun _ ↦ c := by
  have hpow (m : ℕ) : ((-σ • Lagrange.derivMatrix ξ) ^ (m + 1)) *ᵥ (fun _ ↦ c) = 0 := by
    rw [pow_succ, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
      Lagrange.derivMatrix_mulVec_const hξ c, smul_zero, Matrix.mulVec_zero]
  rw [lwTimeAvgMatrix_def, Matrix.sum_mulVec, Finset.sum_range_succ']
  simp_rw [Matrix.smul_mulVec, hpow, smul_zero, Finset.sum_const_zero, zero_add]; simp
/-- Left face extrapolation reproduces constants: `vandermondeLeft ξ ⬝ᵥ (fun _ ↦ c) = c`. -/
theorem vandermondeLeft_dotProduct_const {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) (c : ℝ) : vandermondeLeft ξ ⬝ᵥ (fun _ ↦ c) = c := by
  rw [dotProduct_vandermondeLeft_eq_nodalReconstruct, Lagrange.nodalReconstruct_const hξ]
/-- Right face extrapolation reproduces constants: `vandermondeRight ξ ⬝ᵥ (fun _ ↦ c) = c`. -/
theorem vandermondeRight_dotProduct_const {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) (c : ℝ) : vandermondeRight ξ ⬝ᵥ (fun _ ↦ c) = c := by
  rw [dotProduct_vandermondeRight_eq_nodalReconstruct, Lagrange.nodalReconstruct_const hξ]

end TimeAverageMatrix

/-! ### 2. `D1` and `D2` Stencil Matrices and Equivalence with `lwfrUpdate` -/
section StencilMatrices

/-- Left-neighbor stencil matrix $A_{-1} = \frac{1}{2} b_L V_R^\top (T + I)$ for `D1`. -/
noncomputable def d1LeftMat {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL : ℝ[X])
    (T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  (1 / 2 : ℝ) • Matrix.vecMulVec (corrDerivVec ξ gL) (vandermondeRight ξ) * (T + 1)
theorem d1LeftMat_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL : ℝ[X])
    (T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : d1LeftMat ξ gL T =
      (1 / 2 : ℝ) • Matrix.vecMulVec (corrDerivVec ξ gL) (vandermondeRight ξ) * (T + 1) := rfl
/-- Right-neighbor stencil matrix $A_{+1} = \frac{1}{2} b_R V_L^\top (T - I)$ for `D1`. -/
noncomputable def d1RightMat {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gR : ℝ[X])
    (T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  (1 / 2 : ℝ) • Matrix.vecMulVec (corrDerivVec ξ gR) (vandermondeLeft ξ) * (T - 1)
theorem d1RightMat_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gR : ℝ[X])
    (T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : d1RightMat ξ gR T =
      (1 / 2 : ℝ) • Matrix.vecMulVec (corrDerivVec ξ gR) (vandermondeLeft ξ) * (T - 1) := rfl
/-- Center-cell stencil matrix
$A_0 = D T - \frac{1}{2} b_L V_L^\top (T + I) - \frac{1}{2} b_R V_R^\top (T - I)$ for `D1`. -/
noncomputable def d1CenterMat {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X])
    (T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Lagrange.derivMatrix ξ * T -
    (1 / 2 : ℝ) • Matrix.vecMulVec (corrDerivVec ξ gL) (vandermondeLeft ξ) * (T + 1) -
    (1 / 2 : ℝ) • Matrix.vecMulVec (corrDerivVec ξ gR) (vandermondeRight ξ) * (T - 1)
theorem d1CenterMat_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X])
    (T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : d1CenterMat ξ gL gR T =
      Lagrange.derivMatrix ξ * T -
        (1 / 2 : ℝ) • Matrix.vecMulVec (corrDerivVec ξ gL) (vandermondeLeft ξ) * (T + 1) -
        (1 / 2 : ℝ) • Matrix.vecMulVec (corrDerivVec ξ gR) (vandermondeRight ξ) * (T - 1) := rfl
/-- Left-neighbor stencil matrix $A_{-1} = b_L V_R^\top T$ for `D2`. -/
noncomputable def d2LeftMat {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL : ℝ[X])
    (T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.vecMulVec (corrDerivVec ξ gL) (vandermondeRight ξ) * T
theorem d2LeftMat_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL : ℝ[X])
    (T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    d2LeftMat ξ gL T = Matrix.vecMulVec (corrDerivVec ξ gL) (vandermondeRight ξ) * T := rfl
/-- Center-cell stencil matrix $A_0 = D T - b_L V_L^\top T$ for `D2`. -/
noncomputable def d2CenterMat {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL : ℝ[X])
    (T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Lagrange.derivMatrix ξ * T - Matrix.vecMulVec (corrDerivVec ξ gL) (vandermondeLeft ξ) * T
theorem d2CenterMat_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL : ℝ[X])
    (T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : d2CenterMat ξ gL T =
      Lagrange.derivMatrix ξ * T - Matrix.vecMulVec (corrDerivVec ξ gL) (vandermondeLeft ξ) * T :=
  rfl
/-- Right-neighbor stencil matrix $A_{+1} = 0$ for the upwind `D2` model with `a ≥ 0`. -/
def d2RightMat (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := 0
theorem d2RightMat_def (N : ℕ) : d2RightMat N = 0 := rfl
/-- Upwind property of `D2`: the right-neighbor stencil matrix vanishes identically. -/
@[simp, grind =] theorem d2RightMat_eq_zero (N : ℕ) : d2RightMat N = 0 := rfl

private lemma vecMulVec_mul_mulVec {N : ℕ} (b v : Fin (N + 1) → ℝ)
    (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (u : Fin (N + 1) → ℝ) :
    (Matrix.vecMulVec b v * M) *ᵥ u = (v ⬝ᵥ (M *ᵥ u)) • b := by
  rw [← Matrix.mulVec_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul]
private lemma d1LeftMat_mulVec {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL : ℝ[X])
    (T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (u : Fin (N + 1) → ℝ) : d1LeftMat ξ gL T *ᵥ u =
      ((1 / 2 : ℝ) * (vandermondeRight ξ ⬝ᵥ ((T + 1) *ᵥ u))) • corrDerivVec ξ gL := by
  rw [d1LeftMat_def, Matrix.smul_mul, Matrix.smul_mulVec, vecMulVec_mul_mulVec, smul_smul]
private lemma d1RightMat_mulVec {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gR : ℝ[X])
    (T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (u : Fin (N + 1) → ℝ) : d1RightMat ξ gR T *ᵥ u =
      ((1 / 2 : ℝ) * (vandermondeLeft ξ ⬝ᵥ ((T - 1) *ᵥ u))) • corrDerivVec ξ gR := by
  rw [d1RightMat_def, Matrix.smul_mul, Matrix.smul_mulVec, vecMulVec_mul_mulVec, smul_smul]
private lemma d1CenterMat_mulVec {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X])
    (T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (u : Fin (N + 1) → ℝ) :
    d1CenterMat ξ gL gR T *ᵥ u = Lagrange.derivMatrix ξ *ᵥ (T *ᵥ u) -
      ((1 / 2 : ℝ) * (vandermondeLeft ξ ⬝ᵥ ((T + 1) *ᵥ u))) • corrDerivVec ξ gL -
      ((1 / 2 : ℝ) * (vandermondeRight ξ ⬝ᵥ ((T - 1) *ᵥ u))) • corrDerivVec ξ gR := by
  rw [d1CenterMat_def, Matrix.sub_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.smul_mul, Matrix.smul_mulVec, vecMulVec_mul_mulVec, smul_smul,
    Matrix.smul_mul, Matrix.smul_mulVec, vecMulVec_mul_mulVec, smul_smul]
private lemma d2LeftMat_mulVec {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL : ℝ[X])
    (T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (u : Fin (N + 1) → ℝ) :
    d2LeftMat ξ gL T *ᵥ u = (vandermondeRight ξ ⬝ᵥ (T *ᵥ u)) • corrDerivVec ξ gL := by
  rw [d2LeftMat_def, vecMulVec_mul_mulVec]
private lemma d2CenterMat_mulVec {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL : ℝ[X])
    (T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (u : Fin (N + 1) → ℝ) :
    d2CenterMat ξ gL T *ᵥ u = Lagrange.derivMatrix ξ *ᵥ (T *ᵥ u) -
      (vandermondeLeft ξ ⬝ᵥ (T *ᵥ u)) • corrDerivVec ξ gL := by
  rw [d2CenterMat_def, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, vecMulVec_mul_mulVec]

/-- Equivalence between `lwfrUpdate` (`D1`) and the 3-cell stencil (`\label{eq:laup}`). -/
theorem lwfrUpdate_linear_d1_eq_stencil {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X])
    (T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) {xL xR dt a : ℝ} (ha : 0 ≤ a)
    (uPrev uCurr uNext : Fin (N + 1) → ℝ) :
    let σ := a * dt / (xR - xL); let FPrev := a • (T *ᵥ uPrev)
    let FCurr := a • (T *ᵥ uCurr); let FNext := a • (T *ᵥ uNext)
    let fL := numFluxD1 (vandermondeRight ξ ⬝ᵥ FPrev) (vandermondeLeft ξ ⬝ᵥ FCurr)
      (vandermondeRight ξ ⬝ᵥ uPrev) (vandermondeLeft ξ ⬝ᵥ uCurr) |a|
    let fR := numFluxD1 (vandermondeRight ξ ⬝ᵥ FCurr) (vandermondeLeft ξ ⬝ᵥ FNext)
      (vandermondeRight ξ ⬝ᵥ uCurr) (vandermondeLeft ξ ⬝ᵥ uNext) |a|
    lwfrUpdate ξ gL gR xL xR dt fL fR FCurr uCurr =
      (-σ • d1LeftMat ξ gL T) *ᵥ uPrev + (1 - σ • d1CenterMat ξ gL gR T) *ᵥ uCurr +
        (-σ • d1RightMat ξ gR T) *ᵥ uNext := by
  intro σ FPrev FCurr FNext fL fR; ext i; rw [lwfrUpdate_apply, continuousFluxPoly_deriv_eq_step4]
  simp only [FPrev, FCurr, FNext, fL, fR, numFluxD1_apply, abs_of_nonneg ha, dotProduct_smul,
    smul_eq_mul, Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Matrix.add_mulVec,
    Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_sub, neg_smul,
    Matrix.neg_mulVec, Pi.neg_apply, Matrix.smul_mulVec, d1LeftMat_mulVec, d1CenterMat_mulVec,
    d1RightMat_mulVec]; dsimp only [σ]; ring

/-- Equivalence between `lwfrUpdate` (`D2`, upwind) and the 3-cell stencil (`\label{eq:laup}`). -/
theorem lwfrUpdate_linear_d2_eq_stencil {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X])
    (T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) {xL xR dt a : ℝ} (ha : 0 ≤ a)
    (uPrev uCurr uNext : Fin (N + 1) → ℝ) :
    let σ := a * dt / (xR - xL); let UPrev := T *ᵥ uPrev; let UCurr := T *ᵥ uCurr
    let UNext := T *ᵥ uNext; let FPrev := a • UPrev; let FCurr := a • UCurr; let FNext := a • UNext
    let fL := numFluxD2 (vandermondeRight ξ ⬝ᵥ FPrev) (vandermondeLeft ξ ⬝ᵥ FCurr)
      (vandermondeRight ξ ⬝ᵥ UPrev) (vandermondeLeft ξ ⬝ᵥ UCurr) |a|
    let fR := numFluxD2 (vandermondeRight ξ ⬝ᵥ FCurr) (vandermondeLeft ξ ⬝ᵥ FNext)
      (vandermondeRight ξ ⬝ᵥ UCurr) (vandermondeLeft ξ ⬝ᵥ UNext) |a|
    lwfrUpdate ξ gL gR xL xR dt fL fR FCurr uCurr =
      (-σ • d2LeftMat ξ gL T) *ᵥ uPrev + (1 - σ • d2CenterMat ξ gL T) *ᵥ uCurr +
        (-σ • d2RightMat N) *ᵥ uNext := by
  intro σ UPrev UCurr UNext FPrev FCurr FNext fL fR
  have hfg : fL = a * (vandermondeRight ξ ⬝ᵥ UPrev) ∧
      fR = a * (vandermondeRight ξ ⬝ᵥ UCurr) := by
    simp [fL, fR, FPrev, FCurr, FNext, dotProduct_smul, smul_eq_mul,
      numFluxD2_linear_eq_upwind, ha]
  ext i; rw [lwfrUpdate_apply, continuousFluxPoly_deriv_eq_step4, hfg.1, hfg.2]
  simp only [FCurr, UPrev, UCurr, dotProduct_smul, smul_eq_mul, Matrix.mulVec_smul, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, Matrix.sub_mulVec, Matrix.one_mulVec, neg_smul, Matrix.neg_mulVec,
    Pi.neg_apply, Matrix.smul_mulVec, d2LeftMat_mulVec, d2CenterMat_mulVec, d2RightMat_eq_zero,
    Matrix.zero_mulVec, Pi.zero_apply]; dsimp only [σ]; ring

/-- Zero-sum consistency of `D1` stencil matrices on constants for injective `ξ`. -/
theorem d1Stencil_sum_mulVec_const {N : ℕ} {ξ : Fin (N + 1) → ℝ} (hξ : Function.Injective ξ)
    (gL gR : ℝ[X]) (σ c : ℝ) :
    (d1LeftMat ξ gL (lwTimeAvgMatrix ξ σ) + d1CenterMat ξ gL gR (lwTimeAvgMatrix ξ σ) +
      d1RightMat ξ gR (lwTimeAvgMatrix ξ σ)) *ᵥ (fun _ ↦ c) = 0 := by
  rw [Matrix.add_mulVec, Matrix.add_mulVec, d1LeftMat_mulVec, d1CenterMat_mulVec,
    d1RightMat_mulVec, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    lwTimeAvgMatrix_mulVec_const hξ σ c, dotProduct_add, dotProduct_add, dotProduct_sub,
    dotProduct_sub, Lagrange.derivMatrix_mulVec_const hξ c, vandermondeLeft_dotProduct_const hξ,
    vandermondeRight_dotProduct_const hξ]; ext i; simp [Pi.add_apply]
/-- Zero-sum consistency of `D2` stencil matrices on constants for injective `ξ`. -/
theorem d2Stencil_sum_mulVec_const {N : ℕ} {ξ : Fin (N + 1) → ℝ} (hξ : Function.Injective ξ)
    (gL : ℝ[X]) (σ c : ℝ) :
    (d2LeftMat ξ gL (lwTimeAvgMatrix ξ σ) + d2CenterMat ξ gL (lwTimeAvgMatrix ξ σ) +
      d2RightMat N) *ᵥ (fun _ ↦ c) = 0 := by
  rw [Matrix.add_mulVec, Matrix.add_mulVec, d2LeftMat_mulVec, d2CenterMat_mulVec,
    d2RightMat_eq_zero, Matrix.zero_mulVec, add_zero, lwTimeAvgMatrix_mulVec_const hξ σ c,
    Lagrange.derivMatrix_mulVec_const hξ c, vandermondeLeft_dotProduct_const hξ,
    vandermondeRight_dotProduct_const hξ, zero_sub, add_neg_cancel]

end StencilMatrices

/-! ### 3. Complex Amplification Matrix `H(σ, κ)` and Fourier Stability -/
section AmplificationMatrix

/-- Amplification matrix
$H(\sigma, \kappa) = I - \sigma A_0 - \sigma e^{-i\kappa} A_{-1} - \sigma e^{i\kappa} A_{+1}$. -/
noncomputable def fourierAmpMatrix1D {N : ℕ}
    (Am1 A0 Ap1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (σ κ : ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  1 - (σ : ℂ) • A0.map (algebraMap ℝ ℂ) -
    ((σ : ℂ) * Complex.exp (-Complex.I * (κ : ℂ))) • Am1.map (algebraMap ℝ ℂ) -
    ((σ : ℂ) * Complex.exp (Complex.I * (κ : ℂ))) • Ap1.map (algebraMap ℝ ℂ)
theorem fourierAmpMatrix1D_def {N : ℕ}
    (Am1 A0 Ap1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (σ κ : ℝ) :
    fourierAmpMatrix1D Am1 A0 Ap1 σ κ = 1 - (σ : ℂ) • A0.map (algebraMap ℝ ℂ) -
      ((σ : ℂ) * Complex.exp (-Complex.I * (κ : ℂ))) • Am1.map (algebraMap ℝ ℂ) -
      ((σ : ℂ) * Complex.exp (Complex.I * (κ : ℂ))) • Ap1.map (algebraMap ℝ ℂ) := rfl
@[grind =] theorem fourierAmpMatrix1D_apply {N : ℕ}
    (Am1 A0 Ap1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (σ κ : ℝ) (i j : Fin (N + 1)) :
    fourierAmpMatrix1D Am1 A0 Ap1 σ κ i j =
      (if i = j then (1 : ℂ) else 0) - (σ : ℂ) * (A0 i j : ℂ) -
        (σ : ℂ) * Complex.exp (-Complex.I * (κ : ℂ)) * (Am1 i j : ℂ) -
        (σ : ℂ) * Complex.exp (Complex.I * (κ : ℂ)) * (Ap1 i j : ℂ) := by
  simp [fourierAmpMatrix1D_def, Matrix.one_apply, smul_eq_mul, mul_assoc]
/-- At `σ = 0`, the amplification matrix reduces to the identity matrix. -/
@[simp] theorem fourierAmpMatrix1D_zero_cfl {N : ℕ}
    (Am1 A0 Ap1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (κ : ℝ) :
    fourierAmpMatrix1D Am1 A0 Ap1 0 κ = 1 := by simp [fourierAmpMatrix1D_def]
/-- At `κ = 0`, $H(\sigma, 0) = I - \sigma (A_{-1} + A_0 + A_{+1})$. -/
theorem fourierAmpMatrix1D_zero {N : ℕ}
    (Am1 A0 Ap1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (σ : ℝ) :
    fourierAmpMatrix1D Am1 A0 Ap1 σ 0 = 1 - (σ : ℂ) • (Am1 + A0 + Ap1).map (algebraMap ℝ ℂ) := by
  ext i j; simp only [fourierAmpMatrix1D_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
    Complex.coe_algebraMap, Matrix.add_apply, Complex.ofReal_add, smul_eq_mul]; ring

/-- `fourierAmpMatrix1D` is `2π`-periodic in the nondimensional wavenumber `κ`. -/
theorem fourierAmpMatrix1D_add_two_pi {N : ℕ}
    (Am1 A0 Ap1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (σ κ : ℝ) :
    fourierAmpMatrix1D Am1 A0 Ap1 σ (κ + 2 * Real.pi) = fourierAmpMatrix1D Am1 A0 Ap1 σ κ := by
  have hp : Complex.exp (Complex.I * ((κ + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (κ : ℂ)) := by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add,
      show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I, mul_one]
  have hm : Complex.exp (-Complex.I * ((κ + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (κ : ℂ)) := by rw [neg_mul, Complex.exp_neg, neg_mul,
        Complex.exp_neg, hp]
  simp only [fourierAmpMatrix1D_def, hp, hm]

/-- `fourierAmpMatrix1D` is invariant under integer shifts by `2π`. -/
theorem fourierAmpMatrix1D_add_int_mul_two_pi {N : ℕ}
    (Am1 A0 Ap1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (σ κ : ℝ) (m : ℤ) :
    fourierAmpMatrix1D Am1 A0 Ap1 σ (κ + (m : ℝ) * (2 * Real.pi)) =
      fourierAmpMatrix1D Am1 A0 Ap1 σ κ := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih => rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc,
      fourierAmpMatrix1D_add_two_pi, ih]
  | pred k ih =>
    rw [← fourierAmpMatrix1D_add_two_pi, show κ + ((-k - 1 : ℤ) : ℝ) * (2 * Real.pi) +
      2 * Real.pi = κ + ((-k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, ih]

/-- Fourier mode evolution: `u e = exp (I * κ * e) • uHat` evolves by `fourierAmpMatrix1D`. -/
theorem stencil_step_fourier_mode {N : ℕ}
    (Am1 A0 Ap1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (σ κ : ℝ)
    (uHat : Fin (N + 1) → ℂ) (u : ℤ → Fin (N + 1) → ℂ)
    (hu : ∀ e : ℤ, u e = Complex.exp (Complex.I * ((κ : ℂ) * (e : ℂ))) • uHat) (e : ℤ) :
    (-(σ : ℂ) • Am1.map (algebraMap ℝ ℂ)) *ᵥ u (e - 1) +
        (1 - (σ : ℂ) • A0.map (algebraMap ℝ ℂ)) *ᵥ u e +
        (-(σ : ℂ) • Ap1.map (algebraMap ℝ ℂ)) *ᵥ u (e + 1) =
      Complex.exp (Complex.I * ((κ : ℂ) * (e : ℂ))) •
        (fourierAmpMatrix1D Am1 A0 Ap1 σ κ *ᵥ uHat) := by
  have hexp (d : ℤ) : Complex.exp (Complex.I * ((κ : ℂ) * ((e + d : ℤ) : ℂ))) =
      Complex.exp (Complex.I * ((κ : ℂ) * (e : ℂ))) *
        Complex.exp (Complex.I * ((κ : ℂ) * (d : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hu (e - 1), hu e, hu (e + 1), show e - 1 = e + (-1 : ℤ) by ring, hexp (-1), hexp 1,
    Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, fourierAmpMatrix1D_def]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, smul_sub, smul_smul,
    Int.cast_neg, Int.cast_one, mul_neg, mul_one, neg_mul]
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Zero-wavenumber consistency: `(Am1 + A0 + Ap1) *ᵥ 1 = 0` gives `1 ∈ spectrum ℂ H(σ, 0)`. -/
theorem one_mem_spectrum_fourierAmpMatrix1D_zero {N : ℕ}
    {Am1 A0 Ap1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hsum : (Am1 + A0 + Ap1) *ᵥ (fun _ ↦ (1 : ℝ)) = 0) (σ : ℝ) :
    (1 : ℂ) ∈ spectrum ℂ (fourierAmpMatrix1D Am1 A0 Ap1 σ 0) := by
  rw [spectrum.mem_iff]; intro hunit; obtain ⟨B, hB⟩ := hunit.exists_left_inv
  rw [Algebra.algebraMap_eq_smul_one, one_smul] at hB
  have hmap : (Am1 + A0 + Ap1).map (algebraMap ℝ ℂ) *ᵥ (fun _ ↦ (1 : ℂ)) = 0 := by
    ext i; have hi := congrFun hsum i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, mul_one,
      Pi.zero_apply] at hi ⊢; exact_mod_cast hi
  have h0 : (1 - fourierAmpMatrix1D Am1 A0 Ap1 σ 0) *ᵥ (fun _ ↦ (1 : ℂ)) = 0 := by
    rw [Matrix.sub_mulVec, fourierAmpMatrix1D_zero, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, hmap, smul_zero, sub_zero, sub_self]
  have h1 : (B *ᵥ ((1 - fourierAmpMatrix1D Am1 A0 Ap1 σ 0) *ᵥ (fun _ ↦ (1 : ℂ)))) 0 = 1 := by
    rw [Matrix.mulVec_mulVec, hB, Matrix.one_mulVec]
  rw [h0, Matrix.mulVec_zero] at h1; exact one_ne_zero h1.symm
/-- Zero-wavenumber consistency for `D1`: `1 ∈ spectrum ℂ (H_{D1}(σ, 0))` for injective `ξ`. -/
theorem one_mem_spectrum_d1_zero {N : ℕ} {ξ : Fin (N + 1) → ℝ} (hξ : Function.Injective ξ)
    (gL gR : ℝ[X]) (σ : ℝ) :
    (1 : ℂ) ∈ spectrum ℂ (fourierAmpMatrix1D (d1LeftMat ξ gL (lwTimeAvgMatrix ξ σ))
      (d1CenterMat ξ gL gR (lwTimeAvgMatrix ξ σ))
      (d1RightMat ξ gR (lwTimeAvgMatrix ξ σ)) σ 0) :=
  one_mem_spectrum_fourierAmpMatrix1D_zero (d1Stencil_sum_mulVec_const hξ gL gR σ 1) σ
/-- Zero-wavenumber consistency for `D2`: `1 ∈ spectrum ℂ (H_{D2}(σ, 0))` for injective `ξ`. -/
theorem one_mem_spectrum_d2_zero {N : ℕ} {ξ : Fin (N + 1) → ℝ} (hξ : Function.Injective ξ)
    (gL : ℝ[X]) (σ : ℝ) :
    (1 : ℂ) ∈ spectrum ℂ (fourierAmpMatrix1D (d2LeftMat ξ gL (lwTimeAvgMatrix ξ σ))
      (d2CenterMat ξ gL (lwTimeAvgMatrix ξ σ)) (d2RightMat N) σ 0) :=
  one_mem_spectrum_fourierAmpMatrix1D_zero (d2Stencil_sum_mulVec_const hξ gL σ 1) σ

/-- Spectral Fourier stability: every eigenvalue of `fourierAmpMatrix1D` on `[0, 2π]`
satisfies `‖μ‖ ≤ 1`. -/
def IsFourierStable1D {N : ℕ}
    (Am1 A0 Ap1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (σ : ℝ) : Prop :=
  ∀ κ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
    ∀ μ ∈ spectrum ℂ (fourierAmpMatrix1D Am1 A0 Ap1 σ κ), ‖μ‖ ≤ 1
theorem isFourierStable1D_def {N : ℕ}
    (Am1 A0 Ap1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (σ : ℝ) :
    IsFourierStable1D Am1 A0 Ap1 σ = (∀ κ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ∀ μ ∈ spectrum ℂ (fourierAmpMatrix1D Am1 A0 Ap1 σ κ), ‖μ‖ ≤ 1) := rfl
@[simp, grind =] theorem isFourierStable1D_iff {N : ℕ}
    (Am1 A0 Ap1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (σ : ℝ) :
    IsFourierStable1D Am1 A0 Ap1 σ ↔ ∀ κ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ∀ μ ∈ spectrum ℂ (fourierAmpMatrix1D Am1 A0 Ap1 σ κ), ‖μ‖ ≤ 1 := Iff.rfl

/-- By `2π`-periodicity, `IsFourierStable1D` is equivalent to spectral stability for all `κ : ℝ`. -/
theorem isFourierStable1D_iff_forall {N : ℕ}
    (Am1 A0 Ap1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (σ : ℝ) :
    IsFourierStable1D Am1 A0 Ap1 σ ↔
      ∀ κ : ℝ, ∀ μ ∈ spectrum ℂ (fourierAmpMatrix1D Am1 A0 Ap1 σ κ), ‖μ‖ ≤ 1 := by
  refine ⟨fun h κ μ hμ ↦ ?_, fun h κ _ μ hμ ↦ h κ μ hμ⟩
  set p := 2 * Real.pi; set m : ℤ := ⌊κ / p⌋; set κ₀ : ℝ := κ - (m : ℝ) * p
  have hper := fourierAmpMatrix1D_add_int_mul_two_pi Am1 A0 Ap1 σ κ₀ m
  rw [show κ₀ + (m : ℝ) * p = κ by ring] at hper; rw [hper] at hμ
  exact h κ₀ ⟨by linarith [(le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (κ / p))],
    by linarith [(div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (κ / p))]⟩ μ hμ

end AmplificationMatrix

/-! ### 4. Concrete Stability Witnesses and Sharpness (`N = 0` Radau, `N = 1` GLL `g₂` `D2`) -/
section ConcreteStability

private lemma mem_spectrum_fin_one_iff {M : Matrix (Fin 1) (Fin 1) ℂ} {μ : ℂ} :
    μ ∈ spectrum ℂ M ↔ μ = M 0 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Matrix.det_unique]; simp [Algebra.algebraMap_eq_smul_one, sub_eq_zero]
private lemma mem_spectrum_fin_two_iff {M : Matrix (Fin 2) (Fin 2) ℂ} {μ : ℂ} :
    μ ∈ spectrum ℂ M ↔ (μ - M 0 0) * (μ - M 1 1) - M 0 1 * M 1 0 = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Matrix.det_fin_two]; simp [Algebra.algebraMap_eq_smul_one]
private lemma exp_neg_I_mul_ofReal (κ : ℝ) :
    Complex.exp (-Complex.I * (κ : ℂ)) = (Real.cos κ : ℂ) - (Real.sin κ : ℂ) * Complex.I := by
  rw [show -Complex.I * (κ : ℂ) = ((-κ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I]; simp; ring
private lemma re_add_mul_I (x y : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
private lemma im_add_mul_I (x y : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp

/-- Explicit `N = 0` Radau stencil matrices: `T = 1`, `A_{-1} = -1`, `A_0 = 1`, `A_{+1} = 0`. -/
theorem radau_zero_stencil_matrices (σ : ℝ) :
    let ξ := Quadrature.gaussLegendreUnitNodes 0
    let gL := radauLeftPoly 0; let gR := radauRightPoly 0; let T := lwTimeAvgMatrix ξ σ
    T = 1 ∧ d2LeftMat ξ gL T = -1 ∧ d2CenterMat ξ gL T = 1 ∧ d2RightMat 0 = 0 ∧
      d1LeftMat ξ gL T = -1 ∧ d1CenterMat ξ gL gR T = 1 ∧ d1RightMat ξ gR T = 0 := by
  intro ξ gL gR T; have hT : T = 1 := lwTimeAvgMatrix_zero_deg ξ σ
  have hVL : vandermondeLeft ξ = fun _ ↦ 1 := by ext j; fin_cases j; simp [Lagrange.basis]
  have hVR : vandermondeRight ξ = fun _ ↦ 1 := by ext j; fin_cases j; simp [Lagrange.basis]
  have hD : Lagrange.derivMatrix ξ = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [Lagrange.basis]
  have hbL : corrDerivVec ξ gL = fun _ ↦ -1 := by
    have hg : gL = 1 - Polynomial.X := Polynomial.funext fun t ↦ by
      simp [gL, radauLeftPoly_eval]; ring
    ext i; simp [corrDerivVec_apply, hg]
  have hbR : corrDerivVec ξ gR = fun _ ↦ 1 := by
    ext i; simp [corrDerivVec_apply, show gR = Polynomial.X from
      Polynomial.funext fun t ↦ by simp [gR, radauRightPoly_eval]]
  refine ⟨hT, ?_, ?_, rfl, ?_, ?_, ?_⟩ <;> [rw [d2LeftMat_def]; rw [d2CenterMat_def];
    rw [d1LeftMat_def]; rw [d1CenterMat_def]; rw [d1RightMat_def]] <;>
    simp only [hT, hD, hbL, hbR, hVL, hVR] <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply] <;> norm_num

private theorem isFourierStable1D_neg_one_one_zero_iff (σ : ℝ) :
    0 ≤ σ ∧ σ ≤ 1 ↔ IsFourierStable1D (-1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 σ := by
  have heig (κ : ℝ) (μ : ℂ) :
      μ ∈ spectrum ℂ (fourierAmpMatrix1D (-1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 σ κ) ↔
        μ = (1 - σ + σ * Real.cos κ : ℝ) + (-(σ * Real.sin κ) : ℝ) * Complex.I := by
    rw [mem_spectrum_fin_one_iff, fourierAmpMatrix1D_apply, exp_neg_I_mul_ofReal]; simp; ring_nf
  constructor
  · rintro ⟨hσ0, hσ1⟩ κ _ μ hμ; rw [(heig κ μ).mp hμ]
    have hns : ‖((1 - σ + σ * Real.cos κ : ℝ) + (-(σ * Real.sin κ) : ℝ) * Complex.I : ℂ)‖ ^ 2 =
        1 - 2 * σ * (1 - σ) * (1 - Real.cos κ) := by
      rw [Complex.sq_norm, Complex.normSq_apply, re_add_mul_I, im_add_mul_I]
      linear_combination σ ^ 2 * (by linarith [Real.cos_sq_add_sin_sq κ] :
        Real.sin κ ^ 2 = 1 - Real.cos κ ^ 2)
    have hnn := mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * σ) (sub_nonneg.mpr hσ1))
      (sub_nonneg.mpr (Real.cos_le_one κ))
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hns, one_pow]; linarith)
  · intro hstab
    have hle := hstab Real.pi ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩ ((1 - 2 * σ : ℝ) : ℂ)
      (by rw [heig]; simp [Real.cos_pi, Real.sin_pi]; ring)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le] at hle
    exact ⟨by linarith [hle.2], by linarith [hle.1]⟩

/-- Exact CFL stability characterization for `N = 0` Radau with `D2` dissipation. -/
theorem isFourierStable1D_radau_zero_d2_iff (σ : ℝ) :
    let ξ := Quadrature.gaussLegendreUnitNodes 0
    let gL := radauLeftPoly 0; let T := lwTimeAvgMatrix ξ σ
    0 ≤ σ ∧ σ ≤ 1 ↔ IsFourierStable1D (d2LeftMat ξ gL T) (d2CenterMat ξ gL T) (d2RightMat 0) σ := by
  obtain ⟨_, hL, hC, hR, _, _, _⟩ := radau_zero_stencil_matrices σ
  dsimp only; rw [hL, hC, hR]; exact isFourierStable1D_neg_one_one_zero_iff σ
/-- Exact CFL stability characterization for `N = 0` Radau with `D1` dissipation. -/
theorem isFourierStable1D_radau_zero_d1_iff (σ : ℝ) :
    let ξ := Quadrature.gaussLegendreUnitNodes 0
    let gL := radauLeftPoly 0; let gR := radauRightPoly 0; let T := lwTimeAvgMatrix ξ σ
    0 ≤ σ ∧ σ ≤ 1 ↔
      IsFourierStable1D (d1LeftMat ξ gL T) (d1CenterMat ξ gL gR T) (d1RightMat ξ gR T) σ := by
  obtain ⟨_, _, _, _, hL, hC, hR⟩ := radau_zero_stencil_matrices σ
  dsimp only; rw [hL, hC, hR]; exact isFourierStable1D_neg_one_one_zero_iff σ

/-- Explicit `N = 1` GLL + `g₂` + `D2` stencil matrices (`A_{-1}, A_0, A_{+1} = 0`). -/
theorem gll_one_g2_d2_matrices (σ : ℝ) :
    let ξ := Quadrature.gaussLobattoUnitNodes 1
    let gL := g2LeftPoly 1; let T := lwTimeAvgMatrix ξ σ
    d2LeftMat ξ gL T = !![-σ, -2 + σ; 0, 0] ∧
      d2CenterMat ξ gL T = !![1 + σ, 1 - σ; -1, 1] ∧ d2RightMat 1 = 0 := by
  intro ξ gL T; have hξ : Function.Injective ξ := Quadrature.injective_gaussLobattoUnitNodes 1
  have hξ0 : ξ 0 = 0 := Quadrature.gaussLobattoUnitNodes_zero 1
  have hξ1 : ξ 1 = 1 := Quadrature.gaussLobattoUnitNodes_last (le_rfl : 1 ≤ 1)
  have hVL : vandermondeLeft ξ = ![1, 0] := by
    ext j; fin_cases j <;> rw [vandermondeLeft_apply, ← hξ0]
    · exact Lagrange.eval_basis_self hξ.injOn (Finset.mem_univ 0)
    · exact Lagrange.eval_basis_of_ne (by decide : (1 : Fin 2) ≠ 0) (Finset.mem_univ 0)
  have hVR : vandermondeRight ξ = ![0, 1] := by
    ext j; fin_cases j <;> rw [vandermondeRight_apply, ← hξ1]
    · exact Lagrange.eval_basis_of_ne (by decide : (0 : Fin 2) ≠ 1) (Finset.mem_univ 1)
    · exact Lagrange.eval_basis_self hξ.injOn (Finset.mem_univ 1)
  have hD1 (i : Fin 2) : Lagrange.derivMatrix ξ i 1 = 1 := by
    have h := congrFun (Lagrange.derivMatrix_mulVec_poly (M := 1) hξ Polynomial.natDegree_X_le) i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h; simpa [hξ0, hξ1] using h
  have hD0 (i : Fin 2) : Lagrange.derivMatrix ξ i 0 = -1 := by
    have h := congrFun (Lagrange.derivMatrix_mulVec_const hξ 1) i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
    simp only [mul_one, hD1 i, Pi.zero_apply] at h; linarith
  have hD : Lagrange.derivMatrix ξ = Matrix.of (fun _ j : Fin 2 ↦ if j = 0 then -1 else 1) := by
    ext i j; rw [Matrix.of_apply]; fin_cases j <;>
      [exact (hD0 i).trans (by simp); exact (hD1 i).trans (by simp)]
  have hg : gL = (1 - Polynomial.X) ^ 2 := Polynomial.funext fun t ↦ by
    rw [show gL = g2LeftPoly 1 from rfl, g2LeftPoly_eval, Polynomial.legendre_zero,
      Polynomial.legendre_one, Polynomial.legendre_two]; simp; ring
  have hbL : corrDerivVec ξ gL = ![-2, 0] := by
    ext i; fin_cases i <;> [simp [corrDerivVec_apply, hg, hξ0, Polynomial.derivative_pow];
      simp [corrDerivVec_apply, hg, hξ1, Polynomial.derivative_pow]]
  have hT_eq : T = 1 + (1 / 2 : ℝ) • (-σ • Lagrange.derivMatrix ξ) := by
    simp [T, lwTimeAvgMatrix_def, Finset.sum_range_succ, Nat.factorial]; norm_num
  refine ⟨?_, ?_, rfl⟩ <;> [rw [d2LeftMat_def, hT_eq, hD, hbL, hVR];
    rw [d2CenterMat_def, hT_eq, hD, hbL, hVL]] <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma gll_one_g2_d2_char_eq (σ κ : ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ (fourierAmpMatrix1D
      (d2LeftMat (Quadrature.gaussLobattoUnitNodes 1) (g2LeftPoly 1)
        (lwTimeAvgMatrix (Quadrature.gaussLobattoUnitNodes 1) σ))
      (d2CenterMat (Quadrature.gaussLobattoUnitNodes 1) (g2LeftPoly 1)
        (lwTimeAvgMatrix (Quadrature.gaussLobattoUnitNodes 1) σ))
      (d2RightMat 1) σ κ) ↔
      μ ^ 2 - (2 - 2 * (σ : ℂ) - (σ : ℂ) ^ 2 * (1 - Complex.exp (-Complex.I * (κ : ℂ)))) * μ +
        ((1 - (σ : ℂ)) ^ 2 - (σ : ℂ) ^ 2 * Complex.exp (-Complex.I * (κ : ℂ))) = 0 := by
  obtain ⟨hL, hC, hR⟩ := gll_one_g2_d2_matrices σ; rw [hL, hC, hR, mem_spectrum_fin_two_iff]
  simp only [fourierAmpMatrix1D_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.zero_apply, Complex.ofReal_zero, mul_zero, sub_zero, ↓reduceIte,
    show (0 : Fin 2) ≠ 1 from by decide, show (1 : Fin 2) ≠ 0 from by decide]; push_cast; ring_nf

/-- At `σ = 1`, `N = 1` GLL + `g₂` + `D2` has exact eigenvalues `e^{-iκ}` and `-1`. -/
theorem gll_one_g2_d2_spectrum_one (κ : ℝ) :
    spectrum ℂ (fourierAmpMatrix1D
      (d2LeftMat (Quadrature.gaussLobattoUnitNodes 1) (g2LeftPoly 1)
        (lwTimeAvgMatrix (Quadrature.gaussLobattoUnitNodes 1) 1))
      (d2CenterMat (Quadrature.gaussLobattoUnitNodes 1) (g2LeftPoly 1)
        (lwTimeAvgMatrix (Quadrature.gaussLobattoUnitNodes 1) 1))
      (d2RightMat 1) 1 κ) = {Complex.exp (-Complex.I * (κ : ℂ)), -1} := by
  ext μ; rw [gll_one_g2_d2_char_eq 1 κ μ]; simp only [Complex.ofReal_one]
  rw [show μ ^ 2 - (2 - 2 * (1 : ℂ) - 1 ^ 2 * (1 - Complex.exp (-Complex.I * (κ : ℂ)))) * μ +
      ((1 - (1 : ℂ)) ^ 2 - 1 ^ 2 * Complex.exp (-Complex.I * (κ : ℂ))) =
      (μ - Complex.exp (-Complex.I * (κ : ℂ))) * (μ + 1) by ring,
    mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Exact spectral Fourier stability of `N = 1` GLL + `g₂` + `D2` at `σ = 1`. -/
theorem isFourierStable1D_gll_one_g2_d2_one :
    let ξ := Quadrature.gaussLobattoUnitNodes 1
    let gL := g2LeftPoly 1; let T := lwTimeAvgMatrix ξ 1
    IsFourierStable1D (d2LeftMat ξ gL T) (d2CenterMat ξ gL T) (d2RightMat 1) 1 := by
  dsimp only; intro κ _ μ hμ; rw [gll_one_g2_d2_spectrum_one κ] at hμ; rcases hμ with rfl | rfl
  · rw [show -Complex.I * (κ : ℂ) = Complex.I * ((-κ : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal]
  · simp

/-- Sharpness witness for `N = 1` GLL + `g₂` + `D2`: `1 - 2 * σ ∈ spectrum ℂ (H(σ, 0))`. -/
theorem gll_one_g2_d2_sharpness_mem_spectrum (σ : ℝ) :
    let ξ := Quadrature.gaussLobattoUnitNodes 1
    let gL := g2LeftPoly 1; let T := lwTimeAvgMatrix ξ σ
    ((1 - 2 * σ : ℝ) : ℂ) ∈ spectrum ℂ
      (fourierAmpMatrix1D (d2LeftMat ξ gL T) (d2CenterMat ξ gL T) (d2RightMat 1) σ 0) := by
  dsimp only; rw [gll_one_g2_d2_char_eq σ 0 ((1 - 2 * σ : ℝ) : ℂ)]; simp; ring

/-- Sharpness of `0 ≤ σ ≤ 1` for `N = 1` GLL + `g₂` + `D2`: `σ ∉ [0, 1]` is unstable. -/
theorem not_isFourierStable1D_gll_one_g2_d2_of_not_mem_Icc {σ : ℝ} (hσ : σ ∉ Set.Icc (0 : ℝ) 1) :
    let ξ := Quadrature.gaussLobattoUnitNodes 1
    let gL := g2LeftPoly 1; let T := lwTimeAvgMatrix ξ σ
    ¬ IsFourierStable1D (d2LeftMat ξ gL T) (d2CenterMat ξ gL T) (d2RightMat 1) σ := by
  intro ξ gL T hstab
  have hle := hstab 0 ⟨le_rfl, Real.two_pi_pos.le⟩ _ (gll_one_g2_d2_sharpness_mem_spectrum σ)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le] at hle
  exact hσ ⟨by linarith [hle.2], by linarith [hle.1]⟩

private lemma norm_le_one_of_schur_cohn {b c μ : ℂ} (hchar : μ ^ 2 - b * μ + c = 0)
    (hc : Complex.normSq c < 1)
    (hdisc : 0 ≤ (1 - Complex.normSq c) ^ 2 - Complex.normSq (b - starRingEnd ℂ b * c)) :
    ‖μ‖ ≤ 1 := by
  set μ' : ℂ := b - μ
  have hprod : μ * μ' = c :=
    sub_eq_zero.mp (by rw [show μ * μ' - c = -(μ ^ 2 - b * μ + c) by ring, hchar, neg_zero])
  have hid : (1 - Complex.normSq (μ * μ')) ^ 2 -
      Complex.normSq (μ + μ' - starRingEnd ℂ (μ + μ') * (μ * μ')) =
      (1 - Complex.normSq μ) * (1 - Complex.normSq μ') *
        Complex.normSq (1 - μ * starRingEnd ℂ μ') := by
    simp only [Complex.normSq_apply, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im]; ring
  by_contra hgt; push Not at hgt; have hμ := Complex.one_lt_normSq_iff.mpr hgt
  have hμ' : Complex.normSq μ' < 1 := by
    nlinarith [Complex.normSq_nonneg μ', (by rwa [← Complex.normSq_mul, hprod] :
      Complex.normSq μ * Complex.normSq μ' < 1)]
  have hne : 1 - μ * starRingEnd ℂ μ' ≠ 0 := fun hz ↦ by
    have h1 : Complex.normSq (μ * starRingEnd ℂ μ') = 1 := by
      rw [← sub_eq_zero.mp hz, Complex.normSq_one]
    rw [Complex.normSq_mul, Complex.normSq_conj, ← Complex.normSq_mul, hprod] at h1; linarith
  have hneg := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hμ) (sub_pos.mpr hμ'))
    (Complex.normSq_pos.mpr hne)
  rw [← hid, show μ + μ' = b by simp [μ'], hprod] at hneg; linarith

/-- Complete CFL characterization for `N = 1` GLL + `g₂` + `D2`: `0 ≤ σ ≤ 1 ↔ IsFourierStable1D`. -/
theorem isFourierStable1D_gll_one_g2_d2_iff (σ : ℝ) :
    let ξ := Quadrature.gaussLobattoUnitNodes 1
    let gL := g2LeftPoly 1; let T := lwTimeAvgMatrix ξ σ
    0 ≤ σ ∧ σ ≤ 1 ↔ IsFourierStable1D (d2LeftMat ξ gL T) (d2CenterMat ξ gL T) (d2RightMat 1) σ := by
  intro ξ gL T; refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun hstab ↦ by
    by_contra hnot; exact not_isFourierStable1D_gll_one_g2_d2_of_not_mem_Icc hnot hstab⟩
  by_cases hσ0 : σ = 0
  · subst hσ0; intro κ _ μ hμ; rw [fourierAmpMatrix1D_zero_cfl, mem_spectrum_fin_two_iff] at hμ
    obtain rfl : μ = 1 := sub_eq_zero.mp (by simpa using hμ); rw [norm_one]
  by_cases hσ1 : σ = 1
  · subst hσ1; exact isFourierStable1D_gll_one_g2_d2_one
  have hσ_pos : 0 < σ := lt_of_le_of_ne h0 (Ne.symm hσ0)
  have hσ_lt1 : σ < 1 := lt_of_le_of_ne h1 hσ1
  intro κ _ μ hμ; set z := Complex.exp (-Complex.I * (κ : ℂ))
  set b := 2 - 2 * (σ : ℂ) - (σ : ℂ) ^ 2 * (1 - z); set c := (1 - (σ : ℂ)) ^ 2 - (σ : ℂ) ^ 2 * z
  have hz : z = (Real.cos κ : ℂ) - (Real.sin κ : ℂ) * Complex.I := exp_neg_I_mul_ofReal κ
  have hb_eq : b = (2 - 2 * σ - σ ^ 2 * (1 - Real.cos κ) : ℝ) +
      (-(σ ^ 2 * Real.sin κ) : ℝ) * Complex.I := by simp only [b, hz]; push_cast; ring
  have hc_eq : c = ((1 - σ) ^ 2 - σ ^ 2 * Real.cos κ : ℝ) +
      (σ ^ 2 * Real.sin κ : ℝ) * Complex.I := by simp only [c, hz]; push_cast; ring
  have hcs : Real.sin κ ^ 2 = 1 - Real.cos κ ^ 2 := by linarith [Real.cos_sq_add_sin_sq κ]
  have hnc : 1 - Complex.normSq c = 2 * σ * (1 - σ) * (2 - σ * (1 - σ) * (1 - Real.cos κ)) := by
    rw [Complex.normSq_apply, hc_eq, re_add_mul_I, im_add_mul_I]; linear_combination -σ ^ 4 * hcs
  have hc_lt1 : Complex.normSq c < 1 := by
    have h1 : σ * (1 - σ) * (1 - Real.cos κ) ≤ 1 / 2 := (mul_le_mul
      (by nlinarith [sq_nonneg (σ - 1 / 2)] : σ * (1 - σ) ≤ 1 / 4)
      (by linarith [Real.neg_one_le_cos κ] : 1 - Real.cos κ ≤ 2)
      (sub_nonneg.mpr (Real.cos_le_one κ)) (by norm_num)).trans (by norm_num)
    nlinarith [hnc, mul_pos hσ_pos (sub_pos.mpr hσ_lt1)]
  refine norm_le_one_of_schur_cohn ((gll_one_g2_d2_char_eq σ κ μ).mp hμ) hc_lt1 ?_
  have h1mσ : 0 ≤ 1 - σ := (sub_pos.mpr hσ_lt1).le
  rw [show (1 - Complex.normSq c) ^ 2 - Complex.normSq (b - starRingEnd ℂ b * c) =
      16 * σ ^ 4 * (1 - σ) ^ 3 * (1 - Real.cos κ) ^ 2 by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im]
    rw [hb_eq, hc_eq, re_add_mul_I, im_add_mul_I, re_add_mul_I, im_add_mul_I]
    linear_combination (8 * σ ^ 4 * (σ - 1) * (σ ^ 2 * Real.cos κ - σ ^ 2 + 2)) * hcs]
  positivity

end ConcreteStability
end Papers.arxiv_2207_02954
