module

/- Source paper attribution (adapted work):
   Adapted from: Pelin G. Geredeli, Carson Givens, and Ahmed Zytoon, "Numerical Approximations
   for the Null Controllers of Structurally Damped Plate Dynamics", arXiv:2209.08486 (v1),
   https://arxiv.org/abs/2209.08486.
   Copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import Papers.arxiv_2209_08486.FdmSemidiscrete

/-!
# Fully-Discrete Backward-Euler FDM Scheme and Algorithm 2

This module formalizes the Section 4.2 fully-discrete backward-Euler FDM scheme, Algorithm 2,
and concrete intended-domain non-vacuity check of Geredeli–Givens–Zytoon (`arXiv:2209.08486v1`):

1. **Section 4.2 Fully-Discrete Backward-Euler FDM Scheme & Algorithm 2**:
   `fdmBackwardEulerMatrix`, `fdmBackwardEulerSchur`, unconditional unique solvability
   `existsUnique_fdmBackwardEuler_step` for all `a > 0, rho > 0, dt > 0`, and the explicit
   Algorithm 2 recurrences `fdmAlg2HomState`, `fdmAlg2Mu0`, `fdmAlg2G`, `fdmAlg2Mu1Deriv`,
   `fdmAlg2Control`, `fdmAlg2State` satisfying every Algorithm 2 equation.
2. **Concrete Intended-Domain Non-Vacuity**: `fdm_pi_fin2_witness` at `a = π`, `n = 2`,
   `rho = 5/2`, `T = 1/2`.

## Main declarations

- `Papers.arxiv_2209_08486.fdmBackwardEulerMatrix`,
  `Papers.arxiv_2209_08486.fdmBackwardEulerMatrix_def`,
  `Papers.arxiv_2209_08486.fdmBackwardEulerSchur`,
  `Papers.arxiv_2209_08486.fdmBackwardEulerSchur_def`,
  `Papers.arxiv_2209_08486.posDef_fdmBackwardEulerSchur`,
  `Papers.arxiv_2209_08486.isUnit_fdmBackwardEulerMatrix`,
  `Papers.arxiv_2209_08486.existsUnique_fdmBackwardEuler_step`,
  `Papers.arxiv_2209_08486.fdmBackwardEulerStep`,
  `Papers.arxiv_2209_08486.fdmBackwardEulerStep_def`,
  `Papers.arxiv_2209_08486.fdmBackwardEulerStep_spec`.
- `Papers.arxiv_2209_08486.fdmAlg2HomState`,
  `Papers.arxiv_2209_08486.fdmAlg2HomState_zero`,
  `Papers.arxiv_2209_08486.fdmAlg2HomState_succ`,
  `Papers.arxiv_2209_08486.fdmAlg2HomState_succ_fst`,
  `Papers.arxiv_2209_08486.fdmAlg2HomState_succ_snd`,
  `Papers.arxiv_2209_08486.fdmAlg2Mu0`,
  `Papers.arxiv_2209_08486.fdmAlg2Mu0_def`,
  `Papers.arxiv_2209_08486.fdmAlg2Mu0_eq`,
  `Papers.arxiv_2209_08486.fdmAlg2G`,
  `Papers.arxiv_2209_08486.fdmAlg2G_def`,
  `Papers.arxiv_2209_08486.fdmAlg2G_eq`,
  `Papers.arxiv_2209_08486.fdmAlg2Mu1Deriv`,
  `Papers.arxiv_2209_08486.fdmAlg2Mu1Deriv_def`,
  `Papers.arxiv_2209_08486.fdmLaplacian_mulVec_fdmAlg2Mu1Deriv`,
  `Papers.arxiv_2209_08486.fdmAlg2Control`,
  `Papers.arxiv_2209_08486.fdmAlg2Control_def`,
  `Papers.arxiv_2209_08486.fdmAlg2State`,
  `Papers.arxiv_2209_08486.fdmAlg2State_zero`,
  `Papers.arxiv_2209_08486.fdmAlg2State_succ`,
  `Papers.arxiv_2209_08486.fdmAlg2State_succ_fst`,
  `Papers.arxiv_2209_08486.fdmAlg2State_succ_snd`,
  `Papers.arxiv_2209_08486.fdm_alg2_equations`,
  `Papers.arxiv_2209_08486.fdm_pi_fin2_witness`.

## Source correspondence

Formalizes Section 4.2 (`lines 1256–1454`) of `main.tex`
(`arXiv:2209.08486v1`):
- –: `fdmBackwardEulerMatrix`, `fdmBackwardEulerSchur`,
  `existsUnique_fdmBackwardEuler_step`, `fdmAlg2HomState`, `fdmAlg2Mu0`, `fdmAlg2G`,
  `fdmAlg2Mu1Deriv`, `fdmAlg2Control`, `fdmAlg2State`, `fdm_alg2_equations`.

## Formalization Notes

In addition to the errata already recorded in `FdmLaplacian.lean`, `DampedPlateMatrix.lean`, and
`FdmSemidiscrete.lean`:
1. Section 4.2 (`\eqref{FDMIKM}`, line 1291) prints
   `K_N = [B_N, B_N A_{FD,N}]`; the product order should be `A_{FD,N} B_N` as in `\eqref{FDMIKMP}`.
2. Section 4.2 (`\eqref{FDMHNC3}`, line 1341; `\eqref{FDMHVFTD1}`, line 1349) omits the
   homogeneous subscript `h` on `[v_N(0), w_N(0)]` and `v_N^j`; Algorithm 2 (`\eqref{FDMHVFTDALG}`)
   uses `v_{N,h}^j`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2209_08486

/-! ### 1. Fully-Discrete Backward-Euler FDM Scheme and Algorithm 2 -/

section FullyDiscreteAlgorithm2

/-- Implicit backward-Euler $2 \times 2$ block matrix
$\begin{bmatrix} I_N & -\Delta t\, D_N \\ \Delta t\, D_N & I_N + \rho\,\Delta t\, D_N \end{bmatrix}$
for the fully-discrete finite-difference damped plate scheme. -/
noncomputable def fdmBackwardEulerMatrix (a : ℝ) (n : ℕ) (rho dt : ℝ) :
    Matrix ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℝ :=
  backwardEulerBlockMatrix (fdmLaplacian a n) rho dt

/-- Definitional unfolding of `fdmBackwardEulerMatrix`. -/
theorem fdmBackwardEulerMatrix_def (a : ℝ) (n : ℕ) (rho dt : ℝ) :
    fdmBackwardEulerMatrix a n rho dt = backwardEulerBlockMatrix (fdmLaplacian a n) rho dt := rfl

/-- Schur complement $I_N + (\rho\,\Delta t) D_N + (\Delta t\, D_N)^2$ of `fdmBackwardEulerMatrix`.
-/
noncomputable def fdmBackwardEulerSchur (a : ℝ) (n : ℕ) (rho dt : ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  backwardEulerSchur (fdmLaplacian a n) rho dt

/-- Definitional unfolding of `fdmBackwardEulerSchur`. -/
theorem fdmBackwardEulerSchur_def (a : ℝ) (n : ℕ) (rho dt : ℝ) :
    fdmBackwardEulerSchur a n rho dt = backwardEulerSchur (fdmLaplacian a n) rho dt := rfl

/-- Positive definiteness of `fdmBackwardEulerSchur a n rho dt` for all `a > 0`, `rho > 0`,
and `dt > 0`. -/
theorem posDef_fdmBackwardEulerSchur {a : ℝ} (ha : 0 < a) (n : ℕ) {rho dt : ℝ}
    (hrho : 0 < rho) (hdt : 0 < dt) :
    (fdmBackwardEulerSchur a n rho dt).PosDef := by
  rw [fdmBackwardEulerSchur_def]
  exact posDef_backwardEulerSchur (posDef_fdmLaplacian ha n) hrho hdt

/-- Invertibility of `fdmBackwardEulerMatrix a n rho dt` for all `a > 0`, `rho > 0`, `dt > 0`. -/
theorem isUnit_fdmBackwardEulerMatrix {a : ℝ} (ha : 0 < a) (n : ℕ) {rho dt : ℝ}
    (hrho : 0 < rho) (hdt : 0 < dt) :
    IsUnit (fdmBackwardEulerMatrix a n rho dt) := by
  rw [fdmBackwardEulerMatrix_def]
  exact isUnit_backwardEulerBlockMatrix (posDef_fdmLaplacian ha n) hrho hdt

private lemma fdmBackwardEulerMatrix_mulVec_elim (a : ℝ) (n : ℕ) (rho dt : ℝ)
    (v w : Fin n × Fin n → ℝ) :
    fdmBackwardEulerMatrix a n rho dt *ᵥ Sum.elim v w =
      Sum.elim (v - dt • (fdmLaplacian a n *ᵥ w))
        (w + dt • (fdmLaplacian a n *ᵥ (v + rho • w))) := by
  rw [fdmBackwardEulerMatrix_def, backwardEulerBlockMatrix_def, Matrix.fromBlocks_mulVec]
  ext s; cases s with
  | inl ij =>
    simp [Matrix.one_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, sub_eq_add_neg]
  | inr ij =>
    simp [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_smul, smul_smul]
    ring

/-- Unconditional unique solvability of each backward-Euler finite-difference time step for all
`a > 0`, `rho > 0`, and `dt > 0`. -/
theorem existsUnique_fdmBackwardEuler_step {a : ℝ} (ha : 0 < a) (n : ℕ) {rho dt : ℝ}
    (hrho : 0 < rho) (hdt : 0 < dt) (v_prev w_prev u_next : Fin n × Fin n → ℝ) :
    ∃! vw : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ),
      vw.1 - dt • (fdmLaplacian a n *ᵥ vw.2) = v_prev ∧
      vw.2 + dt • (fdmLaplacian a n *ᵥ (vw.1 + rho • vw.2)) = dt • u_next + w_prev := by
  obtain ⟨x, hx, huniq⟩ := existsUnique_backwardEuler_step (posDef_fdmLaplacian ha n)
    hrho hdt (Sum.elim v_prev (dt • u_next + w_prev))
  have hx_elim : x = Sum.elim (fun ij ↦ x (Sum.inl ij)) (fun ij ↦ x (Sum.inr ij)) := by
    ext s; cases s <;> rfl
  refine ⟨(fun ij ↦ x (Sum.inl ij), fun ij ↦ x (Sum.inr ij)), ?_, ?_⟩
  · have hmul : fdmBackwardEulerMatrix a n rho dt *ᵥ
        Sum.elim (fun ij ↦ x (Sum.inl ij)) (fun ij ↦ x (Sum.inr ij)) =
        Sum.elim v_prev (dt • u_next + w_prev) := by
      rw [← hx_elim, fdmBackwardEulerMatrix_def]; exact hx
    rw [fdmBackwardEulerMatrix_mulVec_elim] at hmul
    exact ⟨funext fun ij ↦ congrFun hmul (Sum.inl ij),
      funext fun ij ↦ congrFun hmul (Sum.inr ij)⟩
  · rintro ⟨v, w⟩ ⟨h1, h2⟩
    have hmul : backwardEulerBlockMatrix (fdmLaplacian a n) rho dt *ᵥ Sum.elim v w =
        Sum.elim v_prev (dt • u_next + w_prev) := by
      rw [← fdmBackwardEulerMatrix_def, fdmBackwardEulerMatrix_mulVec_elim, h1, h2]
    have heq := huniq (Sum.elim v w) hmul
    exact Prod.ext (funext fun ij ↦ congrFun heq (Sum.inl ij))
      (funext fun ij ↦ congrFun heq (Sum.inr ij))

/-- Explicit single backward-Euler step solving
$\begin{bmatrix} I_N & -\Delta t D_N \\ \Delta t D_N & I_N + \rho\Delta t D_N \end{bmatrix}
\begin{bmatrix} v \\ w \end{bmatrix} = \begin{bmatrix} v_{\mathrm{prev}} \\
\Delta t\, u_{\mathrm{next}} + w_{\mathrm{prev}} \end{bmatrix}$. -/
noncomputable def fdmBackwardEulerStep (a : ℝ) (n : ℕ) (rho dt : ℝ)
    (v_prev w_prev u_next : Fin n × Fin n → ℝ) :
    (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) :=
  let sol := backwardEulerBlockMatrixInv (fdmLaplacian a n) rho dt *ᵥ
    Sum.elim v_prev (dt • u_next + w_prev)
  (fun ij ↦ sol (Sum.inl ij), fun ij ↦ sol (Sum.inr ij))

/-- Definitional unfolding of `fdmBackwardEulerStep`. -/
theorem fdmBackwardEulerStep_def (a : ℝ) (n : ℕ) (rho dt : ℝ)
    (v_prev w_prev u_next : Fin n × Fin n → ℝ) :
    fdmBackwardEulerStep a n rho dt v_prev w_prev u_next =
      (fun ij ↦ (backwardEulerBlockMatrixInv (fdmLaplacian a n) rho dt *ᵥ
          Sum.elim v_prev (dt • u_next + w_prev)) (Sum.inl ij),
       fun ij ↦ (backwardEulerBlockMatrixInv (fdmLaplacian a n) rho dt *ᵥ
          Sum.elim v_prev (dt • u_next + w_prev)) (Sum.inr ij)) := rfl

/-- Exact backward-Euler equation satisfaction for `fdmBackwardEulerStep` when `a > 0`,
`rho > 0`, and `dt > 0`. -/
theorem fdmBackwardEulerStep_spec {a : ℝ} (ha : 0 < a) (n : ℕ) {rho dt : ℝ}
    (hrho : 0 < rho) (hdt : 0 < dt) (v_prev w_prev u_next : Fin n × Fin n → ℝ) :
    let vw := fdmBackwardEulerStep a n rho dt v_prev w_prev u_next
    vw.1 - dt • (fdmLaplacian a n *ᵥ vw.2) = v_prev ∧
      vw.2 + dt • (fdmLaplacian a n *ᵥ (vw.1 + rho • vw.2)) = dt • u_next + w_prev := by
  intro vw
  let b := Sum.elim v_prev (dt • u_next + w_prev)
  have hsol : backwardEulerBlockMatrix (fdmLaplacian a n) rho dt *ᵥ
      (backwardEulerBlockMatrixInv (fdmLaplacian a n) rho dt *ᵥ b) = b := by
    rw [Matrix.mulVec_mulVec,
      backwardEulerBlockMatrix_mul_inv (posDef_fdmLaplacian ha n) hrho hdt, Matrix.one_mulVec]
  have helim : backwardEulerBlockMatrixInv (fdmLaplacian a n) rho dt *ᵥ b =
      Sum.elim vw.1 vw.2 := by
    ext s; cases s <;> rfl
  rw [helim, ← fdmBackwardEulerMatrix_def, fdmBackwardEulerMatrix_mulVec_elim] at hsol
  exact ⟨funext fun ij ↦ congrFun hsol (Sum.inl ij),
    funext fun ij ↦ congrFun hsol (Sum.inr ij)⟩

/-- Algorithm 2 homogeneous backward-Euler recurrence $[v_{N,h}^j, w_{N,h}^j]$ starting from
$[v_0, w_0]$. -/
noncomputable def fdmAlg2HomState (a : ℝ) (n : ℕ) (rho dt : ℝ)
    (v₀ w₀ : Fin n × Fin n → ℝ) : ℕ → (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ)
  | 0 => (v₀, w₀)
  | j + 1 =>
    let prev := fdmAlg2HomState a n rho dt v₀ w₀ j
    fdmBackwardEulerStep a n rho dt prev.1 prev.2 0

/-- Initial value of `fdmAlg2HomState` at step $0$. -/
@[simp, grind =]
theorem fdmAlg2HomState_zero (a : ℝ) (n : ℕ) (rho dt : ℝ) (v₀ w₀ : Fin n × Fin n → ℝ) :
    fdmAlg2HomState a n rho dt v₀ w₀ 0 = (v₀, w₀) := rfl

/-- Step recurrence for `fdmAlg2HomState`. -/
@[simp]
theorem fdmAlg2HomState_succ (a : ℝ) (n : ℕ) (rho dt : ℝ) (v₀ w₀ : Fin n × Fin n → ℝ)
    (k : ℕ) :
    fdmAlg2HomState a n rho dt v₀ w₀ (k + 1) =
      fdmBackwardEulerStep a n rho dt (fdmAlg2HomState a n rho dt v₀ w₀ k).1
        (fdmAlg2HomState a n rho dt v₀ w₀ k).2 0 := rfl

/-- First backward-Euler equation for `fdmAlg2HomState` at step $k \to k + 1$. -/
theorem fdmAlg2HomState_succ_fst {a : ℝ} (ha : 0 < a) (n : ℕ) {rho dt : ℝ}
    (hrho : 0 < rho) (hdt : 0 < dt) (v₀ w₀ : Fin n × Fin n → ℝ) (k : ℕ) :
    (fdmAlg2HomState a n rho dt v₀ w₀ (k + 1)).1 -
        dt • (fdmLaplacian a n *ᵥ (fdmAlg2HomState a n rho dt v₀ w₀ (k + 1)).2) =
      (fdmAlg2HomState a n rho dt v₀ w₀ k).1 := by
  rw [fdmAlg2HomState_succ]
  exact (fdmBackwardEulerStep_spec ha n hrho hdt
    (fdmAlg2HomState a n rho dt v₀ w₀ k).1 (fdmAlg2HomState a n rho dt v₀ w₀ k).2 0).1

/-- Second backward-Euler equation for `fdmAlg2HomState` at step $k \to k + 1$. -/
theorem fdmAlg2HomState_succ_snd {a : ℝ} (ha : 0 < a) (n : ℕ) {rho dt : ℝ}
    (hrho : 0 < rho) (hdt : 0 < dt) (v₀ w₀ : Fin n × Fin n → ℝ) (k : ℕ) :
    (fdmAlg2HomState a n rho dt v₀ w₀ (k + 1)).2 +
        dt • (fdmLaplacian a n *ᵥ
          ((fdmAlg2HomState a n rho dt v₀ w₀ (k + 1)).1 +
            rho • (fdmAlg2HomState a n rho dt v₀ w₀ (k + 1)).2)) =
      (fdmAlg2HomState a n rho dt v₀ w₀ k).2 := by
  rw [fdmAlg2HomState_succ]
  simpa only [smul_zero, zero_add] using
    (fdmBackwardEulerStep_spec ha n hrho hdt
      (fdmAlg2HomState a n rho dt v₀ w₀ k).1 (fdmAlg2HomState a n rho dt v₀ w₀ k).2 0).2

/-- Algorithm 2 first steering term $\boldsymbol{\mu}_{0,N}^{j+1} =
-(\rho v_{N,h}^{j+1} + w_{N,h}^{j+1})\, f_T(t_{j+1})$ with $t_{j+1} = (j + 1)\,\Delta t$. -/
noncomputable def fdmAlg2Mu0 (a : ℝ) (n : ℕ) (rho dt T : ℝ)
    (v₀ w₀ : Fin n × Fin n → ℝ) (j : ℕ) : Fin n × Fin n → ℝ :=
  let hom := fdmAlg2HomState a n rho dt v₀ w₀ (j + 1)
  let tNext := ((j : ℝ) + 1) * dt
  (-(triggianiWeight 1 T tNext)) • (rho • hom.1 + hom.2)

/-- Definitional unfolding of `fdmAlg2Mu0`. -/
theorem fdmAlg2Mu0_def (a : ℝ) (n : ℕ) (rho dt T : ℝ) (v₀ w₀ : Fin n × Fin n → ℝ)
    (j : ℕ) :
    fdmAlg2Mu0 a n rho dt T v₀ w₀ j =
      (-(triggianiWeight 1 T (((j : ℝ) + 1) * dt))) •
        (rho • (fdmAlg2HomState a n rho dt v₀ w₀ (j + 1)).1 +
          (fdmAlg2HomState a n rho dt v₀ w₀ (j + 1)).2) := rfl

/-- Explicit polynomial evaluation of `fdmAlg2Mu0` for $T > 0$. -/
theorem fdmAlg2Mu0_eq (a : ℝ) (n : ℕ) (rho dt : ℝ) {T : ℝ} (hT : 0 < T)
    (v₀ w₀ : Fin n × Fin n → ℝ) (j : ℕ) :
    let tNext := ((j : ℝ) + 1) * dt
    fdmAlg2Mu0 a n rho dt T v₀ w₀ j =
      (-(6 * tNext * (T - tNext) / T ^ 3)) •
        (rho • (fdmAlg2HomState a n rho dt v₀ w₀ (j + 1)).1 +
          (fdmAlg2HomState a n rho dt v₀ w₀ (j + 1)).2) := by
  rw [fdmAlg2Mu0_def, triggianiWeight_one_eq hT]

/-- Algorithm 2 difference-quotient forcing vector
$\mathbf{G}_N^{j+1} = \frac{v_{N,h}^{j+2} - v_{N,h}^{j+1}}{\Delta t} f_T(t_{j+1}) +
v_{N,h}^{j+1} f_T'(t_{j+1})$. -/
noncomputable def fdmAlg2G (a : ℝ) (n : ℕ) (rho dt T : ℝ)
    (v₀ w₀ : Fin n × Fin n → ℝ) (j : ℕ) : Fin n × Fin n → ℝ :=
  let hom1 := fdmAlg2HomState a n rho dt v₀ w₀ (j + 1)
  let hom2 := fdmAlg2HomState a n rho dt v₀ w₀ (j + 2)
  let tNext := ((j : ℝ) + 1) * dt
  triggianiWeight 1 T tNext • (dt⁻¹ • (hom2.1 - hom1.1)) +
    deriv (triggianiWeight 1 T) tNext • hom1.1

/-- Definitional unfolding of `fdmAlg2G`. -/
theorem fdmAlg2G_def (a : ℝ) (n : ℕ) (rho dt T : ℝ) (v₀ w₀ : Fin n × Fin n → ℝ)
    (j : ℕ) :
    fdmAlg2G a n rho dt T v₀ w₀ j =
      triggianiWeight 1 T (((j : ℝ) + 1) * dt) •
          (dt⁻¹ •
            ((fdmAlg2HomState a n rho dt v₀ w₀ (j + 2)).1 -
              (fdmAlg2HomState a n rho dt v₀ w₀ (j + 1)).1)) +
        deriv (triggianiWeight 1 T) (((j : ℝ) + 1) * dt) •
          (fdmAlg2HomState a n rho dt v₀ w₀ (j + 1)).1 := rfl

/-- Explicit polynomial evaluation of `fdmAlg2G` for $T > 0$. -/
theorem fdmAlg2G_eq (a : ℝ) (n : ℕ) (rho dt : ℝ) {T : ℝ} (hT : 0 < T)
    (v₀ w₀ : Fin n × Fin n → ℝ) (j : ℕ) :
    let tNext := ((j : ℝ) + 1) * dt
    fdmAlg2G a n rho dt T v₀ w₀ j =
      (6 * tNext * (T - tNext) / T ^ 3) •
          (dt⁻¹ •
            ((fdmAlg2HomState a n rho dt v₀ w₀ (j + 2)).1 -
              (fdmAlg2HomState a n rho dt v₀ w₀ (j + 1)).1)) +
        (6 * (T - 2 * tNext) / T ^ 3) •
          (fdmAlg2HomState a n rho dt v₀ w₀ (j + 1)).1 := by
  rw [fdmAlg2G_def, triggianiWeight_one_eq hT, deriv_triggianiWeight_one_eq hT]

/-- Algorithm 2 elliptic solve $(\boldsymbol{\mu}_{1,N}^{j+1})' = -D_N^{-1} \mathbf{G}_N^{j+1}$.
-/
noncomputable def fdmAlg2Mu1Deriv (a : ℝ) (n : ℕ) (rho dt T : ℝ)
    (v₀ w₀ : Fin n × Fin n → ℝ) (j : ℕ) : Fin n × Fin n → ℝ :=
  (fdmLaplacian a n)⁻¹ *ᵥ (-(fdmAlg2G a n rho dt T v₀ w₀ j))

/-- Definitional unfolding of `fdmAlg2Mu1Deriv`. -/
theorem fdmAlg2Mu1Deriv_def (a : ℝ) (n : ℕ) (rho dt T : ℝ) (v₀ w₀ : Fin n × Fin n → ℝ)
    (j : ℕ) :
    fdmAlg2Mu1Deriv a n rho dt T v₀ w₀ j =
      (fdmLaplacian a n)⁻¹ *ᵥ (-(fdmAlg2G a n rho dt T v₀ w₀ j)) := rfl

/-- Exact elliptic identity $D_N (\boldsymbol{\mu}_{1,N}^{j+1})' = -\mathbf{G}_N^{j+1}$ for all
`a > 0`. -/
theorem fdmLaplacian_mulVec_fdmAlg2Mu1Deriv {a : ℝ} (ha : 0 < a) (n : ℕ) (rho dt T : ℝ)
    (v₀ w₀ : Fin n × Fin n → ℝ) (j : ℕ) :
    fdmLaplacian a n *ᵥ fdmAlg2Mu1Deriv a n rho dt T v₀ w₀ j =
      -(fdmAlg2G a n rho dt T v₀ w₀ j) := by
  rw [fdmAlg2Mu1Deriv_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp (isUnit_fdmLaplacian ha n)),
    Matrix.one_mulVec]

/-- Algorithm 2 discrete null-steering control update
$\mathbf{u}_N^{j+1} = \boldsymbol{\mu}_{0,N}^{j+1} + (\boldsymbol{\mu}_{1,N}^{j+1})'$. -/
noncomputable def fdmAlg2Control (a : ℝ) (n : ℕ) (rho dt T : ℝ)
    (v₀ w₀ : Fin n × Fin n → ℝ) (j : ℕ) : Fin n × Fin n → ℝ :=
  fdmAlg2Mu0 a n rho dt T v₀ w₀ j + fdmAlg2Mu1Deriv a n rho dt T v₀ w₀ j

/-- Definitional unfolding of `fdmAlg2Control`. -/
theorem fdmAlg2Control_def (a : ℝ) (n : ℕ) (rho dt T : ℝ) (v₀ w₀ : Fin n × Fin n → ℝ)
    (j : ℕ) :
    fdmAlg2Control a n rho dt T v₀ w₀ j =
      fdmAlg2Mu0 a n rho dt T v₀ w₀ j + fdmAlg2Mu1Deriv a n rho dt T v₀ w₀ j := rfl

/-- Algorithm 2 controlled backward-Euler recurrence $[v_N^j, w_N^j]$ driven by
`fdmAlg2Control`. -/
noncomputable def fdmAlg2State (a : ℝ) (n : ℕ) (rho dt T : ℝ)
    (v₀ w₀ : Fin n × Fin n → ℝ) : ℕ → (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ)
  | 0 => (v₀, w₀)
  | j + 1 =>
    let prev := fdmAlg2State a n rho dt T v₀ w₀ j
    fdmBackwardEulerStep a n rho dt prev.1 prev.2 (fdmAlg2Control a n rho dt T v₀ w₀ j)

/-- Initial value of `fdmAlg2State` at step $0$. -/
@[simp, grind =]
theorem fdmAlg2State_zero (a : ℝ) (n : ℕ) (rho dt T : ℝ) (v₀ w₀ : Fin n × Fin n → ℝ) :
    fdmAlg2State a n rho dt T v₀ w₀ 0 = (v₀, w₀) := rfl

/-- Step recurrence for `fdmAlg2State`. -/
@[simp]
theorem fdmAlg2State_succ (a : ℝ) (n : ℕ) (rho dt T : ℝ) (v₀ w₀ : Fin n × Fin n → ℝ)
    (j : ℕ) :
    fdmAlg2State a n rho dt T v₀ w₀ (j + 1) =
      fdmBackwardEulerStep a n rho dt (fdmAlg2State a n rho dt T v₀ w₀ j).1
        (fdmAlg2State a n rho dt T v₀ w₀ j).2 (fdmAlg2Control a n rho dt T v₀ w₀ j) := rfl

/-- First backward-Euler equation for `fdmAlg2State` at step $j \to j + 1$. -/
theorem fdmAlg2State_succ_fst {a : ℝ} (ha : 0 < a) (n : ℕ) {rho dt : ℝ}
    (hrho : 0 < rho) (hdt : 0 < dt) (T : ℝ) (v₀ w₀ : Fin n × Fin n → ℝ) (j : ℕ) :
    (fdmAlg2State a n rho dt T v₀ w₀ (j + 1)).1 -
        dt • (fdmLaplacian a n *ᵥ (fdmAlg2State a n rho dt T v₀ w₀ (j + 1)).2) =
      (fdmAlg2State a n rho dt T v₀ w₀ j).1 := by
  rw [fdmAlg2State_succ]
  exact (fdmBackwardEulerStep_spec ha n hrho hdt
    (fdmAlg2State a n rho dt T v₀ w₀ j).1 (fdmAlg2State a n rho dt T v₀ w₀ j).2
    (fdmAlg2Control a n rho dt T v₀ w₀ j)).1

/-- Second backward-Euler equation for `fdmAlg2State` at step $j \to j + 1$. -/
theorem fdmAlg2State_succ_snd {a : ℝ} (ha : 0 < a) (n : ℕ) {rho dt : ℝ}
    (hrho : 0 < rho) (hdt : 0 < dt) (T : ℝ) (v₀ w₀ : Fin n × Fin n → ℝ) (j : ℕ) :
    (fdmAlg2State a n rho dt T v₀ w₀ (j + 1)).2 +
        dt • (fdmLaplacian a n *ᵥ
          ((fdmAlg2State a n rho dt T v₀ w₀ (j + 1)).1 +
            rho • (fdmAlg2State a n rho dt T v₀ w₀ (j + 1)).2)) =
      dt • fdmAlg2Control a n rho dt T v₀ w₀ j +
        (fdmAlg2State a n rho dt T v₀ w₀ j).2 := by
  rw [fdmAlg2State_succ]
  exact (fdmBackwardEulerStep_spec ha n hrho hdt
    (fdmAlg2State a n rho dt T v₀ w₀ j).1 (fdmAlg2State a n rho dt T v₀ w₀ j).2
    (fdmAlg2Control a n rho dt T v₀ w₀ j)).2

/-- Complete satisfaction of every equation in Algorithm 2 (`fdmAlg2HomState`, `fdmAlg2Mu0`,
`fdmAlg2G`, `fdmAlg2Mu1Deriv`, and `fdmAlg2State`) for every `a > 0`, `rho > 0`, `dt > 0`,
`T > 0`, and `j : ℕ`. -/
theorem fdm_alg2_equations {a : ℝ} (ha : 0 < a) (n : ℕ) {rho dt T : ℝ}
    (hrho : 0 < rho) (hdt : 0 < dt) (hT : 0 < T) (v₀ w₀ : Fin n × Fin n → ℝ) (j : ℕ) :
    let tNext := ((j : ℝ) + 1) * dt
    (fdmAlg2HomState a n rho dt v₀ w₀ (j + 2)).1 -
        dt • (fdmLaplacian a n *ᵥ (fdmAlg2HomState a n rho dt v₀ w₀ (j + 2)).2) =
      (fdmAlg2HomState a n rho dt v₀ w₀ (j + 1)).1 ∧
    (fdmAlg2HomState a n rho dt v₀ w₀ (j + 2)).2 +
        dt • (fdmLaplacian a n *ᵥ
          ((fdmAlg2HomState a n rho dt v₀ w₀ (j + 2)).1 +
            rho • (fdmAlg2HomState a n rho dt v₀ w₀ (j + 2)).2)) =
      (fdmAlg2HomState a n rho dt v₀ w₀ (j + 1)).2 ∧
    fdmAlg2Mu0 a n rho dt T v₀ w₀ j =
      (-(6 * tNext * (T - tNext) / T ^ 3)) •
        (rho • (fdmAlg2HomState a n rho dt v₀ w₀ (j + 1)).1 +
          (fdmAlg2HomState a n rho dt v₀ w₀ (j + 1)).2) ∧
    fdmAlg2G a n rho dt T v₀ w₀ j =
      (6 * tNext * (T - tNext) / T ^ 3) •
          (dt⁻¹ •
            ((fdmAlg2HomState a n rho dt v₀ w₀ (j + 2)).1 -
              (fdmAlg2HomState a n rho dt v₀ w₀ (j + 1)).1)) +
        (6 * (T - 2 * tNext) / T ^ 3) •
          (fdmAlg2HomState a n rho dt v₀ w₀ (j + 1)).1 ∧
    fdmLaplacian a n *ᵥ fdmAlg2Mu1Deriv a n rho dt T v₀ w₀ j =
      -(fdmAlg2G a n rho dt T v₀ w₀ j) ∧
    (fdmAlg2State a n rho dt T v₀ w₀ (j + 1)).1 -
        dt • (fdmLaplacian a n *ᵥ (fdmAlg2State a n rho dt T v₀ w₀ (j + 1)).2) =
      (fdmAlg2State a n rho dt T v₀ w₀ j).1 ∧
    (fdmAlg2State a n rho dt T v₀ w₀ (j + 1)).2 +
        dt • (fdmLaplacian a n *ᵥ
          ((fdmAlg2State a n rho dt T v₀ w₀ (j + 1)).1 +
            rho • (fdmAlg2State a n rho dt T v₀ w₀ (j + 1)).2)) =
      dt • fdmAlg2Control a n rho dt T v₀ w₀ j +
        (fdmAlg2State a n rho dt T v₀ w₀ j).2 :=
  ⟨fdmAlg2HomState_succ_fst ha n hrho hdt v₀ w₀ (j + 1),
   fdmAlg2HomState_succ_snd ha n hrho hdt v₀ w₀ (j + 1),
   fdmAlg2Mu0_eq a n rho dt hT v₀ w₀ j,
   fdmAlg2G_eq a n rho dt hT v₀ w₀ j,
   fdmLaplacian_mulVec_fdmAlg2Mu1Deriv ha n rho dt T v₀ w₀ j,
   fdmAlg2State_succ_fst ha n hrho hdt T v₀ w₀ j,
   fdmAlg2State_succ_snd ha n hrho hdt T v₀ w₀ j⟩

end FullyDiscreteAlgorithm2

/-! ### 2. Concrete Intended-Domain Non-Vacuity Witness -/

section ConcreteWitness

/-- Concrete intended-domain non-vacuity check on `a = π`, `n = 2`, `rho = 5/2`, `T = 1/2`, with
the test initial state `v₀ = 0`, `w₀(x, y) = (3/2) sin(2x) sin(2y)`: confirms nontrivial
initial energy, full Kalman rank `8`, uniform inverse bound, exact null steering at `T = 1/2`,
uniform `L²` bound, and Algorithm 2 discrete equations at `dt = 1/4`. -/
theorem fdm_pi_fin2_witness :
    let a : ℝ := Real.pi
    let n : ℕ := 2
    let rho : ℝ := 5 / 2
    let T : ℝ := 1 / 2
    let dt : ℝ := 1 / 4
    let v₀ : Fin n × Fin n → ℝ := 0
    let w₀ : Fin n × Fin n → ℝ := fun ij ↦
      (3 / 2 : ℝ) * Real.sin (2 * fdmGridCoord a n ij.1) * Real.sin (2 * fdmGridCoord a n ij.2)
    0 < ‖WithLp.toLp 2 (Sum.elim v₀ w₀)‖ ∧
    (fdmKalman a n rho).rank = 8 ∧
    ‖fdmKalmanInv a n rho‖ ≤ Real.sqrt (rho ^ 2 + 1 + (a ^ 2 / 8) ^ 2) ∧
    fdmSolution a n rho v₀ w₀ (fdmSteeringControl a n rho v₀ w₀ T) T = 0 ∧
    (∃ C : ℝ, 0 < C ∧
      Real.sqrt (∫ t in (0 : ℝ)..T,
          ‖WithLp.toLp 2 (fdmSteeringControl a n rho v₀ w₀ T t)‖ ^ 2) ≤
        C * T ^ (-(3 / 2 : ℝ)) * ‖WithLp.toLp 2 (Sum.elim v₀ w₀)‖) ∧
    ((fdmAlg2State a n rho dt T v₀ w₀ 1).1 -
        dt • (fdmLaplacian a n *ᵥ (fdmAlg2State a n rho dt T v₀ w₀ 1).2) = v₀ ∧
      (fdmAlg2State a n rho dt T v₀ w₀ 1).2 +
        dt • (fdmLaplacian a n *ᵥ
          ((fdmAlg2State a n rho dt T v₀ w₀ 1).1 +
            rho • (fdmAlg2State a n rho dt T v₀ w₀ 1).2)) =
        dt • fdmAlg2Control a n rho dt T v₀ w₀ 0 + w₀) := by
  intro a n rho T dt v₀ w₀
  have ha : 0 < a := Real.pi_pos
  have hrho : 0 < rho := by norm_num
  have hT : 0 < T := by norm_num
  have hdt : 0 < dt := by norm_num
  have hw0_pos : w₀ (0, 0) ≠ 0 := by
    have hcoord : 2 * fdmGridCoord a n 0 = 2 * Real.pi / 3 := by
      rw [fdmGridCoord_def, fdmStep_def]
      simp only [Fin.val_zero, Nat.cast_zero, zero_add, one_mul, n, a]
      norm_num; ring
    have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_three]
    have hval : w₀ (0, 0) = (3 / 2 : ℝ) * (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) := by
      dsimp only [w₀]; rw [hcoord, hsin]
    rw [hval]
    positivity
  have hnorm_pos : 0 < ‖WithLp.toLp 2 (Sum.elim v₀ w₀)‖ := by
    rw [norm_pos_iff]
    intro hzero
    apply hw0_pos
    have hpt := congrArg (fun x : EuclideanSpace ℝ ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ↦
      x (Sum.inr (0, 0))) hzero
    simpa using hpt
  obtain ⟨C, hC, hbd⟩ := fdm_null_controllability_uniform_bound ha hrho hT
  obtain ⟨_, hbd_eval⟩ := hbd n ⟨hT, le_rfl⟩ v₀ w₀
  refine ⟨hnorm_pos, ?_, fdm_satisfies_A2 ha n rho,
    fdmSolution_fdmSteeringControl_eq_zero ha n rho v₀ w₀ hT, ⟨C, hC, hbd_eval⟩,
    fdmAlg2State_succ_fst ha n hrho hdt T v₀ w₀ 0,
    fdmAlg2State_succ_snd ha n hrho hdt T v₀ w₀ 0⟩
  simpa [n] using fdm_satisfies_A1 ha n rho

end ConcreteWitness

end Papers.arxiv_2209_08486
