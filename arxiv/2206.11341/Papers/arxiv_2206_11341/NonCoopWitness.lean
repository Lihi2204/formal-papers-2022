module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armand Jordana, Bilal Hammoud, Justin
   Carpentier, Ludovic Righetti, "Stagewise Newton Method for Dynamic Game Control with
   Imperfect State Observation", arXiv:2206.11341 (v1), https://arxiv.org/abs/2206.11341v1, DOI:
   https://doi.org/10.1109/LCSYS.2022.3184657. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11341.CertaintyEquivalence
public import Papers.arxiv_2206_11341.LQExactness
public import Papers.arxiv_2206_11341.MeritFunction

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 2D Non-Cooperative LQ Dynamic Game Witness (`T = 2, t = 1, μ = 1/4`)

Provides a concrete, non-degenerate finite-horizon dynamic game witness (`lq2D_*`) with `T = 2`,
`t = 1`, `nx = 2`, `ny = 1`, `nu = 1`, and positive risk sensitivity `μ = 1 / 4` instantiating the
non-cooperative theory of Armand Jordana, Bilal Hammoud, Justin Carpentier, and Ludovic Righetti,
*Stagewise Newton Method for Dynamic Game Control with Imperfect State Observation*
(`arXiv:2206.11341v1`):

- Verifies `AffineQuadraticGame` (`lq2D_affineQuadratic`) and global `StagewiseNonsingular`
  (`lq2D_stagewiseNonsingular`), evaluating all five passes of Algorithm 1
  (`stagewiseNewtonStep ... lq2D_z0 = lq2D_zStar`).
- Proves `lq2D_z0_not_stationary`, one-step exact stationarity (`lq2D_one_step_stationary`), strict
  merit decrease (`lq2D_merit_strict_descent`), the certainty-equivalence limit as `μ → 0`
  (`lq2D_certainty_equivalence`), and the saddle-point local Nash equilibrium property
  (`lq2D_isLocalNashEquilibrium`, via an explicit positive-definite `LDLᵀ` factorization).

## Main declarations

- `Papers.arxiv_2206_11341.lq2D_affineQuadratic`,
  `Papers.arxiv_2206_11341.lq2D_stagewiseNonsingular`,
  `Papers.arxiv_2206_11341.lq2D_stagewiseNewtonStep_eq`,
  `Papers.arxiv_2206_11341.lq2D_z0_not_stationary`,
  `Papers.arxiv_2206_11341.lq2D_one_step_stationary`,
  `Papers.arxiv_2206_11341.lq2D_merit_strict_descent`,
  `Papers.arxiv_2206_11341.lq2D_certainty_equivalence`,
  `Papers.arxiv_2206_11341.lq2D_isLocalNashEquilibrium`.
-/

public section

open Filter Finset Matrix Set
open scoped Gradient InnerProductSpace Matrix RealInnerProductSpace Topology ContDiff

namespace Papers.arxiv_2206_11341

section CommonHelpers

private lemma mat1_isUnit (c : ℝ) (hc : c ≠ 0) :
    IsUnit (!![c] : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]
  exact isUnit_iff_ne_zero.mpr hc

private lemma mat1_inv_eq (c d : ℝ) (h : c * d = 1) :
    (!![c] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![d] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, h]

private lemma mat2_isUnit (A : Matrix (Fin 2) (Fin 2) ℝ)
    (h : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
  exact isUnit_iff_ne_zero.mpr h

private lemma mat2_inv_eq (A B : Matrix (Fin 2) (Fin 2) ℝ) (h : A * B = 1) : A⁻¹ = B :=
  Matrix.inv_eq_right_inv h

private lemma mat2_isSymm (A : Matrix (Fin 2) (Fin 2) ℝ) (h : A 0 1 = A 1 0) : A.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [h]

private lemma mat1_isSymm (A : Matrix (Fin 1) (Fin 1) ℝ) : A.IsSymm := by
  ext i j; fin_cases i; fin_cases j; rfl

private noncomputable def linCLM {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℝ) :
    (Fin p → ℝ) →L[ℝ] (Fin q → ℝ) :=
  LinearMap.toContinuousLinearMap M.mulVecLin

@[simp]
private lemma linCLM_apply {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℝ) (x : Fin p → ℝ) :
    linCLM M x = M *ᵥ x := rfl

private lemma contDiff_affine_mulVec_pair {p q r : ℕ} (A : Matrix (Fin r) (Fin p) ℝ)
    (B : Matrix (Fin r) (Fin q) ℝ) :
    ContDiff ℝ 2 (fun w : (Fin p → ℝ) × (Fin q → ℝ) ↦ A *ᵥ w.1 + B *ᵥ w.2) := by
  have h1 : ContDiff ℝ 2 (fun w : (Fin p → ℝ) × (Fin q → ℝ) ↦ A *ᵥ w.1) :=
    ((linCLM A).comp (ContinuousLinearMap.fst ℝ (Fin p → ℝ) (Fin q → ℝ))).contDiff.of_le le_top
  have h2 : ContDiff ℝ 2 (fun w : (Fin p → ℝ) × (Fin q → ℝ) ↦ B *ᵥ w.2) :=
    ((linCLM B).comp (ContinuousLinearMap.snd ℝ (Fin p → ℝ) (Fin q → ℝ))).contDiff.of_le le_top
  exact h1.add h2

private lemma hasFDerivAt_mulVec_const {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℝ)
    (b : Fin q → ℝ) (x : Fin p → ℝ) :
    HasFDerivAt (fun y : Fin p → ℝ ↦ M *ᵥ y + b) (linCLM M) x :=
  (linCLM M).hasFDerivAt.add_const b

private lemma vecJac_mulVec_const {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℝ)
    (b : Fin q → ℝ) (x : Fin p → ℝ) :
    vecJac (fun y : Fin p → ℝ ↦ M *ᵥ y + b) x = M := by
  ext i j
  rw [vecJac_def, stdMatrix_def, Matrix.of_apply, (hasFDerivAt_mulVec_const M b x).fderiv]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma sndFDeriv_mulVec_const_eq_zero {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℝ)
    (b : Fin q → ℝ) (x v w : Fin p → ℝ) :
    fderiv ℝ (fun y₁ ↦ fderiv ℝ (fun y₂ : Fin p → ℝ ↦ M *ᵥ y₂ + b) y₁ w) x v = 0 := by
  have h1 : (fun y₁ : Fin p → ℝ ↦ fderiv ℝ (fun y₂ : Fin p → ℝ ↦ M *ᵥ y₂ + b) y₁ w) =
      fun _ ↦ M *ᵥ w := by
    ext y₁; rw [(hasFDerivAt_mulVec_const M b y₁).fderiv]; rfl
  rw [h1, fderiv_const_apply]; simp

private noncomputable def dotCLM {n : ℕ} (v : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ v ⬝ᵥ w
      map_add' := fun w₁ w₂ ↦ dotProduct_add v w₁ w₂
      map_smul' := fun c w ↦ by simp [dotProduct_smul] }

@[simp]
private lemma dotCLM_apply {n : ℕ} (v w : Fin n → ℝ) : dotCLM v w = v ⬝ᵥ w := rfl

private lemma hasFDerivAt_halfQuad {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm)
    (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (M *ᵥ y))) (dotCLM (M *ᵥ x)) x := by
  have hcoord : ∀ i : Fin n, HasFDerivAt (fun y : Fin n → ℝ ↦ y i)
      (dotCLM (Pi.single i 1)) x := fun i ↦ by
    have heq : (fun y : Fin n → ℝ ↦ y i) = fun y ↦ dotCLM (Pi.single i 1) y := by
      ext y; simp [dotProduct, Pi.single_apply]
    rw [heq]; exact (dotCLM (Pi.single i 1)).hasFDerivAt
  have hrow : ∀ i : Fin n, HasFDerivAt (fun y : Fin n → ℝ ↦ (M *ᵥ y) i)
      (dotCLM (M.row i)) x := fun i ↦ (dotCLM (M.row i)).hasFDerivAt
  have hsum : HasFDerivAt (fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i * (M *ᵥ y) i)
      (∑ i : Fin n, (x i • dotCLM (M.row i) + (M *ᵥ x) i • dotCLM (Pi.single i 1))) x :=
    HasFDerivAt.fun_sum fun i _ ↦ (hcoord i).mul (hrow i)
  have hscaled := hsum.const_mul (1 / 2 : ℝ)
  have hfun : (fun y : Fin n → ℝ ↦ (1 / 2 : ℝ) * ∑ i : Fin n, y i * (M *ᵥ y) i) =
      fun y : Fin n → ℝ ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (M *ᵥ y)) := rfl
  rw [hfun] at hscaled
  refine hscaled.congr_fderiv ?_
  ext v
  simp only [smul_apply, sum_apply, add_apply, dotCLM_apply, smul_eq_mul, dotProduct, mulVec,
    Matrix.row_apply, Pi.single_apply, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_add_distrib]
  have hsym : ∑ i : Fin n, x i * ∑ j : Fin n, M i j * v j =
      ∑ i : Fin n, (∑ j : Fin n, M i j * x j) * v i := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hM.apply j i]; ring
  rw [hsym]; ring

private lemma vecGrad_halfQuad {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm)
    (x : Fin n → ℝ) :
    vecGrad (fun y : Fin n → ℝ ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (M *ᵥ y))) x = M *ᵥ x := by
  ext i; rw [vecGrad_def, (hasFDerivAt_halfQuad M hM x).fderiv]
  simp [dotProduct, Pi.single_apply]

private lemma selfHess_halfQuad {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm)
    (x : Fin n → ℝ) :
    selfHess (fun y : Fin n → ℝ ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (M *ᵥ y))) x = M := by
  ext a b; rw [selfHess_def, Matrix.of_apply]
  have h1 : (fun y : Fin n → ℝ ↦
      fderiv ℝ (fun z : Fin n → ℝ ↦ (1 / 2 : ℝ) * (z ⬝ᵥ (M *ᵥ z))) y (Pi.single b 1)) =
      fun y ↦ dotCLM (M.row b) y := by
    ext y; rw [(hasFDerivAt_halfQuad M hM y).fderiv]; simp [dotProduct, mulVec, Pi.single_apply]
  rw [h1, (dotCLM (M.row b)).hasFDerivAt.fderiv]
  simp only [dotCLM_apply, dotProduct, Matrix.row_apply, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact (hM.apply b a).symm

private lemma crossHess_separable_zero {p q : ℕ}
    (g₁ : (Fin p → ℝ) → ℝ) (g₂ : (Fin q → ℝ) → ℝ) (x : Fin p → ℝ) (u : Fin q → ℝ) :
    crossHess (fun y z ↦ g₁ y + g₂ z) x u = 0 := by
  ext a b; rw [crossHess_def, Matrix.of_apply]
  have h1 : (fun y : Fin p → ℝ ↦ fderiv ℝ (fun z : Fin q → ℝ ↦ g₁ y + g₂ z) u (Pi.single b 1)) =
      fun _ ↦ fderiv ℝ g₂ u (Pi.single b 1) :=
    funext fun y ↦ by rw [fderiv_const_add (g₁ y)]
  rw [h1, fderiv_const_apply]; simp

private lemma contDiff_halfQuad {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ 2 (fun x : Fin n → ℝ ↦ (1 / 2 : ℝ) * (x ⬝ᵥ (M *ᵥ x))) := by
  have hform : (fun x : Fin n → ℝ ↦ (1 / 2 : ℝ) * (x ⬝ᵥ (M *ᵥ x))) =
      fun x ↦ (1 / 2 : ℝ) * ∑ i : Fin n, x i * ∑ j : Fin n, M i j * x j := rfl
  rw [hform]
  refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ?_)
  exact (contDiff_pi.mp contDiff_id i).mul
    (ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_pi.mp contDiff_id j))

end CommonHelpers

section NonCoop2DWitness

/-- Risk-sensitivity parameter `μ = 1 / 4 > 0` for the 2D LQ witness. -/
noncomputable def lq2D_mu : ℝ := 1 / 4

/-- State transition matrix `A = [[1, 1], [0, 1]]` for the 2D LQ witness. -/
def lq2D_A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]

/-- Control input matrix `B = [[0], [1]]` for the 2D LQ witness. -/
def lq2D_B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

/-- Position measurement matrix `H = [[1, 0]]` for the 2D LQ witness. -/
def lq2D_H : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]

/-- Prior covariance `P = [[2, 1], [1, 1]]` (`P⁻¹ = [[1, -1], [-1, 2]]`). -/
def lq2D_P : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 1]

/-- Process noise covariance `Q_k = [[2, 1], [1, 1]]` for the 2D LQ witness. -/
def lq2D_Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![2, 1; 1, 1]

/-- Measurement noise covariance `R_k = [[1]]` for the 2D LQ witness. -/
def lq2D_R : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ !![1]

/-- State cost Hessian `L_x = (1 / 4) I_2` for the 2D LQ witness. -/
noncomputable def lq2D_Lx : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 4, 0; 0, 1 / 4]

/-- Control cost Hessian `L_u = [[9]]` for the 2D LQ witness. -/
def lq2D_Lu : Matrix (Fin 1) (Fin 1) ℝ := !![9]

/-- Linear dynamics `f_k(x, u) = A x + B u` for the 2D LQ witness. -/
def lq2D_f : ℕ → (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) :=
  fun _ x u ↦ lq2D_A *ᵥ x + lq2D_B *ᵥ u

/-- Linear observation map `h_k(x) = H x` for the 2D LQ witness. -/
def lq2D_h : ℕ → (Fin 2 → ℝ) → (Fin 1 → ℝ) :=
  fun _ x ↦ lq2D_H *ᵥ x

/-- Quadratic stage cost `ℓ_k(x, u) = (1 / 2) x^T L_x x + (1 / 2) u^T L_u u`. -/
noncomputable def lq2D_ℓ : ℕ → (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ :=
  fun _ x u ↦ (1 / 2 : ℝ) * (x ⬝ᵥ (lq2D_Lx *ᵥ x)) + (1 / 2 : ℝ) * (u ⬝ᵥ (lq2D_Lu *ᵥ u))

/-- Quadratic terminal cost `ℓ_T(x) = (1 / 2) x^T L_x x`. -/
noncomputable def lq2D_ℓT : (Fin 2 → ℝ) → ℝ :=
  fun x ↦ (1 / 2 : ℝ) * (x ⬝ᵥ (lq2D_Lx *ᵥ x))

/-- Initial prior mean `\hat{x}_0 = (77678, 55519)^T`. -/
def lq2D_xHat0 : Fin 2 → ℝ := ![77678, 55519]

/-- Measurement vector `y_1 = (-1082801 / 16)`. -/
noncomputable def lq2D_yMeas : ℕ → (Fin 1 → ℝ) := fun _ ↦ ![-1082801 / 16]

/-- Past control sequence `u_{past} = 0`. -/
def lq2D_uPast : ℕ → (Fin 1 → ℝ) := fun _ ↦ ![0]

/-- Zero nominal trajectory `z_0 = 0 ∈ TrajectoryVec 2 1 2 1`. -/
noncomputable def lq2D_z0 : TrajectoryVec 2 1 2 1 := packTraj 0 0

/-- Expected Algorithm 1 control step `pu_1 = (1148)`. -/
def lq2D_pu : Fin 1 → (Fin 1 → ℝ) := ![![1148]]

/-- Flattened Algorithm 1 step vector from `z_0`, which is also the exact stationary saddle
point `z_* = z_0 + step`. -/
noncomputable def lq2D_zStar : TrajectoryVec 2 1 2 1 :=
  packTraj ![![0, 0], ![-55519, -33360], ![-104528, -41328]] lq2D_pu

private lemma lq2D_Lx_symm : lq2D_Lx.IsSymm := mat2_isSymm _ (by norm_num [lq2D_Lx])
private lemma lq2D_Lu_symm : lq2D_Lu.IsSymm := mat1_isSymm _
private lemma lq2D_P_symm : lq2D_P.IsSymm := mat2_isSymm _ (by norm_num [lq2D_P])
private lemma lq2D_Q_symm (j : ℕ) : (lq2D_Q j).IsSymm := lq2D_P_symm
private lemma lq2D_R_symm (j : ℕ) : (lq2D_R j).IsSymm := mat1_isSymm _

private lemma lq2D_P_isUnit : IsUnit lq2D_P :=
  mat2_isUnit _ (by norm_num [lq2D_P])

private lemma lq2D_P_inv : lq2D_P⁻¹ = !![1, -1; -1, 2] :=
  mat2_inv_eq _ _ (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lq2D_P, Matrix.mul_apply] <;> norm_num)

private lemma lq2D_Q_inv (j : ℕ) : (lq2D_Q j)⁻¹ = !![1, -1; -1, 2] := lq2D_P_inv
private lemma lq2D_R_inv (j : ℕ) : (lq2D_R j)⁻¹ = !![1] := mat1_inv_eq 1 1 (by norm_num)

private lemma lq2D_f_contDiff (k : ℕ) :
    ContDiff ℝ 2 (fun q : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ lq2D_f k q.1 q.2) :=
  contDiff_affine_mulVec_pair lq2D_A lq2D_B

private lemma lq2D_h_contDiff (k : ℕ) : ContDiff ℝ 2 (lq2D_h k) :=
  (linCLM lq2D_H).contDiff.of_le le_top

private lemma lq2D_ℓ_contDiff (k : ℕ) :
    ContDiff ℝ 2 (fun q : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ lq2D_ℓ k q.1 q.2) :=
  ((contDiff_halfQuad lq2D_Lx).comp contDiff_fst).add
    ((contDiff_halfQuad lq2D_Lu).comp contDiff_snd)

private lemma lq2D_ℓT_contDiff : ContDiff ℝ 2 lq2D_ℓT := contDiff_halfQuad lq2D_Lx

private lemma lq2D_dynJacX (x : ℕ → Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ) (k : ℕ) :
    dynJacX lq2D_f x u k = lq2D_A := by
  rw [dynJacX_def]
  have hf : (fun y ↦ lq2D_f k y (u k)) = fun y ↦ lq2D_A *ᵥ y + lq2D_B *ᵥ u k := rfl
  rw [hf, vecJac_mulVec_const]

private lemma lq2D_dynJacU (x : ℕ → Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ) (k : ℕ) :
    dynJacU lq2D_f x u k = lq2D_B := by
  rw [dynJacU_def]
  have hf : (fun v ↦ lq2D_f k (x k) v) = fun v ↦ lq2D_B *ᵥ v + lq2D_A *ᵥ x k :=
    funext fun v ↦ add_comm _ _
  rw [hf, vecJac_mulVec_const]

private lemma lq2D_measJacX (x : ℕ → Fin 2 → ℝ) (k : ℕ) :
    measJacX lq2D_h x k = lq2D_H := by
  rw [measJacX_def]
  have hh : lq2D_h k = fun y ↦ lq2D_H *ᵥ y + (0 : Fin 1 → ℝ) :=
    funext fun y ↦ (add_zero (lq2D_H *ᵥ y)).symm
  rw [hh, vecJac_mulVec_const]

private lemma lq2D_costGradX (x : ℕ → Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ) (k : ℕ) :
    costGradX lq2D_ℓ x u k = lq2D_Lx *ᵥ x k := by
  rw [costGradX_def]
  have h1 : (fun y ↦ lq2D_ℓ k y (u k)) =
      fun y ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (lq2D_Lx *ᵥ y)) +
        (1 / 2 : ℝ) * (u k ⬝ᵥ (lq2D_Lu *ᵥ u k)) := rfl
  rw [h1, vecGrad_def]
  ext i
  have hd := (hasFDerivAt_halfQuad lq2D_Lx lq2D_Lx_symm (x k)).add_const
    ((1 / 2 : ℝ) * (u k ⬝ᵥ (lq2D_Lu *ᵥ u k)))
  rw [hd.fderiv]; fin_cases i <;> simp [dotProduct, Pi.single_apply]

private lemma lq2D_costGradU (x : ℕ → Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ) (k : ℕ) :
    costGradU lq2D_ℓ x u k = lq2D_Lu *ᵥ u k := by
  rw [costGradU_def]
  have h1 : (fun v ↦ lq2D_ℓ k (x k) v) =
      fun v ↦ (1 / 2 : ℝ) * (v ⬝ᵥ (lq2D_Lu *ᵥ v)) +
        (1 / 2 : ℝ) * (x k ⬝ᵥ (lq2D_Lx *ᵥ x k)) :=
    funext fun v ↦ add_comm _ _
  rw [h1, vecGrad_def]
  ext i
  have hd := (hasFDerivAt_halfQuad lq2D_Lu lq2D_Lu_symm (u k)).add_const
    ((1 / 2 : ℝ) * (x k ⬝ᵥ (lq2D_Lx *ᵥ x k)))
  rw [hd.fderiv]; fin_cases i; simp [dotProduct, Pi.single_apply]

private lemma lq2D_termGradX (xT : Fin 2 → ℝ) : termGradX lq2D_ℓT xT = lq2D_Lx *ᵥ xT := by
  rw [termGradX_def]; exact vecGrad_halfQuad lq2D_Lx lq2D_Lx_symm xT

private lemma lq2D_augCostHessXX (t : ℕ) (μ : ℝ) (x : ℕ → Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ)
    (k : ℕ) :
    augCostHessXX t μ lq2D_f lq2D_h lq2D_ℓ lq2D_yMeas lq2D_Q lq2D_R x u k = lq2D_Lx := by
  rw [augCostHessXX_def]
  have hlxx : selfHess (fun y ↦ lq2D_ℓ k y (u k)) (x k) = lq2D_Lx := by
    have hfun : (fun z ↦ lq2D_ℓ k z (u k)) =
        fun z ↦ (1 / 2 : ℝ) * (z ⬝ᵥ (lq2D_Lx *ᵥ z)) +
          (1 / 2 : ℝ) * (u k ⬝ᵥ (lq2D_Lu *ᵥ u k)) := rfl
    rw [hfun]
    ext a b; rw [selfHess_def, Matrix.of_apply]
    have h1 : (fun y ↦ fderiv ℝ (fun z ↦
        (1 / 2 : ℝ) * (z ⬝ᵥ (lq2D_Lx *ᵥ z)) +
          (1 / 2 : ℝ) * (u k ⬝ᵥ (lq2D_Lu *ᵥ u k))) y (Pi.single b 1)) =
        fun y ↦ dotCLM (lq2D_Lx.row b) y := by
      ext y
      have hd := (hasFDerivAt_halfQuad lq2D_Lx lq2D_Lx_symm y).add_const
        ((1 / 2 : ℝ) * (u k ⬝ᵥ (lq2D_Lu *ᵥ u k)))
      rw [hd.fderiv]; simp [dotProduct, mulVec, Pi.single_apply]
    rw [h1, (dotCLM (lq2D_Lx.row b)).hasFDerivAt.fderiv]
    simp only [dotCLM_apply, dotProduct, Matrix.row_apply, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact (lq2D_Lx_symm.apply b a).symm
  have hf0 : (Matrix.of fun a b ↦ μ⁻¹ * (stateDefect lq2D_f x u k ⬝ᵥ ((lq2D_Q (k + 1))⁻¹ *ᵥ
      fderiv ℝ (fun z₁ ↦ fderiv ℝ (fun z₂ ↦ lq2D_f k z₂ (u k)) z₁ (Pi.single b 1)) (x k)
        (Pi.single a 1)))) = 0 := by
    ext a b; dsimp only [Matrix.of_apply]
    have hfun : (fun z₂ ↦ lq2D_f k z₂ (u k)) = fun z₂ ↦ lq2D_A *ᵥ z₂ + lq2D_B *ᵥ u k := rfl
    rw [hfun, sndFDeriv_mulVec_const_eq_zero]; simp
  have hh0 : (if 1 ≤ k ∧ k ≤ t then
      Matrix.of fun a b ↦ μ⁻¹ * (measDefect lq2D_h lq2D_yMeas x k ⬝ᵥ ((lq2D_R k)⁻¹ *ᵥ
        fderiv ℝ (fun z₁ ↦ fderiv ℝ (lq2D_h k) z₁ (Pi.single b 1)) (x k) (Pi.single a 1)))
      else 0) = 0 := by
    split_ifs
    · ext a b; dsimp only [Matrix.of_apply]
      have hfun : lq2D_h k = fun z₂ ↦ lq2D_H *ᵥ z₂ + (0 : Fin 1 → ℝ) :=
        funext fun z ↦ (add_zero (lq2D_H *ᵥ z)).symm
      rw [hfun, sndFDeriv_mulVec_const_eq_zero]; simp
    · rfl
  rw [hlxx, hf0, hh0, add_zero, add_zero]

private lemma lq2D_augCostHessXU (μ : ℝ) (x : ℕ → Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ) (k : ℕ) :
    augCostHessXU μ lq2D_f lq2D_ℓ lq2D_Q x u k = 0 := by
  rw [augCostHessXU_def]
  have h0 : crossHess (lq2D_ℓ k) (x k) (u k) = 0 :=
    crossHess_separable_zero (fun y ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (lq2D_Lx *ᵥ y)))
      (fun v ↦ (1 / 2 : ℝ) * (v ⬝ᵥ (lq2D_Lu *ᵥ v))) (x k) (u k)
  have hf0 : (Matrix.of fun a b ↦ μ⁻¹ * (stateDefect lq2D_f x u k ⬝ᵥ
      ((lq2D_Q (k + 1))⁻¹ *ᵥ vecTensor2 (lq2D_f k) (x k) (u k) a b))) = 0 := by
    ext a b; dsimp only [Matrix.of_apply]; rw [vecTensor2_def]
    have h1 : ∀ z₁, fderiv ℝ (fun z₂ ↦ lq2D_f k z₁ z₂) (u k) (Pi.single b 1) =
        lq2D_B *ᵥ Pi.single b 1 := fun z₁ ↦ by
      have hfun : (fun z₂ ↦ lq2D_f k z₁ z₂) = fun z₂ ↦ lq2D_B *ᵥ z₂ + lq2D_A *ᵥ z₁ :=
        funext fun z₂ ↦ add_comm _ _
      rw [hfun, (hasFDerivAt_mulVec_const lq2D_B (lq2D_A *ᵥ z₁) (u k)).fderiv]; rfl
    simp_rw [h1]; simp
  rw [h0, hf0, add_zero]

private lemma lq2D_augCostHessUX (μ : ℝ) (x : ℕ → Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ) (k : ℕ) :
    augCostHessUX μ lq2D_f lq2D_ℓ lq2D_Q x u k = 0 := by
  rw [augCostHessUX_def, lq2D_augCostHessXU, Matrix.transpose_zero]

private lemma lq2D_augCostHessUU (μ : ℝ) (x : ℕ → Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ) (k : ℕ) :
    augCostHessUU μ lq2D_f lq2D_ℓ lq2D_Q x u k = lq2D_Lu := by
  rw [augCostHessUU_def]
  have hluu : selfHess (fun v ↦ lq2D_ℓ k (x k) v) (u k) = lq2D_Lu := by
    have hfun : (fun z ↦ lq2D_ℓ k (x k) z) =
        fun z ↦ (1 / 2 : ℝ) * (z ⬝ᵥ (lq2D_Lu *ᵥ z)) +
          (1 / 2 : ℝ) * (x k ⬝ᵥ (lq2D_Lx *ᵥ x k)) :=
      funext fun z ↦ add_comm _ _
    rw [hfun]
    ext a b; rw [selfHess_def, Matrix.of_apply]
    have h1 : (fun v ↦ fderiv ℝ (fun z ↦
        (1 / 2 : ℝ) * (z ⬝ᵥ (lq2D_Lu *ᵥ z)) +
          (1 / 2 : ℝ) * (x k ⬝ᵥ (lq2D_Lx *ᵥ x k))) v (Pi.single b 1)) =
        fun v ↦ dotCLM (lq2D_Lu.row b) v := by
      ext v
      rw [((hasFDerivAt_halfQuad lq2D_Lu lq2D_Lu_symm v).add_const _).fderiv]
      fin_cases b
      simp [dotProduct, mulVec, Pi.single_apply]
    rw [h1, (dotCLM (lq2D_Lu.row b)).hasFDerivAt.fderiv]
    simp only [dotCLM_apply, dotProduct, Matrix.row_apply, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact (lq2D_Lu_symm.apply b a).symm
  have hf0 : (Matrix.of fun a b ↦ μ⁻¹ * (stateDefect lq2D_f x u k ⬝ᵥ ((lq2D_Q (k + 1))⁻¹ *ᵥ
      fderiv ℝ (fun v₁ ↦ fderiv ℝ (fun v₂ ↦ lq2D_f k (x k) v₂) v₁ (Pi.single b 1)) (u k)
        (Pi.single a 1)))) = 0 := by
    ext a b; dsimp only [Matrix.of_apply]
    have hfun : (fun v₂ ↦ lq2D_f k (x k) v₂) = fun v₂ ↦ lq2D_B *ᵥ v₂ + lq2D_A *ᵥ x k :=
      funext fun v₂ ↦ add_comm _ _
    rw [hfun, sndFDeriv_mulVec_const_eq_zero]; simp
  rw [hluu, hf0, add_zero]

private lemma lq2D_termHessXXAug (T t : ℕ) (μ : ℝ) (xT : Fin 2 → ℝ) :
    termHessXXAug T t μ lq2D_h lq2D_ℓT lq2D_yMeas lq2D_R xT = lq2D_Lx := by
  rw [termHessXXAug_eq_termHessXX μ lq2D_h lq2D_ℓT lq2D_yMeas lq2D_R xT
    (Or.inr fun a b ↦ by
      have hh : lq2D_h T = fun z ↦ lq2D_H *ᵥ z + (0 : Fin 1 → ℝ) :=
        funext fun z ↦ (add_zero (lq2D_H *ᵥ z)).symm
      rw [hh, sndFDeriv_mulVec_const_eq_zero])]
  rw [termHessXX_def]
  exact selfHess_halfQuad lq2D_Lx lq2D_Lx_symm xT

/-- `lq2D` satisfies `AffineQuadraticGame` (`method.tex:31-33, 172`). -/
noncomputable def lq2D_affineQuadratic :
    AffineQuadraticGame 2 1 2 1 1 lq2D_f lq2D_h lq2D_ℓ lq2D_ℓT where
  A := fun _ ↦ lq2D_A
  B := fun _ ↦ lq2D_B
  c := fun _ ↦ 0
  hf := fun _ _ x u ↦ by simp [lq2D_f]
  H := fun _ ↦ lq2D_H
  d := fun _ ↦ 0
  hh := fun _ _ x ↦ by simp [lq2D_h]
  Lxx := fun _ ↦ lq2D_Lx
  Lxu := fun _ ↦ 0
  Luu := fun _ ↦ lq2D_Lu
  lx := fun _ ↦ 0
  lu := fun _ ↦ 0
  cℓ := fun _ ↦ 0
  hLxx_symm := fun _ _ ↦ lq2D_Lx_symm
  hLuu_symm := fun _ _ ↦ lq2D_Lu_symm
  hℓ := fun _ _ x u ↦ by simp [lq2D_ℓ]
  LxxT := lq2D_Lx
  lxT := 0
  cℓT := 0
  hLxxT_symm := lq2D_Lx_symm
  hℓT := fun x ↦ by simp [lq2D_ℓT]

private lemma lq2D_M0_inv :
    (lq2D_P⁻¹ - lq2D_mu • lq2D_Lx)⁻¹ = !![496 / 209, 256 / 209; 256 / 209, 240 / 209] := by
  have hM0 : lq2D_P⁻¹ - lq2D_mu • lq2D_Lx = !![15 / 16, -1; -1, 31 / 16] := by
    rw [lq2D_P_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [lq2D_mu, lq2D_Lx] <;> norm_num
  rw [hM0]
  refine mat2_inv_eq _ _ ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.isValue] <;> norm_num

private lemma lq2D_E1_val (x : ℕ → Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ) :
    lq2D_P⁻¹ + (dynJacX lq2D_f x u 0)ᵀ * (lq2D_Q 1)⁻¹ * dynJacX lq2D_f x u 0 -
      lq2D_mu • augCostHessXX 1 lq2D_mu lq2D_f lq2D_h lq2D_ℓ lq2D_yMeas lq2D_Q lq2D_R x u 0 =
    !![31 / 16, -1; -1, 47 / 16] := by
  rw [lq2D_dynJacX, lq2D_P_inv, lq2D_Q_inv, lq2D_augCostHessXX]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [lq2D_A, lq2D_mu, lq2D_Lx, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num

private lemma lq2D_E1_inv :
    (!![(31 / 16 : ℝ), -1; -1, 47 / 16])⁻¹ = !![752 / 1201, 256 / 1201; 256 / 1201, 496 / 1201] :=
  mat2_inv_eq _ _ (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.isValue] <;> norm_num)

private lemma lq2D_PBar1_val :
    lq2D_Q 1 + lq2D_A * (lq2D_P⁻¹ - lq2D_mu • lq2D_Lx)⁻¹ * lq2D_Aᵀ =
      !![1666 / 209, 705 / 209; 705 / 209, 449 / 209] := by
  rw [lq2D_M0_inv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [lq2D_Q, lq2D_A, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> norm_num

private lemma lq2D_S1_val :
    lq2D_R 1 + lq2D_H * (!![(1666 / 209 : ℝ), 705 / 209; 705 / 209, 449 / 209]) * lq2D_Hᵀ =
      !![1875 / 209] := by
  ext i j; fin_cases i; fin_cases j
  simp only [lq2D_R, lq2D_H, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private lemma lq2D_P1_val :
    (1 - (!![(1666 / 209 : ℝ), 705 / 209; 705 / 209, 449 / 209] * lq2D_Hᵀ *
      (!![(1875 / 209 : ℝ)])⁻¹) * lq2D_H) *
      !![(1666 / 209 : ℝ), 705 / 209; 705 / 209, 449 / 209] =
    !![1666 / 1875, 47 / 125; 47 / 125, 22 / 25] := by
  rw [mat1_inv_eq (1875 / 209) (209 / 1875) (by norm_num)]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [lq2D_H, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num

private lemma lq2D_P1_inv :
    (!![(1666 / 1875 : ℝ), 47 / 125; 47 / 125, 22 / 25])⁻¹ =
      !![1650 / 1201, -705 / 1201; -705 / 1201, 1666 / 1201] :=
  mat2_inv_eq _ _ (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.isValue] <;> norm_num)

private lemma lq2D_Gamma2_val :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) - lq2D_mu • (lq2D_Lx * lq2D_Q 2) =
      !![7 / 8, -1 / 16; -1 / 16, 15 / 16] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [lq2D_mu, lq2D_Lx, lq2D_Q, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num

private lemma lq2D_Gamma2_inv :
    (!![(7 / 8 : ℝ), -1 / 16; -1 / 16, 15 / 16])⁻¹ =
      !![240 / 209, 16 / 209; 16 / 209, 224 / 209] :=
  mat2_inv_eq _ _ (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.isValue] <;> norm_num)

private lemma lq2D_Quu1_val :
    lq2D_Lu + lq2D_Bᵀ * !![(240 / 209 : ℝ), 16 / 209; 16 / 209, 224 / 209] * lq2D_Lx * lq2D_B =
      !![1937 / 209] := by
  ext i j; fin_cases i; fin_cases j
  simp only [lq2D_Lu, lq2D_B, lq2D_Lx, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private lemma lq2D_V1_val :
    lq2D_Lx + lq2D_Aᵀ * !![(240 / 209 : ℝ), 16 / 209; 16 / 209, 224 / 209] * lq2D_Lx * lq2D_A +
      (lq2D_Bᵀ * !![(240 / 209 : ℝ), 16 / 209; 16 / 209, 224 / 209] * lq2D_Lx * lq2D_A)ᵀ *
        (-(!![(1937 / 209 : ℝ)])⁻¹ *
          (lq2D_Bᵀ * !![(240 / 209 : ℝ), 16 / 209; 16 / 209, 224 / 209] * lq2D_Lx * lq2D_A)) =
      !![4161 / 7748, 592 / 1937; 592 / 1937, 6465 / 7748] := by
  rw [mat1_inv_eq (1937 / 209) (209 / 1937) (by norm_num)]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [lq2D_Lx, lq2D_A, lq2D_B, Matrix.add_apply, Matrix.mul_apply, Matrix.neg_apply,
      Matrix.transpose_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num

private lemma lq2D_coup_val :
    (!![(1666 / 1875 : ℝ), 47 / 125; 47 / 125, 22 / 25])⁻¹ -
      lq2D_mu • !![(4161 / 7748 : ℝ), 592 / 1937; 592 / 1937, 6465 / 7748] =
      !![46139439 / 37221392, -1543333 / 2326337; -1543333 / 2326337, 43868207 / 37221392] := by
  rw [lq2D_P1_inv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [lq2D_mu] <;> norm_num

private lemma lq2D_pastForward1_fst (x : ℕ → Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ) :
    (pastStressForward 1 lq2D_mu lq2D_f lq2D_h lq2D_ℓ lq2D_xHat0 lq2D_yMeas
      lq2D_P lq2D_Q lq2D_R x u 1).1 = !![1666 / 1875, 47 / 125; 47 / 125, 22 / 25] := by
  rw [pastStressForward_succ]
  dsimp only
  rw [pastStressForward_zero, pastStressStepCompute_def]
  dsimp only
  rw [lq2D_dynJacX, lq2D_measJacX, lq2D_augCostHessXX, lq2D_PBar1_val]
  simp only [Nat.zero_add]
  rw [lq2D_S1_val, lq2D_P1_val]

private lemma lq2D_pastForward1_at_z0 :
    let x0 : ℕ → Fin 2 → ℝ := fun _ ↦ 0
    let u0 : ℕ → Fin 1 → ℝ := fun _ ↦ 0
    pastStressForward 1 lq2D_mu lq2D_f lq2D_h lq2D_ℓ lq2D_xHat0 lq2D_yMeas
      lq2D_P lq2D_Q lq2D_R x0 u0 1 =
      (!![1666 / 1875, 47 / 125; 47 / 125, 22 / 25],
        ![-212097403 / 5000, -39484031 / 2000]) := by
  dsimp only
  rw [pastStressForward_succ]
  dsimp only
  rw [pastStressForward_zero, pastStressStepCompute_def]
  dsimp only
  rw [lq2D_dynJacX, lq2D_measJacX, lq2D_augCostHessXX, lq2D_costGradX, lq2D_PBar1_val]
  simp only [Nat.zero_add]
  rw [lq2D_S1_val, lq2D_P1_val, lq2D_Q_inv, lq2D_P_inv]
  have hE : (!![(1 : ℝ), -1; -1, 2] + lq2D_Aᵀ * !![1, -1; -1, 2] * lq2D_A -
      lq2D_mu • lq2D_Lx) = !![31 / 16, -1; -1, 47 / 16] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [lq2D_A, lq2D_mu, lq2D_Lx, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
  have hw : stateDefect lq2D_f (fun _ ↦ 0) (fun _ ↦ 0) 0 = 0 := by
    rw [stateDefect_def]; simp [lq2D_f]
  have hγ : measDefect lq2D_h lq2D_yMeas (fun _ ↦ 0) 1 = ![-1082801 / 16] := by
    rw [measDefect_def]; simp [lq2D_h, lq2D_yMeas]
  rw [hE, lq2D_E1_inv, hw, hγ, mat1_inv_eq (1875 / 209) (209 / 1875) (by norm_num)]
  ext1
  · rfl
  · simp only [sub_zero, mulVec_zero, add_zero]
    ext i; fin_cases i <;>
      simp only [lq2D_A, lq2D_H, lq2D_Lx, lq2D_xHat0, lq2D_mu, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.transpose_apply,
        Pi.add_apply, Pi.smul_apply, Fin.sum_univ_two, Fin.sum_univ_one,
        Fin.isValue, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> norm_num

private lemma lq2D_futureValue1_fst (x : ℕ → Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ) :
    (futureStressValue 2 1 lq2D_mu lq2D_f lq2D_h lq2D_ℓ lq2D_yMeas lq2D_Q lq2D_R x u
      (termHessXXAug 2 1 lq2D_mu lq2D_h lq2D_ℓT lq2D_yMeas lq2D_R (x 2))
      (termGradX lq2D_ℓT (x 2)) 1).1 =
      !![4161 / 7748, 592 / 1937; 592 / 1937, 6465 / 7748] := by
  rw [futureStressValue_of_lt (by norm_num : 1 < 2), futureStressBackward_def,
    futureStressValue_at_T, futureStressStepCompute_def]
  dsimp only
  rw [lq2D_termHessXXAug, lq2D_dynJacX, lq2D_dynJacU, lq2D_augCostHessXX,
    lq2D_augCostHessUX, lq2D_augCostHessUU, zero_add, lq2D_Gamma2_val, lq2D_Gamma2_inv,
    lq2D_Quu1_val, lq2D_V1_val]

private lemma lq2D_futureValue1_at_z0 :
    let x0 : ℕ → Fin 2 → ℝ := fun _ ↦ 0
    let u0 : ℕ → Fin 1 → ℝ := fun _ ↦ 0
    futureStressValue 2 1 lq2D_mu lq2D_f lq2D_h lq2D_ℓ lq2D_yMeas lq2D_Q lq2D_R x0 u0
      (termHessXXAug 2 1 lq2D_mu lq2D_h lq2D_ℓT lq2D_yMeas lq2D_R (x0 2))
      (termGradX lq2D_ℓT (x0 2)) 1 =
      (!![4161 / 7748, 592 / 1937; 592 / 1937, 6465 / 7748], 0) := by
  dsimp only
  rw [futureStressValue_of_lt (by norm_num : 1 < 2), futureStressBackward_def,
    futureStressValue_at_T, futureStressStepCompute_def]
  dsimp only
  rw [lq2D_termHessXXAug, lq2D_termGradX, lq2D_dynJacX, lq2D_dynJacU, lq2D_augCostHessXX,
    lq2D_augCostHessUX, lq2D_augCostHessUU, lq2D_costGradX, lq2D_costGradU, zero_add,
    lq2D_Gamma2_val, lq2D_Gamma2_inv, lq2D_Quu1_val, lq2D_V1_val]
  have hw : stateDefect lq2D_f (fun _ ↦ 0) (fun _ ↦ 0) 1 = 0 := by
    rw [stateDefect_def]; simp [lq2D_f]
  rw [hw]
  ext1
  · rfl
  · simp [mulVec_zero]

/-- `StagewiseNonsingular` holds globally for all `(x, u)` on the `lq2D` witness. -/
theorem lq2D_stagewiseNonsingular (x : ℕ → Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ) :
    StagewiseNonsingular 2 1 lq2D_mu lq2D_f lq2D_h lq2D_ℓ lq2D_ℓT lq2D_xHat0 lq2D_yMeas
      lq2D_P lq2D_Q lq2D_R x u := by
  rw [stagewiseNonsingular_iff]
  refine ⟨by norm_num [lq2D_mu], lq2D_P_isUnit,
    fun _ _ ↦ ⟨lq2D_P_isUnit, lq2D_P_symm⟩,
    fun _ _ ↦ mat1_isUnit 1 one_ne_zero,
    by rw [lq2D_termHessXXAug]; exact lq2D_Lx_symm,
    fun k _ _ ↦ by rw [lq2D_augCostHessXX]; exact lq2D_Lx_symm,
    fun k _ _ ↦ by rw [lq2D_augCostHessUU]; exact lq2D_Lu_symm,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    obtain rfl := Nat.lt_one_iff.mp hk
    rw [pastStressForward_zero, lq2D_augCostHessXX, lq2D_P_inv]
    refine mat2_isUnit _ ?_
    simp [lq2D_mu, lq2D_Lx]; norm_num
  · intro k hk
    obtain rfl := Nat.lt_one_iff.mp hk
    rw [pastStressForward_zero]
    dsimp only
    rw [pastStressStepCompute_def]
    dsimp only
    rw [lq2D_E1_val]
    exact mat2_isUnit _ (by norm_num)
  · intro k hk
    obtain rfl := Nat.lt_one_iff.mp hk
    rw [pastStressForward_zero]
    dsimp only
    rw [pastStressStepCompute_def]
    dsimp only
    rw [lq2D_dynJacX, lq2D_measJacX, lq2D_augCostHessXX, lq2D_PBar1_val, lq2D_S1_val]
    exact mat1_isUnit _ (by norm_num)
  · intro k h1 hk2
    obtain rfl : k = 1 := by omega
    rw [futureStressBackward_def, futureStressValue_at_T, futureStressStepCompute_def]
    dsimp only
    rw [lq2D_termHessXXAug, lq2D_Gamma2_val]
    exact mat2_isUnit _ (by norm_num)
  · intro k h1 hk2
    obtain rfl : k = 1 := by omega
    rw [futureStressBackward_def, futureStressValue_at_T, futureStressStepCompute_def]
    dsimp only
    rw [lq2D_termHessXXAug, lq2D_dynJacU, lq2D_augCostHessUU, lq2D_Gamma2_val,
      lq2D_Gamma2_inv, lq2D_Quu1_val]
    exact mat1_isUnit _ (by norm_num)
  · rw [lq2D_pastForward1_fst, lq2D_futureValue1_fst, lq2D_coup_val]
    exact mat2_isUnit _ (by norm_num)

/-- Evaluating Algorithm 1 (`stagewiseNewtonStep`) from `lq2D_z0 = 0` produces `lq2D_zStar`. -/
theorem lq2D_stagewiseNewtonStep_eq :
    stagewiseNewtonStep 2 1 lq2D_mu lq2D_f lq2D_h lq2D_ℓ lq2D_ℓT lq2D_xHat0 lq2D_uPast
      lq2D_yMeas lq2D_P lq2D_Q lq2D_R lq2D_z0 = lq2D_zStar := by
  have hx0_eq : (fun k ↦ if hk : k < 3 then unpackState lq2D_z0 ⟨k, hk⟩ else 0) =
      fun _ ↦ 0 := funext fun k ↦ by
    split_ifs <;> simp [lq2D_z0]
  have hu0_eq : combineControl 1 lq2D_uPast
      (fun j ↦ if hj : j - 1 < 1 then unpackControl lq2D_z0 ⟨j - 1, hj⟩ else 0) =
      fun _ ↦ 0 := funext fun j ↦ by
    by_cases hj : j < 1
    · rw [combineControl_of_lt hj]; simp [lq2D_uPast]
    · rw [combineControl_of_le (Nat.le_of_not_lt hj)]
      split_ifs <;> simp [lq2D_z0]
  have hcoup : couplingStateStep lq2D_mu
      (!![(1666 / 1875 : ℝ), 47 / 125; 47 / 125, 22 / 25])
      (!![(4161 / 7748 : ℝ), 592 / 1937; 592 / 1937, 6465 / 7748])
      ![-212097403 / 5000, -39484031 / 2000] 0 = ![-55519, -33360] := by
    rw [couplingStateStep_def, lq2D_coup_val, lq2D_P1_inv, smul_zero, add_zero]
    let C : Matrix (Fin 2) (Fin 2) ℝ :=
      !![46139439 / 37221392, -1543333 / 2326337; -1543333 / 2326337, 43868207 / 37221392]
    have hinv2 : C *ᵥ ![-55519, -33360] =
        !![(1650 / 1201 : ℝ), -705 / 1201; -705 / 1201, 1666 / 1201] *ᵥ
          ![-212097403 / 5000, -39484031 / 2000] := by
      ext i; fin_cases i <;>
        simp only [C, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
    have hunit : IsUnit C := mat2_isUnit C (by norm_num [C])
    have hmul := congr_arg (fun v ↦ C⁻¹ *ᵥ v) hinv2
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hunit),
      one_mulVec] at hmul
    exact hmul.symm
  rw [stagewiseNewtonStep_def]
  dsimp only
  rw [hx0_eq, hu0_eq, stagewiseNewtonBlocks_def]
  dsimp only
  rw [lq2D_pastForward1_at_z0, lq2D_futureValue1_at_z0, hcoup]
  set pxPast := pastStressBackward 1 lq2D_mu lq2D_f lq2D_h lq2D_ℓ lq2D_xHat0 lq2D_yMeas
    lq2D_P lq2D_Q lq2D_R (fun _ ↦ 0) (fun _ ↦ 0) ![-55519, -33360]
  set fut := futureStressForward 2 1 lq2D_mu lq2D_f lq2D_h lq2D_ℓ lq2D_yMeas
    lq2D_Q lq2D_R (fun _ ↦ 0) (fun _ ↦ 0)
    (termHessXXAug 2 1 lq2D_mu lq2D_h lq2D_ℓT lq2D_yMeas lq2D_R 0)
    (termGradX lq2D_ℓT 0) ![-55519, -33360]
  have hpx0 : pxPast 0 = ![0, 0] := by
    dsimp [pxPast]
    rw [pastStressBackward_of_lt (by norm_num : 0 < 1), pastStressBackward_at_t,
      pastStressForward_zero]
    dsimp only
    rw [pastStressStepCompute_def]
    dsimp only
    rw [lq2D_dynJacX, lq2D_costGradX, lq2D_augCostHessXX, lq2D_P_inv, lq2D_Q_inv]
    have hE : (!![(1 : ℝ), -1; -1, 2] + lq2D_Aᵀ * !![1, -1; -1, 2] * lq2D_A -
        lq2D_mu • lq2D_Lx) = !![31 / 16, -1; -1, 47 / 16] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [lq2D_A, lq2D_mu, lq2D_Lx, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue, smul_eq_mul,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
    have hw : stateDefect lq2D_f (fun _ ↦ 0) (fun _ ↦ 0) 0 = 0 := by
      rw [stateDefect_def]; simp [lq2D_f]
    rw [hE, lq2D_E1_inv, hw]
    ext i; fin_cases i <;>
      simp only [lq2D_A, lq2D_xHat0, lq2D_mu, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, Fin.sum_univ_two, Fin.isValue,
        smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> norm_num
  have hpx1 : pxPast 1 = ![-55519, -33360] := by
    dsimp [pxPast]; rw [pastStressBackward_at_t]
  have hfut1 := futureStressForward_step (T := 2) (le_refl 1) lq2D_mu lq2D_f lq2D_h lq2D_ℓ
    lq2D_yMeas lq2D_Q lq2D_R (fun _ ↦ 0) (fun _ ↦ 0)
    (termHessXXAug 2 1 lq2D_mu lq2D_h lq2D_ℓT lq2D_yMeas lq2D_R 0)
    (termGradX lq2D_ℓT 0) ![-55519, -33360]
  change fut.2 1 = _ ∧ fut.1 2 = _ at hfut1
  have hfut_x1 : fut.1 1 = ![-55519, -33360] :=
    futureStressForward_px_at_t 2 1 lq2D_mu lq2D_f lq2D_h lq2D_ℓ lq2D_yMeas lq2D_Q lq2D_R
      (fun _ ↦ 0) (fun _ ↦ 0) (termHessXXAug 2 1 lq2D_mu lq2D_h lq2D_ℓT lq2D_yMeas lq2D_R 0)
      (termGradX lq2D_ℓT 0) ![-55519, -33360]
  have hpu1 : fut.2 1 = ![1148] := by
    rw [hfut1.1, hfut_x1, futureStressBackward_def, futureStressValue_at_T,
      futureStressStepCompute_def]
    dsimp only
    rw [lq2D_termHessXXAug, lq2D_termGradX, lq2D_dynJacX, lq2D_dynJacU,
      lq2D_augCostHessUX, lq2D_augCostHessUU, lq2D_costGradU, zero_add,
      lq2D_Gamma2_val, lq2D_Gamma2_inv, lq2D_Quu1_val,
      mat1_inv_eq (1937 / 209) (209 / 1937) (by norm_num)]
    have hw : stateDefect lq2D_f (fun _ ↦ 0) (fun _ ↦ 0) 1 = 0 := by
      rw [stateDefect_def]; simp [lq2D_f]
    rw [hw]
    ext i; fin_cases i
    simp only [lq2D_A, lq2D_B, lq2D_Lx, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.neg_apply, Matrix.transpose_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply,
      Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hpx2 : fut.1 2 = ![-104528, -41328] := by
    rw [hfut1.2, hfut_x1, hpu1, futureStressValue_at_T, lq2D_termHessXXAug, lq2D_termGradX,
      lq2D_dynJacX, lq2D_dynJacU]
    have hΓ' : (1 : Matrix (Fin 2) (Fin 2) ℝ) - lq2D_mu • (lq2D_Q 2 * lq2D_Lx) =
        !![7 / 8, -1 / 16; -1 / 16, 15 / 16] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [lq2D_mu, lq2D_Q, lq2D_Lx, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
          Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, smul_eq_mul, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
    have hw : stateDefect lq2D_f (fun _ ↦ 0) (fun _ ↦ 0) 1 = 0 := by
      rw [stateDefect_def]; simp [lq2D_f]
    rw [hΓ', lq2D_Gamma2_inv, hw]
    ext i; fin_cases i <;>
      simp only [lq2D_A, lq2D_B, lq2D_Q, lq2D_Lx, lq2D_mu, Matrix.mulVec, dotProduct,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, Fin.sum_univ_two,
        Fin.sum_univ_one, Fin.isValue, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
  rw [lq2D_zStar]
  congr 1
  · ext k i
    fin_cases k
    · simpa using congr_fun hpx0 i
    · simpa using congr_fun hpx1 i
    · simpa using congr_fun hpx2 i
  · ext m i
    fin_cases m
    simpa [lq2D_pu] using congr_fun hpu1 i

/-- `lq2D_z0 = 0` is strictly non-stationary (`fderiv ℝ J lq2D_z0 ≠ 0`). -/
theorem lq2D_z0_not_stationary :
    fderiv ℝ (trajObjective 2 1 lq2D_mu lq2D_f lq2D_h lq2D_ℓ lq2D_ℓT lq2D_xHat0 lq2D_uPast
      lq2D_yMeas lq2D_P lq2D_Q lq2D_R) lq2D_z0 ≠ 0 := by
  intro h0
  let x0 : ℕ → Fin 2 → ℝ := fun k ↦ if hk : k < 3 then unpackState lq2D_z0 ⟨k, hk⟩ else 0
  let u0 : ℕ → Fin 1 → ℝ := combineControl 1 lq2D_uPast
    (fun j ↦ if hj : j - 1 < 1 then unpackControl lq2D_z0 ⟨j - 1, hj⟩ else 0)
  have hx0 : ∀ k, x0 k = 0 := fun k ↦ by
    dsimp [x0]; split_ifs <;> simp [lq2D_z0]
  have hu0 : ∀ j, u0 j = 0 := fun j ↦ by
    dsimp [u0]; by_cases hj : j < 1
    · rw [combineControl_of_lt hj]; simp [lq2D_uPast]
    · rw [combineControl_of_le (Nat.le_of_not_lt hj)]; split_ifs <;> simp [lq2D_z0]
  have hfd := hasFDerivAt_trajObjective_eq_blockGrad (by norm_num : 1 ≤ 2) lq2D_mu
    (by norm_num [lq2D_mu]) lq2D_f lq2D_h lq2D_ℓ lq2D_ℓT lq2D_xHat0 lq2D_uPast lq2D_yMeas
    lq2D_P lq2D_P_symm lq2D_Q (fun j _ ↦ lq2D_Q_symm (j + 1))
    lq2D_R (fun j _ ↦ lq2D_R_symm j) lq2D_z0
    x0 (fun k hk ↦ by dsimp [x0]; rw [dite_eq_left hk])
    u0 (fun j hjt ↦ by dsimp [u0]; exact combineControl_of_lt hjt _ _)
    (fun j hjt _ ↦ by dsimp [u0]; rw [combineControl_of_le hjt, dite_eq_left (by omega)])
    (fun j _ ↦ (lq2D_f_contDiff j).contDiffAt.differentiableAt two_ne_zero)
    (fun j _ ↦ (lq2D_h_contDiff j).contDiffAt.differentiableAt two_ne_zero)
    (fun j _ ↦ (lq2D_ℓ_contDiff j).contDiffAt.differentiableAt two_ne_zero)
    (lq2D_ℓT_contDiff.contDiffAt.differentiableAt two_ne_zero)
  let v : TrajectoryVec 2 1 2 1 := packTraj ![![1, 0], 0, 0] 0
  have heval := DFunLike.congr_fun h0 v
  rw [hfd.fderiv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    zero_apply] at heval
  have hx_pack : ∀ k : Fin (2 + 1), unpackState v k = ![![1, 0], 0, 0] k :=
    unpackState_packTraj _ _
  have hu_pack : ∀ m : Fin (2 - 1), unpackControl v m = 0 :=
    unpackControl_packTraj ![![1, 0], 0, 0] 0
  simp_rw [hx_pack, hu_pack] at heval
  rw [Fin.sum_univ_three] at heval
  simp only [Fin.val_zero, Matrix.cons_val_zero, dotProduct_zero,
    Finset.sum_const_zero, add_zero] at heval
  have hbg0 : blockGradX 2 1 lq2D_mu lq2D_f lq2D_h lq2D_ℓ lq2D_ℓT lq2D_xHat0 lq2D_yMeas
      lq2D_P lq2D_Q lq2D_R x0 u0 0 = ![88636, 133440] := by
    have hw : stateDefect lq2D_f x0 u0 0 = 0 := by
      rw [stateDefect_def]; simp [lq2D_f, hx0, hu0]
    rw [blockGradX_def]
    simp only [Nat.reduceEqDiff, ite_false, ite_true, Nat.not_le_of_lt Nat.zero_lt_one,
      false_and, smul_zero, lq2D_costGradX, lq2D_dynJacX, lq2D_P_inv, lq2D_Q_inv, hx0, hw]
    ext i; fin_cases i <;>
      simp [lq2D_Lx, lq2D_A, lq2D_xHat0, lq2D_mu] <;> norm_num
  rw [hbg0] at heval
  simp [dotProduct] at heval

/-- **LQ One-Step Exactness on `lq2D` (`method.tex:172`)**: a single step of Algorithm 1 from
`lq2D_z0` reaches an exact stationary point `lq2D_zStar` of `trajObjective`. -/
theorem lq2D_one_step_stationary :
    IsStationaryPoint 2 1 lq2D_mu lq2D_f lq2D_h lq2D_ℓ lq2D_ℓT lq2D_xHat0 lq2D_uPast
      lq2D_yMeas lq2D_P lq2D_Q lq2D_R lq2D_zStar := by
  have hstep : lq2D_z0 + stagewiseNewtonStep 2 1 lq2D_mu lq2D_f lq2D_h lq2D_ℓ lq2D_ℓT lq2D_xHat0
      lq2D_uPast lq2D_yMeas lq2D_P lq2D_Q lq2D_R lq2D_z0 = lq2D_zStar := by
    rw [lq2D_stagewiseNewtonStep_eq]
    have h0 : lq2D_z0 = 0 := by
      rw [← packTraj_unpack (0 : TrajectoryVec 2 1 2 1)]
      congr 1
    rw [h0, zero_add]
  rw [← hstep]
  exact isStationaryPoint_add_stagewiseNewtonStep_of_affineQuadratic (by norm_num : 1 ≤ 2)
    lq2D_mu lq2D_f lq2D_h lq2D_ℓ lq2D_ℓT lq2D_xHat0 lq2D_uPast lq2D_yMeas
    lq2D_P lq2D_P_symm lq2D_Q (fun j _ ↦ lq2D_Q_symm (j + 1)) lq2D_R (fun j _ ↦ lq2D_R_symm j)
    lq2D_affineQuadratic lq2D_z0 (lq2D_stagewiseNonsingular _ _)

/-- **Merit Function Expected Decrease & Strict Descent on `lq2D` (`method.tex:192`)**: the
Algorithm 1 step at `lq2D_z0` satisfies the exact decrease identity and strictly decreases
`meritFunction`. -/
theorem lq2D_merit_strict_descent :
    ⟪gradient (meritFunction 2 1 lq2D_mu lq2D_f lq2D_h lq2D_ℓ lq2D_ℓT lq2D_xHat0 lq2D_uPast
        lq2D_yMeas lq2D_P lq2D_Q lq2D_R) lq2D_z0,
      stagewiseNewtonStep 2 1 lq2D_mu lq2D_f lq2D_h lq2D_ℓ lq2D_ℓT lq2D_xHat0 lq2D_uPast
        lq2D_yMeas lq2D_P lq2D_Q lq2D_R lq2D_z0⟫_ℝ =
      -‖gradient (trajObjective 2 1 lq2D_mu lq2D_f lq2D_h lq2D_ℓ lq2D_ℓT lq2D_xHat0 lq2D_uPast
        lq2D_yMeas lq2D_P lq2D_Q lq2D_R) lq2D_z0‖ ^ 2 ∧
    ⟪gradient (meritFunction 2 1 lq2D_mu lq2D_f lq2D_h lq2D_ℓ lq2D_ℓT lq2D_xHat0 lq2D_uPast
        lq2D_yMeas lq2D_P lq2D_Q lq2D_R) lq2D_z0,
      stagewiseNewtonStep 2 1 lq2D_mu lq2D_f lq2D_h lq2D_ℓ lq2D_ℓT lq2D_xHat0 lq2D_uPast
        lq2D_yMeas lq2D_P lq2D_Q lq2D_R lq2D_z0⟫_ℝ < 0 :=
  ⟨inner_stagewiseNewtonStep_gradient_meritFunction (by norm_num : 1 ≤ 2) lq2D_mu
      lq2D_f lq2D_h lq2D_ℓ lq2D_ℓT lq2D_xHat0 lq2D_uPast lq2D_yMeas
      lq2D_P lq2D_P_symm lq2D_Q (fun j _ ↦ lq2D_Q_symm (j + 1)) lq2D_R (fun j _ ↦ lq2D_R_symm j)
      lq2D_z0
      (fun j _ ↦ (lq2D_f_contDiff j).contDiffAt)
      (fun j _ ↦ (lq2D_h_contDiff j).contDiffAt)
      (fun j _ ↦ (lq2D_ℓ_contDiff j).contDiffAt)
      lq2D_ℓT_contDiff.contDiffAt
      (lq2D_stagewiseNonsingular _ _),
    inner_stagewiseNewtonStep_gradient_meritFunction_lt_zero (by norm_num : 1 ≤ 2) lq2D_mu
      lq2D_f lq2D_h lq2D_ℓ lq2D_ℓT lq2D_xHat0 lq2D_uPast lq2D_yMeas
      lq2D_P lq2D_P_symm lq2D_Q (fun j _ ↦ lq2D_Q_symm (j + 1)) lq2D_R (fun j _ ↦ lq2D_R_symm j)
      lq2D_z0
      (fun j _ ↦ (lq2D_f_contDiff j).contDiffAt)
      (fun j _ ↦ (lq2D_h_contDiff j).contDiffAt)
      (fun j _ ↦ (lq2D_ℓ_contDiff j).contDiffAt)
      lq2D_ℓT_contDiff.contDiffAt
      (lq2D_stagewiseNonsingular _ _)
      lq2D_z0_not_stationary⟩

/-- **Certainty Equivalence Limit on `lq2D` (`method.tex:132`)**: as `μ → 0`, the Algorithm 1 step
at `lq2D_z0` converges to the decoupled `μ = 0` Kalman/LQR step. -/
theorem lq2D_certainty_equivalence :
    Tendsto
      (fun μ : ℝ ↦ stagewiseNewtonStep 2 1 μ lq2D_f lq2D_h lq2D_ℓ lq2D_ℓT lq2D_xHat0 lq2D_uPast
        lq2D_yMeas lq2D_P lq2D_Q lq2D_R lq2D_z0)
      (𝓝[≠] 0)
      (𝓝 (stagewiseNewtonStep 2 1 0 lq2D_f lq2D_h lq2D_ℓ lq2D_ℓT lq2D_xHat0 lq2D_uPast
        lq2D_yMeas lq2D_P lq2D_Q lq2D_R lq2D_z0)) := by
  refine tendsto_stagewiseNewtonStep_zero_of_affine (by norm_num : 1 ≤ 2)
    lq2D_f lq2D_h lq2D_ℓ lq2D_ℓT lq2D_xHat0 lq2D_uPast lq2D_yMeas
    lq2D_P lq2D_Q lq2D_R lq2D_z0
    (fun _ _ ↦ ⟨lq2D_A, lq2D_B, 0, fun x' u' ↦ by simp [lq2D_f]⟩)
    (fun _ _ ↦ ⟨lq2D_H, 0, fun x' ↦ by simp [lq2D_h]⟩)
    ?_ ?_ ?_ ?_
  · intro k hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · rw [pastStressForward_zero]; exact lq2D_P_isUnit
    · rw [pastStressForward_succ]
      dsimp only
      rw [pastStressForward_zero, pastStressStepCompute_def]
      dsimp only
      rw [lq2D_dynJacX, lq2D_measJacX, zero_smul, sub_zero, lq2D_P_inv]
      have hP1 : (1 - ((lq2D_Q 1 + lq2D_A * !![1, -1; -1, 2]⁻¹ * lq2D_Aᵀ) * lq2D_Hᵀ *
          (lq2D_R 1 + lq2D_H * (lq2D_Q 1 + lq2D_A * !![1, -1; -1, 2]⁻¹ * lq2D_Aᵀ) *
            lq2D_Hᵀ)⁻¹) * lq2D_H) *
          (lq2D_Q 1 + lq2D_A * !![1, -1; -1, 2]⁻¹ * lq2D_Aᵀ) =
          !![7 / 8, 3 / 8; 3 / 8, 7 / 8] := by
        rw [mat2_inv_eq !![1, -1; -1, 2] lq2D_P (by
          ext i j; fin_cases i <;> fin_cases j <;> simp [lq2D_P, Matrix.mul_apply] <;> norm_num)]
        have hS0 : lq2D_R 1 + lq2D_H * (lq2D_Q 1 + lq2D_A * lq2D_P * lq2D_Aᵀ) * lq2D_Hᵀ =
            !![8] := by
          ext i j; fin_cases i; fin_cases j
          simp only [lq2D_R, lq2D_H, lq2D_Q, lq2D_A, lq2D_P, Matrix.add_apply, Matrix.mul_apply,
            Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
          norm_num
        rw [hS0, mat1_inv_eq 8 (1 / 8) (by norm_num)]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [lq2D_Q, lq2D_A, lq2D_P, lq2D_H, Matrix.add_apply, Matrix.sub_apply,
            Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
            Fin.sum_univ_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
      rw [hP1]; exact mat2_isUnit _ (by norm_num)
  · intro k hk
    obtain rfl := Nat.lt_one_iff.mp hk
    dsimp only
    rw [pastStressForward_zero, pastStressStepCompute_def]
    dsimp only
    rw [lq2D_dynJacX, lq2D_P_inv, lq2D_Q_inv, zero_smul, sub_zero]
    have hE0 : !![(1 : ℝ), -1; -1, 2] + lq2D_Aᵀ * !![1, -1; -1, 2] * lq2D_A =
        !![2, -1; -1, 3] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [lq2D_A, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one] <;> norm_num
    rw [hE0]; exact mat2_isUnit _ (by norm_num)
  · intro k hk
    obtain rfl := Nat.lt_one_iff.mp hk
    dsimp only
    rw [pastStressForward_zero, pastStressStepCompute_def]
    dsimp only
    rw [lq2D_dynJacX, lq2D_measJacX, zero_smul, sub_zero, lq2D_P_inv,
      mat2_inv_eq !![1, -1; -1, 2] lq2D_P
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [lq2D_P, Matrix.mul_apply] <;> norm_num)]
    have hS0 : lq2D_R 1 + lq2D_H * (lq2D_Q 1 + lq2D_A * lq2D_P * lq2D_Aᵀ) * lq2D_Hᵀ = !![8] := by
      ext i j; fin_cases i; fin_cases j
      simp only [lq2D_R, lq2D_H, lq2D_Q, lq2D_A, lq2D_P, Matrix.add_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [hS0]; exact mat1_isUnit 8 (by norm_num)
  · intro k h1 hk2
    obtain rfl : k = 1 := by omega
    dsimp only
    rw [futureStressBackward_def, futureStressValue_at_T, futureStressStepCompute_def]
    dsimp only
    rw [lq2D_dynJacU, lq2D_augCostHessUU, zero_smul, sub_zero, inv_one, Matrix.mul_one]
    have hterm : termHessXX lq2D_ℓT
        ((fun j ↦ if hj : j < 3 then unpackState lq2D_z0 ⟨j, hj⟩ else 0) 2) = lq2D_Lx := by
      rw [termHessXX_def]; exact selfHess_halfQuad lq2D_Lx lq2D_Lx_symm _
    rw [hterm]
    have hQuu0 : lq2D_Lu + lq2D_Bᵀ * lq2D_Lx * lq2D_B = !![37 / 4] := by
      ext i j; fin_cases i; fin_cases j
      simp only [lq2D_Lu, lq2D_B, lq2D_Lx, Matrix.add_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [hQuu0]; exact mat1_isUnit (37 / 4) (by norm_num)

private lemma lq2D_trajObjective_eval (x : Fin 3 → Fin 2 → ℝ) (u : Fin 1 → Fin 1 → ℝ) :
    trajObjective 2 1 lq2D_mu lq2D_f lq2D_h lq2D_ℓ lq2D_ℓT lq2D_xHat0 lq2D_uPast lq2D_yMeas
      lq2D_P lq2D_Q lq2D_R (packTraj (T := 2) (t := 1) x u) =
      (1 / 8 : ℝ) * ((x 0 0) ^ 2 + (x 0 1) ^ 2 + (x 1 0) ^ 2 + (x 1 1) ^ 2 +
          (x 2 0) ^ 2 + (x 2 1) ^ 2) +
        (9 / 2 : ℝ) * (u 0 0) ^ 2 -
        2 * ((x 0 0 - 77678) ^ 2 - 2 * (x 0 0 - 77678) * (x 0 1 - 55519) +
          2 * (x 0 1 - 55519) ^ 2) -
        2 * (-1082801 / 16 - x 1 0) ^ 2 -
        2 * ((x 1 0 - x 0 0 - x 0 1) ^ 2 -
          2 * (x 1 0 - x 0 0 - x 0 1) * (x 1 1 - x 0 1) +
          2 * (x 1 1 - x 0 1) ^ 2) -
        2 * ((x 2 0 - x 1 0 - x 1 1) ^ 2 -
          2 * (x 2 0 - x 1 0 - x 1 1) * (x 2 1 - x 1 1 - u 0 0) +
          2 * (x 2 1 - x 1 1 - u 0 0) ^ 2) := by
  have hx : ∀ k : Fin (2 + 1), unpackState (packTraj (T := 2) (t := 1) x u) k = x k :=
    unpackState_packTraj (T := 2) (t := 1) x u
  have hx0 : unpackState (packTraj (T := 2) (t := 1) x u) ⟨0, by norm_num⟩ = x 0 := hx 0
  have hx1 : unpackState (packTraj (T := 2) (t := 1) x u) ⟨1, by norm_num⟩ = x 1 := hx 1
  have hx2 : unpackState (packTraj (T := 2) (t := 1) x u) ⟨2, by norm_num⟩ = x 2 := hx 2
  have hu0 : combineControl 1 lq2D_uPast (fun j ↦ if hj : j - 1 < 2 - 1 then
      unpackControl (packTraj (T := 2) (t := 1) x u) ⟨j - 1, hj⟩ else 0) 0 = 0 := by
    rw [combineControl_of_lt (by norm_num)]; simp [lq2D_uPast]
  have hu1 : combineControl 1 lq2D_uPast (fun j ↦ if hj : j - 1 < 2 - 1 then
      unpackControl (packTraj (T := 2) (t := 1) x u) ⟨j - 1, hj⟩ else 0) 1 = u 0 := by
    rw [combineControl_of_le (le_refl 1), dite_eq_left (by norm_num : 1 - 1 < 2 - 1)]
    exact unpackControl_packTraj (T := 2) (t := 1) x u ⟨0, by norm_num⟩
  rw [trajObjective_def, unconstrainedObjective_def]
  dsimp only
  rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
  have hIcc : (Finset.Icc 1 1 : Finset ℕ) = {1} := by decide
  rw [hIcc, Finset.sum_singleton, dite_eq_left (by norm_num), dite_eq_left (by norm_num),
    dite_eq_left (by norm_num), hx0, hx1, hx2, hu0, hu1, lq2D_P_inv, lq2D_R_inv]
  simp only [lq2D_ℓ, lq2D_ℓT, lq2D_f, lq2D_h, lq2D_Lx, lq2D_Lu, lq2D_A, lq2D_B, lq2D_H,
    lq2D_xHat0, lq2D_yMeas, lq2D_mu, lq2D_Q_inv, dotProduct, mulVec, Pi.sub_apply, Pi.add_apply,
    Pi.zero_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **Local Nash Equilibrium Witness (`eq:saddlepoint`)**: `lq2D_zStar` is a saddle point
(`J(x, u*) ≤ J(x*, u*) ≤ J(x*, u)`), verified globally (hence locally with `δ = 1`) via an exact
positive-definite `LDLᵀ` factorization of `-H_x`. -/
theorem lq2D_isLocalNashEquilibrium :
    IsLocalNashEquilibrium 2 1 lq2D_mu lq2D_f lq2D_h lq2D_ℓ lq2D_ℓT lq2D_xHat0 lq2D_uPast
      lq2D_yMeas lq2D_P lq2D_Q lq2D_R lq2D_zStar := by
  refine ⟨1, one_pos, fun x _ ↦ ?_, fun u _ ↦ ?_⟩
  · have hzStar : lq2D_zStar =
        packTraj ![![0, 0], ![-55519, -33360], ![-104528, -41328]] lq2D_pu := rfl
    have huStar : unpackControl lq2D_zStar = lq2D_pu := by
      ext m i; rw [hzStar, unpackControl_packTraj]
    rw [huStar, lq2D_trajObjective_eval, hzStar, lq2D_trajObjective_eval]
    set dx00 : ℝ := x 0 0 - 0
    set dx01 : ℝ := x 0 1 - 0
    set dx10 : ℝ := x 1 0 - (-55519)
    set dx11 : ℝ := x 1 1 - (-33360)
    set dx20 : ℝ := x 2 0 - (-104528)
    set dx21 : ℝ := x 2 1 - (-41328)
    have hx00 : x 0 0 = dx00 := by simp [dx00]
    have hx01 : x 0 1 = dx01 := by simp [dx01]
    have hx10 : x 1 0 = dx10 - 55519 := by dsimp [dx10]; ring
    have hx11 : x 1 1 = dx11 - 33360 := by dsimp [dx11]; ring
    have hx20 : x 2 0 = dx20 - 104528 := by dsimp [dx20]; ring
    have hx21 : x 2 1 = dx21 - 41328 := by dsimp [dx21]; ring
    rw [hx00, hx01, hx10, hx11, hx20, hx21]
    let s0 : ℝ := dx00 - (16 / 31 : ℝ) * dx01 - (16 / 31 : ℝ) * dx10 + (16 / 31 : ℝ) * dx11
    let s1 : ℝ := dx01 - (256 / 1201 : ℝ) * dx10 - (240 / 1201 : ℝ) * dx11
    let s2 : ℝ := dx10 - (16 / 63 : ℝ) * dx11 - (19216 / 44415 : ℝ) * dx20 +
      (19216 / 44415 : ℝ) * dx21
    let s3 : ℝ := dx11 - (256 / 2193 : ℝ) * dx20 - (752 / 2193 : ℝ) * dx21
    let s4 : ℝ := dx20 - (16188944 / 11755199 : ℝ) * dx21
    let s5 : ℝ := dx21
    have hquad_nonneg : 0 ≤ (1 / 2 : ℝ) *
        ((31 / 4 : ℝ) * s0 ^ 2 + (1201 / 124 : ℝ) * s1 ^ 2 + (44415 / 4804 : ℝ) * s2 ^ 2 +
          (731 / 84 : ℝ) * s3 ^ 2 + (11755199 / 6184260 : ℝ) * s4 ^ 2 +
          (65406497 / 47020796 : ℝ) * s5 ^ 2) := by positivity
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, lq2D_pu]
    have hid :
        ((1 / 8 : ℝ) * (dx00 ^ 2 + dx01 ^ 2 + (dx10 - 55519) ^ 2 + (dx11 - 33360) ^ 2 +
            (dx20 - 104528) ^ 2 + (dx21 - 41328) ^ 2) +
          (9 / 2 : ℝ) * (1148 : ℝ) ^ 2 -
          2 * ((dx00 - 77678) ^ 2 - 2 * (dx00 - 77678) * (dx01 - 55519) +
            2 * (dx01 - 55519) ^ 2) -
          2 * (-1082801 / 16 - (dx10 - 55519)) ^ 2 -
          2 * ((dx10 - 55519 - dx00 - dx01) ^ 2 -
            2 * (dx10 - 55519 - dx00 - dx01) * (dx11 - 33360 - dx01) +
            2 * (dx11 - 33360 - dx01) ^ 2) -
          2 * ((dx20 - 104528 - (dx10 - 55519) - (dx11 - 33360)) ^ 2 -
            2 * (dx20 - 104528 - (dx10 - 55519) - (dx11 - 33360)) *
              (dx21 - 41328 - (dx11 - 33360) - 1148) +
            2 * (dx21 - 41328 - (dx11 - 33360) - 1148) ^ 2)) -
        ((1 / 8 : ℝ) * ((0 : ℝ) ^ 2 + 0 ^ 2 + (-55519) ^ 2 + (-33360) ^ 2 +
            (-104528) ^ 2 + (-41328) ^ 2) +
          (9 / 2 : ℝ) * (1148 : ℝ) ^ 2 -
          2 * ((0 - 77678) ^ 2 - 2 * (0 - 77678) * (0 - 55519) + 2 * (0 - 55519) ^ 2) -
          2 * (-1082801 / 16 - (-55519)) ^ 2 -
          2 * ((-55519 - 0 - 0) ^ 2 - 2 * (-55519 - 0 - 0) * (-33360 - 0) +
            2 * (-33360 - 0) ^ 2) -
          2 * ((-104528 - (-55519) - (-33360)) ^ 2 -
            2 * (-104528 - (-55519) - (-33360)) * (-41328 - (-33360) - 1148) +
            2 * (-41328 - (-33360) - 1148) ^ 2)) =
        -((1 / 2 : ℝ) *
          ((31 / 4 : ℝ) * s0 ^ 2 + (1201 / 124 : ℝ) * s1 ^ 2 + (44415 / 4804 : ℝ) * s2 ^ 2 +
            (731 / 84 : ℝ) * s3 ^ 2 + (11755199 / 6184260 : ℝ) * s4 ^ 2 +
            (65406497 / 47020796 : ℝ) * s5 ^ 2)) := by
      dsimp [s0, s1, s2, s3, s4, s5]; ring
    linarith
  · have hzStar : lq2D_zStar =
        packTraj ![![0, 0], ![-55519, -33360], ![-104528, -41328]] lq2D_pu := rfl
    have hxStar : unpackState lq2D_zStar =
        ![![0, 0], ![-55519, -33360], ![-104528, -41328]] := by
      ext k i; rw [hzStar, unpackState_packTraj]
    rw [hxStar, lq2D_trajObjective_eval, hzStar, lq2D_trajObjective_eval]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, lq2D_pu]
    have hid :
        ((1 / 8 : ℝ) * (0 ^ 2 + 0 ^ 2 + (-55519) ^ 2 + (-33360) ^ 2 +
            (-104528) ^ 2 + (-41328) ^ 2) +
          (9 / 2 : ℝ) * (u 0 0) ^ 2 -
          2 * ((0 - 77678) ^ 2 - 2 * (0 - 77678) * (0 - 55519) + 2 * (0 - 55519) ^ 2) -
          2 * (-1082801 / 16 - (-55519)) ^ 2 -
          2 * ((-55519 - 0 - 0) ^ 2 - 2 * (-55519 - 0 - 0) * (-33360 - 0) +
            2 * (-33360 - 0) ^ 2) -
          2 * ((-104528 - (-55519) - (-33360)) ^ 2 -
            2 * (-104528 - (-55519) - (-33360)) * (-41328 - (-33360) - u 0 0) +
            2 * (-41328 - (-33360) - u 0 0) ^ 2)) -
        ((1 / 8 : ℝ) * (0 ^ 2 + 0 ^ 2 + (-55519) ^ 2 + (-33360) ^ 2 +
            (-104528) ^ 2 + (-41328) ^ 2) +
          (9 / 2 : ℝ) * (1148 : ℝ) ^ 2 -
          2 * ((0 - 77678) ^ 2 - 2 * (0 - 77678) * (0 - 55519) + 2 * (0 - 55519) ^ 2) -
          2 * (-1082801 / 16 - (-55519)) ^ 2 -
          2 * ((-55519 - 0 - 0) ^ 2 - 2 * (-55519 - 0 - 0) * (-33360 - 0) +
            2 * (-33360 - 0) ^ 2) -
          2 * ((-104528 - (-55519) - (-33360)) ^ 2 -
            2 * (-104528 - (-55519) - (-33360)) * (-41328 - (-33360) - 1148) +
            2 * (-41328 - (-33360) - 1148) ^ 2)) =
        (1 / 2 : ℝ) * (u 0 0 - 1148) ^ 2 := by ring
    have hsq : 0 ≤ (1 / 2 : ℝ) * (u 0 0 - 1148) ^ 2 := by positivity
    simpa [sub_nonneg] using hsq.trans_eq hid.symm

end NonCoop2DWitness

end Papers.arxiv_2206_11341
