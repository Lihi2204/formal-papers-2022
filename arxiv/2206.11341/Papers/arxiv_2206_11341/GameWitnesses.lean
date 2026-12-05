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

public import Papers.arxiv_2206_11341.NonCoopWitness
public import Papers.arxiv_2206_11341.Convergence
public import Papers.arxiv_2206_11341.Cooperative

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dynamic Game Cooperative Convex Witness (`T = 2, t = 1, μ = -1`)

Provides a concrete, non-degenerate finite-horizon dynamic game witness (`lqCoop_*`) in the
cooperative convex regime (`μ = -1 < 0`, `T = 2, t = 1, nx = ny = nu = 1`) instantiating the
convexity, global optimality, direct cost descent, and Weak-Wolfe / local quadratic convergence
theorems of Armand Jordana, Bilal Hammoud, Justin Carpentier, and Ludovic Righetti,
*Stagewise Newton Method for Dynamic Game Control with Imperfect State Observation*
(`arXiv:2206.11341v1`) (re-exporting the non-cooperative 2D witness from `NonCoopWitness.lean`):

- Verifies `AffineQuadraticGame` (`lqCoop_affineQuadratic`), global `StagewiseNonsingular`
  (`lqCoop_stagewiseNonsingular`), joint convexity via `convexOn_trajObjective_cooperative`
  (`lqCoop_convexOn`), global optimality of `lqCoop_zStar` (`lqCoop_zStar_isGlobalMin`), strict
  direct cost descent (`lqCoop_direct_descent`), global weak-Wolfe convergence for damped
  Algorithm 1 iterates with `α = 1 / 2` (`lqCoop_global_weakWolfe_convergence`), and local
  quadratic convergence (`lqCoop_local_quadratic_convergence`).

## Main declarations

- `Papers.arxiv_2206_11341.lqCoop_affineQuadratic`,
  `Papers.arxiv_2206_11341.lqCoop_stagewiseNonsingular`,
  `Papers.arxiv_2206_11341.lqCoop_convexOn`,
  `Papers.arxiv_2206_11341.lqCoop_zStar_isGlobalMin`,
  `Papers.arxiv_2206_11341.lqCoop_direct_descent`,
  `Papers.arxiv_2206_11341.lqCoop_global_weakWolfe_convergence`,
  `Papers.arxiv_2206_11341.lqCoop_local_quadratic_convergence`.
-/

public section

open Filter Finset Matrix Set
open scoped Gradient InnerProductSpace Matrix RealInnerProductSpace Topology ContDiff

namespace Papers.arxiv_2206_11341

section CooperativeWitness

private lemma mat1_isUnit' (c : ℝ) (hc : c ≠ 0) :
    IsUnit (!![c] : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]
  exact isUnit_iff_ne_zero.mpr hc

private lemma mat1_inv_eq' (c d : ℝ) (h : c * d = 1) :
    (!![c] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![d] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, h]

private noncomputable def linCLM' {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℝ) :
    (Fin p → ℝ) →L[ℝ] (Fin q → ℝ) :=
  LinearMap.toContinuousLinearMap M.mulVecLin

private lemma hasFDerivAt_mulVec_const' {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℝ)
    (b : Fin q → ℝ) (x : Fin p → ℝ) :
    HasFDerivAt (fun y : Fin p → ℝ ↦ M *ᵥ y + b) (linCLM' M) x :=
  (linCLM' M).hasFDerivAt.add_const b

private lemma vecJac_mulVec_const' {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℝ)
    (b : Fin q → ℝ) (x : Fin p → ℝ) :
    vecJac (fun y : Fin p → ℝ ↦ M *ᵥ y + b) x = M := by
  ext i j
  rw [vecJac_def, stdMatrix_def, Matrix.of_apply, (hasFDerivAt_mulVec_const' M b x).fderiv]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, linCLM']

private lemma sndFDeriv_mulVec_const_eq_zero' {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℝ)
    (b : Fin q → ℝ) (x v w : Fin p → ℝ) :
    fderiv ℝ (fun y₁ ↦ fderiv ℝ (fun y₂ : Fin p → ℝ ↦ M *ᵥ y₂ + b) y₁ w) x v = 0 := by
  have h1 : (fun y₁ : Fin p → ℝ ↦ fderiv ℝ (fun y₂ : Fin p → ℝ ↦ M *ᵥ y₂ + b) y₁ w) =
      fun _ ↦ M *ᵥ w := by
    ext y₁; rw [(hasFDerivAt_mulVec_const' M b y₁).fderiv]; rfl
  rw [h1, fderiv_const_apply]; simp

private noncomputable def dotCLM' {n : ℕ} (v : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ v ⬝ᵥ w
      map_add' := fun w₁ w₂ ↦ dotProduct_add v w₁ w₂
      map_smul' := fun c w ↦ by simp [dotProduct_smul] }

@[simp]
private lemma dotCLM'_apply {n : ℕ} (v w : Fin n → ℝ) : dotCLM' v w = v ⬝ᵥ w := rfl

private lemma hasFDerivAt_halfQuad' {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm)
    (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (M *ᵥ y))) (dotCLM' (M *ᵥ x)) x := by
  have hcoord : ∀ i : Fin n, HasFDerivAt (fun y : Fin n → ℝ ↦ y i)
      (dotCLM' (Pi.single i 1)) x := fun i ↦ by
    have heq : (fun y : Fin n → ℝ ↦ y i) = fun y ↦ dotCLM' (Pi.single i 1) y := by
      ext y; simp [dotProduct, Pi.single_apply]
    rw [heq]; exact (dotCLM' (Pi.single i 1)).hasFDerivAt
  have hrow : ∀ i : Fin n, HasFDerivAt (fun y : Fin n → ℝ ↦ (M *ᵥ y) i)
      (dotCLM' (M.row i)) x := fun i ↦ (dotCLM' (M.row i)).hasFDerivAt
  have hsum : HasFDerivAt (fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i * (M *ᵥ y) i)
      (∑ i : Fin n, (x i • dotCLM' (M.row i) + (M *ᵥ x) i • dotCLM' (Pi.single i 1))) x :=
    HasFDerivAt.fun_sum fun i _ ↦ (hcoord i).mul (hrow i)
  have hscaled := hsum.const_mul (1 / 2 : ℝ)
  have hfun : (fun y : Fin n → ℝ ↦ (1 / 2 : ℝ) * ∑ i : Fin n, y i * (M *ᵥ y) i) =
      fun y : Fin n → ℝ ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (M *ᵥ y)) := rfl
  rw [hfun] at hscaled
  refine hscaled.congr_fderiv ?_
  ext v
  simp only [smul_apply, sum_apply, add_apply, dotCLM'_apply, smul_eq_mul, dotProduct, mulVec,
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

private lemma vecGrad_halfQuad' {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm)
    (x : Fin n → ℝ) :
    vecGrad (fun y : Fin n → ℝ ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (M *ᵥ y))) x = M *ᵥ x := by
  ext i; rw [vecGrad_def, (hasFDerivAt_halfQuad' M hM x).fderiv]
  simp [dotProduct, Pi.single_apply]

private lemma selfHess_halfQuad' {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm)
    (x : Fin n → ℝ) :
    selfHess (fun y : Fin n → ℝ ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (M *ᵥ y))) x = M := by
  ext a b; rw [selfHess_def, Matrix.of_apply]
  have h1 : (fun y : Fin n → ℝ ↦
      fderiv ℝ (fun z : Fin n → ℝ ↦ (1 / 2 : ℝ) * (z ⬝ᵥ (M *ᵥ z))) y (Pi.single b 1)) =
      fun y ↦ dotCLM' (M.row b) y := by
    ext y; rw [(hasFDerivAt_halfQuad' M hM y).fderiv]; simp [dotProduct, mulVec, Pi.single_apply]
  rw [h1, (dotCLM' (M.row b)).hasFDerivAt.fderiv]
  simp only [dotCLM'_apply, dotProduct, Matrix.row_apply, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact (hM.apply b a).symm

private lemma crossHess_separable_zero' {p q : ℕ}
    (g₁ : (Fin p → ℝ) → ℝ) (g₂ : (Fin q → ℝ) → ℝ) (x : Fin p → ℝ) (u : Fin q → ℝ) :
    crossHess (fun y z ↦ g₁ y + g₂ z) x u = 0 := by
  ext a b; rw [crossHess_def, Matrix.of_apply]
  have h1 : (fun y : Fin p → ℝ ↦ fderiv ℝ (fun z : Fin q → ℝ ↦ g₁ y + g₂ z) u (Pi.single b 1)) =
      fun _ ↦ fderiv ℝ g₂ u (Pi.single b 1) :=
    funext fun y ↦ by rw [fderiv_const_add (g₁ y)]
  rw [h1, fderiv_const_apply]; simp

private lemma eq_of_unpack {T t nx nu : ℕ} {a b : TrajectoryVec T t nx nu}
    (hx : unpackState a = unpackState b) (hu : unpackControl a = unpackControl b) : a = b := by
  rw [← packTraj_unpack a, ← packTraj_unpack b, hx, hu]

/-- Risk-sensitivity parameter `μ = -1 < 0` for the cooperative convex witness. -/
def lqCoop_mu : ℝ := -1

/-- State transition matrix `A = [[2]]`. -/
def lqCoop_A : Matrix (Fin 1) (Fin 1) ℝ := !![2]

/-- Control matrix `B = [[1]]`. -/
def lqCoop_B : Matrix (Fin 1) (Fin 1) ℝ := !![1]

/-- Measurement matrix `H = [[1]]`. -/
def lqCoop_H : Matrix (Fin 1) (Fin 1) ℝ := !![1]

/-- Prior covariance `P = I_1`. -/
def lqCoop_P : Matrix (Fin 1) (Fin 1) ℝ := !![1]

/-- Process noise covariance `Q_k = I_1`. -/
def lqCoop_Q : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ !![1]

/-- Measurement noise covariance `R_k = I_1`. -/
def lqCoop_R : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ !![1]

/-- Linear dynamics `f_k(x, u) = 2 x + u` for the cooperative witness. -/
def lqCoop_f : ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
  fun _ x u ↦ lqCoop_A *ᵥ x + lqCoop_B *ᵥ u

/-- Linear observation map `h_k(x) = x` for the cooperative witness. -/
def lqCoop_h : ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ x ↦ lqCoop_H *ᵥ x

/-- Strictly convex quadratic stage cost `ℓ_k(x, u) = (1 / 2) (‖x‖^2 + ‖u‖^2)`. -/
noncomputable def lqCoop_ℓ : ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ :=
  fun _ x u ↦ (1 / 2 : ℝ) * (x ⬝ᵥ x) + (1 / 2 : ℝ) * (u ⬝ᵥ u)

/-- Strictly convex quadratic terminal cost `ℓ_T(x) = (1 / 2) ‖x‖^2`. -/
noncomputable def lqCoop_ℓT : (Fin 1 → ℝ) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x ⬝ᵥ x)

/-- Prior mean `\hat{x}_0 = (6)` for the cooperative witness. -/
def lqCoop_xHat0 : Fin 1 → ℝ := ![6]

/-- Measurement `y_1 = (9)` for the cooperative witness. -/
def lqCoop_yMeas : ℕ → (Fin 1 → ℝ) := fun _ ↦ ![9]

/-- Past control `u_{past} = 0` for the cooperative witness. -/
def lqCoop_uPast : ℕ → (Fin 1 → ℝ) := fun _ ↦ ![0]

/-- Zero starting trajectory `z_0 = 0 ∈ TrajectoryVec 2 1 1 1`. -/
noncomputable def lqCoop_z0 : TrajectoryVec 2 1 1 1 := packTraj 0 0

/-- Unique global minimizer `z_* = (x_0=2, x_1=3, x_2=2, u_1=-2)` of the cooperative game. -/
noncomputable def lqCoop_zStar : TrajectoryVec 2 1 1 1 :=
  packTraj ![![2], ![3], ![2]] ![![-2]]

private lemma lqCoop_P_eq_one : lqCoop_P = 1 := by ext i j; fin_cases i; fin_cases j; rfl
private lemma lqCoop_Q_eq_one (j : ℕ) : lqCoop_Q j = 1 := lqCoop_P_eq_one
private lemma lqCoop_R_eq_one (j : ℕ) : lqCoop_R j = 1 := lqCoop_P_eq_one

private lemma lqCoop_f_contDiff (k : ℕ) :
    ContDiff ℝ 3 (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ lqCoop_f k q.1 q.2) := by
  have h1 : ContDiff ℝ 3 (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ lqCoop_A *ᵥ q.1) :=
    ((linCLM' lqCoop_A).comp (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))).contDiff.of_le
      le_top
  have h2 : ContDiff ℝ 3 (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ lqCoop_B *ᵥ q.2) :=
    ((linCLM' lqCoop_B).comp (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))).contDiff.of_le
      le_top
  exact h1.add h2

private lemma lqCoop_h_contDiff (k : ℕ) : ContDiff ℝ 3 (lqCoop_h k) :=
  (linCLM' lqCoop_H).contDiff.of_le le_top

private lemma lqCoop_ℓT_contDiff : ContDiff ℝ 3 lqCoop_ℓT := by
  have heq : lqCoop_ℓT = fun x : Fin 1 → ℝ ↦ (1 / 2 : ℝ) * (x 0 * x 0) := by
    ext x; simp [lqCoop_ℓT, dotProduct]
  rw [heq]
  exact contDiff_const.mul ((contDiff_pi.mp contDiff_id 0).mul (contDiff_pi.mp contDiff_id 0))

private lemma lqCoop_ℓ_contDiff (k : ℕ) :
    ContDiff ℝ 3 (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ lqCoop_ℓ k q.1 q.2) := by
  have heq : (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ lqCoop_ℓ k q.1 q.2) =
      fun q ↦ (1 / 2 : ℝ) * (q.1 0 * q.1 0) + (1 / 2 : ℝ) * (q.2 0 * q.2 0) := by
    ext q; simp [lqCoop_ℓ, dotProduct]
  rw [heq]
  exact (contDiff_const.mul
    (((contDiff_pi.mp contDiff_id 0).comp contDiff_fst).mul
      ((contDiff_pi.mp contDiff_id 0).comp contDiff_fst))).add
    (contDiff_const.mul
      (((contDiff_pi.mp contDiff_id 0).comp contDiff_snd).mul
        ((contDiff_pi.mp contDiff_id 0).comp contDiff_snd)))

private lemma lqCoop_dynJacX (x u : ℕ → Fin 1 → ℝ) (k : ℕ) :
    dynJacX lqCoop_f x u k = lqCoop_A := by
  rw [dynJacX_def]
  have hf : (fun y ↦ lqCoop_f k y (u k)) = fun y ↦ lqCoop_A *ᵥ y + lqCoop_B *ᵥ u k := rfl
  rw [hf, vecJac_mulVec_const']

private lemma lqCoop_dynJacU (x u : ℕ → Fin 1 → ℝ) (k : ℕ) :
    dynJacU lqCoop_f x u k = lqCoop_B := by
  rw [dynJacU_def]
  have hf : (fun v ↦ lqCoop_f k (x k) v) = fun v ↦ lqCoop_B *ᵥ v + lqCoop_A *ᵥ x k :=
    funext fun v ↦ add_comm _ _
  rw [hf, vecJac_mulVec_const']

private lemma lqCoop_measJacX (x : ℕ → Fin 1 → ℝ) (k : ℕ) :
    measJacX lqCoop_h x k = lqCoop_H := by
  rw [measJacX_def]
  have hh : lqCoop_h k = fun y ↦ lqCoop_H *ᵥ y + (0 : Fin 1 → ℝ) :=
    funext fun y ↦ (add_zero (lqCoop_H *ᵥ y)).symm
  rw [hh, vecJac_mulVec_const']

private lemma lqCoop_augCostHessXX (t : ℕ) (μ : ℝ) (x u : ℕ → Fin 1 → ℝ) (k : ℕ) :
    augCostHessXX t μ lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_yMeas lqCoop_Q lqCoop_R x u k = 1 := by
  rw [augCostHessXX_def]
  have hlxx : selfHess (fun y ↦ lqCoop_ℓ k y (u k)) (x k) = 1 := by
    have heq : (fun y ↦ lqCoop_ℓ k y (u k)) =
        fun y ↦ (1 / 2 : ℝ) * (y ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ y)) +
          (1 / 2 : ℝ) * (u k ⬝ᵥ u k) := by
      ext y; simp [lqCoop_ℓ]
    rw [heq]
    ext a b; rw [selfHess_def, Matrix.of_apply]
    have h1 : (fun y ↦ fderiv ℝ (fun z ↦
        (1 / 2 : ℝ) * (z ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ z)) +
          (1 / 2 : ℝ) * (u k ⬝ᵥ u k)) y (Pi.single b 1)) =
        fun y ↦ dotCLM' ((1 : Matrix (Fin 1) (Fin 1) ℝ).row b) y := by
      ext y
      rw [((hasFDerivAt_halfQuad' 1 isSymm_one y).add_const _).fderiv]
      fin_cases b
      simp [dotProduct, Pi.single_apply]
    rw [h1, (dotCLM' _).hasFDerivAt.fderiv]
    fin_cases a; fin_cases b; simp [dotProduct]
  have hf0 : (Matrix.of fun a b ↦ μ⁻¹ * (stateDefect lqCoop_f x u k ⬝ᵥ ((lqCoop_Q (k + 1))⁻¹ *ᵥ
      fderiv ℝ (fun z₁ ↦ fderiv ℝ (fun z₂ ↦ lqCoop_f k z₂ (u k)) z₁ (Pi.single b 1)) (x k)
        (Pi.single a 1)))) = 0 := by
    ext a b; dsimp only [Matrix.of_apply]
    have hfun : (fun z₂ ↦ lqCoop_f k z₂ (u k)) = fun z₂ ↦ lqCoop_A *ᵥ z₂ + lqCoop_B *ᵥ u k := rfl
    rw [hfun, sndFDeriv_mulVec_const_eq_zero']; simp
  have hh0 : (if 1 ≤ k ∧ k ≤ t then
      Matrix.of fun a b ↦ μ⁻¹ * (measDefect lqCoop_h lqCoop_yMeas x k ⬝ᵥ ((lqCoop_R k)⁻¹ *ᵥ
        fderiv ℝ (fun z₁ ↦ fderiv ℝ (lqCoop_h k) z₁ (Pi.single b 1)) (x k) (Pi.single a 1)))
      else 0) = 0 := by
    split_ifs
    · ext a b; dsimp only [Matrix.of_apply]
      have hfun : lqCoop_h k = fun z₂ ↦ lqCoop_H *ᵥ z₂ + (0 : Fin 1 → ℝ) :=
        funext fun z ↦ (add_zero (lqCoop_H *ᵥ z)).symm
      rw [hfun, sndFDeriv_mulVec_const_eq_zero']; simp
    · rfl
  rw [hlxx, hf0, hh0, add_zero, add_zero]

private lemma lqCoop_augCostHessUU (μ : ℝ) (x u : ℕ → Fin 1 → ℝ) (k : ℕ) :
    augCostHessUU μ lqCoop_f lqCoop_ℓ lqCoop_Q x u k = 1 := by
  rw [augCostHessUU_def]
  have hluu : selfHess (fun v ↦ lqCoop_ℓ k (x k) v) (u k) = 1 := by
    have heq : (fun v ↦ lqCoop_ℓ k (x k) v) =
        fun v ↦ (1 / 2 : ℝ) * (v ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ v)) +
          (1 / 2 : ℝ) * (x k ⬝ᵥ x k) := by
      ext v; simp [lqCoop_ℓ]; ring
    rw [heq]
    ext a b; rw [selfHess_def, Matrix.of_apply]
    have h1 : (fun v ↦ fderiv ℝ (fun z ↦
        (1 / 2 : ℝ) * (z ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ z)) +
          (1 / 2 : ℝ) * (x k ⬝ᵥ x k)) v (Pi.single b 1)) =
        fun v ↦ dotCLM' ((1 : Matrix (Fin 1) (Fin 1) ℝ).row b) v := by
      ext v
      rw [((hasFDerivAt_halfQuad' 1 isSymm_one v).add_const _).fderiv]
      fin_cases b
      simp [dotProduct, Pi.single_apply]
    rw [h1, (dotCLM' _).hasFDerivAt.fderiv]
    fin_cases a; fin_cases b; simp [dotProduct]
  have hf0 : (Matrix.of fun a b ↦ μ⁻¹ * (stateDefect lqCoop_f x u k ⬝ᵥ ((lqCoop_Q (k + 1))⁻¹ *ᵥ
      fderiv ℝ (fun v₁ ↦ fderiv ℝ (fun v₂ ↦ lqCoop_f k (x k) v₂) v₁ (Pi.single b 1)) (u k)
        (Pi.single a 1)))) = 0 := by
    ext a b; dsimp only [Matrix.of_apply]
    have hfun : (fun v₂ ↦ lqCoop_f k (x k) v₂) = fun v₂ ↦ lqCoop_B *ᵥ v₂ + lqCoop_A *ᵥ x k :=
      funext fun v₂ ↦ add_comm _ _
    rw [hfun, sndFDeriv_mulVec_const_eq_zero']; simp
  rw [hluu, hf0, add_zero]

private lemma lqCoop_augCostHessXU (μ : ℝ) (x u : ℕ → Fin 1 → ℝ) (k : ℕ) :
    augCostHessXU μ lqCoop_f lqCoop_ℓ lqCoop_Q x u k = 0 := by
  rw [augCostHessXU_def]
  have h0 : crossHess (lqCoop_ℓ k) (x k) (u k) = 0 :=
    crossHess_separable_zero' (fun y ↦ (1 / 2 : ℝ) * (y ⬝ᵥ y))
      (fun v ↦ (1 / 2 : ℝ) * (v ⬝ᵥ v)) (x k) (u k)
  have hf0 : (Matrix.of fun a b ↦ μ⁻¹ * (stateDefect lqCoop_f x u k ⬝ᵥ
      ((lqCoop_Q (k + 1))⁻¹ *ᵥ vecTensor2 (lqCoop_f k) (x k) (u k) a b))) = 0 := by
    ext a b; dsimp only [Matrix.of_apply]; rw [vecTensor2_def]
    have h1 : ∀ z₁, fderiv ℝ (fun z₂ ↦ lqCoop_f k z₁ z₂) (u k) (Pi.single b 1) =
        lqCoop_B *ᵥ Pi.single b 1 := fun z₁ ↦ by
      have hfun : (fun z₂ ↦ lqCoop_f k z₁ z₂) = fun z₂ ↦ lqCoop_B *ᵥ z₂ + lqCoop_A *ᵥ z₁ :=
        funext fun z₂ ↦ add_comm _ _
      rw [hfun, (hasFDerivAt_mulVec_const' lqCoop_B (lqCoop_A *ᵥ z₁) (u k)).fderiv]; rfl
    simp_rw [h1]; simp
  rw [h0, hf0, add_zero]

private lemma lqCoop_augCostHessUX (μ : ℝ) (x u : ℕ → Fin 1 → ℝ) (k : ℕ) :
    augCostHessUX μ lqCoop_f lqCoop_ℓ lqCoop_Q x u k = 0 := by
  rw [augCostHessUX_def, lqCoop_augCostHessXU, Matrix.transpose_zero]

private lemma lqCoop_termHessXXAug (T t : ℕ) (μ : ℝ) (xT : Fin 1 → ℝ) :
    termHessXXAug T t μ lqCoop_h lqCoop_ℓT lqCoop_yMeas lqCoop_R xT = 1 := by
  rw [termHessXXAug_eq_termHessXX μ lqCoop_h lqCoop_ℓT lqCoop_yMeas lqCoop_R xT
    (Or.inr fun a b ↦ by
      have hh : lqCoop_h T = fun z ↦ lqCoop_H *ᵥ z + (0 : Fin 1 → ℝ) :=
        funext fun z ↦ (add_zero (lqCoop_H *ᵥ z)).symm
      rw [hh, sndFDeriv_mulVec_const_eq_zero'])]
  rw [termHessXX_def]
  have heq : lqCoop_ℓT = fun x ↦ (1 / 2 : ℝ) * (x ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x)) := by
    ext x; simp [lqCoop_ℓT]
  rw [heq]; exact selfHess_halfQuad' 1 isSymm_one xT

/-- `lqCoop` satisfies `AffineQuadraticGame`. -/
noncomputable def lqCoop_affineQuadratic :
    AffineQuadraticGame 2 1 1 1 1 lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT where
  A := fun _ ↦ lqCoop_A
  B := fun _ ↦ lqCoop_B
  c := fun _ ↦ 0
  hf := fun _ _ x u ↦ by simp [lqCoop_f]
  H := fun _ ↦ lqCoop_H
  d := fun _ ↦ 0
  hh := fun _ _ x ↦ by simp [lqCoop_h]
  Lxx := fun _ ↦ 1
  Lxu := fun _ ↦ 0
  Luu := fun _ ↦ 1
  lx := fun _ ↦ 0
  lu := fun _ ↦ 0
  cℓ := fun _ ↦ 0
  hLxx_symm := fun _ _ ↦ isSymm_one
  hLuu_symm := fun _ _ ↦ isSymm_one
  hℓ := fun _ _ x u ↦ by simp [lqCoop_ℓ]
  LxxT := 1
  lxT := 0
  cℓT := 0
  hLxxT_symm := isSymm_one
  hℓT := fun x ↦ by simp [lqCoop_ℓT]

/-- `StagewiseNonsingular` holds globally at every trajectory `(x, u)` for `lqCoop`. -/
theorem lqCoop_stagewiseNonsingular (x : ℕ → Fin 1 → ℝ) (u : ℕ → Fin 1 → ℝ) :
    StagewiseNonsingular 2 1 lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT lqCoop_xHat0
      lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R x u := by
  rw [stagewiseNonsingular_iff]
  refine ⟨by norm_num [lqCoop_mu], lqCoop_P_eq_one ▸ isUnit_one,
    fun k _ ↦ ⟨lqCoop_Q_eq_one (k + 1) ▸ isUnit_one, lqCoop_Q_eq_one (k + 1) ▸ isSymm_one⟩,
    fun k _ ↦ lqCoop_R_eq_one (k + 1) ▸ isUnit_one,
    by rw [lqCoop_termHessXXAug]; exact isSymm_one,
    fun k _ _ ↦ by rw [lqCoop_augCostHessXX]; exact isSymm_one,
    fun k _ _ ↦ by rw [lqCoop_augCostHessUU]; exact isSymm_one,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    obtain rfl := Nat.lt_one_iff.mp hk
    rw [pastStressForward_zero, lqCoop_augCostHessXX, lqCoop_P_eq_one, inv_one,
      lqCoop_mu, neg_one_smul, sub_neg_eq_add]
    have h2 : (1 + 1 : Matrix (Fin 1) (Fin 1) ℝ) = !![2] := by
      ext i j; fin_cases i; fin_cases j; norm_num
    rw [h2]; exact mat1_isUnit' 2 (by norm_num)
  · intro k hk
    obtain rfl := Nat.lt_one_iff.mp hk
    rw [pastStressForward_zero]
    dsimp only
    rw [pastStressStepCompute_def]
    dsimp only
    rw [lqCoop_dynJacX, lqCoop_augCostHessXX, lqCoop_P_eq_one, lqCoop_Q_eq_one, inv_one,
      lqCoop_mu, neg_one_smul, sub_neg_eq_add]
    have h6 : (1 : Matrix (Fin 1) (Fin 1) ℝ) + lqCoop_Aᵀ * 1 * lqCoop_A + 1 = !![6] := by
      ext i j; fin_cases i; fin_cases j; simp [lqCoop_A, Matrix.mul_apply]; norm_num
    rw [h6]; exact mat1_isUnit' 6 (by norm_num)
  · intro k hk
    obtain rfl := Nat.lt_one_iff.mp hk
    rw [pastStressForward_zero]
    dsimp only
    rw [pastStressStepCompute_def]
    dsimp only
    rw [lqCoop_dynJacX, lqCoop_measJacX, lqCoop_augCostHessXX, lqCoop_P_eq_one, lqCoop_Q_eq_one,
      lqCoop_R_eq_one, inv_one, lqCoop_mu, neg_one_smul, sub_neg_eq_add]
    have h2 : (1 + 1 : Matrix (Fin 1) (Fin 1) ℝ) = !![2] := by
      ext i j; fin_cases i; fin_cases j; norm_num
    rw [h2, mat1_inv_eq' 2 (1 / 2) (by norm_num)]
    have h4 : (1 : Matrix (Fin 1) (Fin 1) ℝ) +
        lqCoop_H * (1 + lqCoop_A * !![(1 / 2 : ℝ)] * lqCoop_Aᵀ) * lqCoop_Hᵀ = !![4] := by
      ext i j; fin_cases i; fin_cases j
      simp only [lqCoop_H, lqCoop_A, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero]
      norm_num
    rw [h4]; exact mat1_isUnit' 4 (by norm_num)
  · intro k h1 hk2
    obtain rfl : k = 1 := by omega
    rw [futureStressBackward_def, futureStressValue_at_T, futureStressStepCompute_def]
    dsimp only
    rw [lqCoop_termHessXXAug, lqCoop_Q_eq_one, lqCoop_mu, one_mul, neg_one_smul, sub_neg_eq_add]
    have h2 : (1 + 1 : Matrix (Fin 1) (Fin 1) ℝ) = !![2] := by
      ext i j; fin_cases i; fin_cases j; norm_num
    rw [h2]; exact mat1_isUnit' 2 (by norm_num)
  · intro k h1 hk2
    obtain rfl : k = 1 := by omega
    rw [futureStressBackward_def, futureStressValue_at_T, futureStressStepCompute_def]
    dsimp only
    rw [lqCoop_termHessXXAug, lqCoop_dynJacU, lqCoop_augCostHessUU, lqCoop_Q_eq_one,
      lqCoop_mu, one_mul, neg_one_smul, sub_neg_eq_add]
    have h2 : (1 + 1 : Matrix (Fin 1) (Fin 1) ℝ) = !![2] := by
      ext i j; fin_cases i; fin_cases j; norm_num
    rw [h2, mat1_inv_eq' 2 (1 / 2) (by norm_num)]
    have h32 : (1 : Matrix (Fin 1) (Fin 1) ℝ) + lqCoop_Bᵀ * !![(1 / 2 : ℝ)] * 1 * lqCoop_B =
        !![3 / 2] := by
      ext i j; fin_cases i; fin_cases j
      simp only [lqCoop_B, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero]
      norm_num
    rw [h32]; exact mat1_isUnit' (3 / 2) (by norm_num)
  · rw [pastStressForward_succ]
    dsimp only
    rw [pastStressForward_zero, pastStressStepCompute_def,
      futureStressValue_of_lt (by norm_num : 1 < 2), futureStressBackward_def,
      futureStressValue_at_T, futureStressStepCompute_def]
    dsimp only
    simp_rw [lqCoop_termHessXXAug, lqCoop_dynJacX, lqCoop_dynJacU, lqCoop_measJacX,
      lqCoop_augCostHessXX, lqCoop_augCostHessUX, lqCoop_augCostHessUU, lqCoop_P_eq_one,
      lqCoop_Q_eq_one, lqCoop_R_eq_one, inv_one, lqCoop_mu, zero_add, one_mul, neg_one_smul,
      sub_neg_eq_add]
    have h2 : (1 + 1 : Matrix (Fin 1) (Fin 1) ℝ) = !![2] := by
      ext i j; fin_cases i; fin_cases j; norm_num
    simp_rw [h2, mat1_inv_eq' 2 (1 / 2) (by norm_num)]
    have h3 : (1 : Matrix (Fin 1) (Fin 1) ℝ) + lqCoop_A * !![(1 / 2 : ℝ)] * lqCoop_Aᵀ =
        !![3] := by
      ext i j; fin_cases i; fin_cases j
      simp only [lqCoop_A, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero]
      norm_num
    have h4 : (1 : Matrix (Fin 1) (Fin 1) ℝ) + lqCoop_H * !![(3 : ℝ)] * lqCoop_Hᵀ = !![4] := by
      ext i j; fin_cases i; fin_cases j
      simp only [lqCoop_H, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero]
      norm_num
    have h32 : (1 : Matrix (Fin 1) (Fin 1) ℝ) + lqCoop_Bᵀ * !![(1 / 2 : ℝ)] * 1 * lqCoop_B =
        !![3 / 2] := by
      ext i j; fin_cases i; fin_cases j
      simp only [lqCoop_B, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero]
      norm_num
    simp_rw [h3, h4, h32, mat1_inv_eq' 4 (1 / 4) (by norm_num),
      mat1_inv_eq' (3 / 2) (2 / 3) (by norm_num)]
    have hcoup : ((1 - !![(3 : ℝ)] * lqCoop_Hᵀ * !![(1 / 4 : ℝ)] * lqCoop_H) * !![(3 : ℝ)])⁻¹ +
        (1 + lqCoop_Aᵀ * !![(1 / 2 : ℝ)] * 1 * lqCoop_A +
          (lqCoop_Bᵀ * !![(1 / 2 : ℝ)] * 1 * lqCoop_A)ᵀ *
            (-(!![(2 / 3 : ℝ)]) * (lqCoop_Bᵀ * !![(1 / 2 : ℝ)] * 1 * lqCoop_A))) =
        !![11 / 3] := by
      have hP1 : (1 - !![(3 : ℝ)] * lqCoop_Hᵀ * !![(1 / 4 : ℝ)] * lqCoop_H) * !![(3 : ℝ)] =
          !![3 / 4] := by
        ext i j; fin_cases i; fin_cases j
        simp only [lqCoop_H, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero]
        norm_num
      rw [hP1, mat1_inv_eq' (3 / 4) (4 / 3) (by norm_num)]
      ext i j; fin_cases i; fin_cases j
      simp only [lqCoop_A, lqCoop_B, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
        Matrix.neg_apply, Matrix.transpose_apply, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.cons_val_zero]
      norm_num
    rw [hcoup]; exact mat1_isUnit' (11 / 3) (by norm_num)

private lemma inner_traj2111 (a b : TrajectoryVec 2 1 1 1) :
    ⟪a, b⟫_ℝ =
      unpackState a 0 0 * unpackState b 0 0 + unpackState a 1 0 * unpackState b 1 0 +
      unpackState a 2 0 * unpackState b 2 0 + unpackControl a 0 0 * unpackControl b 0 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  rw [Fin.sum_univ_four]
  change b.ofLp 0 * a.ofLp 0 + b.ofLp 1 * a.ofLp 1 + b.ofLp 2 * a.ofLp 2 + b.ofLp 3 * a.ofLp 3 =
    a.ofLp 0 * b.ofLp 0 + a.ofLp 1 * b.ofLp 1 + a.ofLp 2 * b.ofLp 2 + a.ofLp 3 * b.ofLp 3
  ring

private lemma unpackState_add {T t nx nu : ℕ} (a b : TrajectoryVec T t nx nu)
    (k : Fin (T + 1)) (i : Fin nx) :
    unpackState (a + b) k i = unpackState a k i + unpackState b k i := rfl

private lemma unpackControl_add {T t nx nu : ℕ} (a b : TrajectoryVec T t nx nu)
    (m : Fin (T - t)) (i : Fin nu) :
    unpackControl (a + b) m i = unpackControl a m i + unpackControl b m i := rfl

private lemma unpackState_smul {T t nx nu : ℕ} (c : ℝ) (a : TrajectoryVec T t nx nu)
    (k : Fin (T + 1)) (i : Fin nx) :
    unpackState (c • a) k i = c * unpackState a k i := rfl

private lemma unpackControl_smul {T t nx nu : ℕ} (c : ℝ) (a : TrajectoryVec T t nx nu)
    (m : Fin (T - t)) (i : Fin nu) :
    unpackControl (c • a) m i = c * unpackControl a m i := rfl

private noncomputable def lqCoopHess :
    TrajectoryVec 2 1 1 1 →L[ℝ] TrajectoryVec 2 1 1 1 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        let v0 := unpackState v 0 0
        let v1 := unpackState v 1 0
        let v2 := unpackState v 2 0
        let u1 := unpackControl v 0 0
        packTraj
          ![![6 * v0 - 2 * v1],
            ![-2 * v0 + 7 * v1 - 2 * v2 + 2 * u1],
            ![-2 * v1 + 2 * v2 - u1]]
          ![![2 * v1 - v2 + 2 * u1]]
      map_add' := fun a b ↦ by
        refine eq_of_unpack ?_ ?_
        · ext k i
          simp_rw [unpackState_add, unpackControl_add, unpackState_packTraj]
          fin_cases k <;> fin_cases i <;> simp <;> ring
        · ext m i; fin_cases m; fin_cases i
          simp_rw [unpackState_add, unpackControl_add, unpackControl_packTraj]
          simp; ring
      map_smul' := fun c a ↦ by
        refine eq_of_unpack ?_ ?_
        · ext k i
          simp only [RingHom.id_apply]
          simp_rw [unpackState_smul, unpackControl_smul, unpackState_packTraj]
          fin_cases k <;> fin_cases i <;> simp <;> ring
        · ext m i; fin_cases m; fin_cases i
          simp only [RingHom.id_apply]
          simp_rw [unpackState_smul, unpackControl_smul, unpackControl_packTraj]
          simp; ring }

private lemma lqCoopHess_inner (v w : TrajectoryVec 2 1 1 1) :
    ⟪lqCoopHess v, w⟫_ℝ =
      (6 * unpackState v 0 0 - 2 * unpackState v 1 0) * unpackState w 0 0 +
      (-2 * unpackState v 0 0 + 7 * unpackState v 1 0 - 2 * unpackState v 2 0 +
        2 * unpackControl v 0 0) * unpackState w 1 0 +
      (-2 * unpackState v 1 0 + 2 * unpackState v 2 0 - unpackControl v 0 0) *
        unpackState w 2 0 +
      (2 * unpackState v 1 0 - unpackState v 2 0 + 2 * unpackControl v 0 0) *
        unpackControl w 0 0 := by
  rw [inner_traj2111]
  simp only [lqCoopHess, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    unpackState_packTraj, unpackControl_packTraj, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]

private lemma lqCoopHess_symm (v w : TrajectoryVec 2 1 1 1) :
    ⟪lqCoopHess v, w⟫_ℝ = ⟪v, lqCoopHess w⟫_ℝ := by
  rw [lqCoopHess_inner, real_inner_comm, lqCoopHess_inner]; ring

private lemma lqCoopHess_norm_sq_le_inner (v : TrajectoryVec 2 1 1 1) :
    ‖v‖ ^ 2 ≤ ⟪lqCoopHess v, v⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, inner_traj2111, lqCoopHess_inner]
  have hid :
      (6 * unpackState v 0 0 - 2 * unpackState v 1 0) * unpackState v 0 0 +
        (-2 * unpackState v 0 0 + 7 * unpackState v 1 0 - 2 * unpackState v 2 0 +
          2 * unpackControl v 0 0) * unpackState v 1 0 +
        (-2 * unpackState v 1 0 + 2 * unpackState v 2 0 - unpackControl v 0 0) *
          unpackState v 2 0 +
        (2 * unpackState v 1 0 - unpackState v 2 0 + 2 * unpackControl v 0 0) *
          unpackControl v 0 0 -
      (unpackState v 0 0 * unpackState v 0 0 + unpackState v 1 0 * unpackState v 1 0 +
        unpackState v 2 0 * unpackState v 2 0 + unpackControl v 0 0 * unpackControl v 0 0) =
      (unpackState v 0 0) ^ 2 + (unpackState v 1 0) ^ 2 +
        (unpackState v 1 0 - 2 * unpackState v 0 0) ^ 2 +
        (unpackState v 2 0 - 2 * unpackState v 1 0 - unpackControl v 0 0) ^ 2 := by ring
  have hpos : 0 ≤ (unpackState v 0 0) ^ 2 + (unpackState v 1 0) ^ 2 +
      (unpackState v 1 0 - 2 * unpackState v 0 0) ^ 2 +
      (unpackState v 2 0 - 2 * unpackState v 1 0 - unpackControl v 0 0) ^ 2 := by positivity
  linarith

private lemma lqCoop_norm_le_hess (v : TrajectoryVec 2 1 1 1) : ‖v‖ ≤ ‖lqCoopHess v‖ := by
  by_cases hv : v = 0
  · subst hv; simp
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h1 : ‖v‖ ^ 2 ≤ ‖lqCoopHess v‖ * ‖v‖ :=
    (lqCoopHess_norm_sq_le_inner v).trans (real_inner_le_norm (lqCoopHess v) v)
  nlinarith

private lemma lqCoopHess_injective : Function.Injective lqCoopHess := by
  intro a b hab
  have hle := lqCoop_norm_le_hess (a - b)
  rw [map_sub, hab, sub_self, norm_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

private lemma lqCoop_fderiv_eval (z w : TrajectoryVec 2 1 1 1) :
    fderiv ℝ (trajObjective 2 1 lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT lqCoop_xHat0
      lqCoop_uPast lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R) z w =
      ⟪lqCoopHess (z - lqCoop_zStar), w⟫_ℝ := by
  let x : ℕ → Fin 1 → ℝ := fun k ↦ if hk : k < 3 then unpackState z ⟨k, hk⟩ else 0
  let u : ℕ → Fin 1 → ℝ := combineControl 1 lqCoop_uPast
    (fun j ↦ if hj : j - 1 < 1 then unpackControl z ⟨j - 1, hj⟩ else 0)
  have hfd := hasFDerivAt_trajObjective_eq_blockGrad (by norm_num : 1 ≤ 2) lqCoop_mu
    (by norm_num [lqCoop_mu]) lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT lqCoop_xHat0 lqCoop_uPast
    lqCoop_yMeas lqCoop_P (lqCoop_P_eq_one ▸ isSymm_one)
    lqCoop_Q (fun j _ ↦ lqCoop_Q_eq_one (j + 1) ▸ isSymm_one)
    lqCoop_R (fun j _ ↦ lqCoop_R_eq_one j ▸ isSymm_one) z
    x (fun k hk ↦ by dsimp [x]; rw [dite_eq_left hk])
    u (fun j hjt ↦ by dsimp [u]; exact combineControl_of_lt hjt _ _)
    (fun j hjt _ ↦ by dsimp [u]; rw [combineControl_of_le hjt, dite_eq_left (by omega)])
    (fun j _ ↦ (lqCoop_f_contDiff j).contDiffAt.differentiableAt (by decide))
    (fun j _ ↦ (lqCoop_h_contDiff j).contDiffAt.differentiableAt (by decide))
    (fun j _ ↦ (lqCoop_ℓ_contDiff j).contDiffAt.differentiableAt (by decide))
    ((lqCoop_ℓT_contDiff.contDiffAt).differentiableAt (by decide))
  rw [hfd.fderiv]
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  rw [Fin.sum_univ_three, Fin.sum_univ_one]
  have hx0 : x 0 = unpackState z 0 := by simp [x]
  have hx1 : x 1 = unpackState z 1 := by simp [x]
  have hx2 : x 2 = unpackState z 2 := by simp [x]
  have hu0 : u 0 = 0 := by dsimp [u]; rw [combineControl_of_lt (by norm_num)]; simp [lqCoop_uPast]
  have hu1 : u 1 = unpackControl z 0 := by
    dsimp [u]; rw [combineControl_of_le (le_refl 1)]; simp
  have hgx : ∀ k, costGradX lqCoop_ℓ x u k = x k := fun k ↦ by
    rw [costGradX_def]
    have heq : (fun y ↦ lqCoop_ℓ k y (u k)) =
        fun y ↦ (1 / 2 : ℝ) * (y ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ y)) +
          (1 / 2 : ℝ) * (u k ⬝ᵥ u k) := by ext y; simp [lqCoop_ℓ]
    rw [heq, vecGrad_def]
    ext i; rw [((hasFDerivAt_halfQuad' 1 isSymm_one (x k)).add_const _).fderiv]
    fin_cases i; simp [dotProduct, Pi.single_apply]
  have hgu : ∀ k, costGradU lqCoop_ℓ x u k = u k := fun k ↦ by
    rw [costGradU_def]
    have heq : (fun v ↦ lqCoop_ℓ k (x k) v) =
        fun v ↦ (1 / 2 : ℝ) * (v ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ v)) +
          (1 / 2 : ℝ) * (x k ⬝ᵥ x k) := by ext v; simp [lqCoop_ℓ]; ring
    rw [heq, vecGrad_def]
    ext i; rw [((hasFDerivAt_halfQuad' 1 isSymm_one (u k)).add_const _).fderiv]
    fin_cases i; simp [dotProduct, Pi.single_apply]
  have htgrad : termGradX lqCoop_ℓT (x 2) = x 2 := by
    rw [termGradX_def]
    have heq : lqCoop_ℓT =
        fun y ↦ (1 / 2 : ℝ) * (y ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ y)) := by
      ext y; simp [lqCoop_ℓT]
    rw [heq, vecGrad_halfQuad' 1 isSymm_one]; simp
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, add_zero]
  rw [blockGradX_def, blockGradX_def, blockGradX_def, blockGradU_def, htgrad, hx0, hx1, hx2,
    hu0, hu1, lqCoopHess_inner]
  simp only [Nat.reduceEqDiff, ite_false, ite_true, Nat.not_le_of_lt Nat.zero_lt_one,
    false_and, and_false, le_refl, and_self, Nat.reduceLeDiff, show (1 : ℕ) + 0 = 1 by decide,
    hgx, hgu, lqCoop_dynJacX, lqCoop_dynJacU, lqCoop_measJacX, lqCoop_P_eq_one, lqCoop_Q_eq_one,
    lqCoop_R_eq_one, inv_one, one_mulVec, lqCoop_mu, inv_neg, neg_smul, one_smul, sub_neg_eq_add,
    hx0, hx1, hx2, hu0, hu1, stateDefect_def, measDefect_def, lqCoop_f, lqCoop_h, lqCoop_A,
    lqCoop_B, lqCoop_H, lqCoop_xHat0, lqCoop_yMeas, dotProduct, Matrix.mulVec_apply_eq_sum,
    Fin.sum_univ_one, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply, Fin.isValue]
  have hst0 : unpackState lqCoop_zStar 0 0 = 2 := by simp [lqCoop_zStar]
  have hst1 : unpackState lqCoop_zStar 1 0 = 3 := by simp [lqCoop_zStar]
  have hst2 : unpackState lqCoop_zStar 2 0 = 2 := by simp [lqCoop_zStar]
  have hsu1 : unpackControl lqCoop_zStar 0 0 = -2 := by simp [lqCoop_zStar]
  have hsub0 : unpackState (z - lqCoop_zStar) 0 0 = unpackState z 0 0 - 2 := by
    change unpackState z 0 0 - unpackState lqCoop_zStar 0 0 = _; rw [hst0]
  have hsub1 : unpackState (z - lqCoop_zStar) 1 0 = unpackState z 1 0 - 3 := by
    change unpackState z 1 0 - unpackState lqCoop_zStar 1 0 = _; rw [hst1]
  have hsub2 : unpackState (z - lqCoop_zStar) 2 0 = unpackState z 2 0 - 2 := by
    change unpackState z 2 0 - unpackState lqCoop_zStar 2 0 = _; rw [hst2]
  have hsubu : unpackControl (z - lqCoop_zStar) 0 0 = unpackControl z 0 0 + 2 := by
    change unpackControl z 0 0 - unpackControl lqCoop_zStar 0 0 = _; rw [hsu1]; ring
  rw [hsub0, hsub1, hsub2, hsubu]
  ring

private lemma lqCoop_gradient_eq (z : TrajectoryVec 2 1 1 1) :
    gradient (trajObjective 2 1 lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT lqCoop_xHat0
      lqCoop_uPast lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R) z =
      lqCoopHess (z - lqCoop_zStar) := by
  have hcd : ContDiffAt ℝ 2 (trajObjective 2 1 lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT
      lqCoop_xHat0 lqCoop_uPast lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R) z :=
    contDiffAt_trajObjective 2 1 lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT lqCoop_xHat0
      lqCoop_uPast lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R z
      (fun j _ ↦ (lqCoop_f_contDiff j).contDiffAt.of_le (by norm_num))
      (fun j _ ↦ (lqCoop_h_contDiff j).contDiffAt.of_le (by norm_num))
      (fun j _ ↦ (lqCoop_ℓ_contDiff j).contDiffAt.of_le (by norm_num))
      (lqCoop_ℓT_contDiff.contDiffAt.of_le (by norm_num))
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [← InnerProductSpace.toDual_apply_apply,
    ← (hcd.differentiableAt two_ne_zero).hasGradientAt.hasFDerivAt.fderiv, lqCoop_fderiv_eval]

private lemma lqCoop_sndFDeriv_eval (z v w : TrajectoryVec 2 1 1 1) :
    fderiv ℝ (fderiv ℝ (trajObjective 2 1 lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT
      lqCoop_xHat0 lqCoop_uPast lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R)) z v w =
      ⟪lqCoopHess v, w⟫_ℝ := by
  let L : TrajectoryVec 2 1 1 1 →L[ℝ] (TrajectoryVec 2 1 1 1 →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ (TrajectoryVec 2 1 1 1)).toContinuousLinearMap.comp lqCoopHess
  have hgrad_fun : fderiv ℝ (trajObjective 2 1 lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT
      lqCoop_xHat0 lqCoop_uPast lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R) =
      fun y ↦ L y + (-L lqCoop_zStar) := by
    ext y u
    rw [lqCoop_fderiv_eval, add_apply, neg_apply, map_sub, inner_sub_left]
    simp [L, InnerProductSpace.toDual_apply_apply]
    ring
  rw [hgrad_fun, (L.hasFDerivAt.add_const (-L lqCoop_zStar)).fderiv]
  simp [L, InnerProductSpace.toDual_apply_apply]

private lemma sq_convex_ineq {x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * x + b * y) * (a * x + b * y) ≤ a * (x * x) + b * (y * y) := by
  have hid : a * (x * x) + b * (y * y) - (a * x + b * y) * (a * x + b * y) =
      a * b * (x - y) ^ 2 := by
    have ha1 : b = 1 - a := by linarith
    rw [ha1]; ring
  have hnn : 0 ≤ a * b * (x - y) ^ 2 := by positivity
  linarith

/-- Joint convexity of `trajObjective` for `lqCoop` via `convexOn_trajObjective_cooperative`. -/
theorem lqCoop_convexOn :
    ConvexOn ℝ Set.univ (trajObjective 2 1 lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT
      lqCoop_xHat0 lqCoop_uPast lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R) := by
  refine convexOn_trajObjective_cooperative 2 1 (by norm_num [lqCoop_mu]) lqCoop_f lqCoop_h
    lqCoop_ℓ lqCoop_ℓT lqCoop_xHat0 lqCoop_uPast lqCoop_yMeas
    lqCoop_P (by rw [lqCoop_P_eq_one, inv_one]; exact isSymm_one)
    (fun v ↦ by
      rw [lqCoop_P_eq_one, inv_one, one_mulVec]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
    lqCoop_Q (fun j _ ↦ by rw [lqCoop_Q_eq_one, inv_one]; exact isSymm_one)
    (fun j _ v ↦ by
      rw [lqCoop_Q_eq_one, inv_one, one_mulVec]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
    lqCoop_R (fun j _ ↦ by rw [lqCoop_R_eq_one, inv_one]; exact isSymm_one)
    (fun j _ v ↦ by
      rw [lqCoop_R_eq_one, inv_one, one_mulVec]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
    (fun _ _ ↦ ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩)
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    (fun _ _ x₁ x₂ u₁ u₂ a b hab ↦ ?_)
    (fun _ _ x₁ x₂ a b hab ↦ ?_)
  · simp only [lqCoop_ℓ, dotProduct, Fin.sum_univ_one, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [sq_convex_ineq ha hb hab (x := p.1 0) (y := q.1 0),
      sq_convex_ineq ha hb hab (x := p.2 0) (y := q.2 0)]
  · simp only [lqCoop_ℓT, dotProduct, Fin.sum_univ_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [sq_convex_ineq ha hb hab (x := x 0) (y := y 0)]
  · simp [lqCoop_f, mulVec_add, mulVec_smul]; module
  · simp [lqCoop_h, mulVec_add, mulVec_smul]

/-- `lqCoop_zStar` is stationary and globally minimizes `trajObjective` on `TrajectoryVec`. -/
theorem lqCoop_zStar_isGlobalMin (z : TrajectoryVec 2 1 1 1) :
    IsStationaryPoint 2 1 lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT lqCoop_xHat0 lqCoop_uPast
      lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R lqCoop_zStar ∧
    trajObjective 2 1 lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT lqCoop_xHat0 lqCoop_uPast
        lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R lqCoop_zStar ≤
      trajObjective 2 1 lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT lqCoop_xHat0 lqCoop_uPast
        lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R z := by
  have hstat : IsStationaryPoint 2 1 lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT lqCoop_xHat0
      lqCoop_uPast lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R lqCoop_zStar := by
    rw [isStationaryPoint_iff]
    ext w
    rw [lqCoop_fderiv_eval, sub_self, map_zero, inner_zero_left, zero_apply]
  have hdiff : DifferentiableAt ℝ (trajObjective 2 1 lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ
      lqCoop_ℓT lqCoop_xHat0 lqCoop_uPast lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R)
      lqCoop_zStar :=
    (contDiffAt_trajObjective 2 1 lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT lqCoop_xHat0
      lqCoop_uPast lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R lqCoop_zStar
      (fun j _ ↦ (lqCoop_f_contDiff j).contDiffAt.of_le (by norm_num))
      (fun j _ ↦ (lqCoop_h_contDiff j).contDiffAt.of_le (by norm_num))
      (fun j _ ↦ (lqCoop_ℓ_contDiff j).contDiffAt.of_le (by norm_num))
      (lqCoop_ℓT_contDiff.contDiffAt.of_le (by norm_num))).differentiableAt two_ne_zero
  refine ⟨hstat, hstat.isGlobalMin_cooperative 2 1 (by norm_num [lqCoop_mu])
    (by rw [lqCoop_P_eq_one, inv_one]; exact isSymm_one)
    (fun v ↦ by
      rw [lqCoop_P_eq_one, inv_one, one_mulVec]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
    (fun j _ ↦ by rw [lqCoop_Q_eq_one, inv_one]; exact isSymm_one)
    (fun j _ v ↦ by
      rw [lqCoop_Q_eq_one, inv_one, one_mulVec]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
    (fun j _ ↦ by rw [lqCoop_R_eq_one, inv_one]; exact isSymm_one)
    (fun j _ v ↦ by
      rw [lqCoop_R_eq_one, inv_one, one_mulVec]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
    (fun _ _ ↦ ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ by
      simp only [lqCoop_ℓ, dotProduct, Fin.sum_univ_one, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [sq_convex_ineq ha hb hab (x := p.1 0) (y := q.1 0),
        sq_convex_ineq ha hb hab (x := p.2 0) (y := q.2 0)]⟩)
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simp only [lqCoop_ℓT, dotProduct, Fin.sum_univ_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [sq_convex_ineq ha hb hab (x := x 0) (y := y 0)]⟩
    (fun _ _ _ _ _ _ _ _ _ ↦ by simp [lqCoop_f, mulVec_add, mulVec_smul]; module)
    (fun _ _ _ _ _ _ _ ↦ by simp [lqCoop_h, mulVec_add, mulVec_smul])
    hdiff z⟩

/-- Direct Lyapunov descent on `J` for Algorithm 1 on `lqCoop` (`method.tex:209-210`). -/
theorem lqCoop_direct_descent (z : TrajectoryVec 2 1 1 1) :
    let p := stagewiseNewtonStep 2 1 lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT lqCoop_xHat0
      lqCoop_uPast lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R z
    fderiv ℝ (trajObjective 2 1 lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT lqCoop_xHat0
        lqCoop_uPast lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R) z p ≤ 0 ∧
      (fderiv ℝ (trajObjective 2 1 lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT lqCoop_xHat0
          lqCoop_uPast lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R) z ≠ 0 →
        fderiv ℝ (trajObjective 2 1 lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT lqCoop_xHat0
          lqCoop_uPast lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R) z p < 0) := by
  have hres := fderiv_trajObjective_stagewiseNewtonStep_cooperative (by norm_num : 1 ≤ 2)
    (by norm_num [lqCoop_mu]) lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT lqCoop_xHat0 lqCoop_uPast
    lqCoop_yMeas lqCoop_P (lqCoop_P_eq_one ▸ isSymm_one)
    (fun v ↦ by
      rw [lqCoop_P_eq_one, inv_one, one_mulVec]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
    lqCoop_Q (fun j _ ↦ lqCoop_Q_eq_one (j + 1) ▸ isSymm_one)
    (fun j _ v ↦ by
      rw [lqCoop_Q_eq_one, inv_one, one_mulVec]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
    lqCoop_R (fun j _ ↦ lqCoop_R_eq_one j ▸ isSymm_one)
    (fun j _ v ↦ by
      rw [lqCoop_R_eq_one, inv_one, one_mulVec]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
    (fun _ _ ↦ ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ by
      simp only [lqCoop_ℓ, dotProduct, Fin.sum_univ_one, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [sq_convex_ineq ha hb hab (x := p.1 0) (y := q.1 0),
        sq_convex_ineq ha hb hab (x := p.2 0) (y := q.2 0)]⟩)
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simp only [lqCoop_ℓT, dotProduct, Fin.sum_univ_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [sq_convex_ineq ha hb hab (x := x 0) (y := y 0)]⟩
    (fun _ _ _ _ _ _ _ _ _ ↦ by simp [lqCoop_f, mulVec_add, mulVec_smul]; module)
    (fun _ _ _ _ _ _ _ ↦ by simp [lqCoop_h, mulVec_add, mulVec_smul])
    z
    (fun j _ ↦ (lqCoop_ℓ_contDiff j).contDiffAt.of_le (by norm_num))
    (lqCoop_ℓT_contDiff.contDiffAt.of_le (by norm_num))
    (lqCoop_stagewiseNonsingular _ _)
  exact ⟨hres.2.1, hres.2.2⟩

private lemma lqCoop_stagewiseNewtonStep_eq_sub (z : TrajectoryVec 2 1 1 1) :
    stagewiseNewtonStep 2 1 lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT lqCoop_xHat0
      lqCoop_uPast lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R z = lqCoop_zStar - z := by
  have hnewt := stagewiseNewtonStep_fderiv_hessian_eq (by norm_num : 1 ≤ 2) lqCoop_mu
    lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT lqCoop_xHat0 lqCoop_uPast lqCoop_yMeas
    lqCoop_P (lqCoop_P_eq_one ▸ isSymm_one)
    lqCoop_Q (fun j _ ↦ lqCoop_Q_eq_one (j + 1) ▸ isSymm_one)
    lqCoop_R (fun j _ ↦ lqCoop_R_eq_one j ▸ isSymm_one) z
    (fun j _ ↦ (lqCoop_f_contDiff j).contDiffAt.of_le (by norm_num))
    (fun j _ ↦ (lqCoop_h_contDiff j).contDiffAt.of_le (by norm_num))
    (fun j _ ↦ (lqCoop_ℓ_contDiff j).contDiffAt.of_le (by norm_num))
    (lqCoop_ℓT_contDiff.contDiffAt.of_le (by norm_num))
    (lqCoop_stagewiseNonsingular _ _)
  apply lqCoopHess_injective
  refine ext_inner_right ℝ fun w ↦ ?_
  have hcongr := DFunLike.congr_fun hnewt w
  rw [neg_apply, lqCoop_sndFDeriv_eval, lqCoop_fderiv_eval] at hcongr
  rw [hcongr]
  simp_rw [map_sub, inner_sub_left]
  ring

private lemma lqCoop_merit_eq (y : TrajectoryVec 2 1 1 1) :
    meritFunction 2 1 lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT lqCoop_xHat0 lqCoop_uPast
      lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R y =
      (1 / 2 : ℝ) * ‖lqCoopHess (y - lqCoop_zStar)‖ ^ 2 := by
  rw [meritFunction_eq_half_norm_sq_gradient (by norm_num : 1 ≤ 2) lqCoop_mu
    (by norm_num [lqCoop_mu]) lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT lqCoop_xHat0 lqCoop_uPast
    lqCoop_yMeas lqCoop_P (lqCoop_P_eq_one ▸ isSymm_one)
    lqCoop_Q (fun j _ ↦ lqCoop_Q_eq_one (j + 1) ▸ isSymm_one)
    lqCoop_R (fun j _ ↦ lqCoop_R_eq_one j ▸ isSymm_one) y
    (fun j _ ↦ (lqCoop_f_contDiff j).contDiffAt.differentiableAt (by decide))
    (fun j _ ↦ (lqCoop_h_contDiff j).contDiffAt.differentiableAt (by decide))
    (fun j _ ↦ (lqCoop_ℓ_contDiff j).contDiffAt.differentiableAt (by decide))
    ((lqCoop_ℓT_contDiff.contDiffAt).differentiableAt (by decide)),
    lqCoop_gradient_eq]

private lemma lqCoop_merit_gradient_eq (u : TrajectoryVec 2 1 1 1) :
    gradient (meritFunction 2 1 lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT lqCoop_xHat0
      lqCoop_uPast lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R) u =
      lqCoopHess (lqCoopHess (u - lqCoop_zStar)) := by
  have hf_fun : meritFunction 2 1 lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT lqCoop_xHat0
      lqCoop_uPast lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R =
      fun y ↦ (1 / 2 : ℝ) * ‖lqCoopHess (y - lqCoop_zStar)‖ ^ 2 :=
    funext lqCoop_merit_eq
  have hcomp : HasFDerivAt (fun y : TrajectoryVec 2 1 1 1 ↦ lqCoopHess (y - lqCoop_zStar))
      lqCoopHess u := by
    have heq : (fun y : TrajectoryVec 2 1 1 1 ↦ lqCoopHess (y - lqCoop_zStar)) =
        fun y ↦ lqCoopHess y + (-lqCoopHess lqCoop_zStar) := by
      ext y; rw [map_sub, sub_eq_add_neg]
    rw [heq]; exact lqCoopHess.hasFDerivAt.add_const (-lqCoopHess lqCoop_zStar)
  have hfd : HasFDerivAt
      (meritFunction 2 1 lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT lqCoop_xHat0 lqCoop_uPast
        lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R)
      (InnerProductSpace.toDual ℝ (TrajectoryVec 2 1 1 1)
        (lqCoopHess (lqCoopHess (u - lqCoop_zStar)))) u := by
    rw [hf_fun]
    have hsq := (((hasStrictFDerivAt_norm_sq (lqCoopHess (u - lqCoop_zStar))).hasFDerivAt).comp u
      hcomp).const_mul (1 / 2 : ℝ)
    refine hsq.congr_fderiv ?_
    ext w
    simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
    rw [lqCoopHess_symm (lqCoopHess (u - lqCoop_zStar)) w]
    ring
  exact ext_inner_right ℝ fun w ↦ by
    rw [← InnerProductSpace.toDual_apply_apply,
      ← hfd.differentiableAt.hasGradientAt.hasFDerivAt.fderiv, hfd.fderiv,
      InnerProductSpace.toDual_apply_apply]

private lemma lqCoopHess_norm_le_95 (w : TrajectoryVec 2 1 1 1) :
    ‖lqCoopHess (lqCoopHess w)‖ ≤ 95 * ‖w‖ := by
  have hsq : ‖lqCoopHess (lqCoopHess w)‖ ^ 2 ≤ (95 * ‖w‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    rw [Fin.sum_univ_four]
    have h0 : (lqCoopHess (lqCoopHess w)).ofLp 0 =
        40 * w.ofLp 0 - 26 * w.ofLp 1 + 4 * w.ofLp 2 - 4 * w.ofLp 3 := by
      change 6 * (6 * w.ofLp 0 - 2 * w.ofLp 1) -
        2 * (-2 * w.ofLp 0 + 7 * w.ofLp 1 - 2 * w.ofLp 2 + 2 * w.ofLp 3) = _; ring
    have h1 : (lqCoopHess (lqCoopHess w)).ofLp 1 =
        -26 * w.ofLp 0 + 61 * w.ofLp 1 - 20 * w.ofLp 2 + 20 * w.ofLp 3 := by
      change -2 * (6 * w.ofLp 0 - 2 * w.ofLp 1) +
        7 * (-2 * w.ofLp 0 + 7 * w.ofLp 1 - 2 * w.ofLp 2 + 2 * w.ofLp 3) -
        2 * (-2 * w.ofLp 1 + 2 * w.ofLp 2 - w.ofLp 3) +
        2 * (2 * w.ofLp 1 - w.ofLp 2 + 2 * w.ofLp 3) = _; ring
    have h2 : (lqCoopHess (lqCoopHess w)).ofLp 2 =
        4 * w.ofLp 0 - 20 * w.ofLp 1 + 9 * w.ofLp 2 - 8 * w.ofLp 3 := by
      change -2 * (-2 * w.ofLp 0 + 7 * w.ofLp 1 - 2 * w.ofLp 2 + 2 * w.ofLp 3) +
        2 * (-2 * w.ofLp 1 + 2 * w.ofLp 2 - w.ofLp 3) -
        (2 * w.ofLp 1 - w.ofLp 2 + 2 * w.ofLp 3) = _; ring
    have h3 : (lqCoopHess (lqCoopHess w)).ofLp 3 =
        -4 * w.ofLp 0 + 20 * w.ofLp 1 - 8 * w.ofLp 2 + 9 * w.ofLp 3 := by
      change 2 * (-2 * w.ofLp 0 + 7 * w.ofLp 1 - 2 * w.ofLp 2 + 2 * w.ofLp 3) -
        (-2 * w.ofLp 1 + 2 * w.ofLp 2 - w.ofLp 3) +
        2 * (2 * w.ofLp 1 - w.ofLp 2 + 2 * w.ofLp 3) = _; ring
    rw [h0, h1, h2, h3]
    have hwnorm : ‖w‖ ^ 2 =
        w.ofLp 0 * w.ofLp 0 + w.ofLp 1 * w.ofLp 1 + w.ofLp 2 * w.ofLp 2 + w.ofLp 3 * w.ofLp 3 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
      rw [Fin.sum_univ_four]
    have hc0 : (40 * w.ofLp 0 - 26 * w.ofLp 1 + 4 * w.ofLp 2 - 4 * w.ofLp 3) ^ 2 ≤
        2308 * ‖w‖ ^ 2 := by
      have hid : 2308 * (w.ofLp 0 * w.ofLp 0 + w.ofLp 1 * w.ofLp 1 +
          w.ofLp 2 * w.ofLp 2 + w.ofLp 3 * w.ofLp 3) -
          (40 * w.ofLp 0 - 26 * w.ofLp 1 + 4 * w.ofLp 2 - 4 * w.ofLp 3) ^ 2 =
          (40 * w.ofLp 1 + 26 * w.ofLp 0) ^ 2 + (40 * w.ofLp 2 - 4 * w.ofLp 0) ^ 2 +
          (40 * w.ofLp 3 + 4 * w.ofLp 0) ^ 2 + (-26 * w.ofLp 2 - 4 * w.ofLp 1) ^ 2 +
          (-26 * w.ofLp 3 + 4 * w.ofLp 1) ^ 2 + (4 * w.ofLp 3 + 4 * w.ofLp 2) ^ 2 := by ring
      have hnn : 0 ≤ (40 * w.ofLp 1 + 26 * w.ofLp 0) ^ 2 + (40 * w.ofLp 2 - 4 * w.ofLp 0) ^ 2 +
          (40 * w.ofLp 3 + 4 * w.ofLp 0) ^ 2 + (-26 * w.ofLp 2 - 4 * w.ofLp 1) ^ 2 +
          (-26 * w.ofLp 3 + 4 * w.ofLp 1) ^ 2 + (4 * w.ofLp 3 + 4 * w.ofLp 2) ^ 2 := by
        positivity
      rw [hwnorm]; linarith
    have hc1 : (-26 * w.ofLp 0 + 61 * w.ofLp 1 - 20 * w.ofLp 2 + 20 * w.ofLp 3) ^ 2 ≤
        5197 * ‖w‖ ^ 2 := by
      have hid : 5197 * (w.ofLp 0 * w.ofLp 0 + w.ofLp 1 * w.ofLp 1 +
          w.ofLp 2 * w.ofLp 2 + w.ofLp 3 * w.ofLp 3) -
          (-26 * w.ofLp 0 + 61 * w.ofLp 1 - 20 * w.ofLp 2 + 20 * w.ofLp 3) ^ 2 =
          (-26 * w.ofLp 1 - 61 * w.ofLp 0) ^ 2 + (-26 * w.ofLp 2 + 20 * w.ofLp 0) ^ 2 +
          (-26 * w.ofLp 3 - 20 * w.ofLp 0) ^ 2 + (61 * w.ofLp 2 + 20 * w.ofLp 1) ^ 2 +
          (61 * w.ofLp 3 - 20 * w.ofLp 1) ^ 2 + (-20 * w.ofLp 3 - 20 * w.ofLp 2) ^ 2 := by ring
      have hnn : 0 ≤ (-26 * w.ofLp 1 - 61 * w.ofLp 0) ^ 2 + (-26 * w.ofLp 2 + 20 * w.ofLp 0) ^ 2 +
          (-26 * w.ofLp 3 - 20 * w.ofLp 0) ^ 2 + (61 * w.ofLp 2 + 20 * w.ofLp 1) ^ 2 +
          (61 * w.ofLp 3 - 20 * w.ofLp 1) ^ 2 + (-20 * w.ofLp 3 - 20 * w.ofLp 2) ^ 2 := by
        positivity
      rw [hwnorm]; linarith
    have hc2 : (4 * w.ofLp 0 - 20 * w.ofLp 1 + 9 * w.ofLp 2 - 8 * w.ofLp 3) ^ 2 ≤
        561 * ‖w‖ ^ 2 := by
      have hid : 561 * (w.ofLp 0 * w.ofLp 0 + w.ofLp 1 * w.ofLp 1 +
          w.ofLp 2 * w.ofLp 2 + w.ofLp 3 * w.ofLp 3) -
          (4 * w.ofLp 0 - 20 * w.ofLp 1 + 9 * w.ofLp 2 - 8 * w.ofLp 3) ^ 2 =
          (4 * w.ofLp 1 + 20 * w.ofLp 0) ^ 2 + (4 * w.ofLp 2 - 9 * w.ofLp 0) ^ 2 +
          (4 * w.ofLp 3 + 8 * w.ofLp 0) ^ 2 + (-20 * w.ofLp 2 - 9 * w.ofLp 1) ^ 2 +
          (-20 * w.ofLp 3 + 8 * w.ofLp 1) ^ 2 + (9 * w.ofLp 3 + 8 * w.ofLp 2) ^ 2 := by ring
      have hnn : 0 ≤ (4 * w.ofLp 1 + 20 * w.ofLp 0) ^ 2 + (4 * w.ofLp 2 - 9 * w.ofLp 0) ^ 2 +
          (4 * w.ofLp 3 + 8 * w.ofLp 0) ^ 2 + (-20 * w.ofLp 2 - 9 * w.ofLp 1) ^ 2 +
          (-20 * w.ofLp 3 + 8 * w.ofLp 1) ^ 2 + (9 * w.ofLp 3 + 8 * w.ofLp 2) ^ 2 := by
        positivity
      rw [hwnorm]; linarith
    have hc3 : (-4 * w.ofLp 0 + 20 * w.ofLp 1 - 8 * w.ofLp 2 + 9 * w.ofLp 3) ^ 2 ≤
        561 * ‖w‖ ^ 2 := by
      have hid : 561 * (w.ofLp 0 * w.ofLp 0 + w.ofLp 1 * w.ofLp 1 +
          w.ofLp 2 * w.ofLp 2 + w.ofLp 3 * w.ofLp 3) -
          (-4 * w.ofLp 0 + 20 * w.ofLp 1 - 8 * w.ofLp 2 + 9 * w.ofLp 3) ^ 2 =
          (-4 * w.ofLp 1 - 20 * w.ofLp 0) ^ 2 + (-4 * w.ofLp 2 + 8 * w.ofLp 0) ^ 2 +
          (-4 * w.ofLp 3 - 9 * w.ofLp 0) ^ 2 + (20 * w.ofLp 2 + 8 * w.ofLp 1) ^ 2 +
          (20 * w.ofLp 3 - 9 * w.ofLp 1) ^ 2 + (-8 * w.ofLp 3 - 9 * w.ofLp 2) ^ 2 := by ring
      have hnn : 0 ≤ (-4 * w.ofLp 1 - 20 * w.ofLp 0) ^ 2 + (-4 * w.ofLp 2 + 8 * w.ofLp 0) ^ 2 +
          (-4 * w.ofLp 3 - 9 * w.ofLp 0) ^ 2 + (20 * w.ofLp 2 + 8 * w.ofLp 1) ^ 2 +
          (20 * w.ofLp 3 - 9 * w.ofLp 1) ^ 2 + (-8 * w.ofLp 3 - 9 * w.ofLp 2) ^ 2 := by
        positivity
      rw [hwnorm]; linarith
    simp only [← sq]
    linarith [sq_nonneg ‖w‖]
  nlinarith only [hsq, norm_nonneg (lqCoopHess (lqCoopHess w)), norm_nonneg w]

/-- **Proposition 4, Part 1 (Global Weak-Wolfe Convergence) on `lqCoop`**: damped Algorithm 1
iterates `z (i + 1) = z i + (1 / 2) • stagewiseNewtonStep ... (z i)` satisfy weak Wolfe line-search
conditions with `δ = 1 / 4, σ = 3 / 4`, yielding `‖∇ J(z i)‖ → 0` and cluster-point stationarity
at `lqCoop_zStar`. -/
theorem lqCoop_global_weakWolfe_convergence :
    let z : ℕ → TrajectoryVec 2 1 1 1 := Nat.rec lqCoop_z0 fun _ w ↦
      w + (1 / 2 : ℝ) • stagewiseNewtonStep 2 1 lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT
        lqCoop_xHat0 lqCoop_uPast lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R w
    Tendsto
      (fun i ↦ ‖gradient (trajObjective 2 1 lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT
        lqCoop_xHat0 lqCoop_uPast lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R) (z i)‖)
      atTop (𝓝 0) ∧
    IsStationaryPoint 2 1 lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT lqCoop_xHat0 lqCoop_uPast
      lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R lqCoop_zStar := by
  let z : ℕ → TrajectoryVec 2 1 1 1 := Nat.rec lqCoop_z0 fun _ w ↦
    w + (1 / 2 : ℝ) • stagewiseNewtonStep 2 1 lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT
      lqCoop_xHat0 lqCoop_uPast lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R w
  have hz_step : ∀ i, z (i + 1) = z i + (1 / 2 : ℝ) • stagewiseNewtonStep 2 1 lqCoop_mu lqCoop_f
      lqCoop_h lqCoop_ℓ lqCoop_ℓT lqCoop_xHat0 lqCoop_uPast lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R
      (z i) := fun _ ↦ rfl
  have hz_sub : ∀ i, z i - lqCoop_zStar = (1 / 2 : ℝ) ^ i • (lqCoop_z0 - lqCoop_zStar) := by
    intro i; induction i with
    | zero => simp [z]
    | succ i ih =>
      rw [hz_step, lqCoop_stagewiseNewtonStep_eq_sub, pow_succ', mul_smul]
      have h1 : (z i + (1 / 2 : ℝ) • (lqCoop_zStar - z i)) - lqCoop_zStar =
          (1 / 2 : ℝ) • (z i - lqCoop_zStar) := by module
      rw [h1, ih]
  have hz_ne : ∀ i, z i ≠ lqCoop_zStar := by
    intro i heq
    have h0 := hz_sub i
    rw [heq, sub_self, eq_comm, smul_eq_zero] at h0
    rcases h0 with hp | hdiff
    · exact (pow_ne_zero i (by norm_num)) hp
    · have hc := congr_arg
        (fun w : TrajectoryVec 2 1 1 1 ↦ unpackState w 0 0) (sub_eq_zero.mp hdiff)
      simp [lqCoop_z0, lqCoop_zStar] at hc
  have htend := global_weakWolfe_convergence_trajObjective (by norm_num : 1 ≤ 2) lqCoop_mu
    lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT lqCoop_xHat0 lqCoop_uPast lqCoop_yMeas
    lqCoop_P (lqCoop_P_eq_one ▸ isSymm_one) lqCoop_Q
    (fun j _ ↦ lqCoop_Q_eq_one (j + 1) ▸ isSymm_one)
    lqCoop_R (fun j _ ↦ lqCoop_R_eq_one j ▸ isSymm_one)
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 95) (by norm_num : (0 : ℝ) < 1)
    hz_step
    (fun _ ↦ lqCoop_stagewiseNonsingular _ _)
    (fun _ j _ ↦ (lqCoop_f_contDiff j).contDiffAt.of_le (by norm_num))
    (fun _ j _ ↦ (lqCoop_h_contDiff j).contDiffAt.of_le (by norm_num))
    (fun _ j _ ↦ (lqCoop_ℓ_contDiff j).contDiffAt.of_le (by norm_num))
    (fun _ ↦ lqCoop_ℓT_contDiff.contDiffAt.of_le (by norm_num))
    (fun i v ↦ by
      have hv := lqCoop_norm_le_hess v
      have hfd : ‖fderiv ℝ (fderiv ℝ (trajObjective 2 1 lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ
          lqCoop_ℓT lqCoop_xHat0 lqCoop_uPast lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R)) (z i) v‖ =
          ‖lqCoopHess v‖ := by
        have heq : fderiv ℝ (fderiv ℝ (trajObjective 2 1 lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ
            lqCoop_ℓT lqCoop_xHat0 lqCoop_uPast lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R))
            (z i) v =
            InnerProductSpace.toDual ℝ (TrajectoryVec 2 1 1 1) (lqCoopHess v) := by
          ext w; rw [lqCoop_sndFDeriv_eval, InnerProductSpace.toDual_apply_apply]
        rw [heq, LinearIsometryEquiv.norm_map]
      linarith)
    (fun i h0 ↦ by
      apply hz_ne i
      apply sub_eq_zero.mp
      apply lqCoopHess_injective
      rw [map_zero, ← lqCoop_gradient_eq]
      have hg := (contDiffAt_trajObjective 2 1 lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT
        lqCoop_xHat0 lqCoop_uPast lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R (z i)
        (fun j _ ↦ (lqCoop_f_contDiff j).contDiffAt.of_le (by norm_num))
        (fun j _ ↦ (lqCoop_h_contDiff j).contDiffAt.of_le (by norm_num))
        (fun j _ ↦ (lqCoop_ℓ_contDiff j).contDiffAt.of_le (by norm_num))
        (lqCoop_ℓT_contDiff.contDiffAt.of_le (by norm_num))).differentiableAt
        two_ne_zero
      have heq := DFunLike.congr_fun h0 (gradient (trajObjective 2 1 lqCoop_mu lqCoop_f lqCoop_h
        lqCoop_ℓ lqCoop_ℓT lqCoop_xHat0 lqCoop_uPast lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R)
        (z i))
      rw [hg.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply,
        real_inner_self_eq_norm_sq, zero_apply] at heq
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp heq))
    (fun i ↦ by
      have hray : (fun s : ℝ ↦ meritFunction 2 1 lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT
          lqCoop_xHat0 lqCoop_uPast lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R
          (z i + s • stagewiseNewtonStep 2 1 lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT
            lqCoop_xHat0 lqCoop_uPast lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R (z i))) =
          fun s : ℝ ↦ (1 - s) ^ 2 * ((1 / 2 : ℝ) * ‖lqCoopHess (z i - lqCoop_zStar)‖ ^ 2) := by
        ext s
        rw [lqCoop_merit_eq, lqCoop_stagewiseNewtonStep_eq_sub]
        have hdiff : z i + s • (lqCoop_zStar - z i) - lqCoop_zStar =
            (1 - s) • (z i - lqCoop_zStar) := by module
        rw [hdiff, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
      let c : ℝ := (1 / 2 : ℝ) * ‖lqCoopHess (z i - lqCoop_zStar)‖ ^ 2
      have hc : 0 ≤ c := by positivity
      have hd : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2 * c) (2 * (s - 1) * c) s := fun s ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s := by
          simpa using (hasDerivAt_id s).const_sub 1
        have h2 := (h1.pow 2).mul_const c
        refine h2.congr_deriv ?_
        simp; ring
      rw [hray, Optimization.satisfiesWeakWolfe_iff_of_hasDerivAt (hd 0) (hd (1 / 2))]
      refine ⟨by norm_num, ?_, ?_⟩
      · have h1 : (1 - (1 / 2 : ℝ)) ^ 2 * c = (1 / 4 : ℝ) * c := by ring
        have h2 : (1 - (0 : ℝ)) ^ 2 * c + (1 / 4 : ℝ) * (1 / 2 : ℝ) * (2 * (0 - 1) * c) =
            (3 / 4 : ℝ) * c := by ring
        rw [h1, h2]; linarith
      · have h1 : (3 / 4 : ℝ) * (2 * (0 - 1) * c) = -(3 / 2 : ℝ) * c := by ring
        have h2 : 2 * ((1 / 2 : ℝ) - 1) * c = -c := by ring
        rw [h1, h2]; linarith)
    (fun u _ v _ ↦ by
      rw [lqCoop_merit_gradient_eq, lqCoop_merit_gradient_eq, ← map_sub, ← map_sub]
      simpa [sub_sub_sub_cancel_right] using lqCoopHess_norm_le_95 (u - v))
  refine ⟨htend, ?_⟩
  have hclust : Tendsto z atTop (𝓝 lqCoop_zStar) := by
    have hpow : Tendsto (fun i : ℕ ↦ (1 / 2 : ℝ) ^ i • (lqCoop_z0 - lqCoop_zStar)) atTop
        (𝓝 ((0 : ℝ) • (lqCoop_z0 - lqCoop_zStar))) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).smul_const _
    simp only [zero_smul] at hpow
    have hdiff : Tendsto (fun i ↦ z i - lqCoop_zStar) atTop (𝓝 0) := by
      simpa only [hz_sub] using hpow
    simpa only [sub_add_cancel, zero_add] using hdiff.add_const lqCoop_zStar
  have hcdStar := contDiffAt_trajObjective (m := 2) 2 1 lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ
    lqCoop_ℓT lqCoop_xHat0 lqCoop_uPast lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R lqCoop_zStar
    (fun j _ ↦ (lqCoop_f_contDiff j).contDiffAt.of_le (by norm_num))
    (fun j _ ↦ (lqCoop_h_contDiff j).contDiffAt.of_le (by norm_num))
    (fun j _ ↦ (lqCoop_ℓ_contDiff j).contDiffAt.of_le (by norm_num))
    (lqCoop_ℓT_contDiff.contDiffAt.of_le (by norm_num))
  have hgrad_cont : ContinuousAt (gradient (trajObjective 2 1 lqCoop_mu lqCoop_f lqCoop_h
      lqCoop_ℓ lqCoop_ℓT lqCoop_xHat0 lqCoop_uPast lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R))
      lqCoop_zStar := by
    have hfun : gradient (trajObjective 2 1 lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT
        lqCoop_xHat0 lqCoop_uPast lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R) =
        fun y ↦ lqCoopHess (y - lqCoop_zStar) := funext lqCoop_gradient_eq
    rw [hfun]
    exact lqCoopHess.continuous.continuousAt.comp (continuousAt_id.sub continuousAt_const)
  exact cluster_point_isStationaryPoint_of_tendsto_norm_gradient htend hclust.mapClusterPt
    (hcdStar.differentiableAt two_ne_zero) hgrad_cont

/-- **Proposition 4, Part 2 (Local Quadratic Convergence) on `lqCoop`**: undamped Algorithm 1
iterates `z (i + 1) = z i + stagewiseNewtonStep ... (z i)` converge quadratically to the
nondegenerate critical point `lqCoop_zStar`. -/
theorem lqCoop_local_quadratic_convergence :
    ∃ r > 0, ∃ C > 0, ∀ z : ℕ → TrajectoryVec 2 1 1 1,
      z 0 ∈ Metric.ball lqCoop_zStar r →
      (∀ i, z (i + 1) = z i + stagewiseNewtonStep 2 1 lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ
        lqCoop_ℓT lqCoop_xHat0 lqCoop_uPast lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R (z i)) →
      (∀ i, z i ∈ Metric.ball lqCoop_zStar r) ∧
      (∀ i, ‖z i - lqCoop_zStar‖ ≤ (C * ‖z 0 - lqCoop_zStar‖) ^ (2 ^ i) / C) ∧
      Tendsto z atTop (𝓝 lqCoop_zStar) := by
  let e1 : TrajectoryVec 2 1 1 1 ≃L[ℝ] TrajectoryVec 2 1 1 1 :=
    (LinearEquiv.ofInjectiveEndo lqCoopHess.toLinearMap
      lqCoopHess_injective).toContinuousLinearEquiv
  let e : TrajectoryVec 2 1 1 1 ≃L[ℝ] (TrajectoryVec 2 1 1 1 →L[ℝ] ℝ) :=
    e1.trans (InnerProductSpace.toDual ℝ (TrajectoryVec 2 1 1 1)).toContinuousLinearEquiv
  have hinv : (fderiv ℝ (fderiv ℝ (trajObjective 2 1 lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ
      lqCoop_ℓT lqCoop_xHat0 lqCoop_uPast lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R))
      lqCoop_zStar).IsInvertible := by
    have heq : (e : TrajectoryVec 2 1 1 1 →L[ℝ] (TrajectoryVec 2 1 1 1 →L[ℝ] ℝ)) =
        fderiv ℝ (fderiv ℝ (trajObjective 2 1 lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT
          lqCoop_xHat0 lqCoop_uPast lqCoop_yMeas lqCoop_P lqCoop_Q lqCoop_R)) lqCoop_zStar := by
      ext v w
      rw [lqCoop_sndFDeriv_eval]
      simp [e, e1, InnerProductSpace.toDual_apply_apply]
    rw [← heq]
    exact ContinuousLinearMap.isInvertible_equiv
  exact local_quadratic_convergence_stagewiseNewton_of_contDiffAt_three
    (by norm_num : 1 ≤ 2) lqCoop_mu lqCoop_f lqCoop_h lqCoop_ℓ lqCoop_ℓT lqCoop_xHat0
    lqCoop_uPast lqCoop_yMeas lqCoop_P (lqCoop_P_eq_one ▸ isSymm_one)
    lqCoop_Q (fun j _ ↦ lqCoop_Q_eq_one (j + 1) ▸ isSymm_one)
    lqCoop_R (fun j _ ↦ lqCoop_R_eq_one j ▸ isSymm_one)
    (fun j _ ↦ (lqCoop_f_contDiff j).contDiffAt)
    (fun j _ ↦ (lqCoop_h_contDiff j).contDiffAt)
    (fun j _ ↦ (lqCoop_ℓ_contDiff j).contDiffAt)
    lqCoop_ℓT_contDiff.contDiffAt
    ((isStationaryPoint_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp
      (lqCoop_zStar_isGlobalMin lqCoop_zStar).1)
    hinv one_pos (fun _ _ ↦ lqCoop_stagewiseNonsingular _ _)

end CooperativeWitness

end Papers.arxiv_2206_11341
