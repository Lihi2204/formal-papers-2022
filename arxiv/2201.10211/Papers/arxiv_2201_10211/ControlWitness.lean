module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spyridon Pougkakiotis, Jacek Gondzio, and
   Dionysios S. Kalogerias, "An active-set method for sparse approximations. Part I: Separable
   $\ell_1$ terms", arXiv:2201.10211v2, https://arxiv.org/abs/2201.10211. Original paper copyright
   (c) 2022-2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and
   proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_2201_10211.ActiveSetPreconditioner
public import Papers.arxiv_2201_10211.SemismoothNewton
public import Papers.arxiv_2201_10211.WarmStart

/-!
# Clarke–SQD Bridge, PDE-Constrained Optimal Control Discretization, and Joint Witness

This module formalizes under standard Lean axioms the exact bridge between the Clarke semismooth
Newton (`SSN`) operator equation and the active-set symmetric quasi-definite (`SQD`) Schur-reduced
linear system, the finite-element Galerkin and nodal-quadrature discretization of $L^1/L^2$-
regularized PDE-constrained optimal control into the primal-dual problem pair, unconditional
primal-dual feasibility, KKT attainment, and strong duality for nonsingular discrete PDE operators,
and a single joint intended-domain witness on a two-node Poisson optimal control problem unifying
every algorithmic and spectral component of the formalization:

1. **Clarke SSN matrix bundle to active-set SQD system bridge**:
   `ssnClarkeMatrix_activeSet_mem`, `ssn_clarke_system_iff_saddle_system`,
   `ssn_clarke_system_iff_reduced_sqd_system`, `isUnit_ssnClarkeMatrix_activeSet`,
   `existsUnique_ssn_clarke_system`, and `ssn_reduced_sqd_sol_zero_krylov_residual`.
2. **Discretized PDE-constrained optimal control embedding and unconditional duality**:
   `pdeControlVec`, `pdeControlState`, `pdeControlInput`, `pdeControlEquiv`, `pdeControlHessian`,
   `pdeControlCost`, `pdeControlL1Matrix`, `pdeControlLower`, `pdeControlUpper`,
   `pdeControlConstraintMatrix`, `pdeControlRHS`, proving `posSemidef_pdeControlHessian`,
   `posDef_pdeControlHessian`, `isDiag_pdeControlL1Matrix`, `posSemidef_pdeControlL1Matrix`,
   `isExtendedBox_pdeControlBox`, `isStrictExtendedBox_pdeControlBox`,
   `pdeControl_primalObjective_eq`, `pdeControl_isUnit_of_coercive`,
   `pdeControl_isPrimalFeasible`, `pdeControl_isDualFeasible`, and
   `pdeControl_nonempty_kkt_and_strong_duality`.
3. **Master joint intended-domain non-vacuity witness**:
   `exists_pde_control_joint_intended_domain_witness`, verifying on a concrete two-node (`N = 2`,
   `n = 4`, `m = 2`) finite-element Poisson optimal control instance with non-diagonal mass matrix,
   1D Poisson stiffness matrix, unbounded state, and box-constrained control that all standing
   structural properties, primal-dual feasibility, KKT attainment, strong duality, polyhedral
   metric subregularity, `PD-PMM` global / superlinear / linear convergence, Clarke `SSN` active-set
   reduction and preconditioned spectral enclosures at $\beta_k = 100$, $\tau_k = 1 / 5$
   ($\rho_k = 500$), and `pADMM` warm-start solvability and zero-tolerance KKT recovery hold
   simultaneously.

## Main declarations

- **Clarke–SQD linear system bridge**: `ssnClarkeMatrix_activeSet_mem`,
  `ssn_clarke_system_iff_saddle_system`, `ssn_clarke_system_iff_reduced_sqd_system`,
  `isUnit_ssnClarkeMatrix_activeSet`, `existsUnique_ssn_clarke_system`,
  `ssn_reduced_sqd_sol_zero_krylov_residual`.
- **Discretized PDE optimal control data & structural theorems**: `pdeControlVec`,
  `pdeControlState`, `pdeControlInput`, `pdeControlEquiv`, `pdeControlHessian`, `pdeControlCost`,
  `pdeControlL1Matrix`, `pdeControlLower`, `pdeControlUpper`, `pdeControlConstraintMatrix`,
  `pdeControlRHS`, `posSemidef_pdeControlHessian`, `posDef_pdeControlHessian`,
  `isDiag_pdeControlL1Matrix`, `posSemidef_pdeControlL1Matrix`, `isExtendedBox_pdeControlBox`,
  `isStrictExtendedBox_pdeControlBox`, `pdeControl_primalObjective_eq`,
  `pdeControl_isUnit_of_coercive`, `pdeControl_isPrimalFeasible`, `pdeControl_isDualFeasible`,
  `pdeControl_nonempty_kkt_and_strong_duality`.
- **Master joint witness**: `exists_pde_control_joint_intended_domain_witness`.

## Source correspondence

Anchored to `SSN_PMM_report.tex` (`arXiv:2201.10211v2`):
- Section 3 & Section 3.1 (`(3.2)`–`(3.3)`, `(3.5)`–`(3.7)`, and reduced SQD system):
  `ssnClarkeMatrix_activeSet_mem`, `ssn_clarke_system_iff_saddle_system`,
  `ssn_clarke_system_iff_reduced_sqd_system`, `isUnit_ssnClarkeMatrix_activeSet`,
  `existsUnique_ssn_clarke_system`, `ssn_reduced_sqd_sol_zero_krylov_residual`.
- Section 5 (`(5.2)` `\label{generic inverse problem}`, Galerkin / nodal-quadrature discretization
  into `(P)`, penalty initialization $\beta = 10^2$, $\rho = 5 \cdot 10^2$, Section 5.2.1 Poisson
  optimal control with $u_a = -2$, $u_b = 1.5$, and Section 5.2.2 convection–diffusion optimal
  control): `pdeControlHessian`, `pdeControlCost`, `pdeControlL1Matrix`, `pdeControlLower`,
  `pdeControlUpper`, `pdeControlConstraintMatrix`, `pdeControlRHS`, `pdeControl_primalObjective_eq`,
  `pdeControl_isUnit_of_coercive`, `pdeControl_isPrimalFeasible`, `pdeControl_isDualFeasible`,
  `pdeControl_nonempty_kkt_and_strong_duality`, `exists_pde_control_joint_intended_domain_witness`.
-/

@[expose] public section

open Bornology BoxProjection Filter Matrix MonotoneOperator Set Topology VariationalAnalysis
open scoped BigOperators InnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2201_10211

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
local notation "SqMat " n:arg => Matrix (Fin n) (Fin n) ℝ
local notation "Mat[" m ", " n "]" => Matrix (Fin m) (Fin n) ℝ

/-! ### 1. Clarke SSN Matrix Bundle Membership and Active-Set SQD System Bridge -/

section ClarkeSQDBridge

variable {n m : ℕ}

/-- **Active-set Clarke bundle membership**: for positive semidefinite `D`, nonempty extended box
`IsExtendedBox l u`, and positive step parameter `0 < ζ`, the explicit active-set matrix
`ssnClarkeMatrix ζ β A (ssnProxDiag c Q D l u A ρ β ζ xk zk x y) (ssnHessian Q l u ρ β zk x)`
belongs to `ssnClarkeMatrixSet c Q D l u A ρ β ζ xk zk x y`. -/
theorem ssnClarkeMatrix_activeSet_mem (c : Euc n) (Q : SqMat n) {D : SqMat n}
    (hD_psd : D.PosSemidef) {l u : Fin n → EReal} (hBox : IsExtendedBox l u)
    (A : Mat[m, n]) (ρ β : ℝ) {ζ : ℝ} (hζ : 0 < ζ) (xk zk x : Euc n) (y : Euc m) :
    ssnClarkeMatrix ζ β A (ssnProxDiag c Q D l u A ρ β ζ xk zk x y)
      (ssnHessian Q l u ρ β zk x) ∈ ssnClarkeMatrixSet c Q D l u A ρ β ζ xk zk x y := by
  have hmem := ssnClarkeMatrix_choice_mem_ssnClarkeMatrixSet c Q hD_psd hBox A ρ β hζ xk zk x y
  dsimp only at hmem
  rwa [ssnProxDiag_def, ssnHessian_def, ssnBoxDiag_def, ← ssnAuxPoint_def]

/-- Exact algebraic equivalence between the Clarke operator equation
`M (dx, dy) = -ssnNaturalMap ...` with active-set choices `ssnProxDiag` and `ssnHessian` and the
negated-top-row saddle-point matrix-vector system `ssnSaddleMatrix ... *ᵥ ... = ssnSaddleRHS ...`.
-/
theorem ssn_clarke_system_iff_saddle_system
    (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n]) (b : Euc m)
    (ρ β ζ : ℝ) (xk : Euc n) (yk : Euc m) (zk x : Euc n) (y : Euc m)
    (dx : Euc n) (dy : Euc m) :
    (ssnClarkeMatrix ζ β A (ssnProxDiag c Q D l u A ρ β ζ xk zk x y)
        (ssnHessian Q l u ρ β zk x)).toEuclideanLin (pairToSumVec (mkPair dx dy)) =
        -pairToSumVec (ssnNaturalMap c Q D l u A b ρ β ζ xk yk zk x y) ↔
      ssnSaddleMatrix c Q D l u A ρ β ζ xk zk x y *ᵥ Sum.elim dx.ofLp dy.ofLp =
        ssnSaddleRHS c Q D l u A b ρ β ζ xk yk zk x y := by
  have hsad := ssn_saddle_form_eq_iff c Q D l u A b ρ β ζ xk yk zk x y
    (ssnProxDiag c Q D l u A ρ β ζ xk zk x y) (ssnHessian Q l u ρ β zk x) dx dy
  dsimp only at hsad
  rw [hsad, ← ssnPrimalBlock_def, ← ssnSaddleMatrix_def, ← (WithLp.ofLp_injective 2).eq_iff]
  simp only [Matrix.toLpLin_apply, ofLp_pairToSumVec_mkPair, ssnSaddleRHS_def, ssnAuxPoint_def]

/-- **Clarke-to-reduced-SQD semismooth Newton equivalence**: for any positive step size `0 < ζ`,
`(dx, dy)` solves the exact Clarke semismooth Newton operator equation
`(ssnClarkeMatrix ζ β A (ssnProxDiag ...) (ssnHessian ...)).toEuclideanLin`
`(pairToSumVec (mkPair dx dy)) = -pairToSumVec (ssnNaturalMap ...)` if and only if its inactive
primal coordinates equal `ssnInactiveDir` and its active primal and dual coordinates solve the
reduced symmetric quasi-definite linear system governed by `ssnReducedMatrix` and `ssnReducedRHS`.
-/
theorem ssn_clarke_system_iff_reduced_sqd_system
    (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n]) (b : Euc m)
    (ρ β : ℝ) {ζ : ℝ} (hζ : 0 < ζ) (xk : Euc n) (yk : Euc m) (zk x : Euc n) (y : Euc m)
    (dx : Euc n) (dy : Euc m) :
    (ssnClarkeMatrix ζ β A (ssnProxDiag c Q D l u A ρ β ζ xk zk x y)
        (ssnHessian Q l u ρ β zk x)).toEuclideanLin (pairToSumVec (mkPair dx dy)) =
        -pairToSumVec (ssnNaturalMap c Q D l u A b ρ β ζ xk yk zk x y) ↔
      (fun i : ssnInactiveIndices c Q D l u A ρ β ζ xk zk x y ↦ dx i.1) =
        ssnInactiveDir c Q D l u A ρ β ζ xk zk x y ∧
      ssnReducedMatrix c Q D l u A ρ β ζ xk zk x y *ᵥ
          Sum.elim (fun i : ssnActiveIndices c Q D l u A ρ β ζ xk zk x y ↦ dx i.1) dy.ofLp =
        ssnReducedRHS c Q D l u A b ρ β ζ xk yk zk x y :=
  (ssn_clarke_system_iff_saddle_system c Q D l u A b ρ β ζ xk yk zk x y dx dy).trans
    (ssn_saddle_system_iff_reduced_system c Q D l u A b ρ β hζ.ne' xk yk zk x y dx dy)

/-- Nonsingularity (`IsUnit`) of the active-set Clarke SSN matrix for positive semidefinite `Q`,
`0 < ρ`, `0 < β`, and `0 < ζ`. -/
theorem isUnit_ssnClarkeMatrix_activeSet (c : Euc n) {Q : SqMat n} (hQ : Q.PosSemidef)
    (D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    {ρ β ζ : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) (hζ : 0 < ζ)
    (xk zk x : Euc n) (y : Euc m) :
    IsUnit (ssnClarkeMatrix ζ β A (ssnProxDiag c Q D l u A ρ β ζ xk zk x y)
      (ssnHessian Q l u ρ β zk x)) := by
  let S : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
    Matrix.fromBlocks (-1 : SqMat n) 0 (0 : Mat[m, n]) (1 : SqMat m)
  have hS_sq : S * S = 1 := by
    dsimp only [S]
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]
  have hS_unit : IsUnit S := isUnit_iff_exists_inv.mpr ⟨S, hS_sq⟩
  have hrel : ssnClarkeMatrix ζ β A (ssnProxDiag c Q D l u A ρ β ζ xk zk x y)
      (ssnHessian Q l u ρ β zk x) =
      S * ssnSaddleMatrix c Q D l u A ρ β ζ xk zk x y := by
    dsimp only [S]
    rw [ssnClarkeMatrix_def, ssnSaddleMatrix_def, ssnPrimalBlock_def, Matrix.fromBlocks_multiply]
    simp [neg_smul]
  rw [hrel]
  exact hS_unit.mul (isUnit_ssnSaddleMatrix c hQ D l u A hρ hβ hζ.ne' xk zk x y)

/-- Unique solvability of the exact active-set Clarke SSN operator equation for positive
semidefinite `Q`, `0 < ρ`, `0 < β`, and `0 < ζ`. -/
theorem existsUnique_ssn_clarke_system (c : Euc n) {Q : SqMat n} (hQ : Q.PosSemidef)
    (D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n]) (b : Euc m)
    {ρ β ζ : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) (hζ : 0 < ζ)
    (xk : Euc n) (yk : Euc m) (zk x : Euc n) (y : Euc m) :
    ∃! d : PrimalDualPair n m,
      (ssnClarkeMatrix ζ β A (ssnProxDiag c Q D l u A ρ β ζ xk zk x y)
          (ssnHessian Q l u ρ β zk x)).toEuclideanLin (pairToSumVec d) =
        -pairToSumVec (ssnNaturalMap c Q D l u A b ρ β ζ xk yk zk x y) := by
  obtain ⟨dStar, hdStar, huniq⟩ :=
    existsUnique_ssn_saddle_system c hQ D l u A b hρ hβ hζ xk yk zk x y
  refine ⟨dStar, ?_, fun d hd ↦ huniq d ?_⟩
  · rw [← mkPair_eta dStar]
    exact (ssn_clarke_system_iff_saddle_system c Q D l u A b ρ β ζ xk yk zk x y
      (pairX dStar) (pairY dStar)).mpr hdStar
  · rw [← mkPair_eta d] at hd
    exact (ssn_clarke_system_iff_saddle_system c Q D l u A b ρ β ζ xk yk zk x y
      (pairX d) (pairY d)).mp hd

/-- **Zero-residual Krylov admissibility of the reduced SQD Newton direction**: if `(dx, dy)` is
assembled from `ssnInactiveDir` on `ssnInactiveIndices` and an exact solution of the reduced SQD
system `ssnReducedMatrix ... *ᵥ ... = ssnReducedRHS ...`, then for `D.PosSemidef`,
`IsExtendedBox l u`, `0 < ζ`, `0 < η₁`, and any `η₂ : ℝ`, the active-set matrix belongs to
`ssnClarkeMatrixSet` and `(dx, dy)` satisfies the inexact Krylov tolerance of `IsSSNStep` with
zero linear residual. -/
theorem ssn_reduced_sqd_sol_zero_krylov_residual
    (c : Euc n) (Q : SqMat n) {D : SqMat n} (hD_psd : D.PosSemidef)
    {l u : Fin n → EReal} (hBox : IsExtendedBox l u)
    (A : Mat[m, n]) (b : Euc m) (ρ β η₂ : ℝ) {ζ η₁ : ℝ}
    (hζ : 0 < ζ) (hη₁ : 0 < η₁)
    (xk : Euc n) (yk : Euc m) (zk x : Euc n) (y : Euc m)
    {dx : Euc n} {dy : Euc m}
    (hInact : (fun i : ssnInactiveIndices c Q D l u A ρ β ζ xk zk x y ↦ dx i.1) =
      ssnInactiveDir c Q D l u A ρ β ζ xk zk x y)
    (hRed : ssnReducedMatrix c Q D l u A ρ β ζ xk zk x y *ᵥ
        Sum.elim (fun i : ssnActiveIndices c Q D l u A ρ β ζ xk zk x y ↦ dx i.1) dy.ofLp =
      ssnReducedRHS c Q D l u A b ρ β ζ xk yk zk x y) :
    let M := ssnClarkeMatrix ζ β A (ssnProxDiag c Q D l u A ρ β ζ xk zk x y)
      (ssnHessian Q l u ρ β zk x)
    M ∈ ssnClarkeMatrixSet c Q D l u A ρ β ζ xk zk x y ∧
      ‖M.toEuclideanLin (pairToSumVec (mkPair dx dy)) +
          pairToSumVec (ssnNaturalMap c Q D l u A b ρ β ζ xk yk zk x y)‖ = 0 ∧
      ‖M.toEuclideanLin (pairToSumVec (mkPair dx dy)) +
          pairToSumVec (ssnNaturalMap c Q D l u A b ρ β ζ xk yk zk x y)‖ ≤
        min η₁ (‖ssnNaturalMap c Q D l u A b ρ β ζ xk yk zk x y‖ ^ (1 + η₂)) := by
  intro M
  have hM_mem := ssnClarkeMatrix_activeSet_mem c Q hD_psd hBox A ρ β hζ xk zk x y
  have hEq := (ssn_clarke_system_iff_reduced_sqd_system c Q D l u A b ρ β hζ
    xk yk zk x y dx dy).mpr ⟨hInact, hRed⟩
  have hsum_zero : M.toEuclideanLin (pairToSumVec (mkPair dx dy)) +
      pairToSumVec (ssnNaturalMap c Q D l u A b ρ β ζ xk yk zk x y) = 0 := by
    dsimp only [M]; rw [hEq, neg_add_cancel]
  have hnorm_zero : ‖M.toEuclideanLin (pairToSumVec (mkPair dx dy)) +
      pairToSumVec (ssnNaturalMap c Q D l u A b ρ β ζ xk yk zk x y)‖ = 0 := by
    rw [hsum_zero, norm_zero]
  refine ⟨hM_mem, hnorm_zero, ?_⟩
  rw [hnorm_zero]
  exact le_min hη₁.le (Real.rpow_nonneg (norm_nonneg _) (1 + η₂))

end ClarkeSQDBridge

/-! ### 2. Discretized PDE-Constrained Optimal Control Embedding and Unconditional Duality -/

section PDEOptimalControlDiscretization

variable {N : ℕ}

private lemma finSumFinEquiv_symm_addNat (i : Fin N) :
    finSumFinEquiv.symm (Fin.addNat i N) = Sum.inr i := by
  have h : Fin.addNat i N = finSumFinEquiv (Sum.inr i) := by ext; simp [Nat.add_comm]
  rw [h, Equiv.symm_apply_apply]

private lemma sum_fin_add_fin (f : Fin (N + N) → ℝ) :
    (∑ k : Fin (N + N), f k) =
      (∑ i : Fin N, f (Fin.castAdd N i)) + (∑ i : Fin N, f (Fin.addNat i N)) := by
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp

/-- Stacks discrete state nodal values `y_s : EuclideanSpace ℝ (Fin N)` and discrete control nodal
values `u_c : EuclideanSpace ℝ (Fin N)` into `EuclideanSpace ℝ (Fin (N + N))` via
`finSumFinEquiv : Fin N ⊕ Fin N ≃ Fin (N + N)`. -/
noncomputable def pdeControlVec (y_s u_c : Euc N) : Euc (N + N) :=
  WithLp.toLp 2 (Sum.elim y_s.ofLp u_c.ofLp ∘ finSumFinEquiv.symm)

/-- Extracts the discrete state block `y_s : EuclideanSpace ℝ (Fin N)` from a stacked primal vector
`x : EuclideanSpace ℝ (Fin (N + N))`. -/
noncomputable def pdeControlState (x : Euc (N + N)) : Euc N :=
  WithLp.toLp 2 (fun i : Fin N ↦ x (Fin.castAdd N i))

/-- Extracts the discrete control block `u_c : EuclideanSpace ℝ (Fin N)` from a stacked primal
vector `x : EuclideanSpace ℝ (Fin (N + N))`. -/
noncomputable def pdeControlInput (x : Euc (N + N)) : Euc N :=
  WithLp.toLp 2 (fun i : Fin N ↦ x (Fin.addNat i N))

theorem pdeControlVec_def (y_s u_c : Euc N) :
    pdeControlVec y_s u_c = WithLp.toLp 2 (Sum.elim y_s.ofLp u_c.ofLp ∘ finSumFinEquiv.symm) := rfl

theorem pdeControlState_def (x : Euc (N + N)) :
    pdeControlState x = WithLp.toLp 2 (fun i : Fin N ↦ x (Fin.castAdd N i)) := rfl

theorem pdeControlInput_def (x : Euc (N + N)) :
    pdeControlInput x = WithLp.toLp 2 (fun i : Fin N ↦ x (Fin.addNat i N)) := rfl

@[simp, grind =] theorem pdeControlVec_castAdd (y_s u_c : Euc N) (i : Fin N) :
    pdeControlVec y_s u_c (Fin.castAdd N i) = y_s i := by
  simp [pdeControlVec_def]

@[simp, grind =] theorem pdeControlVec_addNat (y_s u_c : Euc N) (i : Fin N) :
    pdeControlVec y_s u_c (Fin.addNat i N) = u_c i := by
  simp [pdeControlVec_def, finSumFinEquiv_symm_addNat]

@[simp, grind =] theorem pdeControlState_apply (x : Euc (N + N)) (i : Fin N) :
    pdeControlState x i = x (Fin.castAdd N i) := rfl

@[simp, grind =] theorem pdeControlInput_apply (x : Euc (N + N)) (i : Fin N) :
    pdeControlInput x i = x (Fin.addNat i N) := rfl

@[simp, grind =] theorem pdeControlState_pdeControlVec (y_s u_c : Euc N) :
    pdeControlState (pdeControlVec y_s u_c) = y_s := by
  ext i; simp

@[simp, grind =] theorem pdeControlInput_pdeControlVec (y_s u_c : Euc N) :
    pdeControlInput (pdeControlVec y_s u_c) = u_c := by
  ext i; simp

@[simp, grind =] theorem pdeControlVec_state_input (x : Euc (N + N)) :
    pdeControlVec (pdeControlState x) (pdeControlInput x) = x := by
  ext k
  obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective k <;> simp

@[simp, grind =] theorem pdeControlVec_zero :
    pdeControlVec (0 : Euc N) (0 : Euc N) = 0 := by
  ext k
  obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective k <;> simp

@[simp, grind =] theorem pdeControlVec_add (y₁ u₁ y₂ u₂ : Euc N) :
    pdeControlVec (y₁ + y₂) (u₁ + u₂) = pdeControlVec y₁ u₁ + pdeControlVec y₂ u₂ := by
  ext k
  obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective k <;> simp

@[simp, grind =] theorem pdeControlVec_sub (y₁ u₁ y₂ u₂ : Euc N) :
    pdeControlVec (y₁ - y₂) (u₁ - u₂) = pdeControlVec y₁ u₁ - pdeControlVec y₂ u₂ := by
  ext k
  obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective k <;> simp

@[simp, grind =] theorem pdeControlVec_neg (y_s u_c : Euc N) :
    pdeControlVec (-y_s) (-u_c) = -pdeControlVec y_s u_c := by
  ext k
  obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective k <;> simp

@[simp, grind =] theorem pdeControlVec_smul (r : ℝ) (y_s u_c : Euc N) :
    pdeControlVec (r • y_s) (r • u_c) = r • pdeControlVec y_s u_c := by
  ext k
  obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective k <;> simp

/-- Euclidean inner-product decomposition for stacked state-control vectors. -/
theorem inner_pdeControlVec (y₁ u₁ y₂ u₂ : Euc N) :
    ⟪pdeControlVec y₁ u₁, pdeControlVec y₂ u₂⟫_ℝ = ⟪y₁, y₂⟫_ℝ + ⟪u₁, u₂⟫_ℝ := by
  rw [PiLp.inner_apply, sum_fin_add_fin, PiLp.inner_apply, PiLp.inner_apply]
  simp

/-- Squared Euclidean norm decomposition for stacked state-control vectors. -/
@[simp, grind =] theorem norm_pdeControlVec_sq (y_s u_c : Euc N) :
    ‖pdeControlVec y_s u_c‖ ^ 2 = ‖y_s‖ ^ 2 + ‖u_c‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, sum_fin_add_fin,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp

/-- Canonical linear isometric equivalence between the state-control product `PrimalDualPair N N`
and the stacked primal space `EuclideanSpace ℝ (Fin (N + N))`. -/
noncomputable def pdeControlEquiv : PrimalDualPair N N ≃ₗᵢ[ℝ] Euc (N + N) where
  toFun p := pdeControlVec (pairX p) (pairY p)
  invFun x := mkPair (pdeControlState x) (pdeControlInput x)
  map_add' p q := by simp
  map_smul' r p := by simp
  left_inv p := by ext i <;> simp
  right_inv x := by simp
  norm_map' p := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖pdeControlVec (pairX p) (pairY p)‖ ^ 2 = ‖p‖ ^ 2
    rw [norm_pdeControlVec_sq, norm_sq_primalDualPair]

@[simp, grind =] theorem pdeControlEquiv_apply (p : PrimalDualPair N N) :
    pdeControlEquiv p = pdeControlVec (pairX p) (pairY p) := rfl

@[simp, grind =] theorem pdeControlEquiv_symm_apply (x : Euc (N + N)) :
    pdeControlEquiv.symm x = mkPair (pdeControlState x) (pdeControlInput x) := rfl

/-- Discretized PDE-control quadratic Hessian
$Q = \begin{bmatrix} M_{\mathrm{mass}} & 0 \\ 0 & \alpha_2 M_{\mathrm{mass}} \end{bmatrix}$
reindexed on `Fin (N + N)` via `finSumFinEquiv`. -/
noncomputable def pdeControlHessian (M_mass : SqMat N) (α₂ : ℝ) : SqMat (N + N) :=
  (Matrix.fromBlocks M_mass 0 0 (α₂ • M_mass)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem pdeControlHessian_def (M_mass : SqMat N) (α₂ : ℝ) :
    pdeControlHessian M_mass α₂ =
      (Matrix.fromBlocks M_mass 0 0 (α₂ • M_mass)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := rfl

@[simp, grind =] theorem pdeControlHessian_castAdd_castAdd (M_mass : SqMat N) (α₂ : ℝ)
    (i j : Fin N) :
    pdeControlHessian M_mass α₂ (Fin.castAdd N i) (Fin.castAdd N j) = M_mass i j := by
  simp [pdeControlHessian_def]

@[simp, grind =] theorem pdeControlHessian_castAdd_addNat (M_mass : SqMat N) (α₂ : ℝ)
    (i j : Fin N) :
    pdeControlHessian M_mass α₂ (Fin.castAdd N i) (Fin.addNat j N) = 0 := by
  simp [pdeControlHessian_def, finSumFinEquiv_symm_addNat]

@[simp, grind =] theorem pdeControlHessian_addNat_castAdd (M_mass : SqMat N) (α₂ : ℝ)
    (i j : Fin N) :
    pdeControlHessian M_mass α₂ (Fin.addNat i N) (Fin.castAdd N j) = 0 := by
  simp [pdeControlHessian_def, finSumFinEquiv_symm_addNat]

@[simp, grind =] theorem pdeControlHessian_addNat_addNat (M_mass : SqMat N) (α₂ : ℝ)
    (i j : Fin N) :
    pdeControlHessian M_mass α₂ (Fin.addNat i N) (Fin.addNat j N) = α₂ * M_mass i j := by
  simp [pdeControlHessian_def, finSumFinEquiv_symm_addNat]

/-- Action of `pdeControlHessian M_mass α₂` on a stacked state-control vector. -/
@[simp, grind =] theorem pdeControlHessian_toEuclideanLin (M_mass : SqMat N) (α₂ : ℝ)
    (y_s u_c : Euc N) :
    (pdeControlHessian M_mass α₂).toEuclideanLin (pdeControlVec y_s u_c) =
      pdeControlVec (M_mass.toEuclideanLin y_s) (α₂ • M_mass.toEuclideanLin u_c) := by
  ext k
  obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective k
  · simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, sum_fin_add_fin]
  · simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, sum_fin_add_fin, Finset.mul_sum,
      mul_assoc]

/-- Discretized PDE-control linear objective vector $c = (-M_{\mathrm{mass}} \bar{y},\, 0)$
encoding the cross-term of the $L^2$ tracking misfit $\frac{1}{2}\|y - \bar{y}\|_{M}^2$. -/
noncomputable def pdeControlCost (M_mass : SqMat N) (y_bar : Euc N) : Euc (N + N) :=
  pdeControlVec (-(M_mass.toEuclideanLin y_bar)) 0

theorem pdeControlCost_def (M_mass : SqMat N) (y_bar : Euc N) :
    pdeControlCost M_mass y_bar = pdeControlVec (-(M_mass.toEuclideanLin y_bar)) 0 := rfl

@[simp, grind =] theorem pdeControlCost_castAdd (M_mass : SqMat N) (y_bar : Euc N) (i : Fin N) :
    pdeControlCost M_mass y_bar (Fin.castAdd N i) = -(M_mass.toEuclideanLin y_bar i) := by
  rw [pdeControlCost_def, pdeControlVec_castAdd, PiLp.neg_apply]

@[simp, grind =] theorem pdeControlCost_addNat (M_mass : SqMat N) (y_bar : Euc N) (i : Fin N) :
    pdeControlCost M_mass y_bar (Fin.addNat i N) = 0 := by
  rw [pdeControlCost_def, pdeControlVec_addNat, PiLp.zero_apply]

/-- Nodal-quadrature separable $\ell_1$ weight matrix
$D = \mathrm{Diag}(0, \ldots, 0, \alpha_1 w_1, \ldots, \alpha_1 w_N)$, vanishing on state
coordinates and weighting control coordinates by $\alpha_1 w_i$. -/
noncomputable def pdeControlL1Matrix (w_quad : Fin N → ℝ) (α₁ : ℝ) : SqMat (N + N) :=
  Matrix.diagonal
    (Sum.elim (fun _ : Fin N ↦ (0 : ℝ)) (fun i : Fin N ↦ α₁ * w_quad i) ∘ finSumFinEquiv.symm)

theorem pdeControlL1Matrix_def (w_quad : Fin N → ℝ) (α₁ : ℝ) :
    pdeControlL1Matrix w_quad α₁ =
      Matrix.diagonal (Sum.elim (fun _ : Fin N ↦ (0 : ℝ)) (fun i : Fin N ↦ α₁ * w_quad i) ∘
        finSumFinEquiv.symm) := rfl

@[simp, grind =] theorem pdeControlL1Matrix_castAdd_self (w_quad : Fin N → ℝ) (α₁ : ℝ)
    (i : Fin N) :
    pdeControlL1Matrix w_quad α₁ (Fin.castAdd N i) (Fin.castAdd N i) = 0 := by
  simp [pdeControlL1Matrix_def]

@[simp, grind =] theorem pdeControlL1Matrix_addNat_self (w_quad : Fin N → ℝ) (α₁ : ℝ)
    (i : Fin N) :
    pdeControlL1Matrix w_quad α₁ (Fin.addNat i N) (Fin.addNat i N) = α₁ * w_quad i := by
  simp [pdeControlL1Matrix_def, finSumFinEquiv_symm_addNat]

@[simp, grind =] theorem pdeControlL1Matrix_apply_of_ne (w_quad : Fin N → ℝ) (α₁ : ℝ)
    {k₁ k₂ : Fin (N + N)} (h : k₁ ≠ k₂) :
    pdeControlL1Matrix w_quad α₁ k₁ k₂ = 0 :=
  Matrix.diagonal_apply_ne _ h

/-- Extended-real lower bound vector $(-\infty, \ldots, -\infty, u_{a,1}, \ldots, u_{a,N})$ with
unbounded state and lower control bounds `u_a`. -/
noncomputable def pdeControlLower (u_a : Fin N → ℝ) : Fin (N + N) → EReal :=
  Sum.elim (fun _ : Fin N ↦ (⊥ : EReal)) (fun i : Fin N ↦ (u_a i : EReal)) ∘ finSumFinEquiv.symm

/-- Extended-real upper bound vector $(+\infty, \ldots, +\infty, u_{b,1}, \ldots, u_{b,N})$ with
unbounded state and upper control bounds `u_b`. -/
noncomputable def pdeControlUpper (u_b : Fin N → ℝ) : Fin (N + N) → EReal :=
  Sum.elim (fun _ : Fin N ↦ (⊤ : EReal)) (fun i : Fin N ↦ (u_b i : EReal)) ∘ finSumFinEquiv.symm

theorem pdeControlLower_def (u_a : Fin N → ℝ) :
    pdeControlLower u_a =
      Sum.elim (fun _ : Fin N ↦ (⊥ : EReal)) (fun i : Fin N ↦ (u_a i : EReal)) ∘
        finSumFinEquiv.symm := rfl

theorem pdeControlUpper_def (u_b : Fin N → ℝ) :
    pdeControlUpper u_b =
      Sum.elim (fun _ : Fin N ↦ (⊤ : EReal)) (fun i : Fin N ↦ (u_b i : EReal)) ∘
        finSumFinEquiv.symm := rfl

@[simp, grind =] theorem pdeControlLower_castAdd (u_a : Fin N → ℝ) (i : Fin N) :
    pdeControlLower u_a (Fin.castAdd N i) = ⊥ := by
  simp [pdeControlLower_def]

@[simp, grind =] theorem pdeControlLower_addNat (u_a : Fin N → ℝ) (i : Fin N) :
    pdeControlLower u_a (Fin.addNat i N) = (u_a i : EReal) := by
  simp [pdeControlLower_def, finSumFinEquiv_symm_addNat]

@[simp, grind =] theorem pdeControlUpper_castAdd (u_b : Fin N → ℝ) (i : Fin N) :
    pdeControlUpper u_b (Fin.castAdd N i) = ⊤ := by
  simp [pdeControlUpper_def]

@[simp, grind =] theorem pdeControlUpper_addNat (u_b : Fin N → ℝ) (i : Fin N) :
    pdeControlUpper u_b (Fin.addNat i N) = (u_b i : EReal) := by
  simp [pdeControlUpper_def, finSumFinEquiv_symm_addNat]

/-- Discretized PDE equality-constraint matrix $A = [K_{\mathrm{pde}}\;\; B_{\mathrm{ctrl}}]$
representing $K_{\mathrm{pde}} y + B_{\mathrm{ctrl}} u = g_{\mathrm{rhs}}$. -/
noncomputable def pdeControlConstraintMatrix (K_pde B_ctrl : SqMat N) : Mat[N, N + N] :=
  (Matrix.fromCols K_pde B_ctrl).submatrix id finSumFinEquiv.symm

/-- Discretized PDE right-hand side load vector $b = g_{\mathrm{rhs}}$. -/
def pdeControlRHS (g_rhs : Euc N) : Euc N := g_rhs

theorem pdeControlConstraintMatrix_def (K_pde B_ctrl : SqMat N) :
    pdeControlConstraintMatrix K_pde B_ctrl =
      (Matrix.fromCols K_pde B_ctrl).submatrix id finSumFinEquiv.symm := rfl

theorem pdeControlRHS_def (g_rhs : Euc N) : pdeControlRHS g_rhs = g_rhs := rfl

@[simp, grind =] theorem pdeControlRHS_apply (g_rhs : Euc N) (i : Fin N) :
    pdeControlRHS g_rhs i = g_rhs i := rfl

@[simp, grind =] theorem pdeControlConstraintMatrix_castAdd (K_pde B_ctrl : SqMat N)
    (i j : Fin N) :
    pdeControlConstraintMatrix K_pde B_ctrl i (Fin.castAdd N j) = K_pde i j := by
  simp [pdeControlConstraintMatrix_def]

@[simp, grind =] theorem pdeControlConstraintMatrix_addNat (K_pde B_ctrl : SqMat N)
    (i j : Fin N) :
    pdeControlConstraintMatrix K_pde B_ctrl i (Fin.addNat j N) = B_ctrl i j := by
  simp [pdeControlConstraintMatrix_def, finSumFinEquiv_symm_addNat]

/-- Action of `pdeControlConstraintMatrix K_pde B_ctrl` on a stacked state-control vector. -/
@[simp, grind =] theorem pdeControlConstraintMatrix_toEuclideanLin (K_pde B_ctrl : SqMat N)
    (y_s u_c : Euc N) :
    (pdeControlConstraintMatrix K_pde B_ctrl).toEuclideanLin (pdeControlVec y_s u_c) =
      K_pde.toEuclideanLin y_s + B_ctrl.toEuclideanLin u_c := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, sum_fin_add_fin]

/-- Adjoint action of `(pdeControlConstraintMatrix K_pde B_ctrl)ᵀ` on a PDE multiplier vector `y`.
-/
@[simp, grind =] theorem pdeControlConstraintMatrix_transpose_toEuclideanLin
    (K_pde B_ctrl : SqMat N) (y : Euc N) :
    (pdeControlConstraintMatrix K_pde B_ctrl)ᵀ.toEuclideanLin y =
      pdeControlVec (K_pdeᵀ.toEuclideanLin y) (B_ctrlᵀ.toEuclideanLin y) := by
  ext k
  obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective k <;>
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma fromBlocks_mass_isSymm {M_mass : SqMat N} (hM : M_mass.IsSymm) (α₂ : ℝ) :
    (Matrix.fromBlocks M_mass 0 0 (α₂ • M_mass)).IsSymm := by
  rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, hM.eq, (hM.smul α₂).eq]; simp

private lemma fromBlocks_mass_quad (M_mass : SqMat N) (α₂ : ℝ) (v : Fin N ⊕ Fin N → ℝ) :
    star v ⬝ᵥ (Matrix.fromBlocks M_mass 0 0 (α₂ • M_mass) *ᵥ v) =
      ((v ∘ Sum.inl) ⬝ᵥ (M_mass *ᵥ (v ∘ Sum.inl))) +
        α₂ * ((v ∘ Sum.inr) ⬝ᵥ (M_mass *ᵥ (v ∘ Sum.inr))) := by
  have hv_eq : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by ext (i | i) <;> rfl
  conv_lhs => rw [hv_eq]
  rw [star_trivial, Matrix.fromBlocks_mulVec]
  simp [Matrix.smul_mulVec, dotProduct, Fintype.sum_sum_type, Finset.mul_sum, mul_left_comm]

/-- Symmetry of `pdeControlHessian M_mass α₂` when `M_mass` is symmetric. -/
theorem isSymm_pdeControlHessian {M_mass : SqMat N} (hM : M_mass.IsSymm) (α₂ : ℝ) :
    (pdeControlHessian M_mass α₂).IsSymm :=
  (fromBlocks_mass_isSymm hM α₂).submatrix finSumFinEquiv.symm

/-- **Positive semidefiniteness of `pdeControlHessian`**: if `M_mass` is positive semidefinite and
`0 ≤ α₂` (including the pure $L^1$ control regularization case $\alpha_2 = 0$), then
`pdeControlHessian M_mass α₂` is positive semidefinite. -/
theorem posSemidef_pdeControlHessian {M_mass : SqMat N} (hM : M_mass.PosSemidef)
    {α₂ : ℝ} (hα₂ : 0 ≤ α₂) :
    (pdeControlHessian M_mass α₂).PosSemidef := by
  have hB_herm : (Matrix.fromBlocks M_mass 0 0 (α₂ • M_mass)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact fromBlocks_mass_isSymm hM.isHermitian.isSymm α₂
  refine (Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hB_herm, fun v ↦ ?_⟩).submatrix
    finSumFinEquiv.symm
  rw [fromBlocks_mass_quad]
  have h1 : 0 ≤ (v ∘ Sum.inl) ⬝ᵥ (M_mass *ᵥ (v ∘ Sum.inl)) := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg (v ∘ Sum.inl)
  have h2 : 0 ≤ (v ∘ Sum.inr) ⬝ᵥ (M_mass *ᵥ (v ∘ Sum.inr)) := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg (v ∘ Sum.inr)
  exact add_nonneg h1 (mul_nonneg hα₂ h2)

/-- **Positive definiteness of `pdeControlHessian`**: if `M_mass` is positive definite and
`0 < α₂`, then `pdeControlHessian M_mass α₂` is positive definite. -/
theorem posDef_pdeControlHessian {M_mass : SqMat N} (hM : M_mass.PosDef)
    {α₂ : ℝ} (hα₂ : 0 < α₂) :
    (pdeControlHessian M_mass α₂).PosDef := by
  have hB_herm : (Matrix.fromBlocks M_mass 0 0 (α₂ • M_mass)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact fromBlocks_mass_isSymm hM.isHermitian.isSymm α₂
  refine (Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hB_herm, fun v hv ↦ ?_⟩).submatrix
    finSumFinEquiv.symm.injective
  rw [fromBlocks_mass_quad]
  have hne : v ∘ Sum.inl ≠ 0 ∨ v ∘ Sum.inr ≠ 0 := by
    by_contra! hboth
    exact hv (by ext (i | i) <;> [exact congrFun hboth.1 i; exact congrFun hboth.2 i])
  rcases hne with hv₁ | hv₂
  · have h1 : 0 < (v ∘ Sum.inl) ⬝ᵥ (M_mass *ᵥ (v ∘ Sum.inl)) := by
      simpa only [star_trivial] using hM.dotProduct_mulVec_pos hv₁
    have h2 : 0 ≤ (v ∘ Sum.inr) ⬝ᵥ (M_mass *ᵥ (v ∘ Sum.inr)) := by
      simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inr)
    linarith [mul_nonneg hα₂.le h2]
  · have h1 : 0 ≤ (v ∘ Sum.inl) ⬝ᵥ (M_mass *ᵥ (v ∘ Sum.inl)) := by
      simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inl)
    have h2 : 0 < (v ∘ Sum.inr) ⬝ᵥ (M_mass *ᵥ (v ∘ Sum.inr)) := by
      simpa only [star_trivial] using hM.dotProduct_mulVec_pos hv₂
    linarith [mul_pos hα₂ h2]

/-- `pdeControlL1Matrix w_quad α₁` is unconditionally a diagonal matrix. -/
theorem isDiag_pdeControlL1Matrix (w_quad : Fin N → ℝ) (α₁ : ℝ) :
    (pdeControlL1Matrix w_quad α₁).IsDiag :=
  Matrix.isDiag_diagonal _

/-- **Positive semidefiniteness of `pdeControlL1Matrix`**: when `0 ≤ α₁` and all nodal quadrature
weights satisfy `0 ≤ w_quad i`, `pdeControlL1Matrix w_quad α₁` is positive semidefinite with zero
state diagonal entries and `α₁ * w_quad i` control diagonal entries. -/
theorem posSemidef_pdeControlL1Matrix {w_quad : Fin N → ℝ} (hw : ∀ i, 0 ≤ w_quad i)
    {α₁ : ℝ} (hα₁ : 0 ≤ α₁) :
    (pdeControlL1Matrix w_quad α₁).PosSemidef := by
  rw [pdeControlL1Matrix_def]
  refine Matrix.PosSemidef.diagonal fun k ↦ ?_
  obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective k
  · simp
  · simp [finSumFinEquiv_symm_addNat, mul_nonneg hα₁ (hw i)]

/-- Nodal-quadrature evaluation of `l1Reg` on `pdeControlL1Matrix w_quad α₁`: state coordinates
contribute zero and control coordinates contribute `α₁ * ∑ i, w_quad i * |u_c i|`. -/
theorem l1Reg_pdeControlL1Matrix {w_quad : Fin N → ℝ} (hw : ∀ i, 0 ≤ w_quad i)
    {α₁ : ℝ} (hα₁ : 0 ≤ α₁) (y_s u_c : Euc N) :
    l1Reg (pdeControlL1Matrix w_quad α₁) (pdeControlVec y_s u_c) =
      α₁ * ∑ i : Fin N, w_quad i * |u_c i| := by
  rw [l1Reg_eq_sum_diag (posSemidef_pdeControlL1Matrix hw hα₁)
    (isDiag_pdeControlL1Matrix w_quad α₁), sum_fin_add_fin]
  simp [Finset.mul_sum, mul_assoc]

/-- **Extended-box regularity of PDE control bounds**: when `∀ i, u_a i ≤ u_b i`, the mixed
infinite-state / finite-control bounds `(pdeControlLower u_a, pdeControlUpper u_b)` form a valid
nonempty extended box. -/
theorem isExtendedBox_pdeControlBox {u_a u_b : Fin N → ℝ} (hu : ∀ i, u_a i ≤ u_b i) :
    IsExtendedBox (pdeControlLower u_a) (pdeControlUpper u_b) := by
  rw [isExtendedBox_iff]
  intro k
  obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective k
  · simp
  · simp [hu i]

/-- **Strict extended-box regularity of PDE control bounds**: when `∀ i, u_a i < u_b i`, every
state and control coordinate satisfies strict bound separation `l k < u k`. -/
theorem isStrictExtendedBox_pdeControlBox {u_a u_b : Fin N → ℝ} (hu : ∀ i, u_a i < u_b i) :
    IsStrictExtendedBox (pdeControlLower u_a) (pdeControlUpper u_b) := by
  rw [isStrictExtendedBox_iff]
  intro k
  obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective k
  · simp
  · simp [hu i]

/-- Membership of `pdeControlVec y_s u_c` in the PDE-control extended box holds if and only if
`u_a i ≤ u_c i ≤ u_b i` for every node `i : Fin N` (with `y_s` completely unconstrained). -/
@[grind =] theorem pdeControlVec_mem_extendedBox_iff (u_a u_b : Fin N → ℝ)
    (y_s u_c : Euc N) :
    pdeControlVec y_s u_c ∈ extendedBox (pdeControlLower u_a) (pdeControlUpper u_b) ↔
      ∀ i : Fin N, u_a i ≤ u_c i ∧ u_c i ≤ u_b i := by
  rw [mem_extendedBox_iff]
  constructor
  · intro h i
    have hi := h (Fin.addNat i N)
    simpa [mem_extendedScalarInterval_iff, EReal.coe_le_coe_iff] using hi
  · intro h k
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective k
    · simp
    · simpa [mem_extendedScalarInterval_iff, EReal.coe_le_coe_iff] using h i

/-- **Exact discretized PDE-control objective identity**: for any positive semidefinite mass matrix
`M_mass`, `0 ≤ α₁`, nonnegative quadrature weights `0 ≤ w_quad i`, and state-control pair
`(y_s, u_c)` satisfying the discrete PDE `K_pde *ᵥ y_s + B_ctrl *ᵥ u_c = g_rhs` and control box
`u_a i ≤ u_c i ≤ u_b i`, `primalObjective` plus the constant target norm
`(1 / 2) * ⟪y_bar, M_mass y_bar⟫` equals the discretized tracking, nodal-$L^1$, and $L^2$ control
cost functional. -/
theorem pdeControl_primalObjective_eq {M_mass : SqMat N} (hM : M_mass.PosSemidef)
    (K_pde B_ctrl : SqMat N) {w_quad : Fin N → ℝ} (hw : ∀ i, 0 ≤ w_quad i)
    (y_bar g_rhs : Euc N) {α₁ : ℝ} (hα₁ : 0 ≤ α₁) (α₂ : ℝ)
    (u_a u_b : Fin N → ℝ) {y_s u_c : Euc N}
    (hPDE : K_pde *ᵥ y_s.ofLp + B_ctrl *ᵥ u_c.ofLp = g_rhs.ofLp)
    (hu_bounds : ∀ i : Fin N, u_a i ≤ u_c i ∧ u_c i ≤ u_b i) :
    primalObjective (pdeControlCost M_mass y_bar) (pdeControlHessian M_mass α₂)
        (pdeControlL1Matrix w_quad α₁) (pdeControlLower u_a) (pdeControlUpper u_b)
        (pdeControlConstraintMatrix K_pde B_ctrl) (pdeControlRHS g_rhs)
        (pdeControlVec y_s u_c) +
      (((1 / 2 : ℝ) * ⟪y_bar, M_mass.toEuclideanLin y_bar⟫_ℝ : ℝ) : EReal) =
    (((1 / 2 : ℝ) * ⟪y_s - y_bar, M_mass.toEuclideanLin (y_s - y_bar)⟫_ℝ +
        α₁ * ∑ i : Fin N, w_quad i * |u_c i| +
        (α₂ / 2) * ⟪u_c, M_mass.toEuclideanLin u_c⟫_ℝ : ℝ) : EReal) := by
  have hx_box : pdeControlVec y_s u_c ∈
      extendedBox (pdeControlLower u_a) (pdeControlUpper u_b) :=
    (pdeControlVec_mem_extendedBox_iff u_a u_b y_s u_c).mpr hu_bounds
  have hx_eq : (pdeControlConstraintMatrix K_pde B_ctrl).toEuclideanLin
      (pdeControlVec y_s u_c) = pdeControlRHS g_rhs := by
    rw [pdeControlConstraintMatrix_toEuclideanLin, pdeControlRHS_def]
    exact WithLp.ofLp_injective 2 hPDE
  rw [primalObjective_of_feasible _ _ _ hx_box hx_eq, ← EReal.coe_add]
  congr 1
  rw [quadSmoothObj_def, pdeControlCost_def, pdeControlHessian_toEuclideanLin,
    inner_pdeControlVec, inner_pdeControlVec, inner_neg_left, inner_zero_left, add_zero,
    real_inner_smul_right, l1Reg_pdeControlL1Matrix hw hα₁ y_s u_c]
  have hsym : ⟪y_bar, M_mass.toEuclideanLin y_s⟫_ℝ = ⟪M_mass.toEuclideanLin y_bar, y_s⟫_ℝ :=
    (inner_posSemidef_symm hM y_bar y_s).symm
  have hcomm : ⟪y_s, M_mass.toEuclideanLin y_bar⟫_ℝ = ⟪M_mass.toEuclideanLin y_bar, y_s⟫_ℝ :=
    real_inner_comm _ _
  have htrack : ⟪y_s - y_bar, M_mass.toEuclideanLin (y_s - y_bar)⟫_ℝ =
      ⟪y_s, M_mass.toEuclideanLin y_s⟫_ℝ - 2 * ⟪M_mass.toEuclideanLin y_bar, y_s⟫_ℝ +
        ⟪y_bar, M_mass.toEuclideanLin y_bar⟫_ℝ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsym, hcomm]; ring
  rw [htrack]; ring

/-- **Nonsingularity of coercive discrete PDE operators**: any square matrix `K_pde : SqMat N`
with positive quadratic form on nonzero vectors (including symmetric positive-definite Poisson
stiffness matrices and coercive nonsymmetric SUPG convection–diffusion matrices) satisfies
`IsUnit K_pde`. -/
theorem pdeControl_isUnit_of_coercive {K_pde : SqMat N}
    (hcoer : ∀ v : Fin N → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (K_pde *ᵥ v)) :
    IsUnit K_pde := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v₁ v₂ hv
  by_contra hne
  have hdiff : v₁ - v₂ ≠ 0 := sub_ne_zero.mpr hne
  have hpos := hcoer (v₁ - v₂) hdiff
  rw [Matrix.mulVec_sub, hv, sub_self, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- **Unconditional primal feasibility of discretized PDE optimal control**: whenever `u_a ≤ u_b`
and the discrete PDE operator `K_pde` is nonsingular (`IsUnit K_pde`), the equality-and-box
constraint set of the primal problem is nonempty (`IsPrimalFeasible`). -/
theorem pdeControl_isPrimalFeasible (B_ctrl : SqMat N) (g_rhs : Euc N)
    {u_a u_b : Fin N → ℝ} (hu : ∀ i, u_a i ≤ u_b i)
    {K_pde : SqMat N} (hK : IsUnit K_pde) :
    IsPrimalFeasible (pdeControlLower u_a) (pdeControlUpper u_b)
      (pdeControlConstraintMatrix K_pde B_ctrl) (pdeControlRHS g_rhs) := by
  have hK_det : IsUnit K_pde.det := K_pde.isUnit_iff_isUnit_det.mp hK
  let u₀ : Euc N := WithLp.toLp 2 u_a
  let rhs : Euc N := g_rhs - B_ctrl.toEuclideanLin u₀
  let y₀ : Euc N := K_pde⁻¹.toEuclideanLin rhs
  have hy₀_eq : K_pde.toEuclideanLin y₀ = rhs := by
    apply WithLp.ofLp_injective 2
    change K_pde *ᵥ (K_pde⁻¹ *ᵥ rhs.ofLp) = rhs.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv K_pde hK_det, Matrix.one_mulVec]
  refine ⟨pdeControlVec y₀ u₀, ?_, ?_⟩
  · rw [pdeControlVec_mem_extendedBox_iff]
    exact fun i ↦ ⟨le_rfl, hu i⟩
  · rw [pdeControlConstraintMatrix_toEuclideanLin, hy₀_eq, pdeControlRHS_def]
    dsimp only [rhs]; abel

/-- **Unconditional dual feasibility of discretized PDE optimal control**: whenever `0 ≤ α₁`,
`∀ i, 0 ≤ w_quad i`, `∀ i, u_a i ≤ u_b i`, and `IsUnit K_pde`, the dual problem is feasible
(`IsDualFeasible`). -/
theorem pdeControl_isDualFeasible (M_mass B_ctrl : SqMat N) (y_bar g_rhs : Euc N) (α₂ : ℝ)
    {α₁ : ℝ} (hα₁ : 0 ≤ α₁) {w_quad : Fin N → ℝ} (hw : ∀ i, 0 ≤ w_quad i)
    {u_a u_b : Fin N → ℝ} (hu : ∀ i, u_a i ≤ u_b i)
    {K_pde : SqMat N} (hK : IsUnit K_pde) :
    IsDualFeasible (pdeControlCost M_mass y_bar) (pdeControlHessian M_mass α₂)
      (pdeControlL1Matrix w_quad α₁) (pdeControlLower u_a) (pdeControlUpper u_b)
      (pdeControlConstraintMatrix K_pde B_ctrl) (pdeControlRHS g_rhs) := by
  have hD_psd := posSemidef_pdeControlL1Matrix hw hα₁
  have hD_diag := isDiag_pdeControlL1Matrix w_quad α₁
  have hBox := isExtendedBox_pdeControlBox hu
  have hKT_det : IsUnit (K_pdeᵀ).det := by
    rw [Matrix.det_transpose]; exact K_pde.isUnit_iff_isUnit_det.mp hK
  let c_state : Euc N := -(M_mass.toEuclideanLin y_bar)
  let y_d : Euc N := (K_pdeᵀ)⁻¹.toEuclideanLin c_state
  let z_ctrl : Euc N := B_ctrlᵀ.toEuclideanLin y_d
  let z_d : Euc (N + N) := pdeControlVec 0 z_ctrl
  have hKT_yd : K_pdeᵀ.toEuclideanLin y_d = c_state := by
    apply WithLp.ofLp_injective 2
    change K_pdeᵀ *ᵥ ((K_pdeᵀ)⁻¹ *ᵥ c_state.ofLp) = c_state.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (K_pdeᵀ) hKT_det, Matrix.one_mulVec]
  refine ⟨0, y_d, z_d, (bot_lt_dualObjective_iff _ _ hD_psd hD_diag hBox _ _ 0 y_d z_d).mpr
    ⟨?_, ?_⟩⟩
  · let U : ℝ := ∑ i : Fin N, max (z_ctrl i * u_a i) (z_ctrl i * u_b i)
    refine lt_of_le_of_lt (TauCeti.fenchelConjugate_le _ fun x ↦ ?_) (EReal.coe_lt_top U)
    by_cases hx : x ∈ extendedBox (pdeControlLower u_a) (pdeControlUpper u_b)
    · rw [charIndicator_of_mem hx, sub_zero, innerₗ_apply_apply, EReal.coe_le_coe_iff]
      have hx_split := (pdeControlVec_state_input x).symm
      have hu_mem : ∀ i : Fin N,
          u_a i ≤ pdeControlInput x i ∧ pdeControlInput x i ≤ u_b i := by
        refine (pdeControlVec_mem_extendedBox_iff u_a u_b
          (pdeControlState x) (pdeControlInput x)).mp ?_
        rwa [← hx_split]
      rw [hx_split, show z_d = pdeControlVec 0 z_ctrl from rfl,
        inner_pdeControlVec, inner_zero_right, zero_add, PiLp.inner_apply]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial]
      rcases le_or_gt 0 (z_ctrl i) with hz_nn | hz_neg
      · exact (mul_le_mul_of_nonneg_left (hu_mem i).2 hz_nn).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_left (hu_mem i).1 hz_neg.le).trans (le_max_left _ _)
    · rw [charIndicator_of_notMem hx, EReal.sub_top]; exact bot_le
  · intro k
    have hzero : (pdeControlConstraintMatrix K_pde B_ctrl)ᵀ.toEuclideanLin y_d -
        pdeControlCost M_mass y_bar -
        (pdeControlHessian M_mass α₂).toEuclideanLin 0 - z_d = 0 := by
      rw [map_zero, sub_zero, pdeControlConstraintMatrix_transpose_toEuclideanLin,
        hKT_yd, pdeControlCost_def]
      dsimp only [c_state, z_d, z_ctrl]
      rw [← pdeControlVec_sub, ← pdeControlVec_sub]
      simp
    rw [hzero, PiLp.zero_apply, abs_zero]
    exact hD_psd.diag_nonneg

private lemma iSup_triple_dualObjective_eq {n m : ℕ} (c : Euc n) (Q D : SqMat n)
    (l u : Fin n → EReal) (A : Mat[m, n]) (b : Euc m) :
    (⨆ p : PrimalDualTriple n m, dualObjective c Q D l u A b (tripleX p) (tripleY p) (tripleZ p)) =
      ⨆ x, ⨆ y, ⨆ z, dualObjective c Q D l u A b x y z := by
  refine le_antisymm
    (iSup_le fun p ↦ le_iSup_of_le (tripleX p) (le_iSup_of_le (tripleY p) (le_iSup _ (tripleZ p))))
    (iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun z ↦ by
      simpa using le_iSup (fun p : PrimalDualTriple n m ↦
        dualObjective c Q D l u A b (tripleX p) (tripleY p) (tripleZ p)) (mkTriple x y z))

/-- **Unconditional feasibility, KKT attainment, and strong duality for discretized PDE optimal
control**: whenever `M_mass.PosSemidef`, `IsUnit K_pde`, `∀ i, 0 ≤ w_quad i`, `0 ≤ α₁`, `0 ≤ α₂`,
and `∀ i, u_a i ≤ u_b i`, both the primal and dual problems are feasible, the KKT zero set is
nonempty, and strong primal-dual optimality holds with zero duality gap. -/
theorem pdeControl_nonempty_kkt_and_strong_duality
    {M_mass : SqMat N} (hM : M_mass.PosSemidef)
    {K_pde : SqMat N} (hK : IsUnit K_pde) (B_ctrl : SqMat N)
    {w_quad : Fin N → ℝ} (hw : ∀ i, 0 ≤ w_quad i)
    (y_bar g_rhs : Euc N) {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    {u_a u_b : Fin N → ℝ} (hu : ∀ i, u_a i ≤ u_b i) :
    let c := pdeControlCost M_mass y_bar
    let Q := pdeControlHessian M_mass α₂
    let D := pdeControlL1Matrix w_quad α₁
    let l := pdeControlLower u_a
    let u := pdeControlUpper u_b
    let A := pdeControlConstraintMatrix K_pde B_ctrl
    let b := pdeControlRHS g_rhs
    IsPrimalFeasible l u A b ∧
      IsDualFeasible c Q D l u A b ∧
      (zeroSet (kktOperator c Q D l u A b)).Nonempty ∧
      (∃ x y z,
        mkTriple x y z ∈ zeroSet (kktOperator c Q D l u A b) ∧
        IsMinOn (primalObjective c Q D l u A b) Set.univ x ∧
        IsMaxOn (fun p : PrimalDualTriple (N + N) N ↦
          dualObjective c Q D l u A b (tripleX p) (tripleY p) (tripleZ p))
          Set.univ (mkTriple x y z)) ∧
      (⨅ x, primalObjective c Q D l u A b x) =
        ⨆ p : PrimalDualTriple (N + N) N,
          dualObjective c Q D l u A b (tripleX p) (tripleY p) (tripleZ p) := by
  intro c Q D l u A b
  have hQ := posSemidef_pdeControlHessian hM hα₂
  have hD_psd := posSemidef_pdeControlL1Matrix hw hα₁
  have hD_diag := isDiag_pdeControlL1Matrix w_quad α₁
  have hBox := isExtendedBox_pdeControlBox hu
  have hPrimal := pdeControl_isPrimalFeasible B_ctrl g_rhs hu hK
  have hDual := pdeControl_isDualFeasible M_mass B_ctrl y_bar g_rhs α₂ hα₁ hw hu hK
  obtain ⟨x, y, z, hkkt, hmin, hmax, hgap⟩ :=
    strong_duality_of_feasible c hQ hD_psd hD_diag hBox hPrimal hDual
  refine ⟨hPrimal, hDual, ⟨mkTriple x y z, hkkt⟩, ⟨x, y, z, hkkt, hmin, hmax⟩, ?_⟩
  rw [iSup_triple_dualObjective_eq, hgap]

end PDEOptimalControlDiscretization

/-! ### 3. Master Joint Intended-Domain Non-Vacuity Witness on 2-Node Poisson Control -/

section MasterJointWitness

private lemma fin2_0 : (0 : Fin 4) = Fin.castAdd 2 (0 : Fin 2) := rfl
private lemma fin2_1 : (1 : Fin 4) = Fin.castAdd 2 (1 : Fin 2) := rfl
private lemma fin2_2 : (2 : Fin 4) = Fin.addNat (0 : Fin 2) 2 := rfl
private lemma fin2_3 : (3 : Fin 4) = Fin.addNat (1 : Fin 2) 2 := rfl

/-- **Master joint intended-domain non-vacuity witness**: on a concrete 2-node (`N = 2`, hence
`n = 4`, `m = 2`, `m ≤ n`) finite-element Poisson optimal control discretization with non-diagonal
SPD mass matrix $M_{\mathrm{mass}} = \begin{bsmallmatrix} 4 & 1 \\ 1 & 4 \end{bsmallmatrix}$, 1D
Poisson stiffness matrix
$K_{\mathrm{pde}} = \begin{bsmallmatrix} 2 & -1 \\ -1 & 2 \end{bsmallmatrix}$, unit control
coupling $B_{\mathrm{ctrl}} = I_2$, control bounds $u_a = -2$, $u_b = 3 / 2$ with free state
$(-\infty, \infty)^2$, positive regularization $\alpha_1 = \alpha_2 = 1$, unit nodal quadrature
weights, and nonzero target state $\bar{y} = (1, 0)$ / load $g_{\mathrm{rhs}} = (2, -1)$, the
resulting primal-dual QP instance simultaneously satisfies:
1. Standing structural hypotheses (`2 ≤ 4`, `Q.PosDef`, `Q 0 1 ≠ 0`, `D.PosSemidef ∧ D.IsDiag` with
   `D 0 0 = 0` and `0 < D 2 2`, `IsStrictExtendedBox l u` with infinite state bounds and finite
   control bounds `[-2, 3 / 2]`).
2. Primal-dual feasibility, nontrivial KKT attainment, and zero-gap strong duality.
3. Polyhedral KKT metric subregularity at `r = 1` and existence of a non-stationary convergent
   `IsPDPMMTrajectory` simultaneously satisfying the single-step resolvent bound, global iterate
   convergence, local superlinear contraction rate decay (`μ_k → 0`), and global geometric linear
   decay (`μ_0 < 1` at `β_0 = 100`, `τ_0 = 1 / 5`).
4. Active-set Clarke `SSN` membership, unique Clarke `SSN` solvability, nonsingularity of the full
   and reduced saddle matrices, positive definiteness of `ssnBlockPrecond`, approximate Schur
   eigenvalue bounds, and both exact and penalty-uniform preconditioned SQD spectral enclosures at
   $\beta_k = 100$, $\tau_k = 1 / 5$ ($\rho_k = 500$), $\zeta_k = 1$ with all four
   active/inactive/interior/dropped index regimes simultaneously nonempty.
5. Positive definiteness of `offDiagProxMatrix Q 2`, nonsingularity of `padmmSystemMatrix`, unique
   solvability of every `pADMM` step, and exact zero-tolerance warm-start KKT recovery. -/
theorem exists_pde_control_joint_intended_domain_witness :
    let M_mass : SqMat 2 := Matrix.of ![![4, 1], ![1, 4]]
    let K_pde : SqMat 2 := Matrix.of ![![2, -1], ![-1, 2]]
    let B_ctrl : SqMat 2 := 1
    let w_quad : Fin 2 → ℝ := fun _ ↦ 1
    let y_bar : Euc 2 := WithLp.toLp 2 ![1, 0]
    let g_rhs : Euc 2 := WithLp.toLp 2 ![2, -1]
    let u_a : Fin 2 → ℝ := fun _ ↦ -2
    let u_b : Fin 2 → ℝ := fun _ ↦ (3 / 2 : ℝ)
    let c : Euc 4 := pdeControlCost M_mass y_bar
    let Q : SqMat 4 := pdeControlHessian M_mass 1
    let D : SqMat 4 := pdeControlL1Matrix w_quad 1
    let l : Fin 4 → EReal := pdeControlLower u_a
    let u : Fin 4 → EReal := pdeControlUpper u_b
    let A : Mat[2, 4] := pdeControlConstraintMatrix K_pde B_ctrl
    let b : Euc 2 := pdeControlRHS g_rhs
    let xk : Euc 4 := 0
    let yk : Euc 2 := 0
    let zk : Euc 4 := WithLp.toLp 2 ![0, 0, 200, 0]
    let x_ssn : Euc 4 := 0
    let y_ssn : Euc 2 := 0
    let ρ_k : ℝ := (100 : ℝ) / (1 / 5)
    let Bset := ssnActiveIndices c Q D l u A ρ_k 100 1 xk zk x_ssn y_ssn
    let Nset := ssnInactiveIndices c Q D l u A ρ_k 100 1 xk zk x_ssn y_ssn
    let Iset := ssnInteriorActiveSet c Q D l u A ρ_k 100 1 xk zk x_ssn y_ssn
    -- 1. Standing structural properties
    ((2 ≤ 4) ∧ Q.PosDef ∧ Q.PosSemidef ∧ Q 0 1 ≠ 0 ∧
      (D.PosSemidef ∧ D.IsDiag) ∧ D 0 0 = 0 ∧ 0 < D 2 2 ∧
      IsStrictExtendedBox l u ∧ (l 0 = ⊥ ∧ u 0 = ⊤) ∧
      (l 2 = ((-2 : ℝ) : EReal) ∧ u 2 = ((3 / 2 : ℝ) : EReal))) ∧
    -- 2. Feasibility, KKT attainment & strong duality
    (IsPrimalFeasible l u A b ∧ IsDualFeasible c Q D l u A b ∧
      (zeroSet (kktOperator c Q D l u A b)).Nonempty ∧
      (⨅ x, primalObjective c Q D l u A b x) =
        ⨆ p : PrimalDualTriple 4 2,
          dualObjective c Q D l u A b (tripleX p) (tripleY p) (tripleZ p)) ∧
    -- 3. Polyhedral subregularity & convergent PD-PMM trajectory (global, superlinear, linear)
    ((∃ κ > 0, ∀ p : PrimalDualTriple 4 2,
        Metric.infDist p (zeroSet (kktOperator c Q D l u A b)) ≤ 1 →
        (kktOperator c Q D l u A b p).Nonempty →
        Metric.infDist p (zeroSet (kktOperator c Q D l u A b)) ≤
          κ * Metric.infDist 0 (kktOperator c Q D l u A b p)) ∧
      ∃ (β τ ε δ δ' : ℕ → ℝ) (x : ℕ → Euc 4) (y : ℕ → Euc 2) (z : ℕ → Euc 4),
        mkTriple (x 0) (y 0) (z 0) ∉ zeroSet (kktOperator c Q D l u A b) ∧
        IsPDPMMTrajectory c Q D l u A b 100 (1 / 5) β τ ε x y z ∧
        Summable δ ∧ Summable δ' ∧
        (∀ k, ε k ≤ (min (Real.sqrt (τ k)) 1 / β k) * min (δ k)
          (δ' k * metricNorm (pmmMetricOp 4 2 (τ k))
            (mkTriple (x (k + 1)) (y (k + 1)) (z (k + 1)) -
              mkTriple (x k) (y k) (z k)))) ∧
        (∀ k, metricNorm (pmmMetricOp 4 2 (τ k))
            (mkTriple (x (k + 1)) (y (k + 1)) (z (k + 1)) -
              pmmProxOp c Q D l u A b (τ k) (β k) (mkTriple (x k) (y k) (z k))) ≤
          (β k / min (Real.sqrt (τ k)) 1) * Metric.infDist (0 : PrimalDualPair 4 2)
            (pmmSubproblemMap c Q D l u A b (β k / τ k) (β k) (x k) (y k) (z k)
              (mkPair (x (k + 1)) (y (k + 1))))) ∧
        (IsBounded (Set.range fun k ↦ mkTriple (x k) (y k) (z k)) ∧
          ∃ pLim ∈ zeroSet (kktOperator c Q D l u A b),
            Tendsto (fun k ↦ mkTriple (x k) (y k) (z k)) atTop (𝓝 pLim)) ∧
        (∃ κ > 0,
          (∀ k, metricInfDist (pmmMetricOp 4 2 (τ (k + 1)))
              (mkTriple (x (k + 1)) (y (k + 1)) (z (k + 1)))
              (zeroSet (kktOperator c Q D l u A b)) ≤
            pdpmmContractionRate κ (τ k) (β k) (δ' k) *
              metricInfDist (pmmMetricOp 4 2 (τ k)) (mkTriple (x k) (y k) (z k))
                (zeroSet (kktOperator c Q D l u A b))) ∧
          Tendsto (fun k ↦ pdpmmContractionRate κ (τ k) (β k) (δ' k)) atTop (𝓝 0) ∧
          pdpmmContractionRate κ (τ 0) (β 0) (δ' 0) < 1 ∧
          ∀ k, Metric.infDist (mkTriple (x k) (y k) (z k))
              (zeroSet (kktOperator c Q D l u A b)) ≤
            (metricInfDist (pmmMetricOp 4 2 (τ 0)) (mkTriple (x 0) (y 0) (z 0))
                (zeroSet (kktOperator c Q D l u A b)) /
              Real.sqrt (min (1 / 5) 1)) *
              pdpmmContractionRate κ (τ 0) (β 0) (δ' 0) ^ k)) ∧
    -- 4. Clarke SSN + active-set preconditioner & spectral bounds at β_k = 100, ρ_k = 500
    (ρ_k = 500 ∧ Bset.Nonempty ∧ Nset.Nonempty ∧ Iset.Nonempty ∧ Isetᶜ.Nonempty ∧
      ssnClarkeMatrix 1 100 A (ssnProxDiag c Q D l u A ρ_k 100 1 xk zk x_ssn y_ssn)
        (ssnHessian Q l u ρ_k 100 zk x_ssn) ∈
        ssnClarkeMatrixSet c Q D l u A ρ_k 100 1 xk zk x_ssn y_ssn ∧
      (∃! d : PrimalDualPair 4 2,
        (ssnClarkeMatrix 1 100 A (ssnProxDiag c Q D l u A ρ_k 100 1 xk zk x_ssn y_ssn)
            (ssnHessian Q l u ρ_k 100 zk x_ssn)).toEuclideanLin (pairToSumVec d) =
          -pairToSumVec (ssnNaturalMap c Q D l u A b ρ_k 100 1 xk yk zk x_ssn y_ssn)) ∧
      IsUnit (ssnSaddleMatrix c Q D l u A ρ_k 100 1 xk zk x_ssn y_ssn) ∧
      IsUnit (ssnReducedMatrix c Q D l u A ρ_k 100 1 xk zk x_ssn y_ssn) ∧
      (ssnBlockPrecond c Q D l u A ρ_k 100 1 xk zk x_ssn y_ssn).PosDef ∧
      (∀ μ ∈ spectrum ℝ
          ((ssnApproxSchurDropped c Q D l u A ρ_k 100 1 xk zk x_ssn y_ssn)⁻¹ *
            ssnApproxSchurFull c Q D l u A ρ_k 100 1 xk zk x_ssn y_ssn),
        1 ≤ μ ∧
          μ ≤ 1 + (Matrix.toEuclideanLin A).singularValues 0 ^ 2 *
            (1 / (1 + (100 : ℝ)⁻¹ ^ 2 * (1 / 5))) ∧
          μ ≤ 1 + (Matrix.toEuclideanLin A).singularValues 0 ^ 2) ∧
      (∃ α_H β_H α_NE β_NE : ℝ,
        (0 < α_H ∧ α_H ≤ 1 ∧ 1 ≤ β_H) ∧ (1 ≤ α_NE ∧ α_NE ≤ β_NE) ∧
        β_NE ≤ 1 + (Matrix.toEuclideanLin A).singularValues 0 ^ 2 ∧
        ∀ μ ∈ spectrum ℝ
            ((ssnBlockPrecond c Q D l u A ρ_k 100 1 xk zk x_ssn y_ssn)⁻¹ *
              ssnReducedMatrix c Q D l u A ρ_k 100 1 xk zk x_ssn y_ssn),
          μ ∈ Set.Icc (-β_H - Real.sqrt β_NE) (-α_H) ∪
            Set.Icc (1 / (1 + β_H)) (1 + Real.sqrt (β_NE - 1))) ∧
      (∀ μ ∈ spectrum ℝ
          ((ssnBlockPrecond c Q D l u A ρ_k 100 1 xk zk x_ssn y_ssn)⁻¹ *
            ssnReducedMatrix c Q D l u A ρ_k 100 1 xk zk x_ssn y_ssn),
        μ ∈ Set.Icc
            (-(1 + (4 : ℝ)⁻¹ * ‖(offDiagPart Q).toEuclideanLin.toContinuousLinearMap‖) -
              Real.sqrt (1 + (Matrix.toEuclideanLin A).singularValues 0 ^ 2)) 0 ∪
          Set.Icc (1 / (2 + (4 : ℝ)⁻¹ * ‖(offDiagPart Q).toEuclideanLin.toContinuousLinearMap‖))
            (1 + (Matrix.toEuclideanLin A).singularValues 0))) ∧
    -- 5. Section 4 pADMM warm-start solvability & exact KKT recovery
    ((offDiagProxMatrix Q 2).PosDef ∧
      IsUnit (padmmSystemMatrix Q (offDiagProxMatrix Q 2) A 1 1) ∧
      (∀ (xk_a : Euc 4) (y₁k_a : Euc 2) (y₂k_a : Euc 4),
        ∃! next : Euc 4 × Euc 4 × Euc 2 × Euc 4,
          IsPADMMStep c Q D l u A b 1 (offDiagProxMatrix Q 2) 1 xk_a y₁k_a y₂k_a
            next.1 next.2.1 next.2.2.1 next.2.2.2) ∧
      (∀ (x_w w_w : Euc 4) (y₁_w : Euc 2) (y₂_w : Euc 4),
        padmmTerminationCriterion c Q D l u A b 0 x_w w_w y₁_w y₂_w ↔
          w_w = x_w ∧ c + Q.toEuclideanLin x_w - Aᵀ.toEuclideanLin y₁_w + y₂_w = 0 ∧
            padmmWarmStartTriple D x_w w_w y₁_w y₂_w ∈ zeroSet (kktOperator c Q D l u A b)) ∧
      ∃ xStar : Euc 4, xStar ≠ 0 ∧
        padmmTerminationCriterion c Q D l u A b 0 xStar xStar 0 0 ∧
        padmmWarmStartTriple D xStar xStar 0 0 ∈ zeroSet (kktOperator c Q D l u A b)) := by
  intro M_mass K_pde B_ctrl w_quad y_bar g_rhs u_a u_b c Q D l u A b
    xk yk zk x_ssn y_ssn ρ_k Bset Nset Iset
  -- Matrix definiteness of M_mass and K_pde
  have hM_symm : M_mass.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hM_herm : M_mass.IsHermitian := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hM_pd : M_mass.PosDef := hM_herm.posDef_of_isStrictlyRowDiagDominant
    (fun i ↦ by fin_cases i <;> norm_num [M_mass])
    (fun i ↦ by fin_cases i <;> norm_num [M_mass, Matrix.offDiagRowSum_def, Fin.sum_univ_two])
  have hK_symm : K_pde.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hK_herm : K_pde.IsHermitian := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hK_pd : K_pde.PosDef := hK_herm.posDef_of_isStrictlyRowDiagDominant
    (fun i ↦ by fin_cases i <;> norm_num [K_pde])
    (fun i ↦ by fin_cases i <;> norm_num [K_pde, Matrix.offDiagRowSum_def, Fin.sum_univ_two])
  have hK_unit : IsUnit K_pde := hK_pd.isUnit
  -- Part 1: Structural properties of Q, D, l, u
  have hQ_pd : Q.PosDef := posDef_pdeControlHessian hM_pd zero_lt_one
  have hQ_psd : Q.PosSemidef := hQ_pd.posSemidef
  have hQ01 : Q 0 1 ≠ 0 := by
    rw [fin2_0, fin2_1]; dsimp only [Q]; rw [pdeControlHessian_castAdd_castAdd]; norm_num [M_mass]
  have hw_nn : ∀ i : Fin 2, 0 ≤ w_quad i := fun _ ↦ zero_le_one
  have hD_psd : D.PosSemidef := posSemidef_pdeControlL1Matrix hw_nn zero_le_one
  have hD_diag : D.IsDiag := isDiag_pdeControlL1Matrix w_quad 1
  have hD00 : D 0 0 = 0 := by
    rw [fin2_0]; dsimp only [D]; rw [pdeControlL1Matrix_castAdd_self]
  have hD22_eq : D 2 2 = 1 := by
    rw [fin2_2]; dsimp only [D]; rw [pdeControlL1Matrix_addNat_self]; norm_num [w_quad]
  have hD22 : 0 < D 2 2 := by rw [hD22_eq]; exact zero_lt_one
  have hu_lt : ∀ i : Fin 2, u_a i < u_b i := fun _ ↦ by norm_num [u_a, u_b]
  have hu_le : ∀ i : Fin 2, u_a i ≤ u_b i := fun i ↦ (hu_lt i).le
  have hStrictBox : IsStrictExtendedBox l u := isStrictExtendedBox_pdeControlBox hu_lt
  have hBox : IsExtendedBox l u := hStrictBox.isExtendedBox
  have hl0 : l 0 = ⊥ := by rw [fin2_0]; exact pdeControlLower_castAdd u_a 0
  have hu0 : u 0 = ⊤ := by rw [fin2_0]; exact pdeControlUpper_castAdd u_b 0
  have hl2 : l 2 = ((-2 : ℝ) : EReal) := by rw [fin2_2]; exact pdeControlLower_addNat u_a 0
  have hu2 : u 2 = ((3 / 2 : ℝ) : EReal) := by rw [fin2_2]; exact pdeControlUpper_addNat u_b 0
  -- Part 2: Feasibility, KKT attainment & strong duality
  obtain ⟨hPrimal, hDual, hKKT_ne, _, hStrongGap⟩ :=
    pdeControl_nonempty_kkt_and_strong_duality hM_pd.posSemidef hK_unit B_ctrl hw_nn y_bar g_rhs
      zero_le_one zero_le_one hu_le
  -- Explicit nonzero KKT solution xStar = pdeControlVec y_bar 0 = ![1, 0, 0, 0]
  let xStar : Euc 4 := pdeControlVec y_bar 0
  have hxStar_ne : xStar ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun v : Euc (2 + 2) ↦ v (Fin.castAdd 2 0)) h0
    dsimp only [xStar] at h
    rw [pdeControlVec_castAdd] at h
    simp [y_bar] at h
  have hxStar_box : xStar ∈ extendedBox l u := by
    dsimp only [xStar, l, u]
    rw [pdeControlVec_mem_extendedBox_iff]
    intro i; simp [u_a, u_b]; norm_num
  have hxStar_Ax : A.toEuclideanLin xStar = b := by
    dsimp only [A, b, xStar]
    rw [pdeControlConstraintMatrix_toEuclideanLin, map_zero, add_zero, pdeControlRHS_def]
    ext i; fin_cases i <;> simp [K_pde, y_bar, g_rhs, Matrix.toLpLin_apply]
  have hxStar_Qc : Q.toEuclideanLin xStar + c = 0 := by
    have hQx : Q.toEuclideanLin xStar = pdeControlVec (M_mass.toEuclideanLin y_bar) 0 := by
      simpa only [Q, xStar, map_zero, smul_zero] using
        pdeControlHessian_toEuclideanLin M_mass 1 y_bar 0
    rw [hQx]
    dsimp only [c]
    rw [pdeControlCost_def, ← pdeControlVec_add, add_neg_cancel, add_zero, pdeControlVec_zero]
  have hpStar_kkt : mkTriple xStar 0 0 ∈ zeroSet (kktOperator c Q D l u A b) := by
    rw [mem_zeroSet_kktOperator_iff]
    simp only [tripleX_mkTriple, tripleY_mkTriple, tripleZ_mkTriple, map_zero, sub_zero, add_zero,
      hxStar_Qc, neg_zero]
    refine ⟨(mem_subdifferential_l1RegEReal_iff hD_psd hD_diag).mpr fun k ↦
      ⟨by simp [hD_psd.diag_nonneg], ?_⟩, hxStar_Ax,
      (VariationalAnalysis.mem_subdifferential_charIndicator_iff
        (B := innerₗ (Euc 4))).mpr ⟨hxStar_box, fun _ _ ↦ by simp⟩⟩
    obtain ⟨i | i, rfl⟩ := (finSumFinEquiv (m := 2) (n := 2)).surjective k
    · dsimp only [D]
      simp only [PiLp.zero_apply, zero_mul, finSumFinEquiv_apply_left,
        pdeControlL1Matrix_castAdd_self]
    · dsimp only [xStar]
      simp only [PiLp.zero_apply, finSumFinEquiv_apply_right, Fin.natAdd_eq_addNat,
        pdeControlVec_addNat, abs_zero, mul_zero]
  -- Part 3: Polyhedral subregularity & non-stationary convergent PD-PMM trajectory
  obtain ⟨κ, hκ_pos, hSubreg_r1⟩ :=
    exists_infDist_error_bound_kktOperator c Q hD_psd hD_diag l u A b zero_lt_one
  let β_seq : ℕ → ℝ := fun k ↦ 100 + (k : ℝ)
  let τ_seq : ℕ → ℝ := fun _ ↦ 1 / 5
  let z_seq0 : ℕ → ℝ := fun _ ↦ 0
  have hβ_mono : Monotone β_seq := fun _ _ hij ↦ by
    dsimp [β_seq]; exact_mod_cast Nat.add_le_add_left hij 100
  have hβ_ge : ∀ k, (100 : ℝ) ≤ β_seq k := fun k ↦ by
    dsimp [β_seq]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hτ_ge : ∀ k, (1 / 5 : ℝ) ≤ τ_seq k := fun _ ↦ le_rfl
  let xInit : Euc 4 := pdeControlVec (WithLp.toLp 2 ![1 / 2, 0]) 0
  obtain ⟨x_t, y_t, z_t, hx_t0, hy_t0, hz_t0, hTraj⟩ :=
    exists_isPDPMMTrajectory c hQ_psd D hBox A b (by norm_num : (0 : ℝ) < 100) hβ_ge hβ_mono
      (by norm_num : (0 : ℝ) < 1 / 5) hτ_ge antitone_const (fun _ ↦ le_rfl) xInit 0 0
  have hNotKKT0 : mkTriple (x_t 0) (y_t 0) (z_t 0) ∉ zeroSet (kktOperator c Q D l u A b) := by
    rw [hx_t0, hy_t0, hz_t0, mem_zeroSet_kktOperator_iff]
    rintro ⟨_, hAb, _⟩
    have h0 := congrArg (fun v : Euc 2 ↦ v 0) hAb
    dsimp only [tripleX_mkTriple, A, b, xInit] at h0
    rw [pdeControlConstraintMatrix_toEuclideanLin, map_zero, add_zero, pdeControlRHS_def] at h0
    simp [K_pde, g_rhs, Matrix.toLpLin_apply] at h0
  have hε_triv : ∀ k, z_seq0 k ≤ (min (Real.sqrt (τ_seq k)) 1 / β_seq k) * z_seq0 k := fun _ ↦ by
    simp [z_seq0]
  obtain ⟨hBdd, pLim, hpLim_kkt, hpLim_tend, _, _⟩ := pdpmm_isBounded_and_tendsto_solution
    c hQ_psd hD_psd hD_diag hBox hPrimal hDual hTraj hε_triv (fun _ ↦ le_rfl) summable_zero
  have hInitDist : metricInfDist (pmmMetricOp 4 2 (τ_seq 0))
      (mkTriple (x_t 0) (y_t 0) (z_t 0)) (zeroSet (kktOperator c Q D l u A b)) ≤
      1 - ∑' k, z_seq0 k := by
    rw [tsum_zero, sub_zero, hx_t0, hy_t0, hz_t0]
    refine (metricInfDist_le_metricNorm _ hpStar_kkt).trans ?_
    refine (sq_le_sq₀ (metricNorm_nonneg _ _) zero_le_one).mp ?_
    rw [metricNorm_pmmMetricOp_sq (by norm_num : (0 : ℝ) ≤ τ_seq 0)]
    simp only [tripleX_sub, tripleY_sub, tripleZ_sub, tripleX_mkTriple, tripleY_mkTriple,
      tripleZ_mkTriple, sub_self, norm_zero, zero_pow two_ne_zero, add_zero, τ_seq]
    have hx_diff : xInit - xStar = pdeControlVec (WithLp.toLp 2 ![-1 / 2, 0]) 0 := by
      dsimp only [xInit, xStar]
      rw [← pdeControlVec_sub, sub_zero]
      congr 1; ext i; fin_cases i <;> simp [y_bar]; norm_num
    rw [hx_diff, norm_pdeControlVec_sq, norm_zero, zero_pow two_ne_zero, add_zero,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num
  have hε_super : ∀ k, z_seq0 k ≤ (min (Real.sqrt (τ_seq k)) 1 / β_seq k) * min (z_seq0 k)
      (z_seq0 k * metricNorm (pmmMetricOp 4 2 (τ_seq k))
        (mkTriple (x_t (k + 1)) (y_t (k + 1)) (z_t (k + 1)) -
          mkTriple (x_t k) (y_t k) (z_t k))) := fun _ ↦ by
    simp [z_seq0]
  have hSuper := pdpmm_local_superlinear_decay c hQ_psd hD_psd hD_diag hBox hPrimal hDual
    hTraj (fun _ ↦ le_rfl) summable_zero (fun _ ↦ le_rfl) (fun _ ↦ zero_lt_one) summable_zero
    hε_super hκ_pos hSubreg_r1 hInitDist
  have hβ_atTop : Tendsto β_seq atTop atTop :=
    tendsto_atTop_add_const_left atTop (100 : ℝ) tendsto_natCast_atTop_atTop
  have hμ0_lt : pdpmmContractionRate κ (τ_seq 0) (β_seq 0) (z_seq0 0) < 1 := by
    rw [pdpmmContractionRate_eq]
    simp only [z_seq0, τ_seq, β_seq, Nat.cast_zero, add_zero, sub_zero, inv_one, zero_add,
      one_mul]
    have hmax1 : max (1 / 5 : ℝ) 1 = 1 := max_eq_right (by norm_num)
    rw [hmax1, mul_one, one_pow, mul_one]
    have hden_pos : 0 < Real.sqrt (100 ^ 2 + κ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [div_lt_one hden_pos]
    calc κ = Real.sqrt (κ ^ 2) := (Real.sqrt_sq hκ_pos.le).symm
      _ < Real.sqrt (100 ^ 2 + κ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg κ) (by linarith)
  have hLin := fun k ↦ pdpmm_global_linear_decay_of_rate_lt_one c hQ_psd hD_psd hD_diag hBox
    hPrimal hDual hTraj (fun _ ↦ le_rfl) summable_zero (fun _ ↦ le_rfl) (fun _ ↦ zero_lt_one)
    antitone_const hε_super hκ_pos hSubreg_r1 hInitDist hμ0_lt k
  -- Part 4: Clarke SSN + active-set preconditioner at β_k = 100, τ_k = 1/5 (ρ_k = 500), ζ_k = 1
  have hρ_eq : ρ_k = 500 := by dsimp [ρ_k]; norm_num
  have hρ_pos : 0 < ρ_k := by rw [hρ_eq]; norm_num
  have hβ_pos : (0 : ℝ) < 100 := by norm_num
  have hτ_pos : (0 : ℝ) < 1 / 5 := by norm_num
  let v_ssn : Euc 4 := (100 : ℝ)⁻¹ • zk + x_ssn
  have hv0 : v_ssn 0 = 0 := by simp [v_ssn, zk, x_ssn]
  have hv2 : v_ssn 2 = 2 := by simp [v_ssn, zk, x_ssn]; norm_num
  have hv3 : v_ssn 3 = 0 := by simp [v_ssn, zk, x_ssn]
  have hl3 : l 3 = ((-2 : ℝ) : EReal) := by rw [fin2_3]; exact pdeControlLower_addNat u_a 1
  have hu3 : u 3 = ((3 / 2 : ℝ) : EReal) := by rw [fin2_3]; exact pdeControlUpper_addNat u_b 1
  have hpv2 : extendedEuclideanBoxProj l u v_ssn 2 = 3 / 2 := by
    rw [extendedEuclideanBoxProj_apply, hl2, hu2, extendedScalarBoxProj_coe_coe, hv2]; norm_num
  have hpv3 : extendedEuclideanBoxProj l u v_ssn 3 = 0 := by
    rw [extendedEuclideanBoxProj_apply, hl3, hu3, extendedScalarBoxProj_coe_coe, hv3]; norm_num
  have hc2 : c 2 = 0 := by rw [fin2_2]; exact pdeControlCost_addNat M_mass y_bar 0
  have hc3 : c 3 = 0 := by rw [fin2_3]; exact pdeControlCost_addNat M_mass y_bar 1
  have hD33 : D 3 3 = 1 := by
    rw [fin2_3]; dsimp only [D]; rw [pdeControlL1Matrix_addNat_self]; norm_num [w_quad]
  have hr_eval (idx : Fin 4) :
      pmmResidual c Q l u A ρ_k 100 xk zk x_ssn y_ssn idx =
        c idx + zk idx - 100 * extendedEuclideanBoxProj l u v_ssn idx := by
    rw [pmmResidual_def]
    have hQx : (Q.toEuclideanLin x_ssn) idx = 0 := by simp [x_ssn]
    have hAy : (Aᵀ.toEuclideanLin y_ssn) idx = 0 := by simp [y_ssn]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hQx, hAy, smul_eq_mul]
    change c idx + 0 - 0 + (zk idx + 100 * x_ssn idx) -
      100 * extendedEuclideanBoxProj l u v_ssn idx + ρ_k⁻¹ * (x_ssn idx - xk idx) = _
    simp [x_ssn, xk]
  have hr2 : pmmResidual c Q l u A ρ_k 100 xk zk x_ssn y_ssn 2 = 50 := by
    rw [hr_eval 2, hc2, hpv2]; simp [zk]; norm_num
  have hr3 : pmmResidual c Q l u A ρ_k 100 xk zk x_ssn y_ssn 3 = 0 := by
    rw [hr_eval 3, hc3, hpv3]; simp [zk]
  have h0_act : (0 : Fin 4) ∈ Bset := by
    dsimp only [Bset]; rw [mem_ssnActiveIndices_iff_cond]; exact Or.inr hD00
  have h2_act : (2 : Fin 4) ∈ Bset := by
    dsimp only [Bset]; rw [mem_ssnActiveIndices_iff_cond]; left
    rw [PiLp.sub_apply, PiLp.smul_apply, one_mul, hr2, hD22_eq]
    simp [x_ssn]
  have h3_inact : (3 : Fin 4) ∈ Nset := by
    dsimp only [Nset]
    rw [mem_ssnInactiveIndices_iff_notMem, mem_ssnActiveIndices_iff_cond]
    rw [PiLp.sub_apply, PiLp.smul_apply, one_mul, hr3, hD33]
    simp [x_ssn]
  let idx0 : Bset := ⟨0, h0_act⟩
  let idx2 : Bset := ⟨2, h2_act⟩
  have hidx0_int : idx0 ∈ Iset := by
    dsimp only [Iset]; rw [mem_ssnInteriorActiveSet_iff_open_interval]
    change l 0 < (v_ssn 0 : EReal) ∧ (v_ssn 0 : EReal) < u 0
    rw [hl0, hu0, hv0]; simp
  have hidx2_drop : idx2 ∈ Isetᶜ := by
    dsimp only [Iset]; rw [Set.mem_compl_iff, mem_ssnInteriorActiveSet_iff_open_interval]
    change ¬ (l 2 < (v_ssn 2 : EReal) ∧ (v_ssn 2 : EReal) < u 2)
    rw [hl2, hu2, hv2]; rintro ⟨_, hlt⟩
    exact absurd (EReal.coe_lt_coe_iff.mp hlt) (by norm_num)
  have : Nonempty Bset := ⟨idx0⟩
  have hEncl := ssn_preconditioned_spectrum_enclosure c hQ_psd D l u A hβ_pos hτ_pos 1
    xk zk x_ssn y_ssn
  dsimp only at hEncl
  have hcQ4 : ∀ k : Fin 4, (4 : ℝ) ≤ Q k k := fun k ↦ by
    obtain ⟨i | i, rfl⟩ := (finSumFinEquiv (m := 2) (n := 2)).surjective k
    · dsimp only [Q]; simp only [finSumFinEquiv_apply_left, pdeControlHessian_castAdd_castAdd]
      fin_cases i <;> norm_num [M_mass]
    · dsimp only [Q]
      simp only [finSumFinEquiv_apply_right, Fin.natAdd_eq_addNat, pdeControlHessian_addNat_addNat]
      fin_cases i <;> norm_num [M_mass]
  have hUnif := (ssn_preconditioned_spectrum_uniform_bound c hQ_psd D l u A hβ_pos hτ_pos 1
    xk zk x_ssn y_ssn).2 (by norm_num : (0 : ℝ) < 4) hcQ4
  -- Part 5: Section 4 pADMM warm-start
  have hQ_concrete : Q =
      Matrix.of ![![4, 1, 0, 0], ![1, 4, 0, 0], ![0, 0, 4, 1], ![0, 0, 1, 4]] := by
    ext k₁ k₂
    obtain ⟨i | i, rfl⟩ := (finSumFinEquiv (m := 2) (n := 2)).surjective k₁ <;>
      obtain ⟨j | j, rfl⟩ := (finSumFinEquiv (m := 2) (n := 2)).surjective k₂
    · dsimp only [Q]; simp only [finSumFinEquiv_apply_left, pdeControlHessian_castAdd_castAdd]
      fin_cases i <;> fin_cases j <;> rfl
    · dsimp only [Q]
      simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.natAdd_eq_addNat,
        pdeControlHessian_castAdd_addNat]
      fin_cases i <;> fin_cases j <;> rfl
    · dsimp only [Q]
      simp only [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Fin.natAdd_eq_addNat,
        pdeControlHessian_addNat_castAdd]
      fin_cases i <;> fin_cases j <;> rfl
    · dsimp only [Q]
      simp only [finSumFinEquiv_apply_right, Fin.natAdd_eq_addNat, pdeControlHessian_addNat_addNat]
      fin_cases i <;> fin_cases j <;> norm_num [M_mass]
  have hQ_row_lt : ∀ k : Fin 4, Q.offDiagRowSum k < 2 := by
    rw [hQ_concrete]
    intro k; fin_cases k <;> norm_num [Matrix.offDiagRowSum_def, Fin.univ_succ]
  have hRx_pd : (offDiagProxMatrix Q 2).PosDef :=
    posDef_offDiagProxMatrix_of_offDiagRowSum_lt (isSymm_pdeControlHessian hM_symm 1) hQ_row_lt
  have hxStar_term0 : padmmTerminationCriterion c Q D l u A b 0 xStar xStar 0 0 := by
    have ht := padmmTerminationCriterion_zero_of_mem_zeroSet c Q hD_psd hD_diag hBox A b hpStar_kkt
    have hzero_y₂ : -(c + Q.toEuclideanLin xStar - Aᵀ.toEuclideanLin 0) = (0 : Euc 4) := by
      rw [map_zero, sub_zero, add_comm c, hxStar_Qc, neg_zero]
    rwa [hzero_y₂] at ht
  have hxStar_warm := (padmmTerminationCriterion_zero_imp_warmStart_mem_zeroSet c Q hD_psd hD_diag
    hBox A b hxStar_term0).2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, hQ_pd, hQ_psd, hQ01, ⟨hD_psd, hD_diag⟩, hD00, hD22,
      hStrictBox, ⟨hl0, hu0⟩, ⟨hl2, hu2⟩⟩
  · exact ⟨hPrimal, hDual, hKKT_ne, hStrongGap⟩
  · exact ⟨⟨κ, hκ_pos, hSubreg_r1⟩, β_seq, τ_seq, z_seq0, z_seq0, z_seq0,
      x_t, y_t, z_t, hNotKKT0, hTraj, summable_zero, summable_zero, hε_super,
      hTraj.dist_pmmProxOp_le hQ_psd hD_psd hD_diag hBox,
      ⟨hBdd, pLim, hpLim_kkt, hpLim_tend⟩, ⟨κ, hκ_pos, hSuper.1, hSuper.2.2 hβ_atTop,
        hμ0_lt, fun k ↦ (hLin k).2.2⟩⟩
  · exact ⟨hρ_eq, ⟨0, h0_act⟩, ⟨3, h3_inact⟩, ⟨idx0, hidx0_int⟩, ⟨idx2, hidx2_drop⟩,
      ssnClarkeMatrix_activeSet_mem c Q hD_psd hBox A ρ_k 100 zero_lt_one xk zk x_ssn y_ssn,
      existsUnique_ssn_clarke_system c hQ_psd D l u A b hρ_pos hβ_pos zero_lt_one
        xk yk zk x_ssn y_ssn,
      isUnit_ssnSaddleMatrix c hQ_psd D l u A hρ_pos hβ_pos one_ne_zero xk zk x_ssn y_ssn,
      isUnit_ssnReducedMatrix c hQ_psd D l u A hρ_pos hβ_pos 1 xk zk x_ssn y_ssn,
      posDef_ssnBlockPrecond c hQ_psd D l u A hρ_pos hβ_pos 1 xk zk x_ssn y_ssn,
      fun _ hμ ↦ ssn_schur_eigenvalue_bounds c hQ_psd D l u A hβ_pos le_rfl hτ_pos le_rfl 1
        xk zk x_ssn y_ssn hμ,
      ⟨_, _, _, _, hEncl.1, hEncl.2.1, hEncl.2.2.1, hEncl.2.2.2⟩, hUnif.2⟩
  · exact ⟨hRx_pd, isUnit_padmmSystemMatrix hQ_psd hRx_pd A zero_lt_one zero_lt_one,
      fun xk_a y₁k_a y₂k_a ↦ padmm_existsUnique_step c hQ_psd hD_psd hD_diag hRx_pd hBox A b
        zero_lt_one zero_lt_one xk_a y₁k_a y₂k_a,
      fun x_w w_w y₁_w y₂_w ↦ padmmTerminationCriterion_zero_iff_warmStart_mem_zeroSet c Q hD_psd
        hD_diag hBox A b x_w w_w y₁_w y₂_w,
      ⟨xStar, hxStar_ne, hxStar_term0, hxStar_warm⟩⟩

end MasterJointWitness

end Papers.arxiv_2201_10211
