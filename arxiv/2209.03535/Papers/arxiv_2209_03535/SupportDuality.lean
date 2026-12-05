module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Taewan Kim, Purnanand Elango, and Behcet Acikmese, "Joint Synthesis of Trajectory and Controlled
Invariant Funnel for Discrete-time Systems with Locally Lipschitz Nonlinearities",
arXiv:2209.03535v3, https://arxiv.org/abs/2209.03535v3.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2209_03535.Theorem1

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Support-Value Duality for Controlled Invariant Funnels (`arXiv:2209.03535`)

Formalization of Section 3.2.4 (eq. `\eqref{eq:dual_problem}`, lines 443–494 of `root.tex`
`v1/v2`, supporting Corollary 1 `\label{eq:cor_invariance}` of `wileyNJD-AMA.tex` `v3`) of
Taewan Kim, Purnanand Elango, and Behcet Acikmese, *Joint Synthesis of Trajectory and Controlled
Invariant Funnel for Discrete-time Systems with Locally Lipschitz Nonlinearities*
(`arXiv:2209.03535v3`).

## Main declarations

- `supportMatrixS0`, `supportMatrixS1`, `supportMatrixS2`, `supportMatrixS3`: the four
  quadratic-form matrices of the support-value problem on $y_k = (\eta_k, \delta p_k, w_k)$.
- `IsSupportDualFeasible`, `supportDualValue`, `supportDualValue_nonneg`: dual feasibility
  $S_k^0 - \sum_{i=1}^3 \lambda_k^i S_k^i \preceq 0$ with $\lambda_k^i \ge 0$
  (`\eqref{eq:dual_problem}`) and nonnegativity of the optimal dual bound $\hat\beta_{k+1}$.
- `lyapunovValue_next_le_of_supportDualFeasible`, `mem_scaledEllipsoid_next_of_supportDual`,
  `supportPrimalValues`, `primalSupportSup_le_dualValue`, `lyapunovValue_next_le_supportDualValue`:
  weak duality $\beta_{k+1}^* \le \hat\beta_{k+1}$ and one-step scaled-ellipsoid propagation.
- `supportDualFeasible_of_lmi`, `lamW_le_alpha_of_lmi`, `supportDualValue_le_alpha_of_lmi`:
  automatic deduction of support-value dual feasibility and $\hat\beta_{k+1} \le \alpha$ from
  feasibility of Theorem 1's 5-block LMI `\eqref{eq:LMI}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_03535

open scoped Matrix MatrixOrder InnerProductSpace

section SupportDuality

private lemma dotProduct_sumElim {α β : Type*} [Fintype α] [Fintype β]
    (u₁ : α → ℝ) (u₂ : β → ℝ) (v₁ : α → ℝ) (v₂ : β → ℝ) :
    Sum.elim u₁ u₂ ⬝ᵥ Sum.elim v₁ v₂ = u₁ ⬝ᵥ v₁ + u₂ ⬝ᵥ v₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

variable {nx nu nw np nq : ℕ}

/-- Matrix $S^0 = [A^{\mathrm{cl}}\ E\ F]^\top Q_{\mathrm{next}}^{-1} [A^{\mathrm{cl}}\ E\ F]$
defining the primal objective $y^\top S^0 y = \eta_{\mathrm{next}}^\top Q_{\mathrm{next}}^{-1}
\eta_{\mathrm{next}}$ on $y = (\eta, \delta p, w)$ (Section 3.2.4, lines 461–463). -/
def supportMatrixS0
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (E : Matrix (Fin nx) (Fin np) ℝ)
    (F : Matrix (Fin nx) (Fin nw) ℝ) (Qnext : Matrix (Fin nx) (Fin nx) ℝ) :
    Matrix (StateNonlinDistIndex nx np nw) (StateNonlinDistIndex nx np nw) ℝ :=
  let M : Matrix (Fin nx) (StateNonlinDistIndex nx np nw) ℝ :=
    Matrix.fromCols Acl (Matrix.fromCols E F)
  Mᵀ * Qnext⁻¹ * M

/-- Matrix $S^1 = \mathrm{diag}(Q^{-1}, 0, 0)$ encoding the state-ellipsoid constraint
$y^\top S^1 y = \eta^\top Q^{-1} \eta \le 1$ (Section 3.2.4, lines 464–468). -/
def supportMatrixS1 (Q : Matrix (Fin nx) (Fin nx) ℝ) :
    Matrix (StateNonlinDistIndex nx np nw) (StateNonlinDistIndex nx np nw) ℝ :=
  Matrix.fromBlocks Q⁻¹ 0 0 (0 : Matrix (Fin np ⊕ Fin nw) (Fin np ⊕ Fin nw) ℝ)

/-- Matrix $S^2 = \begin{bmatrix} C^{\mathrm{cl}} & 0 & G \\ 0 & I & 0 \end{bmatrix}^\top
\mathrm{diag}(-\gamma^2 I, I) \begin{bmatrix} C^{\mathrm{cl}} & 0 & G \\ 0 & I & 0 \end{bmatrix}$
encoding the local Lipschitz constraint $y^\top S^2 y = \lVert \delta p \rVert_2^2
- \gamma^2 \lVert C^{\mathrm{cl}} \eta + G w \rVert_2^2 \le 0$ (Section 3.2.4, lines 475–484). -/
def supportMatrixS2
    (Ccl : Matrix (Fin nq) (Fin nx) ℝ) (G : Matrix (Fin nq) (Fin nw) ℝ) (γ : ℝ) :
    Matrix (StateNonlinDistIndex nx np nw) (StateNonlinDistIndex nx np nw) ℝ :=
  let Marg : Matrix (Fin nq) (StateNonlinDistIndex nx np nw) ℝ :=
    Matrix.fromCols Ccl (Matrix.fromCols (0 : Matrix (Fin nq) (Fin np) ℝ) G)
  let Mp : Matrix (StateNonlinDistIndex nx np nw) (StateNonlinDistIndex nx np nw) ℝ :=
    Matrix.fromBlocks 0 0 0
      (Matrix.fromBlocks (1 : Matrix (Fin np) (Fin np) ℝ) 0 0
        (0 : Matrix (Fin nw) (Fin nw) ℝ))
  Mp - (γ ^ 2) • (Margᵀ * Marg)

/-- Matrix $S^3 = \mathrm{diag}(0, 0, I)$ encoding the unit-norm disturbance constraint
$y^\top S^3 y = \lVert w \rVert_2^2 \le 1$ (Section 3.2.4, lines 469–473). -/
def supportMatrixS3 :
    Matrix (StateNonlinDistIndex nx np nw) (StateNonlinDistIndex nx np nw) ℝ :=
  Matrix.fromBlocks (0 : Matrix (Fin nx) (Fin nx) ℝ) 0 0
    (Matrix.fromBlocks (0 : Matrix (Fin np) (Fin np) ℝ) 0 0
      (1 : Matrix (Fin nw) (Fin nw) ℝ))

/-- Definitional expansion of `supportMatrixS0`. -/
lemma supportMatrixS0_def
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (E : Matrix (Fin nx) (Fin np) ℝ)
    (F : Matrix (Fin nx) (Fin nw) ℝ) (Qnext : Matrix (Fin nx) (Fin nx) ℝ) :
    supportMatrixS0 Acl E F Qnext =
      (Matrix.fromCols Acl (Matrix.fromCols E F))ᵀ * Qnext⁻¹ *
        Matrix.fromCols Acl (Matrix.fromCols E F) := by rfl

/-- Definitional expansion of `supportMatrixS1`. -/
lemma supportMatrixS1_def (Q : Matrix (Fin nx) (Fin nx) ℝ) :
    supportMatrixS1 (np := np) (nw := nw) Q =
      Matrix.fromBlocks Q⁻¹ 0 0 (0 : Matrix (Fin np ⊕ Fin nw) (Fin np ⊕ Fin nw) ℝ) := by rfl

/-- Definitional expansion of `supportMatrixS2`. -/
lemma supportMatrixS2_def
    (Ccl : Matrix (Fin nq) (Fin nx) ℝ) (G : Matrix (Fin nq) (Fin nw) ℝ) (γ : ℝ) :
    supportMatrixS2 (np := np) Ccl G γ =
      Matrix.fromBlocks 0 0 0
        (Matrix.fromBlocks (1 : Matrix (Fin np) (Fin np) ℝ) 0 0
          (0 : Matrix (Fin nw) (Fin nw) ℝ)) -
        (γ ^ 2) • ((Matrix.fromCols Ccl (Matrix.fromCols (0 : Matrix (Fin nq) (Fin np) ℝ) G))ᵀ *
          Matrix.fromCols Ccl (Matrix.fromCols (0 : Matrix (Fin nq) (Fin np) ℝ) G)) := by rfl

/-- Definitional expansion of `supportMatrixS3`. -/
lemma supportMatrixS3_def :
    supportMatrixS3 (nx := nx) (np := np) (nw := nw) =
      Matrix.fromBlocks (0 : Matrix (Fin nx) (Fin nx) ℝ) 0 0
        (Matrix.fromBlocks (0 : Matrix (Fin np) (Fin np) ℝ) 0 0
          (1 : Matrix (Fin nw) (Fin nw) ℝ)) := by rfl

/-- Dual feasibility for the support-value SDP `\eqref{eq:dual_problem}`: nonnegative multipliers
$\lambda_1, \lambda_2, \lambda_3 \ge 0$ such that
$S^0 - \lambda_1 S^1 - \lambda_2 S^2 - \lambda_3 S^3 \preceq 0$. -/
def IsSupportDualFeasible
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (E : Matrix (Fin nx) (Fin np) ℝ)
    (F : Matrix (Fin nx) (Fin nw) ℝ) (Ccl : Matrix (Fin nq) (Fin nx) ℝ)
    (G : Matrix (Fin nq) (Fin nw) ℝ) (Q Qnext : Matrix (Fin nx) (Fin nx) ℝ)
    (γ lam1 lam2 lam3 : ℝ) : Prop :=
  0 ≤ lam1 ∧ 0 ≤ lam2 ∧ 0 ≤ lam3 ∧
  supportMatrixS0 Acl E F Qnext -
    lam1 • supportMatrixS1 (np := np) (nw := nw) Q -
    lam2 • supportMatrixS2 (np := np) Ccl G γ -
    lam3 • supportMatrixS3 (nx := nx) (np := np) (nw := nw) ≤ 0

/-- Definitional expansion of `IsSupportDualFeasible`. -/
lemma isSupportDualFeasible_def
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (E : Matrix (Fin nx) (Fin np) ℝ)
    (F : Matrix (Fin nx) (Fin nw) ℝ) (Ccl : Matrix (Fin nq) (Fin nx) ℝ)
    (G : Matrix (Fin nq) (Fin nw) ℝ) (Q Qnext : Matrix (Fin nx) (Fin nx) ℝ)
    (γ lam1 lam2 lam3 : ℝ) :
    IsSupportDualFeasible Acl E F Ccl G Q Qnext γ lam1 lam2 lam3 ↔
      0 ≤ lam1 ∧ 0 ≤ lam2 ∧ 0 ≤ lam3 ∧
      supportMatrixS0 Acl E F Qnext -
        lam1 • supportMatrixS1 (np := np) (nw := nw) Q -
        lam2 • supportMatrixS2 (np := np) Ccl G γ -
        lam3 • supportMatrixS3 (nx := nx) (np := np) (nw := nw) ≤ 0 := by exact Iff.rfl

/-- Quadratic form of `supportMatrixS0` evaluates to
`lyapunovValue Qnext (Acl η + F w + E δp)`. -/
theorem quad_supportMatrixS0
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (E : Matrix (Fin nx) (Fin np) ℝ)
    (F : Matrix (Fin nx) (Fin nw) ℝ) (Qnext : Matrix (Fin nx) (Fin nx) ℝ)
    (η : EuclideanSpace ℝ (Fin nx)) (δp : EuclideanSpace ℝ (Fin np))
    (w : EuclideanSpace ℝ (Fin nw)) :
    let y : StateNonlinDistIndex nx np nw → ℝ := Sum.elim η.ofLp (Sum.elim δp.ofLp w.ofLp)
    y ⬝ᵥ supportMatrixS0 Acl E F Qnext *ᵥ y =
      lyapunovValue Qnext (Acl.toEuclideanLin η + F.toEuclideanLin w + E.toEuclideanLin δp) := by
  intro y
  let M : Matrix (Fin nx) (StateNonlinDistIndex nx np nw) ℝ :=
    Matrix.fromCols Acl (Matrix.fromCols E F)
  have hMy : M *ᵥ y = (Acl.toEuclideanLin η + F.toEuclideanLin w + E.toEuclideanLin δp).ofLp := by
    simp only [M, y, Matrix.fromCols_mulVec_sumElim]
    ext i
    simp only [Pi.add_apply, PiLp.add_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    ring
  rw [supportMatrixS0_def, lyapunovValue_eq_dotProduct, ← hMy]
  calc y ⬝ᵥ (Mᵀ * Qnext⁻¹ * M) *ᵥ y
      = y ⬝ᵥ Mᵀ *ᵥ (Qnext⁻¹ * M) *ᵥ y := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (y ᵥ* Mᵀ) ⬝ᵥ (Qnext⁻¹ * M) *ᵥ y := by
          rw [Matrix.dotProduct_mulVec]
    _ = (M *ᵥ y) ⬝ᵥ Qnext⁻¹ *ᵥ (M *ᵥ y) := by
          rw [Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]

/-- Quadratic form of `supportMatrixS1` evaluates to `lyapunovValue Q η`. -/
theorem quad_supportMatrixS1 (Q : Matrix (Fin nx) (Fin nx) ℝ)
    (η : EuclideanSpace ℝ (Fin nx)) (δp : EuclideanSpace ℝ (Fin np))
    (w : EuclideanSpace ℝ (Fin nw)) :
    let y : StateNonlinDistIndex nx np nw → ℝ := Sum.elim η.ofLp (Sum.elim δp.ofLp w.ofLp)
    y ⬝ᵥ supportMatrixS1 (np := np) (nw := nw) Q *ᵥ y = lyapunovValue Q η := by
  intro y
  rw [supportMatrixS1_def, lyapunovValue_eq_dotProduct]
  simp only [y, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero,
    dotProduct_sumElim, dotProduct_zero, Sum.elim_comp_inl]

/-- Quadratic form of `supportMatrixS2` evaluates to
`‖δp‖ ^ 2 - γ ^ 2 * ‖Ccl η + G w‖ ^ 2`. -/
theorem quad_supportMatrixS2
    (Ccl : Matrix (Fin nq) (Fin nx) ℝ) (G : Matrix (Fin nq) (Fin nw) ℝ) (γ : ℝ)
    (η : EuclideanSpace ℝ (Fin nx)) (δp : EuclideanSpace ℝ (Fin np))
    (w : EuclideanSpace ℝ (Fin nw)) :
    let y : StateNonlinDistIndex nx np nw → ℝ := Sum.elim η.ofLp (Sum.elim δp.ofLp w.ofLp)
    y ⬝ᵥ supportMatrixS2 (np := np) Ccl G γ *ᵥ y =
      ‖δp‖ ^ 2 - γ ^ 2 * ‖Ccl.toEuclideanLin η + G.toEuclideanLin w‖ ^ 2 := by
  intro y
  let Marg : Matrix (Fin nq) (StateNonlinDistIndex nx np nw) ℝ :=
    Matrix.fromCols Ccl (Matrix.fromCols (0 : Matrix (Fin nq) (Fin np) ℝ) G)
  have hMarg : Marg *ᵥ y = (Ccl.toEuclideanLin η + G.toEuclideanLin w).ofLp := by
    simp only [Marg, y, Matrix.fromCols_mulVec_sumElim, Matrix.zero_mulVec, zero_add]
    rfl
  have hinner : y ⬝ᵥ (Margᵀ * Marg) *ᵥ y = ‖Ccl.toEuclideanLin η + G.toEuclideanLin w‖ ^ 2 := by
    calc y ⬝ᵥ (Margᵀ * Marg) *ᵥ y
        = y ⬝ᵥ Margᵀ *ᵥ Marg *ᵥ y := by rw [← Matrix.mulVec_mulVec]
      _ = (y ᵥ* Margᵀ) ⬝ᵥ Marg *ᵥ y := by rw [Matrix.dotProduct_mulVec]
      _ = (Marg *ᵥ y) ⬝ᵥ (Marg *ᵥ y) := by rw [Matrix.vecMul_transpose]
      _ = ‖Ccl.toEuclideanLin η + G.toEuclideanLin w‖ ^ 2 := by
            rw [hMarg, ← euclidean_norm_sq_eq_dotProduct]
  rw [supportMatrixS2_def, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, hinner, euclidean_norm_sq_eq_dotProduct δp]
  simp only [y, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec, add_zero,
    zero_add, dotProduct_sumElim, dotProduct_zero, Sum.elim_comp_inr, Sum.elim_comp_inl]

/-- Quadratic form of `supportMatrixS3` evaluates to `‖w‖ ^ 2`. -/
theorem quad_supportMatrixS3
    (η : EuclideanSpace ℝ (Fin nx)) (δp : EuclideanSpace ℝ (Fin np))
    (w : EuclideanSpace ℝ (Fin nw)) :
    let y : StateNonlinDistIndex nx np nw → ℝ := Sum.elim η.ofLp (Sum.elim δp.ofLp w.ofLp)
    y ⬝ᵥ supportMatrixS3 (nx := nx) (np := np) (nw := nw) *ᵥ y = ‖w‖ ^ 2 := by
  intro y
  rw [supportMatrixS3_def, euclidean_norm_sq_eq_dotProduct w]
  simp only [y, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec, add_zero,
    zero_add, dotProduct_sumElim, dotProduct_zero, Sum.elim_comp_inr]

/-- **Weak duality for the support-value problem** (Section 3.2.4, eq. `\eqref{eq:dual_problem}`):
if `(lam1, lam2, lam3)` is dual feasible (`IsSupportDualFeasible`), then for every feasible triple
`(η, δp, w)` satisfying `η ∈ stateEllipsoid Q`, `‖δp‖ ≤ γ * ‖Ccl η + G w‖`,
and `‖w‖ ≤ 1`, the next-step Lyapunov value satisfies
`lyapunovValue Qnext (Acl η + F w + E δp) ≤ lam1 + lam3`. -/
theorem lyapunovValue_next_le_of_supportDualFeasible
    {Acl : Matrix (Fin nx) (Fin nx) ℝ} {E : Matrix (Fin nx) (Fin np) ℝ}
    {F : Matrix (Fin nx) (Fin nw) ℝ} {Ccl : Matrix (Fin nq) (Fin nx) ℝ}
    {G : Matrix (Fin nq) (Fin nw) ℝ} {Q Qnext : Matrix (Fin nx) (Fin nx) ℝ}
    {γ lam1 lam2 lam3 : ℝ}
    (hdual : IsSupportDualFeasible Acl E F Ccl G Q Qnext γ lam1 lam2 lam3)
    {η : EuclideanSpace ℝ (Fin nx)} {δp : EuclideanSpace ℝ (Fin np)}
    {w : EuclideanSpace ℝ (Fin nw)}
    (hη : η ∈ stateEllipsoid Q)
    (hlip : ‖δp‖ ≤ γ * ‖Ccl.toEuclideanLin η + G.toEuclideanLin w‖)
    (hw : ‖w‖ ≤ 1) :
    lyapunovValue Qnext (Acl.toEuclideanLin η + F.toEuclideanLin w + E.toEuclideanLin δp) ≤
      lam1 + lam3 := by
  rw [isSupportDualFeasible_def] at hdual
  obtain ⟨hlam1, hlam2, hlam3, hLMI⟩ := hdual
  let y : StateNonlinDistIndex nx np nw → ℝ := Sum.elim η.ofLp (Sum.elim δp.ofLp w.ofLp)
  have hquad := Matrix.dotProduct_mulVec_nonpos_of_le_zero hLMI y
  simp only [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul] at hquad
  rw [quad_supportMatrixS0 Acl E F Qnext η δp w,
    quad_supportMatrixS1 Q η δp w,
    quad_supportMatrixS2 Ccl G γ η δp w,
    quad_supportMatrixS3 η δp w] at hquad
  have hη1 : lyapunovValue Q η ≤ 1 := mem_stateEllipsoid_iff_lyapunovValue.mp hη
  have hlip_sq : ‖δp‖ ^ 2 - γ ^ 2 * ‖Ccl.toEuclideanLin η + G.toEuclideanLin w‖ ^ 2 ≤ 0 := by
    have hsq : ‖δp‖ ^ 2 ≤ (γ * ‖Ccl.toEuclideanLin η + G.toEuclideanLin w‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hlip 2
    rw [mul_pow] at hsq
    linarith
  have hw_sq : ‖w‖ ^ 2 ≤ 1 := by
    have hsq : ‖w‖ ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
    simpa using hsq
  nlinarith

/-- One-step scaled-ellipsoid propagation from a dual-feasible support bound
$\hat\beta = \lambda_1 + \lambda_3$: $\eta \in \mathcal{E}_Q \implies
\eta_{\mathrm{next}} \in \mathcal{S}(Q_{\mathrm{next}}, \lambda_1 + \lambda_3)$. -/
theorem mem_scaledEllipsoid_next_of_supportDual
    {Acl : Matrix (Fin nx) (Fin nx) ℝ} {E : Matrix (Fin nx) (Fin np) ℝ}
    {F : Matrix (Fin nx) (Fin nw) ℝ} {Ccl : Matrix (Fin nq) (Fin nx) ℝ}
    {G : Matrix (Fin nq) (Fin nw) ℝ} {Q Qnext : Matrix (Fin nx) (Fin nx) ℝ}
    {γ lam1 lam2 lam3 : ℝ}
    (hdual : IsSupportDualFeasible Acl E F Ccl G Q Qnext γ lam1 lam2 lam3)
    {η : EuclideanSpace ℝ (Fin nx)} {δp : EuclideanSpace ℝ (Fin np)}
    {w : EuclideanSpace ℝ (Fin nw)}
    (hη : η ∈ stateEllipsoid Q)
    (hlip : ‖δp‖ ≤ γ * ‖Ccl.toEuclideanLin η + G.toEuclideanLin w‖)
    (hw : ‖w‖ ≤ 1) :
    Acl.toEuclideanLin η + F.toEuclideanLin w + E.toEuclideanLin δp ∈
      scaledEllipsoid Qnext (lam1 + lam3) :=
  mem_scaledEllipsoid_iff_lyapunovValue.mpr
    (lyapunovValue_next_le_of_supportDualFeasible hdual hη hlip hw)

/-- Optimal dual value $\hat\beta$ of `\eqref{eq:dual_problem}`, defined as the infimum of
$\lambda_1 + \lambda_3$ over all dual-feasible triples $(\lambda_1, \lambda_2, \lambda_3)$. -/
def supportDualValue
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (E : Matrix (Fin nx) (Fin np) ℝ)
    (F : Matrix (Fin nx) (Fin nw) ℝ) (Ccl : Matrix (Fin nq) (Fin nx) ℝ)
    (G : Matrix (Fin nq) (Fin nw) ℝ) (Q Qnext : Matrix (Fin nx) (Fin nx) ℝ)
    (γ : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ lam1 lam2 lam3 : ℝ,
    IsSupportDualFeasible Acl E F Ccl G Q Qnext γ lam1 lam2 lam3 ∧ v = lam1 + lam3}

/-- Definitional expansion of `supportDualValue`. -/
lemma supportDualValue_def
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (E : Matrix (Fin nx) (Fin np) ℝ)
    (F : Matrix (Fin nx) (Fin nw) ℝ) (Ccl : Matrix (Fin nq) (Fin nx) ℝ)
    (G : Matrix (Fin nq) (Fin nw) ℝ) (Q Qnext : Matrix (Fin nx) (Fin nx) ℝ)
    (γ : ℝ) :
    supportDualValue Acl E F Ccl G Q Qnext γ =
      sInf {v : ℝ | ∃ lam1 lam2 lam3 : ℝ,
        IsSupportDualFeasible Acl E F Ccl G Q Qnext γ lam1 lam2 lam3 ∧ v = lam1 + lam3} := by rfl

/-- When the support-value dual SDP is feasible, `supportDualValue` is nonnegative. -/
theorem supportDualValue_nonneg
    {Acl : Matrix (Fin nx) (Fin nx) ℝ} {E : Matrix (Fin nx) (Fin np) ℝ}
    {F : Matrix (Fin nx) (Fin nw) ℝ} {Ccl : Matrix (Fin nq) (Fin nx) ℝ}
    {G : Matrix (Fin nq) (Fin nw) ℝ} {Q Qnext : Matrix (Fin nx) (Fin nx) ℝ}
    {γ : ℝ}
    (hfeas : ∃ lam1 lam2 lam3 : ℝ,
      IsSupportDualFeasible Acl E F Ccl G Q Qnext γ lam1 lam2 lam3) :
    0 ≤ supportDualValue Acl E F Ccl G Q Qnext γ := by
  obtain ⟨lam1, lam2, lam3, h⟩ := hfeas
  have hDne :
      {v : ℝ | ∃ l1 l2 l3 : ℝ,
        IsSupportDualFeasible Acl E F Ccl G Q Qnext γ l1 l2 l3 ∧ v = l1 + l3}.Nonempty :=
    ⟨lam1 + lam3, lam1, lam2, lam3, h, rfl⟩
  rw [supportDualValue_def]
  refine le_csInf hDne ?_
  rintro v ⟨l1, l2, l3, hl, rfl⟩
  rw [isSupportDualFeasible_def] at hl
  exact add_nonneg hl.1 hl.2.2.1

/-- Primal feasible objective values of the support-value problem (Section 3.2.4, lines 444–450).
-/
def supportPrimalValues
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (E : Matrix (Fin nx) (Fin np) ℝ)
    (F : Matrix (Fin nx) (Fin nw) ℝ) (Ccl : Matrix (Fin nq) (Fin nx) ℝ)
    (G : Matrix (Fin nq) (Fin nw) ℝ) (Q Qnext : Matrix (Fin nx) (Fin nx) ℝ)
    (γ : ℝ) : Set ℝ :=
  {v : ℝ | ∃ (η : EuclideanSpace ℝ (Fin nx)) (δp : EuclideanSpace ℝ (Fin np))
    (w : EuclideanSpace ℝ (Fin nw)),
    η ∈ stateEllipsoid Q ∧
    ‖δp‖ ≤ γ * ‖Ccl.toEuclideanLin η + G.toEuclideanLin w‖ ∧
    ‖w‖ ≤ 1 ∧
    v = lyapunovValue Qnext (Acl.toEuclideanLin η + F.toEuclideanLin w + E.toEuclideanLin δp)}

/-- Definitional expansion of `supportPrimalValues`. -/
lemma supportPrimalValues_def
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (E : Matrix (Fin nx) (Fin np) ℝ)
    (F : Matrix (Fin nx) (Fin nw) ℝ) (Ccl : Matrix (Fin nq) (Fin nx) ℝ)
    (G : Matrix (Fin nq) (Fin nw) ℝ) (Q Qnext : Matrix (Fin nx) (Fin nx) ℝ)
    (γ : ℝ) :
    supportPrimalValues Acl E F Ccl G Q Qnext γ =
      {v : ℝ | ∃ (η : EuclideanSpace ℝ (Fin nx)) (δp : EuclideanSpace ℝ (Fin np))
        (w : EuclideanSpace ℝ (Fin nw)),
        η ∈ stateEllipsoid Q ∧
        ‖δp‖ ≤ γ * ‖Ccl.toEuclideanLin η + G.toEuclideanLin w‖ ∧
        ‖w‖ ≤ 1 ∧
        v = lyapunovValue Qnext
          (Acl.toEuclideanLin η + F.toEuclideanLin w + E.toEuclideanLin δp)} := by rfl

/-- **Weak duality between optimal primal and dual support values**: when the dual
problem `\eqref{eq:dual_problem}` is feasible, $\beta^* = \sup \mathrm{primal} \le \hat\beta$. -/
theorem primalSupportSup_le_dualValue
    {Acl : Matrix (Fin nx) (Fin nx) ℝ} {E : Matrix (Fin nx) (Fin np) ℝ}
    {F : Matrix (Fin nx) (Fin nw) ℝ} {Ccl : Matrix (Fin nq) (Fin nx) ℝ}
    {G : Matrix (Fin nq) (Fin nw) ℝ} {Q Qnext : Matrix (Fin nx) (Fin nx) ℝ}
    {γ : ℝ}
    (hfeas : ∃ lam1 lam2 lam3 : ℝ, IsSupportDualFeasible Acl E F Ccl G Q Qnext γ lam1 lam2 lam3) :
    sSup (supportPrimalValues Acl E F Ccl G Q Qnext γ) ≤
      supportDualValue Acl E F Ccl G Q Qnext γ := by
  rw [supportPrimalValues_def, supportDualValue_def]
  have hPne :
      {v : ℝ | ∃ (η : EuclideanSpace ℝ (Fin nx)) (δp : EuclideanSpace ℝ (Fin np))
        (w : EuclideanSpace ℝ (Fin nw)),
        η ∈ stateEllipsoid Q ∧
        ‖δp‖ ≤ γ * ‖Ccl.toEuclideanLin η + G.toEuclideanLin w‖ ∧
        ‖w‖ ≤ 1 ∧
        v = lyapunovValue Qnext
          (Acl.toEuclideanLin η + F.toEuclideanLin w + E.toEuclideanLin δp)}.Nonempty := by
    refine ⟨lyapunovValue Qnext 0, 0, 0, 0, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp
    · simp
  have hDne :
      {v : ℝ | ∃ lam1 lam2 lam3 : ℝ,
        IsSupportDualFeasible Acl E F Ccl G Q Qnext γ lam1 lam2 lam3 ∧ v = lam1 + lam3}.Nonempty :=
    by
    obtain ⟨lam1, lam2, lam3, h⟩ := hfeas
    exact ⟨lam1 + lam3, lam1, lam2, lam3, h, rfl⟩
  refine csSup_le hPne ?_
  rintro v ⟨η, δp, w, hη, hlip, hw, rfl⟩
  refine le_csInf hDne ?_
  rintro d ⟨lam1, lam2, lam3, hdual, rfl⟩
  exact lyapunovValue_next_le_of_supportDualFeasible hdual hη hlip hw

/-- **Weak duality at the optimal dual value**: if the dual problem is feasible, then
every feasible `(η, δp, w)` satisfies
`lyapunovValue Qnext (Acl η + F w + E δp) ≤ supportDualValue Acl E F Ccl G Q Qnext γ`. -/
theorem lyapunovValue_next_le_supportDualValue
    {Acl : Matrix (Fin nx) (Fin nx) ℝ} {E : Matrix (Fin nx) (Fin np) ℝ}
    {F : Matrix (Fin nx) (Fin nw) ℝ} {Ccl : Matrix (Fin nq) (Fin nx) ℝ}
    {G : Matrix (Fin nq) (Fin nw) ℝ} {Q Qnext : Matrix (Fin nx) (Fin nx) ℝ}
    {γ : ℝ}
    (hfeas : ∃ lam1 lam2 lam3 : ℝ, IsSupportDualFeasible Acl E F Ccl G Q Qnext γ lam1 lam2 lam3)
    {η : EuclideanSpace ℝ (Fin nx)} {δp : EuclideanSpace ℝ (Fin np)}
    {w : EuclideanSpace ℝ (Fin nw)}
    (hη : η ∈ stateEllipsoid Q)
    (hlip : ‖δp‖ ≤ γ * ‖Ccl.toEuclideanLin η + G.toEuclideanLin w‖)
    (hw : ‖w‖ ≤ 1) :
    lyapunovValue Qnext (Acl.toEuclideanLin η + F.toEuclideanLin w + E.toEuclideanLin δp) ≤
      supportDualValue Acl E F Ccl G Q Qnext γ := by
  have hDne :
      {v : ℝ | ∃ lam1 lam2 lam3 : ℝ,
        IsSupportDualFeasible Acl E F Ccl G Q Qnext γ lam1 lam2 lam3 ∧ v = lam1 + lam3}.Nonempty :=
    by
    obtain ⟨lam1, lam2, lam3, h⟩ := hfeas
    exact ⟨lam1 + lam3, lam1, lam2, lam3, h, rfl⟩
  rw [supportDualValue_def]
  refine le_csInf hDne ?_
  rintro d ⟨lam1, lam2, lam3, hdual, rfl⟩
  exact lyapunovValue_next_le_of_supportDualFeasible hdual hη hlip hw

/-- Any feasible point of the 5-block LMI `\eqref{eq:LMI}` automatically yields a dual-feasible
triple `(max (α - lamW) 0, νp⁻¹, lamW)` for the support-value dual SDP `\eqref{eq:dual_problem}`.
-/
theorem supportDualFeasible_of_lmi
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (E : Matrix (Fin nx) (Fin np) ℝ) (F : Matrix (Fin nx) (Fin nw) ℝ)
    (C : Matrix (Fin nq) (Fin nx) ℝ) (D : Matrix (Fin nq) (Fin nu) ℝ)
    (G : Matrix (Fin nq) (Fin nw) ℝ)
    {Q Qnext : Matrix (Fin nx) (Fin nx) ℝ} (hQ : Q.PosDef) (hQnext : Qnext.PosDef)
    (Y : Matrix (Fin nu) (Fin nx) ℝ) {α γ νp lamW : ℝ}
    (hγ : 0 < γ) (hνp : 0 < νp) (hlamW : 0 < lamW)
    (hLMI : (funnelLMIMatrix A B E F C D G Q Qnext Y α γ νp lamW).PosSemidef) :
    IsSupportDualFeasible (A + B * (Y * Q⁻¹)) E F (C + D * (Y * Q⁻¹)) G Q Qnext γ
      (max (α - lamW) 0) νp⁻¹ lamW := by
  have hsproc : lyapunovSProcedureMatrix A B E F C D G Q Qnext (Y * Q⁻¹) α γ νp⁻¹ lamW ≤ 0 :=
    (funnelLMIMatrix_posSemidef_iff_sProcedure A B E F C D G hQ hQnext Y hγ hνp).mp hLMI
  rw [isSupportDualFeasible_def]
  refine ⟨le_max_right _ _, (inv_pos.mpr hνp).le, hlamW.le, ?_⟩
  let lam1 := max (α - lamW) 0
  let Dblk : Matrix (StateNonlinDistIndex nx np nw) (StateNonlinDistIndex nx np nw) ℝ :=
    Matrix.fromBlocks (((α - lamW) - lam1) • Q⁻¹) 0 0
      (0 : Matrix (Fin np ⊕ Fin nw) (Fin np ⊕ Fin nw) ℝ)
  have hDiff :
      supportMatrixS0 (A + B * (Y * Q⁻¹)) E F Qnext -
        lam1 • supportMatrixS1 (np := np) (nw := nw) Q -
        νp⁻¹ • supportMatrixS2 (np := np) (C + D * (Y * Q⁻¹)) G γ -
        lamW • supportMatrixS3 (nx := nx) (np := np) (nw := nw) =
      lyapunovSProcedureMatrix A B E F C D G Q Qnext (Y * Q⁻¹) α γ νp⁻¹ lamW + Dblk := by
    rw [supportMatrixS0_def, supportMatrixS1_def, supportMatrixS2_def, supportMatrixS3_def,
      lyapunovSProcedureMatrix_def]
    ext (i | i | i) (j | j | j) <;>
      simp only [Dblk, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply, smul_eq_mul] <;>
      ring
  have hDblk : Dblk ≤ 0 := by
    rw [Matrix.le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
    refine ⟨?_, fun z ↦ ?_⟩
    · have hQinv_symm : (Q⁻¹)ᵀ = Q⁻¹ := hQ.inv.isHermitian
      rw [Matrix.IsSymm]
      simp [Dblk, Matrix.fromBlocks_transpose, Matrix.transpose_smul, hQinv_symm]
    · have hz : Dblk *ᵥ z = Sum.elim (((α - lamW) - lam1) • (Q⁻¹ *ᵥ (z ∘ Sum.inl))) 0 := by
        simp [Dblk, Matrix.fromBlocks_mulVec, Matrix.smul_mulVec]
      rw [← Sum.elim_comp_inl_inr z]
      conv_lhs => rhs; rw [Sum.elim_comp_inl_inr z, hz]
      rw [dotProduct_sumElim, dotProduct_zero, add_zero, dotProduct_smul, smul_eq_mul]
      have hnonpos : (α - lamW) - lam1 ≤ 0 := sub_nonpos.mpr (le_max_left _ _)
      have hquad : 0 ≤ (z ∘ Sum.inl) ⬝ᵥ Q⁻¹ *ᵥ (z ∘ Sum.inl) := by
        simpa only [star_trivial] using hQ.inv.posSemidef.dotProduct_mulVec_nonneg (z ∘ Sum.inl)
      exact mul_nonpos_of_nonpos_of_nonneg hnonpos hquad
  rw [hDiff]
  exact add_nonpos hsproc hDblk

/-- When `0 < nx` and `Q.PosDef`, positive semidefiniteness of `funnelLMIMatrix` forces
`lamW ≤ α`. -/
theorem lamW_le_alpha_of_lmi (hnx : 0 < nx)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (E : Matrix (Fin nx) (Fin np) ℝ) (F : Matrix (Fin nx) (Fin nw) ℝ)
    (C : Matrix (Fin nq) (Fin nx) ℝ) (D : Matrix (Fin nq) (Fin nu) ℝ)
    (G : Matrix (Fin nq) (Fin nw) ℝ)
    {Q Qnext : Matrix (Fin nx) (Fin nx) ℝ} (hQ : Q.PosDef)
    (Y : Matrix (Fin nu) (Fin nx) ℝ) {α γ νp lamW : ℝ}
    (hLMI : (funnelLMIMatrix A B E F C D G Q Qnext Y α γ νp lamW).PosSemidef) :
    lamW ≤ α := by
  let η : Fin nx → ℝ := Pi.single ⟨0, hnx⟩ 1
  let z : LMIIndex nx np nw nq → ℝ := Sum.elim (Sum.elim η (Sum.elim 0 0)) (Sum.elim 0 0)
  have hnn :
      0 ≤ star z ⬝ᵥ funnelLMIMatrix A B E F C D G Q Qnext Y α γ νp lamW *ᵥ z :=
    hLMI.dotProduct_mulVec_nonneg z
  have hval :
      star z ⬝ᵥ funnelLMIMatrix A B E F C D G Q Qnext Y α γ νp lamW *ᵥ z =
        (α - lamW) * (η ⬝ᵥ Q *ᵥ η) := by
    rw [star_trivial]
    rw [funnelLMIMatrix_dotProduct_mulVec]
    simp
  rw [hval] at hnn
  have hη0 : η ≠ 0 := by
    intro h0
    have h0' := congrFun h0 ⟨0, hnx⟩
    simp [η] at h0'
  have hQpos : 0 < η ⬝ᵥ Q *ᵥ η := by
    simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hη0
  have hdiff : 0 ≤ α - lamW := (mul_nonneg_iff_of_pos_right hQpos).mp hnn
  linarith

/-- When `0 < nx`, any feasible point of the 5-block LMI `\eqref{eq:LMI}` bounds the optimal dual
value by `α`: `supportDualValue ... ≤ α`. -/
theorem supportDualValue_le_alpha_of_lmi (hnx : 0 < nx)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (E : Matrix (Fin nx) (Fin np) ℝ) (F : Matrix (Fin nx) (Fin nw) ℝ)
    (C : Matrix (Fin nq) (Fin nx) ℝ) (D : Matrix (Fin nq) (Fin nu) ℝ)
    (G : Matrix (Fin nq) (Fin nw) ℝ)
    {Q Qnext : Matrix (Fin nx) (Fin nx) ℝ} (hQ : Q.PosDef) (hQnext : Qnext.PosDef)
    (Y : Matrix (Fin nu) (Fin nx) ℝ) {α γ νp lamW : ℝ}
    (hγ : 0 < γ) (hνp : 0 < νp) (hlamW : 0 < lamW)
    (hLMI : (funnelLMIMatrix A B E F C D G Q Qnext Y α γ νp lamW).PosSemidef) :
    supportDualValue (A + B * (Y * Q⁻¹)) E F (C + D * (Y * Q⁻¹)) G Q Qnext γ ≤ α := by
  have hdual := supportDualFeasible_of_lmi A B E F C D G hQ hQnext Y hγ hνp hlamW hLMI
  have hle := lamW_le_alpha_of_lmi hnx A B E F C D G hQ Y hLMI
  have hmax : max (α - lamW) 0 = α - lamW := max_eq_left (sub_nonneg.mpr hle)
  rw [supportDualValue_def]
  have hmem :
      α ∈ {v : ℝ | ∃ lam1 lam2 lam3 : ℝ,
        IsSupportDualFeasible (A + B * (Y * Q⁻¹)) E F (C + D * (Y * Q⁻¹)) G Q Qnext γ
          lam1 lam2 lam3 ∧ v = lam1 + lam3} :=
    ⟨max (α - lamW) 0, νp⁻¹, lamW, hdual, by simp [hmax]⟩
  refine csInf_le ⟨0, fun v ⟨l1, _, l3, hl, hv⟩ ↦ ?_⟩ hmem
  subst hv
  rw [isSupportDualFeasible_def] at hl
  exact add_nonneg hl.1 hl.2.2.1

end SupportDuality

end Papers.arxiv_2209_03535
