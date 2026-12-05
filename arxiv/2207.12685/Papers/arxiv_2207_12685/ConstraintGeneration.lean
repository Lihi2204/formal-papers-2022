module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bai Cui, Ahmed Zamzam, Andrey Bernstein,
   "Enabling Grid-Aware Market Participation of Aggregate Flexible Resources", arXiv:2207.12685
   (v1), https://arxiv.org/abs/2207.12685. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2207_12685.QuadraticCostCurve

import PaperLib.Optimization.Conic.CuttingPlane

/-!
# Constraint Generation Algorithm: Master SDP, Concave QP Subproblem, and Termination

This module formalizes the constraint generation algorithm for multi-time-step quadratic cost curve
design in Section III-B (lines 708–740, Equations (32)–(33)) of Bai Cui, Ahmed Zamzam, and Andrey
Bernstein, *"Enabling Grid-Aware Market Participation of Aggregate Flexible Resources"*
(`arXiv:2207.12685v1`), proved under standard Lean axioms:

1. **Master semidefinite program (Equation (32))**:
   - `IsMasterSDPFeasible` (using $\mathrm{Tr}((\mathbf{p}^0_* (\mathbf{p}^0_*)^\top)\mathbf{Q}) =
     (\mathbf{p}^0_*)^\top \mathbf{Q} \mathbf{p}^0_*$ and $\mathbf{Q} + \tilde{\mathbf{Q}} = 0$,
     $\tilde{\mathbf{Q}} \succeq 0$), `IsMasterSDPOpt`, and
     `isMasterSDPFeasible_iff_forall_innerQuadSlack`.
2. **Concave QP subproblem (Equation (33)) and slack nonpositivity**:
   - `IsSubproblemOpt` (global minimization of `innerQuadSlack` over $\mathcal{D}$),
     `exists_subproblem_extremePoint_opt` (existence of an extreme-point global minimizer lying in
     $\mathcal{I} \subseteq \mathcal{D}^+$), and `subproblem_slack_nonpos_of_isMasterSDPOpt`
     ($S_k \le 0$ at every master SDP optimum on any $\mathcal{I}_k \subseteq \mathcal{D}$, which
     explains the negative stopping tolerance $\epsilon < 0$ on line 710).
3. **Iteration trace, optimality certificates, and finite termination**:
   - `CGIterate`, `IsOptimalCGIterate`, `IsCGStep`, and `IsCGExecution`.
   - `cg_lower_bound_le_opt`, `cg_monotone_objectives`, `cg_optimal_of_nonneg_slack`,
     `cg_eps_feasible_of_ge_eps`, `cg_subproblemSol_not_mem_of_lt_eps`, and
     `cg_terminates_within_card` (`((seq 0).scenarios).ncard + K ≤
     (Set.extremePoints ℝ (polyDisaggSet D b W u)).ncard`), plus the concrete two-iterate execution
     witness `exists_cgExecution_symmBox_witness`.

## Main declarations

- `Papers.arxiv_2207_12685.IsMasterSDPFeasible`,
  `Papers.arxiv_2207_12685.isMasterSDPFeasible_iff_forall_innerQuadSlack`,
  `Papers.arxiv_2207_12685.IsMasterSDPOpt`.
- `Papers.arxiv_2207_12685.IsSubproblemOpt`,
  `Papers.arxiv_2207_12685.exists_subproblem_extremePoint_opt`,
  `Papers.arxiv_2207_12685.subproblem_slack_nonpos_of_isMasterSDPOpt`.
- `Papers.arxiv_2207_12685.CGIterate`,
  `Papers.arxiv_2207_12685.IsOptimalCGIterate`,
  `Papers.arxiv_2207_12685.IsCGStep`,
  `Papers.arxiv_2207_12685.IsCGExecution`,
  `Papers.arxiv_2207_12685.cg_lower_bound_le_opt`,
  `Papers.arxiv_2207_12685.cg_monotone_objectives`,
  `Papers.arxiv_2207_12685.cg_optimal_of_nonneg_slack`,
  `Papers.arxiv_2207_12685.cg_eps_feasible_of_ge_eps`,
  `Papers.arxiv_2207_12685.cg_subproblemSol_not_mem_of_lt_eps`,
  `Papers.arxiv_2207_12685.cg_terminates_within_card`,
  `Papers.arxiv_2207_12685.exists_cgExecution_symmBox_witness`.

## Source correspondence

- Section III-B, lines 708–740, Equations (32)–(33):
  `IsMasterSDPFeasible`, `IsMasterSDPOpt`, `IsSubproblemOpt`,
  `exists_subproblem_extremePoint_opt`, `subproblem_slack_nonpos_of_isMasterSDPOpt`,
  `CGIterate`, `IsOptimalCGIterate`, `IsCGStep`, `IsCGExecution`, `cg_lower_bound_le_opt`,
  `cg_monotone_objectives`, `cg_optimal_of_nonneg_slack`, `cg_eps_feasible_of_ge_eps`,
  `cg_terminates_within_card`, `exists_cgExecution_symmBox_witness`.
-/

public section

namespace Papers.arxiv_2207_12685

open Matrix BigOperators Set

/-! ### 1. Master SDP (Equation (32)) and concave QP subproblem (Equation (33)) -/

/-- Master semidefinite program feasibility on a subset $\mathcal{I}_k$ of scenarios
(Equation (32) of `arXiv:2207.12685v1`):
- $\mathrm{Tr}((\mathbf{p}^0_* (\mathbf{p}^0_*)^\top)\mathbf{Q}) + (\mathbf{p}^0_*)^\top \mathbf{y}
  + z - c_b (\mathbf{p}^g_*)^\top \mathbf{1} + c_s (\mathbf{p}^\ell_*)^\top \mathbf{1} \ge 0$
  for all $(\mathbf{p}^0_*, \mathbf{p}^g_*, \mathbf{p}^\ell_*) \in \mathcal{I}_k$,
- $\mathbf{Q} + \tilde{\mathbf{Q}} = 0$ and $\tilde{\mathbf{Q}} \succeq 0$. -/
def IsMasterSDPFeasible {T_idx n : Type*} [Fintype T_idx] [Fintype n] (cb cs : ℝ)
    (I_k : Set ((T_idx → ℝ) × (n → ℝ) × (n → ℝ)))
    (Q : Matrix T_idx T_idx ℝ) (y : T_idx → ℝ) (z : ℝ) : Prop :=
  (∃ Qtilde : Matrix T_idx T_idx ℝ, Q + Qtilde = 0 ∧ Qtilde.PosSemidef) ∧
    ∀ w ∈ I_k,
      0 ≤ (Matrix.vecMulVec w.1 w.1 * Q).trace + w.1 ⬝ᵥ y + z -
        cb * (w.2.1 ⬝ᵥ onesVec n) + cs * (w.2.2 ⬝ᵥ onesVec n)

lemma isMasterSDPFeasible_def {T_idx n : Type*} [Fintype T_idx] [Fintype n] (cb cs : ℝ)
    (I_k : Set ((T_idx → ℝ) × (n → ℝ) × (n → ℝ)))
    (Q : Matrix T_idx T_idx ℝ) (y : T_idx → ℝ) (z : ℝ) :
    IsMasterSDPFeasible cb cs I_k Q y z =
      ((∃ Qtilde : Matrix T_idx T_idx ℝ, Q + Qtilde = 0 ∧ Qtilde.PosSemidef) ∧
        ∀ w ∈ I_k,
          0 ≤ (Matrix.vecMulVec w.1 w.1 * Q).trace + w.1 ⬝ᵥ y + z -
            cb * (w.2.1 ⬝ᵥ onesVec n) + cs * (w.2.2 ⬝ᵥ onesVec n)) := by rfl

private lemma trace_vecMulVec_mul_eq_dotProduct_mulVec {T_idx : Type*} [Fintype T_idx]
    (Q : Matrix T_idx T_idx ℝ) (p0 : T_idx → ℝ) :
    (Matrix.vecMulVec p0 p0 * Q).trace = p0 ⬝ᵥ (Q *ᵥ p0) := by
  rw [Matrix.trace_mul_comm, Matrix.trace_mul_vecMulVec]

/-- Equivalence of `IsMasterSDPFeasible` (Equation (32)) with $-\mathbf{Q} \succeq 0$ and
`0 ≤ innerQuadSlack cb cs Q y z w` for all `w ∈ I_k`. -/
theorem isMasterSDPFeasible_iff_forall_innerQuadSlack {T_idx n : Type*} [Fintype T_idx] [Fintype n]
    (cb cs : ℝ) (I_k : Set ((T_idx → ℝ) × (n → ℝ) × (n → ℝ)))
    (Q : Matrix T_idx T_idx ℝ) (y : T_idx → ℝ) (z : ℝ) :
    IsMasterSDPFeasible cb cs I_k Q y z ↔
      (-Q).PosSemidef ∧ ∀ w ∈ I_k, 0 ≤ innerQuadSlack cb cs Q y z w := by
  simp only [IsMasterSDPFeasible, trace_vecMulVec_mul_eq_dotProduct_mulVec, innerQuadSlack_apply]
  refine and_congr_left fun _ ↦ ?_
  constructor
  · rintro ⟨Qtilde, hsum, hpsd⟩
    have hqt : Qtilde = -Q := eq_neg_of_add_eq_zero_right hsum
    rwa [← hqt]
  · intro hpsd
    exact ⟨-Q, add_neg_cancel Q, hpsd⟩

/-- Global optimality of `(Q_k, y_k, z_k)` for the master SDP (Equation (32)) over `I_k`. -/
def IsMasterSDPOpt {T_idx n : Type*} [Fintype T_idx] [LinearOrder T_idx] [Fintype n]
    (pLow pHigh : T_idx → ℝ) (cb cs : ℝ)
    (I_k : Set ((T_idx → ℝ) × (n → ℝ) × (n → ℝ)))
    (Q_k : Matrix T_idx T_idx ℝ) (y_k : T_idx → ℝ) (z_k : ℝ) : Prop :=
  IsMasterSDPFeasible cb cs I_k Q_k y_k z_k ∧
    ∀ Q y z, IsMasterSDPFeasible cb cs I_k Q y z →
      quadObj pLow pHigh Q_k y_k z_k ≤ quadObj pLow pHigh Q y z

lemma isMasterSDPOpt_def {T_idx n : Type*} [Fintype T_idx] [LinearOrder T_idx] [Fintype n]
    (pLow pHigh : T_idx → ℝ) (cb cs : ℝ)
    (I_k : Set ((T_idx → ℝ) × (n → ℝ) × (n → ℝ)))
    (Q_k : Matrix T_idx T_idx ℝ) (y_k : T_idx → ℝ) (z_k : ℝ) :
    IsMasterSDPOpt pLow pHigh cb cs I_k Q_k y_k z_k =
      (IsMasterSDPFeasible cb cs I_k Q_k y_k z_k ∧
        ∀ Q y z, IsMasterSDPFeasible cb cs I_k Q y z →
          quadObj pLow pHigh Q_k y_k z_k ≤ quadObj pLow pHigh Q y z) := by rfl

/-- Global optimality of `w_k = (p^0_k, p^g_k, p^\ell_k)` for the concave QP subproblem
(Equation (33) of `arXiv:2207.12685v1`) over $\mathcal{D}$ with optimal slack value `S_k`. -/
def IsSubproblemOpt {T_idx m n : Type*} [Fintype T_idx] [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ)
    (cb cs : ℝ) (Q_k : Matrix T_idx T_idx ℝ) (y_k : T_idx → ℝ) (z_k : ℝ)
    (w_k : (T_idx → ℝ) × (n → ℝ) × (n → ℝ)) (S_k : ℝ) : Prop :=
  w_k ∈ polyDisaggSet D b W u ∧
    S_k = innerQuadSlack cb cs Q_k y_k z_k w_k ∧
    ∀ w ∈ polyDisaggSet D b W u, S_k ≤ innerQuadSlack cb cs Q_k y_k z_k w

lemma isSubproblemOpt_def {T_idx m n : Type*} [Fintype T_idx] [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ)
    (cb cs : ℝ) (Q_k : Matrix T_idx T_idx ℝ) (y_k : T_idx → ℝ) (z_k : ℝ)
    (w_k : (T_idx → ℝ) × (n → ℝ) × (n → ℝ)) (S_k : ℝ) :
    IsSubproblemOpt D b W u cb cs Q_k y_k z_k w_k S_k =
      (w_k ∈ polyDisaggSet D b W u ∧
        S_k = innerQuadSlack cb cs Q_k y_k z_k w_k ∧
        ∀ w ∈ polyDisaggSet D b W u, S_k ≤ innerQuadSlack cb cs Q_k y_k z_k w) := by rfl

/-- Existence of a global minimizer of the concave QP subproblem (Equation (33)) at an extreme
point of $\mathcal{D}$ (which also lies in $\mathcal{D}^+$). -/
theorem exists_subproblem_extremePoint_opt
    {T_idx m n : Type*} [Fintype T_idx] [Finite m] [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    (hne : (polyDisaggSet D b W u).Nonempty)
    (hW_bdd : ∀ r : n → ℝ, W *ᵥ r ≤ 0 → r = 0)
    {cb cs : ℝ} (hcbcs : cb ≤ cs) {Q_k : Matrix T_idx T_idx ℝ} (hQ : (-Q_k).PosSemidef)
    (y_k : T_idx → ℝ) (z_k : ℝ) :
    ∃ (w_k : (T_idx → ℝ) × (n → ℝ) × (n → ℝ)) (S_k : ℝ),
      w_k ∈ Set.extremePoints ℝ (polyDisaggSet D b W u) ∧
      w_k ∈ orthogDisaggSet D b W u ∧
      IsSubproblemOpt D b W u cb cs Q_k y_k z_k w_k S_k := by
  obtain ⟨w_k, hw_ext, hw_min⟩ :=
    exists_isMinOn_polyDisaggSet_innerQuadSlack_extremePoints hne hW_bdd hcbcs hQ y_k z_k
  exact ⟨w_k, innerQuadSlack cb cs Q_k y_k z_k w_k, hw_ext,
    extremePoints_polyDisaggSet_subset_orthogDisaggSet D b W u hw_ext,
    extremePoints_subset hw_ext, rfl, fun w hw ↦ hw_min hw⟩

/-- **Nonpositivity of the subproblem slack at any master SDP optimum** (Section III-B, lines
710–739): whenever $\mathcal{I}_k \subseteq \mathcal{D}$ and $(\mathbf{Q}_k, \mathbf{y}_k, z_k)$
globally minimizes `quadObj` over the master SDP on $\mathcal{I}_k$, the subproblem minimum slack
satisfies $S_k \le 0$ (otherwise shifting $z_k \mapsto z_k - S_k$ would preserve master SDP
feasibility on $\mathcal{I}_k$ while strictly decreasing `quadObj` by $6 S_k > 0$). -/
theorem subproblem_slack_nonpos_of_isMasterSDPOpt
    {T_idx m n : Type*} [Fintype T_idx] [LinearOrder T_idx] [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    {pLow pHigh : T_idx → ℝ} {cb cs : ℝ}
    {I_k : Set ((T_idx → ℝ) × (n → ℝ) × (n → ℝ))}
    (hI_sub : I_k ⊆ polyDisaggSet D b W u)
    {Q_k : Matrix T_idx T_idx ℝ} {y_k : T_idx → ℝ} {z_k : ℝ}
    (hm : IsMasterSDPOpt pLow pHigh cb cs I_k Q_k y_k z_k)
    {w_k : (T_idx → ℝ) × (n → ℝ) × (n → ℝ)} {S_k : ℝ}
    (hs : IsSubproblemOpt D b W u cb cs Q_k y_k z_k w_k S_k) :
    S_k ≤ 0 := by
  have hQ : (-Q_k).PosSemidef :=
    ((isMasterSDPFeasible_iff_forall_innerQuadSlack cb cs I_k Q_k y_k z_k).mp hm.1).1
  have hshift_feas : IsMasterSDPFeasible cb cs I_k Q_k y_k (z_k - S_k) := by
    rw [isMasterSDPFeasible_iff_forall_innerQuadSlack]
    refine ⟨hQ, fun w hw ↦ ?_⟩
    have hw_min := hs.2.2 w (hI_sub hw)
    simp only [innerQuadSlack_apply] at hw_min ⊢
    linarith
  have hobj_le := hm.2 Q_k y_k (z_k - S_k) hshift_feas
  simp only [quadObj_apply] at hobj_le
  linarith

/-! ### 2. Constraint generation execution trace, optimality, and finite termination -/

/-- Iterate at step $k$ of the constraint generation algorithm (Section III-B, lines 710–740):
active scenario subset $\mathcal{I}_k$, master SDP solution $(\mathbf{Q}_k, \mathbf{y}_k, z_k)$,
subproblem optimizer $(\mathbf{p}^0_k, \mathbf{p}^g_k, \mathbf{p}^\ell_k)$, and subproblem optimal
slack $S_k$. -/
@[ext]
structure CGIterate (T_idx n : Type*) where
  /-- Active scenario subset $\mathcal{I}_k \subseteq \mathcal{I}$. -/
  scenarios : Set ((T_idx → ℝ) × (n → ℝ) × (n → ℝ))
  /-- Master SDP quadratic coefficient matrix $\mathbf{Q}_k$. -/
  Q : Matrix T_idx T_idx ℝ
  /-- Master SDP linear coefficient vector $\mathbf{y}_k$. -/
  y : T_idx → ℝ
  /-- Master SDP constant offset $z_k$. -/
  z : ℝ
  /-- Subproblem minimizer $(\mathbf{p}^0_k, \mathbf{p}^g_k, \mathbf{p}^\ell_k)$. -/
  subproblemSol : (T_idx → ℝ) × (n → ℝ) × (n → ℝ)
  /-- Optimal subproblem slack value $S_k$. -/
  slack : ℝ

/-- Optimality of a single iterate `s` of the constraint generation algorithm over extreme points
$\mathcal{I} = \mathrm{extremePoints}(\mathcal{D})$. -/
def IsOptimalCGIterate {T_idx m n : Type*} [Fintype T_idx] [LinearOrder T_idx] [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ)
    (pLow pHigh : T_idx → ℝ) (cb cs : ℝ) (s : CGIterate T_idx n) : Prop :=
  s.scenarios ⊆ Set.extremePoints ℝ (polyDisaggSet D b W u) ∧
    IsMasterSDPOpt pLow pHigh cb cs s.scenarios s.Q s.y s.z ∧
    IsSubproblemOpt D b W u cb cs s.Q s.y s.z s.subproblemSol s.slack

/-- Single transition step of the constraint generation algorithm (Step 3, line 739): if
$S_k < \epsilon$, then $\mathcal{I}_{k+1} = \mathcal{I}_k \cup \{w_k\}$ and $s_{k+1}$ is an
optimal iterate on $\mathcal{I}_{k+1}$. -/
def IsCGStep {T_idx m n : Type*} [Fintype T_idx] [LinearOrder T_idx] [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ)
    (pLow pHigh : T_idx → ℝ) (cb cs eps : ℝ) (s_prev s_next : CGIterate T_idx n) : Prop :=
  IsOptimalCGIterate D b W u pLow pHigh cb cs s_prev ∧
    s_prev.slack < eps ∧
    s_next.scenarios = insert s_prev.subproblemSol s_prev.scenarios ∧
    IsOptimalCGIterate D b W u pLow pHigh cb cs s_next

/-- Finite execution trace `seq : Fin (K + 1) → CGIterate T_idx n` of the constraint generation
algorithm. -/
def IsCGExecution {T_idx m n : Type*} [Fintype T_idx] [LinearOrder T_idx] [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ)
    (pLow pHigh : T_idx → ℝ) (cb cs eps : ℝ) {K : ℕ}
    (seq : Fin (K + 1) → CGIterate T_idx n) : Prop :=
  IsOptimalCGIterate D b W u pLow pHigh cb cs (seq 0) ∧
    ∀ k : Fin K, IsCGStep D b W u pLow pHigh cb cs eps (seq k.castSucc) (seq k.succ)

/-- **Master relaxation lower-bound property**: because $\mathcal{I}_k \subseteq \mathcal{I}
\subseteq \mathcal{D}$, any master SDP optimal objective $g(\mathbf{Q}_k, \mathbf{y}_k, z_k)$
is a lower bound on the objective of every robustly feasible quadratic cost curve
$(\mathbf{Q}, \mathbf{y}, z)$. -/
theorem cg_lower_bound_le_opt {T_idx m n : Type*} [Fintype T_idx] [LinearOrder T_idx] [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    {pLow pHigh : T_idx → ℝ} {cb cs : ℝ} {s : CGIterate T_idx n}
    (hs : IsOptimalCGIterate D b W u pLow pHigh cb cs s)
    {Q : Matrix T_idx T_idx ℝ} {y : T_idx → ℝ} {z : ℝ}
    (hfeas : IsRobustQuadFeasible D b W u cb cs Q y z) :
    quadObj pLow pHigh s.Q s.y s.z ≤ quadObj pLow pHigh Q y z := by
  obtain ⟨hQ, hfeas_all⟩ := isRobustQuadFeasible_iff.mp hfeas
  have hm : IsMasterSDPFeasible cb cs s.scenarios Q y z := by
    rw [isMasterSDPFeasible_iff_forall_innerQuadSlack]
    refine ⟨hQ, fun w hw ↦ ?_⟩
    have hD : w ∈ polyDisaggSet D b W u := extremePoints_subset (hs.1 hw)
    rw [innerQuadSlack_eq_sub, sub_nonneg]
    exact hfeas_all w hD
  exact hs.2.1.2 Q y z hm

/-- **Monotone nondecreasing master SDP objectives across iterations**: because
$\mathcal{I}_k \subseteq \mathcal{I}_{k+1}$, the optimal master SDP objective satisfies
$g(\mathbf{Q}_k, \mathbf{y}_k, z_k) \le g(\mathbf{Q}_{k+1}, \mathbf{y}_{k+1}, z_{k+1})$. -/
theorem cg_monotone_objectives {T_idx m n : Type*} [Fintype T_idx] [LinearOrder T_idx] [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    {pLow pHigh : T_idx → ℝ} {cb cs eps : ℝ} {s_prev s_next : CGIterate T_idx n}
    (hstep : IsCGStep D b W u pLow pHigh cb cs eps s_prev s_next) :
    quadObj pLow pHigh s_prev.Q s_prev.y s_prev.z ≤
      quadObj pLow pHigh s_next.Q s_next.y s_next.z := by
  have hm_prev : IsMasterSDPFeasible cb cs s_prev.scenarios s_next.Q s_next.y s_next.z := by
    rw [isMasterSDPFeasible_iff_forall_innerQuadSlack]
    have hm_next :=
      (isMasterSDPFeasible_iff_forall_innerQuadSlack cb cs s_next.scenarios
        s_next.Q s_next.y s_next.z).mp hstep.2.2.2.2.1.1
    refine ⟨hm_next.1, fun w hw ↦ hm_next.2 w ?_⟩
    rw [hstep.2.2.1]
    exact Set.mem_insert_of_mem _ hw
  exact hstep.1.2.1.2 s_next.Q s_next.y s_next.z hm_prev

/-- **Exact global optimality at convergence ($S_k \ge 0$, hence $S_k = 0$)**: if $S_k \ge 0$ at
iteration $k$, then $S_k = 0$ and $(\mathbf{Q}_k, \mathbf{y}_k, z_k)$ is globally feasible over
both $\mathcal{D}$ and $\mathcal{D}^+$ and attains the global minimum of $g(\mathbf{Q}, \mathbf{y},
z)$ over all robustly feasible quadratic cost curves. -/
theorem cg_optimal_of_nonneg_slack
    {T_idx m n : Type*} [Fintype T_idx] [LinearOrder T_idx] [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    {pLow pHigh : T_idx → ℝ} {cb cs : ℝ} {s : CGIterate T_idx n}
    (hs : IsOptimalCGIterate D b W u pLow pHigh cb cs s)
    (hslack : 0 ≤ s.slack) :
    s.slack = 0 ∧
      IsRobustQuadFeasible D b W u cb cs s.Q s.y s.z ∧
      IsRobustQuadFeasibleOrthog D b W u cb cs s.Q s.y s.z ∧
      ∀ Q y z, IsRobustQuadFeasible D b W u cb cs Q y z →
        quadObj pLow pHigh s.Q s.y s.z ≤ quadObj pLow pHigh Q y z := by
  have hslack_le : s.slack ≤ 0 :=
    subproblem_slack_nonpos_of_isMasterSDPOpt (Subset.trans hs.1 extremePoints_subset)
      hs.2.1 hs.2.2
  have hQ : (-s.Q).PosSemidef :=
    ((isMasterSDPFeasible_iff_forall_innerQuadSlack cb cs s.scenarios s.Q s.y s.z).mp
      hs.2.1.1).1
  have hfeas : IsRobustQuadFeasible D b W u cb cs s.Q s.y s.z := by
    rw [isRobustQuadFeasible_iff_forall_innerQuadSlack_nonneg]
    exact ⟨hQ, fun w hw ↦ le_trans hslack (hs.2.2.2.2 w hw)⟩
  exact ⟨le_antisymm hslack_le hslack, hfeas, hfeas.to_orthog,
    fun Q y z hQfeas ↦ cg_lower_bound_le_opt hs hQfeas⟩

/-- **$\epsilon$-feasibility and lower-bound certificate at $S_k \ge \epsilon$**: when the
algorithm stops with $S_k \ge \epsilon$ (for negative tolerance $\epsilon < 0$ as on line 710, or
$\epsilon = 0$), $(\mathbf{Q}_k, \mathbf{y}_k, z_k)$ satisfies the cost-covering inequality up to
additive slack $\epsilon$ for every disaggregation in $\mathcal{D}$ and $\mathcal{D}^+$, while
$g(\mathbf{Q}_k, \mathbf{y}_k, z_k)$ remains a global lower bound on the exact optimal cost. -/
theorem cg_eps_feasible_of_ge_eps
    {T_idx m n : Type*} [Fintype T_idx] [LinearOrder T_idx] [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    {pLow pHigh : T_idx → ℝ} {cb cs eps : ℝ} {s : CGIterate T_idx n}
    (hs : IsOptimalCGIterate D b W u pLow pHigh cb cs s)
    (hslack : eps ≤ s.slack) :
    (∀ w ∈ polyDisaggSet D b W u,
      customerPayment cb cs w.2.1 w.2.2 + eps ≤ quadCostCurve s.Q s.y s.z w.1) ∧
    (∀ w ∈ orthogDisaggSet D b W u,
      customerPayment cb cs w.2.1 w.2.2 + eps ≤ quadCostCurve s.Q s.y s.z w.1) ∧
    (∀ Q y z, IsRobustQuadFeasible D b W u cb cs Q y z →
      quadObj pLow pHigh s.Q s.y s.z ≤ quadObj pLow pHigh Q y z) := by
  have hpoly : ∀ w ∈ polyDisaggSet D b W u,
      customerPayment cb cs w.2.1 w.2.2 + eps ≤ quadCostCurve s.Q s.y s.z w.1 := by
    intro w hw
    have h1 := le_trans hslack (hs.2.2.2.2 w hw)
    rw [innerQuadSlack_eq_sub] at h1
    linarith
  exact ⟨hpoly, fun w hw ↦ hpoly w (orthogDisaggSet_subset_polyDisaggSet D b W u hw),
    fun Q y z hQfeas ↦ cg_lower_bound_le_opt hs hQfeas⟩

/-- **Strict scenario growth before convergence**: whenever $\epsilon \le 0$ and $S_k < \epsilon$,
the subproblem minimizer $w_k$ cannot already belong to $\mathcal{I}_k$ (since
$0 \le \mathrm{innerQuadSlack}(w)$ for every $w \in \mathcal{I}_k$). -/
theorem cg_subproblemSol_not_mem_of_lt_eps
    {T_idx m n : Type*} [Fintype T_idx] [LinearOrder T_idx] [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    {pLow pHigh : T_idx → ℝ} {cb cs eps : ℝ} (heps : eps ≤ 0)
    {s : CGIterate T_idx n} (hs : IsOptimalCGIterate D b W u pLow pHigh cb cs s)
    (hlt : s.slack < eps) :
    s.subproblemSol ∉ s.scenarios := by
  intro hmem
  have hm :=
    ((isMasterSDPFeasible_iff_forall_innerQuadSlack cb cs s.scenarios s.Q s.y s.z).mp
      hs.2.1.1).2 s.subproblemSol hmem
  rw [← hs.2.2.2.1] at hm
  linarith

/-- **Finite termination bound in at most $|\mathcal{I}|$ iterations**: in any constraint
generation execution trace with $\epsilon \le 0$, the active scenario set grows by exactly $1$ at
each non-convergent step and satisfies $|\mathcal{I}_0| + K \le |\mathcal{I}|$ (hence
$K \le |\mathcal{I}|$). -/
theorem cg_terminates_within_card
    {T_idx m n : Type*} [Fintype T_idx] [LinearOrder T_idx] [Finite m] [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    {pLow pHigh : T_idx → ℝ} {cb cs eps : ℝ} (heps : eps ≤ 0)
    {K : ℕ} {seq : Fin (K + 1) → CGIterate T_idx n}
    (hseq : IsCGExecution D b W u pLow pHigh cb cs eps seq) :
    ((seq 0).scenarios).ncard + K ≤
      (Set.extremePoints ℝ (polyDisaggSet D b W u)).ncard := by
  have hfin_I : (Set.extremePoints ℝ (polyDisaggSet D b W u)).Finite :=
    finite_extremePoints_polyDisaggSet D b W u
  have hopt : ∀ j (hj : j ≤ K),
      IsOptimalCGIterate D b W u pLow pHigh cb cs (seq ⟨j, Nat.lt_succ_of_le hj⟩) := by
    intro j
    induction j with
    | zero => intro _; exact hseq.1
    | succ j _ =>
        intro hj
        exact (hseq.2 ⟨j, Nat.lt_of_succ_le hj⟩).2.2.2
  have hcard_eq : ∀ j (hj : j ≤ K),
      ((seq ⟨j, Nat.lt_succ_of_le hj⟩).scenarios).ncard = ((seq 0).scenarios).ncard + j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
        intro hj
        have hj_lt : j < K := Nat.lt_of_succ_le hj
        have hj_le : j ≤ K := le_of_lt hj_lt
        have hstep := hseq.2 ⟨j, hj_lt⟩
        have hnot_mem :
            (seq ⟨j, Nat.lt_succ_of_le hj_le⟩).subproblemSol ∉
              (seq ⟨j, Nat.lt_succ_of_le hj_le⟩).scenarios :=
          cg_subproblemSol_not_mem_of_lt_eps heps (hopt j hj_le) hstep.2.1
        have hfin_prev : ((seq ⟨j, Nat.lt_succ_of_le hj_le⟩).scenarios).Finite :=
          hfin_I.subset (hopt j hj_le).1
        have hscen :
            (seq ⟨j + 1, Nat.lt_succ_of_le hj⟩).scenarios =
              insert (seq ⟨j, Nat.lt_succ_of_le hj_le⟩).subproblemSol
                (seq ⟨j, Nat.lt_succ_of_le hj_le⟩).scenarios :=
          hstep.2.2.1
        rw [hscen, Set.ncard_insert_of_notMem hnot_mem hfin_prev, ih hj_le, Nat.add_assoc]
  rw [← hcard_eq K le_rfl]
  exact Set.ncard_le_ncard (hopt K le_rfl).1 hfin_I

/-! ### 3. Concrete non-trivial two-iterate execution witness -/

private lemma mem_polyDisaggSet_symmBox_iff
    {w : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ)} :
    w ∈ polyDisaggSet (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
        (compileBoxMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (compileBoxRHS ![-1] ![1] 0) ↔
      w.1 0 = w.2.1 0 - w.2.2 0 ∧
        (-1 ≤ w.2.1 0 - w.2.2 0 ∧ w.2.1 0 - w.2.2 0 ≤ 1) ∧
        0 ≤ w.2.1 0 ∧ 0 ≤ w.2.2 0 := by
  rw [mem_polyDisaggSet_iff]
  have hbox :
      compileBoxMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (w.2.1 - w.2.2) ≤
        compileBoxRHS ![-1] ![1] 0 ↔
      (-1 ≤ w.2.1 0 - w.2.2 0 ∧ w.2.1 0 - w.2.2 0 ≤ 1) := by
    rw [← isCompactDERFeasible_iff, isCompactDERFeasible_compileBox_iff,
      Matrix.one_mulVec, add_zero]
    simp only [Pi.le_def, Fin.forall_fin_one, Matrix.cons_val_fin_one, Pi.sub_apply]
  have hp0 : (w.1 = (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (w.2.1 - w.2.2) + 0) ↔
      w.1 0 = w.2.1 0 - w.2.2 0 := by
    rw [Matrix.one_mulVec, add_zero]
    exact ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
  rw [hp0, hbox]
  simp only [Pi.le_def, Fin.forall_fin_one, Pi.zero_apply]

private lemma quadObj_symmBox_eq (Q : Matrix (Fin 1) (Fin 1) ℝ) (y : Fin 1 → ℝ) (z : ℝ) :
    quadObj ![-1] ![1] Q y z = 2 * Q 0 0 + 6 * z := by
  simp only [quadObj_apply, Fin.sum_univ_one, dotProduct, Pi.add_apply]
  have hfilt : Finset.univ.filter (fun j : Fin 1 ↦ (0 : Fin 1) < j) = ∅ := by
    ext j; fin_cases j; simp
  simp [hfilt]

private lemma isBounded_symmBox :
    Bornology.IsBounded
      (Matrix.matrixPolyhedron
        (compileBoxMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (compileBoxRHS ![-1] ![1] 0)) :=
  isBounded_matrixPolyhedron_of_forall_mulVec_le_zero _ recession_eq_zero_compileBox_one

/-- **Non-vacuity witness for the constraint generation algorithm**: on the bounded 1-step, 1-DER
symmetric battery box $-1 \le p \le 1$ (`aggPowerLower = ![-1]`, `aggPowerUpper = ![1]`) with
$p^0 = p^g - p^\ell$, $c_b = 1 < c_s = 2$, and stopping tolerance $\epsilon = -1/4 < 0$:
- $w_A = ([-1], 0, [1])$, $w_B = ([1], [1], 0)$, and $w_C = (0, 0, 0)$ are genuine extreme points
  of $\mathcal{D}$;
- starting from $\mathcal{I}_0 = \{w_A, w_B\}$, the master SDP chooses the affine curve
  $(\mathbf{Q}_0, \mathbf{y}_0, z_0) = (0, [3/2], -1/2)$ with subproblem minimum $S_0 = -1/2 <
  \epsilon$ attained at $w_C = (0, 0, 0)$;
- after inserting $w_C$ into $\mathcal{I}_1$, the master SDP chooses the strictly concave quadratic
  curve $(\mathbf{Q}_1, \mathbf{y}_1, z_1) = ([-1/2], [3/2], 0)$ with subproblem slack $S_1 = 0 \ge
  \epsilon$ and strictly higher objective $g(\mathbf{Q}_0, \mathbf{y}_0, z_0) = -3 < -1 =
  g(\mathbf{Q}_1, \mathbf{y}_1, z_1)$. -/
theorem exists_cgExecution_symmBox_witness :
    let D : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : Fin 1 → ℝ := 0
    let W := compileBoxMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let u := compileBoxRHS ![-1] ![1] 0
    ∃ seq : Fin 2 → CGIterate (Fin 1) (Fin 1),
      aggPowerLower D b W u = ![-1] ∧
      aggPowerUpper D b W u = ![1] ∧
      IsCGExecution D b W u ![-1] ![1] 1 2 (-(1 / 4)) seq ∧
      (seq 1).Q ≠ 0 ∧
      0 ≤ (seq 1).slack ∧
      quadObj ![-1] ![1] (seq 0).Q (seq 0).y (seq 0).z <
        quadObj ![-1] ![1] (seq 1).Q (seq 1).y (seq 1).z := by
  intro D b W u
  let wA : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) := (![-1], 0, ![1])
  let wB : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) := (![1], ![1], 0)
  let wC : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) := (0, 0, 0)
  have hwA_mem : wA ∈ polyDisaggSet D b W u :=
    mem_polyDisaggSet_symmBox_iff.mpr (by refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num [wA])
  have hwB_mem : wB ∈ polyDisaggSet D b W u :=
    mem_polyDisaggSet_symmBox_iff.mpr (by refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num [wB])
  have hwC_mem : wC ∈ polyDisaggSet D b W u :=
    mem_polyDisaggSet_symmBox_iff.mpr (by refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num [wC])
  have hwA_ext : wA ∈ Set.extremePoints ℝ (polyDisaggSet D b W u) := by
    rw [mem_extremePoints]
    refine ⟨hwA_mem, ?_⟩
    rintro w₁ hw₁ w₂ hw₂ ⟨c₁, c₂, hc₁, hc₂, hsum, hcomb⟩
    obtain ⟨h1_eq, ⟨h1_lo, _⟩, h1_g, _⟩ := mem_polyDisaggSet_symmBox_iff.mp hw₁
    obtain ⟨h2_eq, ⟨h2_lo, _⟩, h2_g, _⟩ := mem_polyDisaggSet_symmBox_iff.mp hw₂
    have hg_eq : c₁ * w₁.2.1 0 + c₂ * w₂.2.1 0 = 0 := by
      have h := congrFun (congrArg (fun x ↦ x.2.1) hcomb) 0
      simpa [wA] using h
    have hl_eq : c₁ * w₁.2.2 0 + c₂ * w₂.2.2 0 = 1 := by
      have h := congrFun (congrArg (fun x ↦ x.2.2) hcomb) 0
      simpa [wA] using h
    have hg1 : w₁.2.1 0 = 0 := by nlinarith
    have hg2 : w₂.2.1 0 = 0 := by nlinarith
    have hl1_le : w₁.2.2 0 ≤ 1 := by linarith
    have hl2_le : w₂.2.2 0 ≤ 1 := by linarith
    have hl1 : w₁.2.2 0 = 1 := by nlinarith
    have hl2 : w₂.2.2 0 = 1 := by nlinarith
    have hp1 : w₁.1 0 = -1 := by linarith
    have hp2 : w₂.1 0 = -1 := by linarith
    constructor <;> ext i <;> fin_cases i <;> simp [wA, hp1, hp2, hg1, hg2, hl1, hl2]
  have hwB_ext : wB ∈ Set.extremePoints ℝ (polyDisaggSet D b W u) := by
    rw [mem_extremePoints]
    refine ⟨hwB_mem, ?_⟩
    rintro w₁ hw₁ w₂ hw₂ ⟨c₁, c₂, hc₁, hc₂, hsum, hcomb⟩
    obtain ⟨h1_eq, ⟨_, h1_hi⟩, _, h1_l⟩ := mem_polyDisaggSet_symmBox_iff.mp hw₁
    obtain ⟨h2_eq, ⟨_, h2_hi⟩, _, h2_l⟩ := mem_polyDisaggSet_symmBox_iff.mp hw₂
    have hg_eq : c₁ * w₁.2.1 0 + c₂ * w₂.2.1 0 = 1 := by
      have h := congrFun (congrArg (fun x ↦ x.2.1) hcomb) 0
      simpa [wB] using h
    have hl_eq : c₁ * w₁.2.2 0 + c₂ * w₂.2.2 0 = 0 := by
      have h := congrFun (congrArg (fun x ↦ x.2.2) hcomb) 0
      simpa [wB] using h
    have hl1 : w₁.2.2 0 = 0 := by nlinarith
    have hl2 : w₂.2.2 0 = 0 := by nlinarith
    have hg1_le : w₁.2.1 0 ≤ 1 := by linarith
    have hg2_le : w₂.2.1 0 ≤ 1 := by linarith
    have hg1 : w₁.2.1 0 = 1 := by nlinarith
    have hg2 : w₂.2.1 0 = 1 := by nlinarith
    have hp1 : w₁.1 0 = 1 := by linarith
    have hp2 : w₂.1 0 = 1 := by linarith
    constructor <;> ext i <;> fin_cases i <;> simp [wB, hp1, hp2, hg1, hg2, hl1, hl2]
  have hwC_ext : wC ∈ Set.extremePoints ℝ (polyDisaggSet D b W u) := by
    rw [mem_extremePoints]
    refine ⟨hwC_mem, ?_⟩
    rintro w₁ hw₁ w₂ hw₂ ⟨c₁, c₂, hc₁, hc₂, hsum, hcomb⟩
    obtain ⟨h1_eq, _, h1_g, h1_l⟩ := mem_polyDisaggSet_symmBox_iff.mp hw₁
    obtain ⟨h2_eq, _, h2_g, h2_l⟩ := mem_polyDisaggSet_symmBox_iff.mp hw₂
    have hg_eq : c₁ * w₁.2.1 0 + c₂ * w₂.2.1 0 = 0 := by
      have h := congrFun (congrArg (fun x ↦ x.2.1) hcomb) 0
      simpa [wC] using h
    have hl_eq : c₁ * w₁.2.2 0 + c₂ * w₂.2.2 0 = 0 := by
      have h := congrFun (congrArg (fun x ↦ x.2.2) hcomb) 0
      simpa [wC] using h
    have hg1 : w₁.2.1 0 = 0 := by nlinarith
    have hg2 : w₂.2.1 0 = 0 := by nlinarith
    have hl1 : w₁.2.2 0 = 0 := by nlinarith
    have hl2 : w₂.2.2 0 = 0 := by nlinarith
    have hp1 : w₁.1 0 = 0 := by linarith
    have hp2 : w₂.1 0 = 0 := by linarith
    constructor <;> ext i <;> fin_cases i <;> simp [wC, hp1, hp2, hg1, hg2, hl1, hl2]
  have hlow_eq : aggPowerLower D b W u = ![-1] := by
    ext t; obtain rfl := Subsingleton.elim t 0
    refine le_antisymm ?_ ?_
    · exact (aggPowerLower_le_and_le_aggPowerUpper isBounded_symmBox hwA_mem 0).1
    · rw [(aggPowerLower_eq_sInf_polyDisaggSet D b W u 0).1]
      refine le_csInf ⟨-1, wA, hwA_mem, rfl⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨hp0, ⟨hlo, _⟩, _, _⟩ := mem_polyDisaggSet_symmBox_iff.mp hw
      simp only [Matrix.cons_val_fin_one]; linarith
  have hhigh_eq : aggPowerUpper D b W u = ![1] := by
    ext t; obtain rfl := Subsingleton.elim t 0
    refine le_antisymm ?_ ?_
    · rw [(aggPowerUpper_eq_sSup_polyDisaggSet D b W u 0).1]
      refine csSup_le ⟨1, wB, hwB_mem, rfl⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨hp0, ⟨_, hhi⟩, _, _⟩ := mem_polyDisaggSet_symmBox_iff.mp hw
      simp only [Matrix.cons_val_fin_one]; linarith
    · exact (aggPowerLower_le_and_le_aggPowerUpper isBounded_symmBox hwB_mem 0).2
  let s₀ : CGIterate (Fin 1) (Fin 1) :=
    { scenarios := {wA, wB}
      Q := 0
      y := ![3 / 2]
      z := -(1 / 2)
      subproblemSol := wC
      slack := -(1 / 2) }
  let s₁ : CGIterate (Fin 1) (Fin 1) :=
    { scenarios := insert wC {wA, wB}
      Q := -(1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
      y := ![3 / 2]
      z := 0
      subproblemSol := wC
      slack := 0 }
  have hs₀_opt : IsOptimalCGIterate D b W u ![-1] ![1] 1 2 s₀ := by
    refine ⟨?_, ⟨?_, ?_⟩, ⟨hwC_mem, ?_, ?_⟩⟩
    · intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hw'
      · exact hwA_ext
      · rw [Set.mem_singleton_iff.mp hw']; exact hwB_ext
    · rw [isMasterSDPFeasible_iff_forall_innerQuadSlack]
      have hQ0 : (-s₀.Q).PosSemidef := by
        simp only [s₀, neg_zero]
        exact Matrix.PosSemidef.zero
      refine ⟨hQ0, fun w hw ↦ ?_⟩
      rcases Set.mem_insert_iff.mp hw with rfl | hw'
      · norm_num [s₀, wA, innerQuadSlack_apply, dotProduct, onesVec_apply, Matrix.zero_mulVec]
      · rw [Set.mem_singleton_iff.mp hw']
        norm_num [s₀, wB, innerQuadSlack_apply, dotProduct, onesVec_apply, Matrix.zero_mulVec]
    · intro Q y z hfeas
      rw [isMasterSDPFeasible_iff_forall_innerQuadSlack] at hfeas
      have hQ0 : Q 0 0 ≤ 0 := by
        have hdiag := hfeas.1.diag_nonneg (i := (0 : Fin 1))
        simp only [Matrix.neg_apply] at hdiag; linarith
      have hA := hfeas.2 wA (Set.mem_insert _ _)
      have hB := hfeas.2 wB (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      simp only [innerQuadSlack_apply, wA, wB, dotProduct, mulVec, Fin.sum_univ_one,
        onesVec_apply, Matrix.cons_val_zero, Pi.zero_apply] at hA hB
      rw [quadObj_symmBox_eq, quadObj_symmBox_eq]
      simp only [s₀, Matrix.zero_apply]; linarith
    · norm_num [s₀, wC, innerQuadSlack_apply, dotProduct, onesVec_apply, Matrix.zero_mulVec]
    · intro w hw
      obtain ⟨hp0, _, hpg, hpl⟩ := mem_polyDisaggSet_symmBox_iff.mp hw
      simp only [s₀, innerQuadSlack_apply, dotProduct, Fin.sum_univ_one, onesVec_apply,
        Matrix.zero_mulVec, Pi.zero_apply, Matrix.cons_val_fin_one]
      linarith
  have hs₁_opt : IsOptimalCGIterate D b W u ![-1] ![1] 1 2 s₁ := by
    refine ⟨?_, ⟨?_, ?_⟩, ⟨hwC_mem, ?_, ?_⟩⟩
    · intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hw'
      · exact hwC_ext
      · rcases Set.mem_insert_iff.mp hw' with rfl | hw''
        · exact hwA_ext
        · rw [Set.mem_singleton_iff.mp hw'']; exact hwB_ext
    · rw [isMasterSDPFeasible_iff_forall_innerQuadSlack]
      have hQ1 : (-s₁.Q).PosSemidef := by
        have heq : -s₁.Q = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
          ext i j; simp [s₁]
        rw [heq]
        exact Matrix.PosDef.one.posSemidef.smul (by norm_num)
      refine ⟨hQ1, fun w hw ↦ ?_⟩
      rcases Set.mem_insert_iff.mp hw with rfl | hw'
      · norm_num [s₁, wC, innerQuadSlack_apply, dotProduct, onesVec_apply, Matrix.mulVec_zero]
      · rcases Set.mem_insert_iff.mp hw' with rfl | hw''
        · simp only [s₁, wA, innerQuadSlack_apply, dotProduct, onesVec_apply,
            Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
            Matrix.cons_val_fin_one]
          norm_num
        · rw [Set.mem_singleton_iff.mp hw'']
          simp only [s₁, wB, innerQuadSlack_apply, dotProduct, onesVec_apply,
            Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
            Matrix.cons_val_fin_one]
          norm_num
    · intro Q y z hfeas
      rw [isMasterSDPFeasible_iff_forall_innerQuadSlack] at hfeas
      have hQ0 : Q 0 0 ≤ 0 := by
        have hdiag := hfeas.1.diag_nonneg (i := (0 : Fin 1))
        simp only [Matrix.neg_apply] at hdiag; linarith
      have hC := hfeas.2 wC (Set.mem_insert _ _)
      have hA := hfeas.2 wA (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      have hB := hfeas.2 wB
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      simp only [innerQuadSlack_apply, wC, wA, wB, dotProduct, mulVec, Fin.sum_univ_one,
        onesVec_apply, Matrix.cons_val_zero, Pi.zero_apply] at hC hA hB
      rw [quadObj_symmBox_eq, quadObj_symmBox_eq]
      simp only [s₁, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
      linarith
    · norm_num [s₁, wC, innerQuadSlack_apply, dotProduct, onesVec_apply, Matrix.mulVec_zero]
    · intro w hw
      obtain ⟨hp0, ⟨hlo, hhi⟩, hpg, hpl⟩ := mem_polyDisaggSet_symmBox_iff.mp hw
      simp only [s₁, innerQuadSlack_apply, dotProduct, Fin.sum_univ_one, onesVec_apply,
        Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_fin_one]
      by_cases h0 : 0 ≤ w.1 0 <;> nlinarith
  refine ⟨![s₀, s₁], hlow_eq, hhigh_eq, ⟨hs₀_opt, fun k ↦ ?_⟩, ?_, ?_, ?_⟩
  · fin_cases k
    exact ⟨hs₀_opt, by norm_num [s₀], rfl, hs₁_opt⟩
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    norm_num [s₁] at h00
  · norm_num [s₁]
  · rw [quadObj_symmBox_eq, quadObj_symmBox_eq]
    norm_num [s₀, s₁]

end Papers.arxiv_2207_12685
