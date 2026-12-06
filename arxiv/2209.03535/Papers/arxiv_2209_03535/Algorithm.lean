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

public import Papers.arxiv_2209_03535.Defs
public import Papers.arxiv_2209_03535.Theorem2

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Local Lipschitz Estimation, Stopping Criteria, and Algorithm 1 (`arXiv:2209.03535v3`)

Formalization of the Section 3.2.4 local Lipschitz constant estimation methods (sampling-based and
optimization-based upper bound) and Section 3.3 stopping criteria and Algorithm 1 outer-iteration /
fixed-point bridges for Taewan Kim, Purnanand Elango, and Behcet Acikmese, *Joint Synthesis of
Trajectory and Controlled Invariant Funnel for Discrete-time Systems with Locally Lipschitz
Nonlinearities* (`arXiv:2209.03535v3`).

## Main declarations

- `Papers.arxiv_2209_03535.sampledLipschitzEst`,
  `Papers.arxiv_2209_03535.sampledLipschitzEst_le_of_lipschitz`,
  `Papers.arxiv_2209_03535.sampledLipschitzEst_of_stateDistSamples_le`: direct sample-based
  local Lipschitz estimate (Eqs. (21), (23)).
- `Papers.arxiv_2209_03535.IsIndirectLipschitzMatrix`,
  `Papers.arxiv_2209_03535.indirectLipschitzRankOne`,
  `Papers.arxiv_2209_03535.indirectLipschitzRankOne_apply`,
  `Papers.arxiv_2209_03535.indirectLipschitzRankOne_isIndirectLipschitzMatrix`,
  `Papers.arxiv_2209_03535.opNorm_indirectLipschitzRankOne`,
  `Papers.arxiv_2209_03535.div_le_opNorm_of_isIndirectLipschitzMatrix`,
  `Papers.arxiv_2209_03535.indirect_lipschitz_residual_bound`,
  `Papers.arxiv_2209_03535.indirectLipschitz_residual_eq_of_isConvertedModel`: indirect
  Lipschitz matrix feasibility, exact Lure residual identity, and minimal operator-norm rank-1
  realization (`wileyNJD-AMA.tex` lines 589–595).
- `Papers.arxiv_2209_03535.vecMatrix`,
  `Papers.arxiv_2209_03535.kronResidualMatrix`,
  `Papers.arxiv_2209_03535.kronResidualMatrix_mul_vecMatrix`,
  `Papers.arxiv_2209_03535.norm_vecMatrix_eq_frobenius`,
  `Papers.arxiv_2209_03535.opNorm_le_frobenius`: vectorized least-squares reformulation and
  Frobenius upper bound for optimization-based local Lipschitz estimation (Section 3.2.4,
  Eqs. (25b), (27), and lines 614–648).
- `Papers.arxiv_2209_03535.virtualControlStopMetric`,
  `Papers.arxiv_2209_03535.dynamicsStopMetric`,
  `Papers.arxiv_2209_03535.trajectoryStopMetric`,
  `Papers.arxiv_2209_03535.funnelStopMetric` (and their `_nonneg`, `_eq_zero_iff` lemmas):
  convergence metrics $\Delta_{vc}$, $\Delta_{dyn}$, $\Delta_T$, $\Delta_F$ (Section 3.3,
  Eq. (29)).
- `Papers.arxiv_2209_03535.IsAlgorithm1Step`,
  `Papers.arxiv_2209_03535.IsAlgorithm1Converged`,
  `Papers.arxiv_2209_03535.algorithm1_step_invariance_and_bounds`,
  `Papers.arxiv_2209_03535.algorithm1_zero_residual_fixedPoint_isMainSynthesisFeasible`:
  Algorithm 1 outer-iteration predicate, 4-metric stopping criterion, invariance and polytope /
  diameter / boundary bounds, and zero-residual fixed-point certification of
  `IsMainSynthesisFeasible`.

## Source correspondence

- `wileyNJD-AMA.tex` (`arXiv:2209.03535v3`): Section 3.2.4, Eqs. (21)–(27) (lines 581–649),
  and Section 3.3, Eq. (29) and Algorithm 1 (lines 652–693).
-/

public section

noncomputable section

namespace Papers.arxiv_2209_03535

open scoped Matrix MatrixOrder InnerProductSpace Pointwise

/-! ### Section 3.2.4 and Section 3.3: Local Lipschitz Estimation & Stopping Criteria -/

section AlgorithmProperties

variable {nx nu nw np nq : ℕ}

/-- Direct sample-based local Lipschitz estimate (`eq:direct_evaluation_gamma` and
`eq:gamma_update`): maximum ratio $\lVert \phi(q_s) - \phi(\bar{q}) \rVert_2 /
\lVert q_s - \bar{q} \rVert_2$ over a nonempty finite set of samples `s : Fin (Ns + 1)`. -/
def sampledLipschitzEst {Ns : ℕ}
    (φ : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin np))
    (qBar : EuclideanSpace ℝ (Fin nq))
    (samples : Fin (Ns + 1) → EuclideanSpace ℝ (Fin nq)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun s ↦ ‖φ (samples s) - φ qBar‖ / ‖samples s - qBar‖)

/-- Definitional expansion of `Papers.arxiv_2209_03535.sampledLipschitzEst`. -/
lemma sampledLipschitzEst_def {Ns : ℕ}
    (φ : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin np))
    (qBar : EuclideanSpace ℝ (Fin nq))
    (samples : Fin (Ns + 1) → EuclideanSpace ℝ (Fin nq)) :
    sampledLipschitzEst φ qBar samples =
      Finset.univ.sup' Finset.univ_nonempty
        (fun s ↦ ‖φ (samples s) - φ qBar‖ / ‖samples s - qBar‖) := by rfl

/-- Any true local Lipschitz constant `γ ≥ 0` on a set `S` containing all samples upper-bounds
the sample-based estimate `sampledLipschitzEst φ qBar samples`. -/
theorem sampledLipschitzEst_le_of_lipschitz {Ns : ℕ}
    {φ : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin np)}
    {qBar : EuclideanSpace ℝ (Fin nq)}
    {samples : Fin (Ns + 1) → EuclideanSpace ℝ (Fin nq)}
    {S : Set (EuclideanSpace ℝ (Fin nq))} {γ : ℝ} (hγ : 0 ≤ γ)
    (hsamp : ∀ s : Fin (Ns + 1), samples s ∈ S)
    (hlip : ∀ q ∈ S, ‖φ q - φ qBar‖ ≤ γ * ‖q - qBar‖) :
    sampledLipschitzEst φ qBar samples ≤ γ := by
  rw [sampledLipschitzEst_def, Finset.sup'_le_iff]
  intro s _
  by_cases h0 : ‖samples s - qBar‖ = 0
  · rw [h0, div_zero]
    exact hγ
  · have hpos : 0 < ‖samples s - qBar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    rw [div_le_iff₀ hpos]
    exact hlip (samples s) (hsamp s)

/-- Feasibility constraint `E (Δ δq) = r` for the indirect Lipschitz constant estimation problem
(Section 3.2.4, Eq. (22), `wileyNJD-AMA.tex` lines 589–595), where `r` is the dynamical
residual $r = \eta_{k+1}^s - A_k^{\mathrm{cl}}\eta_k^s - F_k w_k^s + \bar{x}_{k+1}
- f(\bar{x}_k, \bar{u}_k, 0)$ and $\delta q = C_k^{\mathrm{cl}}\eta_k^s + G_k w_k^s$. -/
def IsIndirectLipschitzMatrix (E : Matrix (Fin nx) (Fin np) ℝ)
    (r : EuclideanSpace ℝ (Fin nx)) (δq : EuclideanSpace ℝ (Fin nq))
    (Δ : Matrix (Fin np) (Fin nq) ℝ) : Prop :=
  E.toEuclideanLin (Δ.toEuclideanLin δq) = r

/-- Definitional expansion of `Papers.arxiv_2209_03535.IsIndirectLipschitzMatrix`. -/
lemma isIndirectLipschitzMatrix_def (E : Matrix (Fin nx) (Fin np) ℝ)
    (r : EuclideanSpace ℝ (Fin nx)) (δq : EuclideanSpace ℝ (Fin nq))
    (Δ : Matrix (Fin np) (Fin nq) ℝ) :
    IsIndirectLipschitzMatrix E r δq Δ ↔
      E.toEuclideanLin (Δ.toEuclideanLin δq) = r := by exact Iff.rfl

/-- Canonical rank-1 outer-product matrix $\Delta_* = (\delta p \, \delta q^\top) / \lVert \delta q
\rVert_2^2$ attaining the minimal operator norm in Eq. (22). -/
def indirectLipschitzRankOne (δp : EuclideanSpace ℝ (Fin np))
    (δq : EuclideanSpace ℝ (Fin nq)) : Matrix (Fin np) (Fin nq) ℝ :=
  (‖δq‖ ^ 2)⁻¹ • Matrix.vecMulVec δp.ofLp δq.ofLp

/-- Definitional expansion of `Papers.arxiv_2209_03535.indirectLipschitzRankOne`. -/
lemma indirectLipschitzRankOne_def (δp : EuclideanSpace ℝ (Fin np))
    (δq : EuclideanSpace ℝ (Fin nq)) :
    indirectLipschitzRankOne δp δq =
      (‖δq‖ ^ 2)⁻¹ • Matrix.vecMulVec δp.ofLp δq.ofLp := by rfl

private lemma indirectLipschitzRankOne_clm (δp : EuclideanSpace ℝ (Fin np))
    (δq : EuclideanSpace ℝ (Fin nq)) :
    (indirectLipschitzRankOne δp δq).toEuclideanLin.toContinuousLinearMap =
      (‖δq‖ ^ 2)⁻¹ • InnerProductSpace.rankOne ℝ δp δq := by
  have hrank :
      Matrix.toEuclideanLin (Matrix.vecMulVec δp.ofLp δq.ofLp) =
        (InnerProductSpace.rankOne ℝ δp δq).toLinearMap := by
    have hs := InnerProductSpace.symm_toEuclideanLin_rankOne (𝕜 := ℝ) δp δq
    have hs' :
        Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm
          (InnerProductSpace.rankOne ℝ δp δq : _ →ₗ[ℝ] _)) =
          Matrix.toEuclideanLin (Matrix.vecMulVec δp.ofLp δq.ofLp) :=
      congrArg (⇑Matrix.toEuclideanLin) hs
    simpa [LinearEquiv.apply_symm_apply, star_trivial] using hs'.symm
  ext v
  simp only [indirectLipschitzRankOne_def, map_smul, LinearMap.coe_toContinuousLinearMap',
    hrank, FunLike.coe_smul, ContinuousLinearMap.coe_coe, Pi.smul_apply]

/-- When `δq ≠ 0`, `indirectLipschitzRankOne δp δq` maps `δq` to `δp`, so it is feasible for
`IsIndirectLipschitzMatrix E (E.toEuclideanLin δp) δq`. -/
theorem indirectLipschitzRankOne_apply (δp : EuclideanSpace ℝ (Fin np))
    {δq : EuclideanSpace ℝ (Fin nq)} (hδq : δq ≠ 0) :
    (indirectLipschitzRankOne δp δq).toEuclideanLin δq = δp := by
  have hclm := congrArg (fun T ↦ T δq) (indirectLipschitzRankOne_clm δp δq)
  simp only [LinearMap.coe_toContinuousLinearMap', FunLike.coe_smul, Pi.smul_apply,
    InnerProductSpace.rankOne_apply, real_inner_self_eq_norm_sq, smul_smul] at hclm
  have hnz : ‖δq‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hδq)
  rw [hclm, inv_mul_cancel₀ hnz, one_smul]

/-- Operator norm of `indirectLipschitzRankOne δp δq` equals `‖δp‖ / ‖δq‖` when `δq ≠ 0`
(and `0` when `δq = 0`). -/
theorem opNorm_indirectLipschitzRankOne (δp : EuclideanSpace ℝ (Fin np))
    (δq : EuclideanSpace ℝ (Fin nq)) :
    ‖(indirectLipschitzRankOne δp δq).toEuclideanLin.toContinuousLinearMap‖ =
      if δq = 0 then 0 else ‖δp‖ / ‖δq‖ := by
  rw [indirectLipschitzRankOne_clm, norm_smul, InnerProductSpace.norm_rankOne,
    Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  by_cases h0 : δq = 0
  · subst h0; simp
  · have hq0 : ‖δq‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    simp only [h0, ↓reduceIte]
    field_simp [hq0]

/-- When `δq ≠ 0` and `E.toEuclideanLin` is injective, every feasible matrix `Δ` for
`IsIndirectLipschitzMatrix E (E.toEuclideanLin δp) δq Δ` has operator norm at least `‖δp‖ / ‖δq‖`,
so `indirectLipschitzRankOne δp δq` attains the exact minimum of Eq. (22). -/
theorem div_le_opNorm_of_isIndirectLipschitzMatrix
    {E : Matrix (Fin nx) (Fin np) ℝ} (hE : Function.Injective E.toEuclideanLin)
    {δp : EuclideanSpace ℝ (Fin np)} {δq : EuclideanSpace ℝ (Fin nq)} (hδq : δq ≠ 0)
    {Δ : Matrix (Fin np) (Fin nq) ℝ}
    (hfeas : IsIndirectLipschitzMatrix E (E.toEuclideanLin δp) δq Δ) :
    ‖δp‖ / ‖δq‖ ≤ ‖Δ.toEuclideanLin.toContinuousLinearMap‖ := by
  rw [isIndirectLipschitzMatrix_def] at hfeas
  have hEq : Δ.toEuclideanLin δq = δp := hE hfeas
  have hle : ‖δp‖ ≤ ‖Δ.toEuclideanLin.toContinuousLinearMap‖ * ‖δq‖ := by
    rw [← hEq]
    exact Δ.toEuclideanLin.toContinuousLinearMap.le_opNorm δq
  exact (div_le_iff₀ (norm_pos_iff.mpr hδq)).mpr hle

/-- Indirect Lipschitz estimation residual bound (`eq:indirect_evaluation_gamma`):
if $\delta p = \Delta \, \delta q$ for a matrix $\Delta \in \mathbb{R}^{n_p \times n_q}$, then
$\lVert \delta p \rVert_2 \le \lVert \Delta \rVert_{\mathrm{op}} \lVert \delta q \rVert_2$, and
whenever `IsIndirectLipschitzMatrix E (E.toEuclideanLin δp) δq Δ` holds with injective `E`,
$\lVert \delta p \rVert_2 \le \lVert \Delta \rVert_{\mathrm{op}} \lVert \delta q \rVert_2$. -/
theorem indirect_lipschitz_residual_bound {E : Matrix (Fin nx) (Fin np) ℝ}
    (hE : Function.Injective E.toEuclideanLin)
    {δp : EuclideanSpace ℝ (Fin np)} {δq : EuclideanSpace ℝ (Fin nq)}
    {Δ : Matrix (Fin np) (Fin nq) ℝ}
    (hfeas : IsIndirectLipschitzMatrix E (E.toEuclideanLin δp) δq Δ) :
    ‖δp‖ ≤ ‖Δ.toEuclideanLin.toContinuousLinearMap‖ * ‖δq‖ := by
  rw [isIndirectLipschitzMatrix_def] at hfeas
  rw [← hE hfeas]
  exact Δ.toEuclideanLin.toContinuousLinearMap.le_opNorm δq

/-- Virtual-control convergence metric $\Delta_{vc}$ of Section 3.3 (`wileyNJD-AMA.tex` line 658):
$$\Delta_{vc} = \sum_{k=0}^{N-1} \lVert v_k \rVert_1.$$ -/
def virtualControlStopMetric (N : ℕ) (v : Fin N → EuclideanSpace ℝ (Fin nx)) : ℝ :=
  ∑ k : Fin N, ∑ i : Fin nx, |(v k).ofLp i|

/-- Definitional expansion of `Papers.arxiv_2209_03535.virtualControlStopMetric`. -/
lemma virtualControlStopMetric_def (N : ℕ) (v : Fin N → EuclideanSpace ℝ (Fin nx)) :
    virtualControlStopMetric N v = ∑ k : Fin N, ∑ i : Fin nx, |(v k).ofLp i| := by rfl

/-- Nonnegativity of `Papers.arxiv_2209_03535.virtualControlStopMetric`. -/
theorem virtualControlStopMetric_nonneg (N : ℕ) (v : Fin N → EuclideanSpace ℝ (Fin nx)) :
    0 ≤ virtualControlStopMetric N v := by
  rw [virtualControlStopMetric_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Vanishing of `virtualControlStopMetric` characterizes zero virtual control `v = 0`. -/
theorem virtualControlStopMetric_eq_zero_iff (N : ℕ) (v : Fin N → EuclideanSpace ℝ (Fin nx)) :
    virtualControlStopMetric N v = 0 ↔ v = 0 := by
  constructor
  · intro h0
    rw [virtualControlStopMetric_def,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at h0
    ext k i
    have hk := h0 k (Finset.mem_univ k)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)] at hk
    exact abs_eq_zero.mp (hk i (Finset.mem_univ i))
  · rintro rfl
    simp [virtualControlStopMetric_def]

/-- Dynamical feasibility convergence metric $\Delta_{dyn}$ of Section 3.3
(`wileyNJD-AMA.tex` line 659):
$$\Delta_{dyn} =
  \sum_{k=0}^{N-1} \lVert f(t_k, \bar{x}_k, \bar{u}_k, 0) - \bar{x}_{k+1} \rVert_2.$$ -/
def dynamicsStopMetric (N : ℕ)
    (f : Fin N → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx))
    (xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (uBar : Fin N → EuclideanSpace ℝ (Fin nu)) : ℝ :=
  ∑ k : Fin N, ‖f k (xBar k.castSucc) (uBar k) 0 - xBar k.succ‖

/-- Definitional expansion of `Papers.arxiv_2209_03535.dynamicsStopMetric`. -/
lemma dynamicsStopMetric_def (N : ℕ)
    (f : Fin N → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx))
    (xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (uBar : Fin N → EuclideanSpace ℝ (Fin nu)) :
    dynamicsStopMetric N f xBar uBar =
      ∑ k : Fin N, ‖f k (xBar k.castSucc) (uBar k) 0 - xBar k.succ‖ := by rfl

/-- Nonnegativity of `Papers.arxiv_2209_03535.dynamicsStopMetric`. -/
theorem dynamicsStopMetric_nonneg (N : ℕ)
    (f : Fin N → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx))
    (xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (uBar : Fin N → EuclideanSpace ℝ (Fin nu)) :
    0 ≤ dynamicsStopMetric N f xBar uBar := by
  rw [dynamicsStopMetric_def]
  exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Vanishing of `dynamicsStopMetric` characterizes nominal trajectory feasibility
`IsNominalTrajectory N f xBar uBar`. -/
theorem dynamicsStopMetric_eq_zero_iff (N : ℕ)
    (f : Fin N → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx))
    (xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (uBar : Fin N → EuclideanSpace ℝ (Fin nu)) :
    dynamicsStopMetric N f xBar uBar = 0 ↔ IsNominalTrajectory N f xBar uBar := by
  constructor
  · intro h0
    rw [dynamicsStopMetric_def,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ norm_nonneg _)] at h0
    rw [isNominalTrajectory_def]
    intro k
    exact (sub_eq_zero.mp (norm_eq_zero.mp (h0 k (Finset.mem_univ k)))).symm
  · intro hnom
    rw [isNominalTrajectory_def] at hnom
    simp [dynamicsStopMetric_def, hnom]

/-- Trajectory convergence metric $\Delta_T$ of Section 3.3 (`wileyNJD-AMA.tex` line 660):
$$\Delta_T = \lVert x_N - \hat{x}_N \rVert_2^2 + \sum_{k=0}^{N-1}
  \left(\lVert x_k - \hat{x}_k \rVert_2^2 + \lVert u_k - \hat{u}_k \rVert_2^2\right).$$ -/
def trajectoryStopMetric (N : ℕ)
    (x xHat : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (u uHat : Fin N → EuclideanSpace ℝ (Fin nu)) : ℝ :=
  ‖x (Fin.last N) - xHat (Fin.last N)‖ ^ 2 +
    ∑ k : Fin N, (‖x k.castSucc - xHat k.castSucc‖ ^ 2 + ‖u k - uHat k‖ ^ 2)

/-- Definitional expansion of `Papers.arxiv_2209_03535.trajectoryStopMetric`. -/
lemma trajectoryStopMetric_def (N : ℕ)
    (x xHat : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (u uHat : Fin N → EuclideanSpace ℝ (Fin nu)) :
    trajectoryStopMetric N x xHat u uHat =
      ‖x (Fin.last N) - xHat (Fin.last N)‖ ^ 2 +
        ∑ k : Fin N, (‖x k.castSucc - xHat k.castSucc‖ ^ 2 + ‖u k - uHat k‖ ^ 2) := by rfl

/-- Funnel convergence metric $\Delta_F$ of Section 3.3 (`wileyNJD-AMA.tex` line 661):
$$\Delta_F = \lVert Q_N - \hat{Q}_N \rVert_F^2 + \sum_{k=0}^{N-1}
  \left(\lVert Q_k - \hat{Q}_k \rVert_F^2 + \lVert Y_k - \hat{Y}_k \rVert_F^2\right).$$ -/
def funnelStopMetric (N : ℕ)
    (Q QHat : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (Y YHat : Fin N → Matrix (Fin nu) (Fin nx) ℝ) : ℝ :=
  (∑ i, ∑ j, (Q (Fin.last N) i j - QHat (Fin.last N) i j) ^ 2) +
    ∑ k : Fin N,
      ((∑ i, ∑ j, (Q k.castSucc i j - QHat k.castSucc i j) ^ 2) +
        (∑ i, ∑ j, (Y k i j - YHat k i j) ^ 2))

/-- Definitional expansion of `Papers.arxiv_2209_03535.funnelStopMetric`. -/
lemma funnelStopMetric_def (N : ℕ)
    (Q QHat : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (Y YHat : Fin N → Matrix (Fin nu) (Fin nx) ℝ) :
    funnelStopMetric N Q QHat Y YHat =
      (∑ i, ∑ j, (Q (Fin.last N) i j - QHat (Fin.last N) i j) ^ 2) +
        ∑ k : Fin N,
          ((∑ i, ∑ j, (Q k.castSucc i j - QHat k.castSucc i j) ^ 2) +
            (∑ i, ∑ j, (Y k i j - YHat k i j) ^ 2)) := by rfl

/-- Nonnegativity of `Papers.arxiv_2209_03535.trajectoryStopMetric`. -/
theorem trajectoryStopMetric_nonneg (N : ℕ)
    (x xHat : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (u uHat : Fin N → EuclideanSpace ℝ (Fin nu)) :
    0 ≤ trajectoryStopMetric N x xHat u uHat := by
  rw [trajectoryStopMetric_def]
  exact add_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Vanishing of `trajectoryStopMetric` characterizes exact trajectory fixed points. -/
theorem trajectoryStopMetric_eq_zero_iff (N : ℕ)
    (x xHat : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (u uHat : Fin N → EuclideanSpace ℝ (Fin nu)) :
    trajectoryStopMetric N x xHat u uHat = 0 ↔ x = xHat ∧ u = uHat := by
  constructor
  · intro h0
    have hlast_nn : 0 ≤ ‖x (Fin.last N) - xHat (Fin.last N)‖ ^ 2 := sq_nonneg _
    have hsum_nn :
        0 ≤ ∑ k : Fin N, (‖x k.castSucc - xHat k.castSucc‖ ^ 2 + ‖u k - uHat k‖ ^ 2) :=
      Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hlast0 : ‖x (Fin.last N) - xHat (Fin.last N)‖ ^ 2 = 0 := by
      rw [trajectoryStopMetric_def] at h0; linarith
    have hsum0 :
        ∑ k : Fin N, (‖x k.castSucc - xHat k.castSucc‖ ^ 2 + ‖u k - uHat k‖ ^ 2) = 0 := by
      rw [trajectoryStopMetric_def] at h0; linarith
    have hterm_nn :
        ∀ k : Fin N, 0 ≤ ‖x k.castSucc - xHat k.castSucc‖ ^ 2 + ‖u k - uHat k‖ ^ 2 :=
      fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm_nn k] at hsum0
    refine ⟨funext fun k ↦ ?_, funext fun k ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hlast0))
      · have hj := hsum0 j (Finset.mem_univ j)
        have hx0 : ‖x j.castSucc - xHat j.castSucc‖ ^ 2 = 0 := by
          linarith [sq_nonneg ‖x j.castSucc - xHat j.castSucc‖, sq_nonneg ‖u j - uHat j‖]
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx0))
    · have hk := hsum0 k (Finset.mem_univ k)
      have hu0 : ‖u k - uHat k‖ ^ 2 = 0 := by
        linarith [sq_nonneg ‖x k.castSucc - xHat k.castSucc‖, sq_nonneg ‖u k - uHat k‖]
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hu0))
  · rintro ⟨rfl, rfl⟩
    simp [trajectoryStopMetric_def]

/-- Nonnegativity of `Papers.arxiv_2209_03535.funnelStopMetric`. -/
theorem funnelStopMetric_nonneg (N : ℕ)
    (Q QHat : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (Y YHat : Fin N → Matrix (Fin nu) (Fin nx) ℝ) :
    0 ≤ funnelStopMetric N Q QHat Y YHat := by
  rw [funnelStopMetric_def]
  refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
  refine Finset.sum_nonneg fun _ _ ↦ add_nonneg ?_ ?_
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma matrix_eq_of_sum_sq_eq_zero {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ}
    (h : ∑ i : Fin m, ∑ j : Fin n, (A i j - B i j) ^ 2 = 0) : A = B := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h
  ext i j
  have hi := h i (Finset.mem_univ i)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hi
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hi j (Finset.mem_univ j)))

/-- Vanishing of `funnelStopMetric` characterizes exact funnel fixed points. -/
theorem funnelStopMetric_eq_zero_iff (N : ℕ)
    (Q QHat : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (Y YHat : Fin N → Matrix (Fin nu) (Fin nx) ℝ) :
    funnelStopMetric N Q QHat Y YHat = 0 ↔ Q = QHat ∧ Y = YHat := by
  constructor
  · intro h0
    have hlast_nn :
        0 ≤ ∑ i : Fin nx, ∑ j : Fin nx, (Q (Fin.last N) i j - QHat (Fin.last N) i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsum_nn :
        0 ≤ ∑ k : Fin N,
          ((∑ i : Fin nx, ∑ j : Fin nx, (Q k.castSucc i j - QHat k.castSucc i j) ^ 2) +
            (∑ i : Fin nu, ∑ j : Fin nx, (Y k i j - YHat k i j) ^ 2)) :=
      Finset.sum_nonneg fun _ _ ↦ add_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hlast0 :
        ∑ i : Fin nx, ∑ j : Fin nx, (Q (Fin.last N) i j - QHat (Fin.last N) i j) ^ 2 = 0 := by
      rw [funnelStopMetric_def] at h0; linarith
    have hsum0 :
        ∑ k : Fin N,
          ((∑ i : Fin nx, ∑ j : Fin nx, (Q k.castSucc i j - QHat k.castSucc i j) ^ 2) +
            (∑ i : Fin nu, ∑ j : Fin nx, (Y k i j - YHat k i j) ^ 2)) = 0 := by
      rw [funnelStopMetric_def] at h0; linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ add_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))] at hsum0
    refine ⟨funext fun k ↦ ?_, funext fun k ↦ ?_⟩
    · refine Fin.lastCases (matrix_eq_of_sum_sq_eq_zero hlast0) (fun j ↦ ?_) k
      have hj := hsum0 j (Finset.mem_univ j)
      have hq_nn :
          0 ≤ ∑ i : Fin nx, ∑ l : Fin nx, (Q j.castSucc i l - QHat j.castSucc i l) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hy_nn : 0 ≤ ∑ i : Fin nu, ∑ l : Fin nx, (Y j i l - YHat j i l) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hq0 :
          ∑ i : Fin nx, ∑ l : Fin nx, (Q j.castSucc i l - QHat j.castSucc i l) ^ 2 = 0 := by
        linarith
      exact matrix_eq_of_sum_sq_eq_zero hq0
    · have hk := hsum0 k (Finset.mem_univ k)
      have hq_nn :
          0 ≤ ∑ i : Fin nx, ∑ l : Fin nx, (Q k.castSucc i l - QHat k.castSucc i l) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hy_nn : 0 ≤ ∑ i : Fin nu, ∑ l : Fin nx, (Y k i l - YHat k i l) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hy0 : ∑ i : Fin nu, ∑ l : Fin nx, (Y k i l - YHat k i l) ^ 2 = 0 := by linarith
      exact matrix_eq_of_sum_sq_eq_zero hy0
  · rintro ⟨rfl, rfl⟩
    simp [funnelStopMetric_def]

/-- Sample-based local Lipschitz upper bound for state-disturbance samples: if every state sample
lies in `stateEllipsoid Q` and every disturbance sample has norm at most `1`, then the perturbed
arguments `qBar + Ccl η_s + G w_s` lie in `compactUncertaintySet qBar Ccl G Q`, so any local
Lipschitz constant `γ ≥ 0` on that set upper-bounds `sampledLipschitzEst`. -/
theorem sampledLipschitzEst_of_stateDistSamples_le {Ns : ℕ}
    {φ : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin np)} {qBar : EuclideanSpace ℝ (Fin nq)}
    {Ccl : Matrix (Fin nq) (Fin nx) ℝ} {G : Matrix (Fin nq) (Fin nw) ℝ}
    {Q : Matrix (Fin nx) (Fin nx) ℝ} {η_s : Fin (Ns + 1) → EuclideanSpace ℝ (Fin nx)}
    {w_s : Fin (Ns + 1) → EuclideanSpace ℝ (Fin nw)} {γ : ℝ} (hγ : 0 ≤ γ)
    (hη : ∀ s : Fin (Ns + 1), η_s s ∈ stateEllipsoid Q)
    (hw : ∀ s : Fin (Ns + 1), ‖w_s s‖ ≤ 1)
    (hlip : ∀ q ∈ compactUncertaintySet qBar Ccl G Q, ‖φ q - φ qBar‖ ≤ γ * ‖q - qBar‖) :
    sampledLipschitzEst φ qBar
      (fun s ↦ qBar + Ccl.toEuclideanLin (η_s s) + G.toEuclideanLin (w_s s)) ≤ γ := by
  refine sampledLipschitzEst_le_of_lipschitz hγ (fun s ↦ ?_) hlip
  rw [add_assoc]
  exact add_mem_compactUncertaintySet qBar (hη s) (hw s)

/-- Exact residual identity for indirect local Lipschitz estimation: under `IsConvertedModel`,
for any candidate trajectory `(xBar, uBar)` (without assuming `IsNominalTrajectory`) and any
perturbation `(η_s, w_s)`, the dynamical residual equals
`(E k).toEuclideanLin (φ k (qBar + δq) - φ k qBar)`. -/
theorem indirectLipschitz_residual_eq_of_isConvertedModel {N : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx)}
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {B : Fin N → Matrix (Fin nx) (Fin nu) ℝ}
    {E : Fin N → Matrix (Fin nx) (Fin np) ℝ} {F : Fin N → Matrix (Fin nx) (Fin nw) ℝ}
    {C : Fin N → Matrix (Fin nq) (Fin nx) ℝ} {D : Fin N → Matrix (Fin nq) (Fin nu) ℝ}
    {G : Fin N → Matrix (Fin nq) (Fin nw) ℝ}
    {φ : Fin N → EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin np)}
    (hconv : IsConvertedModel N f A B E F C D G φ)
    (xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)) (uBar : Fin N → EuclideanSpace ℝ (Fin nu))
    (K : Fin N → Matrix (Fin nu) (Fin nx) ℝ) (k : Fin N)
    (η_s : EuclideanSpace ℝ (Fin nx)) (w_s : EuclideanSpace ℝ (Fin nw)) :
    let x_next := f k (xBar k.castSucc + η_s) (uBar k + (K k).toEuclideanLin η_s) w_s
    let η_next := x_next - xBar k.succ
    let qBar := (C k).toEuclideanLin (xBar k.castSucc) + (D k).toEuclideanLin (uBar k)
    let δq := (C k + D k * K k).toEuclideanLin η_s + (G k).toEuclideanLin w_s
    η_next - (A k + B k * K k).toEuclideanLin η_s - (F k).toEuclideanLin w_s + xBar k.succ -
        f k (xBar k.castSucc) (uBar k) 0 =
      (E k).toEuclideanLin (φ k (qBar + δq) - φ k qBar) := by
  intro x_next η_next qBar δq
  have hq : (C k).toEuclideanLin (xBar k.castSucc + η_s) +
      (D k).toEuclideanLin (uBar k + (K k).toEuclideanLin η_s) +
      (G k).toEuclideanLin w_s = qBar + δq := by
    simp only [map_add, Matrix.mul_toEuclideanLin_apply, LinearMap.add_apply, qBar, δq]; abel
  have hq0 : (C k).toEuclideanLin (xBar k.castSucc) + (D k).toEuclideanLin (uBar k) +
      (G k).toEuclideanLin 0 = qBar := by simp only [map_zero, add_zero, qBar]
  rw [isConvertedModel_def] at hconv
  dsimp only [η_next, x_next]
  rw [hconv k, hconv k, hq, hq0]
  simp only [map_add, map_sub, map_zero, add_zero, Matrix.mul_toEuclideanLin_apply,
    LinearMap.add_apply]
  abel

/-- When `δq ≠ 0`, `indirectLipschitzRankOne δp δq` satisfies `IsIndirectLipschitzMatrix` for the
residual `E.toEuclideanLin δp`. -/
theorem indirectLipschitzRankOne_isIndirectLipschitzMatrix
    (E : Matrix (Fin nx) (Fin np) ℝ) (δp : EuclideanSpace ℝ (Fin np))
    {δq : EuclideanSpace ℝ (Fin nq)} (hδq : δq ≠ 0) :
    IsIndirectLipschitzMatrix E (E.toEuclideanLin δp) δq (indirectLipschitzRankOne δp δq) := by
  rw [isIndirectLipschitzMatrix_def, indirectLipschitzRankOne_apply δp hδq]

/-- Column-vectorization $\mathrm{vec}(\Delta) \in \mathbb{R}^{n_p n_q}$ of a matrix
$\Delta \in \mathbb{R}^{n_p \times n_q}$ (Section 3.2.4, `wileyNJD-AMA.tex` line 634). -/
def vecMatrix (Δ : Matrix (Fin np) (Fin nq) ℝ) : EuclideanSpace ℝ (Fin np × Fin nq) :=
  WithLp.toLp 2 (fun p : Fin np × Fin nq ↦ Δ p.1 p.2)

/-- Definitional expansion of `vecMatrix`. -/
lemma vecMatrix_def (Δ : Matrix (Fin np) (Fin nq) ℝ) :
    vecMatrix Δ = WithLp.toLp 2 (fun p : Fin np × Fin nq ↦ Δ p.1 p.2) := by rfl

/-- Kronecker-style residual design matrix $H(\eta_k, w_k) \in \mathbb{R}^{n_x \times (n_p n_q)}$
of Section 3.2.4 (`wileyNJD-AMA.tex` lines 629–631) mapping $\mathrm{vec}(\Delta)$ to
$E \Delta \delta q$. -/
def kronResidualMatrix (E : Matrix (Fin nx) (Fin np) ℝ) (δq : EuclideanSpace ℝ (Fin nq)) :
    Matrix (Fin nx) (Fin np × Fin nq) ℝ :=
  Matrix.of fun i p ↦ E i p.1 * δq.ofLp p.2

/-- Definitional expansion of `kronResidualMatrix`. -/
lemma kronResidualMatrix_def (E : Matrix (Fin nx) (Fin np) ℝ)
    (δq : EuclideanSpace ℝ (Fin nq)) :
    kronResidualMatrix E δq = Matrix.of fun i p ↦ E i p.1 * δq.ofLp p.2 := by rfl

/-- Exact algebraic equivalence between the indirect Lipschitz matrix constraint
(Eq. (25b), `E (Δ δq)`) and the vectorized least-squares linear operator
(Eq. (27), `H vec(Δ)`). -/
theorem kronResidualMatrix_mul_vecMatrix (E : Matrix (Fin nx) (Fin np) ℝ)
    (δq : EuclideanSpace ℝ (Fin nq)) (Δ : Matrix (Fin np) (Fin nq) ℝ) :
    (kronResidualMatrix E δq).toEuclideanLin (vecMatrix Δ) =
      E.toEuclideanLin (Δ.toEuclideanLin δq) := by
  ext i
  simp only [kronResidualMatrix_def, vecMatrix_def, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum, mul_assoc]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The Euclidean norm of the vectorized matrix `vecMatrix Δ` equals the Frobenius norm
`matrixFrobeniusNorm Δ` (`wileyNJD-AMA.tex` line 639). -/
theorem norm_vecMatrix_eq_frobenius (Δ : Matrix (Fin np) (Fin nq) ℝ) :
    ‖vecMatrix Δ‖ = matrixFrobeniusNorm Δ := by
  rw [matrixFrobeniusNorm_def, EuclideanSpace.norm_eq, vecMatrix_def]
  simp only [Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type]

/-- **Operator-norm upper bound for optimization-based Lipschitz estimation** (`wileyNJD-AMA.tex`
line 639): $\lVert \Delta \rVert_2 \le \lVert \Delta \rVert_F = \lVert \mathrm{vec}(\Delta)
\rVert_2$, so the vectorized least-squares problem (Eq. (27))
provides a sound upper bound for the inner optimization (Eq. (25)). -/
theorem opNorm_le_frobenius (Δ : Matrix (Fin np) (Fin nq) ℝ) :
    ‖Δ.toEuclideanLin.toContinuousLinearMap‖ ≤ matrixFrobeniusNorm Δ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (matrixFrobeniusNorm_nonneg Δ) fun δq ↦ ?_
  have hsq_frob :
      (matrixFrobeniusNorm Δ) ^ 2 = ∑ i : Fin np, ∑ j : Fin nq, (Δ i j) ^ 2 := by
    rw [matrixFrobeniusNorm_def]
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsq : ‖Δ.toEuclideanLin δq‖ ^ 2 ≤ (matrixFrobeniusNorm Δ) ^ 2 * ‖δq‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, hsq_frob]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct]
    have hi : ∀ i : Fin np,
        (∑ j : Fin nq, Δ i j * δq.ofLp j) ^ 2 ≤
          (∑ j : Fin nq, (Δ i j) ^ 2) * ∑ j : Fin nq, (δq.ofLp j) ^ 2 :=
      fun i ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ Δ i j) (fun j ↦ δq.ofLp j)
    calc ∑ i : Fin np, (∑ j : Fin nq, Δ i j * δq.ofLp j) ^ 2
        ≤ ∑ i : Fin np, (∑ j : Fin nq, (Δ i j) ^ 2) * ∑ j : Fin nq, (δq.ofLp j) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hi i
      _ = (∑ i : Fin np, ∑ j : Fin nq, (Δ i j) ^ 2) * ∑ j : Fin nq, (δq.ofLp j) ^ 2 :=
          (Finset.sum_mul _ _ _).symm
  have hrhs : 0 ≤ matrixFrobeniusNorm Δ * ‖δq‖ :=
    mul_nonneg (matrixFrobeniusNorm_nonneg Δ) (norm_nonneg δq)
  change ‖Δ.toEuclideanLin δq‖ ≤ matrixFrobeniusNorm Δ * ‖δq‖
  nlinarith [sq_nonneg ‖Δ.toEuclideanLin δq‖, sq_nonneg (matrixFrobeniusNorm Δ * ‖δq‖)]

/-- Relation between the outer optimization objective $\Gamma_k^* = \frac{1}{2} (\delta_k^*)^2$
and the recovered Lipschitz constant $\gamma_k = \sqrt{2 \Gamma_k^*}$ (`wileyNJD-AMA.tex`
lines 608, 623). -/
theorem lipschitzFromOuterOpt_iff {γ Γ : ℝ} (hγ : 0 ≤ γ) (hΓ : 0 ≤ Γ) :
    γ = Real.sqrt (2 * Γ) ↔ (1 / 2 : ℝ) * γ ^ 2 = Γ := by
  constructor
  · rintro rfl
    rw [Real.sq_sqrt (by linarith)]
    ring
  · intro h
    have hsq : γ ^ 2 = 2 * Γ := by linarith
    rw [← hsq, Real.sqrt_sq hγ]

/-! ### Algorithm 1: Outer Iteration, Stopping Criterion, and Synthesis Bridges -/

/-- One outer iteration of Algorithm 1 (Section 3.3, `wileyNJD-AMA.tex` lines 672–690)
around reference trajectory and funnel `(QHat, KHat)`: trajectory SOCP update
(Eq. (11)), positive local Lipschitz estimates (Eq. (23) or
Eq. (28)), funnel update SDP (Eq. (20)),
and feedback gain recovery `K k = Y k * (Q k)⁻¹`. -/
def IsAlgorithm1Step (N mx mu : ℕ)
    (Abar : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (Bbar : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (zbar : Fin N → EuclideanSpace ℝ (Fin nx))
    (QHat : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ) (KHat : Fin N → Matrix (Fin nu) (Fin nx) ℝ)
    (ax : Fin N → Fin mx → EuclideanSpace ℝ (Fin nx)) (bx : Fin N → Fin mx → ℝ)
    (au : Fin N → Fin mu → EuclideanSpace ℝ (Fin nu)) (bu : Fin N → Fin mu → ℝ)
    (xi xf : EuclideanSpace ℝ (Fin nx))
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (E : Fin N → Matrix (Fin nx) (Fin np) ℝ) (F : Fin N → Matrix (Fin nx) (Fin nw) ℝ)
    (C : Fin N → Matrix (Fin nq) (Fin nx) ℝ) (D : Fin N → Matrix (Fin nq) (Fin nu) ℝ)
    (G : Fin N → Matrix (Fin nq) (Fin nw) ℝ) (Qi Qf : Matrix (Fin nx) (Fin nx) ℝ) (α : ℝ)
    (xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)) (uBar : Fin N → EuclideanSpace ℝ (Fin nu))
    (v : Fin N → EuclideanSpace ℝ (Fin nx)) (γ νp lamW μ : Fin N → ℝ) (ν : Fin (N + 1) → ℝ)
    (Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (Y K : Fin N → Matrix (Fin nu) (Fin nx) ℝ) : Prop :=
  IsTrajUpdateFeasible N mx mu Abar Bbar zbar QHat KHat ax bx au bu xi xf xBar uBar v ∧
  (∀ k : Fin N, 0 < γ k) ∧
  IsFunnelSDPFeasible N mx mu A B E F C D G Qi Qf ax bx au bu xBar uBar
    Q Y α γ νp lamW μ ν ∧
  (∀ k : Fin N, K k = Y k * (Q k.castSucc)⁻¹)

/-- Definitional expansion of `Papers.arxiv_2209_03535.IsAlgorithm1Step`. -/
lemma isAlgorithm1Step_def (N mx mu : ℕ)
    (Abar : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (Bbar : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (zbar : Fin N → EuclideanSpace ℝ (Fin nx))
    (QHat : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ) (KHat : Fin N → Matrix (Fin nu) (Fin nx) ℝ)
    (ax : Fin N → Fin mx → EuclideanSpace ℝ (Fin nx)) (bx : Fin N → Fin mx → ℝ)
    (au : Fin N → Fin mu → EuclideanSpace ℝ (Fin nu)) (bu : Fin N → Fin mu → ℝ)
    (xi xf : EuclideanSpace ℝ (Fin nx))
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (E : Fin N → Matrix (Fin nx) (Fin np) ℝ) (F : Fin N → Matrix (Fin nx) (Fin nw) ℝ)
    (C : Fin N → Matrix (Fin nq) (Fin nx) ℝ) (D : Fin N → Matrix (Fin nq) (Fin nu) ℝ)
    (G : Fin N → Matrix (Fin nq) (Fin nw) ℝ) (Qi Qf : Matrix (Fin nx) (Fin nx) ℝ) (α : ℝ)
    (xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)) (uBar : Fin N → EuclideanSpace ℝ (Fin nu))
    (v : Fin N → EuclideanSpace ℝ (Fin nx)) (γ νp lamW μ : Fin N → ℝ) (ν : Fin (N + 1) → ℝ)
    (Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (Y K : Fin N → Matrix (Fin nu) (Fin nx) ℝ) :
    IsAlgorithm1Step N mx mu Abar Bbar zbar QHat KHat ax bx au bu xi xf
        A B E F C D G Qi Qf α xBar uBar v γ νp lamW μ ν Q Y K ↔
      IsTrajUpdateFeasible N mx mu Abar Bbar zbar QHat KHat ax bx au bu xi xf xBar uBar v ∧
      (∀ k : Fin N, 0 < γ k) ∧
      IsFunnelSDPFeasible N mx mu A B E F C D G Qi Qf ax bx au bu xBar uBar
        Q Y α γ νp lamW μ ν ∧
      (∀ k : Fin N, K k = Y k * (Q k.castSucc)⁻¹) := by
  exact Iff.rfl

/-- Stopping criterion of Algorithm 1 (Eq. (29), Section 3.3):
all four metrics `Δ_vc`, `Δ_dyn`, `Δ_T`, and `Δ_F` are strictly below their respective user
tolerances `tolVC`, `tolDyn`, `tolT`, and `tolF`. -/
def IsAlgorithm1Converged (N : ℕ)
    (f : Fin N → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx))
    (xBar xHat : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (uBar uHat : Fin N → EuclideanSpace ℝ (Fin nu))
    (v : Fin N → EuclideanSpace ℝ (Fin nx))
    (Q QHat : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (Y YHat : Fin N → Matrix (Fin nu) (Fin nx) ℝ)
    (tolVC tolDyn tolT tolF : ℝ) : Prop :=
  virtualControlStopMetric N v < tolVC ∧
  dynamicsStopMetric N f xBar uBar < tolDyn ∧
  trajectoryStopMetric N xBar xHat uBar uHat < tolT ∧
  funnelStopMetric N Q QHat Y YHat < tolF

/-- Definitional expansion of `Papers.arxiv_2209_03535.IsAlgorithm1Converged`. -/
lemma isAlgorithm1Converged_def (N : ℕ)
    (f : Fin N → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx))
    (xBar xHat : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (uBar uHat : Fin N → EuclideanSpace ℝ (Fin nu))
    (v : Fin N → EuclideanSpace ℝ (Fin nx))
    (Q QHat : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (Y YHat : Fin N → Matrix (Fin nu) (Fin nx) ℝ)
    (tolVC tolDyn tolT tolF : ℝ) :
    IsAlgorithm1Converged N f xBar xHat uBar uHat v Q QHat Y YHat tolVC tolDyn tolT tolF ↔
      virtualControlStopMetric N v < tolVC ∧
      dynamicsStopMetric N f xBar uBar < tolDyn ∧
      trajectoryStopMetric N xBar xHat uBar uHat < tolT ∧
      funnelStopMetric N Q QHat Y YHat < tolF := by
  exact Iff.rfl

/-- **End-to-end properties of one outer iteration of Algorithm 1**: under `IsAlgorithm1Step`,
`IsConvertedModel`, `IsNominalTrajectory`, `0 ≤ α ≤ 1`, `Qi.PosDef`, and local Lipschitz bounds
`hlip` on `compactUncertaintySet ... (Q k.castSucc)`, the synthesized funnel `(Q, K)` satisfies
positive definiteness, state/input Loewner diameter bounds, boundary ellipsoid inclusions,
linearized polytope feasibility in `P_k^x` and `P_k^u`, and forward invariance for every
nonlinear closed-loop trajectory initialized in `stateEllipsoid (Q 0)`. -/
theorem algorithm1_step_invariance_and_bounds {N mx mu : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx)}
    {Abar A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {Bbar B : Fin N → Matrix (Fin nx) (Fin nu) ℝ}
    {E : Fin N → Matrix (Fin nx) (Fin np) ℝ} {F : Fin N → Matrix (Fin nx) (Fin nw) ℝ}
    {C : Fin N → Matrix (Fin nq) (Fin nx) ℝ} {D : Fin N → Matrix (Fin nq) (Fin nu) ℝ}
    {G : Fin N → Matrix (Fin nq) (Fin nw) ℝ} {Qi Qf : Matrix (Fin nx) (Fin nx) ℝ}
    {QHat Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ}
    {KHat Y K : Fin N → Matrix (Fin nu) (Fin nx) ℝ}
    {ax : Fin N → Fin mx → EuclideanSpace ℝ (Fin nx)} {bx : Fin N → Fin mx → ℝ}
    {au : Fin N → Fin mu → EuclideanSpace ℝ (Fin nu)} {bu : Fin N → Fin mu → ℝ}
    {xi xf : EuclideanSpace ℝ (Fin nx)} {zbar v : Fin N → EuclideanSpace ℝ (Fin nx)}
    {xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)} {uBar : Fin N → EuclideanSpace ℝ (Fin nu)}
    {φ : Fin N → EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin np)}
    {α : ℝ} {γ νp lamW μ : Fin N → ℝ} {ν : Fin (N + 1) → ℝ}
    (hstep : IsAlgorithm1Step N mx mu Abar Bbar zbar QHat KHat ax bx au bu xi xf
      A B E F C D G Qi Qf α xBar uBar v γ νp lamW μ ν Q Y K)
    (hconv : IsConvertedModel N f A B E F C D G φ) (hnom : IsNominalTrajectory N f xBar uBar)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hQi : Qi.PosDef)
    (hlip : ∀ k : Fin N,
      let qBar := (C k).toEuclideanLin (xBar k.castSucc) + (D k).toEuclideanLin (uBar k)
      ∀ q ∈ compactUncertaintySet qBar (C k + D k * K k) (G k) (Q k.castSucc),
        ‖φ k q - φ k qBar‖ ≤ γ k * ‖q - qBar‖) :
    (∀ k : Fin (N + 1), (Q k).PosDef) ∧
    (∀ k : Fin (N + 1), Q k ≤ ν k • (1 : Matrix (Fin nx) (Fin nx) ℝ)) ∧
    (∀ k : Fin N, K k * Q k.castSucc * (K k)ᵀ ≤ μ k • (1 : Matrix (Fin nu) (Fin nu) ℝ)) ∧
    shiftedEllipsoid xi Qi ⊆ shiftedEllipsoid xi (Q 0) ∧
    shiftedEllipsoid xf (Q (Fin.last N)) ⊆ shiftedEllipsoid xf Qf ∧
    (∀ (k : Fin N) (i : Fin mx),
      shiftedEllipsoid (xBar k.castSucc) (Q k.castSucc) ⊆ {x | ⟪ax k i, x⟫_ℝ ≤ bx k i}) ∧
    (∀ (k : Fin N) (j : Fin mu),
      ({uBar k} + (K k).toEuclideanLin '' stateEllipsoid (Q k.castSucc)) ⊆
        {u | ⟪au k j, u⟫_ℝ ≤ bu k j}) ∧
    (∀ (w : Fin N → EuclideanSpace ℝ (Fin nw)) (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
      (u : Fin N → EuclideanSpace ℝ (Fin nu)), IsClosedLoopTrajectory N f xBar uBar K w x u →
      x 0 - xBar 0 ∈ stateEllipsoid (Q 0) →
      ∀ k : Fin (N + 1), x k - xBar k ∈ stateEllipsoid (Q k)) := by
  rw [isAlgorithm1Step_def] at hstep
  rcases hstep with ⟨htraj, hγ, hsdp, hK⟩
  have htraj' := (isTrajUpdateFeasible_def ..).mp htraj
  have hsdp' := (isFunnelSDPFeasible_def ..).mp hsdp
  rcases hsdp' with ⟨hQ, hpos, hQ_le_ν, -, hLMI, -, -, -, -⟩
  have hsdp_cons := hsdp.satisfiesLyapunovAndInputAndBoundary hQi hγ xi xf
  have hx_center : ∀ (k : Fin N) (i : Fin mx), ⟪ax k i, xBar k.castSucc⟫_ℝ ≤ bx k i :=
    fun k i ↦ by
      have h0 := htraj'.2.1 k i
      linarith [Real.sqrt_nonneg ⟪ax k i, (QHat k.castSucc).toEuclideanLin (ax k i)⟫_ℝ]
  have hu_center : ∀ (k : Fin N) (j : Fin mu), ⟪au k j, uBar k⟫_ℝ ≤ bu k j :=
    fun k j ↦ by
      have h0 := htraj'.2.2.1 k j
      linarith [Real.sqrt_nonneg
        ⟪au k j, (KHat k * QHat k.castSucc * (KHat k)ᵀ).toEuclideanLin (au k j)⟫_ℝ]
  have hpoly := hsdp.satisfiesPolytopeFeasibility hx_center hu_center
  have hKeq : (fun k ↦ Y k * (Q k.castSucc)⁻¹) = K := funext fun k ↦ (hK k).symm
  have hKQK_le : ∀ k : Fin N,
      K k * Q k.castSucc * (K k)ᵀ ≤ μ k • (1 : Matrix (Fin nu) (Fin nu) ℝ) := fun k ↦ by
    simpa only [← hK k] using hsdp_cons.2.1 k
  refine ⟨hQ, hQ_le_ν, hKQK_le, hsdp_cons.2.2.1, hsdp_cons.2.2.2,
    hpoly.1, fun k j ↦ ?_, fun w x u hcl hx0 ↦ ?_⟩
  · simpa only [← hK k] using hpoly.2 k j
  · have hcl' : IsClosedLoopTrajectory N f xBar uBar (fun k ↦ Y k * (Q k.castSucc)⁻¹) w x u := by
      simpa only [hKeq] using hcl
    have hlip' : ∀ k : Fin N,
        let qBar := (C k).toEuclideanLin (xBar k.castSucc) + (D k).toEuclideanLin (uBar k)
        ∀ q ∈ compactUncertaintySet qBar (C k + D k * (Y k * (Q k.castSucc)⁻¹)) (G k)
          (Q k.castSucc),
          ‖φ k q - φ k qBar‖ ≤ γ k * ‖q - qBar‖ := fun k q hq ↦ by
      have hq' : q ∈ compactUncertaintySet
          ((C k).toEuclideanLin (xBar k.castSucc) + (D k).toEuclideanLin (uBar k))
          (C k + D k * K k) (G k) (Q k.castSucc) := by
        simpa only [← hK k] using hq
      exact hlip k q hq'
    exact stateInvariant_of_converted_lmi hconv hnom hα0 hα1 hQ hγ
      (fun k ↦ (hpos k).1) (fun k ↦ (hpos k).2) hLMI hlip' w x u hcl' hx0

/-- **Zero-residual fixed-point certification of the main joint synthesis problem**:
if an iteration of Algorithm 1 (`IsAlgorithm1Step`) is at a zero-residual fixed point
(`virtualControlStopMetric = 0`, `dynamicsStopMetric = 0`, `trajectoryStopMetric = 0`,
`funnelStopMetric = 0`) with `(K k * Q k * (K k)ᵀ).PosDef`, linearized polytope
inner-approximations `P_k^x ⊆ X` and `P_k^u ⊆ U`, and terminal inclusion `X_N ⊆ X`, then
`(xBar, uBar)` is an exact nominal trajectory, `(xBar, uBar, Q, K, ν, μ)` satisfies
`IsMainSynthesisFeasible`, `v = 0`, and `(xBar, uBar, Q, Y) = (xHat, uHat, QHat, YHat)`. -/
theorem algorithm1_zero_residual_fixedPoint_isMainSynthesisFeasible {N mx mu : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx)}
    {X : Set (EuclideanSpace ℝ (Fin nx))} {U : Set (EuclideanSpace ℝ (Fin nu))}
    {Abar A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {Bbar B : Fin N → Matrix (Fin nx) (Fin nu) ℝ}
    {E : Fin N → Matrix (Fin nx) (Fin np) ℝ} {F : Fin N → Matrix (Fin nx) (Fin nw) ℝ}
    {C : Fin N → Matrix (Fin nq) (Fin nx) ℝ} {D : Fin N → Matrix (Fin nq) (Fin nu) ℝ}
    {G : Fin N → Matrix (Fin nq) (Fin nw) ℝ} {Qi Qf : Matrix (Fin nx) (Fin nx) ℝ}
    {QHat Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ}
    {YHat KHat Y K : Fin N → Matrix (Fin nu) (Fin nx) ℝ}
    {ax : Fin N → Fin mx → EuclideanSpace ℝ (Fin nx)} {bx : Fin N → Fin mx → ℝ}
    {au : Fin N → Fin mu → EuclideanSpace ℝ (Fin nu)} {bu : Fin N → Fin mu → ℝ}
    {xi xf : EuclideanSpace ℝ (Fin nx)} {zbar v : Fin N → EuclideanSpace ℝ (Fin nx)}
    {xHat xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)}
    {uHat uBar : Fin N → EuclideanSpace ℝ (Fin nu)}
    {φ : Fin N → EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin np)}
    {α : ℝ} {γ νp lamW μ : Fin N → ℝ} {ν : Fin (N + 1) → ℝ}
    (hstep : IsAlgorithm1Step N mx mu Abar Bbar zbar QHat KHat ax bx au bu xi xf
      A B E F C D G Qi Qf α xBar uBar v γ νp lamW μ ν Q Y K)
    (hconv : IsConvertedModel N f A B E F C D G φ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hQi : Qi.PosDef)
    (hlip : ∀ k : Fin N,
      let qBar := (C k).toEuclideanLin (xBar k.castSucc) + (D k).toEuclideanLin (uBar k)
      ∀ q ∈ compactUncertaintySet qBar (C k + D k * K k) (G k) (Q k.castSucc),
        ‖φ k q - φ k qBar‖ ≤ γ k * ‖q - qBar‖)
    (hvc0 : virtualControlStopMetric N v = 0)
    (hdyn0 : dynamicsStopMetric N f xBar uBar = 0)
    (htraj0 : trajectoryStopMetric N xBar xHat uBar uHat = 0)
    (hfun0 : funnelStopMetric N Q QHat Y YHat = 0)
    (hx_poly : ∀ k : Fin N, {x | ∀ i : Fin mx, ⟪ax k i, x⟫_ℝ ≤ bx k i} ⊆ X)
    (hu_poly : ∀ k : Fin N, {u | ∀ j : Fin mu, ⟪au k j, u⟫_ℝ ≤ bu k j} ⊆ U)
    (hxN_feas : shiftedEllipsoid xf Qf ⊆ X)
    (hKQK : ∀ k : Fin N, (K k * Q k.castSucc * (K k)ᵀ).PosDef) :
    IsNominalTrajectory N f xBar uBar ∧
    IsMainSynthesisFeasible N f X (shiftedEllipsoid xi Qi) (shiftedEllipsoid xf Qf) U
      xBar uBar Q K ν μ ∧
    v = 0 ∧ xBar = xHat ∧ uBar = uHat ∧ Q = QHat ∧ Y = YHat := by
  have hv_eq : v = 0 := (virtualControlStopMetric_eq_zero_iff N v).mp hvc0
  have hnom : IsNominalTrajectory N f xBar uBar :=
    (dynamicsStopMetric_eq_zero_iff N f xBar uBar).mp hdyn0
  obtain ⟨hx_eq, hu_eq⟩ := (trajectoryStopMetric_eq_zero_iff N xBar xHat uBar uHat).mp htraj0
  obtain ⟨hQ_eq, hY_eq⟩ := (funnelStopMetric_eq_zero_iff N Q QHat Y YHat).mp hfun0
  have hstep' := (isAlgorithm1Step_def ..).mp hstep
  have htraj := (isTrajUpdateFeasible_def ..).mp hstep'.1
  have hγ := hstep'.2.1
  have hsdp := hstep'.2.2.1
  have hK := hstep'.2.2.2
  have hKeq : (fun k ↦ Y k * (Q k.castSucc)⁻¹) = K := funext fun k ↦ (hK k).symm
  have hx_center : ∀ (k : Fin N) (i : Fin mx), ⟪ax k i, xBar k.castSucc⟫_ℝ ≤ bx k i :=
    fun k i ↦ by
      have h0 := htraj.2.1 k i
      linarith [Real.sqrt_nonneg ⟪ax k i, (QHat k.castSucc).toEuclideanLin (ax k i)⟫_ℝ]
  have hu_center : ∀ (k : Fin N) (j : Fin mu), ⟪au k j, uBar k⟫_ℝ ≤ bu k j :=
    fun k j ↦ by
      have h0 := htraj.2.2.1 k j
      linarith [Real.sqrt_nonneg
        ⟪au k j, (KHat k * QHat k.castSucc * (KHat k)ᵀ).toEuclideanLin (au k j)⟫_ℝ]
  have hmain : IsMainSynthesisFeasible N f X (shiftedEllipsoid xi Qi) (shiftedEllipsoid xf Qf) U
      xBar uBar Q (fun k ↦ Y k * (Q k.castSucc)⁻¹) ν μ :=
    isMainSynthesisFeasible_of_funnelSDP hconv hnom hQi hα0 hα1 hγ hsdp
      (fun k ↦ by simpa only [← hK k] using hKQK k)
      (fun k q hq ↦ by
        have hq' : q ∈ compactUncertaintySet
            ((C k).toEuclideanLin (xBar k.castSucc) + (D k).toEuclideanLin (uBar k))
            (C k + D k * K k) (G k) (Q k.castSucc) := by
          simpa only [← hK k] using hq
        exact hlip k q hq')
      hx_poly hu_poly hxN_feas hx_center hu_center htraj.2.2.2.1 htraj.2.2.2.2
  rw [hKeq] at hmain
  exact ⟨hnom, hmain, hv_eq, hx_eq, hu_eq, hQ_eq, hY_eq⟩

end AlgorithmProperties

end Papers.arxiv_2209_03535
