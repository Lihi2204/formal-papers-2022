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

Formalization of the Section 3.2.4 (`v3`) / Section 3.2.5 (`v1/v2`) local Lipschitz constant
estimation methods and Section 3.3 stopping criteria and Algorithm 1 outer-iteration / fixed-point
bridges for Taewan Kim, Purnanand Elango, and Behcet Acikmese, *Joint Synthesis of Trajectory and
Controlled Invariant Funnel for Discrete-time Systems with Locally Lipschitz Nonlinearities*
(`arXiv:2209.03535v3`).

## Main declarations

- `Papers.arxiv_2209_03535.sampledLipschitzEst`,
  `Papers.arxiv_2209_03535.sampledLipschitzEst_le_of_lipschitz`,
  `Papers.arxiv_2209_03535.sampledLipschitzEst_of_stateDistSamples_le`: direct sample-based
  local Lipschitz estimate (`\eqref{eq:direct_evaluation_gamma}`–`\eqref{eq:gamma_update}`).
- `Papers.arxiv_2209_03535.IsIndirectLipschitzMatrix`,
  `Papers.arxiv_2209_03535.indirectLipschitzRankOne`,
  `Papers.arxiv_2209_03535.indirectLipschitzRankOne_apply`,
  `Papers.arxiv_2209_03535.indirectLipschitzRankOne_isIndirectLipschitzMatrix`,
  `Papers.arxiv_2209_03535.opNorm_indirectLipschitzRankOne`,
  `Papers.arxiv_2209_03535.div_le_opNorm_of_isIndirectLipschitzMatrix`,
  `Papers.arxiv_2209_03535.indirect_lipschitz_residual_bound`,
  `Papers.arxiv_2209_03535.indirectLipschitz_residual_eq_of_isConvertedModel`: indirect
  Lipschitz matrix feasibility, exact Lure residual identity, and minimal operator-norm rank-1
  realization (`\eqref{eq:indirect_evaluation_gamma}`).
- `Papers.arxiv_2209_03535.trajectoryStopMetric`,
  `Papers.arxiv_2209_03535.trajectoryStopMetric_nonneg`,
  `Papers.arxiv_2209_03535.trajectoryStopMetric_eq_zero_iff`,
  `Papers.arxiv_2209_03535.funnelStopMetric`,
  `Papers.arxiv_2209_03535.funnelStopMetric_nonneg`,
  `Papers.arxiv_2209_03535.funnelStopMetric_eq_zero_iff`: convergence metrics $\Delta_T$,
  $\Delta_F$ (Section 3.3).
- `Papers.arxiv_2209_03535.IsAlgorithm1Step`,
  `Papers.arxiv_2209_03535.IsAlgorithm1Converged`,
  `Papers.arxiv_2209_03535.algorithm1_step_invariance_and_bounds`,
  `Papers.arxiv_2209_03535.algorithm1_zero_residual_fixedPoint_isMainSynthesisFeasible`:
  Algorithm 1 outer-iteration predicate, stopping criterion, rescaled invariance and diameter /
  boundary bounds, and zero-residual fixed-point certification of `IsMainSynthesisFeasible`.

## Source correspondence

- `wileyNJD-AMA.tex` (`arXiv:2209.03535v3`): Section 3.2.4, eqs.
  `\eqref{eq:direct_evaluation_gamma}`–`\eqref{eq:gamma_update}`, and Section 3.3
  (`\label{alg:alg1}`;
  note `v3` eq. `\eqref{eq:stopping_criterion}` adds $\Delta_{vc}$ and $\Delta_{dyn}$ tolerances to
  the two-metric criterion $\Delta_T, \Delta_F$ formalized in `IsAlgorithm1Converged` from `v1/v2`).
- `root.tex` (`arXiv:2209.03535v1`/`v2`): Section 3.2.5 (lines 510–532) and Section 3.3 (lines
  533–559).
-/

public section

noncomputable section

namespace Papers.arxiv_2209_03535

open scoped Matrix MatrixOrder

/-! ### Section 3.2.5 and Section 3.3: Local Lipschitz Estimation & Stopping Criteria -/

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
`\eqref{eq:indirect_evaluation_gamma}` (Section 3.2.5, lines 520–525), where `r` is the dynamical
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
\rVert_2^2$ attaining the minimal operator norm in `\eqref{eq:indirect_evaluation_gamma}`. -/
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
so `indirectLipschitzRankOne δp δq` attains the exact minimum of
`\eqref{eq:indirect_evaluation_gamma}`. -/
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

/-- Trajectory convergence metric $\Delta_T$ of Section 3.3 (line 538):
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

/-- Funnel convergence metric $\Delta_F$ of Section 3.3 (line 539):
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

/-! ### Algorithm 1: Outer Iteration, Stopping Criterion, and Synthesis Bridges -/

/-- One outer iteration of Algorithm 1 (joint trajectory and controlled invariant funnel
synthesis) around reference funnel `(QHat, KHat)`: trajectory SOCP update, positive local
Lipschitz estimates, funnel update SDP, gain recovery `K k = Y k * (Q k)⁻¹`, and support-value
rescaling `Q_rescaled k = supportValueSeq N α betaHat k • Q k`. -/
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
    (betaHat : Fin N → ℝ) (Q Q_rescaled : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (Y K : Fin N → Matrix (Fin nu) (Fin nx) ℝ) : Prop :=
  IsTrajUpdateFeasible N mx mu Abar Bbar zbar QHat KHat ax bx au bu xi xf xBar uBar v ∧
  (∀ k : Fin N, 0 < γ k) ∧
  IsFunnelSDPFeasible N A B E F C D G Qi Qf Q Y α γ νp lamW μ ν ∧
  (∀ k : Fin N, K k = Y k * (Q k.castSucc)⁻¹) ∧
  (∀ k : Fin (N + 1), Q_rescaled k = supportValueSeq N α betaHat k • Q k)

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
    (betaHat : Fin N → ℝ) (Q Q_rescaled : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (Y K : Fin N → Matrix (Fin nu) (Fin nx) ℝ) :
    IsAlgorithm1Step N mx mu Abar Bbar zbar QHat KHat ax bx au bu xi xf
        A B E F C D G Qi Qf α xBar uBar v γ νp lamW μ ν betaHat Q Q_rescaled Y K ↔
      IsTrajUpdateFeasible N mx mu Abar Bbar zbar QHat KHat ax bx au bu xi xf xBar uBar v ∧
      (∀ k : Fin N, 0 < γ k) ∧
      IsFunnelSDPFeasible N A B E F C D G Qi Qf Q Y α γ νp lamW μ ν ∧
      (∀ k : Fin N, K k = Y k * (Q k.castSucc)⁻¹) ∧
      (∀ k : Fin (N + 1), Q_rescaled k = supportValueSeq N α betaHat k • Q k) := by
  exact Iff.rfl

/-- Stopping criterion of Algorithm 1: both `trajectoryStopMetric` and `funnelStopMetric` are
strictly below their respective user tolerances `tolT` and `tolF`. -/
def IsAlgorithm1Converged (N : ℕ)
    (xBar xHat : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (uBar uHat : Fin N → EuclideanSpace ℝ (Fin nu))
    (Q QHat : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (Y YHat : Fin N → Matrix (Fin nu) (Fin nx) ℝ) (tolT tolF : ℝ) : Prop :=
  trajectoryStopMetric N xBar xHat uBar uHat < tolT ∧ funnelStopMetric N Q QHat Y YHat < tolF

/-- Definitional expansion of `Papers.arxiv_2209_03535.IsAlgorithm1Converged`. -/
lemma isAlgorithm1Converged_def (N : ℕ)
    (xBar xHat : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (uBar uHat : Fin N → EuclideanSpace ℝ (Fin nu))
    (Q QHat : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (Y YHat : Fin N → Matrix (Fin nu) (Fin nx) ℝ) (tolT tolF : ℝ) :
    IsAlgorithm1Converged N xBar xHat uBar uHat Q QHat Y YHat tolT tolF ↔
      trajectoryStopMetric N xBar xHat uBar uHat < tolT ∧
      funnelStopMetric N Q QHat Y YHat < tolF := by
  exact Iff.rfl

private lemma smul_le_self_of_posSemidef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) {c : ℝ} (hc : c ≤ 1) : c • M ≤ M := by
  rw [Matrix.le_iff]
  have hsub : M - c • M = (1 - c) • M := by rw [sub_smul, one_smul]
  rw [hsub]
  exact hM.smul (sub_nonneg.mpr hc)

private lemma posSemidef_mul_mul_transpose {n m : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (K : Matrix (Fin m) (Fin n) ℝ) : (K * Q * Kᵀ).PosSemidef := by
  have h := hQ.posSemidef.mul_mul_conjTranspose_same K
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

private lemma compactUncertaintySet_mono_smul (qBar : EuclideanSpace ℝ (Fin nq))
    (Ccl : Matrix (Fin nq) (Fin nx) ℝ) (G : Matrix (Fin nq) (Fin nw) ℝ)
    {Q : Matrix (Fin nx) (Fin nx) ℝ} (hQ : Q.PosDef) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    compactUncertaintySet qBar Ccl G (β • Q) ⊆ compactUncertaintySet qBar Ccl G Q := by
  have hE : stateEllipsoid (β • Q) ⊆ stateEllipsoid Q := by
    rw [stateEllipsoid_smul_eq_scaledEllipsoid hQ hβ0, ← scaledEllipsoid_one Q]
    exact scaledEllipsoid_mono hβ1
  rw [compactUncertaintySet_def, compactUncertaintySet_def,
    deltaUncertaintySet_def, deltaUncertaintySet_def]
  exact Set.add_subset_add_left (Set.add_subset_add_right (Set.image_mono hE))

/-- **End-to-end properties of one outer iteration of Algorithm 1**: under `IsAlgorithm1Step`,
`IsConvertedModel`, `IsNominalTrajectory`, `0 ≤ α ≤ 1`, `Qi.PosDef`, `0 < betaHat k ≤ 1`,
one-step dual bounds `hdual`, and local Lipschitz bounds `hlip` on
`compactUncertaintySet ... (Q k.castSucc)`, the rescaled funnel `(Q_rescaled, K)` satisfies
positive definiteness, state/input Loewner diameter bounds, boundary ellipsoid inclusions, and
forward invariance for every nonlinear closed-loop trajectory initialized in
`stateEllipsoid (Q_rescaled 0)`. -/
theorem algorithm1_step_invariance_and_bounds {N mx mu : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx)}
    {Abar A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {Bbar B : Fin N → Matrix (Fin nx) (Fin nu) ℝ}
    {E : Fin N → Matrix (Fin nx) (Fin np) ℝ} {F : Fin N → Matrix (Fin nx) (Fin nw) ℝ}
    {C : Fin N → Matrix (Fin nq) (Fin nx) ℝ} {D : Fin N → Matrix (Fin nq) (Fin nu) ℝ}
    {G : Fin N → Matrix (Fin nq) (Fin nw) ℝ} {Qi Qf : Matrix (Fin nx) (Fin nx) ℝ}
    {QHat Q Q_rescaled : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ}
    {KHat Y K : Fin N → Matrix (Fin nu) (Fin nx) ℝ}
    {ax : Fin N → Fin mx → EuclideanSpace ℝ (Fin nx)} {bx : Fin N → Fin mx → ℝ}
    {au : Fin N → Fin mu → EuclideanSpace ℝ (Fin nu)} {bu : Fin N → Fin mu → ℝ}
    {xi xf : EuclideanSpace ℝ (Fin nx)} {zbar v : Fin N → EuclideanSpace ℝ (Fin nx)}
    {xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)} {uBar : Fin N → EuclideanSpace ℝ (Fin nu)}
    {φ : Fin N → EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin np)}
    {α : ℝ} {γ νp lamW μ betaHat : Fin N → ℝ} {ν : Fin (N + 1) → ℝ}
    (hstep : IsAlgorithm1Step N mx mu Abar Bbar zbar QHat KHat ax bx au bu xi xf
      A B E F C D G Qi Qf α xBar uBar v γ νp lamW μ ν betaHat Q Q_rescaled Y K)
    (hconv : IsConvertedModel N f A B E F C D G φ) (hnom : IsNominalTrajectory N f xBar uBar)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hQi : Qi.PosDef)
    (hbeta : ∀ k : Fin N, 0 < betaHat k ∧ betaHat k ≤ 1)
    (hdual : ∀ k : Fin N, ∀ (η : EuclideanSpace ℝ (Fin nx)) (δp : EuclideanSpace ℝ (Fin np))
        (w : EuclideanSpace ℝ (Fin nw)), η ∈ stateEllipsoid (Q k.castSucc) →
        ‖δp‖ ≤ γ k * ‖(C k + D k * K k).toEuclideanLin η + (G k).toEuclideanLin w‖ →
        ‖w‖ ≤ 1 → lyapunovValue (Q k.succ) ((A k + B k * K k).toEuclideanLin η +
          (F k).toEuclideanLin w + (E k).toEuclideanLin δp) ≤ betaHat k)
    (hlip : ∀ k : Fin N,
      let qBar := (C k).toEuclideanLin (xBar k.castSucc) + (D k).toEuclideanLin (uBar k)
      ∀ q ∈ compactUncertaintySet qBar (C k + D k * K k) (G k) (Q k.castSucc),
        ‖φ k q - φ k qBar‖ ≤ γ k * ‖q - qBar‖) :
    (∀ k : Fin (N + 1), (Q_rescaled k).PosDef) ∧
    (∀ k : Fin (N + 1), Q_rescaled k ≤ ν k • (1 : Matrix (Fin nx) (Fin nx) ℝ)) ∧
    (∀ k : Fin N, K k * Q_rescaled k.castSucc * (K k)ᵀ ≤ μ k • (1 : Matrix (Fin nu) (Fin nu) ℝ)) ∧
    shiftedEllipsoid xi Qi ⊆ shiftedEllipsoid xi (Q_rescaled 0) ∧
    shiftedEllipsoid xf (Q_rescaled (Fin.last N)) ⊆ shiftedEllipsoid xf Qf ∧
    (∀ (w : Fin N → EuclideanSpace ℝ (Fin nw)) (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
      (u : Fin N → EuclideanSpace ℝ (Fin nu)), IsClosedLoopTrajectory N f xBar uBar K w x u →
      x 0 - xBar 0 ∈ stateEllipsoid (Q_rescaled 0) →
      ∀ k : Fin (N + 1), x k - xBar k ∈ stateEllipsoid (Q_rescaled k)) := by
  rw [isAlgorithm1Step_def] at hstep
  rcases hstep with ⟨-, hγ, hsdp, hK, hQres⟩
  have hQ : ∀ k : Fin (N + 1), (Q k).PosDef := (isFunnelSDPFeasible_def ..).mp hsdp |>.1
  have hQ_le_ν := (isFunnelSDPFeasible_def ..).mp hsdp |>.2.2.1
  have hQN_le := (isFunnelSDPFeasible_def ..).mp hsdp |>.2.2.2.2.2.2
  have hβpos := supportValueSeq_pos α (fun k ↦ (hbeta k).1)
  have hβle1 := supportValueSeq_le_one hα0 hα1 (fun k ↦ (hbeta k).2)
  have hsdp_cons := hsdp.satisfiesLyapunovAndInputAndBoundary hQi hγ xi xf
  have hKeq : (fun k ↦ Y k * (Q k.castSucc)⁻¹) = K := funext fun k ↦ (hK k).symm
  have hlyap : SatisfiesLyapunovCondition N A B E F C D G Q K α γ := by
    simpa only [hKeq] using hsdp_cons.1
  have hKQK_le : ∀ k : Fin N,
      K k * Q k.castSucc * (K k)ᵀ ≤ μ k • (1 : Matrix (Fin nu) (Fin nu) ℝ) := fun k ↦ by
    simpa only [← hK k] using hsdp_cons.2.1 k
  have hQres_pos : ∀ k : Fin (N + 1), (Q_rescaled k).PosDef := fun k ↦ by
    rw [hQres k]; exact (hQ k).smul (hβpos k)
  have hQres_le : ∀ k : Fin (N + 1), Q_rescaled k ≤ Q k := fun k ↦ by
    rw [hQres k]; exact smul_le_self_of_posSemidef (hQ k).posSemidef (hβle1 k)
  refine ⟨hQres_pos, fun k ↦ (hQres_le k).trans (hQ_le_ν k), fun k ↦ ?_, ?_, ?_, ?_⟩
  · rw [hQres k.castSucc, Matrix.mul_smul, Matrix.smul_mul]
    exact (smul_le_self_of_posSemidef (posSemidef_mul_mul_transpose (hQ k.castSucc) (K k))
      (hβle1 k.castSucc)).trans (hKQK_le k)
  · rw [hQres 0, supportValueSeq_zero, one_smul]; exact hsdp_cons.2.2.1
  · exact boundaryEllipsoid_subset_of_loewner xf (hQres_pos (Fin.last N))
      ((hQres_le (Fin.last N)).trans hQN_le)
  · intro w x u hcl hx0
    have hx0' : x 0 - xBar 0 ∈ stateEllipsoid (supportValueSeq N α betaHat 0 • Q 0) := by
      rwa [← hQres 0]
    have hinv := stateEllipsoid_rescaled_invariant_of_converted_lyapunovCondition
      hconv hnom hα0 hQ (fun k ↦ (hbeta k).1) hlyap hdual
      (fun k q hq ↦ hlip k q (compactUncertaintySet_mono_smul _ (C k + D k * K k) (G k)
        (hQ k.castSucc) (hβpos k.castSucc) (hβle1 k.castSucc) hq)) hcl hx0'
    intro k; rw [hQres k]; exact hinv.2 k

/-- **Zero-residual fixed-point certification of the main joint synthesis problem**:
if an iteration of Algorithm 1 (`IsAlgorithm1Step`) is at a zero-residual fixed point
(`trajectoryStopMetric = 0`, `funnelStopMetric = 0`, `v = 0`, linearization exactness at
`(xHat, uHat)`) with `(K k * Q_rescaled k * (K k)ᵀ).PosDef` and `IsQuadraticCIFFeasible`, then
`(xBar, uBar)` is an exact nominal trajectory, `(xBar, uBar, Q_rescaled, K, ν, μ)` satisfies
`IsMainSynthesisFeasible`, and `(xBar, uBar, Q, Y) = (xHat, uHat, QHat, YHat)`. -/
theorem algorithm1_zero_residual_fixedPoint_isMainSynthesisFeasible {N mx mu : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx)}
    {X : Set (EuclideanSpace ℝ (Fin nx))} {U : Set (EuclideanSpace ℝ (Fin nu))}
    {Abar A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {Bbar B : Fin N → Matrix (Fin nx) (Fin nu) ℝ}
    {E : Fin N → Matrix (Fin nx) (Fin np) ℝ} {F : Fin N → Matrix (Fin nx) (Fin nw) ℝ}
    {C : Fin N → Matrix (Fin nq) (Fin nx) ℝ} {D : Fin N → Matrix (Fin nq) (Fin nu) ℝ}
    {G : Fin N → Matrix (Fin nq) (Fin nw) ℝ} {Qi Qf : Matrix (Fin nx) (Fin nx) ℝ}
    {QHat Q Q_rescaled : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ}
    {YHat KHat Y K : Fin N → Matrix (Fin nu) (Fin nx) ℝ}
    {ax : Fin N → Fin mx → EuclideanSpace ℝ (Fin nx)} {bx : Fin N → Fin mx → ℝ}
    {au : Fin N → Fin mu → EuclideanSpace ℝ (Fin nu)} {bu : Fin N → Fin mu → ℝ}
    {xi xf : EuclideanSpace ℝ (Fin nx)} {zbar v : Fin N → EuclideanSpace ℝ (Fin nx)}
    {xHat xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)}
    {uHat uBar : Fin N → EuclideanSpace ℝ (Fin nu)}
    {φ : Fin N → EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin np)}
    {α : ℝ} {γ νp lamW μ betaHat : Fin N → ℝ} {ν : Fin (N + 1) → ℝ}
    (hstep : IsAlgorithm1Step N mx mu Abar Bbar zbar QHat KHat ax bx au bu xi xf
      A B E F C D G Qi Qf α xBar uBar v γ νp lamW μ ν betaHat Q Q_rescaled Y K)
    (hconv : IsConvertedModel N f A B E F C D G φ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hQi : Qi.PosDef)
    (hbeta : ∀ k : Fin N, 0 < betaHat k ∧ betaHat k ≤ 1)
    (hdual : ∀ k : Fin N, ∀ (η : EuclideanSpace ℝ (Fin nx)) (δp : EuclideanSpace ℝ (Fin np))
        (w : EuclideanSpace ℝ (Fin nw)), η ∈ stateEllipsoid (Q k.castSucc) →
        ‖δp‖ ≤ γ k * ‖(C k + D k * K k).toEuclideanLin η + (G k).toEuclideanLin w‖ →
        ‖w‖ ≤ 1 → lyapunovValue (Q k.succ) ((A k + B k * K k).toEuclideanLin η +
          (F k).toEuclideanLin w + (E k).toEuclideanLin δp) ≤ betaHat k)
    (hlip : ∀ k : Fin N,
      let qBar := (C k).toEuclideanLin (xBar k.castSucc) + (D k).toEuclideanLin (uBar k)
      ∀ q ∈ compactUncertaintySet qBar (C k + D k * K k) (G k) (Q k.castSucc),
        ‖φ k q - φ k qBar‖ ≤ γ k * ‖q - qBar‖)
    (htraj0 : trajectoryStopMetric N xBar xHat uBar uHat = 0)
    (hfun0 : funnelStopMetric N Q QHat Y YHat = 0)
    (hv : ∀ k : Fin N, v k = 0)
    (hlin : ∀ k : Fin N, (Abar k).toEuclideanLin (xHat k.castSucc) +
      (Bbar k).toEuclideanLin (uHat k) + zbar k = f k (xHat k.castSucc) (uHat k) 0)
    (hKQK : ∀ k : Fin N, (K k * Q_rescaled k.castSucc * (K k)ᵀ).PosDef)
    (hfeas : IsQuadraticCIFFeasible N xBar uBar Q K X U) :
    IsNominalTrajectory N f xBar uBar ∧
    IsMainSynthesisFeasible N f X (shiftedEllipsoid xi Qi) (shiftedEllipsoid xf Qf) U
      xBar uBar Q_rescaled K ν μ ∧
    xBar = xHat ∧ uBar = uHat ∧ Q = QHat ∧ Y = YHat := by
  obtain ⟨hx_eq, hu_eq⟩ := (trajectoryStopMetric_eq_zero_iff N xBar xHat uBar uHat).mp htraj0
  obtain ⟨hQ_eq, hY_eq⟩ := (funnelStopMetric_eq_zero_iff N Q QHat Y YHat).mp hfun0
  have hstep' := (isAlgorithm1Step_def ..).mp hstep
  have htraj := (isTrajUpdateFeasible_def ..).mp hstep'.1
  have hQ : ∀ k : Fin (N + 1), (Q k).PosDef := (isFunnelSDPFeasible_def ..).mp hstep'.2.2.1 |>.1
  have hQres := hstep'.2.2.2.2
  have hnom : IsNominalTrajectory N f xBar uBar := by
    rw [isNominalTrajectory_def]
    intro k; rw [htraj.1 k, hv k, add_zero, hx_eq, hu_eq]; exact hlin k
  obtain ⟨hQres_pos, hQres_le_ν, hKQK_le_μ, hinit_xi, hfinal_xf, hstate_inv⟩ :=
    algorithm1_step_invariance_and_bounds hstep hconv hnom hα0 hα1 hQi hbeta hdual hlip
  have hβle1 := supportValueSeq_le_one hα0 hα1 (fun k ↦ (hbeta k).2)
  have hcif_feas : IsQuadraticCIFFeasible N xBar uBar Q_rescaled K X U := by
    rw [isQuadraticCIFFeasible_def] at hfeas ⊢
    refine ⟨fun k ↦ (boundaryEllipsoid_subset_of_loewner (xBar k) (hQres_pos k) ?_).trans
        (hfeas.1 k),
      fun k ↦ (boundaryEllipsoid_subset_of_loewner (uBar k) (hKQK k) ?_).trans (hfeas.2 k)⟩
    · rw [hQres k]; exact smul_le_self_of_posSemidef (hQ k).posSemidef (hβle1 k)
    · rw [hQres k.castSucc, Matrix.mul_smul, Matrix.smul_mul]
      exact smul_le_self_of_posSemidef (posSemidef_mul_mul_transpose (hQ k.castSucc) (K k))
        (hβle1 k.castSucc)
  have hcif : IsQuadraticCIF N f xBar uBar Q_rescaled K X U :=
    (isQuadraticCIF_def ..).mpr
      ⟨hQres_pos, hKQK, isQuadraticCIFInvariant_of_state_invariant hQres_pos hKQK hstate_inv,
        hcif_feas⟩
  have hinit : shiftedEllipsoid xi Qi ⊆ shiftedEllipsoid (xBar 0) (Q_rescaled 0) := by
    rwa [htraj.2.2.2.1]
  have hfinal : shiftedEllipsoid (xBar (Fin.last N)) (Q_rescaled (Fin.last N)) ⊆
      shiftedEllipsoid xf Qf := by rwa [htraj.2.2.2.2]
  exact ⟨hnom, (isMainSynthesisFeasible_def ..).mpr
    ⟨hnom, hQres_le_ν, hKQK_le_μ, hcif, hinit, hfinal⟩, hx_eq, hu_eq, hQ_eq, hY_eq⟩

end AlgorithmProperties

end Papers.arxiv_2209_03535
