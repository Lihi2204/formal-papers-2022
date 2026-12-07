module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isin M. Balci, Efstathios Bakolas,
   "Covariance Steering of Discrete-Time Linear Systems with Mixed Multiplicative and Additive
   Noise", arXiv:2210.01743, https://arxiv.org/abs/2210.01743. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2210_01743.RelaxedCS
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Exact Covariance Steering, Loose-Relaxation Counterexample, and State-Only Multiplicative Noise

This module formalizes Section III-B (`arXiv:2210.01743v1`) and the UAV double-integrator
benchmark in Section IV on the exact covariance steering problem (Problem 1), where
$\Sigma_N = \Sigma_{\mathrm{d}}$:

1. The stage-2 semidefinite program (Eqs. (16a)–(16d)) obtained after fixing the feedforward
   controls $\bar{u}_k^\star$ and state means $\mu_k^\star$ from the relaxed problem.
2. Exact moment realization of any feasible stage-2 SDP solution via randomized affine
   state-feedback policies (Eq. (18)) with auxiliary perturbation covariance
   $P_k = \mathbf{M}_k - L_k \Sigma_k^{-1} L_k^{\mathrm{T}} \succeq 0$.
3. Example 1: an explicit $N = 1$, $n = 2$, $m = 1$, $M = 1$ instance with both state and control
   multiplicative noise where the stage-2 SDP is feasible and its unique feasible (hence optimal)
   solution satisfies $\mathbf{M}_0 - L_0 \Sigma_0^{-1} L_0^{\mathrm{T}} > 0$, proving that no
   deterministic affine state-feedback policy can steer $\Sigma_0$ to $\Sigma_{\mathrm{d}}$, and
   showing that the paper's rounded MOSEK values violate $\Sigma_1 = \Sigma_{\mathrm{d}}$.
4. Strict one-step Schur-complement slack elimination for the covariance equation
   $Z = L^{\mathrm{T}} Y^{\mathrm{T}} + Y L + Y \mathbf{M} Y^{\mathrm{T}}$
   (Eqs. (19a)–(19e)), proved under standard Lean axioms via whitening, singular-value
   decomposition, and spectral trace maximization.
5. Proposition 2: when control multiplicative noise vanishes ($\bar{B}_{k,\ell} = 0$) and $A_k$ is
   invertible for all $k$, every optimal stage-2 SDP solution satisfies
   $\mathbf{M}_k^\star = L_k^\star (\Sigma_k^\star)^{-1} (L_k^\star)^{\mathrm{T}}$ for all $k$,
   recovering an admissible deterministic affine policy for Problem 1, accompanied by an
   unconditional non-degenerate joint-hypothesis witness.
6. Intended-domain verification on the 4-state, 2-input UAV double-integrator model of Section IV.

## Main declarations

- `StepTwoDecision`, `stepTwoDisturbance`, `stepTwoCost`, `IsStepTwoSDPFeasible`,
  `IsStepTwoSDPOptimal`: formalization of the stage-2 exact covariance steering SDP
  (Eqs. (16a)–(16d)).
- `stepTwoToRandomizedPolicy`, `randomizedCovTraj_stepTwoToRandomizedPolicy_eq`: realization of
  any stage-2 SDP solution by a randomized affine policy (Eq. (18)).
- `exampleLoosePlant`, `exampleLooseWeights`, `exampleLooseBoundary`,
  `exampleLoose_unique_stepTwo_feasible`, `exampleLoose_stepTwo_optimal`,
  `exampleLoose_stepTwo_feasible_and_strict_slack`, `exampleLoose_printed_values_infeasible`:
  exact rational verification of Example 1.
- `oneStep_sdp_strict_cost_reduction`, `oneStep_sdp_slack_reduction`: strict and weak one-step
  slack elimination lemmas for the one-step SDP (Eqs. (19a)–(19e)).
- `proposition2_tight_when_no_control_mult_noise`: universal tightness of every optimal stage-2
  SDP solution and recovery of a deterministic affine policy when $\bar{B}_{k,\ell} = 0$ and
  $A_k$ is invertible (Proposition 2).
- `proposition2_nonvacuous`: unconditional non-degenerate joint-hypothesis witness for
  Proposition 2.
- `uavDoubleIntegratorPlant`, `uavBoundary`, `uavA_isUnit`: intended-domain non-vacuity for the
  Section IV UAV double-integrator model.

## Source correspondence

- Eqs. (16a)–(16d): `StepTwoDecision`, `stepTwoDisturbance`, `stepTwoCost`,
  `IsStepTwoSDPFeasible`, `IsStepTwoSDPOptimal`.
- Example 1: `exampleLoosePlant`, `exampleLooseWeights`, `exampleLooseBoundary`,
  `exampleLoose_unique_stepTwo_feasible`, `exampleLoose_stepTwo_optimal`,
  `exampleLoose_stepTwo_feasible_and_strict_slack`, `exampleLoose_printed_values_infeasible`.
- Eq. (18): `stepTwoToRandomizedPolicy`, `randomizedCovTraj_stepTwoToRandomizedPolicy_eq`.
- Proposition 2 and Eqs. (19a)–(19e): `oneStep_sdp_strict_cost_reduction`,
  `oneStep_sdp_slack_reduction`, `proposition2_tight_when_no_control_mult_noise`,
  `proposition2_nonvacuous`.
- Section IV: `uavDoubleIntegratorPlant`, `uavBoundary`, `uavA_isUnit`.

## Formalization Notes

- `IsStepTwoSDPFeasible` requires `(dec.cov k.castSucc).PosDef` only for $k \in \{0, \dots, N-1\}$
  (where $\Sigma_k^{-1}$ appears in $K_k = L_k \Sigma_k^{-1}$), matching the manuscript; terminal
  covariance $\Sigma_N = \Sigma_{\mathrm{d}}$ is positive definite by `bdry.hCovd`.
- In Example 1, the paper's printed MOSEK output
  ($\mathbf{M}_0 = 0.149$, $L_0 = [-0.0181, -0.008]$) is not an exact solution to
  $\Sigma_1 = \Sigma_{\mathrm{d}}$ (`exampleLoose_printed_values_infeasible`). We formalize the
  unique exact rational solution (`exampleLooseOptimalL0`, `exampleLooseOptimalM0`) and prove its
  uniqueness, optimality under $R_0 = 10, Q_0 = 0.1 I_2$, and strict Schur-complement slack.
-/

public section

noncomputable section

open Matrix
open scoped MatrixOrder ComplexOrder

namespace Papers.arxiv_2210_01743

/-! ### Stage-2 Exact Covariance Steering SDP and Randomized Policy Realization -/

section StageTwoSDP

variable {n m M N : ℕ}

/-- Decision variables $(L_k, \Sigma_k, \mathbf{M}_k)$ of the stage-2 semidefinite program
(Eqs. (16a)–(16d)) with fixed feedforward controls $\bar{u}_k^\star$ and state
means $\mu_k^\star$. -/
@[ext]
structure StepTwoDecision (n m N : ℕ) where
  /-- Lifted feedback variables $L_k \in \mathbb{R}^{m \times n}$. -/
  L : Fin N → Matrix (Fin m) (Fin n) ℝ
  /-- State covariance sequence $\Sigma_0, \dots, \Sigma_N \in \mathbb{R}^{n \times n}$. -/
  cov : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ
  /-- Lifted control second-moment variables $\mathbf{M}_k \in \mathbb{R}^{m \times m}$. -/
  M : Fin N → Matrix (Fin m) (Fin m) ℝ

/-- Constant disturbance matrix $\mathbf{H}_k = W_k + \sum_{\ell=1}^M
(\bar{A}_{k,\ell} \mu_k^\star \mu_k^{\star\mathrm{T}} \bar{A}_{k,\ell}^{\mathrm{T}} +
\bar{B}_{k,\ell} \bar{u}_k^\star \bar{u}_k^{\star\mathrm{T}} \bar{B}_{k,\ell}^{\mathrm{T}})$
in Eqs. (16a)–(16d). -/
@[expose]
def stepTwoDisturbance (dyn : LinearStochasticDynamics n m M N)
    (μStar : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (uStar : Fin N → EuclideanSpace ℝ (Fin m)) (k : Fin N) :
    Matrix (Fin n) (Fin n) ℝ :=
  dyn.W k +
    (∑ l : Fin M,
      (dyn.aMult k l * vecOuter (μStar k.castSucc) * (dyn.aMult k l)ᵀ +
        dyn.bMult k l * vecOuter (uStar k) * (dyn.bMult k l)ᵀ))

/-- Stage-2 objective function
$\tilde{\mathcal{J}}(\{\mathbf{M}_k, \Sigma_k\}) = \sum_{k=0}^{N-1} \mathrm{tr}(R_k \mathbf{M}_k +
Q_k \Sigma_k)$. -/
@[expose]
def stepTwoCost (weights : QuadraticCostWeights n m N)
    (dec : StepTwoDecision n m N) : ℝ :=
  ∑ k : Fin N, ((weights.R k * dec.M k).trace + (weights.Q k * dec.cov k.castSucc).trace)

/-- Feasibility predicate for the stage-2 exact covariance steering SDP (Eqs. (16a)–(16d)). -/
@[expose]
def IsStepTwoSDPFeasible (dyn : LinearStochasticDynamics n m M N)
    (bdry : CovarianceBoundary n)
    (μStar : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (uStar : Fin N → EuclideanSpace ℝ (Fin m))
    (dec : StepTwoDecision n m N) : Prop :=
  dec.cov 0 = bdry.cov₀ ∧
    (∀ k : Fin N, (dec.cov k.castSucc).PosDef) ∧
    (∀ k : Fin N, dec.cov k.succ =
      liftedCovStep dyn k (dec.L k) (dec.cov k.castSucc) (dec.M k)
        (vecOuter (μStar k.castSucc)) (vecOuter (uStar k))) ∧
    (∀ k : Fin N,
      (Matrix.fromBlocks (dec.cov k.castSucc) (dec.L k)ᵀ (dec.L k) (dec.M k)).PosSemidef) ∧
    dec.cov (Fin.last N) = bdry.covd

/-- Optimality predicate for the stage-2 exact covariance steering SDP (Eqs. (16a)–(16d)). -/
@[expose]
def IsStepTwoSDPOptimal (dyn : LinearStochasticDynamics n m M N)
    (weights : QuadraticCostWeights n m N) (bdry : CovarianceBoundary n)
    (μStar : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (uStar : Fin N → EuclideanSpace ℝ (Fin m))
    (dec : StepTwoDecision n m N) : Prop :=
  IsStepTwoSDPFeasible dyn bdry μStar uStar dec ∧
    ∀ dec' : StepTwoDecision n m N, IsStepTwoSDPFeasible dyn bdry μStar uStar dec' →
      stepTwoCost weights dec ≤ stepTwoCost weights dec'

/-- Construct a randomized affine state-feedback policy (Eq. (18)) from any feasible stage-2 SDP
decision via $K_k = L_k \Sigma_k^{-1}$ and
$P_k = \mathbf{M}_k - L_k \Sigma_k^{-1} L_k^{\mathrm{T}} \succeq 0$. -/
@[expose]
def stepTwoToRandomizedPolicy
    {dyn : LinearStochasticDynamics n m M N} {bdry : CovarianceBoundary n}
    {μStar : Fin (N + 1) → EuclideanSpace ℝ (Fin n)}
    {uStar : Fin N → EuclideanSpace ℝ (Fin m)}
    {dec : StepTwoDecision n m N}
    (hfeas : IsStepTwoSDPFeasible dyn bdry μStar uStar dec) :
    RandomizedAffinePolicy n m N where
  uBar := uStar
  K k := dec.L k * (dec.cov k.castSucc)⁻¹
  P k := dec.M k - Matrix.quadOverLin (dec.L k)ᵀ (dec.cov k.castSucc)
  hP k := by
    rw [← Matrix.le_iff, ← fromBlocks_M_L_cov_posSemidef_iff (hfeas.2.1 k)]
    exact hfeas.2.2.2.1 k

/-- Realization of stage-2 SDP covariance trajectory by `stepTwoToRandomizedPolicy`: when
`μStar` is the mean trajectory of `uStar`, `randomizedCovTraj` matches `dec.cov` at every step
and achieves exact terminal covariance $\Sigma_N = \Sigma_{\mathrm{d}}$. -/
theorem randomizedCovTraj_stepTwoToRandomizedPolicy_eq
    {dyn : LinearStochasticDynamics n m M N} {bdry : CovarianceBoundary n}
    {μStar : Fin (N + 1) → EuclideanSpace ℝ (Fin n)}
    {uStar : Fin N → EuclideanSpace ℝ (Fin m)}
    (hμ_traj : μStar = meanTraj dyn bdry.μ₀ uStar)
    {dec : StepTwoDecision n m N}
    (hfeas : IsStepTwoSDPFeasible dyn bdry μStar uStar dec) :
    (∀ t : Fin (N + 1),
      randomizedCovTraj dyn bdry (stepTwoToRandomizedPolicy hfeas) t = dec.cov t) ∧
      randomizedCovTraj dyn bdry (stepTwoToRandomizedPolicy hfeas) (Fin.last N) = bdry.covd := by
  rcases hfeas with ⟨hcov0, hcovpos, hcovdyn, hLMI, hcovN⟩
  have htraj : ∀ t : Fin (N + 1),
      randomizedCovTraj dyn bdry
        (stepTwoToRandomizedPolicy ⟨hcov0, hcovpos, hcovdyn, hLMI, hcovN⟩) t =
        dec.cov t := by
    rintro ⟨t, ht⟩
    induction t with
    | zero => exact hcov0.symm
    | succ t ih =>
        let idx : Fin N := ⟨t, Nat.lt_of_succ_lt_succ ht⟩
        have hprev :
            randomizedCovTraj dyn bdry
              (stepTwoToRandomizedPolicy ⟨hcov0, hcovpos, hcovdyn, hLMI, hcovN⟩)
              idx.castSucc = dec.cov idx.castSucc := ih (Nat.lt_of_succ_lt ht)
        have hsymm : (dec.cov idx.castSucc).IsSymm := (hcovpos idx).isHermitian
        let Kk := dec.L idx * (dec.cov idx.castSucc)⁻¹
        let Pk := dec.M idx - Matrix.quadOverLin (dec.L idx)ᵀ (dec.cov idx.castSucc)
        have hL_eq : Kk * dec.cov idx.castSucc = dec.L idx :=
          mul_inv_mul_of_posDef (hcovpos idx) (dec.L idx)
        have hMP : Kk * dec.cov idx.castSucc * Kkᵀ + Pk = dec.M idx := by
          have hq : Kk * dec.cov idx.castSucc * Kkᵀ =
              Matrix.quadOverLin (dec.L idx)ᵀ (dec.cov idx.castSucc) := by
            calc
              Kk * dec.cov idx.castSucc * Kkᵀ =
                Matrix.quadOverLin (Kk * dec.cov idx.castSucc)ᵀ (dec.cov idx.castSucc) :=
                  (quadOverLin_mul_posDef (hcovpos idx) Kk).symm
              _ = Matrix.quadOverLin (dec.L idx)ᵀ (dec.cov idx.castSucc) := by rw [hL_eq]
          dsimp [Pk]
          rw [hq, add_sub_cancel]
        have hstep :
            randomizedCovStep dyn idx (μStar idx.castSucc) (dec.cov idx.castSucc)
              (uStar idx) Kk Pk =
            liftedCovStep dyn idx (dec.L idx) (dec.cov idx.castSucc) (dec.M idx)
              (vecOuter (μStar idx.castSucc)) (vecOuter (uStar idx)) := by
          simp only [randomizedCovStep, liftedCovStep_def]
          have h1 :
              (dyn.A idx + dyn.B idx * Kk) * dec.cov idx.castSucc *
                (dyn.A idx + dyn.B idx * Kk)ᵀ + dyn.B idx * Pk * (dyn.B idx)ᵀ =
              dyn.A idx * dec.cov idx.castSucc * (dyn.A idx)ᵀ +
                dyn.A idx * (dec.L idx)ᵀ * (dyn.B idx)ᵀ +
                dyn.B idx * dec.L idx * (dyn.A idx)ᵀ +
                dyn.B idx * dec.M idx * (dyn.B idx)ᵀ := by
            simp only [← hMP, ← hL_eq, Matrix.transpose_add, Matrix.transpose_mul, hsymm.eq,
              Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
            abel
          rw [h1, hMP]
        change randomizedCovStep dyn idx
          (meanTraj dyn bdry.μ₀ uStar idx.castSucc)
          (randomizedCovTraj dyn bdry
            (stepTwoToRandomizedPolicy ⟨hcov0, hcovpos, hcovdyn, hLMI, hcovN⟩)
            idx.castSucc)
          (uStar idx) Kk Pk = dec.cov idx.succ
        rw [← hμ_traj, hprev, hstep, ← hcovdyn idx]
  exact ⟨htraj, by rw [htraj (Fin.last N), hcovN]⟩

end StageTwoSDP

/-! ### Example 1: Loose Stage-2 LMI and Necessity of Randomized Policies -/

section LooseExample

/-- System matrix $A_0 = \begin{bmatrix} 1.04 & -0.22 \\ -0.07 & 1.341 \end{bmatrix}$ in
Example 1. -/
def exampleLooseA0 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 104 / 100
    | 0, 1 => -22 / 100
    | 1, 0 => -7 / 100
    | 1, 1 => 1341 / 1000

/-- Control matrix $B_0 = \begin{bmatrix} -0.5 \\ -0.38 \end{bmatrix}$ in Example 1. -/
def exampleLooseB0 : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ match i with
    | 0 => -50 / 100
    | 1 => -38 / 100

/-- State multiplicative noise matrix
$\bar{A}_{0,1} = \begin{bmatrix} -0.16 & -0.2 \\ -0.14 & 0.24 \end{bmatrix}$ in Example 1. -/
def exampleLooseAMult0 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -16 / 100
    | 0, 1 => -20 / 100
    | 1, 0 => -14 / 100
    | 1, 1 => 24 / 100

/-- Control multiplicative noise matrix
$\bar{B}_{0,1} = \begin{bmatrix} 0.26 \\ -0.16 \end{bmatrix}$ in Example 1. -/
def exampleLooseBMult0 : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ match i with
    | 0 => 26 / 100
    | 1 => -16 / 100

/-- Desired terminal covariance
$\Sigma_{\mathrm{d}} = \begin{bmatrix} 1.26 & -0.36 \\ -0.36 & 1.91 \end{bmatrix}$ in
Example 1. -/
def exampleLooseCovd : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 126 / 100
    | 0, 1 => -36 / 100
    | 1, 0 => -36 / 100
    | 1, 1 => 191 / 100

/-- `exampleLooseCovd` is positive definite. -/
lemma exampleLooseCovd_posDef : exampleLooseCovd.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [exampleLooseCovd]
  · have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx
      ext i; fin_cases i <;> simp [hall]
    have hquad : star x ⬝ᵥ (exampleLooseCovd *ᵥ x) =
        (126 / 100 : ℝ) * (x 0 - (36 / 126 : ℝ) * x 1) ^ 2 +
          (191 / 100 - 36 ^ 2 / (100 * 126) : ℝ) * (x 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, exampleLooseCovd,
        Matrix.of_apply]
      ring
    rw [hquad]
    rcases hx01 with h0 | h1
    · have : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero h0
      by_cases h1' : x 1 = 0
      · rw [h1']; norm_num; exact this
      · have : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero h1'
        nlinarith [sq_nonneg (x 0 - (36 / 126 : ℝ) * x 1)]
    · have : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x 0 - (36 / 126 : ℝ) * x 1)]

/-- Linear stochastic plant of Example 1 ($n=2, m=1, M=1, N=1$). -/
@[expose]
def exampleLoosePlant : LinearStochasticDynamics 2 1 1 1 where
  A _ := exampleLooseA0
  B _ := exampleLooseB0
  d _ := 0
  W _ := 0
  aMult _ _ := exampleLooseAMult0
  bMult _ _ := exampleLooseBMult0
  hW _ := Matrix.PosSemidef.zero

/-- Quadratic cost weights of Example 1 ($R_0 = 10.0$, $Q_0 = 0.1 I_2$). -/
@[expose]
def exampleLooseWeights : QuadraticCostWeights 2 1 1 where
  Q _ := (1 / 10 : ℝ) • 1
  R _ := (10 : ℝ) • 1
  hQ _ := Matrix.PosDef.one.posSemidef.smul (by norm_num)
  hR _ := Matrix.PosDef.one.smul (by norm_num)

/-- Boundary conditions of Example 1 ($\mu_0 = \mu_{\mathrm{d}} = 0$, $\Sigma_0 = I_2$). -/
@[expose]
def exampleLooseBoundary : CovarianceBoundary 2 where
  μ₀ := 0
  μd := 0
  cov₀ := 1
  covd := exampleLooseCovd
  hCov₀ := Matrix.PosDef.one
  hCovd := exampleLooseCovd_posDef

/-- Exact rational optimal feedback matrix $L_0^\star$ for Example 1. -/
@[expose]
def exampleLooseOptimalL0 : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ match j with
    | 0 => -28310145497 / 1102338260640
    | 1 => -1746984461 / 183723043440

/-- Exact rational optimal control second-moment matrix $\mathbf{M}_0^\star$ for Example 1. -/
@[expose]
def exampleLooseOptimalM0 : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 400451 / 3196944

/-- Explicit stage-2 decision for Example 1. -/
@[expose]
def exampleLooseOptimalDecision : StepTwoDecision 2 1 1 where
  L _ := exampleLooseOptimalL0
  cov t := match t with
    | 0 => 1
    | 1 => exampleLooseCovd
  M _ := exampleLooseOptimalM0

/-- **Uniqueness of stage-2 feasible variables in Example 1**: any feasible `(L₀, cov, M₀)` for
the covariance assignment equation $\Sigma_1 = \Sigma_{\mathrm{d}}$ in Example 1 must equal
`exampleLooseOptimalL0` and `exampleLooseOptimalM0`. -/
theorem exampleLoose_unique_stepTwo_feasible (dec : StepTwoDecision 2 1 1)
    (hcov0 : dec.cov 0 = 1)
    (hcov1 : dec.cov 1 = liftedCovStep exampleLoosePlant 0 (dec.L 0) (dec.cov 0) (dec.M 0) 0 0)
    (hcovd : dec.cov 1 = exampleLooseCovd) :
    dec.L 0 = exampleLooseOptimalL0 ∧ dec.M 0 = exampleLooseOptimalM0 := by
  have heq : liftedCovStep exampleLoosePlant 0 (dec.L 0) 1 (dec.M 0) 0 0 = exampleLooseCovd := by
    rw [← hcov0, ← hcov1, hcovd]
  have h00 := congr_fun (congr_fun heq 0) 0
  have h01 := congr_fun (congr_fun heq 0) 1
  have h11 := congr_fun (congr_fun heq 1) 1
  simp only [liftedCovStep_def, exampleLoosePlant, exampleLooseA0, exampleLooseB0,
    exampleLooseAMult0, exampleLooseBMult0, exampleLooseCovd, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.one_apply, Matrix.zero_apply, Matrix.of_apply,
    Fin.sum_univ_one, Fin.sum_univ_two] at h00 h01 h11
  norm_num at h00 h01 h11
  have hl0 : dec.L 0 0 0 = -28310145497 / 1102338260640 := by linarith
  have hl1 : dec.L 0 0 1 = -1746984461 / 183723043440 := by linarith
  have hm0 : dec.M 0 0 0 = 400451 / 3196944 := by linarith
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j <;> simp [exampleLooseOptimalL0, hl0, hl1]
  · ext i j; fin_cases i; fin_cases j; simp [exampleLooseOptimalM0, hm0]

/-- **Printed MOSEK values in Example 1 violate exact covariance assignment**: the manuscript's
reported solver values $\mathbf{M}_0 = 0.149$ and $L_0 = [-0.0181, -0.008]$ fail
$\Sigma_1 = \Sigma_{\mathrm{d}}$ with residual $72534 / 25000000 = 0.00290136$ in entry `(1, 1)`,
so no feasible stage-2 SDP decision realizes them. -/
theorem exampleLoose_printed_values_infeasible :
    let printedL0 : Matrix (Fin 1) (Fin 2) ℝ :=
      Matrix.of fun _ j ↦ match j with | 0 => -181 / 10000 | 1 => -8 / 1000
    let printedM0 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 149 / 1000
    liftedCovStep exampleLoosePlant 0 printedL0 1 printedM0 0 0 1 1 - exampleLooseCovd 1 1 =
        72534 / 25000000 ∧
      ¬ ∃ dec : StepTwoDecision 2 1 1,
        IsStepTwoSDPFeasible exampleLoosePlant exampleLooseBoundary (fun _ ↦ 0) (fun _ ↦ 0) dec ∧
          dec.L 0 = printedL0 ∧ dec.M 0 = printedM0 := by
  intro printedL0 printedM0
  have hres :
      liftedCovStep exampleLoosePlant 0 printedL0 1 printedM0 0 0 1 1 - exampleLooseCovd 1 1 =
        72534 / 25000000 := by
    simp only [liftedCovStep_def, exampleLoosePlant, exampleLooseA0, exampleLooseB0,
      exampleLooseAMult0, exampleLooseBMult0, exampleLooseCovd, printedL0, printedM0,
      Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Matrix.zero_apply, Matrix.of_apply, Fin.sum_univ_one, Fin.sum_univ_two]
    norm_num
  refine ⟨hres, ?_⟩
  rintro ⟨dec, ⟨hcov0, _, hcovdyn, _, hcovd⟩, hL, hM⟩
  have h1 : dec.cov 1 = liftedCovStep exampleLoosePlant 0 (dec.L 0) (dec.cov 0) (dec.M 0) 0 0 := by
    simpa [Fin.succ] using hcovdyn 0
  obtain ⟨_, hM_eq⟩ := exampleLoose_unique_stepTwo_feasible dec hcov0 h1 hcovd
  have h00 := congr_fun (congr_fun (hM.symm.trans hM_eq) 0) 0
  simp only [printedM0, exampleLooseOptimalM0, Matrix.of_apply] at h00
  norm_num at h00

/-- **Example 1**: `exampleLooseOptimalDecision` is feasible (and uniquely optimal) for the stage-2
SDP (Eqs. (16a)–(16d)), yet the Schur-complement LMI (Eq. (16d)) is strictly loose:
$\mathbf{M}_0 - L_0 \Sigma_0^{-1} L_0^{\mathrm{T}} > 0$. Consequently, no deterministic affine
state-feedback policy can steer $(\mu_0, \Sigma_0)$ to $(\mu_{\mathrm{d}}, \Sigma_{\mathrm{d}})$. -/
theorem exampleLoose_stepTwo_feasible_and_strict_slack :
    IsStepTwoSDPFeasible exampleLoosePlant exampleLooseBoundary (fun _ ↦ 0) (fun _ ↦ 0)
      exampleLooseOptimalDecision ∧
      0 < (exampleLooseOptimalDecision.M 0 -
        Matrix.quadOverLin (exampleLooseOptimalDecision.L 0)ᵀ
          (exampleLooseOptimalDecision.cov 0)) 0 0 ∧
      ¬ ∃ pol : AffineFeedbackPolicy 2 1 1,
        IsAffineExactFeasible exampleLoosePlant exampleLooseBoundary pol := by
  have hcov_eq :
      liftedCovStep exampleLoosePlant 0 exampleLooseOptimalL0 1 exampleLooseOptimalM0 0 0 =
        exampleLooseCovd := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      · simp only [liftedCovStep_def, exampleLoosePlant, exampleLooseA0, exampleLooseB0,
          exampleLooseAMult0, exampleLooseBMult0, exampleLooseOptimalL0, exampleLooseOptimalM0,
          exampleLooseCovd, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.one_apply, Matrix.zero_apply, Matrix.of_apply, Fin.sum_univ_one, Fin.sum_univ_two]
        norm_num
  have hslack_pos :
      0 < (exampleLooseOptimalM0 - Matrix.quadOverLin exampleLooseOptimalL0ᵀ 1) 0 0 := by
    simp only [Matrix.quadOverLin_def, inv_one, Matrix.mul_one,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
      exampleLooseOptimalM0, exampleLooseOptimalL0, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two]
    norm_num
  have hlmi :
      (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ)
        exampleLooseOptimalL0ᵀ exampleLooseOptimalL0 exampleLooseOptimalM0).PosSemidef := by
    rw [fromBlocks_M_L_cov_posSemidef_iff Matrix.PosDef.one, Matrix.le_iff,
      Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i j; fin_cases i; fin_cases j; simp
    · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, star_trivial]
      have hnonneg :
          0 ≤ (exampleLooseOptimalM0 - Matrix.quadOverLin exampleLooseOptimalL0ᵀ 1) 0 0 :=
        le_of_lt hslack_pos
      nlinarith [sq_nonneg (x 0)]
  refine ⟨⟨rfl, ?_, ?_, ?_, rfl⟩, hslack_pos, ?_⟩
  · intro k; fin_cases k
    exact Matrix.PosDef.one
  · intro k; fin_cases k
    simpa [exampleLooseOptimalDecision] using hcov_eq.symm
  · intro k; fin_cases k
    simpa [exampleLooseOptimalDecision] using hlmi
  · rintro ⟨pol, hμ_end, hcov_end⟩
    have hu0 : pol.uBar 0 = 0 := by
      have hμ1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp) hμ_end
      have h0 := congr_fun hμ1 0
      simp only [Fin.last, meanTraj, meanTrajAux, meanStep_def, exampleLooseBoundary,
        exampleLoosePlant, exampleLooseA0, exampleLooseB0, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, PiLp.add_apply, PiLp.zero_apply,
        Matrix.of_apply] at h0
      norm_num at h0
      ext i; fin_cases i
      exact h0
    let dec : StepTwoDecision 2 1 1 :=
      { L := fun k ↦ pol.K k * covTraj exampleLoosePlant exampleLooseBoundary pol k.castSucc
        cov := covTraj exampleLoosePlant exampleLooseBoundary pol
        M := fun k ↦ pol.K k * covTraj exampleLoosePlant exampleLooseBoundary pol k.castSucc *
          (pol.K k)ᵀ }
    have hdec_cov1 : dec.cov 1 =
        liftedCovStep exampleLoosePlant 0 (dec.L 0) (dec.cov 0) (dec.M 0) 0 0 := by
      have hstep := liftedCovStep_eq_covStep exampleLoosePlant 0 0 1 Matrix.isSymm_one 0 (pol.K 0)
      have hcov0 :
          covTraj exampleLoosePlant exampleLooseBoundary pol (0 : Fin 1).castSucc = 1 := rfl
      have hμ0 :
          meanTraj exampleLoosePlant exampleLooseBoundary.μ₀ pol.uBar (0 : Fin 1).castSucc = 0 :=
        rfl
      have h1 : covTraj exampleLoosePlant exampleLooseBoundary pol 1 =
          covTraj exampleLoosePlant exampleLooseBoundary pol (0 : Fin 1).succ := rfl
      dsimp only [dec]
      rw [h1, covTraj_succ, hμ0, hcov0, hu0, ← hstep]
      simp [Matrix.mul_one, exampleLooseBoundary]
    obtain ⟨hL_eq, hM_eq⟩ :=
      exampleLoose_unique_stepTwo_feasible dec rfl hdec_cov1 hcov_end
    have hzero_slack :
        (dec.M 0 - Matrix.quadOverLin (dec.L 0)ᵀ (dec.cov 0)) 0 0 = 0 := by
      dsimp only [dec, exampleLooseBoundary]
      simp [Matrix.quadOverLin_def]
    rw [hL_eq, hM_eq] at hzero_slack
    exact absurd hzero_slack (ne_of_gt hslack_pos)

/-- `exampleLooseOptimalDecision` is uniquely optimal for the stage-2 SDP
(Eqs. (16a)–(16d)) of Example 1 with $R_0 = 10$ and $Q_0 = 0.1 I_2$. -/
theorem exampleLoose_stepTwo_optimal :
    IsStepTwoSDPOptimal exampleLoosePlant exampleLooseWeights exampleLooseBoundary
      (fun _ ↦ 0) (fun _ ↦ 0) exampleLooseOptimalDecision := by
  refine ⟨exampleLoose_stepTwo_feasible_and_strict_slack.1, fun dec' hfeas' ↦ ?_⟩
  rcases hfeas' with ⟨hcov0', _, hcovdyn', _, hcovd'⟩
  have h1' : dec'.cov 1 =
      liftedCovStep exampleLoosePlant 0 (dec'.L 0) (dec'.cov 0) (dec'.M 0) 0 0 := by
    simpa [Fin.succ] using hcovdyn' 0
  obtain ⟨_, hM'⟩ := exampleLoose_unique_stepTwo_feasible dec' hcov0' h1' hcovd'
  simp only [stepTwoCost, Fin.sum_univ_one, Fin.castSucc_zero, exampleLooseOptimalDecision,
    hcov0', hM', exampleLooseBoundary]
  exact le_rfl

end LooseExample

/-! ### Strict One-Step Slack Elimination and Proposition 2 -/

section Proposition2

/-- Split a sum over `Fin k` at a cutoff `r ≤ k` into `Fin r` (via `Fin.castLE`) and the tail
`¬ i.1 < r`. -/
private lemma sum_fin_split {r k : ℕ} (h : r ≤ k) (f : Fin k → ℝ) :
    ∑ i : Fin k, f i =
      (∑ i : Fin r, f (Fin.castLE h i)) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬ i.1 < r), f i := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ i.1 < r) f]; congr 1
  exact (Finset.sum_nbij (fun i : Fin r ↦ Fin.castLE h i) (fun _ _ ↦ by simp [Fin.castLE])
    (fun _ _ _ _ eq ↦ Fin.ext (by simpa [Fin.castLE] using congr_arg Fin.val eq))
    (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)).symm

/-- Spectral trace maximization bound: if $A \succeq 0$ and $X X^{\mathrm{T}} \preceq A$, then
$\mathrm{tr}(X) \le \mathrm{tr}(A^{1/2})$, with equality only when $X = A^{1/2}$. -/
private lemma trace_le_trace_sqrt_of_mul_transpose_le {r : ℕ}
    {A X : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosSemidef) (hX : X * Xᵀ ≤ A) :
    X.trace ≤ (CFC.sqrt A).trace ∧ (X.trace = (CFC.sqrt A).trace → X = CFC.sqrt A) := by
  have hAh : A.IsHermitian := hA.isHermitian
  let U : Matrix (Fin r) (Fin r) ℝ := (hAh.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
  let lam : Fin r → ℝ := hAh.eigenvalues
  have hlam : ∀ i, 0 ≤ lam i := hA.eigenvalues_nonneg
  have hUTU : Uᵀ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hAh.eigenvectorUnitary.prop
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hUUT : U * Uᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hAh.eigenvectorUnitary.prop
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hA_eq : A = U * Matrix.diagonal lam * Uᵀ := by
    have hspec := hAh.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at hspec
    simpa [U, lam, RCLike.ofReal_real_eq_id, Function.comp_def] using hspec
  let Sdiag : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal (fun i ↦ Real.sqrt (lam i))
  let S : Matrix (Fin r) (Fin r) ℝ := U * Sdiag * Uᵀ
  have hS_psd : S.PosSemidef := by
    have h := (Matrix.posSemidef_diagonal_iff.mpr fun i ↦ Real.sqrt_nonneg (lam i))
      |>.conjTranspose_mul_mul_same Uᵀ
    simpa [S, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hSdiag_sq : Sdiag * Sdiag = Matrix.diagonal lam := by
    ext i j; simp only [Sdiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs <;> simp [Real.mul_self_sqrt (hlam i)]
  have hS_sq : S * S = A := by
    calc
      S * S = U * Sdiag * (Uᵀ * U) * Sdiag * Uᵀ := by simp only [S, Matrix.mul_assoc]
      _ = U * (Sdiag * Sdiag) * Uᵀ := by rw [hUTU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = A := by rw [hSdiag_sq, hA_eq]
  have hsqrt_eq : CFC.sqrt A = S := (CFC.sqrt_eq_iff A S hA.nonneg hS_psd.nonneg).mpr hS_sq
  have hsqrt_tr : (CFC.sqrt A).trace = ∑ i : Fin r, Real.sqrt (lam i) := by
    rw [hsqrt_eq, Matrix.trace_mul_cycle U Sdiag Uᵀ, hUTU, Matrix.one_mul]
    simp [Sdiag, Matrix.trace_diagonal]
  let B : Matrix (Fin r) (Fin r) ℝ := Uᵀ * X * U
  have hB_tr : B.trace = X.trace := by rw [Matrix.trace_mul_cycle Uᵀ X U, hUUT, Matrix.one_mul]
  have hBBT_eq : B * Bᵀ = Uᵀ * (X * Xᵀ) * U := by
    simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᵀ, hUUT, Matrix.one_mul]
  have hU_A_U : Uᵀ * A * U = Matrix.diagonal lam := by
    rw [hA_eq]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U, hUTU, Matrix.one_mul, Matrix.mul_one]
  have hdiff_psd : (Matrix.diagonal lam - B * Bᵀ).PosSemidef := by
    have hconj := (Matrix.le_iff.mp hX).conjTranspose_mul_mul_same U
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
      hU_A_U, ← hBBT_eq] at hconj
  have hrow_sq : ∀ i : Fin r, ∑ j : Fin r, (B i j) ^ 2 ≤ lam i := fun i ↦ by
    have hdiag := hdiff_psd.diag_nonneg (i := i)
    simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.mul_apply,
      Matrix.transpose_apply] at hdiag
    have hsq : ∑ j : Fin r, (B i j) ^ 2 = ∑ j : Fin r, B i j * B i j :=
      Finset.sum_congr rfl fun j _ ↦ sq (B i j)
    linarith
  have hBii_le : ∀ i : Fin r, B i i ≤ Real.sqrt (lam i) := fun i ↦
    (le_abs_self _).trans <| (Real.sqrt_sq_eq_abs _).symm.trans_le <| Real.sqrt_le_sqrt <|
      (Finset.single_le_sum (f := fun j ↦ (B i j) ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans (hrow_sq i)
  refine ⟨by rw [← hB_tr, hsqrt_tr]; exact Finset.sum_le_sum fun i _ ↦ hBii_le i,
    fun htr_eq ↦ ?_⟩
  have hBii_eq : ∀ i : Fin r, B i i = Real.sqrt (lam i) := fun i ↦
    (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hBii_le j)).mp
      (by rw [← hsqrt_tr, ← htr_eq, ← hB_tr]; rfl) i (Finset.mem_univ i)
  have hB_eq : B = Sdiag := by
    ext i j; by_cases hij : i = j
    · subst hij; simp only [Sdiag, Matrix.diagonal_apply_eq, hBii_eq]
    · simp only [Sdiag, Matrix.diagonal_apply_ne _ hij]
      have hBii_sq : (B i i) ^ 2 = lam i := by rw [hBii_eq i, Real.sq_sqrt (hlam i)]
      have hpair : (B i i) ^ 2 + (B i j) ^ 2 ≤ ∑ k : Fin r, (B i k) ^ 2 := by
        simpa [Finset.sum_pair hij] using Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ ({i, j} : Finset (Fin r))) (fun k _ _ ↦ sq_nonneg (B i k))
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith [hrow_sq i]) (sq_nonneg _))
  calc
    X = (U * Uᵀ) * X * (U * Uᵀ) := by rw [hUUT, Matrix.one_mul, Matrix.mul_one]
    _ = U * B * Uᵀ := by simp only [B, Matrix.mul_assoc]
    _ = CFC.sqrt A := by rw [hB_eq, hsqrt_eq]

/-- Real full singular-value decomposition via `TauCeti.Analysis.InnerProductSpace.SingularValues`:
for any $Y \in \mathbb{R}^{n \times m}$ there exist orthogonal $U \in \mathrm{O}(n)$,
$V \in \mathrm{O}(m)$, rank $r \le \min(n, m)$, and singular values $s : \mathbb{N} \to \mathbb{R}$
with $0 < s(k) \iff k < r$ and $Y = U \Sigma V^{\mathrm{T}}$. -/
private lemma exists_real_fullSVD {n m : ℕ} (Y : Matrix (Fin n) (Fin m) ℝ) :
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin m) (Fin m) ℝ) (s : ℕ → ℝ) (r : ℕ),
      U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ V * Vᵀ = 1 ∧ Vᵀ * V = 1 ∧ r ≤ n ∧ r ≤ m ∧
      (∀ k : ℕ, 0 < s k ↔ k < r) ∧ (∀ k : ℕ, s k = 0 ↔ r ≤ k) ∧
      Y = U * (Matrix.of fun (i : Fin n) (j : Fin m) ↦
        if (i : ℕ) = j then s j else 0) * Vᵀ := by
  let e := EuclideanSpace.basisFun (Fin m) ℝ; let f := EuclideanSpace.basisFun (Fin n) ℝ
  let T : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin Y
  obtain ⟨Uiso, Viso, hT⟩ := T.exists_linearIsometryEquiv_eq_comp_toLin_comp e f
  let Sig : Matrix (Fin n) (Fin m) ℝ :=
    Matrix.of fun (i : Fin n) (j : Fin m) ↦ if (i : ℕ) = j then T.singularValues j else 0
  let U : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix f.toBasis f.toBasis (Uiso : _ →ₗ[ℝ] _)
  let W : Matrix (Fin m) (Fin m) ℝ := LinearMap.toMatrix e.toBasis e.toBasis (Viso : _ →ₗ[ℝ] _)
  have horth : ∀ {k : ℕ} (Iso : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)),
      let b := EuclideanSpace.basisFun (Fin k) ℝ
      let M := LinearMap.toMatrix b.toBasis b.toBasis (Iso : _ →ₗ[ℝ] _)
      Mᵀ * M = 1 ∧ M * Mᵀ = 1 := fun {k} Iso ↦ by
    dsimp only
    let b := EuclideanSpace.basisFun (Fin k) ℝ
    let M := LinearMap.toMatrix b.toBasis b.toBasis (Iso : _ →ₗ[ℝ] _)
    have hMTM : Mᵀ * M = 1 := by
      ext a c
      simp only [Matrix.mul_apply, Matrix.transpose_apply, M, LinearMap.toMatrix_apply,
        Matrix.one_apply, b, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_repr]
      have hsum : ∑ x : Fin k, (Iso (b a)).ofLp x * (Iso (b c)).ofLp x =
          @inner ℝ _ _ (Iso (b c)) (Iso (b a)) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      change ∑ x : Fin k, (Iso (b a)).ofLp x * (Iso (b c)).ofLp x = if a = c then 1 else 0
      rw [hsum, Iso.inner_map_map, orthonormal_iff_ite.mp b.orthonormal]; simp [eq_comm]
    exact ⟨hMTM, mul_eq_one_comm.mp hMTM⟩
  obtain ⟨hUTU, hUUT⟩ := horth Uiso; obtain ⟨hWTW, hWWT⟩ := horth Viso
  have hY_eq : Y = U * Sig * W := by
    have hT_toMat : LinearMap.toMatrix e.toBasis f.toBasis T = Y := by
      simp only [T, Matrix.toEuclideanLin_eq_toLin_orthonormal, e, f, LinearMap.toMatrix_toLin]
    have hcomp := congr_arg (LinearMap.toMatrix e.toBasis f.toBasis) hT
    rw [hT_toMat, LinearMap.toMatrix_comp e.toBasis f.toBasis f.toBasis,
      LinearMap.toMatrix_comp e.toBasis e.toBasis f.toBasis, LinearMap.toMatrix_toLin] at hcomp
    simpa [U, W, Sig, Matrix.mul_assoc] using hcomp
  refine ⟨U, Wᵀ, fun k ↦ T.singularValues k, Module.finrank ℝ (LinearMap.range T),
    hUUT, hUTU, by simpa using hWTW, by simpa using hWWT,
    by simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le (LinearMap.range T),
    by simpa [finrank_euclideanSpace_fin] using LinearMap.finrank_range_le T,
    fun _ ↦ T.singularValues_pos_iff_lt_finrank_range,
    fun _ ↦ T.singularValues_eq_zero_iff_le_finrank_range, by simpa [Sig] using hY_eq⟩

/-- Whitened one-step strict cost reduction: given $Y_t \in \mathbb{R}^{n \times m}$,
$K_t \in \mathbb{R}^{m \times n}$, and nonzero $\Delta_t \succeq 0$, constructs
$K_1 \in \mathbb{R}^{m \times n}$ matching
$(I + Y_t K_1)(I + Y_t K_1)^{\mathrm{T}} = (I + Y_t K_t)(I + Y_t K_t)^{\mathrm{T}} +
Y_t \Delta_t Y_t^{\mathrm{T}}$ with strictly smaller trace cost
$\mathrm{tr}(K_1 K_1^{\mathrm{T}}) < \mathrm{tr}(K_t K_t^{\mathrm{T}}) + \mathrm{tr}(\Delta_t)$. -/
private lemma whitened_oneStep_strict_reduction {n m : ℕ}
    (Yt : Matrix (Fin n) (Fin m) ℝ) (Kt : Matrix (Fin m) (Fin n) ℝ)
    {Δt : Matrix (Fin m) (Fin m) ℝ} (hΔt : Δt.PosSemidef) (hΔt_ne : Δt ≠ 0) :
    ∃ K₁ : Matrix (Fin m) (Fin n) ℝ,
      (1 + Yt * K₁) * (1 + Yt * K₁)ᵀ =
        (1 + Yt * Kt) * (1 + Yt * Kt)ᵀ + Yt * Δt * Ytᵀ ∧
      (K₁ * K₁ᵀ).trace < (Kt * Ktᵀ).trace + Δt.trace := by
  obtain ⟨U, V, s, r, hUUT, hUTU, hVVT, hVTV, hr_n, hr_m, hs_pos, hs_zero, hYt⟩ :=
    exists_real_fullSVD Yt
  let Sig : Matrix (Fin n) (Fin m) ℝ :=
    Matrix.of fun (i : Fin n) (j : Fin m) ↦ if (i : ℕ) = j then s j else 0
  let Khat : Matrix (Fin m) (Fin n) ℝ := Vᵀ * Kt * U
  let Δhat : Matrix (Fin m) (Fin m) ℝ := Vᵀ * Δt * V
  have hΔhat_psd : Δhat.PosSemidef := by
    simpa [Δhat, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hΔt.conjTranspose_mul_mul_same V
  have hΔhat_ne : Δhat ≠ 0 := fun h0 ↦ hΔt_ne <| by
    have h1 : Δt = (V * Vᵀ) * Δt * (V * Vᵀ) := by rw [hVVT, Matrix.one_mul, Matrix.mul_one]
    rw [h1, show (V * Vᵀ) * Δt * (V * Vᵀ) = V * Δhat * Vᵀ by simp only [Δhat, Matrix.mul_assoc],
      h0, Matrix.mul_zero, Matrix.zero_mul]
  let d : Fin r → ℝ := fun i ↦ s i.1
  have hd_ne : ∀ i : Fin r, d i ≠ 0 := fun i ↦ ((hs_pos i.1).mpr i.2).ne'
  let Dmat : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal d
  let Dinv : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal (fun i ↦ (d i)⁻¹)
  let Cmat : Matrix (Fin r) (Fin r) ℝ := Dinv * Dinv
  have hDDinv : Dmat * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
    exact mul_inv_cancel₀ (hd_ne i)
  have hDinvD : Dinv * Dmat = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
    exact inv_mul_cancel₀ (hd_ne i)
  have hDsqC : (Dmat * Dmat) * Cmat = 1 := by
    simp only [Cmat, Matrix.mul_assoc]; rw [← Matrix.mul_assoc Dmat Dinv, hDDinv, Matrix.one_mul,
      hDDinv]
  have hCDsq : Cmat * (Dmat * Dmat) = 1 := by
    simp only [Cmat, Matrix.mul_assoc]; rw [← Matrix.mul_assoc Dinv Dmat, hDinvD, Matrix.one_mul,
      hDinvD]
  have hDmatT : Dmatᵀ = Dmat := Matrix.diagonal_transpose d
  have hDinvT : Dinvᵀ = Dinv := Matrix.diagonal_transpose _
  have hCmatT : Cmatᵀ = Cmat := by simp [Cmat, Matrix.transpose_mul, hDinvT]
  let K11 : Matrix (Fin r) (Fin r) ℝ := Khat.submatrix (Fin.castLE hr_m) (Fin.castLE hr_n)
  let Δ11 : Matrix (Fin r) (Fin r) ℝ := Δhat.submatrix (Fin.castLE hr_m) (Fin.castLE hr_m)
  have hΔ11_psd : Δ11.PosSemidef := hΔhat_psd.submatrix (Fin.castLE hr_m)
  let X0 : Matrix (Fin r) (Fin r) ℝ := 1 + Dmat * K11
  let S : Matrix (Fin r) (Fin r) ℝ := X0 * X0ᵀ + Dmat * Δ11 * Dmat
  have hS_psd : S.PosSemidef := Matrix.PosSemidef.add
    (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose X0)
    (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hDmatT] using
      hΔ11_psd.conjTranspose_mul_mul_same Dmat)
  let A : Matrix (Fin r) (Fin r) ℝ := Cmat * S * Cmat
  have hA_psd : A.PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hCmatT] using
      hS_psd.conjTranspose_mul_mul_same Cmat
  let Xstar : Matrix (Fin r) (Fin r) ℝ := Dmat * Dmat * CFC.sqrt A
  have hsqrtA_symm : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (CFC.sqrt_nonneg A).isHermitian.eq
  have hXstar_sq : Xstar * Xstarᵀ = S := by
    have hsqA : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA_psd.nonneg
    calc Xstar * Xstarᵀ = Dmat * Dmat * (CFC.sqrt A * CFC.sqrt A) * (Dmat * Dmat) := by
          simp only [Xstar, Matrix.transpose_mul, hDmatT, hsqrtA_symm, Matrix.mul_assoc]
      _ = ((Dmat * Dmat) * Cmat) * S * (Cmat * (Dmat * Dmat)) := by
          rw [hsqA]; simp only [A, Matrix.mul_assoc]
      _ = S := by rw [hDsqC, hCDsq, Matrix.one_mul, Matrix.mul_one]
  let K11star : Matrix (Fin r) (Fin r) ℝ := Dinv * (Xstar - 1)
  have h1_add_DKstar : 1 + Dmat * K11star = Xstar := by
    simp only [K11star, ← Matrix.mul_assoc, hDDinv, Matrix.one_mul]; abel
  have hK11_eq : K11 = Dinv * (X0 - 1) := by
    simp only [X0, add_sub_cancel_left, ← Matrix.mul_assoc, hDinvD, Matrix.one_mul]
  let KhatStar : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦
    if hi : i.1 < r then
      if hj : j.1 < r then K11star ⟨i.1, hi⟩ ⟨j.1, hj⟩ else Khat i j
    else 0
  have hSig_mul : ∀ {p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ) (a : Fin n) (b : Fin p),
      (Sig * M) a b =
        if ha : a.1 < r then d ⟨a.1, ha⟩ * M ⟨a.1, lt_of_lt_of_le ha hr_m⟩ b else 0 := by
    intro p M a b; simp only [Matrix.mul_apply, Sig, Matrix.of_apply]
    by_cases ha : a.1 < r
    · simp only [ha, ↓reduceDIte]
      let ka : Fin m := ⟨a.1, lt_of_lt_of_le ha hr_m⟩
      rw [Finset.sum_eq_single ka]
      · simp [ka, d]
      · intro k _ hkne; simp [show (a : ℕ) ≠ (k : ℕ) from fun h ↦ hkne (Fin.ext h.symm)]
      · intro hnot; exact absurd (Finset.mem_univ ka) hnot
    · simp only [ha, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with hval
      · simp [show s k.1 = 0 from (hs_zero k.1).mpr (by omega)]
      · simp
  have hSigΔSig : ∀ a b : Fin n,
      (Sig * Δhat * Sigᵀ) a b =
        if ha : a.1 < r then
          if hb : b.1 < r then (Dmat * Δ11 * Dmat) ⟨a.1, ha⟩ ⟨b.1, hb⟩ else 0
        else 0 := fun a b ↦ by
    rw [Matrix.mul_assoc, hSig_mul]
    by_cases ha : a.1 < r
    · simp only [ha, ↓reduceDIte]
      have hcol : (Δhat * Sigᵀ) ⟨a.1, lt_of_lt_of_le ha hr_m⟩ b =
          (Sig * Δhatᵀ) b ⟨a.1, lt_of_lt_of_le ha hr_m⟩ := by
        change (Δhat * Sigᵀ)ᵀ b _ = _; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [hcol, hSig_mul]
      by_cases hb : b.1 < r
      · simp only [hb, ↓reduceDIte, Matrix.transpose_apply, Dmat, Δ11, Matrix.diagonal_mul,
          Matrix.mul_diagonal, Matrix.submatrix_apply, Fin.castLE]; ring
      · simp [hb]
    · simp [ha]
  have hhead : ∀ (M : Matrix (Fin m) (Fin n) ℝ) (M11 : Matrix (Fin r) (Fin r) ℝ),
      (∀ i j : Fin r, M (Fin.castLE hr_m i) (Fin.castLE hr_n j) = M11 i j) →
      ∀ (x : Fin n) (c : Fin r),
        ((1 : Matrix (Fin n) (Fin n) ℝ) + Sig * M) x (Fin.castLE hr_n c) =
          if hx : x.1 < r then (1 + Dmat * M11) ⟨x.1, hx⟩ c else 0 := fun M M11 hM x c ↦ by
    rw [Matrix.add_apply, Matrix.one_apply, hSig_mul]
    by_cases hx : x.1 < r
    · simp only [hx, ↓reduceDIte]
      have hMx : M ⟨x.1, lt_of_lt_of_le hx hr_m⟩ (Fin.castLE hr_n c) = M11 ⟨x.1, hx⟩ c :=
        hM ⟨x.1, hx⟩ c
      have hiff : x = Fin.castLE hr_n c ↔ (⟨x.1, hx⟩ : Fin r) = c :=
        ⟨fun h ↦ Fin.ext (by simpa [Fin.castLE] using congr_arg Fin.val h),
         fun h ↦ Fin.ext (by simpa [Fin.castLE] using congr_arg Fin.val h)⟩
      simp [hMx, hiff, Dmat, Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_mul]
    · simp [hx, show x ≠ Fin.castLE hr_n c from fun h ↦ hx ((congr_arg Fin.val h).symm ▸ c.2)]
  have hPhat_eq :
      (1 + Sig * KhatStar) * (1 + Sig * KhatStar)ᵀ =
        (1 + Sig * Khat) * (1 + Sig * Khat)ᵀ + Sig * Δhat * Sigᵀ := by
    ext a b
    let Lstar : Matrix (Fin n) (Fin n) ℝ := 1 + Sig * KhatStar
    let Lorig : Matrix (Fin n) (Fin n) ℝ := 1 + Sig * Khat
    have htail : ∀ (x c : Fin n), ¬ c.1 < r → Lstar x c = Lorig x c := fun x c hc ↦ by
      simp only [Lstar, Lorig, Matrix.add_apply, hSig_mul]; congr 1
      split_ifs with hx <;> simp [KhatStar, hx, hc]
    have htail_sum :
        ∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ ¬ c.1 < r), Lstar a c * Lstar b c =
          ∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ ¬ c.1 < r), Lorig a c * Lorig b c :=
      Finset.sum_congr rfl fun c hc ↦ by
        rw [htail a c (Finset.mem_filter.mp hc).2, htail b c (Finset.mem_filter.mp hc).2]
    have hhead_star := hhead KhatStar K11star (fun i j ↦ by simp [KhatStar, Fin.castLE, i.2, j.2])
    have hhead_orig := hhead Khat K11 (fun _ _ ↦ rfl)
    change (Lstar * Lstarᵀ) a b = (Lorig * Lorigᵀ + Sig * Δhat * Sigᵀ) a b
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]; simp only [Matrix.transpose_apply]
    rw [sum_fin_split hr_n (fun c ↦ Lstar a c * Lstar b c),
      sum_fin_split hr_n (fun c ↦ Lorig a c * Lorig b c), htail_sum, hSigΔSig a b]
    by_cases ha : a.1 < r <;> by_cases hb : b.1 < r
    · simp only [ha, hb, ↓reduceDIte, Lstar, Lorig, hhead_star, hhead_orig, h1_add_DKstar]
      have h1 : ∑ c : Fin r, Xstar ⟨a.1, ha⟩ c * Xstar ⟨b.1, hb⟩ c =
          (Xstar * Xstarᵀ) ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by simp [Matrix.mul_apply, Matrix.transpose_apply]
      have h2 : ∑ c : Fin r, X0 ⟨a.1, ha⟩ c * X0 ⟨b.1, hb⟩ c =
          (X0 * X0ᵀ) ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by simp [Matrix.mul_apply, Matrix.transpose_apply]
      change (∑ c : Fin r, Xstar ⟨a.1, ha⟩ c * Xstar ⟨b.1, hb⟩ c) + _ =
        (∑ c : Fin r, X0 ⟨a.1, ha⟩ c * X0 ⟨b.1, hb⟩ c) + _ + _
      rw [h1, hXstar_sq, h2]; simp only [S, Matrix.add_apply]; ring
    all_goals simp [ha, hb, Lstar, Lorig, hhead_star, hhead_orig]
  have hblock_trace :
      ((K11 * K11ᵀ).trace + Δ11.trace) - (K11star * K11starᵀ).trace =
        2 * ((CFC.sqrt A).trace - (Cmat * X0).trace) := by
    have htr_sym : ∀ M : Matrix (Fin r) (Fin r) ℝ, (Cmat * Mᵀ).trace = (Cmat * M).trace := fun M ↦
      (Matrix.trace_transpose _).symm.trans <| by
        simpa [Matrix.transpose_mul, hCmatT] using Matrix.trace_mul_comm M Cmat
    have hK11_tr : K11 * K11ᵀ + Δ11 = Dinv * (S - X0 - X0ᵀ + 1) * Dinv := by
      have hΔ11_rw : Δ11 = Dinv * (Dmat * Δ11 * Dmat) * Dinv := by
        have h : Δ11 = (Dinv * Dmat) * Δ11 * (Dmat * Dinv) := by
          rw [hDinvD, hDDinv, Matrix.one_mul, Matrix.mul_one]
        simpa only [Matrix.mul_assoc] using h
      rw [hK11_eq]; nth_rw 1 [hΔ11_rw]
      simp only [S, Matrix.transpose_mul, Matrix.transpose_sub, hDinvT, Matrix.mul_add,
        Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]; abel
    have hK11star_tr : K11star * K11starᵀ = Dinv * (S - Xstar - Xstarᵀ + 1) * Dinv := by
      rw [← hXstar_sq]
      simp only [K11star, Matrix.transpose_mul, Matrix.transpose_sub, hDinvT, Matrix.mul_sub,
        Matrix.sub_mul, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
    have hCXstar : Cmat * Xstar = CFC.sqrt A := by
      simp only [Xstar, ← Matrix.mul_assoc, hCDsq, Matrix.one_mul]
    rw [← Matrix.trace_add, ← Matrix.trace_sub, hK11_tr, hK11star_tr,
      show Dinv * (S - X0 - X0ᵀ + 1) * Dinv - Dinv * (S - Xstar - Xstarᵀ + 1) * Dinv =
        Dinv * (Xstar + Xstarᵀ - X0 - X0ᵀ) * Dinv by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]; abel,
      show (Dinv * (Xstar + Xstarᵀ - X0 - X0ᵀ) * Dinv).trace =
        (Cmat * (Xstar + Xstarᵀ - X0 - X0ᵀ)).trace by
          simpa [Cmat, Matrix.mul_assoc] using
            Matrix.trace_mul_cycle Dinv (Xstar + Xstarᵀ - X0 - X0ᵀ) Dinv]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
      htr_sym Xstar, htr_sym X0, hCXstar]; ring
  have htr_frob : ∀ M : Matrix (Fin m) (Fin n) ℝ,
      (M * Mᵀ).trace = ∑ i : Fin m, ∑ j : Fin n, (M i j) ^ 2 := fun M ↦ by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (M i j)).symm
  have hKhat_tr :
      (Khat * Khatᵀ).trace = (K11 * K11ᵀ).trace +
        (∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < r),
          (Khat (Fin.castLE hr_m i) j) ^ 2) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ i.1 < r), ∑ j : Fin n, (Khat i j) ^ 2) := by
    rw [htr_frob Khat, sum_fin_split hr_m]; congr 1
    simp_rw [sum_fin_split hr_n (fun j ↦ (Khat (Fin.castLE hr_m _) j) ^ 2), Finset.sum_add_distrib]
    congr 1; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      K11, Matrix.submatrix_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ sq _
  have hKhatStar_tr :
      (KhatStar * KhatStarᵀ).trace = (K11star * K11starᵀ).trace +
        ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < r),
          (Khat (Fin.castLE hr_m i) j) ^ 2 := by
    have hzero_tail : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ i.1 < r),
        ∑ j : Fin n, (KhatStar i j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [KhatStar, (Finset.mem_filter.mp hi).2]
    rw [htr_frob KhatStar, sum_fin_split hr_m, hzero_tail, add_zero]
    simp_rw [sum_fin_split hr_n (fun j ↦ (KhatStar (Fin.castLE hr_m _) j) ^ 2),
      Finset.sum_add_distrib]; congr 1
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp [KhatStar, Fin.castLE, i.2, j.2, sq]
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ by
        simp [KhatStar, Fin.castLE, i.2, (Finset.mem_filter.mp hj).2]
  have hΔhat_tr :
      Δhat.trace =
        Δ11.trace + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ i.1 < r), Δhat i i := by
    simp only [Matrix.trace, Matrix.diag_apply]; rw [sum_fin_split hr_m (fun i ↦ Δhat i i)]; rfl
  have hCX0_le : (Cmat * X0) * (Cmat * X0)ᵀ ≤ A := by
    rw [Matrix.le_iff]
    have hCD : Cmat * Dmat = Dinv := by simp only [Cmat, Matrix.mul_assoc, hDinvD, Matrix.mul_one]
    have hDC : Dmat * Cmat = Dinv := by simp only [Cmat, ← Matrix.mul_assoc, hDDinv, Matrix.one_mul]
    rw [show A - (Cmat * X0) * (Cmat * X0)ᵀ = Dinv * Δ11 * Dinv by
      nth_rw 1 [← hCD]; rw [← hDC]; simp only [A, S, Matrix.transpose_mul, hCmatT, Matrix.mul_add,
        Matrix.add_mul, Matrix.mul_assoc]; abel]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hDinvT] using
      hΔ11_psd.conjTranspose_mul_mul_same Dinv
  obtain ⟨htr_CX0_le, htr_CX0_eq⟩ := trace_le_trace_sqrt_of_mul_transpose_le hA_psd hCX0_le
  have hhat_lt : (KhatStar * KhatStarᵀ).trace < (Khat * Khatᵀ).trace + Δhat.trace := by
    have hterm1 : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ i.1 < r),
        ∑ j : Fin n, (Khat i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hterm2 : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ i.1 < r), Δhat i i :=
      Finset.sum_nonneg fun _ _ ↦ hΔhat_psd.diag_nonneg
    by_contra hle; push Not at hle
    have hfull : ((Khat * Khatᵀ).trace + Δhat.trace) - (KhatStar * KhatStarᵀ).trace =
        (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ i.1 < r), ∑ j : Fin n, (Khat i j) ^ 2) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ i.1 < r), Δhat i i) +
        2 * ((CFC.sqrt A).trace - (Cmat * X0).trace) := by
      rw [hKhat_tr, hΔhat_tr, hKhatStar_tr]; linarith [hblock_trace]
    have htail_zero : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ i.1 < r), Δhat i i = 0 := by
      linarith
    have hX0_eq : X0 = Xstar := by
      rw [show X0 = (Dmat * Dmat * Cmat) * X0 by rw [hDsqC, Matrix.one_mul]]
      simp only [Matrix.mul_assoc, htr_CX0_eq (by linarith), Xstar]
    have hDΔD_zero : Dmat * Δ11 * Dmat = 0 := add_eq_left.mp <| by
      change S = X0 * X0ᵀ; rw [← hXstar_sq, hX0_eq]
    have hΔ11_zero : Δ11 = 0 := by
      rw [show Δ11 = (Dinv * Dmat) * Δ11 * (Dmat * Dinv) by
          rw [hDinvD, hDDinv, Matrix.one_mul, Matrix.mul_one],
        show (Dinv * Dmat) * Δ11 * (Dmat * Dinv) = Dinv * (Dmat * Δ11 * Dmat) * Dinv by
          simp only [Matrix.mul_assoc], hDΔD_zero, Matrix.mul_zero, Matrix.zero_mul]
    exact hΔhat_ne (hΔhat_psd.trace_eq_zero_iff.mp <| by
      rw [hΔhat_tr, hΔ11_zero, Matrix.trace_zero, htail_zero, add_zero])
  let K₁ : Matrix (Fin m) (Fin n) ℝ := V * KhatStar * Uᵀ
  refine ⟨K₁, ?_, ?_⟩
  · have h1YK1 : 1 + Yt * K₁ = U * (1 + Sig * KhatStar) * Uᵀ := by
      rw [show (1 : Matrix (Fin n) (Fin n) ℝ) + Yt * K₁ =
          U * Uᵀ + U * Sig * (Vᵀ * V) * KhatStar * Uᵀ by
            rw [hUUT, hYt]; simp only [K₁, Sig, Matrix.mul_assoc],
        hVTV, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    have h1YKt : 1 + Yt * Kt = U * (1 + Sig * Khat) * Uᵀ := by
      rw [show (1 : Matrix (Fin n) (Fin n) ℝ) + Yt * Kt =
          U * Uᵀ + U * Sig * (Vᵀ * Kt * (U * Uᵀ)) by
            rw [hUUT, Matrix.mul_one, hYt]; simp only [Sig, Matrix.mul_assoc]]
      simp only [Khat, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
    have hYΔY : Yt * Δt * Ytᵀ = U * (Sig * Δhat * Sigᵀ) * Uᵀ := by
      rw [hYt]; simp only [Sig, Δhat, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.mul_assoc]
    have hquad_rot : ∀ M : Matrix (Fin n) (Fin n) ℝ,
        (U * M * Uᵀ) * (U * M * Uᵀ)ᵀ = U * (M * Mᵀ) * Uᵀ := fun M ↦ by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᵀ U, hUTU, Matrix.one_mul]
    rw [h1YK1, h1YKt, hYΔY, hquad_rot, hquad_rot, hPhat_eq, Matrix.mul_add, Matrix.add_mul]
  · have hK1_tr : (K₁ * K₁ᵀ).trace = (KhatStar * KhatStarᵀ).trace := by
      rw [show K₁ * K₁ᵀ = V * (KhatStar * KhatStarᵀ) * Vᵀ by
            simp only [K₁, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Uᵀ U, hUTU, Matrix.one_mul],
        Matrix.trace_mul_cycle, hVTV, Matrix.one_mul]
    have hKt_tr : (Khat * Khatᵀ).trace = (Kt * Ktᵀ).trace := by
      rw [show Khat * Khatᵀ = Vᵀ * (Kt * Ktᵀ) * V by
            simp only [Khat, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc U Uᵀ, hUUT, Matrix.one_mul],
        Matrix.trace_mul_cycle, hVVT, Matrix.one_mul]
    have hΔ_tr : Δhat.trace = Δt.trace := by
      rw [Matrix.trace_mul_cycle Vᵀ Δt V, hVVT, Matrix.one_mul]
    rw [hK1_tr, ← hKt_tr, ← hΔ_tr]; exact hhat_lt

/-- **Strict One-Step SDP Cost Reduction** (Eqs. (19a)–(19e)): given any feasible pair
$(L_0, \mathbf{M}_0)$ for
$Z = L^{\mathrm{T}} Y^{\mathrm{T}} + Y L + Y \mathbf{M} Y^{\mathrm{T}}$ and
$\begin{bmatrix} \Sigma & L^{\mathrm{T}} \\ L & \mathbf{M} \end{bmatrix} \succeq 0$ with
$\Sigma \succ 0$, $R \succ 0$, and strict Schur-complement slack
$\mathbf{M}_0 \ne L_0 \Sigma^{-1} L_0^{\mathrm{T}}$, there exists a tight feasible pair
$(L_1, \mathbf{M}_1)$ achieving $\mathbf{M}_1 = L_1 \Sigma^{-1} L_1^{\mathrm{T}}$ and strictly
smaller objective $\mathrm{tr}(R \mathbf{M}_1) < \mathrm{tr}(R \mathbf{M}_0)$. -/
theorem oneStep_sdp_strict_cost_reduction {n m : ℕ}
    {cov : Matrix (Fin n) (Fin n) ℝ} (hcov : cov.PosDef)
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    (Y : Matrix (Fin n) (Fin m) ℝ) (Z : Matrix (Fin n) (Fin n) ℝ)
    (L₀ : Matrix (Fin m) (Fin n) ℝ) (M₀ : Matrix (Fin m) (Fin m) ℝ)
    (hZ : Z = L₀ᵀ * Yᵀ + Y * L₀ + Y * M₀ * Yᵀ)
    (hLMI : (Matrix.fromBlocks cov L₀ᵀ L₀ M₀).PosSemidef)
    (hne : M₀ ≠ Matrix.quadOverLin L₀ᵀ cov) :
    ∃ (L₁ : Matrix (Fin m) (Fin n) ℝ) (M₁ : Matrix (Fin m) (Fin m) ℝ),
      Z = L₁ᵀ * Yᵀ + Y * L₁ + Y * M₁ * Yᵀ ∧
      M₁ = Matrix.quadOverLin L₁ᵀ cov ∧
      (R * M₁).trace < (R * M₀).trace := by
  have hcovsymm : covᵀ = cov := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hcov.isHermitian.eq
  let Scov : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt cov
  let SR : Matrix (Fin m) (Fin m) ℝ := CFC.sqrt R
  have hScov_symm : Scovᵀ = Scov := by
    simpa [Scov, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg cov).isHermitian.eq
  have hSR_symm : SRᵀ = SR := by
    simpa [SR, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg R).isHermitian.eq
  have hScov_sq : Scov * Scov = cov := CFC.sqrt_mul_sqrt_self cov hcov.posSemidef.nonneg
  have hSR_sq : SR * SR = R := CFC.sqrt_mul_sqrt_self R hR.posSemidef.nonneg
  have hScov_mul_inv : Scov * Scov⁻¹ = 1 := Matrix.mul_nonsing_inv Scov hcov.isUnit_det_sqrt
  have hScov_inv_mul : Scov⁻¹ * Scov = 1 := Matrix.nonsing_inv_mul Scov hcov.isUnit_det_sqrt
  have hSR_mul_inv : SR * SR⁻¹ = 1 := Matrix.mul_nonsing_inv SR hR.isUnit_det_sqrt
  have hSR_inv_mul : SR⁻¹ * SR = 1 := Matrix.nonsing_inv_mul SR hR.isUnit_det_sqrt
  have hScov_inv_symm : (Scov⁻¹)ᵀ = Scov⁻¹ := by rw [Matrix.transpose_nonsing_inv, hScov_symm]
  have hSR_inv_symm : (SR⁻¹)ᵀ = SR⁻¹ := by rw [Matrix.transpose_nonsing_inv, hSR_symm]
  let K₀ : Matrix (Fin m) (Fin n) ℝ := L₀ * cov⁻¹
  have hL₀ : L₀ = K₀ * cov := (mul_inv_mul_of_posDef hcov L₀).symm
  let Δ : Matrix (Fin m) (Fin m) ℝ := M₀ - Matrix.quadOverLin L₀ᵀ cov
  have hΔ_psd : Δ.PosSemidef := by
    rw [← Matrix.le_iff, ← fromBlocks_M_L_cov_posSemidef_iff hcov]; exact hLMI
  have hM₀_eq : M₀ = K₀ * cov * K₀ᵀ + Δ := by
    dsimp [Δ]; rw [hL₀, quadOverLin_mul_posDef hcov]; abel
  let Yt : Matrix (Fin n) (Fin m) ℝ := Scov⁻¹ * Y * SR⁻¹
  let Kt : Matrix (Fin m) (Fin n) ℝ := SR * K₀ * Scov
  let Δt : Matrix (Fin m) (Fin m) ℝ := SR * Δ * SR
  have hΔt_psd : Δt.PosSemidef := by
    simpa [Δt, Matrix.conjTranspose_eq_transpose_of_trivial, hSR_symm] using
      hΔ_psd.conjTranspose_mul_mul_same SR
  have hΔt_ne : Δt ≠ 0 := fun h0 ↦ sub_ne_zero.mpr hne <| by
    change Δ = 0
    rw [show Δ = (SR⁻¹ * SR) * Δ * (SR * SR⁻¹) by
        rw [hSR_inv_mul, hSR_mul_inv, Matrix.one_mul, Matrix.mul_one],
      show (SR⁻¹ * SR) * Δ * (SR * SR⁻¹) = SR⁻¹ * Δt * SR⁻¹ by simp only [Δt, Matrix.mul_assoc],
      h0, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨K₁t, hEq, hTr⟩ := whitened_oneStep_strict_reduction Yt Kt hΔt_psd hΔt_ne
  let K₁ : Matrix (Fin m) (Fin n) ℝ := SR⁻¹ * K₁t * Scov⁻¹
  let L₁ : Matrix (Fin m) (Fin n) ℝ := K₁ * cov
  let M₁ : Matrix (Fin m) (Fin m) ℝ := Matrix.quadOverLin L₁ᵀ cov
  have hM₁_eq : M₁ = K₁ * cov * K₁ᵀ := quadOverLin_mul_posDef hcov K₁
  have hScov_K : ∀ (K Kt' : Matrix (Fin m) (Fin n) ℝ), SR * K * Scov = Kt' →
      Scov * ((1 + Yt * Kt') * (1 + Yt * Kt')ᵀ) * Scov =
        (1 + Y * K) * cov * (1 + Y * K)ᵀ := fun K Kt' hKt' ↦ by
    have hmul : Scov * (1 + Yt * Kt') = (1 + Y * K) * Scov := by
      rw [← hKt']; simp only [Yt, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Scov Scov⁻¹, hScov_mul_inv, Matrix.one_mul,
        ← Matrix.mul_assoc SR⁻¹ SR, hSR_inv_mul, Matrix.one_mul]
    rw [show Scov * ((1 + Yt * Kt') * (1 + Yt * Kt')ᵀ) * Scov =
        (Scov * (1 + Yt * Kt')) * (Scov * (1 + Yt * Kt'))ᵀ by
          simp only [Matrix.transpose_mul, hScov_symm, Matrix.mul_assoc],
      hmul, show (1 + Y * K) * Scov * ((1 + Y * K) * Scov)ᵀ =
        (1 + Y * K) * (Scov * Scov) * (1 + Y * K)ᵀ by
          simp only [Matrix.transpose_mul, hScov_symm, Matrix.mul_assoc], hScov_sq]
  have hSR_K1 : SR * K₁ * Scov = K₁t := by
    simp only [K₁, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc SR SR⁻¹, hSR_mul_inv, Matrix.one_mul, hScov_inv_mul, Matrix.mul_one]
  have hScov_Δ : Scov * (Yt * Δt * Ytᵀ) * Scov = Y * Δ * Yᵀ := by
    rw [show Scov * (Yt * Δt * Ytᵀ) * Scov =
        (Scov * Scov⁻¹) * Y * (SR⁻¹ * SR) * Δ * (SR * SR⁻¹) * Yᵀ * (Scov⁻¹ * Scov) by
          simp only [Yt, Δt, Matrix.transpose_mul, hScov_inv_symm, hSR_inv_symm, Matrix.mul_assoc]]
    simp only [hScov_mul_inv, hSR_inv_mul, hSR_mul_inv, hScov_inv_mul, Matrix.one_mul,
      Matrix.mul_one]
  have hconj_eq :
      (1 + Y * K₁) * cov * (1 + Y * K₁)ᵀ = (1 + Y * K₀) * cov * (1 + Y * K₀)ᵀ + Y * Δ * Yᵀ := by
    rw [← hScov_K K₁ K₁t hSR_K1, hEq, Matrix.mul_add, Matrix.add_mul, hScov_K K₀ Kt rfl, hScov_Δ]
  have hZ₁ : Z = L₁ᵀ * Yᵀ + Y * L₁ + Y * M₁ * Yᵀ := by
    have hexp1 : (1 + Y * K₁) * cov * (1 + Y * K₁)ᵀ = cov + (L₁ᵀ * Yᵀ + Y * L₁ + Y * M₁ * Yᵀ) := by
      simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul, Matrix.add_mul,
        Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, L₁, hcovsymm, hM₁_eq,
        Matrix.mul_assoc]; abel
    have hexp0 : (1 + Y * K₀) * cov * (1 + Y * K₀)ᵀ + Y * Δ * Yᵀ = cov + Z := by
      rw [hZ, hM₀_eq]; simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul,
        Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hL₀, hcovsymm,
        Matrix.mul_assoc]; abel
    rw [hexp1, hexp0] at hconj_eq; exact (add_left_cancel hconj_eq).symm
  have htr_quad : ∀ K : Matrix (Fin m) (Fin n) ℝ,
      (R * (K * cov * Kᵀ)).trace = ((SR * K * Scov) * (SR * K * Scov)ᵀ).trace := fun K ↦ by
    rw [show (R * (K * cov * Kᵀ)).trace = (SR * (SR * K * Scov * (Scov * Kᵀ))).trace by
        rw [← hSR_sq, ← hScov_sq]; simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm SR]
    simp only [Matrix.transpose_mul, hSR_symm, hScov_symm, Matrix.mul_assoc]
  have hRM1_tr : (R * M₁).trace = (K₁t * K₁tᵀ).trace := by rw [hM₁_eq, htr_quad, hSR_K1]
  have hRM0_tr : (R * M₀).trace = (Kt * Ktᵀ).trace + Δt.trace := by
    rw [hM₀_eq, Matrix.mul_add, Matrix.trace_add, htr_quad]; congr 1
    rw [← hSR_sq, Matrix.mul_assoc, Matrix.trace_mul_comm SR]
  exact ⟨L₁, M₁, hZ₁, rfl, by rw [hRM1_tr, hRM0_tr]; exact hTr⟩

/-- **One-Step SDP Slack Elimination** (Eqs. (19a)–(19e)): given any feasible pair
$(L_0, \mathbf{M}_0)$ for $Z = L^{\mathrm{T}} Y^{\mathrm{T}} + Y L + Y \mathbf{M} Y^{\mathrm{T}}$
and $\begin{bmatrix} \Sigma & L^{\mathrm{T}} \\ L & \mathbf{M} \end{bmatrix} \succeq 0$ with
$\Sigma \succ 0$ and $R \succ 0$, there exists a feasible pair $(L_1, \mathbf{M}_1)$ achieving
equality $\mathbf{M}_1 = L_1 \Sigma^{-1} L_1^{\mathrm{T}}$ and no larger objective
$\mathrm{tr}(R \mathbf{M}_1) \le \mathrm{tr}(R \mathbf{M}_0)$. -/
theorem oneStep_sdp_slack_reduction {n m : ℕ}
    {cov : Matrix (Fin n) (Fin n) ℝ} (hcov : cov.PosDef)
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    (Y : Matrix (Fin n) (Fin m) ℝ) (Z : Matrix (Fin n) (Fin n) ℝ)
    (L₀ : Matrix (Fin m) (Fin n) ℝ) (M₀ : Matrix (Fin m) (Fin m) ℝ)
    (hZ : Z = L₀ᵀ * Yᵀ + Y * L₀ + Y * M₀ * Yᵀ)
    (hLMI : (Matrix.fromBlocks cov L₀ᵀ L₀ M₀).PosSemidef) :
    ∃ (L₁ : Matrix (Fin m) (Fin n) ℝ) (M₁ : Matrix (Fin m) (Fin m) ℝ),
      Z = L₁ᵀ * Yᵀ + Y * L₁ + Y * M₁ * Yᵀ ∧
      M₁ = Matrix.quadOverLin L₁ᵀ cov ∧
      (R * M₁).trace ≤ (R * M₀).trace := by
  by_cases hne : M₀ = Matrix.quadOverLin L₀ᵀ cov
  · exact ⟨L₀, M₀, hZ, hne, le_rfl⟩
  · obtain ⟨L₁, M₁, hZ₁, hM₁, hlt⟩ :=
      oneStep_sdp_strict_cost_reduction hcov hR Y Z L₀ M₀ hZ hLMI hne
    exact ⟨L₁, M₁, hZ₁, hM₁, le_of_lt hlt⟩

/-- **Proposition 2**:
Suppose control multiplicative noise vanishes ($\bar{B}_{k,\ell} = 0$ for all $k, \ell$) and
$A_k$ is invertible for all $k \in \{0, \dots, N-1\}$. Then every optimal solution `dec` of the
stage-2 exact covariance steering SDP (Eqs. (16a)–(16d)) satisfies:
1. Tightness $\mathbf{M}_k^\star = L_k^\star (\Sigma_k^\star)^{-1} (L_k^\star)^{\mathrm{T}}$ at
   every stage $k \in \{0, \dots, N-1\}$.
2. Whenever `μStar` is the state mean trajectory of `uStar` with $\mu_N^\star = \mu_{\mathrm{d}}$,
   the recovered deterministic affine state-feedback policy
   $K_k^\star = L_k^\star (\Sigma_k^\star)^{-1}$ is admissible for the exact covariance steering
   problem (Problem 1), steering $(\mu_0, \Sigma_0)$ to
   $(\mu_{\mathrm{d}}, \Sigma_{\mathrm{d}})$. -/
theorem proposition2_tight_when_no_control_mult_noise {n m M N : ℕ}
    (dyn : LinearStochasticDynamics n m M N)
    (hBmult : ∀ (k : Fin N) (l : Fin M), dyn.bMult k l = 0)
    (hAinv : ∀ k : Fin N, IsUnit (dyn.A k))
    (weights : QuadraticCostWeights n m N)
    (bdry : CovarianceBoundary n)
    (μStar : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (uStar : Fin N → EuclideanSpace ℝ (Fin m))
    (dec : StepTwoDecision n m N)
    (hopt : IsStepTwoSDPOptimal dyn weights bdry μStar uStar dec) :
    (∀ k : Fin N, dec.M k = Matrix.quadOverLin (dec.L k)ᵀ (dec.cov k.castSucc)) ∧
      (μStar = meanTraj dyn bdry.μ₀ uStar → μStar (Fin.last N) = bdry.μd →
        IsAffineExactFeasible dyn bdry
          { uBar := uStar, K := fun k ↦ dec.L k * (dec.cov k.castSucc)⁻¹ }) := by
  rcases hopt with ⟨⟨hcov0, hcovpos, hcovdyn, hLMI, hcovN⟩, hmin⟩
  have htight : ∀ t : Fin N, dec.M t = Matrix.quadOverLin (dec.L t)ᵀ (dec.cov t.castSucc) := by
    intro t; by_contra hne
    let At := dyn.A t; let Bt := dyn.B t; let Ainv : Matrix (Fin n) (Fin n) ℝ := At⁻¹
    have hA_mul_inv : At * Ainv = 1 :=
      Matrix.mul_nonsing_inv At ((Matrix.isUnit_iff_isUnit_det At).mp (hAinv t))
    have hinv_mul_A : Ainv * At = 1 :=
      Matrix.nonsing_inv_mul At ((Matrix.isUnit_iff_isUnit_det At).mp (hAinv t))
    have hAT_mul_invT : Atᵀ * Ainvᵀ = 1 := by
      rw [← Matrix.transpose_mul, hinv_mul_A, Matrix.transpose_one]
    have hinvT_mul_AT : Ainvᵀ * Atᵀ = 1 := by
      rw [← Matrix.transpose_mul, hA_mul_inv, Matrix.transpose_one]
    let Y : Matrix (Fin n) (Fin m) ℝ := Ainv * Bt
    let Ht : Matrix (Fin n) (Fin n) ℝ :=
      At * dec.cov t.castSucc * Atᵀ + dyn.W t +
        (∑ l : Fin M, dyn.aMult t l * (dec.cov t.castSucc + vecOuter (μStar t.castSucc)) *
          (dyn.aMult t l)ᵀ)
    let Z : Matrix (Fin n) (Fin n) ℝ := Ainv * (dec.cov t.succ - Ht) * Ainvᵀ
    have hcov_eq_Z : ∀ (L : Matrix (Fin m) (Fin n) ℝ) (Mmat : Matrix (Fin m) (Fin m) ℝ),
        dec.cov t.succ = liftedCovStep dyn t L (dec.cov t.castSucc) Mmat
            (vecOuter (μStar t.castSucc)) (vecOuter (uStar t)) ↔
        Z = Lᵀ * Yᵀ + Y * L + Y * Mmat * Yᵀ := fun L Mmat ↦ by
      have hdyn_simp : liftedCovStep dyn t L (dec.cov t.castSucc) Mmat
            (vecOuter (μStar t.castSucc)) (vecOuter (uStar t)) =
          At * Lᵀ * Btᵀ + Bt * L * Atᵀ + Bt * Mmat * Btᵀ + Ht := by
        simp only [liftedCovStep_def, hBmult, Matrix.zero_mul, Finset.sum_const_zero, add_zero, Ht,
          At, Bt]; abel
      rw [hdyn_simp]; constructor
      · intro h
        have hsub : dec.cov t.succ - Ht = At * Lᵀ * Btᵀ + Bt * L * Atᵀ + Bt * Mmat * Btᵀ := by
          rw [h]; abel
        calc
          Z = (Ainv * At) * Lᵀ * (Btᵀ * Ainvᵀ) + (Ainv * Bt) * L * (Atᵀ * Ainvᵀ) +
              (Ainv * Bt) * Mmat * (Btᵀ * Ainvᵀ) := by
            dsimp [Z]; rw [hsub]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          _ = Lᵀ * Yᵀ + Y * L + Y * Mmat * Yᵀ := by
            rw [hinv_mul_A, Matrix.one_mul, hAT_mul_invT, Matrix.mul_one,
              ← Matrix.transpose_mul Ainv Bt]
      · intro hZ
        have hAY : At * Y = Bt := by dsimp [Y]; rw [← Matrix.mul_assoc, hA_mul_inv, Matrix.one_mul]
        have hYTAT : Yᵀ * Atᵀ = Btᵀ := by rw [← Matrix.transpose_mul, hAY]
        calc
          dec.cov t.succ = At * (Ainv * (dec.cov t.succ - Ht) * Ainvᵀ) * Atᵀ + Ht := by
            simp only [← Matrix.mul_assoc, hA_mul_inv, Matrix.one_mul]
            simp only [Matrix.mul_assoc, hinvT_mul_AT, Matrix.mul_one]; abel
          _ = (At * Lᵀ) * (Yᵀ * Atᵀ) + (At * Y) * L * Atᵀ + (At * Y) * Mmat * (Yᵀ * Atᵀ) + Ht := by
            change At * Z * Atᵀ + Ht = _; rw [hZ]
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          _ = At * Lᵀ * Btᵀ + Bt * L * Atᵀ + Bt * Mmat * Btᵀ + Ht := by
            rw [hAY, hYTAT, Matrix.mul_assoc]
    obtain ⟨Lt', Mt', hZ', hM', hcost_lt⟩ :=
      oneStep_sdp_strict_cost_reduction (hcovpos t) (weights.hR t) Y Z (dec.L t) (dec.M t)
        ((hcov_eq_Z (dec.L t) (dec.M t)).mp (hcovdyn t)) (hLMI t) hne
    let dec' : StepTwoDecision n m N :=
      { L := Function.update dec.L t Lt', cov := dec.cov, M := Function.update dec.M t Mt' }
    have hdec'_feas : IsStepTwoSDPFeasible dyn bdry μStar uStar dec' := by
      refine ⟨hcov0, hcovpos, fun k ↦ ?_, fun k ↦ ?_, hcovN⟩
      · by_cases hk : k = t
        · subst hk; simpa [dec'] using (hcov_eq_Z Lt' Mt').mpr hZ'
        · simpa [dec', hk] using hcovdyn k
      · by_cases hk : k = t
        · subst hk; simp only [dec', Function.update_self]
          rw [fromBlocks_M_L_cov_posSemidef_iff (hcovpos k)]; exact le_of_eq hM'.symm
        · simpa [dec', hk] using hLMI k
    exact not_lt_of_ge (hmin dec' hdec'_feas) <|
      Finset.sum_lt_sum (fun k _ ↦ by
        by_cases hk : k = t
        · subst hk; simp only [dec', Function.update_self]; linarith [hcost_lt]
        · simp [dec', hk])
        ⟨t, Finset.mem_univ t, by simp only [dec', Function.update_self]; linarith [hcost_lt]⟩
  refine ⟨htight, fun hμ_traj hμN ↦ ?_⟩
  let pol : AffineFeedbackPolicy n m N :=
    { uBar := uStar, K := fun k ↦ dec.L k * (dec.cov k.castSucc)⁻¹ }
  have hcov_traj_eq : ∀ t : Fin (N + 1), covTraj dyn bdry pol t = dec.cov t := by
    rintro ⟨t, ht⟩; induction t with
    | zero => exact hcov0.symm
    | succ t ih =>
        let idx : Fin N := ⟨t, Nat.lt_of_succ_lt_succ ht⟩
        have hprev : covTraj dyn bdry pol idx.castSucc = dec.cov idx.castSucc :=
          ih (Nat.lt_of_succ_lt ht)
        have hsymm : (dec.cov idx.castSucc).IsSymm := (hcovpos idx).isHermitian
        have hL_eq : pol.K idx * dec.cov idx.castSucc = dec.L idx :=
          mul_inv_mul_of_posDef (hcovpos idx) (dec.L idx)
        have hM_eq : pol.K idx * dec.cov idx.castSucc * (pol.K idx)ᵀ = dec.M idx := by
          rw [← quadOverLin_mul_posDef (hcovpos idx), hL_eq, ← htight idx]
        change covStep dyn idx (meanTraj dyn bdry.μ₀ uStar idx.castSucc)
          (covTraj dyn bdry pol idx.castSucc) (uStar idx) (pol.K idx) = dec.cov idx.succ
        rw [← hμ_traj, hprev, ← liftedCovStep_eq_covStep dyn idx (μStar idx.castSucc)
            (dec.cov idx.castSucc) hsymm (uStar idx) (pol.K idx), hM_eq, hL_eq, ← hcovdyn idx]
  exact ⟨by rw [← hμ_traj, hμN], by rw [hcov_traj_eq, hcovN]⟩

/-- Unconditional non-degenerate joint-hypothesis witness for Proposition 2
(`proposition2_tight_when_no_control_mult_noise`): a 2-state, 2-input, 2-channel, 1-step plant with
nontrivial state multiplicative noise ($\bar{A}_{0,\ell} = \frac{1}{2} I_2$), zero control
multiplicative noise, invertible $A_0 = I_2$, and an explicit stage-2 SDP optimal decision. -/
theorem proposition2_nonvacuous :
    ∃ (dyn : LinearStochasticDynamics 2 2 2 1) (weights : QuadraticCostWeights 2 2 1)
      (bdry : CovarianceBoundary 2) (μStar : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (uStar : Fin 1 → EuclideanSpace ℝ (Fin 2)) (dec : StepTwoDecision 2 2 1),
      (∀ (k : Fin 1) (l : Fin 2), dyn.bMult k l = 0) ∧
      (∀ k : Fin 1, IsUnit (dyn.A k)) ∧
      μStar = meanTraj dyn bdry.μ₀ uStar ∧
      μStar (Fin.last 1) = bdry.μd ∧
      IsStepTwoSDPOptimal dyn weights bdry μStar uStar dec := by
  have h52 : ((5 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  let dyn : LinearStochasticDynamics 2 2 2 1 :=
    { A := fun _ ↦ 1, B := fun _ ↦ 1, d := fun _ ↦ 0, W := fun _ ↦ 1
      aMult := fun _ _ ↦ (1 / 2 : ℝ) • 1, bMult := fun _ _ ↦ 0
      hW := fun _ ↦ Matrix.PosDef.one.posSemidef }
  let weights : QuadraticCostWeights 2 2 1 :=
    { Q := fun _ ↦ 1, R := fun _ ↦ 1
      hQ := fun _ ↦ Matrix.PosDef.one.posSemidef, hR := fun _ ↦ Matrix.PosDef.one }
  let bdry : CovarianceBoundary 2 :=
    { μ₀ := 0, μd := 0, cov₀ := 1, covd := (5 / 2 : ℝ) • 1
      hCov₀ := Matrix.PosDef.one, hCovd := h52 }
  let μStar : Fin 2 → EuclideanSpace ℝ (Fin 2) := 0
  let uStar : Fin 1 → EuclideanSpace ℝ (Fin 2) := 0
  let dec : StepTwoDecision 2 2 1 :=
    { L := fun _ ↦ 0, cov := fun t ↦ if t = 0 then 1 else (5 / 2 : ℝ) • 1, M := fun _ ↦ 0 }
  refine ⟨dyn, weights, bdry, μStar, uStar, dec, fun _ _ ↦ rfl, fun _ ↦ isUnit_one, ?_, rfl,
    ⟨?_, ?_⟩⟩
  · ext t i; fin_cases t <;> simp [μStar, uStar, dyn, bdry, meanTraj, meanTrajAux, meanStep_def]
  · refine ⟨by simp [dec, bdry], fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, by simp [dec, bdry]⟩
    · fin_cases k
      simpa [dec] using Matrix.PosDef.one
    · obtain rfl := Fin.eq_zero k
      have hv0 : vecOuter (μStar 0) = 0 := by ext i j; simp [μStar]
      have hu0 : vecOuter (uStar 0) = 0 := by ext i j; simp [uStar]
      have hsucc : (0 : Fin 1).succ ≠ 0 := by decide
      have hcast : (0 : Fin 1).castSucc = 0 := rfl
      simp only [dec, dyn, liftedCovStep_def, hsucc, hcast, hv0, hu0, ite_true, ite_false,
        Matrix.transpose_one, Matrix.transpose_zero, Matrix.transpose_smul, Matrix.mul_one,
        Matrix.mul_zero, Matrix.mul_smul, smul_smul, add_zero, Fin.sum_univ_two]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    · obtain rfl := Fin.eq_zero k
      have hcast : (0 : Fin 1).castSucc = 0 := rfl
      simp only [dec, hcast, ite_true]
      rw [fromBlocks_M_L_cov_posSemidef_iff Matrix.PosDef.one]; simp [Matrix.quadOverLin_def]
  · intro dec' ⟨hcov0', _, _, hLMI', _⟩
    have hM0_psd : (dec'.M 0).PosSemidef := by
      have hle : Matrix.quadOverLin (dec'.L 0)ᵀ 1 ≤ dec'.M 0 := by
        have h := hLMI' 0; rw [show dec'.cov (0 : Fin 1).castSucc = 1 from hcov0'] at h
        exact (fromBlocks_M_L_cov_posSemidef_iff Matrix.PosDef.one _ _).mp h
      have hq_psd : (Matrix.quadOverLin (dec'.L 0)ᵀ (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
        rw [Matrix.quadOverLin_def, inv_one, Matrix.mul_one,
          Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.posSemidef_self_mul_conjTranspose (dec'.L 0)
      simpa using hq_psd.add (Matrix.le_iff.mp hle)
    have htr_nonneg : 0 ≤ (dec'.M 0).trace := hM0_psd.trace_nonneg
    simp only [stepTwoCost, Fin.sum_univ_one, weights, dec, Fin.castSucc_zero, ite_true,
      Matrix.one_mul, Matrix.mul_zero, Matrix.trace_zero, zero_add]
    rw [show dec'.cov 0 = 1 from hcov0']; linarith

end Proposition2

/-! ### Intended-Domain Verification: Section IV UAV Double-Integrator Model -/

section UAVBenchmark

/-- Sampling interval $\Delta t = 0.01$ ($\sqrt{\Delta t} = 0.1$) in Section IV. -/
def uavDt : ℝ := 1 / 100

/-- 4-state double-integrator state transition matrix $A_k$ in Section IV. -/
def uavA : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 2 => uavDt | 1, 1 => 1 | 1, 3 => uavDt
    | 2, 2 => 1 | 3, 3 => 1 | _, _ => 0

/-- 4-state, 2-input double-integrator control matrix $B_k$ in Section IV. -/
def uavB : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => uavDt ^ 2 / 2 | 1, 1 => uavDt ^ 2 / 2
    | 2, 0 => uavDt | 3, 1 => uavDt | _, _ => 0

/-- Additive disturbance covariance $W_k = \mathrm{bdiag}(0, 0.01 I_2)$ in Section IV. -/
def uavW : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 2, 2 => 1 / 100 | 3, 3 => 1 / 100 | _, _ => 0

/-- `uavW` is positive semidefinite. -/
lemma uavW_posSemidef : uavW.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [uavW], fun x ↦ ?_⟩
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, star_trivial, uavW, Matrix.of_apply]
  nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]

/-- `uavA` is invertible (as required by Proposition 2). -/
theorem uavA_isUnit : IsUnit uavA := by
  let Ainv : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 2 => -uavDt | 1, 1 => 1 | 1, 3 => -uavDt
      | 2, 2 => 1 | 3, 3 => 1 | _, _ => 0
  refine ⟨⟨uavA, Ainv, ?_, ?_⟩, rfl⟩
  all_goals
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [uavA, Ainv, uavDt, Matrix.mul_apply, Fin.sum_univ_four]

/-- Initial covariance $\Sigma_0 = \mathrm{bdiag}(2.0 I_2, 0.01 I_2)$ of the UAV model. -/
def uavCov₀ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 2 | 1, 1 => 2 | 2, 2 => 1 / 100 | 3, 3 => 1 / 100 | _, _ => 0

/-- Desired terminal covariance
$\Sigma_{\mathrm{d}} = \mathrm{bdiag}\left(\begin{bmatrix} 4.5 & -3.0 \\ -3.0 & 4.5 \end{bmatrix},
0.1 I_2\right)$ of the UAV model. -/
def uavCovd : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 45 / 10 | 0, 1 => -3 | 1, 0 => -3 | 1, 1 => 45 / 10
    | 2, 2 => 1 / 10 | 3, 3 => 1 / 10 | _, _ => 0

/-- Both `uavCov₀` and `uavCovd` are strictly positive definite. -/
theorem uavCov₀_and_uavCovd_posDef : uavCov₀.PosDef ∧ uavCovd.PosDef := by
  have hne : ∀ x : Fin 4 → ℝ, x ≠ 0 → x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 ∨ x 3 ≠ 0 := fun x hx ↦ by
    by_contra hall; push Not at hall; apply hx; ext i; fin_cases i <;> simp [hall]
  refine ⟨?_, ?_⟩
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [uavCov₀], fun x hx ↦ ?_⟩
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, star_trivial, uavCov₀, Matrix.of_apply]
    rcases hne x hx with h | h | h | h <;>
      nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2),
        sq_nonneg (x 3)]
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [uavCovd], fun x hx ↦ ?_⟩
    have hquad : star x ⬝ᵥ (uavCovd *ᵥ x) =
        (3 : ℝ) * (x 0 - x 1) ^ 2 + (3 / 2 : ℝ) * (x 0) ^ 2 + (3 / 2 : ℝ) * (x 1) ^ 2 +
          (1 / 10 : ℝ) * (x 2) ^ 2 + (1 / 10 : ℝ) * (x 3) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, star_trivial, uavCovd,
        Matrix.of_apply]; ring
    rw [hquad]
    rcases hne x hx with h | h | h | h <;>
      nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 0 - x 1), sq_nonneg (x 0), sq_nonneg (x 1),
        sq_nonneg (x 2), sq_nonneg (x 3)]

/-- 4-state, 2-input, 2-channel, 60-step UAV double-integrator plant of Section IV. -/
@[expose]
def uavDoubleIntegratorPlant : LinearStochasticDynamics 4 2 2 60 where
  A _ := uavA
  B _ := uavB
  d _ := 0
  W _ := uavW
  aMult _ l := Matrix.of fun i j ↦ match l, i, j with
    | 0, 2, 2 => 1 / 100
    | 0, 3, 2 => 5 / 1000
    | 1, 2, 3 => 15 / 1000
    | 1, 3, 3 => 3 / 100
    | _, _, _ => 0
  bMult _ l := Matrix.of fun i j ↦ match l, i, j with
    | 0, 2, 0 => 1 / 100
    | 0, 3, 0 => 5 / 1000
    | 1, 2, 1 => 3 / 100
    | 1, 3, 1 => 6 / 100
    | _, _, _ => 0
  hW _ := uavW_posSemidef

/-- Boundary specification for the Section IV UAV path-planning problem. -/
@[expose]
def uavBoundary : CovarianceBoundary 4 where
  μ₀ := 0
  μd := WithLp.toLp 2 fun i ↦ match i with
    | 0 => 7
    | 1 => 5
    | 2 => 0
    | 3 => 0
  cov₀ := uavCov₀
  covd := uavCovd
  hCov₀ := uavCov₀_and_uavCovd_posDef.1
  hCovd := uavCov₀_and_uavCovd_posDef.2

end UAVBenchmark

end Papers.arxiv_2210_01743
