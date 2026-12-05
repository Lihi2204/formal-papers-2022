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

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import TauCeti.Probability.Moments.Covariance

/-!
# Discrete-Time Linear Covariance Steering with Mixed Multiplicative and Additive Noise: Setup

This module formalizes the discrete-time linear stochastic dynamical system with both state and
control multiplicative noise channels and additive disturbance (`arXiv:2210.01743`, Section II),
together with affine and randomized state-feedback policies, exact recursive mean and covariance
propagation, quadratic running costs, the lifted nonlinear program, and the relaxed semidefinite
program (Section III-A).

## Main declarations

- `vecOuter`, `posSemidef_cong`, `trace_mul_pos_of_posDef_of_posSemidef_ne_zero`: rank-one outer
  products, matrix congruence positivity, and strict trace inner-product positivity.
- `LinearStochasticDynamics`: discrete-time linear plant matrices $(A_k, B_k, d_k)$, additive
  noise covariance $W_k \succeq 0$, and multiplicative noise matrices $(\bar{A}_{k,\ell},
  \bar{B}_{k,\ell})$.
- `QuadraticCostWeights`: stage-wise state and control cost weight matrices $(Q_k, R_k)$ with
  $Q_k \succeq 0$ and $R_k \succ 0$.
- `CovarianceBoundary`: initial and desired terminal mean vectors $(\mu_0, \mu_{\mathrm{d}})$ and
  positive-definite covariance matrices $(\Sigma_0, \Sigma_{\mathrm{d}})$.
- `AffineFeedbackPolicy`, `RandomizedAffinePolicy`: deterministic affine state feedback
  $\pi_k(x_k) = \bar{u}_k + K_k(x_k - \mu_k)$ and randomized affine feedback with auxiliary
  zero-mean perturbation covariance $P_k \succeq 0$.
- `meanStep`, `meanTraj`, `covStep`, `covTraj`, `randomizedCovStep`, `randomizedCovTraj`:
  recursive propagation of state mean and covariance matrices.
- `quadraticRunningCost`, `affineExpectedCost`, `liftedExpectedCost`: pathwise quadratic cost and
  deterministic moment reformulations.
- `stochStateTraj`, `stochInputTraj`, `integral_quadraticRunningCost_eq_affineExpectedCost`:
  measure-theoretic verification that closed-loop trajectories with the prescribed first and
  second moments achieve the expected quadratic cost.
- `LiftedRelaxationPoint`, `IsAffineExactFeasible`, `IsAffineRelaxedFeasible`,
  `IsLiftedRelaxedNLPFeasible`, `IsRelaxedSDPFeasible`, `IsRelaxedSDPOptimal`: feasibility and
  optimality predicates for the exact and relaxed covariance steering problems and their SDP
  relaxation.

## Source correspondence

- `\label{eq:system-dynamics}`: `stochStateTraj`.
- `\label{eq:cost-function}`: `quadraticRunningCost`.
- `\label{problem:exact-problem-definition}`: `IsAffineExactFeasible`, `IsAffineExactOptimal`.
- `\label{problem:relaxed-problem-definition}`: `IsAffineRelaxedFeasible`, `IsAffineRelaxedOptimal`.
- `\label{eq:state-feedback-control-policy}`: `AffineFeedbackPolicy`, `stochInputTraj`.
- `\label{eq:mean-system-dynamics}`: `meanStep`, `meanTraj`.
- `\label{eq:covariance-system-dynamics}`: `covStep`, `covTraj`.
- `\label{eq:quadratic-cost-transformations}`, `\label{eq:calJdefinition}`: `affineExpectedCost`,
  `integral_quadraticRunningCost_eq_affineExpectedCost`.
- `\label{eq:finite-dim-NLP-relaxed}`: `IsAffineRelaxedFeasible`, `IsAffineRelaxedOptimal`.
- `\label{eq:new-variables-definition}`, `\label{eq:finite-dim-nlp-relaxed-new}`:
  `LiftedRelaxationPoint`, `liftedCovStep`, `liftedExpectedCost`, `IsLiftedRelaxedNLPFeasible`.
- `\label{eq:relaxed-nonlinear-equalities}`, `\label{eq:relaxed-finite-dim-opt-problem}`:
  `IsRelaxedSDPFeasible`, `IsRelaxedSDPOptimal`.
- `\label{eq:randomized-state-feedback}`: `RandomizedAffinePolicy`, `randomizedCovStep`,
  `randomizedCovTraj`.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder ComplexOrder RealInnerProductSpace

namespace Papers.arxiv_2210_01743

/-! ### Rank-One Vector Outer Products and Matrix Trace Helpers -/

/-- The rank-one outer product $v v^{\mathrm{T}} \in \mathbb{R}^{d \times d}$ of a Euclidean
vector `v : EuclideanSpace ℝ (Fin d)`. -/
def vecOuter {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.vecMulVec v.ofLp v.ofLp

/-- Definitional expansion of `vecOuter`. -/
lemma vecOuter_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    vecOuter v = Matrix.vecMulVec v.ofLp v.ofLp := rfl

/-- Entry formula for `vecOuter`. -/
@[simp]
lemma vecOuter_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    vecOuter v i j = v.ofLp i * v.ofLp j := rfl

/-- `vecOuter 0 = 0`. -/
@[simp]
lemma vecOuter_zero {d : ℕ} : vecOuter (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext i j; simp

/-- `vecOuter v` is symmetric (and Hermitian over `ℝ`). -/
lemma isHermitian_vecOuter {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (vecOuter v).IsHermitian := by
  ext i j; simp [mul_comm]

/-- `vecOuter v` is positive semidefinite for every vector `v`. -/
lemma posSemidef_vecOuter {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (vecOuter v).PosSemidef := by
  simpa [vecOuter_def] using Matrix.posSemidef_vecMulVec_star_self v.ofLp

/-- Trace of `A * vecOuter v` equals the quadratic form `⟪v, A.toEuclideanLin v⟫`. -/
lemma trace_mul_vecOuter {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    (A * vecOuter v).trace = ⟪v, A.toEuclideanLin v⟫ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecOuter_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_rhs => rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Congruence `C * S * Cᵀ` preserves positive semidefiniteness. -/
lemma posSemidef_cong {p q : ℕ} (C : Matrix (Fin p) (Fin q) ℝ)
    {S : Matrix (Fin q) (Fin q) ℝ} (hS : S.PosSemidef) :
    (C * S * Cᵀ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same C

/-- Congruence `C * S * Cᵀ` preserves Loewner order `S₁ ≤ S₂`. -/
lemma cong_le_cong {p q : ℕ} (C : Matrix (Fin p) (Fin q) ℝ)
    {S₁ S₂ : Matrix (Fin q) (Fin q) ℝ} (hS : S₁ ≤ S₂) :
    C * S₁ * Cᵀ ≤ C * S₂ * Cᵀ := by
  rw [Matrix.le_iff] at hS ⊢
  have hdiff : C * S₂ * Cᵀ - C * S₁ * Cᵀ = C * (S₂ - S₁) * Cᵀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff]
  exact posSemidef_cong C hS

/-- For positive-definite `R` and nonzero positive-semidefinite `E`, `0 < (R * E).trace`. -/
lemma trace_mul_pos_of_posDef_of_posSemidef_ne_zero {d : ℕ}
    {R E : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosDef) (hE : E.PosSemidef) (hne : E ≠ 0) :
    0 < (R * E).trace := by
  have hS : (CFC.sqrt E * R * (CFC.sqrt E)ᵀ).PosSemidef :=
    posSemidef_cong (CFC.sqrt E) hR.posSemidef
  have htr : (R * E).trace = (CFC.sqrt E * R * (CFC.sqrt E)ᵀ).trace := by
    have hsqrt : CFC.sqrt E * CFC.sqrt E = E := CFC.sqrt_mul_sqrt_self E hE.nonneg
    have hsymm : (CFC.sqrt E)ᵀ = CFC.sqrt E := by
      have h := (CFC.sqrt_nonneg E).isHermitian.eq
      simpa using h
    calc
      (R * E).trace = (R * (CFC.sqrt E * CFC.sqrt E)).trace := by rw [hsqrt]
      _ = ((R * CFC.sqrt E) * CFC.sqrt E).trace := by rw [Matrix.mul_assoc]
      _ = (CFC.sqrt E * (R * CFC.sqrt E)).trace := Matrix.trace_mul_comm _ _
      _ = (CFC.sqrt E * R * (CFC.sqrt E)ᵀ).trace := by rw [hsymm, Matrix.mul_assoc]
  rw [htr]
  by_contra hle
  push Not at hle
  have hzero : (CFC.sqrt E * R * (CFC.sqrt E)ᵀ).trace = 0 := le_antisymm hle hS.trace_nonneg
  have hdiag_nonneg : ∀ k, 0 ≤ (CFC.sqrt E * R * (CFC.sqrt E)ᵀ) k k :=
    fun k ↦ hS.diag_nonneg
  have hdiag0 : ∀ k, (CFC.sqrt E * R * (CFC.sqrt E)ᵀ) k k = 0 := by
    intro k
    exact le_antisymm
      (by
        calc (CFC.sqrt E * R * (CFC.sqrt E)ᵀ) k k
          _ ≤ ∑ l, (CFC.sqrt E * R * (CFC.sqrt E)ᵀ) l l :=
              Finset.single_le_sum (fun l _ ↦ hdiag_nonneg l) (Finset.mem_univ k)
          _ = (CFC.sqrt E * R * (CFC.sqrt E)ᵀ).trace := rfl
          _ = 0 := hzero)
      (hdiag_nonneg k)
  have hcol0 : ∀ k, (CFC.sqrt E)ᵀ.col k = 0 := by
    intro k
    have hk := hdiag0 k
    have hquad : star ((CFC.sqrt E)ᵀ.col k) ⬝ᵥ (R *ᵥ (CFC.sqrt E)ᵀ.col k) = 0 := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, star_trivial,
        Matrix.col_apply, Matrix.transpose_apply] at hk ⊢
      rw [← hk]
      conv_lhs => arg 2; ext i; rw [Finset.mul_sum]
      conv_rhs => arg 2; ext j; rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    by_contra hcol
    exact (hR.re_dotProduct_pos hcol).ne' (by simpa using hquad)
  have hsqrt0 : CFC.sqrt E = 0 := by
    ext a b
    have := congr_fun (hcol0 a) b
    simpa using this
  exact hne (by rw [← CFC.sqrt_mul_sqrt_self E hE.nonneg, hsqrt0, Matrix.zero_mul])

/-- For positive-semidefinite `R` and `E`, `0 ≤ (R * E).trace`. -/
lemma trace_mul_nonneg_of_posSemidef {d : ℕ}
    {R E : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosSemidef) (hE : E.PosSemidef) :
    0 ≤ (R * E).trace := by
  have hS : (CFC.sqrt E * R * (CFC.sqrt E)ᵀ).PosSemidef :=
    posSemidef_cong (CFC.sqrt E) hR
  have hsqrt : CFC.sqrt E * CFC.sqrt E = E := CFC.sqrt_mul_sqrt_self E hE.nonneg
  have hsymm : (CFC.sqrt E)ᵀ = CFC.sqrt E := by
    have h := (CFC.sqrt_nonneg E).isHermitian.eq
    simpa using h
  have htr : (R * E).trace = (CFC.sqrt E * R * (CFC.sqrt E)ᵀ).trace := by
    calc
      (R * E).trace = (R * (CFC.sqrt E * CFC.sqrt E)).trace := by rw [hsqrt]
      _ = ((R * CFC.sqrt E) * CFC.sqrt E).trace := by rw [Matrix.mul_assoc]
      _ = (CFC.sqrt E * (R * CFC.sqrt E)).trace := Matrix.trace_mul_comm _ _
      _ = (CFC.sqrt E * R * (CFC.sqrt E)ᵀ).trace := by rw [hsymm, Matrix.mul_assoc]
  rw [htr]
  exact hS.trace_nonneg

/-! ### Core Problem Structures -/

/-- Discrete-time linear stochastic plant with state dimension `n`, input dimension `m`,
`M` multiplicative noise channels, and horizon `N`. -/
@[ext]
structure LinearStochasticDynamics (n m M N : ℕ) where
  /-- Nominal state transition matrices $A_k \in \mathbb{R}^{n \times n}$. -/
  A : Fin N → Matrix (Fin n) (Fin n) ℝ
  /-- Nominal control input matrices $B_k \in \mathbb{R}^{n \times m}$. -/
  B : Fin N → Matrix (Fin n) (Fin m) ℝ
  /-- Known deterministic drift vectors $d_k \in \mathbb{R}^n$. -/
  d : Fin N → EuclideanSpace ℝ (Fin n)
  /-- Additive noise covariance matrices $W_k \in \mathbb{S}_n^+$. -/
  W : Fin N → Matrix (Fin n) (Fin n) ℝ
  /-- State multiplicative noise matrices $\bar{A}_{k,\ell} \in \mathbb{R}^{n \times n}$. -/
  aMult : Fin N → Fin M → Matrix (Fin n) (Fin n) ℝ
  /-- Control multiplicative noise matrices $\bar{B}_{k,\ell} \in \mathbb{R}^{n \times m}$. -/
  bMult : Fin N → Fin M → Matrix (Fin n) (Fin m) ℝ
  /-- Positive semidefiniteness of the additive noise covariance at each stage. -/
  hW : ∀ k : Fin N, (W k).PosSemidef

/-- Quadratic running cost weight matrices $(Q_k, R_k)$ over horizon `N`. -/
@[ext]
structure QuadraticCostWeights (n m N : ℕ) where
  /-- State quadratic cost weights $Q_k \in \mathbb{S}_n^+$. -/
  Q : Fin N → Matrix (Fin n) (Fin n) ℝ
  /-- Control quadratic cost weights $R_k \in \mathbb{S}_m^{++}$. -/
  R : Fin N → Matrix (Fin m) (Fin m) ℝ
  /-- Positive semidefiniteness of state cost weights. -/
  hQ : ∀ k : Fin N, (Q k).PosSemidef
  /-- Positive definiteness of control cost weights. -/
  hR : ∀ k : Fin N, (R k).PosDef

/-- Initial and desired terminal first and second moments $(\mu_0, \Sigma_0)$ and
$(\mu_{\mathrm{d}}, \Sigma_{\mathrm{d}})$. -/
@[ext]
structure CovarianceBoundary (n : ℕ) where
  /-- Initial state mean $\mu_0 \in \mathbb{R}^n$. -/
  μ₀ : EuclideanSpace ℝ (Fin n)
  /-- Desired terminal state mean $\mu_{\mathrm{d}} \in \mathbb{R}^n$. -/
  μd : EuclideanSpace ℝ (Fin n)
  /-- Initial state covariance $\Sigma_0 \in \mathbb{S}_n^{++}$. -/
  cov₀ : Matrix (Fin n) (Fin n) ℝ
  /-- Desired terminal state covariance $\Sigma_{\mathrm{d}} \in \mathbb{S}_n^{++}$. -/
  covd : Matrix (Fin n) (Fin n) ℝ
  /-- Positive definiteness of the initial covariance. -/
  hCov₀ : cov₀.PosDef
  /-- Positive definiteness of the desired terminal covariance. -/
  hCovd : covd.PosDef

/-- Deterministic affine state-feedback policy $\pi_k(x_k) = \bar{u}_k + K_k(x_k - \mu_k)$
parameterized by feedforward controls $\bar{u}_k$ and feedback gains $K_k$. -/
@[ext]
structure AffineFeedbackPolicy (n m N : ℕ) where
  /-- Feedforward control inputs $\bar{u}_k \in \mathbb{R}^m$. -/
  uBar : Fin N → EuclideanSpace ℝ (Fin m)
  /-- State feedback gain matrices $K_k \in \mathbb{R}^{m \times n}$. -/
  K : Fin N → Matrix (Fin m) (Fin n) ℝ

/-- Randomized affine state-feedback policy $\pi_k(x_k) = \bar{u}_k + K_k(x_k - \mu_k) + v_k$
where $v_k$ is an independent zero-mean perturbation with covariance $P_k \succeq 0$. -/
@[ext]
structure RandomizedAffinePolicy (n m N : ℕ) where
  /-- Feedforward control inputs $\bar{u}_k \in \mathbb{R}^m$. -/
  uBar : Fin N → EuclideanSpace ℝ (Fin m)
  /-- State feedback gain matrices $K_k \in \mathbb{R}^{m \times n}$. -/
  K : Fin N → Matrix (Fin m) (Fin n) ℝ
  /-- Auxiliary randomization covariance matrices $P_k \in \mathbb{S}_m^+$. -/
  P : Fin N → Matrix (Fin m) (Fin m) ℝ
  /-- Positive semidefiniteness of the randomization covariance at each stage. -/
  hP : ∀ k : Fin N, (P k).PosSemidef

/-- Decision variables $(\bar{u}_k, \mu_k, L_k, \Sigma_k, \mathbf{M}_k, \mathbf{X}_k,
\mathbf{U}_k)$ of the lifted nonlinear program and its semidefinite relaxation. -/
@[ext]
structure LiftedRelaxationPoint (n m N : ℕ) where
  /-- Feedforward control inputs $\bar{u}_k \in \mathbb{R}^m$. -/
  uBar : Fin N → EuclideanSpace ℝ (Fin m)
  /-- State mean trajectory $\mu_0, \dots, \mu_N \in \mathbb{R}^n$. -/
  μ : Fin (N + 1) → EuclideanSpace ℝ (Fin n)
  /-- Lifted feedback matrices $L_k = K_k \Sigma_k \in \mathbb{R}^{m \times n}$. -/
  L : Fin N → Matrix (Fin m) (Fin n) ℝ
  /-- State covariance trajectory $\Sigma_0, \dots, \Sigma_N \in \mathbb{R}^{n \times n}$. -/
  cov : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ
  /-- Lifted control second-moment slack matrices $\mathbf{M}_k \in \mathbb{R}^{m \times m}$. -/
  M : Fin N → Matrix (Fin m) (Fin m) ℝ
  /-- Lifted state mean outer-product variables $\mathbf{X}_k \in \mathbb{R}^{n \times n}$. -/
  X : Fin N → Matrix (Fin n) (Fin n) ℝ
  /-- Lifted control mean outer-product variables $\mathbf{U}_k \in \mathbb{R}^{m \times m}$. -/
  U : Fin N → Matrix (Fin m) (Fin m) ℝ

/-! ### Recursive Mean and Covariance Propagation -/

section Propagation

variable {n m M N : ℕ}

/-- One-step mean update $\mu_{k+1} = A_k \mu_k + B_k \bar{u}_k + d_k$. -/
def meanStep (dyn : LinearStochasticDynamics n m M N) (k : Fin N)
    (μk : EuclideanSpace ℝ (Fin n)) (uk : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  (dyn.A k).toEuclideanLin μk + (dyn.B k).toEuclideanLin uk + dyn.d k

/-- Definitional expansion of `meanStep`. -/
lemma meanStep_def (dyn : LinearStochasticDynamics n m M N) (k : Fin N)
    (μk : EuclideanSpace ℝ (Fin n)) (uk : EuclideanSpace ℝ (Fin m)) :
    meanStep dyn k μk uk =
      (dyn.A k).toEuclideanLin μk + (dyn.B k).toEuclideanLin uk + dyn.d k := rfl

/-- Auxiliary structural recursion for the state mean trajectory. -/
def meanTrajAux (dyn : LinearStochasticDynamics n m M N)
    (μ₀ : EuclideanSpace ℝ (Fin n)) (uBar : Fin N → EuclideanSpace ℝ (Fin m)) :
    (k : ℕ) → k ≤ N → EuclideanSpace ℝ (Fin n)
  | 0, _ => μ₀
  | k + 1, hk =>
      meanStep dyn ⟨k, Nat.lt_of_succ_le hk⟩
        (meanTrajAux dyn μ₀ uBar k (Nat.le_of_succ_le hk))
        (uBar ⟨k, Nat.lt_of_succ_le hk⟩)

/-- Recursive state mean trajectory $\mu_0, \dots, \mu_N$ under feedforward controls `uBar`. -/
def meanTraj (dyn : LinearStochasticDynamics n m M N)
    (μ₀ : EuclideanSpace ℝ (Fin n)) (uBar : Fin N → EuclideanSpace ℝ (Fin m))
    (t : Fin (N + 1)) : EuclideanSpace ℝ (Fin n) :=
  meanTrajAux dyn μ₀ uBar t.val (Nat.le_of_lt_succ t.isLt)

/-- Initial value of `meanTraj`. -/
@[simp]
lemma meanTraj_zero (dyn : LinearStochasticDynamics n m M N)
    (μ₀ : EuclideanSpace ℝ (Fin n)) (uBar : Fin N → EuclideanSpace ℝ (Fin m)) :
    meanTraj dyn μ₀ uBar 0 = μ₀ := rfl

/-- Recursive step of `meanTraj`. -/
@[simp]
lemma meanTraj_succ (dyn : LinearStochasticDynamics n m M N)
    (μ₀ : EuclideanSpace ℝ (Fin n)) (uBar : Fin N → EuclideanSpace ℝ (Fin m)) (k : Fin N) :
    meanTraj dyn μ₀ uBar k.succ =
      meanStep dyn k (meanTraj dyn μ₀ uBar k.castSucc) (uBar k) := rfl

/-- One-step covariance update under deterministic affine feedback $(\bar{u}_k, K_k)$. -/
def covStep (dyn : LinearStochasticDynamics n m M N) (k : Fin N)
    (μk : EuclideanSpace ℝ (Fin n)) (covk : Matrix (Fin n) (Fin n) ℝ)
    (uk : EuclideanSpace ℝ (Fin m)) (Kk : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (dyn.A k + dyn.B k * Kk) * covk * (dyn.A k + dyn.B k * Kk)ᵀ + dyn.W k +
    (∑ l : Fin M, dyn.bMult k l * (Kk * covk * Kkᵀ + vecOuter uk) * (dyn.bMult k l)ᵀ) +
    (∑ l : Fin M, dyn.aMult k l * (covk + vecOuter μk) * (dyn.aMult k l)ᵀ)

/-- Definitional expansion of `covStep`. -/
lemma covStep_def (dyn : LinearStochasticDynamics n m M N) (k : Fin N)
    (μk : EuclideanSpace ℝ (Fin n)) (covk : Matrix (Fin n) (Fin n) ℝ)
    (uk : EuclideanSpace ℝ (Fin m)) (Kk : Matrix (Fin m) (Fin n) ℝ) :
    covStep dyn k μk covk uk Kk =
      (dyn.A k + dyn.B k * Kk) * covk * (dyn.A k + dyn.B k * Kk)ᵀ + dyn.W k +
        (∑ l : Fin M, dyn.bMult k l * (Kk * covk * Kkᵀ + vecOuter uk) * (dyn.bMult k l)ᵀ) +
        (∑ l : Fin M, dyn.aMult k l * (covk + vecOuter μk) * (dyn.aMult k l)ᵀ) := rfl

/-- Auxiliary structural recursion for the deterministic affine covariance trajectory. -/
def covTrajAux (dyn : LinearStochasticDynamics n m M N) (bdry : CovarianceBoundary n)
    (pol : AffineFeedbackPolicy n m N) :
    (k : ℕ) → k ≤ N → Matrix (Fin n) (Fin n) ℝ
  | 0, _ => bdry.cov₀
  | k + 1, hk =>
      let idx : Fin N := ⟨k, Nat.lt_of_succ_le hk⟩
      covStep dyn idx
        (meanTraj dyn bdry.μ₀ pol.uBar idx.castSucc)
        (covTrajAux dyn bdry pol k (Nat.le_of_succ_le hk))
        (pol.uBar idx) (pol.K idx)

/-- Recursive state covariance trajectory $\Sigma_0, \dots, \Sigma_N$ under deterministic affine
state feedback `pol`. -/
def covTraj (dyn : LinearStochasticDynamics n m M N) (bdry : CovarianceBoundary n)
    (pol : AffineFeedbackPolicy n m N) (t : Fin (N + 1)) :
    Matrix (Fin n) (Fin n) ℝ :=
  covTrajAux dyn bdry pol t.val (Nat.le_of_lt_succ t.isLt)

/-- Initial value of `covTraj`. -/
@[simp]
lemma covTraj_zero (dyn : LinearStochasticDynamics n m M N) (bdry : CovarianceBoundary n)
    (pol : AffineFeedbackPolicy n m N) :
    covTraj dyn bdry pol 0 = bdry.cov₀ := rfl

/-- Recursive step of `covTraj`. -/
@[simp]
lemma covTraj_succ (dyn : LinearStochasticDynamics n m M N) (bdry : CovarianceBoundary n)
    (pol : AffineFeedbackPolicy n m N) (k : Fin N) :
    covTraj dyn bdry pol k.succ =
      covStep dyn k
        (meanTraj dyn bdry.μ₀ pol.uBar k.castSucc)
        (covTraj dyn bdry pol k.castSucc)
        (pol.uBar k) (pol.K k) := rfl

/-- One-step covariance update under randomized affine feedback $(\bar{u}_k, K_k, P_k)$. -/
def randomizedCovStep (dyn : LinearStochasticDynamics n m M N) (k : Fin N)
    (μk : EuclideanSpace ℝ (Fin n)) (covk : Matrix (Fin n) (Fin n) ℝ)
    (uk : EuclideanSpace ℝ (Fin m)) (Kk : Matrix (Fin m) (Fin n) ℝ)
    (Pk : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (dyn.A k + dyn.B k * Kk) * covk * (dyn.A k + dyn.B k * Kk)ᵀ +
    dyn.B k * Pk * (dyn.B k)ᵀ + dyn.W k +
    (∑ l : Fin M, dyn.bMult k l * (Kk * covk * Kkᵀ + Pk + vecOuter uk) * (dyn.bMult k l)ᵀ) +
    (∑ l : Fin M, dyn.aMult k l * (covk + vecOuter μk) * (dyn.aMult k l)ᵀ)

/-- Auxiliary structural recursion for the randomized affine covariance trajectory. -/
def randomizedCovTrajAux (dyn : LinearStochasticDynamics n m M N) (bdry : CovarianceBoundary n)
    (pol : RandomizedAffinePolicy n m N) :
    (k : ℕ) → k ≤ N → Matrix (Fin n) (Fin n) ℝ
  | 0, _ => bdry.cov₀
  | k + 1, hk =>
      let idx : Fin N := ⟨k, Nat.lt_of_succ_le hk⟩
      randomizedCovStep dyn idx
        (meanTraj dyn bdry.μ₀ pol.uBar idx.castSucc)
        (randomizedCovTrajAux dyn bdry pol k (Nat.le_of_succ_le hk))
        (pol.uBar idx) (pol.K idx) (pol.P idx)

/-- Recursive state covariance trajectory under a randomized affine policy. -/
def randomizedCovTraj (dyn : LinearStochasticDynamics n m M N) (bdry : CovarianceBoundary n)
    (pol : RandomizedAffinePolicy n m N) (t : Fin (N + 1)) :
    Matrix (Fin n) (Fin n) ℝ :=
  randomizedCovTrajAux dyn bdry pol t.val (Nat.le_of_lt_succ t.isLt)

/-- Initial value of `randomizedCovTraj`. -/
@[simp]
lemma randomizedCovTraj_zero (dyn : LinearStochasticDynamics n m M N)
    (bdry : CovarianceBoundary n) (pol : RandomizedAffinePolicy n m N) :
    randomizedCovTraj dyn bdry pol 0 = bdry.cov₀ := rfl

/-- Recursive step of `randomizedCovTraj`. -/
@[simp]
lemma randomizedCovTraj_succ (dyn : LinearStochasticDynamics n m M N)
    (bdry : CovarianceBoundary n) (pol : RandomizedAffinePolicy n m N) (k : Fin N) :
    randomizedCovTraj dyn bdry pol k.succ =
      randomizedCovStep dyn k
        (meanTraj dyn bdry.μ₀ pol.uBar k.castSucc)
        (randomizedCovTraj dyn bdry pol k.castSucc)
        (pol.uBar k) (pol.K k) (pol.P k) := rfl

/-- Linearized one-step covariance dynamics in the lifted SDP variables
$(L_k, \Sigma_k, \mathbf{M}_k, \mathbf{X}_k, \mathbf{U}_k)$. -/
def liftedCovStep (dyn : LinearStochasticDynamics n m M N) (k : Fin N)
    (Lk : Matrix (Fin m) (Fin n) ℝ) (covk : Matrix (Fin n) (Fin n) ℝ)
    (Mk : Matrix (Fin m) (Fin m) ℝ) (Xk : Matrix (Fin n) (Fin n) ℝ)
    (Uk : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  dyn.A k * covk * (dyn.A k)ᵀ + dyn.A k * Lkᵀ * (dyn.B k)ᵀ +
    dyn.B k * Lk * (dyn.A k)ᵀ + dyn.B k * Mk * (dyn.B k)ᵀ + dyn.W k +
    (∑ l : Fin M, dyn.bMult k l * (Mk + Uk) * (dyn.bMult k l)ᵀ) +
    (∑ l : Fin M, dyn.aMult k l * (covk + Xk) * (dyn.aMult k l)ᵀ)

/-- Definitional expansion of `liftedCovStep`. -/
lemma liftedCovStep_def (dyn : LinearStochasticDynamics n m M N) (k : Fin N)
    (Lk : Matrix (Fin m) (Fin n) ℝ) (covk : Matrix (Fin n) (Fin n) ℝ)
    (Mk : Matrix (Fin m) (Fin m) ℝ) (Xk : Matrix (Fin n) (Fin n) ℝ)
    (Uk : Matrix (Fin m) (Fin m) ℝ) :
    liftedCovStep dyn k Lk covk Mk Xk Uk =
      dyn.A k * covk * (dyn.A k)ᵀ + dyn.A k * Lkᵀ * (dyn.B k)ᵀ +
        dyn.B k * Lk * (dyn.A k)ᵀ + dyn.B k * Mk * (dyn.B k)ᵀ + dyn.W k +
        (∑ l : Fin M, dyn.bMult k l * (Mk + Uk) * (dyn.bMult k l)ᵀ) +
        (∑ l : Fin M, dyn.aMult k l * (covk + Xk) * (dyn.aMult k l)ᵀ) := rfl

/-- When $L_k = K_k \Sigma_k$, $\mathbf{M}_k = K_k \Sigma_k K_k^{\mathrm{T}}$,
$\mathbf{X}_k = \mu_k \mu_k^{\mathrm{T}}$, and $\mathbf{U}_k = \bar{u}_k \bar{u}_k^{\mathrm{T}}$,
`liftedCovStep` reduces identically to `covStep`. -/
lemma liftedCovStep_eq_covStep (dyn : LinearStochasticDynamics n m M N) (k : Fin N)
    (μk : EuclideanSpace ℝ (Fin n)) (covk : Matrix (Fin n) (Fin n) ℝ) (hcovk : covk.IsSymm)
    (uk : EuclideanSpace ℝ (Fin m)) (Kk : Matrix (Fin m) (Fin n) ℝ) :
    liftedCovStep dyn k (Kk * covk) covk (Kk * covk * Kkᵀ) (vecOuter μk) (vecOuter uk) =
      covStep dyn k μk covk uk Kk := by
  simp only [liftedCovStep_def, covStep_def]
  have hL : (Kk * covk)ᵀ = covk * Kkᵀ := by rw [Matrix.transpose_mul, hcovk.eq]
  have h1 : (dyn.A k + dyn.B k * Kk) * covk * (dyn.A k + dyn.B k * Kk)ᵀ =
      dyn.A k * covk * (dyn.A k)ᵀ + dyn.A k * (Kk * covk)ᵀ * (dyn.B k)ᵀ +
        dyn.B k * (Kk * covk) * (dyn.A k)ᵀ + dyn.B k * (Kk * covk * Kkᵀ) * (dyn.B k)ᵀ := by
    simp only [hL, Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_assoc]
    abel
  rw [h1]

/-- One-step covariance update preserves positive semidefiniteness. -/
lemma posSemidef_covStep (dyn : LinearStochasticDynamics n m M N) (k : Fin N)
    (μk : EuclideanSpace ℝ (Fin n)) {covk : Matrix (Fin n) (Fin n) ℝ} (hcovk : covk.PosSemidef)
    (uk : EuclideanSpace ℝ (Fin m)) (Kk : Matrix (Fin m) (Fin n) ℝ) :
    (covStep dyn k μk covk uk Kk).PosSemidef := by
  rw [covStep_def]
  refine (((posSemidef_cong _ hcovk).add (dyn.hW k)).add ?_).add ?_
  · refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
      Matrix.PosSemidef.zero fun l _ ↦ ?_
    exact posSemidef_cong _ ((posSemidef_cong Kk hcovk).add (posSemidef_vecOuter uk))
  · refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
      Matrix.PosSemidef.zero fun l _ ↦ ?_
    exact posSemidef_cong _ (hcovk.add (posSemidef_vecOuter μk))

/-- Every state covariance matrix along `covTraj` is positive semidefinite. -/
theorem posSemidef_covTraj (dyn : LinearStochasticDynamics n m M N) (bdry : CovarianceBoundary n)
    (pol : AffineFeedbackPolicy n m N) (t : Fin (N + 1)) :
    (covTraj dyn bdry pol t).PosSemidef := by
  rcases t with ⟨k, hk⟩
  induction k with
  | zero => exact bdry.hCov₀.posSemidef
  | succ k ih =>
      exact posSemidef_covStep dyn ⟨k, Nat.lt_of_succ_lt_succ hk⟩ _
        (ih (Nat.lt_of_succ_lt hk)) _ _

/-- When $W_k \succ 0$ for all $k$, every state covariance matrix along `covTraj` is positive
definite. -/
theorem posDef_covTraj_of_posDef_W (dyn : LinearStochasticDynamics n m M N)
    (hWpos : ∀ k : Fin N, (dyn.W k).PosDef) (bdry : CovarianceBoundary n)
    (pol : AffineFeedbackPolicy n m N) (t : Fin (N + 1)) :
    (covTraj dyn bdry pol t).PosDef := by
  rcases t with ⟨k, hk⟩
  induction k with
  | zero => exact bdry.hCov₀
  | succ k ih =>
      let idx : Fin N := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      have hpsd : (covStep dyn idx (meanTraj dyn bdry.μ₀ pol.uBar ⟨k, Nat.lt_of_succ_lt hk⟩)
          (covTraj dyn bdry pol ⟨k, Nat.lt_of_succ_lt hk⟩) (pol.uBar idx) (pol.K idx) -
          dyn.W idx).PosSemidef := by
        rw [covStep_def]
        have hrem :
            (dyn.A idx + dyn.B idx * pol.K idx) *
              covTraj dyn bdry pol ⟨k, Nat.lt_of_succ_lt hk⟩ *
              (dyn.A idx + dyn.B idx * pol.K idx)ᵀ + dyn.W idx +
              (∑ l : Fin M, dyn.bMult idx l *
                (pol.K idx * covTraj dyn bdry pol ⟨k, Nat.lt_of_succ_lt hk⟩ *
                  (pol.K idx)ᵀ + vecOuter (pol.uBar idx)) * (dyn.bMult idx l)ᵀ) +
              (∑ l : Fin M, dyn.aMult idx l *
                (covTraj dyn bdry pol ⟨k, Nat.lt_of_succ_lt hk⟩ +
                  vecOuter (meanTraj dyn bdry.μ₀ pol.uBar ⟨k, Nat.lt_of_succ_lt hk⟩)) *
                (dyn.aMult idx l)ᵀ) - dyn.W idx =
            (dyn.A idx + dyn.B idx * pol.K idx) *
              covTraj dyn bdry pol ⟨k, Nat.lt_of_succ_lt hk⟩ *
              (dyn.A idx + dyn.B idx * pol.K idx)ᵀ +
              (∑ l : Fin M, dyn.bMult idx l *
                (pol.K idx * covTraj dyn bdry pol ⟨k, Nat.lt_of_succ_lt hk⟩ *
                  (pol.K idx)ᵀ + vecOuter (pol.uBar idx)) * (dyn.bMult idx l)ᵀ) +
              (∑ l : Fin M, dyn.aMult idx l *
                (covTraj dyn bdry pol ⟨k, Nat.lt_of_succ_lt hk⟩ +
                  vecOuter (meanTraj dyn bdry.μ₀ pol.uBar ⟨k, Nat.lt_of_succ_lt hk⟩)) *
                (dyn.aMult idx l)ᵀ) := by abel
        rw [hrem]
        have hcovk := posSemidef_covTraj dyn bdry pol ⟨k, Nat.lt_of_succ_lt hk⟩
        refine ((posSemidef_cong _ hcovk).add ?_).add ?_
        · refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
            Matrix.PosSemidef.zero fun l _ ↦ ?_
          exact posSemidef_cong _ ((posSemidef_cong (pol.K idx) hcovk).add
            (posSemidef_vecOuter (pol.uBar idx)))
        · refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
            Matrix.PosSemidef.zero fun l _ ↦ ?_
          exact posSemidef_cong _ (hcovk.add
            (posSemidef_vecOuter (meanTraj dyn bdry.μ₀ pol.uBar ⟨k, Nat.lt_of_succ_lt hk⟩)))
      have hstep : covTraj dyn bdry pol ⟨k + 1, hk⟩ =
          covStep dyn idx (meanTraj dyn bdry.μ₀ pol.uBar ⟨k, Nat.lt_of_succ_lt hk⟩)
            (covTraj dyn bdry pol ⟨k, Nat.lt_of_succ_lt hk⟩) (pol.uBar idx) (pol.K idx) := rfl
      rw [hstep]
      have hadd := (hWpos idx).add_posSemidef hpsd
      rwa [add_sub_cancel] at hadd

/-! ### Cost Functionals and Optimization Problems -/

/-- Pathwise quadratic running cost
$J(U_{0:N-1}, X_{0:N}) = \sum_{k=0}^{N-1} (u_k^{\mathrm{T}} R_k u_k + x_k^{\mathrm{T}} Q_k x_k)$. -/
def quadraticRunningCost (weights : QuadraticCostWeights n m N)
    (u : Fin N → EuclideanSpace ℝ (Fin m)) (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ k : Fin N,
    (⟪u k, (weights.R k).toEuclideanLin (u k)⟫ +
      ⟪x k.castSucc, (weights.Q k).toEuclideanLin (x k.castSucc)⟫)

/-- Expected quadratic cost $\mathcal{J}$ of a deterministic affine state-feedback policy
expressed via mean and covariance trajectories. -/
def affineExpectedCost (dyn : LinearStochasticDynamics n m M N)
    (weights : QuadraticCostWeights n m N) (bdry : CovarianceBoundary n)
    (pol : AffineFeedbackPolicy n m N) : ℝ :=
  ∑ k : Fin N,
    let μk := meanTraj dyn bdry.μ₀ pol.uBar k.castSucc
    let covk := covTraj dyn bdry pol k.castSucc
    ((weights.R k * (vecOuter (pol.uBar k) + pol.K k * covk * (pol.K k)ᵀ)).trace +
      (weights.Q k * (vecOuter μk + covk)).trace)

/-- Expected quadratic cost of a randomized affine state-feedback policy. -/
def randomizedExpectedCost (dyn : LinearStochasticDynamics n m M N)
    (weights : QuadraticCostWeights n m N) (bdry : CovarianceBoundary n)
    (pol : RandomizedAffinePolicy n m N) : ℝ :=
  ∑ k : Fin N,
    let μk := meanTraj dyn bdry.μ₀ pol.uBar k.castSucc
    let covk := randomizedCovTraj dyn bdry pol k.castSucc
    ((weights.R k * (vecOuter (pol.uBar k) + pol.K k * covk * (pol.K k)ᵀ + pol.P k)).trace +
      (weights.Q k * (vecOuter μk + covk)).trace)

/-- Linearized objective function $\hat{\mathcal{J}}$ of the lifted nonlinear program and its
semidefinite relaxation. -/
def liftedExpectedCost (weights : QuadraticCostWeights n m N)
    (pt : LiftedRelaxationPoint n m N) : ℝ :=
  ∑ k : Fin N,
    ((weights.R k * (pt.U k + pt.M k)).trace +
      (weights.Q k * (pt.cov k.castSucc + pt.X k)).trace)

/-- Feasibility for the exact covariance steering problem over deterministic affine state-feedback
policies ($\mu_N = \mu_{\mathrm{d}}$ and $\Sigma_N = \Sigma_{\mathrm{d}}$). -/
def IsAffineExactFeasible (dyn : LinearStochasticDynamics n m M N)
    (bdry : CovarianceBoundary n) (pol : AffineFeedbackPolicy n m N) : Prop :=
  meanTraj dyn bdry.μ₀ pol.uBar (Fin.last N) = bdry.μd ∧
    covTraj dyn bdry pol (Fin.last N) = bdry.covd

/-- Optimality of a deterministic affine policy for the exact covariance steering problem. -/
def IsAffineExactOptimal (dyn : LinearStochasticDynamics n m M N)
    (weights : QuadraticCostWeights n m N) (bdry : CovarianceBoundary n)
    (pol : AffineFeedbackPolicy n m N) : Prop :=
  IsAffineExactFeasible dyn bdry pol ∧
    ∀ pol' : AffineFeedbackPolicy n m N, IsAffineExactFeasible dyn bdry pol' →
      affineExpectedCost dyn weights bdry pol ≤ affineExpectedCost dyn weights bdry pol'

/-- Feasibility for the relaxed covariance steering problem over deterministic affine
state-feedback policies ($\mu_N = \mu_{\mathrm{d}}$ and $\Sigma_N \le \Sigma_{\mathrm{d}}$). -/
def IsAffineRelaxedFeasible (dyn : LinearStochasticDynamics n m M N)
    (bdry : CovarianceBoundary n) (pol : AffineFeedbackPolicy n m N) : Prop :=
  meanTraj dyn bdry.μ₀ pol.uBar (Fin.last N) = bdry.μd ∧
    covTraj dyn bdry pol (Fin.last N) ≤ bdry.covd

/-- Optimality of a deterministic affine policy for the relaxed covariance steering problem. -/
def IsAffineRelaxedOptimal (dyn : LinearStochasticDynamics n m M N)
    (weights : QuadraticCostWeights n m N) (bdry : CovarianceBoundary n)
    (pol : AffineFeedbackPolicy n m N) : Prop :=
  IsAffineRelaxedFeasible dyn bdry pol ∧
    ∀ pol' : AffineFeedbackPolicy n m N, IsAffineRelaxedFeasible dyn bdry pol' →
      affineExpectedCost dyn weights bdry pol ≤ affineExpectedCost dyn weights bdry pol'

/-- Feasibility for the lifted non-convex equality formulation of the relaxed covariance steering
problem (`eq:finite-dim-nlp-relaxed-new`). -/
def IsLiftedRelaxedNLPFeasible (dyn : LinearStochasticDynamics n m M N)
    (bdry : CovarianceBoundary n) (pt : LiftedRelaxationPoint n m N) : Prop :=
  pt.μ 0 = bdry.μ₀ ∧
    pt.cov 0 = bdry.cov₀ ∧
    (∀ t : Fin (N + 1), (pt.cov t).PosDef) ∧
    (∀ k : Fin N, pt.μ k.succ = meanStep dyn k (pt.μ k.castSucc) (pt.uBar k)) ∧
    (∀ k : Fin N, pt.cov k.succ = liftedCovStep dyn k (pt.L k) (pt.cov k.castSucc)
      (pt.M k) (pt.X k) (pt.U k)) ∧
    (∀ k : Fin N, pt.M k = Matrix.quadOverLin (pt.L k)ᵀ (pt.cov k.castSucc)) ∧
    (∀ k : Fin N, pt.X k = vecOuter (pt.μ k.castSucc)) ∧
    (∀ k : Fin N, pt.U k = vecOuter (pt.uBar k)) ∧
    pt.μ (Fin.last N) = bdry.μd ∧
    pt.cov (Fin.last N) ≤ bdry.covd

/-- Optimality for the lifted non-convex equality formulation (`eq:finite-dim-nlp-relaxed-new`). -/
def IsLiftedRelaxedNLPOptimal (dyn : LinearStochasticDynamics n m M N)
    (weights : QuadraticCostWeights n m N) (bdry : CovarianceBoundary n)
    (pt : LiftedRelaxationPoint n m N) : Prop :=
  IsLiftedRelaxedNLPFeasible dyn bdry pt ∧
    ∀ pt' : LiftedRelaxationPoint n m N, IsLiftedRelaxedNLPFeasible dyn bdry pt' →
      liftedExpectedCost weights pt ≤ liftedExpectedCost weights pt'

/-- Feasibility for the relaxed semidefinite program (`eq:relaxed-finite-dim-opt-problem`) with
Schur-complement linear matrix inequalities. -/
def IsRelaxedSDPFeasible (dyn : LinearStochasticDynamics n m M N)
    (bdry : CovarianceBoundary n) (pt : LiftedRelaxationPoint n m N) : Prop :=
  pt.μ 0 = bdry.μ₀ ∧
    pt.cov 0 = bdry.cov₀ ∧
    (∀ k : Fin N, pt.μ k.succ = meanStep dyn k (pt.μ k.castSucc) (pt.uBar k)) ∧
    (∀ k : Fin N, pt.cov k.succ = liftedCovStep dyn k (pt.L k) (pt.cov k.castSucc)
      (pt.M k) (pt.X k) (pt.U k)) ∧
    (∀ k : Fin N, (Matrix.fromBlocks (pt.cov k.castSucc) (pt.L k)ᵀ (pt.L k) (pt.M k)).PosSemidef) ∧
    (∀ k : Fin N, (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (Matrix.of fun (_ : Fin 1) (i : Fin n) ↦ (pt.μ k.castSucc).ofLp i)
      (Matrix.of fun (i : Fin n) (_ : Fin 1) ↦ (pt.μ k.castSucc).ofLp i) (pt.X k)).PosSemidef) ∧
    (∀ k : Fin N, (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (Matrix.of fun (_ : Fin 1) (i : Fin m) ↦ (pt.uBar k).ofLp i)
      (Matrix.of fun (i : Fin m) (_ : Fin 1) ↦ (pt.uBar k).ofLp i) (pt.U k)).PosSemidef) ∧
    pt.μ (Fin.last N) = bdry.μd ∧
    pt.cov (Fin.last N) ≤ bdry.covd

/-- Optimality for the relaxed semidefinite program (`eq:relaxed-finite-dim-opt-problem`). -/
def IsRelaxedSDPOptimal (dyn : LinearStochasticDynamics n m M N)
    (weights : QuadraticCostWeights n m N) (bdry : CovarianceBoundary n)
    (pt : LiftedRelaxationPoint n m N) : Prop :=
  IsRelaxedSDPFeasible dyn bdry pt ∧
    ∀ pt' : LiftedRelaxationPoint n m N, IsRelaxedSDPFeasible dyn bdry pt' →
      liftedExpectedCost weights pt ≤ liftedExpectedCost weights pt'

end Propagation

/-! ### Closed-Loop Stochastic Trajectory and Second-Moment Identities -/

section StochasticRealization

variable {n m M N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Closed-loop random state trajectory $X_{0:N}$ under dynamics `dyn` and deterministic affine
state feedback `pol`. -/
def stochStateTraj (dyn : LinearStochasticDynamics n m M N) (μ₀ : EuclideanSpace ℝ (Fin n))
    (pol : AffineFeedbackPolicy n m N) (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (δ γ : Fin N → Fin M → Ω → ℝ) (w : Fin N → Ω → EuclideanSpace ℝ (Fin n)) :
    Fin (N + 1) → Ω → EuclideanSpace ℝ (Fin n)
  | ⟨0, _⟩ => x₀
  | ⟨k + 1, hk⟩ =>
      let idx : Fin N := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      let xk := stochStateTraj dyn μ₀ pol x₀ δ γ w ⟨k, Nat.lt_of_succ_lt hk⟩
      let μk := meanTraj dyn μ₀ pol.uBar ⟨k, Nat.lt_of_succ_lt hk⟩
      fun ω ↦
        let uk := pol.uBar idx + (pol.K idx).toEuclideanLin (xk ω - μk)
        (dyn.A idx).toEuclideanLin (xk ω) +
          (∑ l : Fin M, δ idx l ω • (dyn.aMult idx l).toEuclideanLin (xk ω)) +
          (dyn.B idx).toEuclideanLin uk +
          (∑ l : Fin M, γ idx l ω • (dyn.bMult idx l).toEuclideanLin uk) +
          w idx ω + dyn.d idx

/-- Closed-loop random control input trajectory $U_{0:N-1}$ under affine policy `pol`. -/
def stochInputTraj (dyn : LinearStochasticDynamics n m M N) (μ₀ : EuclideanSpace ℝ (Fin n))
    (pol : AffineFeedbackPolicy n m N) (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (δ γ : Fin N → Fin M → Ω → ℝ) (w : Fin N → Ω → EuclideanSpace ℝ (Fin n))
    (k : Fin N) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
  pol.uBar k +
    (pol.K k).toEuclideanLin
      (stochStateTraj dyn μ₀ pol x₀ δ γ w k.castSucc ω - meanTraj dyn μ₀ pol.uBar k.castSucc)

/-- Integrability of the real inner product of two `MemLp · 2` Euclidean random vectors. -/
lemma integrable_inner_of_memLp_two {d : ℕ} {P : Measure Ω}
    {f g : Ω → EuclideanSpace ℝ (Fin d)} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫) P := by
  have hcoord : ∀ i : Fin d, Integrable (fun ω ↦ f ω i * g ω i) P := by
    intro i
    have hfi : MemLp (fun ω ↦ f ω i) 2 P := by
      simpa only [EuclideanSpace.coe_proj] using
        hf.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
    have hgi : MemLp (fun ω ↦ g ω i) 2 P := by
      simpa only [EuclideanSpace.coe_proj] using
        hg.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
    exact hfi.integrable_mul hgi
  have hsum : Integrable (fun ω ↦ ∑ i : Fin d, f ω i * g ω i) P :=
    integrable_finsetSum _ fun i _ ↦ hcoord i
  refine hsum.congr (.of_forall fun ω ↦ ?_)
  simp [PiLp.inner_apply, mul_comm]

/-- Second-moment decomposition of a Euclidean quadratic form:
$\mathbb{E}[z^{\mathrm{T}} S z] = \mathrm{tr}(S (\mu_z \mu_z^{\mathrm{T}} + \mathrm{Cov}(z)))$. -/
theorem integral_inner_toEuclideanLin_eq_trace_mul_add_covMatrix
    {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {z : Ω → EuclideanSpace ℝ (Fin d)} (hz : MemLp z 2 P)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    (∫ ω, ⟪z ω, S.toEuclideanLin (z ω)⟫ ∂P) =
      (S * (vecOuter (∫ ω, z ω ∂P) + TauCeti.covMatrix (P.map z))).trace := by
  set m := ∫ ω, z ω ∂P
  have hint_z : Integrable z P := hz.integrable one_le_two
  have hc : MemLp (fun ω ↦ z ω - m) 2 P := hz.sub (memLp_const m)
  have hint_c : Integrable (fun ω ↦ z ω - m) P := hc.integrable one_le_two
  have h0 : ∫ ω, z ω - m ∂P = 0 := by
    rw [integral_sub hint_z (integrable_const m), integral_const, probReal_univ, one_smul]
    exact sub_self m
  have hcov : ∫ ω, ⟪S.toEuclideanLin (z ω - m), z ω - m⟫ ∂P =
      (S * TauCeti.covMatrix (P.map z)).trace :=
    TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix_map hz S
  have hlin_c : MemLp (fun ω ↦ S.toEuclideanLin (z ω - m)) 2 P :=
    hc.continuousLinearMap_comp (S.toEuclideanLin.toContinuousLinearMap)
  have hquad : Integrable (fun ω ↦ ⟪S.toEuclideanLin (z ω - m), z ω - m⟫) P :=
    integrable_inner_of_memLp_two hlin_c hc
  have hcross1 : Integrable (fun ω ↦ ⟪S.toEuclideanLin m, z ω - m⟫) P :=
    (hint_c.inner_const (S.toEuclideanLin m)).congr (.of_forall fun ω ↦ real_inner_comm _ _)
  have hcross2 : Integrable (fun ω ↦ ⟪S.toEuclideanLin (z ω - m), m⟫) P :=
    (hlin_c.integrable one_le_two).inner_const m
  have hexp (ω : Ω) :
      ⟪z ω, S.toEuclideanLin (z ω)⟫ =
        ⟪S.toEuclideanLin (z ω - m), z ω - m⟫ +
          ⟪S.toEuclideanLin m, z ω - m⟫ +
          ⟪S.toEuclideanLin (z ω - m), m⟫ +
          ⟪m, S.toEuclideanLin m⟫ := by
    have hz_eq : z ω = (z ω - m) + m := (sub_add_cancel (z ω) m).symm
    conv_lhs => rw [hz_eq]
    rw [real_inner_comm, map_add, inner_add_left, inner_add_right, inner_add_right,
      real_inner_comm m (S.toEuclideanLin m)]
    abel
  simp_rw [hexp]
  rw [integral_add (f := fun ω ↦ ⟪S.toEuclideanLin (z ω - m), z ω - m⟫ +
      ⟪S.toEuclideanLin m, z ω - m⟫ + ⟪S.toEuclideanLin (z ω - m), m⟫)
      ((hquad.add hcross1).add hcross2) (integrable_const _),
    integral_add (f := fun ω ↦ ⟪S.toEuclideanLin (z ω - m), z ω - m⟫ +
      ⟪S.toEuclideanLin m, z ω - m⟫) (hquad.add hcross1) hcross2,
    integral_add hquad hcross1,
    integral_const, probReal_univ, one_smul]
  have hc1 : ∫ ω, ⟪S.toEuclideanLin m, z ω - m⟫ ∂P = 0 := by
    rw [integral_inner hint_c, h0, inner_zero_right]
  have hc2 : ∫ ω, ⟪S.toEuclideanLin (z ω - m), m⟫ ∂P = 0 := by
    have hcomm : (fun ω ↦ ⟪S.toEuclideanLin (z ω - m), m⟫) =
        (fun ω ↦ ⟪m, S.toEuclideanLin (z ω - m)⟫) := funext fun ω ↦ real_inner_comm _ _
    rw [hcomm, integral_inner (hlin_c.integrable one_le_two)]
    have hlin_int : ∫ ω, (S.toEuclideanLin.toContinuousLinearMap) (z ω - m) ∂P = 0 := by
      rw [ContinuousLinearMap.integral_comp_comm _ hint_c, h0, map_zero]
    change ⟪m, ∫ ω, (S.toEuclideanLin.toContinuousLinearMap) (z ω - m) ∂P⟫ = 0
    rw [hlin_int, inner_zero_right]
  rw [hc1, hc2, hcov, ← trace_mul_vecOuter, Matrix.mul_add, Matrix.trace_add]
  ring

/-- Expected quadratic cost identity (`eq:quadratic-cost-transformations` and
`eq:calJdefinition`): when the state and input processes have the prescribed first and second
moments $(\mu_k, \Sigma_k)$ and $(\bar{u}_k, K_k \Sigma_k K_k^{\mathrm{T}})$, the expected
pathwise cost equals `affineExpectedCost`. -/
theorem integral_quadraticRunningCost_eq_affineExpectedCost
    {P : Measure Ω} [IsProbabilityMeasure P]
    (dyn : LinearStochasticDynamics n m M N)
    (weights : QuadraticCostWeights n m N) (bdry : CovarianceBoundary n)
    (pol : AffineFeedbackPolicy n m N)
    (u : Fin N → Ω → EuclideanSpace ℝ (Fin m))
    (x : Fin (N + 1) → Ω → EuclideanSpace ℝ (Fin n))
    (hu : ∀ k : Fin N, MemLp (u k) 2 P)
    (hx : ∀ k : Fin N, MemLp (x k.castSucc) 2 P)
    (hmean_u : ∀ k : Fin N, (∫ ω, u k ω ∂P) = pol.uBar k)
    (hcov_u : ∀ k : Fin N,
      TauCeti.covMatrix (P.map (u k)) =
        pol.K k * covTraj dyn bdry pol k.castSucc * (pol.K k)ᵀ)
    (hmean_x : ∀ k : Fin N, (∫ ω, x k.castSucc ω ∂P) = meanTraj dyn bdry.μ₀ pol.uBar k.castSucc)
    (hcov_x : ∀ k : Fin N,
      TauCeti.covMatrix (P.map (x k.castSucc)) = covTraj dyn bdry pol k.castSucc) :
    (∫ ω, quadraticRunningCost weights (fun k ↦ u k ω) (fun t ↦ x t ω) ∂P) =
      affineExpectedCost dyn weights bdry pol := by
  have hint_term (k : Fin N) :
      Integrable (fun ω ↦
        ⟪u k ω, (weights.R k).toEuclideanLin (u k ω)⟫ +
          ⟪x k.castSucc ω, (weights.Q k).toEuclideanLin (x k.castSucc ω)⟫) P := by
    have h1 : MemLp (fun ω ↦ (weights.R k).toEuclideanLin (u k ω)) 2 P :=
      (hu k).continuousLinearMap_comp (weights.R k).toEuclideanLin.toContinuousLinearMap
    have h2 : MemLp (fun ω ↦ (weights.Q k).toEuclideanLin (x k.castSucc ω)) 2 P :=
      (hx k).continuousLinearMap_comp (weights.Q k).toEuclideanLin.toContinuousLinearMap
    exact (integrable_inner_of_memLp_two (hu k) h1).add (integrable_inner_of_memLp_two (hx k) h2)
  unfold quadraticRunningCost affineExpectedCost
  rw [integral_finsetSum _ fun k _ ↦ hint_term k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : MemLp (fun ω ↦ (weights.R k).toEuclideanLin (u k ω)) 2 P :=
    (hu k).continuousLinearMap_comp (weights.R k).toEuclideanLin.toContinuousLinearMap
  have h2 : MemLp (fun ω ↦ (weights.Q k).toEuclideanLin (x k.castSucc ω)) 2 P :=
    (hx k).continuousLinearMap_comp (weights.Q k).toEuclideanLin.toContinuousLinearMap
  rw [integral_add (integrable_inner_of_memLp_two (hu k) h1)
      (integrable_inner_of_memLp_two (hx k) h2),
    integral_inner_toEuclideanLin_eq_trace_mul_add_covMatrix (hu k) (weights.R k),
    integral_inner_toEuclideanLin_eq_trace_mul_add_covMatrix (hx k) (weights.Q k),
    hmean_u k, hcov_u k, hmean_x k, hcov_x k]

end StochasticRealization

end Papers.arxiv_2210_01743
