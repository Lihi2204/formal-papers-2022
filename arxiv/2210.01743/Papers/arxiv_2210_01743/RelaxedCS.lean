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

public import «Papers».arxiv_2210_01743.Defs

/-!
# Relaxed Covariance Steering via Lossless Semidefinite Programming

This module formalizes Section III-A (`arXiv:2210.01743v1`) on the relaxed covariance steering
problem (Problem 2), where the terminal covariance assignment is relaxed to the Loewner inequality
$\Sigma_N \preceq \Sigma_{\mathrm{d}}$:

1. Schur-complement equivalences between the block linear matrix inequalities (Eqs.
   (15c)–(15g)) and the quadratic-over-linear / rank-one outer product inequalities
   (Eq. (14)).
2. Equivalence between the affine state-feedback nonlinear program (Eqs. (10a)–(10d))
   and the lifted equality-constrained program (Eqs. (13a)–(13h)) under positive definite state
   covariance trajectories.
3. Proposition 1: any optimal solution of the relaxed SDP (Eqs. (15a)–(15h)) satisfies the
   nonlinear rank-one and quadratic-over-linear equalities (Eqs. (13e)–(13g)) with zero
   relaxation gap, and therefore recovers an optimal affine state-feedback policy for Problem 2.

## Main declarations

- `fromBlocks_M_L_cov_posSemidef_iff`, `fromBlocks_vecOuter_posSemidef_iff`: Schur complement LMI
  equivalences for the lifted variables $(\mathbf{M}_k, \mathbf{X}_k, \mathbf{U}_k)$.
- `affineToLiftedPoint`, `liftedToAffinePolicy`: bidirectional maps between affine policies and
  lifted optimization variables.
- `IsAffineRelaxedFeasible.affineToLiftedPoint_feasible`,
  `IsLiftedRelaxedNLPFeasible.liftedToAffinePolicy_feasible`: feasibility and cost equivalence
  between Eqs. (10a)–(10d) and Eqs. (13a)–(13h).
- `proposition1_lossless_sdp_relaxed`: lossless SDP relaxation theorem (Proposition 1) proving
  that every optimal solution of Eqs. (15a)–(15h) achieves equality in the Schur-complement
  constraints and yields an optimal policy for Problem 2.
- `proposition1_nonvacuous`: unconditional non-degenerate joint-hypothesis witness inhabiting the
  hypotheses of `proposition1_lossless_sdp_relaxed`.

## Source correspondence

- Eq. (14): `fromBlocks_M_L_cov_posSemidef_iff`, `fromBlocks_vecOuter_posSemidef_iff`.
- Eqs. (10a)–(10d) and Eqs. (13a)–(13h): `affineToLiftedPoint`, `liftedToAffinePolicy`,
  `IsAffineRelaxedFeasible.affineToLiftedPoint_feasible`,
  `IsLiftedRelaxedNLPFeasible.liftedToAffinePolicy_feasible`.
- Proposition 1: `proposition1_lossless_sdp_relaxed`.
-/

public section

noncomputable section

open Matrix
open scoped MatrixOrder ComplexOrder

namespace Papers.arxiv_2210_01743

/-! ### Schur-Complement Linear Matrix Inequality Equivalences -/

section SchurEquivalences

/-- When $\Sigma_k \succ 0$, the block LMI
$\begin{bmatrix} \Sigma_k & L_k^{\mathrm{T}} \\ L_k & \mathbf{M}_k \end{bmatrix} \succeq 0$
is equivalent to $L_k \Sigma_k^{-1} L_k^{\mathrm{T}} \le \mathbf{M}_k$. -/
theorem fromBlocks_M_L_cov_posSemidef_iff {n m : ℕ}
    {covk : Matrix (Fin n) (Fin n) ℝ} (hcovk : covk.PosDef)
    (Lk : Matrix (Fin m) (Fin n) ℝ) (Mk : Matrix (Fin m) (Fin m) ℝ) :
    (Matrix.fromBlocks covk Lkᵀ Lk Mk).PosSemidef ↔
      Matrix.quadOverLin Lkᵀ covk ≤ Mk := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hcovk.posSemidef_fromBlocks_iff_quadOverLin_le Lkᵀ Mk

/-- Row-vector representation $v^{\mathrm{T}} \in \mathbb{R}^{1 \times d}$ of a Euclidean vector. -/
def rowVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : Matrix (Fin 1) (Fin d) ℝ :=
  Matrix.of fun _ i ↦ v.ofLp i

/-- `quadOverLin (rowVec v) 1` equals the rank-one outer product `vecOuter v`. -/
lemma quadOverLin_rowVec_one {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.quadOverLin (rowVec v) (1 : Matrix (Fin 1) (Fin 1) ℝ) = vecOuter v := by
  ext i j
  simp [Matrix.quadOverLin_def, rowVec, Matrix.mul_apply]

/-- The block LMI
$\begin{bmatrix} 1 & v^{\mathrm{T}} \\ v & \mathbf{Z} \end{bmatrix} \succeq 0$
is equivalent to $v v^{\mathrm{T}} \le \mathbf{Z}$. -/
theorem fromBlocks_vecOuter_posSemidef_iff {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d)) (Z : Matrix (Fin d) (Fin d) ℝ) :
    (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (Matrix.of fun (_ : Fin 1) (i : Fin d) ↦ v.ofLp i)
      (Matrix.of fun (i : Fin d) (_ : Fin 1) ↦ v.ofLp i) Z).PosSemidef ↔
      vecOuter v ≤ Z := by
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hconj : (rowVec v)ᴴ = Matrix.of fun (i : Fin d) (_ : Fin 1) ↦ v.ofLp i := by
    ext i j; simp [rowVec]
  have hrow : rowVec v = Matrix.of fun (_ : Fin 1) (i : Fin d) ↦ v.ofLp i := rfl
  rw [← hrow, ← hconj, h1.posSemidef_fromBlocks_iff_quadOverLin_le (rowVec v) Z,
    quadOverLin_rowVec_one]

/-- Every feasible point of the lifted equality NLP (Eqs. (13a)–(13h)) is feasible for the
relaxed SDP (Eqs. (15a)–(15h)). -/
theorem IsLiftedRelaxedNLPFeasible.isRelaxedSDPFeasible {n m M N : ℕ}
    {dyn : LinearStochasticDynamics n m M N} {bdry : CovarianceBoundary n}
    {pt : LiftedRelaxationPoint n m N} (hpt : IsLiftedRelaxedNLPFeasible dyn bdry pt) :
    IsRelaxedSDPFeasible dyn bdry pt := by
  rcases hpt with ⟨hμ0, hcov0, hcovpos, hμdyn, hcovdyn, hM, hX, hU, hμN, hcovN⟩
  refine ⟨hμ0, hcov0, hμdyn, hcovdyn, ?_, ?_, ?_, hμN, hcovN⟩
  · intro k
    rw [fromBlocks_M_L_cov_posSemidef_iff (hcovpos k)]
    exact le_of_eq (hM k).symm
  · intro k
    rw [fromBlocks_vecOuter_posSemidef_iff]
    exact le_of_eq (hX k).symm
  · intro k
    rw [fromBlocks_vecOuter_posSemidef_iff]
    exact le_of_eq (hU k).symm

end SchurEquivalences

/-! ### Equivalence Between Affine Policy NLP and Lifted Equality NLP -/

section LiftedEquivalence

variable {n m M N : ℕ}

/-- Lift a deterministic affine policy $(\bar{u}_k, K_k)$ to a `LiftedRelaxationPoint` via
$L_k = K_k \Sigma_k$, $\mathbf{M}_k = L_k \Sigma_k^{-1} L_k^{\mathrm{T}}$,
$\mathbf{X}_k = \mu_k \mu_k^{\mathrm{T}}$, and $\mathbf{U}_k = \bar{u}_k \bar{u}_k^{\mathrm{T}}$. -/
@[expose]
def affineToLiftedPoint (dyn : LinearStochasticDynamics n m M N)
    (bdry : CovarianceBoundary n) (pol : AffineFeedbackPolicy n m N) :
    LiftedRelaxationPoint n m N where
  uBar := pol.uBar
  μ := meanTraj dyn bdry.μ₀ pol.uBar
  L k := pol.K k * covTraj dyn bdry pol k.castSucc
  cov := covTraj dyn bdry pol
  M k := Matrix.quadOverLin (pol.K k * covTraj dyn bdry pol k.castSucc)ᵀ
    (covTraj dyn bdry pol k.castSucc)
  X k := vecOuter (meanTraj dyn bdry.μ₀ pol.uBar k.castSucc)
  U k := vecOuter (pol.uBar k)

/-- Inverse-free lift of an affine policy $(\bar{u}_k, K_k)$ using
$\mathbf{M}_k = K_k \Sigma_k K_k^{\mathrm{T}}$, valid even when $\Sigma_k$ is only positive
semidefinite. -/
@[expose]
def affineToSDPRelaxationPoint (dyn : LinearStochasticDynamics n m M N)
    (bdry : CovarianceBoundary n) (pol : AffineFeedbackPolicy n m N) :
    LiftedRelaxationPoint n m N where
  uBar := pol.uBar
  μ := meanTraj dyn bdry.μ₀ pol.uBar
  L k := pol.K k * covTraj dyn bdry pol k.castSucc
  cov := covTraj dyn bdry pol
  M k := pol.K k * covTraj dyn bdry pol k.castSucc * (pol.K k)ᵀ
  X k := vecOuter (meanTraj dyn bdry.μ₀ pol.uBar k.castSucc)
  U k := vecOuter (pol.uBar k)

/-- Recover a deterministic affine policy from a lifted point via $K_k = L_k \Sigma_k^{-1}$. -/
@[expose]
def liftedToAffinePolicy (pt : LiftedRelaxationPoint n m N) :
    AffineFeedbackPolicy n m N where
  uBar := pt.uBar
  K k := pt.L k * (pt.cov k.castSucc)⁻¹

/-- Identity `quadOverLin (K * cov)ᵀ cov = K * cov * Kᵀ` when `cov` is positive definite. -/
lemma quadOverLin_mul_posDef {cov : Matrix (Fin n) (Fin n) ℝ} (hcov : cov.PosDef)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.quadOverLin (K * cov)ᵀ cov = K * cov * Kᵀ := by
  have hsymm : covᵀ = cov := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hcov.isHermitian.eq
  have hinv : cov * cov⁻¹ = 1 :=
    Matrix.mul_nonsing_inv cov ((Matrix.isUnit_iff_isUnit_det cov).mp hcov.isUnit)
  calc
    Matrix.quadOverLin (K * cov)ᵀ cov = (K * cov) * cov⁻¹ * (K * cov)ᵀ := by
      simp [Matrix.quadOverLin_def, Matrix.conjTranspose_eq_transpose_of_trivial]
    _ = K * (cov * cov⁻¹) * (covᵀ * Kᵀ) := by
      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = K * cov * Kᵀ := by
      rw [hinv, Matrix.mul_one, hsymm, Matrix.mul_assoc]

/-- Identity `(L * cov⁻¹) * cov = L` when `cov` is positive definite. -/
lemma mul_inv_mul_of_posDef {cov : Matrix (Fin n) (Fin n) ℝ} (hcov : cov.PosDef)
    (L : Matrix (Fin m) (Fin n) ℝ) :
    L * cov⁻¹ * cov = L := by
  have hinv : cov⁻¹ * cov = 1 :=
    Matrix.nonsing_inv_mul cov ((Matrix.isUnit_iff_isUnit_det cov).mp hcov.isUnit)
  rw [Matrix.mul_assoc, hinv, Matrix.mul_one]

/-- Every feasible affine policy lifts via `affineToSDPRelaxationPoint` to a feasible point of
the relaxed SDP (Eqs. (15a)–(15h)) with equal objective value. -/
theorem IsAffineRelaxedFeasible.affineToSDPRelaxationPoint_feasible
    {dyn : LinearStochasticDynamics n m M N} {bdry : CovarianceBoundary n}
    {pol : AffineFeedbackPolicy n m N} (hpol : IsAffineRelaxedFeasible dyn bdry pol) :
    IsRelaxedSDPFeasible dyn bdry (affineToSDPRelaxationPoint dyn bdry pol) ∧
      ∀ weights : QuadraticCostWeights n m N,
        liftedExpectedCost weights (affineToSDPRelaxationPoint dyn bdry pol) =
          affineExpectedCost dyn weights bdry pol := by
  refine ⟨⟨rfl, rfl, fun _ ↦ rfl, ?_, ?_, ?_, ?_, hpol.1, hpol.2⟩, ?_⟩
  · intro k
    have hsymm : (covTraj dyn bdry pol k.castSucc).IsSymm :=
      (posSemidef_covTraj dyn bdry pol k.castSucc).isHermitian
    simp only [affineToSDPRelaxationPoint, covTraj_succ]
    exact (liftedCovStep_eq_covStep dyn k _ _ hsymm _ _).symm
  · intro k
    have hcovk := posSemidef_covTraj dyn bdry pol k.castSucc
    have hsymm : (covTraj dyn bdry pol k.castSucc).IsSymm := hcovk.isHermitian
    let C : Matrix (Fin n ⊕ Fin m) (Fin n) ℝ :=
      Matrix.of fun r c ↦ match r with
        | Sum.inl i => (1 : Matrix (Fin n) (Fin n) ℝ) i c
        | Sum.inr j => pol.K k j c
    have hblk :
        Matrix.fromBlocks
          ((affineToSDPRelaxationPoint dyn bdry pol).cov k.castSucc)
          ((affineToSDPRelaxationPoint dyn bdry pol).L k)ᵀ
          ((affineToSDPRelaxationPoint dyn bdry pol).L k)
          ((affineToSDPRelaxationPoint dyn bdry pol).M k) =
        C * covTraj dyn bdry pol k.castSucc * Cᵀ := by
      ext (i | i) (j | j) <;>
        simp [C, affineToSDPRelaxationPoint, Matrix.fromBlocks, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.one_apply, hsymm.apply]
    rw [hblk]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hcovk.mul_mul_conjTranspose_same C
  · intro k
    rw [fromBlocks_vecOuter_posSemidef_iff]
    exact le_rfl
  · intro k
    rw [fromBlocks_vecOuter_posSemidef_iff]
    exact le_rfl
  · intro weights
    simp only [liftedExpectedCost, affineExpectedCost, affineToSDPRelaxationPoint]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_comm (vecOuter (pol.uBar k)), add_comm (covTraj dyn bdry pol k.castSucc)]

/-- Lifting a feasible affine policy with positive-definite covariance trajectory yields a
feasible point of the lifted equality NLP (Eqs. (13a)–(13h)) with equal cost. -/
theorem IsAffineRelaxedFeasible.affineToLiftedPoint_feasible
    {dyn : LinearStochasticDynamics n m M N} {bdry : CovarianceBoundary n}
    {pol : AffineFeedbackPolicy n m N} (hpol : IsAffineRelaxedFeasible dyn bdry pol)
    (hcovpos : ∀ k : Fin N, (covTraj dyn bdry pol k.castSucc).PosDef) :
    IsLiftedRelaxedNLPFeasible dyn bdry (affineToLiftedPoint dyn bdry pol) ∧
      ∀ weights : QuadraticCostWeights n m N,
        liftedExpectedCost weights (affineToLiftedPoint dyn bdry pol) =
          affineExpectedCost dyn weights bdry pol := by
  refine ⟨⟨rfl, rfl, hcovpos, fun _ ↦ rfl, ?_, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    hpol.1, hpol.2⟩, ?_⟩
  · intro k
    have hsymm : (covTraj dyn bdry pol k.castSucc).IsSymm := (hcovpos k).isHermitian
    simp only [affineToLiftedPoint, covTraj_succ]
    rw [quadOverLin_mul_posDef (hcovpos k),
      liftedCovStep_eq_covStep dyn k _ _ hsymm]
  · intro weights
    simp only [liftedExpectedCost, affineExpectedCost, affineToLiftedPoint]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [quadOverLin_mul_posDef (hcovpos k), add_comm (vecOuter (pol.uBar k)),
      add_comm (covTraj dyn bdry pol k.castSucc)]

/-- Projecting a feasible lifted NLP point via $K_k = L_k \Sigma_k^{-1}$ yields a feasible
affine feedback policy for Problem 2 (Eqs. (4a)–(4c)) with equal cost. -/
theorem IsLiftedRelaxedNLPFeasible.liftedToAffinePolicy_feasible
    {dyn : LinearStochasticDynamics n m M N} {bdry : CovarianceBoundary n}
    {pt : LiftedRelaxationPoint n m N} (hpt : IsLiftedRelaxedNLPFeasible dyn bdry pt) :
    IsAffineRelaxedFeasible dyn bdry (liftedToAffinePolicy pt) ∧
      ∀ weights : QuadraticCostWeights n m N,
        affineExpectedCost dyn weights bdry (liftedToAffinePolicy pt) =
          liftedExpectedCost weights pt := by
  rcases hpt with ⟨hμ0, hcov0, hcovpos, hμdyn, hcovdyn, hM, hX, hU, hμN, hcovN⟩
  have hμ_eq : ∀ t : Fin (N + 1),
      meanTraj dyn bdry.μ₀ (liftedToAffinePolicy pt).uBar t = pt.μ t := by
    rintro ⟨k, hk⟩
    induction k with
    | zero => exact hμ0.symm
    | succ k ih =>
        let idx : Fin N := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        have hih : meanTraj dyn bdry.μ₀ (liftedToAffinePolicy pt).uBar idx.castSucc =
            pt.μ idx.castSucc := ih (Nat.lt_of_succ_lt hk)
        change meanStep dyn idx (meanTraj dyn bdry.μ₀ (liftedToAffinePolicy pt).uBar idx.castSucc)
          (pt.uBar idx) = pt.μ idx.succ
        rw [hih, hμdyn idx]
  have hcov_eq : ∀ t : Fin (N + 1),
      covTraj dyn bdry (liftedToAffinePolicy pt) t = pt.cov t := by
    rintro ⟨k, hk⟩
    induction k with
    | zero => exact hcov0.symm
    | succ k ih =>
        let idx : Fin N := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        have hprev : covTraj dyn bdry (liftedToAffinePolicy pt) idx.castSucc =
            pt.cov idx.castSucc := ih (Nat.lt_of_succ_lt hk)
        have hsymm : (pt.cov idx.castSucc).IsSymm := (hcovpos idx).isHermitian
        have hL_eq : (liftedToAffinePolicy pt).K idx * pt.cov idx.castSucc = pt.L idx :=
          mul_inv_mul_of_posDef (hcovpos idx) (pt.L idx)
        have hM_eq : (liftedToAffinePolicy pt).K idx * pt.cov idx.castSucc *
            ((liftedToAffinePolicy pt).K idx)ᵀ = pt.M idx := by
          calc
            (liftedToAffinePolicy pt).K idx * pt.cov idx.castSucc *
                ((liftedToAffinePolicy pt).K idx)ᵀ =
              Matrix.quadOverLin
                ((liftedToAffinePolicy pt).K idx * pt.cov idx.castSucc)ᵀ (pt.cov idx.castSucc) :=
                (quadOverLin_mul_posDef (hcovpos idx) _).symm
            _ = Matrix.quadOverLin (pt.L idx)ᵀ (pt.cov idx.castSucc) := by rw [hL_eq]
            _ = pt.M idx := (hM idx).symm
        change covStep dyn idx
          (meanTraj dyn bdry.μ₀ (liftedToAffinePolicy pt).uBar idx.castSucc)
          (covTraj dyn bdry (liftedToAffinePolicy pt) idx.castSucc)
          ((liftedToAffinePolicy pt).uBar idx) ((liftedToAffinePolicy pt).K idx) =
          pt.cov idx.succ
        rw [hμ_eq idx.castSucc, hprev,
          ← liftedCovStep_eq_covStep dyn idx (pt.μ idx.castSucc) (pt.cov idx.castSucc) hsymm
            ((liftedToAffinePolicy pt).uBar idx) ((liftedToAffinePolicy pt).K idx),
          hM_eq, hL_eq, ← hX idx]
        dsimp only [liftedToAffinePolicy]
        rw [← hU idx, ← hcovdyn idx]
  refine ⟨⟨by rw [hμ_eq, hμN], by rw [hcov_eq]; exact hcovN⟩, fun weights ↦ ?_⟩
  simp only [affineExpectedCost, liftedExpectedCost]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hM_eq : (liftedToAffinePolicy pt).K k * pt.cov k.castSucc *
      ((liftedToAffinePolicy pt).K k)ᵀ = pt.M k := by
    calc
      (liftedToAffinePolicy pt).K k * pt.cov k.castSucc *
          ((liftedToAffinePolicy pt).K k)ᵀ =
        Matrix.quadOverLin
          ((liftedToAffinePolicy pt).K k * pt.cov k.castSucc)ᵀ (pt.cov k.castSucc) :=
          (quadOverLin_mul_posDef (hcovpos k) _).symm
      _ = Matrix.quadOverLin (pt.L k)ᵀ (pt.cov k.castSucc) := by
          have hL_eq : (liftedToAffinePolicy pt).K k * pt.cov k.castSucc = pt.L k :=
            mul_inv_mul_of_posDef (hcovpos k) (pt.L k)
          rw [hL_eq]
      _ = pt.M k := (hM k).symm
  rw [hμ_eq k.castSucc, hcov_eq k.castSucc, hM_eq, ← hX k]
  dsimp only [liftedToAffinePolicy]
  rw [← hU k, add_comm (pt.cov k.castSucc)]

end LiftedEquivalence

/-! ### Proposition 1: Lossless Semidefinite Relaxation for Relaxed Covariance Steering -/

section Proposition1

/-- Block matrix `fromBlocks cov (K * cov)ᵀ (K * cov) (K * cov * Kᵀ + Δ)` is positive semidefinite
whenever `cov` and `Δ` are positive semidefinite, without requiring `cov` to be invertible. -/
private lemma posSemidef_fromBlocks_cong_add {n m : ℕ}
    {cov : Matrix (Fin n) (Fin n) ℝ} (hcov : cov.PosSemidef)
    (K : Matrix (Fin m) (Fin n) ℝ)
    {Δ : Matrix (Fin m) (Fin m) ℝ} (hΔ : Δ.PosSemidef) :
    (Matrix.fromBlocks cov (K * cov)ᵀ (K * cov) (K * cov * Kᵀ + Δ)).PosSemidef := by
  have hsymm : cov.IsSymm := hcov.isHermitian
  let C : Matrix (Fin n ⊕ Fin m) (Fin n) ℝ :=
    Matrix.of fun r c ↦ match r with
      | Sum.inl i => (1 : Matrix (Fin n) (Fin n) ℝ) i c
      | Sum.inr j => K j c
  let D : Matrix (Fin n ⊕ Fin m) (Fin m) ℝ :=
    Matrix.of fun r c ↦ match r with
      | Sum.inl _ => 0
      | Sum.inr j => (1 : Matrix (Fin m) (Fin m) ℝ) j c
  have hblk :
      Matrix.fromBlocks cov (K * cov)ᵀ (K * cov) (K * cov * Kᵀ + Δ) =
        C * cov * Cᵀ + D * Δ * Dᵀ := by
    ext (i | i) (j | j) <;>
      simp [C, D, Matrix.fromBlocks, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        hsymm.apply]
  rw [hblk]
  have h1 : (C * cov * Cᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hcov.mul_mul_conjTranspose_same C
  have h2 : (D * Δ * Dᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hΔ.mul_mul_conjTranspose_same D
  exact h1.add h2

variable {n m M N : ℕ}

/-- Recursive covariance sequence $\Sigma_t'$ generated by the single-stage perturbation at
`k₀ : Fin N` in the proof of Proposition 1. -/
def perturbedCovSeq (dyn : LinearStochasticDynamics n m M N)
    (sol : LiftedRelaxationPoint n m N) (k₀ : Fin N) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => sol.cov 0
  | k + 1 =>
      if hk : k < N then
        let idx : Fin N := ⟨k, hk⟩
        let prev := perturbedCovSeq dyn sol k₀ k
        let Lk : Matrix (Fin m) (Fin n) ℝ :=
          if k ≤ k₀.val then sol.L idx else sol.L idx * (sol.cov idx.castSucc)⁻¹ * prev
        let Mk : Matrix (Fin m) (Fin m) ℝ :=
          if k < k₀.val then sol.M idx
          else if idx = k₀ then Matrix.quadOverLin (sol.L k₀)ᵀ (sol.cov k₀.castSucc)
          else
            let Kidx := sol.L idx * (sol.cov idx.castSucc)⁻¹
            sol.M idx - Kidx * (sol.cov idx.castSucc - prev) * Kidxᵀ
        let Xk : Matrix (Fin n) (Fin n) ℝ :=
          if idx = k₀ then vecOuter (sol.μ k₀.castSucc) else sol.X idx
        let Uk : Matrix (Fin m) (Fin m) ℝ :=
          if idx = k₀ then vecOuter (sol.uBar k₀) else sol.U idx
        liftedCovStep dyn idx Lk prev Mk Xk Uk
      else 0

/-- Full perturbed `LiftedRelaxationPoint` constructed at a violation stage `k₀ : Fin N`. -/
def perturbedRelaxationPoint (dyn : LinearStochasticDynamics n m M N)
    (sol : LiftedRelaxationPoint n m N) (k₀ : Fin N) :
    LiftedRelaxationPoint n m N where
  uBar := sol.uBar
  μ := sol.μ
  L k := if k.val ≤ k₀.val then sol.L k
    else sol.L k * (sol.cov k.castSucc)⁻¹ * perturbedCovSeq dyn sol k₀ k.val
  cov t := perturbedCovSeq dyn sol k₀ t.val
  M k :=
    if k.val < k₀.val then sol.M k
    else if k = k₀ then Matrix.quadOverLin (sol.L k₀)ᵀ (sol.cov k₀.castSucc)
    else
      let Kk := sol.L k * (sol.cov k.castSucc)⁻¹
      sol.M k - Kk * (sol.cov k.castSucc - perturbedCovSeq dyn sol k₀ k.val) * Kkᵀ
  X k := if k = k₀ then vecOuter (sol.μ k₀.castSucc) else sol.X k
  U k := if k = k₀ then vecOuter (sol.uBar k₀) else sol.U k

lemma perturbedRelaxationPoint_cov_succ (dyn : LinearStochasticDynamics n m M N)
    (sol : LiftedRelaxationPoint n m N) (k₀ : Fin N) (k : Fin N) :
    (perturbedRelaxationPoint dyn sol k₀).cov k.succ =
      liftedCovStep dyn k
        ((perturbedRelaxationPoint dyn sol k₀).L k)
        ((perturbedRelaxationPoint dyn sol k₀).cov k.castSucc)
        ((perturbedRelaxationPoint dyn sol k₀).M k)
        ((perturbedRelaxationPoint dyn sol k₀).X k)
        ((perturbedRelaxationPoint dyn sol k₀).U k) := by
  simp [perturbedRelaxationPoint, perturbedCovSeq, k.isLt]

lemma perturbedRelaxationPoint_L_of_le (dyn : LinearStochasticDynamics n m M N)
    (sol : LiftedRelaxationPoint n m N) {k₀ k : Fin N} (hle : k.val ≤ k₀.val) :
    (perturbedRelaxationPoint dyn sol k₀).L k = sol.L k := by
  change (if k.val ≤ k₀.val then sol.L k else
    sol.L k * (sol.cov k.castSucc)⁻¹ * perturbedCovSeq dyn sol k₀ k.val) = sol.L k
  exact ite_eq_left_iff.mpr fun h ↦ absurd hle h

lemma perturbedRelaxationPoint_L_of_gt (dyn : LinearStochasticDynamics n m M N)
    (sol : LiftedRelaxationPoint n m N) {k₀ k : Fin N} (hgt : k₀.val < k.val) :
    (perturbedRelaxationPoint dyn sol k₀).L k =
      sol.L k * (sol.cov k.castSucc)⁻¹ * (perturbedRelaxationPoint dyn sol k₀).cov k.castSucc := by
  change (if k.val ≤ k₀.val then sol.L k else
    sol.L k * (sol.cov k.castSucc)⁻¹ * perturbedCovSeq dyn sol k₀ k.val) = _
  exact ite_eq_right_iff.mpr fun h ↦ absurd hgt (Nat.not_lt.mpr h)

lemma perturbedRelaxationPoint_M_of_lt (dyn : LinearStochasticDynamics n m M N)
    (sol : LiftedRelaxationPoint n m N) {k₀ k : Fin N} (hlt : k.val < k₀.val) :
    (perturbedRelaxationPoint dyn sol k₀).M k = sol.M k := by
  change (if k.val < k₀.val then sol.M k else if k = k₀ then
    Matrix.quadOverLin (sol.L k₀)ᵀ (sol.cov k₀.castSucc) else
    sol.M k - (sol.L k * (sol.cov k.castSucc)⁻¹) *
      (sol.cov k.castSucc - perturbedCovSeq dyn sol k₀ k.val) *
      (sol.L k * (sol.cov k.castSucc)⁻¹)ᵀ) = sol.M k
  exact ite_eq_left_iff.mpr fun h ↦ absurd hlt h

lemma perturbedRelaxationPoint_M_self (dyn : LinearStochasticDynamics n m M N)
    (sol : LiftedRelaxationPoint n m N) (k₀ : Fin N) :
    (perturbedRelaxationPoint dyn sol k₀).M k₀ =
      Matrix.quadOverLin (sol.L k₀)ᵀ (sol.cov k₀.castSucc) := by
  change (if k₀.val < k₀.val then sol.M k₀ else if k₀ = k₀ then
    Matrix.quadOverLin (sol.L k₀)ᵀ (sol.cov k₀.castSucc) else _) = _
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

lemma perturbedRelaxationPoint_M_of_gt (dyn : LinearStochasticDynamics n m M N)
    (sol : LiftedRelaxationPoint n m N) {k₀ k : Fin N} (hgt : k₀.val < k.val) :
    (perturbedRelaxationPoint dyn sol k₀).M k =
      sol.M k - (sol.L k * (sol.cov k.castSucc)⁻¹) *
        (sol.cov k.castSucc - (perturbedRelaxationPoint dyn sol k₀).cov k.castSucc) *
        (sol.L k * (sol.cov k.castSucc)⁻¹)ᵀ := by
  have hne : k ≠ k₀ := fun h ↦ hgt.ne' (congr_arg Fin.val h)
  change (if k.val < k₀.val then sol.M k else if k = k₀ then
    Matrix.quadOverLin (sol.L k₀)ᵀ (sol.cov k₀.castSucc) else
    sol.M k - (sol.L k * (sol.cov k.castSucc)⁻¹) *
      (sol.cov k.castSucc - perturbedCovSeq dyn sol k₀ k.val) *
      (sol.L k * (sol.cov k.castSucc)⁻¹)ᵀ) = _
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt.mpr (le_of_lt hgt)),
    ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  rfl

lemma perturbedRelaxationPoint_X_self (dyn : LinearStochasticDynamics n m M N)
    (sol : LiftedRelaxationPoint n m N) (k₀ : Fin N) :
    (perturbedRelaxationPoint dyn sol k₀).X k₀ = vecOuter (sol.μ k₀.castSucc) := by
  rw [show (perturbedRelaxationPoint dyn sol k₀).X k₀ =
    if k₀ = k₀ then vecOuter (sol.μ k₀.castSucc) else sol.X k₀ from rfl]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

lemma perturbedRelaxationPoint_X_of_ne (dyn : LinearStochasticDynamics n m M N)
    (sol : LiftedRelaxationPoint n m N) {k₀ k : Fin N} (hne : k ≠ k₀) :
    (perturbedRelaxationPoint dyn sol k₀).X k = sol.X k := by
  rw [show (perturbedRelaxationPoint dyn sol k₀).X k =
    if k = k₀ then vecOuter (sol.μ k₀.castSucc) else sol.X k from rfl]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hne

lemma perturbedRelaxationPoint_U_self (dyn : LinearStochasticDynamics n m M N)
    (sol : LiftedRelaxationPoint n m N) (k₀ : Fin N) :
    (perturbedRelaxationPoint dyn sol k₀).U k₀ = vecOuter (sol.uBar k₀) := by
  rw [show (perturbedRelaxationPoint dyn sol k₀).U k₀ =
    if k₀ = k₀ then vecOuter (sol.uBar k₀) else sol.U k₀ from rfl]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

lemma perturbedRelaxationPoint_U_of_ne (dyn : LinearStochasticDynamics n m M N)
    (sol : LiftedRelaxationPoint n m N) {k₀ k : Fin N} (hne : k ≠ k₀) :
    (perturbedRelaxationPoint dyn sol k₀).U k = sol.U k := by
  rw [show (perturbedRelaxationPoint dyn sol k₀).U k =
    if k = k₀ then vecOuter (sol.uBar k₀) else sol.U k from rfl]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hne

/-- **Proposition 1**:
Suppose `sol` is an optimal solution of the relaxed semidefinite program
(Eqs. (15a)–(15h)) with strictly positive-definite state and control cost weights ($R_k \succ 0$,
$Q_k \succ 0$, as used at `main.tex:312`), and positive-definite state covariances
$\Sigma_k \succ 0$ for $k \in \{0, \dots, N-1\}$.
Then:
1. All three Schur-complement inequalities hold with equality:
   $\mathbf{M}_k = L_k \Sigma_k^{-1} L_k^{\mathrm{T}}$, $\mathbf{X}_k = \mu_k \mu_k^{\mathrm{T}}$,
   and $\mathbf{U}_k = \bar{u}_k \bar{u}_k^{\mathrm{T}}$ for every $k \in \{0, \dots, N-1\}$.
2. `sol` is optimal for the lifted nonlinear program (Eqs. (13a)–(13h)).
3. The recovered affine state-feedback policy $K_k = L_k \Sigma_k^{-1}$ is optimal for the
   relaxed covariance steering problem (Problem 2 / Eqs. (10a)–(10d)). -/
theorem proposition1_lossless_sdp_relaxed
    (dyn : LinearStochasticDynamics n m M N)
    (weights : QuadraticCostWeights n m N)
    (hQpos : ∀ k : Fin N, (weights.Q k).PosDef)
    (bdry : CovarianceBoundary n)
    (sol : LiftedRelaxationPoint n m N)
    (hopt : IsRelaxedSDPOptimal dyn weights bdry sol)
    (hcovpos : ∀ k : Fin N, (sol.cov k.castSucc).PosDef) :
    (∀ k : Fin N, sol.M k = Matrix.quadOverLin (sol.L k)ᵀ (sol.cov k.castSucc)) ∧
      (∀ k : Fin N, sol.X k = vecOuter (sol.μ k.castSucc)) ∧
      (∀ k : Fin N, sol.U k = vecOuter (sol.uBar k)) ∧
      IsLiftedRelaxedNLPOptimal dyn weights bdry sol ∧
      IsAffineRelaxedOptimal dyn weights bdry (liftedToAffinePolicy sol) := by
  rcases hopt with ⟨hfeas, hmin⟩
  rcases hfeas with ⟨hμ0, hcov0, hμdyn, hcovdyn, hM_lmi, hX_lmi, hU_lmi, hμN, hcovN⟩
  have hM_le : ∀ k : Fin N, Matrix.quadOverLin (sol.L k)ᵀ (sol.cov k.castSucc) ≤ sol.M k :=
    fun k ↦ (fromBlocks_M_L_cov_posSemidef_iff (hcovpos k) _ _).mp (hM_lmi k)
  have hX_le : ∀ k : Fin N, vecOuter (sol.μ k.castSucc) ≤ sol.X k :=
    fun k ↦ (fromBlocks_vecOuter_posSemidef_iff _ _).mp (hX_lmi k)
  have hU_le : ∀ k : Fin N, vecOuter (sol.uBar k) ≤ sol.U k :=
    fun k ↦ (fromBlocks_vecOuter_posSemidef_iff _ _).mp (hU_lmi k)
  have htight : ∀ k₀ : Fin N,
      sol.M k₀ = Matrix.quadOverLin (sol.L k₀)ᵀ (sol.cov k₀.castSucc) ∧
      sol.X k₀ = vecOuter (sol.μ k₀.castSucc) ∧
      sol.U k₀ = vecOuter (sol.uBar k₀) := by
    intro k₀
    by_contra hnot
    let pt' := perturbedRelaxationPoint dyn sol k₀
    have hcov_eq_le : ∀ (t : ℕ) (ht : t < N + 1), t ≤ k₀.val →
        pt'.cov ⟨t, ht⟩ = sol.cov ⟨t, ht⟩ := by
      intro t
      induction t with
      | zero => intro _ _; exact rfl
      | succ t ih =>
          intro ht hle
          let idx : Fin N := ⟨t, Nat.lt_of_succ_lt_succ ht⟩
          change pt'.cov idx.succ = sol.cov idx.succ
          have hlt : idx.val < k₀.val := hle
          have hne : idx ≠ k₀ := fun h ↦ hlt.ne (congr_arg Fin.val h)
          have hih : pt'.cov idx.castSucc = sol.cov idx.castSucc :=
            ih (Nat.lt_of_succ_lt ht) (Nat.le_of_succ_le hle)
          calc
            pt'.cov idx.succ = liftedCovStep dyn idx (pt'.L idx) (pt'.cov idx.castSucc)
                (pt'.M idx) (pt'.X idx) (pt'.U idx) :=
              perturbedRelaxationPoint_cov_succ dyn sol k₀ idx
            _ = liftedCovStep dyn idx (sol.L idx) (sol.cov idx.castSucc)
                (sol.M idx) (sol.X idx) (sol.U idx) := by
              rw [perturbedRelaxationPoint_L_of_le dyn sol (le_of_lt hlt), hih,
                perturbedRelaxationPoint_M_of_lt dyn sol hlt,
                perturbedRelaxationPoint_X_of_ne dyn sol hne,
                perturbedRelaxationPoint_U_of_ne dyn sol hne]
            _ = sol.cov idx.succ := (hcovdyn idx).symm
    have hcov'_psd : ∀ t : Fin (N + 1), (pt'.cov t).PosSemidef := by
      rintro ⟨t, ht⟩
      induction t with
      | zero => exact hcov0 ▸ bdry.hCov₀.posSemidef
      | succ t ih =>
          let idx : Fin N := ⟨t, Nat.lt_of_succ_lt_succ ht⟩
          change (pt'.cov idx.succ).PosSemidef
          by_cases hle : t + 1 ≤ k₀.val
          · rw [show pt'.cov idx.succ = pt'.cov ⟨t + 1, ht⟩ from rfl,
              hcov_eq_le (t + 1) ht hle]
            exact (hcovpos ⟨t + 1, lt_of_le_of_lt hle k₀.isLt⟩).posSemidef
          · by_cases heq : t = k₀.val
            · have hidx : idx = k₀ := Fin.ext heq
              subst hidx
              have hprev : pt'.cov idx.castSucc = sol.cov idx.castSucc :=
                hcov_eq_le idx.val (Nat.lt_of_succ_lt ht) (le_refl idx.val)
              have hL_eq : pt'.L idx = sol.L idx :=
                perturbedRelaxationPoint_L_of_le dyn sol (le_refl idx.val)
              have hM_pt : pt'.M idx =
                  Matrix.quadOverLin (sol.L idx)ᵀ (sol.cov idx.castSucc) :=
                perturbedRelaxationPoint_M_self dyn sol idx
              have hX_pt : pt'.X idx = vecOuter (sol.μ idx.castSucc) :=
                perturbedRelaxationPoint_X_self dyn sol idx
              have hU_pt : pt'.U idx = vecOuter (sol.uBar idx) :=
                perturbedRelaxationPoint_U_self dyn sol idx
              let Kidx := sol.L idx * (sol.cov idx.castSucc)⁻¹
              have hL_K : Kidx * sol.cov idx.castSucc = sol.L idx :=
                mul_inv_mul_of_posDef (hcovpos idx) (sol.L idx)
              have hM_K : Matrix.quadOverLin (sol.L idx)ᵀ (sol.cov idx.castSucc) =
                  Kidx * sol.cov idx.castSucc * Kidxᵀ := by
                rw [← hL_K, quadOverLin_mul_posDef (hcovpos idx) Kidx]
              rw [perturbedRelaxationPoint_cov_succ dyn sol idx idx,
                hL_eq, hprev, hM_pt, hX_pt, hU_pt, hM_K, ← hL_K,
                liftedCovStep_eq_covStep dyn idx (sol.μ idx.castSucc) (sol.cov idx.castSucc)
                  (hcovpos idx).isHermitian (sol.uBar idx) Kidx]
              exact posSemidef_covStep dyn idx _ (hcovpos idx).posSemidef _ _
            · have hgt : k₀.val < idx.val := by
                change k₀.val < t
                omega
              have hne : idx ≠ k₀ := fun h ↦ hgt.ne' (congr_arg Fin.val h)
              have hprev_psd : (pt'.cov idx.castSucc).PosSemidef :=
                ih (Nat.lt_of_succ_lt ht)
              have hsymm_pt : (pt'.cov idx.castSucc)ᵀ = pt'.cov idx.castSucc := by
                simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
                  hprev_psd.isHermitian.eq
              let Kidx := sol.L idx * (sol.cov idx.castSucc)⁻¹
              let Δidx := sol.M idx - Matrix.quadOverLin (sol.L idx)ᵀ (sol.cov idx.castSucc)
              have hΔidx : Δidx.PosSemidef := Matrix.le_iff.mp (hM_le idx)
              have hL_pt : pt'.L idx = Kidx * pt'.cov idx.castSucc :=
                perturbedRelaxationPoint_L_of_gt dyn sol hgt
              have hqol : Matrix.quadOverLin (sol.L idx)ᵀ (sol.cov idx.castSucc) =
                  Kidx * sol.cov idx.castSucc * Kidxᵀ := by
                have hL : Kidx * sol.cov idx.castSucc = sol.L idx :=
                  mul_inv_mul_of_posDef (hcovpos idx) (sol.L idx)
                rw [← hL, quadOverLin_mul_posDef (hcovpos idx) Kidx]
              have hM_pt : pt'.M idx = Kidx * pt'.cov idx.castSucc * Kidxᵀ + Δidx := by
                rw [perturbedRelaxationPoint_M_of_gt dyn sol hgt]
                change sol.M idx - Kidx * (sol.cov idx.castSucc - pt'.cov idx.castSucc) * Kidxᵀ =
                  Kidx * pt'.cov idx.castSucc * Kidxᵀ +
                    (sol.M idx - Matrix.quadOverLin (sol.L idx)ᵀ (sol.cov idx.castSucc))
                rw [hqol]
                simp only [Matrix.sub_mul, Matrix.mul_sub]
                abel
              have hX_eq : pt'.X idx = sol.X idx :=
                perturbedRelaxationPoint_X_of_ne dyn sol hne
              have hU_eq : pt'.U idx = sol.U idx :=
                perturbedRelaxationPoint_U_of_ne dyn sol hne
              have hX_psd : (sol.X idx).PosSemidef := by
                have h := (posSemidef_vecOuter (sol.μ idx.castSucc)).add
                  (Matrix.le_iff.mp (hX_le idx))
                rwa [add_sub_cancel] at h
              have hU_psd : (sol.U idx).PosSemidef := by
                have h := (posSemidef_vecOuter (sol.uBar idx)).add
                  (Matrix.le_iff.mp (hU_le idx))
                rwa [add_sub_cancel] at h
              have hstep : pt'.cov idx.succ =
                  (dyn.A idx + dyn.B idx * Kidx) * pt'.cov idx.castSucc *
                    (dyn.A idx + dyn.B idx * Kidx)ᵀ +
                  dyn.B idx * Δidx * (dyn.B idx)ᵀ +
                  dyn.W idx +
                  (∑ l : Fin M, dyn.bMult idx l *
                    (Kidx * pt'.cov idx.castSucc * Kidxᵀ + Δidx + sol.U idx) *
                    (dyn.bMult idx l)ᵀ) +
                  (∑ l : Fin M, dyn.aMult idx l *
                    (pt'.cov idx.castSucc + sol.X idx) * (dyn.aMult idx l)ᵀ) := by
                rw [perturbedRelaxationPoint_cov_succ dyn sol k₀ idx,
                  hL_pt, hM_pt, hX_eq, hU_eq]
                simp only [liftedCovStep_def, Matrix.transpose_add, Matrix.transpose_mul,
                  hsymm_pt, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc]
                abel
              rw [hstep]
              refine ((((posSemidef_cong _ hprev_psd).add (posSemidef_cong _ hΔidx)).add
                (dyn.hW idx)).add ?_).add ?_
              · refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
                  Matrix.PosSemidef.zero fun l _ ↦
                  posSemidef_cong _ (((posSemidef_cong Kidx hprev_psd).add hΔidx).add hU_psd)
              · refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
                  Matrix.PosSemidef.zero fun l _ ↦
                  posSemidef_cong _ (hprev_psd.add hX_psd)
    have hcov_le : ∀ t : Fin (N + 1), pt'.cov t ≤ sol.cov t := by
      rintro ⟨t, ht⟩
      induction t with
      | zero => exact le_rfl
      | succ t ih =>
          let idx : Fin N := ⟨t, Nat.lt_of_succ_lt_succ ht⟩
          change pt'.cov idx.succ ≤ sol.cov idx.succ
          by_cases hle : t + 1 ≤ k₀.val
          · exact le_of_eq (hcov_eq_le (t + 1) ht hle)
          · by_cases heq : t = k₀.val
            · have hidx : idx = k₀ := Fin.ext heq
              subst hidx
              have hprev : pt'.cov idx.castSucc = sol.cov idx.castSucc :=
                hcov_eq_le idx.val (Nat.lt_of_succ_lt ht) (le_refl idx.val)
              have hL_eq : pt'.L idx = sol.L idx :=
                perturbedRelaxationPoint_L_of_le dyn sol (le_refl idx.val)
              have hM_pt : pt'.M idx =
                  Matrix.quadOverLin (sol.L idx)ᵀ (sol.cov idx.castSucc) :=
                perturbedRelaxationPoint_M_self dyn sol idx
              have hX_pt : pt'.X idx = vecOuter (sol.μ idx.castSucc) :=
                perturbedRelaxationPoint_X_self dyn sol idx
              have hU_pt : pt'.U idx = vecOuter (sol.uBar idx) :=
                perturbedRelaxationPoint_U_self dyn sol idx
              rw [Matrix.le_iff]
              have hdiff : sol.cov idx.succ - pt'.cov idx.succ =
                  dyn.B idx * (sol.M idx - pt'.M idx) * (dyn.B idx)ᵀ +
                    (∑ l : Fin M, dyn.bMult idx l *
                      ((sol.M idx - pt'.M idx) + (sol.U idx - pt'.U idx)) *
                      (dyn.bMult idx l)ᵀ) +
                    (∑ l : Fin M, dyn.aMult idx l *
                      (sol.X idx - pt'.X idx) * (dyn.aMult idx l)ᵀ) := by
                rw [hcovdyn idx, perturbedRelaxationPoint_cov_succ dyn sol idx idx, hL_eq, hprev]
                simp only [liftedCovStep_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
                  Matrix.add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
                abel
              rw [hdiff]
              have hdM : (sol.M idx - pt'.M idx).PosSemidef := by
                rw [hM_pt, ← Matrix.le_iff]; exact hM_le idx
              have hdX : (sol.X idx - pt'.X idx).PosSemidef := by
                rw [hX_pt, ← Matrix.le_iff]; exact hX_le idx
              have hdU : (sol.U idx - pt'.U idx).PosSemidef := by
                rw [hU_pt, ← Matrix.le_iff]; exact hU_le idx
              refine ((posSemidef_cong _ hdM).add ?_).add ?_
              · refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
                  Matrix.PosSemidef.zero fun l _ ↦ posSemidef_cong _ (hdM.add hdU)
              · refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
                  Matrix.PosSemidef.zero fun l _ ↦ posSemidef_cong _ hdX
            · have hgt : k₀.val < idx.val := by
                change k₀.val < t
                omega
              have hne : idx ≠ k₀ := fun h ↦ hgt.ne' (congr_arg Fin.val h)
              have hprev_le : pt'.cov idx.castSucc ≤ sol.cov idx.castSucc :=
                ih (Nat.lt_of_succ_lt ht)
              let Kidx := sol.L idx * (sol.cov idx.castSucc)⁻¹
              have hL_pt : pt'.L idx = Kidx * pt'.cov idx.castSucc :=
                perturbedRelaxationPoint_L_of_gt dyn sol hgt
              have hL_sol : sol.L idx = Kidx * sol.cov idx.castSucc :=
                (mul_inv_mul_of_posDef (hcovpos idx) (sol.L idx)).symm
              have hM_pt : pt'.M idx =
                  sol.M idx - Kidx * (sol.cov idx.castSucc - pt'.cov idx.castSucc) * Kidxᵀ :=
                perturbedRelaxationPoint_M_of_gt dyn sol hgt
              have hX_eq : pt'.X idx = sol.X idx :=
                perturbedRelaxationPoint_X_of_ne dyn sol hne
              have hU_eq : pt'.U idx = sol.U idx :=
                perturbedRelaxationPoint_U_of_ne dyn sol hne
              have hsymm_sol : (sol.cov idx.castSucc)ᵀ = sol.cov idx.castSucc := by
                simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
                  (hcovpos idx).isHermitian.eq
              have hsymm_pt : ((perturbedRelaxationPoint dyn sol k₀).cov idx.castSucc)ᵀ =
                  (perturbedRelaxationPoint dyn sol k₀).cov idx.castSucc := by
                simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
                  (hcov'_psd idx.castSucc).isHermitian.eq
              have hdcov : (sol.cov idx.castSucc - pt'.cov idx.castSucc).PosSemidef :=
                Matrix.le_iff.mp hprev_le
              rw [Matrix.le_iff]
              have hdiff : sol.cov idx.succ - pt'.cov idx.succ =
                  (dyn.A idx + dyn.B idx * Kidx) *
                    (sol.cov idx.castSucc - pt'.cov idx.castSucc) *
                    (dyn.A idx + dyn.B idx * Kidx)ᵀ +
                  (∑ l : Fin M, dyn.bMult idx l *
                    (Kidx * (sol.cov idx.castSucc - pt'.cov idx.castSucc) * Kidxᵀ) *
                    (dyn.bMult idx l)ᵀ) +
                  (∑ l : Fin M, dyn.aMult idx l *
                    (sol.cov idx.castSucc - pt'.cov idx.castSucc) * (dyn.aMult idx l)ᵀ) := by
                rw [hcovdyn idx, perturbedRelaxationPoint_cov_succ dyn sol k₀ idx,
                  hM_pt, hX_eq, hU_eq, hL_sol, hL_pt]
                dsimp only [pt']
                simp only [liftedCovStep_def, Matrix.transpose_add, Matrix.transpose_mul,
                  hsymm_sol, hsymm_pt, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
                  Matrix.mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
                  ← Matrix.mul_assoc]
                abel
              rw [hdiff]
              refine ((posSemidef_cong _ hdcov).add ?_).add ?_
              · refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
                  Matrix.PosSemidef.zero fun l _ ↦ posSemidef_cong _ (posSemidef_cong Kidx hdcov)
              · refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
                  Matrix.PosSemidef.zero fun l _ ↦ posSemidef_cong _ hdcov
    have hpt'_feas : IsRelaxedSDPFeasible dyn bdry pt' := by
      refine ⟨hμ0, hcov0, hμdyn,
        fun k ↦ perturbedRelaxationPoint_cov_succ dyn sol k₀ k, ?_, ?_, ?_, hμN,
        (hcov_le (Fin.last N)).trans hcovN⟩
      · intro k
        by_cases hlt : k.val < k₀.val
        · have hprev : pt'.cov k.castSucc = sol.cov k.castSucc :=
            hcov_eq_le k.val (Nat.lt_of_succ_lt k.succ.isLt) (le_of_lt hlt)
          rw [perturbedRelaxationPoint_M_of_lt dyn sol hlt,
            perturbedRelaxationPoint_L_of_le dyn sol (le_of_lt hlt), hprev]
          exact hM_lmi k
        · by_cases hk : k = k₀
          · subst hk
            have hprev : pt'.cov k.castSucc = sol.cov k.castSucc :=
              hcov_eq_le k.val (Nat.lt_of_succ_lt k.succ.isLt) (le_refl k.val)
            rw [perturbedRelaxationPoint_M_self dyn sol k,
              perturbedRelaxationPoint_L_of_le dyn sol (le_refl k.val), hprev,
              fromBlocks_M_L_cov_posSemidef_iff (hcovpos k)]
          · have hgt : k₀.val < k.val := by
              have hne_val : k.val ≠ k₀.val := fun h ↦ hk (Fin.ext h)
              omega
            let Kk := sol.L k * (sol.cov k.castSucc)⁻¹
            let Δk := sol.M k - Matrix.quadOverLin (sol.L k)ᵀ (sol.cov k.castSucc)
            have hΔk : Δk.PosSemidef := Matrix.le_iff.mp (hM_le k)
            have hqol : Matrix.quadOverLin (sol.L k)ᵀ (sol.cov k.castSucc) =
                Kk * sol.cov k.castSucc * Kkᵀ := by
              have hL : Kk * sol.cov k.castSucc = sol.L k :=
                mul_inv_mul_of_posDef (hcovpos k) (sol.L k)
              rw [← hL, quadOverLin_mul_posDef (hcovpos k) Kk]
            have hM_pt : pt'.M k = Kk * pt'.cov k.castSucc * Kkᵀ + Δk := by
              rw [perturbedRelaxationPoint_M_of_gt dyn sol hgt]
              change sol.M k - Kk * (sol.cov k.castSucc - pt'.cov k.castSucc) * Kkᵀ =
                Kk * pt'.cov k.castSucc * Kkᵀ +
                  (sol.M k - Matrix.quadOverLin (sol.L k)ᵀ (sol.cov k.castSucc))
              rw [hqol]
              simp only [Matrix.sub_mul, Matrix.mul_sub]
              abel
            rw [perturbedRelaxationPoint_L_of_gt dyn sol hgt, hM_pt]
            exact posSemidef_fromBlocks_cong_add (hcov'_psd k.castSucc) Kk hΔk
      · intro k
        rw [fromBlocks_vecOuter_posSemidef_iff]
        by_cases hk : k = k₀
        · subst hk; rw [perturbedRelaxationPoint_X_self]; exact le_rfl
        · rw [perturbedRelaxationPoint_X_of_ne dyn sol hk]; exact hX_le k
      · intro k
        rw [fromBlocks_vecOuter_posSemidef_iff]
        by_cases hk : k = k₀
        · subst hk; rw [perturbedRelaxationPoint_U_self]; exact le_rfl
        · rw [perturbedRelaxationPoint_U_of_ne dyn sol hk]; exact hU_le k
    have hstage_le : ∀ k : Fin N,
        ((weights.R k * (pt'.U k + pt'.M k)).trace +
          (weights.Q k * (pt'.cov k.castSucc + pt'.X k)).trace) ≤
        ((weights.R k * (sol.U k + sol.M k)).trace +
          (weights.Q k * (sol.cov k.castSucc + sol.X k)).trace) := by
      intro k
      have hdcov : (sol.cov k.castSucc - pt'.cov k.castSucc).PosSemidef :=
        Matrix.le_iff.mp (hcov_le k.castSucc)
      have hdM : (sol.M k - pt'.M k).PosSemidef := by
        by_cases hlt : k.val < k₀.val
        · rw [perturbedRelaxationPoint_M_of_lt dyn sol hlt, sub_self]; exact Matrix.PosSemidef.zero
        · by_cases hk : k = k₀
          · subst hk
            rw [perturbedRelaxationPoint_M_self, ← Matrix.le_iff]; exact hM_le k
          · have hgt : k₀.val < k.val := by
              have hne_val : k.val ≠ k₀.val := fun h ↦ hk (Fin.ext h)
              omega
            let Kk := sol.L k * (sol.cov k.castSucc)⁻¹
            have hsubM : sol.M k - pt'.M k =
                Kk * (sol.cov k.castSucc - pt'.cov k.castSucc) * Kkᵀ := by
              rw [perturbedRelaxationPoint_M_of_gt dyn sol hgt]; abel
            rw [hsubM]
            exact posSemidef_cong Kk hdcov
      have hdX : (sol.X k - pt'.X k).PosSemidef := by
        by_cases hk : k = k₀
        · subst hk
          rw [perturbedRelaxationPoint_X_self, ← Matrix.le_iff]; exact hX_le k
        · rw [perturbedRelaxationPoint_X_of_ne dyn sol hk, sub_self]; exact Matrix.PosSemidef.zero
      have hdU : (sol.U k - pt'.U k).PosSemidef := by
        by_cases hk : k = k₀
        · subst hk
          rw [perturbedRelaxationPoint_U_self, ← Matrix.le_iff]; exact hU_le k
        · rw [perturbedRelaxationPoint_U_of_ne dyn sol hk, sub_self]; exact Matrix.PosSemidef.zero
      have hR_nonneg : 0 ≤ (weights.R k * ((sol.U k - pt'.U k) + (sol.M k - pt'.M k))).trace :=
        trace_mul_nonneg_of_posSemidef (weights.hR k).posSemidef (hdU.add hdM)
      have hQ_nonneg :
          0 ≤ (weights.Q k *
            ((sol.cov k.castSucc - pt'.cov k.castSucc) + (sol.X k - pt'.X k))).trace :=
        trace_mul_nonneg_of_posSemidef (weights.hQ k) (hdcov.add hdX)
      have hdiff_eq :
          ((weights.R k * (sol.U k + sol.M k)).trace +
            (weights.Q k * (sol.cov k.castSucc + sol.X k)).trace) -
          ((weights.R k * (pt'.U k + pt'.M k)).trace +
            (weights.Q k * (pt'.cov k.castSucc + pt'.X k)).trace) =
          (weights.R k * ((sol.U k - pt'.U k) + (sol.M k - pt'.M k))).trace +
          (weights.Q k *
            ((sol.cov k.castSucc - pt'.cov k.castSucc) + (sol.X k - pt'.X k))).trace := by
        have h1 : (sol.U k + sol.M k) - (pt'.U k + pt'.M k) =
            (sol.U k - pt'.U k) + (sol.M k - pt'.M k) := by abel
        have h2 : (sol.cov k.castSucc + sol.X k) - (pt'.cov k.castSucc + pt'.X k) =
            (sol.cov k.castSucc - pt'.cov k.castSucc) + (sol.X k - pt'.X k) := by abel
        rw [← h1, ← h2, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]
        ring
      linarith
    have hstage_lt :
        ((weights.R k₀ * (pt'.U k₀ + pt'.M k₀)).trace +
          (weights.Q k₀ * (pt'.cov k₀.castSucc + pt'.X k₀)).trace) <
        ((weights.R k₀ * (sol.U k₀ + sol.M k₀)).trace +
          (weights.Q k₀ * (sol.cov k₀.castSucc + sol.X k₀)).trace) := by
      have hprev : pt'.cov k₀.castSucc = sol.cov k₀.castSucc :=
        hcov_eq_le k₀.val (Nat.lt_of_succ_lt k₀.succ.isLt) (le_refl k₀.val)
      have hM_pt : pt'.M k₀ = Matrix.quadOverLin (sol.L k₀)ᵀ (sol.cov k₀.castSucc) :=
        perturbedRelaxationPoint_M_self dyn sol k₀
      have hX_pt : pt'.X k₀ = vecOuter (sol.μ k₀.castSucc) :=
        perturbedRelaxationPoint_X_self dyn sol k₀
      have hU_pt : pt'.U k₀ = vecOuter (sol.uBar k₀) :=
        perturbedRelaxationPoint_U_self dyn sol k₀
      have hdM : (sol.M k₀ - pt'.M k₀).PosSemidef := by
        rw [hM_pt, ← Matrix.le_iff]; exact hM_le k₀
      have hdX : (sol.X k₀ - pt'.X k₀).PosSemidef := by
        rw [hX_pt, ← Matrix.le_iff]; exact hX_le k₀
      have hdU : (sol.U k₀ - pt'.U k₀).PosSemidef := by
        rw [hU_pt, ← Matrix.le_iff]; exact hU_le k₀
      have hdiff_eq :
          ((weights.R k₀ * (sol.U k₀ + sol.M k₀)).trace +
            (weights.Q k₀ * (sol.cov k₀.castSucc + sol.X k₀)).trace) -
          ((weights.R k₀ * (pt'.U k₀ + pt'.M k₀)).trace +
            (weights.Q k₀ * (pt'.cov k₀.castSucc + pt'.X k₀)).trace) =
          (weights.R k₀ * ((sol.U k₀ - pt'.U k₀) + (sol.M k₀ - pt'.M k₀))).trace +
          (weights.Q k₀ * (sol.X k₀ - pt'.X k₀)).trace := by
        rw [hprev]
        have h1 : (sol.U k₀ + sol.M k₀) - (pt'.U k₀ + pt'.M k₀) =
            (sol.U k₀ - pt'.U k₀) + (sol.M k₀ - pt'.M k₀) := by abel
        have h2 : (sol.cov k₀.castSucc + sol.X k₀) - (sol.cov k₀.castSucc + pt'.X k₀) =
            sol.X k₀ - pt'.X k₀ := by abel
        rw [← h1, ← h2, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]
        ring
      by_cases hM_ne : sol.M k₀ ≠ pt'.M k₀
      · have hsum_ne : (sol.U k₀ - pt'.U k₀) + (sol.M k₀ - pt'.M k₀) ≠ 0 := by
          intro h0
          have hle0 : (sol.U k₀ - pt'.U k₀) + (sol.M k₀ - pt'.M k₀) ≤ 0 := le_of_eq h0
          have hM0 : sol.M k₀ - pt'.M k₀ = 0 :=
            le_antisymm ((le_add_of_nonneg_left hdU.nonneg).trans hle0) hdM.nonneg
          exact hM_ne (sub_eq_zero.mp hM0)
        have hpos1 := trace_mul_pos_of_posDef_of_posSemidef_ne_zero (weights.hR k₀)
          (hdU.add hdM) hsum_ne
        have hnonneg2 := trace_mul_nonneg_of_posSemidef (weights.hQ k₀) hdX
        linarith
      · by_cases hU_ne : sol.U k₀ ≠ pt'.U k₀
        · have hsum_ne : (sol.U k₀ - pt'.U k₀) + (sol.M k₀ - pt'.M k₀) ≠ 0 := by
            intro h0
            have hle0 : (sol.U k₀ - pt'.U k₀) + (sol.M k₀ - pt'.M k₀) ≤ 0 := le_of_eq h0
            have hU0 : sol.U k₀ - pt'.U k₀ = 0 :=
              le_antisymm ((le_add_of_nonneg_right hdM.nonneg).trans hle0) hdU.nonneg
            exact hU_ne (sub_eq_zero.mp hU0)
          have hpos1 := trace_mul_pos_of_posDef_of_posSemidef_ne_zero (weights.hR k₀)
            (hdU.add hdM) hsum_ne
          have hnonneg2 := trace_mul_nonneg_of_posSemidef (weights.hQ k₀) hdX
          linarith
        · push Not at hM_ne hU_ne
          have hX_ne : sol.X k₀ ≠ pt'.X k₀ := by
            intro hX_eq
            apply hnot
            exact ⟨hM_pt ▸ hM_ne, hX_pt ▸ hX_eq, hU_pt ▸ hU_ne⟩
          have hnonneg1 := trace_mul_nonneg_of_posSemidef (weights.hR k₀).posSemidef
            (hdU.add hdM)
          have hpos2 := trace_mul_pos_of_posDef_of_posSemidef_ne_zero (hQpos k₀)
            hdX (sub_ne_zero.mpr hX_ne)
          linarith
    have hcost_lt : liftedExpectedCost weights pt' < liftedExpectedCost weights sol :=
      Finset.sum_lt_sum (fun k _ ↦ hstage_le k) ⟨k₀, Finset.mem_univ k₀, hstage_lt⟩
    exact absurd (hmin pt' hpt'_feas) (not_le.mpr hcost_lt)
  have hMeq : ∀ k : Fin N, sol.M k = Matrix.quadOverLin (sol.L k)ᵀ (sol.cov k.castSucc) :=
    fun k ↦ (htight k).1
  have hXeq : ∀ k : Fin N, sol.X k = vecOuter (sol.μ k.castSucc) :=
    fun k ↦ (htight k).2.1
  have hUeq : ∀ k : Fin N, sol.U k = vecOuter (sol.uBar k) :=
    fun k ↦ (htight k).2.2
  have hnlp_feas : IsLiftedRelaxedNLPFeasible dyn bdry sol :=
    ⟨hμ0, hcov0, hcovpos, hμdyn, hcovdyn, hMeq, hXeq, hUeq, hμN, hcovN⟩
  have hnlp_opt : IsLiftedRelaxedNLPOptimal dyn weights bdry sol :=
    ⟨hnlp_feas, fun pt' hpt' ↦ hmin pt' hpt'.isRelaxedSDPFeasible⟩
  obtain ⟨hpol_feas, hpol_cost⟩ := hnlp_feas.liftedToAffinePolicy_feasible
  refine ⟨hMeq, hXeq, hUeq, hnlp_opt, ⟨hpol_feas, fun pol' hpol' ↦ ?_⟩⟩
  obtain ⟨hpt'_feas, hpt'_cost⟩ := hpol'.affineToSDPRelaxationPoint_feasible
  rw [hpol_cost weights, ← hpt'_cost weights]
  exact hmin _ hpt'_feas

/-- Non-vacuity witness for `proposition1_lossless_sdp_relaxed`: a non-degenerate 2-dimensional,
2-channel, 1-step stochastic plant with strictly positive-definite weights, strictly
positive-definite covariance trajectory, and an optimal relaxed SDP solution. -/
theorem proposition1_nonvacuous :
    ∃ (dyn : LinearStochasticDynamics 2 2 2 1) (weights : QuadraticCostWeights 2 2 1)
      (bdry : CovarianceBoundary 2) (sol : LiftedRelaxationPoint 2 2 1),
      (∀ k : Fin 1, (weights.Q k).PosDef) ∧
      IsRelaxedSDPOptimal dyn weights bdry sol ∧
      (∀ k : Fin 1, (sol.cov k.castSucc).PosDef) := by
  have h52 : ((5 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 5 / 2)
  let dyn : LinearStochasticDynamics 2 2 2 1 :=
    { A := fun _ ↦ 1
      B := fun _ ↦ 1
      d := fun _ ↦ 0
      W := fun _ ↦ 1
      aMult := fun _ _ ↦ (1 / 2 : ℝ) • 1
      bMult := fun _ _ ↦ (1 / 2 : ℝ) • 1
      hW := fun _ ↦ Matrix.PosDef.one.posSemidef }
  let weights : QuadraticCostWeights 2 2 1 :=
    { Q := fun _ ↦ 1
      R := fun _ ↦ 1
      hQ := fun _ ↦ Matrix.PosDef.one.posSemidef
      hR := fun _ ↦ Matrix.PosDef.one }
  let bdry : CovarianceBoundary 2 :=
    { μ₀ := 0
      μd := 0
      cov₀ := 1
      covd := (5 / 2 : ℝ) • 1
      hCov₀ := Matrix.PosDef.one
      hCovd := h52 }
  let sol : LiftedRelaxationPoint 2 2 1 :=
    { uBar := fun _ ↦ 0
      μ := fun _ ↦ 0
      L := fun _ ↦ 0
      cov := fun t ↦ if t = 0 then 1 else (5 / 2 : ℝ) • 1
      M := fun _ ↦ 0
      X := fun _ ↦ 0
      U := fun _ ↦ 0 }
  refine ⟨dyn, weights, bdry, sol, fun _ ↦ Matrix.PosDef.one, ⟨?_, ?_⟩, ?_⟩
  · refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
    · intro k
      fin_cases k
      simp [sol, dyn, meanStep]
    · intro k
      obtain rfl : k = 0 := Fin.eq_zero k
      change (5 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = liftedCovStep dyn 0 0 1 0 0 0
      simp only [dyn, liftedCovStep, Matrix.transpose_zero, Matrix.mul_zero, add_zero,
        Matrix.mul_one, Matrix.transpose_one, Matrix.transpose_smul, Matrix.mul_smul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_smul]
      have h2 : (2 : ℕ) • ((1 / 2 * (1 / 2) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
          (1 / 2 : ℝ) • 1 := by
        rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
      rw [h2]
      module
    · intro k
      fin_cases k
      change (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ
        0 0).PosSemidef
      rw [fromBlocks_M_L_cov_posSemidef_iff Matrix.PosDef.one]
      simp [Matrix.quadOverLin_def]
    · intro k
      fin_cases k
      rw [fromBlocks_vecOuter_posSemidef_iff]
      simp [sol]
    · intro k
      fin_cases k
      rw [fromBlocks_vecOuter_posSemidef_iff]
      simp [sol]
    · change (if (Fin.last 1 : Fin 2) = 0 then (1 : Matrix (Fin 2) (Fin 2) ℝ) else
        (5 / 2 : ℝ) • 1) ≤ (5 / 2 : ℝ) • 1
      simp
  · intro pt' hpt'
    rcases hpt' with ⟨_, hcov0, _, _, hM_lmi, hX_lmi, hU_lmi, _, _⟩
    have hcov0' : pt'.cov (0 : Fin 1).castSucc = 1 := hcov0
    have hM_psd : (pt'.M 0).PosSemidef := by
      have hle : Matrix.quadOverLin (pt'.L 0)ᵀ 1 ≤ pt'.M 0 := by
        have h := hM_lmi 0
        rw [hcov0'] at h
        exact (fromBlocks_M_L_cov_posSemidef_iff Matrix.PosDef.one _ _).mp h
      have hqol_psd :
          (Matrix.quadOverLin (pt'.L 0)ᵀ (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
        have hq : Matrix.quadOverLin (pt'.L 0)ᵀ (1 : Matrix (Fin 2) (Fin 2) ℝ) =
            pt'.L 0 * 1 * (pt'.L 0)ᵀ := by
          simp [Matrix.quadOverLin_def, Matrix.conjTranspose_eq_transpose_of_trivial]
        rw [hq]
        exact posSemidef_cong (pt'.L 0) Matrix.PosDef.one.posSemidef
      have hadd := hqol_psd.add (Matrix.le_iff.mp hle)
      rwa [add_sub_cancel] at hadd
    have hX_psd : (pt'.X 0).PosSemidef := by
      have hle : vecOuter (pt'.μ (0 : Fin 1).castSucc) ≤ pt'.X 0 :=
        (fromBlocks_vecOuter_posSemidef_iff _ _).mp (hX_lmi 0)
      have hadd := (posSemidef_vecOuter (pt'.μ (0 : Fin 1).castSucc)).add (Matrix.le_iff.mp hle)
      rwa [add_sub_cancel] at hadd
    have hU_psd : (pt'.U 0).PosSemidef := by
      have hle : vecOuter (pt'.uBar 0) ≤ pt'.U 0 :=
        (fromBlocks_vecOuter_posSemidef_iff _ _).mp (hU_lmi 0)
      have hadd := (posSemidef_vecOuter (pt'.uBar 0)).add (Matrix.le_iff.mp hle)
      rwa [add_sub_cancel] at hadd
    have htrU : 0 ≤ (pt'.U 0).trace := hU_psd.trace_nonneg
    have htrM : 0 ≤ (pt'.M 0).trace := hM_psd.trace_nonneg
    have htrX : 0 ≤ (pt'.X 0).trace := hX_psd.trace_nonneg
    simp only [liftedExpectedCost, Fin.sum_univ_one, weights, sol, Fin.castSucc_zero, ite_true,
      Matrix.one_mul, add_zero, Matrix.trace_zero, zero_add, Matrix.trace_add, hcov0, bdry]
    linarith
  · intro k
    fin_cases k
    exact Matrix.PosDef.one

/-- Necessity of `hQpos` in Proposition 1: when $Q_0 = 0 \in \mathbb{S}_1^+$ and
$\bar{A}_{0,0} = 0$, an optimal relaxed SDP solution can satisfy
$\mathbf{X}_0 \neq \mu_0 \mu_0^{\mathrm{T}}$. -/
theorem proposition1_counterexample_without_hQpos :
    ∃ (dyn : LinearStochasticDynamics 1 1 1 1) (weights : QuadraticCostWeights 1 1 1)
      (bdry : CovarianceBoundary 1) (sol : LiftedRelaxationPoint 1 1 1),
      IsRelaxedSDPOptimal dyn weights bdry sol ∧
      (∀ k : Fin 1, (sol.cov k.castSucc).PosDef) ∧
      sol.X 0 ≠ vecOuter (sol.μ (0 : Fin 1).castSucc) := by
  let dyn : LinearStochasticDynamics 1 1 1 1 :=
    { A := fun _ ↦ 1, B := fun _ ↦ 0, d := fun _ ↦ 0, W := fun _ ↦ 0
      aMult := fun _ _ ↦ 0, bMult := fun _ _ ↦ 0, hW := fun _ ↦ Matrix.PosSemidef.zero }
  let weights : QuadraticCostWeights 1 1 1 :=
    { Q := fun _ ↦ 0, R := fun _ ↦ 1
      hQ := fun _ ↦ Matrix.PosSemidef.zero, hR := fun _ ↦ Matrix.PosDef.one }
  let bdry : CovarianceBoundary 1 :=
    { μ₀ := 0, μd := 0, cov₀ := 1, covd := 1
      hCov₀ := Matrix.PosDef.one, hCovd := Matrix.PosDef.one }
  let sol : LiftedRelaxationPoint 1 1 1 :=
    { uBar := fun _ ↦ 0, μ := fun _ ↦ 0, L := fun _ ↦ 0
      cov := fun _ ↦ 1, M := fun _ ↦ 0, X := fun _ ↦ 1, U := fun _ ↦ 0 }
  refine ⟨dyn, weights, bdry, sol, ⟨?_, ?_⟩, fun _ ↦ Matrix.PosDef.one, ?_⟩
  · refine ⟨rfl, rfl, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, rfl, le_rfl⟩
    · fin_cases k; simp [sol, dyn, meanStep]
    · fin_cases k; simp [sol, dyn, liftedCovStep]
    · fin_cases k
      rw [fromBlocks_M_L_cov_posSemidef_iff Matrix.PosDef.one]
      simp [sol, Matrix.quadOverLin_def]
    · fin_cases k
      rw [fromBlocks_vecOuter_posSemidef_iff, Matrix.le_iff,
        show vecOuter (sol.μ (0 : Fin 1).castSucc) = 0 by ext i j; simp [sol]]
      simpa [sol] using Matrix.PosDef.one.posSemidef
    · fin_cases k
      rw [fromBlocks_vecOuter_posSemidef_iff]
      simp [sol]
  · intro pt' hpt'
    rcases hpt' with ⟨_, hcov0, _, _, hM_lmi, _, hU_lmi, _, _⟩
    have hM_psd : (pt'.M 0).PosSemidef := by
      have h := hM_lmi 0
      rw [show pt'.cov (0 : Fin 1).castSucc = 1 from hcov0,
        fromBlocks_M_L_cov_posSemidef_iff Matrix.PosDef.one] at h
      have hq : (Matrix.quadOverLin (pt'.L 0)ᵀ (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef := by
        have hq' : Matrix.quadOverLin (pt'.L 0)ᵀ (1 : Matrix (Fin 1) (Fin 1) ℝ) =
            pt'.L 0 * 1 * (pt'.L 0)ᵀ := by
          simp [Matrix.quadOverLin_def, Matrix.conjTranspose_eq_transpose_of_trivial]
        rw [hq']; exact posSemidef_cong (pt'.L 0) Matrix.PosDef.one.posSemidef
      have hadd := hq.add (Matrix.le_iff.mp h)
      rwa [add_sub_cancel] at hadd
    have hU_psd : (pt'.U 0).PosSemidef := by
      have h := (fromBlocks_vecOuter_posSemidef_iff _ _).mp (hU_lmi 0)
      have hadd := (posSemidef_vecOuter (pt'.uBar 0)).add (Matrix.le_iff.mp h)
      rwa [add_sub_cancel] at hadd
    simp only [liftedExpectedCost, Fin.sum_univ_one, weights, sol, Matrix.zero_mul,
      Matrix.trace_zero, add_zero, Matrix.one_mul, Matrix.trace_add]
    linarith [hU_psd.trace_nonneg, hM_psd.trace_nonneg]
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [sol] at h00

end Proposition1

end Papers.arxiv_2210_01743
