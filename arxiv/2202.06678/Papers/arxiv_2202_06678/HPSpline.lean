module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rosanna Campagna and Costanza Conti,
   "Reproduction Capabilities of Penalized Hyperbolic-polynomial Splines", arXiv:2202.06678 (v1),
   https://arxiv.org/abs/2202.06678. Original paper copyright (c) 2022 Rosanna Campagna and
   Costanza Conti, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2202_06678.HBSpline

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Penalized Hyperbolic-Polynomial Splines: Normal System, Reproduction, and Moments

This module formalizes the penalized hyperbolic-polynomial spline (HP-spline) variational problem,
its normal equations, its exact exponential-polynomial reproduction properties, and its conservation
of exponential and classical moments:

1. **Collocation matrix, penalized objective, normal system, and spline evaluation**: defines the
   HB-spline collocation matrix `hbCollocationMatrix`, the symmetric positive semidefinite normal
   matrix `hpNormalMatrix`, the normal right-hand side `hpNormalRhs`, the normal equation predicate
   `IsHPSplineNormalSol`, the discrete penalized objective `hpPenalizedObjective`, and the HP-spline
   evaluation `hpSplineEval`, proving quadratic expansion around any vector and exact equivalence
   between global minimization of `hpPenalizedObjective` and solving the normal system.
2. **Strict positive definiteness and unique solvability**: establishes strict positive
   definiteness of `hpNormalMatrix` (`hpNormalMatrix_posDef`) and unique solvability of the normal
   equations (`bijective_mulVec_hpNormalMatrix`, `existsUnique_isHPSplineNormalSol`) whenever
   `a < b`, `2 ≤ n`, the sample sites lie in `[a, b]` with at least two distinct sites, all
   weights are strictly positive, and `0 < lam`.
3. **Exact reproduction of `expPolySpace2 (-α)` and frequency-reversed sharpness**: proves that
   `hbReprodCoeffs a b n α f` solves the normal system for every `f ∈ expPolySpace2 (-α)`
   independently of `lam` and the weights (`hbReprodCoeffs_isHPSplineNormalSol`), that any normal
   solution coincides with `f` on `[a, b]` and at all sample sites when `0 < lam` and `0 < w i`
   (`hpSplineEval_eq_of_isHPSplineNormalSol_of_mem_expPolySpace2_neg`,
   `hpSpline_reproduces_expPolySpace2_neg`), that replacing `α` by `-α` in the penalty matrix
   reproduces `expPolySpace2 α` (`hbReprodCoeffs_isHPSplineNormalSol_neg_penalty`), and that the
   unmodified model does not reproduce `x ↦ e^{α x}` when `α ≠ 0`
   (`not_hpSpline_reproduces_expGen₀_pos`, `exists_hpSplineEval_ne_expGen₀_pos`).
4. **Conservation of exponential and classical moments**: proves that for any normal solution
   `â` (for any `lam : ℝ`) with predicted values `ŷ_i = hpSplineEval a b n α â (x i)`, the first
   and second exponential moments weighted by `e^{-α x_i}` and `x_i e^{-α x_i}` are conserved
   (`hpSpline_exp_moments_weighted_eq`, `hpSpline_exp_moments_eq`), specializing at `α = 0` to
   conservation of the zeroth and first classical moments (`hpSpline_classical_moments_eq`).

## Main declarations

* `hbCollocationMatrix`, `hbCollocationMatrix_mulVec`
* `hpNormalMatrix`, `hpNormalMatrix_isSymm`, `dotProduct_hpNormalMatrix_mulVec`
* `hpNormalRhs`, `hpNormalRhs_apply`, `IsHPSplineNormalSol`, `isHPSplineNormalSol_iff`
* `hpPenalizedObjective`, `hpPenalizedObjective_add`,
  `isGlobalMinimizer_hpPenalizedObjective_iff_isHPSplineNormalSol`
* `hpSplineEval`, `continuous_hpSplineEval`
* `hpNormalMatrix_posDef`, `bijective_mulVec_hpNormalMatrix`, `existsUnique_isHPSplineNormalSol`
* `hbReprodCoeffs_isHPSplineNormalSol`,
  `hpSplineEval_eq_of_isHPSplineNormalSol_of_mem_expPolySpace2_neg`,
  `hpSpline_reproduces_expPolySpace2_neg`
* `hbReprodCoeffs_isHPSplineNormalSol_neg_penalty`, `not_hpSpline_reproduces_expGen₀_pos`,
  `exists_hpSplineEval_ne_expGen₀_pos`
* `hpSpline_exp_moments_weighted_eq`, `hpSpline_exp_moments_eq`, `hpSpline_classical_moments_eq`

## Source correspondence

* Section 1, Eq. `\eqref{def:problemEP}` (, lines
  137--141): `hpPenalizedObjective`, `hpPenalizedObjective_add`,
  `isGlobalMinimizer_hpPenalizedObjective_iff_isHPSplineNormalSol`.
* Section 1, Eq. `\eqref{def:hp}` (, lines 153--155) and Eq.
  `\eqref{expansion2}` (, lines 158--179): `hbCollocationMatrix`,
  `hpNormalMatrix`, `hpNormalRhs`, `IsHPSplineNormalSol`, `hpSplineEval`.
* Section 3, Proposition 3.1 (, lines 245--269):
  `hbReprodCoeffs_isHPSplineNormalSol`,
  `hpSplineEval_eq_of_isHPSplineNormalSol_of_mem_expPolySpace2_neg`,
  `hpSpline_reproduces_expPolySpace2_neg`.
* Section 3, Remark 3.2 (lines 271--273):
  `hbReprodCoeffs_isHPSplineNormalSol_neg_penalty`, `not_hpSpline_reproduces_expGen₀_pos`,
  `exists_hpSplineEval_ne_expGen₀_pos`.
* Section 3, Proposition 3.3 (, Eq. `\eqref{eq:moments}`,
  Eq. `\eqref{eqrep2}`, lines 276--339): `isHPSplineNormalSol_iff`,
  `hpSpline_exp_moments_weighted_eq`, `hpSpline_exp_moments_eq`.
* Section 3, Remark 3.4 (lines 341--344): `hpSpline_classical_moments_eq`.

## Formalization Notes

* Inherited errata from `Defs.lean` and `HBSpline.lean`: the normal equations and proofs in
  Section 3 use the operator-consistent penalty matrix `hpPenaltyMatrix n (uniformStep a b n) α`
  representing `expDiff2Fin` rather than the reversed-band display `displayedPenaltyMatrix`, and
  the forward kernel step `expDiff2Fin (uniformStep a b n) α c = 0` is proved via bi-infinite
  reproduction on `ℝ` (`expDiff2Fin_hbReprodCoeffs_eq_zero`) rather than the truncated boundary-free
  sum on `[a, b]`.
-/

@[expose] public section

namespace Papers.arxiv_2202_06678

/-! ### 1. Collocation Matrix, Normal Equations, Penalized Objective, and Spline Evaluation -/

/-- The `m × (n + 2)` HB-spline collocation matrix with `(i, j)`-entry `B^\alpha_j(x_i)`. -/
noncomputable def hbCollocationMatrix (a b : ℝ) (n : ℕ) (α : ℝ) {m : ℕ} (x : Fin m → ℝ) :
    Matrix (Fin m) (Fin (n + 2)) ℝ :=
  Matrix.of fun i j ↦ hbBasis a b n α j (x i)

theorem hbCollocationMatrix_def (a b : ℝ) (n : ℕ) (α : ℝ) {m : ℕ} (x : Fin m → ℝ) :
    hbCollocationMatrix a b n α x = Matrix.of fun i j ↦ hbBasis a b n α j (x i) := rfl

@[simp, grind =]
theorem hbCollocationMatrix_apply (a b : ℝ) (n : ℕ) (α : ℝ) {m : ℕ} (x : Fin m → ℝ)
    (i : Fin m) (j : Fin (n + 2)) :
    hbCollocationMatrix a b n α x i j = hbBasis a b n α j (x i) := rfl

/-- Matrix-vector multiplication by `hbCollocationMatrix` evaluates the spline linear combination
at each data site `x i`. -/
@[simp]
theorem hbCollocationMatrix_mulVec (a b : ℝ) (n : ℕ) (α : ℝ) {m : ℕ} (x : Fin m → ℝ)
    (c : Fin (n + 2) → ℝ) :
    Matrix.mulVec (hbCollocationMatrix a b n α x) c =
      fun i ↦ ∑ j : Fin (n + 2), c j * hbBasis a b n α j (x i) := by
  ext i
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Symmetric `(n + 2) × (n + 2)` HP-spline normal system matrix
`Bᵀ W B + lam • (Dᵀ D)`, where `B = hbCollocationMatrix a b n α x`, `W = diag(w)`, and
`D = hpPenaltyMatrix n (uniformStep a b n) α`. -/
noncomputable def hpNormalMatrix (a b : ℝ) (n : ℕ) (α : ℝ) {m : ℕ} (x w : Fin m → ℝ) (lam : ℝ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  (hbCollocationMatrix a b n α x).transpose * Matrix.diagonal w *
      hbCollocationMatrix a b n α x +
    lam • ((hpPenaltyMatrix n (uniformStep a b n) α).transpose *
      hpPenaltyMatrix n (uniformStep a b n) α)

theorem hpNormalMatrix_def (a b : ℝ) (n : ℕ) (α : ℝ) {m : ℕ} (x w : Fin m → ℝ) (lam : ℝ) :
    hpNormalMatrix a b n α x w lam =
      (hbCollocationMatrix a b n α x).transpose * Matrix.diagonal w *
          hbCollocationMatrix a b n α x +
        lam • ((hpPenaltyMatrix n (uniformStep a b n) α).transpose *
          hpPenaltyMatrix n (uniformStep a b n) α) := rfl

/-- Symmetry of `hpNormalMatrix a b n α x w lam`. -/
theorem hpNormalMatrix_isSymm (a b : ℝ) (n : ℕ) (α : ℝ) {m : ℕ} (x w : Fin m → ℝ) (lam : ℝ) :
    (hpNormalMatrix a b n α x w lam).IsSymm := by
  rw [Matrix.IsSymm, hpNormalMatrix_def, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

private lemma dotProduct_diagonal_mulVec {m : ℕ} (w u : Fin m → ℝ) :
    dotProduct u (Matrix.mulVec (Matrix.diagonal w) u) = ∑ i : Fin m, w i * u i ^ 2 := by
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Quadratic form of `hpNormalMatrix a b n α x w lam`:
`vᵀ (Bᵀ W B + lam • Dᵀ D) v = ∑ i, w_i (∑ j, v_j B^\alpha_j(x_i))^2 + lam ∑ r, (Δ_2^{h,α} v)_r^2`.
-/
theorem dotProduct_hpNormalMatrix_mulVec (a b : ℝ) (n : ℕ) (α : ℝ) {m : ℕ}
    (x w : Fin m → ℝ) (lam : ℝ) (v : Fin (n + 2) → ℝ) :
    dotProduct v (Matrix.mulVec (hpNormalMatrix a b n α x w lam) v) =
      (∑ i : Fin m, w i * (∑ j : Fin (n + 2), v j * hbBasis a b n α j (x i)) ^ 2) +
        lam * ∑ r : Fin n, (expDiff2Fin (uniformStep a b n) α v r) ^ 2 := by
  let B := hbCollocationMatrix a b n α x
  let D := hpPenaltyMatrix n (uniformStep a b n) α
  have hB : dotProduct v (Matrix.mulVec (B.transpose * Matrix.diagonal w * B) v) =
      ∑ i : Fin m, w i * (∑ j : Fin (n + 2), v j * hbBasis a b n α j (x i)) ^ 2 := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, dotProduct_diagonal_mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [B]
  have hD : dotProduct v (Matrix.mulVec (lam • (D.transpose * D)) v) =
      lam * ∑ r : Fin n, (expDiff2Fin (uniformStep a b n) α v r) ^ 2 := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_hpPenaltyMatrix_mulVec]
  rw [hpNormalMatrix_def, Matrix.add_mulVec, dotProduct_add]
  exact congrArg₂ (· + ·) hB hD

/-- Right-hand side vector `Bᵀ W y` of the HP-spline normal system. -/
noncomputable def hpNormalRhs (a b : ℝ) (n : ℕ) (α : ℝ) {m : ℕ} (x w y : Fin m → ℝ) :
    Fin (n + 2) → ℝ :=
  Matrix.mulVec ((hbCollocationMatrix a b n α x).transpose * Matrix.diagonal w) y

theorem hpNormalRhs_def (a b : ℝ) (n : ℕ) (α : ℝ) {m : ℕ} (x w y : Fin m → ℝ) :
    hpNormalRhs a b n α x w y =
      Matrix.mulVec ((hbCollocationMatrix a b n α x).transpose * Matrix.diagonal w) y := rfl

/-- Coordinate formula `(Bᵀ W y)_j = ∑ i, w_i y_i B^\alpha_j(x_i)`. -/
theorem hpNormalRhs_apply (a b : ℝ) (n : ℕ) (α : ℝ) {m : ℕ} (x w y : Fin m → ℝ)
    (j : Fin (n + 2)) :
    hpNormalRhs a b n α x w y j = ∑ i : Fin m, w i * y i * hbBasis a b n α j (x i) := by
  rw [hpNormalRhs_def, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.transpose_apply, hbCollocationMatrix_apply, Matrix.mulVec_diagonal]
  ring

/-- Predicate stating that `â : Fin (n + 2) → ℝ` solves the HP-spline normal equations
`(Bᵀ W B + lam • Dᵀ D) â = Bᵀ W y`. -/
def IsHPSplineNormalSol (a b : ℝ) (n : ℕ) (α : ℝ) {m : ℕ} (x w y : Fin m → ℝ)
    (lam : ℝ) (â : Fin (n + 2) → ℝ) : Prop :=
  Matrix.mulVec (hpNormalMatrix a b n α x w lam) â = hpNormalRhs a b n α x w y

theorem isHPSplineNormalSol_def (a b : ℝ) (n : ℕ) (α : ℝ) {m : ℕ} (x w y : Fin m → ℝ)
    (lam : ℝ) (â : Fin (n + 2) → ℝ) :
    IsHPSplineNormalSol a b n α x w y lam â ↔
      Matrix.mulVec (hpNormalMatrix a b n α x w lam) â = hpNormalRhs a b n α x w y := Iff.rfl

/-- Residual-penalty reformulation of the HP-spline normal equations:
`Bᵀ W (y - B â) = lam • Dᵀ D â`. -/
theorem isHPSplineNormalSol_iff (a b : ℝ) (n : ℕ) (α : ℝ) {m : ℕ} (x w y : Fin m → ℝ)
    (lam : ℝ) (â : Fin (n + 2) → ℝ) :
    IsHPSplineNormalSol a b n α x w y lam â ↔
      Matrix.mulVec ((hbCollocationMatrix a b n α x).transpose * Matrix.diagonal w)
        (y - Matrix.mulVec (hbCollocationMatrix a b n α x) â) =
        lam • Matrix.mulVec
          ((hpPenaltyMatrix n (uniformStep a b n) α).transpose *
            hpPenaltyMatrix n (uniformStep a b n) α)
          â := by
  let A := (hbCollocationMatrix a b n α x).transpose * Matrix.diagonal w
  let B := hbCollocationMatrix a b n α x
  let P := (hpPenaltyMatrix n (uniformStep a b n) α).transpose *
    hpPenaltyMatrix n (uniformStep a b n) α
  rw [isHPSplineNormalSol_def, hpNormalMatrix_def, hpNormalRhs_def, Matrix.add_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub]
  change Matrix.mulVec A (Matrix.mulVec B â) + lam • Matrix.mulVec P â = Matrix.mulVec A y ↔
    Matrix.mulVec A y - Matrix.mulVec A (Matrix.mulVec B â) = lam • Matrix.mulVec P â
  constructor
  · intro h
    rw [← h, add_sub_cancel_left]
  · intro h
    rw [← h, add_sub_cancel]

/-- Discrete penalized least-squares objective
`∑ i, w_i (y_i - ∑ j, c_j B^\alpha_j(x_i))^2 + lam ∑ r, (Δ_2^{h,α} c)_r^2`. -/
noncomputable def hpPenalizedObjective (a b : ℝ) (n : ℕ) (α : ℝ) {m : ℕ}
    (x w y : Fin m → ℝ) (lam : ℝ) (c : Fin (n + 2) → ℝ) : ℝ :=
  (∑ i : Fin m, w i * (y i - ∑ j : Fin (n + 2), c j * hbBasis a b n α j (x i)) ^ 2) +
    lam * ∑ r : Fin n, (expDiff2Fin (uniformStep a b n) α c r) ^ 2

theorem hpPenalizedObjective_def (a b : ℝ) (n : ℕ) (α : ℝ) {m : ℕ}
    (x w y : Fin m → ℝ) (lam : ℝ) (c : Fin (n + 2) → ℝ) :
    hpPenalizedObjective a b n α x w y lam c =
      (∑ i : Fin m, w i * (y i - ∑ j : Fin (n + 2), c j * hbBasis a b n α j (x i)) ^ 2) +
        lam * ∑ r : Fin n, (expDiff2Fin (uniformStep a b n) α c r) ^ 2 := rfl

/-- Exact second-order Taylor expansion of `hpPenalizedObjective` around `c` in direction `v`. -/
theorem hpPenalizedObjective_add (a b : ℝ) (n : ℕ) (α : ℝ) {m : ℕ}
    (x w y : Fin m → ℝ) (lam : ℝ) (c v : Fin (n + 2) → ℝ) :
    hpPenalizedObjective a b n α x w y lam (c + v) =
      hpPenalizedObjective a b n α x w y lam c +
        2 * dotProduct v
          (Matrix.mulVec (hpNormalMatrix a b n α x w lam) c - hpNormalRhs a b n α x w y) +
        dotProduct v (Matrix.mulVec (hpNormalMatrix a b n α x w lam) v) := by
  let B := hbCollocationMatrix a b n α x
  let D := hpPenaltyMatrix n (uniformStep a b n) α
  let S : (Fin (n + 2) → ℝ) → Fin m → ℝ :=
    fun u i ↦ ∑ j : Fin (n + 2), u j * hbBasis a b n α j (x i)
  have hS_add : ∀ i : Fin m, S (c + v) i = S c i + S v i := fun i ↦ by
    simp only [S, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hdata : (∑ i : Fin m, w i * (y i - S (c + v) i) ^ 2) =
      (∑ i : Fin m, w i * (y i - S c i) ^ 2) +
        2 * dotProduct v
          (Matrix.mulVec (B.transpose * Matrix.diagonal w * B) c - hpNormalRhs a b n α x w y) +
        ∑ i : Fin m, w i * (S v i) ^ 2 := by
    have hcross : dotProduct v
        (Matrix.mulVec (B.transpose * Matrix.diagonal w * B) c - hpNormalRhs a b n α x w y) =
        ∑ i : Fin m, w i * (S c i - y i) * S v i := by
      have hterm : ∀ j : Fin (n + 2),
          (Matrix.mulVec (B.transpose * Matrix.diagonal w * B) c - hpNormalRhs a b n α x w y) j =
            ∑ i : Fin m, w i * (S c i - y i) * hbBasis a b n α j (x i) := by
        intro j
        rw [Pi.sub_apply, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          hpNormalRhs_apply, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Matrix.transpose_apply, B, hbCollocationMatrix_apply, Matrix.mulVec_diagonal,
          hbCollocationMatrix_mulVec]
        dsimp only [S]
        ring
      simp only [dotProduct, hterm, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [S]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hcross, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hS_add i]
    ring
  have hpen : lam * ∑ r : Fin n, (expDiff2Fin (uniformStep a b n) α (c + v) r) ^ 2 =
      lam * ∑ r : Fin n, (expDiff2Fin (uniformStep a b n) α c r) ^ 2 +
        2 * dotProduct v (Matrix.mulVec (lam • (D.transpose * D)) c) +
        lam * ∑ r : Fin n, (expDiff2Fin (uniformStep a b n) α v r) ^ 2 := by
    have hpcross : dotProduct v (Matrix.mulVec (lam • (D.transpose * D)) c) =
        lam * ∑ r : Fin n, expDiff2Fin (uniformStep a b n) α c r *
          expDiff2Fin (uniformStep a b n) α v r := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [D, hpPenaltyMatrix_mulVec, dotProduct]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    rw [hpcross, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [expDiff2Fin_add, Pi.add_apply]
    ring
  rw [hpPenalizedObjective_def, hdata, hpen, hpPenalizedObjective_def,
    dotProduct_hpNormalMatrix_mulVec]
  have hgrad : dotProduct v
      (Matrix.mulVec (hpNormalMatrix a b n α x w lam) c - hpNormalRhs a b n α x w y) =
      dotProduct v
          (Matrix.mulVec (B.transpose * Matrix.diagonal w * B) c - hpNormalRhs a b n α x w y) +
        dotProduct v (Matrix.mulVec (lam • (D.transpose * D)) c) := by
    rw [hpNormalMatrix_def, Matrix.add_mulVec, add_sub_right_comm, dotProduct_add]
  rw [hgrad]
  dsimp only [S]
  ring

/-- For nonnegative weights `0 ≤ w i` and `0 ≤ lam`, a coefficient vector `â` is a global
minimizer of `hpPenalizedObjective` if and only if it solves the HP-spline normal equations. -/
theorem isGlobalMinimizer_hpPenalizedObjective_iff_isHPSplineNormalSol
    {a b : ℝ} {n : ℕ} (α : ℝ) {m : ℕ} {x w : Fin m → ℝ} (y : Fin m → ℝ)
    (hw : ∀ i : Fin m, 0 ≤ w i) {lam : ℝ} (hlam : 0 ≤ lam) (â : Fin (n + 2) → ℝ) :
    (∀ c : Fin (n + 2) → ℝ,
      hpPenalizedObjective a b n α x w y lam â ≤ hpPenalizedObjective a b n α x w y lam c) ↔
      IsHPSplineNormalSol a b n α x w y lam â := by
  let M := hpNormalMatrix a b n α x w lam
  let r : Fin (n + 2) → ℝ := Matrix.mulVec M â - hpNormalRhs a b n α x w y
  have hquad_nonneg : ∀ v : Fin (n + 2) → ℝ, 0 ≤ dotProduct v (Matrix.mulVec M v) := by
    intro v
    rw [dotProduct_hpNormalMatrix_mulVec]
    exact add_nonneg
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _))
      (mul_nonneg hlam (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  constructor
  · intro hmin
    rw [isHPSplineNormalSol_def, ← sub_eq_zero]
    change r = 0
    by_contra hr_ne
    have hrr_pos : 0 < dotProduct r r := by
      have hnonneg : 0 ≤ dotProduct r r := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (r j)
      refine lt_of_le_of_ne hnonneg (fun heq ↦ hr_ne ?_)
      ext j
      have hj := (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ ↦ mul_self_nonneg (r k))).mp heq.symm j (Finset.mem_univ j)
      exact mul_self_eq_zero.mp hj
    let q : ℝ := dotProduct r (Matrix.mulVec M r)
    have hq_nonneg : 0 ≤ q := hquad_nonneg r
    let t : ℝ := dotProduct r r / (q + 1)
    have ht_pos : 0 < t := div_pos hrr_pos (by linarith)
    have hstep := hmin (â + (-t) • r)
    rw [hpPenalizedObjective_add] at hstep
    have hdot1 : dotProduct ((-t) • r) r = -t * dotProduct r r := by
      rw [smul_dotProduct, smul_eq_mul]
    have hdot2 : dotProduct ((-t) • r) (Matrix.mulVec M ((-t) • r)) = t ^ 2 * q := by
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      dsimp only [q]
      ring
    change hpPenalizedObjective a b n α x w y lam â ≤
      hpPenalizedObjective a b n α x w y lam â + 2 * dotProduct ((-t) • r) r +
        dotProduct ((-t) • r) (Matrix.mulVec M ((-t) • r)) at hstep
    rw [hdot1, hdot2] at hstep
    have ht_mul : t * (q + 1) = dotProduct r r := div_mul_cancel₀ _ (by linarith)
    have hneg : 2 * (-t * dotProduct r r) + t ^ 2 * q < 0 := by
      have hid : 2 * (-t * dotProduct r r) + t ^ 2 * q =
          -t * (dotProduct r r + t) := by
        nlinarith [ht_mul]
      rw [hid]
      nlinarith
    linarith
  · intro hsol c
    have hr0 : r = 0 := sub_eq_zero.mpr hsol
    have hdecomp : c = â + (c - â) := (add_sub_cancel â c).symm
    rw [hdecomp, hpPenalizedObjective_add]
    change hpPenalizedObjective a b n α x w y lam â ≤
      hpPenalizedObjective a b n α x w y lam â + 2 * dotProduct (c - â) r +
        dotProduct (c - â) (Matrix.mulVec M (c - â))
    rw [hr0, dotProduct_zero, mul_zero, add_zero]
    linarith [hquad_nonneg (c - â)]

/-- Evaluation of the HP-spline `s_{hp}(t) = ∑_{j=0}^{n+1} c_j B^\alpha_j(t)`. -/
noncomputable def hpSplineEval (a b : ℝ) (n : ℕ) (α : ℝ) (c : Fin (n + 2) → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin (n + 2), c j * hbBasis a b n α j t

theorem hpSplineEval_def (a b : ℝ) (n : ℕ) (α : ℝ) (c : Fin (n + 2) → ℝ) :
    hpSplineEval a b n α c = fun t ↦ ∑ j : Fin (n + 2), c j * hbBasis a b n α j t := rfl

@[simp, grind =]
theorem hpSplineEval_apply (a b : ℝ) (n : ℕ) (α : ℝ) (c : Fin (n + 2) → ℝ) (t : ℝ) :
    hpSplineEval a b n α c t = ∑ j : Fin (n + 2), c j * hbBasis a b n α j t := rfl

/-- Continuity of `hpSplineEval a b n α c` on `ℝ`. -/
@[fun_prop]
theorem continuous_hpSplineEval (a b : ℝ) (n : ℕ) (α : ℝ) (c : Fin (n + 2) → ℝ) :
    Continuous (hpSplineEval a b n α c) := by
  rw [hpSplineEval_def]
  fun_prop

/-! ### 2. Positive Definiteness and Unique Solvability of the Normal System -/

/-- Strict positive definiteness of `hpNormalMatrix a b n α x w lam` when `a < b`, `2 ≤ n`, the
sample sites `x i` lie in `[a, b]` with at least two distinct values, `0 < w i` for all `i`, and
`0 < lam`. -/
theorem hpNormalMatrix_posDef {a b : ℝ} {n : ℕ} (hab : a < b) (hn : 2 ≤ n) (α : ℝ)
    {m : ℕ} {x w : Fin m → ℝ} (hx : ∀ i : Fin m, x i ∈ Set.Icc a b)
    (hx_distinct : ∃ i₁ i₂ : Fin m, x i₁ ≠ x i₂) (hw : ∀ i : Fin m, 0 < w i)
    {lam : ℝ} (hlam : 0 < lam) {v : Fin (n + 2) → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v (Matrix.mulVec (hpNormalMatrix a b n α x w lam) v) := by
  rw [dotProduct_hpNormalMatrix_mulVec]
  let S₁ : ℝ := ∑ i : Fin m, w i * (∑ j : Fin (n + 2), v j * hbBasis a b n α j (x i)) ^ 2
  let S₂ : ℝ := ∑ r : Fin n, (expDiff2Fin (uniformStep a b n) α v r) ^ 2
  have hS₁ : 0 ≤ S₁ := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i).le (sq_nonneg _)
  have hS₂ : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_contra hle
  push Not at hle
  have hS₁0 : S₁ = 0 := by nlinarith
  have hS₂0 : S₂ = 0 := by nlinarith
  have hdiff0 : expDiff2Fin (uniformStep a b n) α v = 0 := by
    ext r
    have hr := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hS₂0
      r (Finset.mem_univ r)
    exact sq_eq_zero_iff.mp hr
  obtain ⟨g, hg_mem, hg_eq⟩ := exists_mem_expPolySpace2_neg_of_expDiff2Fin_eq_zero hab hn hdiff0
  have hg_at_x : ∀ i : Fin m, g (x i) = 0 := by
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ ↦ mul_nonneg (hw k).le (sq_nonneg _))).mp hS₁0 i (Finset.mem_univ i)
    have hsum0 : ∑ j : Fin (n + 2), v j * hbBasis a b n α j (x i) = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hi).resolve_left (hw i).ne')
    rw [← hg_eq (x i) (hx i), hsum0]
  rcases hx_distinct with ⟨i₁, i₂, hne⟩
  have hg0 : g = 0 :=
    eq_zero_of_mem_expPolySpace2_of_eval_eq_zero hg_mem hne (hg_at_x i₁) (hg_at_x i₂)
  have hv0 : v = 0 := eq_zero_of_sum_hbBasis_eq_zero_on_Icc hab hn α fun t ht ↦ by
    rw [hg_eq t ht, hg0, Pi.zero_apply]
  exact hv hv0

/-- Bijectivity of `Matrix.mulVec (hpNormalMatrix a b n α x w lam)` under the hypotheses of
`hpNormalMatrix_posDef`. -/
theorem bijective_mulVec_hpNormalMatrix {a b : ℝ} {n : ℕ} (hab : a < b) (hn : 2 ≤ n) (α : ℝ)
    {m : ℕ} {x w : Fin m → ℝ} (hx : ∀ i : Fin m, x i ∈ Set.Icc a b)
    (hx_distinct : ∃ i₁ i₂ : Fin m, x i₁ ≠ x i₂) (hw : ∀ i : Fin m, 0 < w i)
    {lam : ℝ} (hlam : 0 < lam) :
    Function.Bijective (Matrix.mulVec (hpNormalMatrix a b n α x w lam)) := by
  let L : (Fin (n + 2) → ℝ) →ₗ[ℝ] (Fin (n + 2) → ℝ) :=
    Matrix.mulVecLin (hpNormalMatrix a b n α x w lam)
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv_ne
    have hpos := hpNormalMatrix_posDef hab hn α hx hx_distinct hw hlam hv_ne
    change dotProduct v (L v) > 0 at hpos
    rw [hv, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Existence and uniqueness of a solution to the HP-spline normal equations when `a < b`,
`2 ≤ n`, `x i ∈ [a, b]` with at least two distinct sites, `0 < w i`, and `0 < lam`. -/
theorem existsUnique_isHPSplineNormalSol {a b : ℝ} {n : ℕ} (hab : a < b) (hn : 2 ≤ n) (α : ℝ)
    {m : ℕ} {x w : Fin m → ℝ} (hx : ∀ i : Fin m, x i ∈ Set.Icc a b)
    (hx_distinct : ∃ i₁ i₂ : Fin m, x i₁ ≠ x i₂) (hw : ∀ i : Fin m, 0 < w i)
    {lam : ℝ} (hlam : 0 < lam) (y : Fin m → ℝ) :
    ∃! â : Fin (n + 2) → ℝ, IsHPSplineNormalSol a b n α x w y lam â :=
  (bijective_mulVec_hpNormalMatrix hab hn α hx hx_distinct hw hlam).existsUnique
    (hpNormalRhs a b n α x w y)

/-! ### 3. Exact Reproduction of `expPolySpace2 (-α)` and Frequency-Sign Sharpness -/

/-- For any `f ∈ expPolySpace2 (-α)` and data `y i = f (x i)` with `x i ∈ [a, b]`, the HB-spline
reproduction coefficient vector `hbReprodCoeffs a b n α f` solves the HP-spline normal equations
for every choice of weights `w` and regularization parameter `lam`. -/
theorem hbReprodCoeffs_isHPSplineNormalSol {a b : ℝ} {n : ℕ} (hab : a < b) (hn : 2 ≤ n) (α : ℝ)
    {m : ℕ} {x : Fin m → ℝ} (hx : ∀ i : Fin m, x i ∈ Set.Icc a b)
    {f : ℝ → ℝ} (hf : f ∈ expPolySpace2 (-α)) (w : Fin m → ℝ) (lam : ℝ) :
    IsHPSplineNormalSol a b n α x w (fun i ↦ f (x i)) lam (hbReprodCoeffs a b n α f) := by
  rw [isHPSplineNormalSol_iff]
  have hf_seg : f ∈ expSplineSegSpace α := expPolySpace2_neg_le_expSplineSegSpace α hf
  have hcol : Matrix.mulVec (hbCollocationMatrix a b n α x) (hbReprodCoeffs a b n α f) =
      fun i ↦ f (x i) := by
    ext i
    rw [hbCollocationMatrix_mulVec]
    exact hbReprodCoeffs_spec hab hn α hf_seg (x i) (hx i)
  have hpen : Matrix.mulVec (hpPenaltyMatrix n (uniformStep a b n) α)
      (hbReprodCoeffs a b n α f) = 0 :=
    hpPenaltyMatrix_mulVec_hbReprodCoeffs_eq_zero hab hn hf
  rw [hcol, sub_self, Matrix.mulVec_zero, ← Matrix.mulVec_mulVec, hpen, Matrix.mulVec_zero,
    smul_zero]

/-- When `a < b`, `2 ≤ n`, `x i ∈ [a, b]` with at least two distinct sites, `0 < w i`, and
`0 < lam`, the unique normal solution for data `y i = f (x i)` with `f ∈ expPolySpace2 (-α)`
coincides with `hbReprodCoeffs a b n α f`, reproduces `f` identically on `[a, b]`, and fits all
data values `f (x i)` exactly. -/
theorem hpSplineEval_eq_of_isHPSplineNormalSol_of_mem_expPolySpace2_neg
    {a b : ℝ} {n : ℕ} (hab : a < b) (hn : 2 ≤ n) (α : ℝ)
    {m : ℕ} {x w : Fin m → ℝ} (hx : ∀ i : Fin m, x i ∈ Set.Icc a b)
    (hx_distinct : ∃ i₁ i₂ : Fin m, x i₁ ≠ x i₂) (hw : ∀ i : Fin m, 0 < w i)
    {lam : ℝ} (hlam : 0 < lam) {f : ℝ → ℝ} (hf : f ∈ expPolySpace2 (-α))
    {â : Fin (n + 2) → ℝ}
    (hsol : IsHPSplineNormalSol a b n α x w (fun i ↦ f (x i)) lam â) :
    â = hbReprodCoeffs a b n α f ∧
      (∀ t ∈ Set.Icc a b, hpSplineEval a b n α â t = f t) ∧
      (∀ i : Fin m, hpSplineEval a b n α â (x i) = f (x i)) := by
  have huniq := existsUnique_isHPSplineNormalSol hab hn α hx hx_distinct hw hlam (fun i ↦ f (x i))
  have hc_sol := hbReprodCoeffs_isHPSplineNormalSol hab hn α hx hf w lam
  have ha_eq : â = hbReprodCoeffs a b n α f := huniq.unique hsol hc_sol
  have hf_seg : f ∈ expSplineSegSpace α := expPolySpace2_neg_le_expSplineSegSpace α hf
  have hrep : ∀ t ∈ Set.Icc a b, hpSplineEval a b n α â t = f t := fun t ht ↦ by
    rw [ha_eq, hpSplineEval_apply]
    exact hbReprodCoeffs_spec hab hn α hf_seg t ht
  exact ⟨ha_eq, hrep, fun i ↦ hrep (x i) (hx i)⟩

/-- Exact reproduction of `expPolySpace2 (-α)` on a strictly increasing grid `x_0 < ... < x_{m-1}`
spanning `[a, b]` (`x_0 = a`, `x_{m-1} = b`, `2 ≤ n`, `n < m`, `0 < lam`) with unit weights. -/
theorem hpSpline_reproduces_expPolySpace2_neg
    {a b : ℝ} {n m : ℕ} (hab : a < b) (hn : 2 ≤ n) (hnm : n < m) (α : ℝ)
    {x : Fin m → ℝ} (hx_mono : StrictMono x)
    (hx0 : x ⟨0, by omega⟩ = a) (hxm : x ⟨m - 1, by omega⟩ = b)
    {lam : ℝ} (hlam : 0 < lam) {f : ℝ → ℝ} (hf : f ∈ expPolySpace2 (-α))
    {â : Fin (n + 2) → ℝ}
    (hsol : IsHPSplineNormalSol a b n α x (fun _ ↦ 1) (fun i ↦ f (x i)) lam â) :
    (∀ t ∈ Set.Icc a b, hpSplineEval a b n α â t = f t) ∧
      (∀ i : Fin m, hpSplineEval a b n α â (x i) = f (x i)) := by
  have hx_mem : ∀ i : Fin m, x i ∈ Set.Icc a b := fun i ↦ by
    refine ⟨?_, ?_⟩
    · rw [← hx0]
      exact hx_mono.monotone (Nat.zero_le i.1)
    · rw [← hxm]
      exact hx_mono.monotone (Nat.le_pred_of_lt i.2)
  have hx_distinct : ∃ i₁ i₂ : Fin m, x i₁ ≠ x i₂ :=
    ⟨⟨0, by omega⟩, ⟨m - 1, by omega⟩, by rw [hx0, hxm]; exact hab.ne⟩
  exact (hpSplineEval_eq_of_isHPSplineNormalSol_of_mem_expPolySpace2_neg
    hab hn α hx_mem hx_distinct (fun _ ↦ zero_lt_one) hlam hf hsol).2

/-- Reversing the frequency sign in the penalty matrix
(`hpPenaltyMatrix n (uniformStep a b n) (-α)`) while keeping the HB-spline basis
`hbBasis a b n α` yields exact reproduction of `expPolySpace2 α`. -/
theorem hbReprodCoeffs_isHPSplineNormalSol_neg_penalty {a b : ℝ} {n : ℕ} (hab : a < b)
    (hn : 2 ≤ n) (α : ℝ) {m : ℕ} {x : Fin m → ℝ} (hx : ∀ i : Fin m, x i ∈ Set.Icc a b)
    {f : ℝ → ℝ} (hf : f ∈ expPolySpace2 α) (w : Fin m → ℝ) (lam : ℝ) :
    Matrix.mulVec
      ((hbCollocationMatrix a b n α x).transpose * Matrix.diagonal w *
          hbCollocationMatrix a b n α x +
        lam • ((hpPenaltyMatrix n (uniformStep a b n) (-α)).transpose *
          hpPenaltyMatrix n (uniformStep a b n) (-α)))
      (hbReprodCoeffs a b n α f) =
      hpNormalRhs a b n α x w (fun i ↦ f (x i)) := by
  have hf_neg : f ∈ expPolySpace2 (-(-α)) := by simpa only [neg_neg] using hf
  have hcol_eq : hbCollocationMatrix a b n (-α) x = hbCollocationMatrix a b n α x := by
    ext i j
    simp only [hbCollocationMatrix_apply, hbBasis_neg]
  have hf_seg : f ∈ expSplineSegSpace α := expPolySpace2_le_expSplineSegSpace α hf
  have hcoeff_eq : hbReprodCoeffs a b n (-α) f = hbReprodCoeffs a b n α f := by
    refine eq_hbReprodCoeffs_of_sum_eq_on_Icc hab hn α hf_seg fun t ht ↦ ?_
    have hspec := hbReprodCoeffs_spec hab hn (-α)
      (expPolySpace2_neg_le_expSplineSegSpace (-α) hf_neg) t ht
    simpa only [hbBasis_neg] using hspec
  have hsol := hbReprodCoeffs_isHPSplineNormalSol hab hn (-α) hx hf_neg w lam
  rw [isHPSplineNormalSol_def, hpNormalMatrix_def, hpNormalRhs_def, hcol_eq, hcoeff_eq] at hsol
  exact hsol

private lemma expDiff2Fin_eq_zero_of_isHPSplineNormalSol_of_eval_eq
    {a b : ℝ} {n : ℕ} (α : ℝ) {m : ℕ} {x w : Fin m → ℝ} {y : Fin m → ℝ}
    {lam : ℝ} (hlam : lam ≠ 0) {â : Fin (n + 2) → ℝ}
    (hsol : IsHPSplineNormalSol a b n α x w y lam â)
    (heval : ∀ i : Fin m, hpSplineEval a b n α â (x i) = y i) :
    expDiff2Fin (uniformStep a b n) α â = 0 := by
  rw [isHPSplineNormalSol_iff] at hsol
  have hcol : Matrix.mulVec (hbCollocationMatrix a b n α x) â = y := by
    ext i
    rw [hbCollocationMatrix_mulVec]
    exact heval i
  rw [hcol, sub_self, Matrix.mulVec_zero] at hsol
  have hpen0 : Matrix.mulVec
      ((hpPenaltyMatrix n (uniformStep a b n) α).transpose *
        hpPenaltyMatrix n (uniformStep a b n) α)
      â = 0 :=
    (smul_eq_zero.mp hsol.symm).resolve_left hlam
  have hdot0 : dotProduct â (Matrix.mulVec
      ((hpPenaltyMatrix n (uniformStep a b n) α).transpose *
        hpPenaltyMatrix n (uniformStep a b n) α)
      â) = 0 := by
    rw [hpen0, dotProduct_zero]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    dotProduct_hpPenaltyMatrix_mulVec] at hdot0
  ext r
  have hr := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hdot0
    r (Finset.mem_univ r)
  exact sq_eq_zero_iff.mp hr

/-- Sharpness of the frequency sign in reproduction: for `α ≠ 0`, `a < b`, `2 ≤ n`, and
`0 < lam`, the HP-spline solving the normal equations for data from `x ↦ e^{α x}` never
reproduces `x ↦ e^{α x}` on `[a, b]`. -/
theorem not_hpSpline_reproduces_expGen₀_pos
    {a b : ℝ} {n : ℕ} (hab : a < b) (hn : 2 ≤ n) {α : ℝ} (hα : α ≠ 0)
    {m : ℕ} {x w : Fin m → ℝ} (hx : ∀ i : Fin m, x i ∈ Set.Icc a b)
    {lam : ℝ} (hlam : 0 < lam) {â : Fin (n + 2) → ℝ}
    (hsol : IsHPSplineNormalSol a b n α x w (fun i ↦ expGen₀ α (x i)) lam â) :
    ¬ ∀ t ∈ Set.Icc a b, hpSplineEval a b n α â t = expGen₀ α t := by
  intro hrep
  have hdiff0 := expDiff2Fin_eq_zero_of_isHPSplineNormalSol_of_eval_eq α hlam.ne' hsol
    (fun i ↦ hrep (x i) (hx i))
  obtain ⟨g, hg_mem, hg_eq⟩ := exists_mem_expPolySpace2_neg_of_expDiff2Fin_eq_zero hab hn hdiff0
  have hsub_mem : g - expGen₀ α ∈ expPolySpace4 α :=
    Submodule.sub_mem _ (expPolySpace2_neg_le_expPolySpace4 α hg_mem)
      (expPolySpace2_le_expPolySpace4 α (expGen₀_mem_expPolySpace2 α))
  have hsub_zero : ∀ t ∈ Set.Icc a b, (g - expGen₀ α) t = 0 := fun t ht ↦ by
    rw [Pi.sub_apply, ← hg_eq t ht, ← hpSplineEval_apply, ← hrep t ht, sub_self]
  have hge_eq : g = expGen₀ α :=
    sub_eq_zero.mp (eq_zero_of_mem_expPolySpace4_of_eqOn_Icc hα hab hsub_mem hsub_zero)
  have hexp_mem : expGen₀ α ∈ expPolySpace2 (-α) := by rwa [← hge_eq]
  exact expDiff2Fun_expGen₀_ne_zero (h := 1) one_ne_zero hα
    (expDiff2Fun_eq_zero_of_mem_expPolySpace2_neg hexp_mem)

/-- Grid-level sharpness for `4 ≤ m` strictly increasing nodes in `[a, b]`: when `α ≠ 0`,
`a < b`, `2 ≤ n`, and `0 < lam`, the HP-spline solving the normal equations for data from
`x ↦ e^{α x}` cannot fit all `m` data values `e^{α x_i}` simultaneously. -/
theorem exists_hpSplineEval_ne_expGen₀_pos
    {a b : ℝ} {n : ℕ} (hab : a < b) (hn : 2 ≤ n) {α : ℝ} (hα : α ≠ 0)
    {m : ℕ} (hm : 4 ≤ m) {x w : Fin m → ℝ} (hx_mono : StrictMono x)
    (hx : ∀ i : Fin m, x i ∈ Set.Icc a b) {lam : ℝ} (hlam : 0 < lam)
    {â : Fin (n + 2) → ℝ}
    (hsol : IsHPSplineNormalSol a b n α x w (fun i ↦ expGen₀ α (x i)) lam â) :
    ∃ i : Fin m, hpSplineEval a b n α â (x i) ≠ expGen₀ α (x i) := by
  by_contra hall
  push Not at hall
  have hdiff0 := expDiff2Fin_eq_zero_of_isHPSplineNormalSol_of_eval_eq α hlam.ne' hsol hall
  obtain ⟨g, hg_mem, hg_eq⟩ := exists_mem_expPolySpace2_neg_of_expDiff2Fin_eq_zero hab hn hdiff0
  have hsub_mem : g - expGen₀ α ∈ expPolySpace4 α :=
    Submodule.sub_mem _ (expPolySpace2_neg_le_expPolySpace4 α hg_mem)
      (expPolySpace2_le_expPolySpace4 α (expGen₀_mem_expPolySpace2 α))
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  let i₂ : Fin m := ⟨2, by omega⟩
  let i₃ : Fin m := ⟨3, by omega⟩
  have hsub_at : ∀ i : Fin m, (g - expGen₀ α) (x i) = 0 := fun i ↦ by
    rw [Pi.sub_apply, ← hg_eq (x i) (hx i), ← hpSplineEval_apply, ← hall i, sub_self]
  have hge_eq : g = expGen₀ α :=
    sub_eq_zero.mp (eq_zero_of_mem_expPolySpace4_of_four_zeros hα hsub_mem
      (hx_mono (Fin.mk_lt_mk.mpr (by omega))) (hx_mono (Fin.mk_lt_mk.mpr (by omega)))
      (hx_mono (Fin.mk_lt_mk.mpr (by omega)))
      (hsub_at i₀) (hsub_at i₁) (hsub_at i₂) (hsub_at i₃))
  have hexp_mem : expGen₀ α ∈ expPolySpace2 (-α) := by rwa [← hge_eq]
  exact expDiff2Fun_expGen₀_ne_zero (h := 1) one_ne_zero hα
    (expDiff2Fun_eq_zero_of_mem_expPolySpace2_neg hexp_mem)

/-! ### 4. Conservation of First and Second Exponential and Classical Moments -/

private lemma sum_weighted_eval_eq_of_isHPSplineNormalSol_of_mem_expPolySpace2_neg
    {a b : ℝ} {n : ℕ} (hab : a < b) (hn : 2 ≤ n) (α : ℝ)
    {m : ℕ} {x w : Fin m → ℝ} (hx : ∀ i : Fin m, x i ∈ Set.Icc a b)
    (y : Fin m → ℝ) (lam : ℝ) {â : Fin (n + 2) → ℝ}
    (hsol : IsHPSplineNormalSol a b n α x w y lam â)
    {f : ℝ → ℝ} (hf : f ∈ expPolySpace2 (-α)) :
    ∑ i : Fin m, w i * f (x i) * hpSplineEval a b n α â (x i) =
      ∑ i : Fin m, w i * f (x i) * y i := by
  let c : Fin (n + 2) → ℝ := hbReprodCoeffs a b n α f
  let B := hbCollocationMatrix a b n α x
  let D := hpPenaltyMatrix n (uniformStep a b n) α
  have hf_seg : f ∈ expSplineSegSpace α := expPolySpace2_neg_le_expSplineSegSpace α hf
  have hBc : Matrix.mulVec B c = fun i ↦ f (x i) := by
    ext i
    rw [hbCollocationMatrix_mulVec]
    exact hbReprodCoeffs_spec hab hn α hf_seg (x i) (hx i)
  have hDc : Matrix.mulVec D c = 0 := hpPenaltyMatrix_mulVec_hbReprodCoeffs_eq_zero hab hn hf
  have hres := (isHPSplineNormalSol_iff a b n α x w y lam â).mp hsol
  have hdot := congrArg (dotProduct c) hres
  have hlhs : dotProduct c
      (Matrix.mulVec (B.transpose * Matrix.diagonal w) (y - Matrix.mulVec B â)) =
      ∑ i : Fin m, w i * f (x i) * y i -
        ∑ i : Fin m, w i * f (x i) * hpSplineEval a b n α â (x i) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hBc,
      ← Finset.sum_sub_distrib]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.sub_apply, B, hbCollocationMatrix_mulVec,
      hpSplineEval_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hrhs : dotProduct c (lam • Matrix.mulVec (D.transpose * D) â) = 0 := by
    rw [dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, hDc, zero_dotProduct, mul_zero]
  rw [hlhs, hrhs, sub_eq_zero] at hdot
  exact hdot.symm

/-- Weighted conservation of the first and second exponential moments (`e^{-α x_i}` and
`x_i e^{-α x_i}`) for any HP-spline normal solution `â` and any `lam : ℝ`. -/
theorem hpSpline_exp_moments_weighted_eq
    {a b : ℝ} {n : ℕ} (hab : a < b) (hn : 2 ≤ n) (α : ℝ)
    {m : ℕ} {x w : Fin m → ℝ} (hx : ∀ i : Fin m, x i ∈ Set.Icc a b)
    (y : Fin m → ℝ) (lam : ℝ) {â : Fin (n + 2) → ℝ}
    (hsol : IsHPSplineNormalSol a b n α x w y lam â) :
    (∑ i : Fin m, w i * Real.exp (-α * x i) * hpSplineEval a b n α â (x i) =
        ∑ i : Fin m, w i * Real.exp (-α * x i) * y i) ∧
      (∑ i : Fin m, w i * (x i * Real.exp (-α * x i)) * hpSplineEval a b n α â (x i) =
        ∑ i : Fin m, w i * (x i * Real.exp (-α * x i)) * y i) :=
  ⟨sum_weighted_eval_eq_of_isHPSplineNormalSol_of_mem_expPolySpace2_neg
      hab hn α hx y lam hsol (expGen₀_mem_expPolySpace2 (-α)),
    sum_weighted_eval_eq_of_isHPSplineNormalSol_of_mem_expPolySpace2_neg
      hab hn α hx y lam hsol (expGen₁_mem_expPolySpace2 (-α))⟩

/-- Conservation of the first and second exponential moments (`e^{-α x_i}` and `x_i e^{-α x_i}`)
for unit-weight HP-splines (`w = fun _ ↦ 1`) independently of `lam`. -/
theorem hpSpline_exp_moments_eq
    {a b : ℝ} {n : ℕ} (hab : a < b) (hn : 2 ≤ n) (α : ℝ)
    {m : ℕ} {x : Fin m → ℝ} (hx : ∀ i : Fin m, x i ∈ Set.Icc a b)
    (y : Fin m → ℝ) (lam : ℝ) {â : Fin (n + 2) → ℝ}
    (hsol : IsHPSplineNormalSol a b n α x (fun _ ↦ 1) y lam â) :
    (∑ i : Fin m, Real.exp (-α * x i) * hpSplineEval a b n α â (x i) =
        ∑ i : Fin m, Real.exp (-α * x i) * y i) ∧
      (∑ i : Fin m, x i * Real.exp (-α * x i) * hpSplineEval a b n α â (x i) =
        ∑ i : Fin m, x i * Real.exp (-α * x i) * y i) := by
  simpa only [one_mul] using hpSpline_exp_moments_weighted_eq hab hn α hx y lam hsol

/-- At zero frequency `α = 0`, exponential moment conservation reduces to conservation of the
first and second classical moments (`∑_i ŷ_i = ∑_i y_i` and `∑_i x_i ŷ_i = ∑_i x_i y_i`). -/
theorem hpSpline_classical_moments_eq
    {a b : ℝ} {n : ℕ} (hab : a < b) (hn : 2 ≤ n)
    {m : ℕ} {x : Fin m → ℝ} (hx : ∀ i : Fin m, x i ∈ Set.Icc a b)
    (y : Fin m → ℝ) (lam : ℝ) {â : Fin (n + 2) → ℝ}
    (hsol : IsHPSplineNormalSol a b n 0 x (fun _ ↦ 1) y lam â) :
    (∑ i : Fin m, hpSplineEval a b n 0 â (x i) = ∑ i : Fin m, y i) ∧
      (∑ i : Fin m, x i * hpSplineEval a b n 0 â (x i) = ∑ i : Fin m, x i * y i) := by
  simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul, mul_one] using
    hpSpline_exp_moments_eq hab hn 0 hx y lam hsol

end Papers.arxiv_2202_06678
