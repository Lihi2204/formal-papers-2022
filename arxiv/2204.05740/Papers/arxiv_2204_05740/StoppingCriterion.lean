module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Mach, Lothar Reichel, and Marc Van
   Barel, "Adaptive cross approximation for Tikhonov regularization in general form",
   arXiv:2204.05740 (v1), https://arxiv.org/abs/2204.05740 (2022-04-12). Original paper copyright
   (c) 2022 Thomas Mach, Lothar Reichel, and Marc Van Barel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2204_05740.AdaptiveCrossApprox

/-!
# ACA Stopping Criterion and Sampled Frobenius Error Estimator

Formalization of the adaptive cross approximation (ACA) stopping criterion, discrepancy splitting,
spectral-to-Frobenius operator norm bounds, and sampled Frobenius error estimator `S_k`
(Section 3.3, ) from Thomas Mach, Lothar Reichel, and Marc Van Barel, *Adaptive
cross approximation for Tikhonov regularization in general form*, `arXiv:2204.05740v1`. All
results use standard Lean axioms.

## Main declarations

- **Discrepancy splitting and Frobenius remainder identity**:
  `Papers.arxiv_2204_05740.norm_toEuclideanLin_sub_eq_add_sub`,
  `Papers.arxiv_2204_05740.frobeniusNorm_sub_acaApprox_eq_acaRem`.
- **Spectral-to-Frobenius operator norm bounds**:
  `Papers.arxiv_2204_05740.norm_toEuclideanLin_sub_le_opNorm_add`,
  `Papers.arxiv_2204_05740.opNorm_sub_acaApprox_le_frobenius`,
  `Papers.arxiv_2204_05740.opNorm_sub_acaApprox_le_frobenius_acaRem`.
- **Sampled Frobenius error estimator (`S_k`)**:
  `Papers.arxiv_2204_05740.acaSampledErrorEst`,
  `Papers.arxiv_2204_05740.acaSampledErrorEst_def`,
  `Papers.arxiv_2204_05740.acaSampledErrorEst_nonneg`,
  `Papers.arxiv_2204_05740.acaSampledErrorEst_empty`,
  `Papers.arxiv_2204_05740.acaSampledErrorEst_acaApprox_eq`,
  `Papers.arxiv_2204_05740.acaSampledErrorEst_univ_eq_frobeniusNorm`,
  `Papers.arxiv_2204_05740.acaRemSampledErrorEst`,
  `Papers.arxiv_2204_05740.acaRemSampledErrorEst_def`,
  `Papers.arxiv_2204_05740.acaRemSampledErrorEst_nonneg`,
  `Papers.arxiv_2204_05740.acaRemSampledErrorEst_empty`,
  `Papers.arxiv_2204_05740.acaRemSampledErrorEst_eq_zero_of_rank_le`,
  `Papers.arxiv_2204_05740.acaRemSampledErrorEst_eq_zero_of_rank_eq`,
  `Papers.arxiv_2204_05740.acaRemSampledErrorEst_univ_eq_frobeniusNorm`.
- **Minimal ACA stopping step (`k*`) and stopping residual bounds**:
  `Papers.arxiv_2204_05740.IsAcaStoppingAt`,
  `Papers.arxiv_2204_05740.isAcaStoppingAt_def`,
  `Papers.arxiv_2204_05740.isAcaStoppingAt_iff`,
  `Papers.arxiv_2204_05740.acaMinStoppingStep`,
  `Papers.arxiv_2204_05740.isAcaStoppingAt_acaMinStoppingStep`,
  `Papers.arxiv_2204_05740.acaMinStoppingStep_le`,
  `Papers.arxiv_2204_05740.not_isAcaStoppingAt_of_lt_acaMinStoppingStep`,
  `Papers.arxiv_2204_05740.opNorm_sub_acaApprox_le_acaRemSampledErrorEst_univ`,
  `Papers.arxiv_2204_05740.norm_acaStopping_residual_le`,
  `Papers.arxiv_2204_05740.norm_acaStopping_residual_univ_le`,
  `Papers.arxiv_2204_05740.exists_residual_le_of_isAcaStoppingAt_univ`.

## Source correspondence

- `paper15.tex`, Section 3.3 (, lines 522–566):
  - Discrepancy splitting (`\eqref{discrp2}`, `\eqref{eq900}`, lines 526–538):
    `Papers.arxiv_2204_05740.norm_toEuclideanLin_sub_eq_add_sub`,
    `Papers.arxiv_2204_05740.norm_toEuclideanLin_sub_le_opNorm_add`.
  - Spectral-to-Frobenius bound and sampled Frobenius error estimator `S_k` (`\eqref{Sk}`,
    lines 541–552):
    `Papers.arxiv_2204_05740.frobeniusNorm_sub_acaApprox_eq_acaRem`,
    `Papers.arxiv_2204_05740.opNorm_sub_acaApprox_le_frobenius`,
    `Papers.arxiv_2204_05740.opNorm_sub_acaApprox_le_frobenius_acaRem`,
    `Papers.arxiv_2204_05740.acaSampledErrorEst`,
    `Papers.arxiv_2204_05740.acaSampledErrorEst_def`,
    `Papers.arxiv_2204_05740.acaSampledErrorEst_nonneg`,
    `Papers.arxiv_2204_05740.acaSampledErrorEst_empty`,
    `Papers.arxiv_2204_05740.acaSampledErrorEst_acaApprox_eq`,
    `Papers.arxiv_2204_05740.acaSampledErrorEst_univ_eq_frobeniusNorm`,
    `Papers.arxiv_2204_05740.acaRemSampledErrorEst`,
    `Papers.arxiv_2204_05740.acaRemSampledErrorEst_def`,
    `Papers.arxiv_2204_05740.acaRemSampledErrorEst_nonneg`,
    `Papers.arxiv_2204_05740.acaRemSampledErrorEst_empty`,
    `Papers.arxiv_2204_05740.acaRemSampledErrorEst_eq_zero_of_rank_le`,
    `Papers.arxiv_2204_05740.acaRemSampledErrorEst_eq_zero_of_rank_eq`,
    `Papers.arxiv_2204_05740.acaRemSampledErrorEst_univ_eq_frobeniusNorm`.
  - Minimal stopping step `k*` and residual upper bound `(η₁ + η₂) δ` (lines 554–565):
    `Papers.arxiv_2204_05740.IsAcaStoppingAt`,
    `Papers.arxiv_2204_05740.isAcaStoppingAt_def`,
    `Papers.arxiv_2204_05740.isAcaStoppingAt_iff`,
    `Papers.arxiv_2204_05740.acaMinStoppingStep`,
    `Papers.arxiv_2204_05740.isAcaStoppingAt_acaMinStoppingStep`,
    `Papers.arxiv_2204_05740.acaMinStoppingStep_le`,
    `Papers.arxiv_2204_05740.not_isAcaStoppingAt_of_lt_acaMinStoppingStep`,
    `Papers.arxiv_2204_05740.opNorm_sub_acaApprox_le_acaRemSampledErrorEst_univ`,
    `Papers.arxiv_2204_05740.norm_acaStopping_residual_le`,
    `Papers.arxiv_2204_05740.norm_acaStopping_residual_univ_le`,
    `Papers.arxiv_2204_05740.exists_residual_le_of_isAcaStoppingAt_univ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_05740

open Matrix

/-! ### 1. Discrepancy splitting and Frobenius remainder identity -/

section DiscrepancyDecomp

/-- Exact Euclidean-norm splitting `‖A x - g‖ = ‖(A - M) x + (M x - g)‖` for matrices
`A M : Matrix m n ℝ` acting on `EuclideanSpace ℝ n`. -/
theorem norm_toEuclideanLin_sub_eq_add_sub {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A M : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (g : EuclideanSpace ℝ m) :
    ‖A.toEuclideanLin x - g‖ = ‖(A - M).toEuclideanLin x + (M.toEuclideanLin x - g)‖ := by
  rw [map_sub, LinearMap.sub_apply, sub_add_sub_cancel]

/-- The Frobenius norm of `A - acaApprox A pivots k` equals the Frobenius norm of the remainder
`acaRem A pivots k`. -/
theorem frobeniusNorm_sub_acaApprox_eq_acaRem {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (pivots : ℕ → m × n) (k : ℕ) :
    @Norm.norm (Matrix m n ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm
        (A - acaApprox A pivots k) =
      @Norm.norm (Matrix m n ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm
        (acaRem A pivots k) := by
  rw [acaRem_def]

end DiscrepancyDecomp

/-! ### 2. Spectral-to-Frobenius operator norm bounds -/

section SpectralBounds

open scoped Matrix.Norms.L2Operator

/-- Spectral-norm residual upper bound `‖A x - g‖ ≤ ‖A - M‖ * ‖x‖ + ‖M x - g‖` under
`Matrix.Norms.L2Operator`. -/
theorem norm_toEuclideanLin_sub_le_opNorm_add {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A M : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (g : EuclideanSpace ℝ m) :
    ‖A.toEuclideanLin x - g‖ ≤ ‖A - M‖ * ‖x‖ + ‖M.toEuclideanLin x - g‖ := by
  rw [norm_toEuclideanLin_sub_eq_add_sub A M x g]
  exact (norm_add_le _ _).trans (add_le_add ((A - M).l2_opNorm_mulVec x) le_rfl)

private lemma l2_opNorm_le_frobenius_norm_real {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (B : Matrix m n ℝ) :
    ‖B‖ ≤ @Norm.norm (Matrix m n ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm B := by
  let frobB : ℝ := @Norm.norm (Matrix m n ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm B
  have hfrob_def : frobB = Real.sqrt (∑ i : m, ∑ j : n, (B i j) ^ 2) := by
    have hdef := @frobenius_norm_def m n ℝ _ _ _ B
    change frobB = _ at hdef
    rw [hdef, ← Real.sqrt_eq_rpow]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hfrob_nonneg : 0 ≤ frobB := by
    rw [hfrob_def]
    exact Real.sqrt_nonneg _
  have hfrob_sq : frobB ^ 2 = ∑ i : m, ∑ j : n, (B i j) ^ 2 := by
    rw [hfrob_def]
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hfrob_nonneg fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hfrob_nonneg (norm_nonneg x))).mp ?_
  rw [mul_pow, hfrob_sq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hrow : ∀ i : m,
      ‖(((toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
          LinearMap.toContinuousLinearMap B) x).ofLp i‖ ^ 2 ≤
        (∑ j : n, (B i j) ^ 2) * ∑ j : n, ‖x.ofLp j‖ ^ 2 := by
    intro i
    have happ : (((toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
        LinearMap.toContinuousLinearMap B) x).ofLp i = ∑ j : n, B i j * x.ofLp j := by
      rfl
    rw [happ, Real.norm_eq_abs, sq_abs]
    simpa only [Real.norm_eq_abs, sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (B i) x.ofLp
  exact (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq (Finset.sum_mul _ _ _).symm

/-- Under `Matrix.Norms.L2Operator`, the spectral error `‖A - acaApprox A pivots k‖` is bounded
above by the Frobenius norm of `A - acaApprox A pivots k`. -/
theorem opNorm_sub_acaApprox_le_frobenius {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (pivots : ℕ → m × n) (k : ℕ) :
    ‖A - acaApprox A pivots k‖ ≤
      @Norm.norm (Matrix m n ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm
        (A - acaApprox A pivots k) :=
  l2_opNorm_le_frobenius_norm_real (A - acaApprox A pivots k)

/-- Under `Matrix.Norms.L2Operator`, `‖A - acaApprox A pivots k‖` is bounded above by the
Frobenius norm of the ACA remainder `acaRem A pivots k`. -/
theorem opNorm_sub_acaApprox_le_frobenius_acaRem {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (pivots : ℕ → m × n) (k : ℕ) :
    ‖A - acaApprox A pivots k‖ ≤
      @Norm.norm (Matrix m n ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm (acaRem A pivots k) := by
  rw [← frobeniusNorm_sub_acaApprox_eq_acaRem]
  exact opNorm_sub_acaApprox_le_frobenius A pivots k

end SpectralBounds

/-! ### 3. Sampled Frobenius error estimator `S_k` -/

section SampledErrorEstimator

/-- Sampled Frobenius error estimator
`√(∑ p ∈ sampleSet, |A p.1 p.2 - M p.1 p.2| ^ 2) * (|m| * |n|) / |sampleSet|` approximating
`‖A - M‖_F` from a finite sample set `sampleSet : Finset (m × n)`. -/
noncomputable def acaSampledErrorEst {m n : Type*} [Fintype m] [Fintype n]
    (A M : Matrix m n ℝ) (sampleSet : Finset (m × n)) : ℝ :=
  Real.sqrt (∑ p ∈ sampleSet, |A p.1 p.2 - M p.1 p.2| ^ 2) *
    ((Fintype.card m * Fintype.card n : ℕ) : ℝ) / (sampleSet.card : ℝ)

/-- Definitional expansion of `acaSampledErrorEst`. -/
theorem acaSampledErrorEst_def {m n : Type*} [Fintype m] [Fintype n]
    (A M : Matrix m n ℝ) (sampleSet : Finset (m × n)) :
    acaSampledErrorEst A M sampleSet =
      Real.sqrt (∑ p ∈ sampleSet, |A p.1 p.2 - M p.1 p.2| ^ 2) *
        ((Fintype.card m * Fintype.card n : ℕ) : ℝ) / (sampleSet.card : ℝ) := by
  rfl

/-- Remainder-based sampled Frobenius error estimator `S_k` computed from the tracked ACA
remainder entries `acaRem A pivots k p.1 p.2` on `sampleSet`. -/
noncomputable def acaRemSampledErrorEst {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (pivots : ℕ → m × n) (k : ℕ) (sampleSet : Finset (m × n)) : ℝ :=
  Real.sqrt (∑ p ∈ sampleSet, |acaRem A pivots k p.1 p.2| ^ 2) *
    ((Fintype.card m * Fintype.card n : ℕ) : ℝ) / (sampleSet.card : ℝ)

/-- Definitional expansion of `acaRemSampledErrorEst`. -/
theorem acaRemSampledErrorEst_def {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (pivots : ℕ → m × n) (k : ℕ) (sampleSet : Finset (m × n)) :
    acaRemSampledErrorEst A pivots k sampleSet =
      Real.sqrt (∑ p ∈ sampleSet, |acaRem A pivots k p.1 p.2| ^ 2) *
        ((Fintype.card m * Fintype.card n : ℕ) : ℝ) / (sampleSet.card : ℝ) := by
  rfl

/-- Evaluating `acaSampledErrorEst` at the `k`-step ACA approximation `acaApprox A pivots k`
coincides identically with `acaRemSampledErrorEst A pivots k sampleSet`. -/
theorem acaSampledErrorEst_acaApprox_eq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (pivots : ℕ → m × n) (k : ℕ) (sampleSet : Finset (m × n)) :
    acaSampledErrorEst A (acaApprox A pivots k) sampleSet =
      acaRemSampledErrorEst A pivots k sampleSet := by
  rw [acaSampledErrorEst_def, acaRemSampledErrorEst_def]
  simp_rw [acaRem_apply]

/-- Nonnegativity of `acaSampledErrorEst`. -/
theorem acaSampledErrorEst_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (A M : Matrix m n ℝ) (sampleSet : Finset (m × n)) :
    0 ≤ acaSampledErrorEst A M sampleSet := by
  rw [acaSampledErrorEst_def]
  positivity

/-- Nonnegativity of `acaRemSampledErrorEst`. -/
theorem acaRemSampledErrorEst_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (pivots : ℕ → m × n) (k : ℕ) (sampleSet : Finset (m × n)) :
    0 ≤ acaRemSampledErrorEst A pivots k sampleSet := by
  rw [acaRemSampledErrorEst_def]
  positivity

/-- On the empty sample set, `acaSampledErrorEst` evaluates to `0`. -/
@[simp, grind =] theorem acaSampledErrorEst_empty {m n : Type*} [Fintype m] [Fintype n]
    (A M : Matrix m n ℝ) :
    acaSampledErrorEst A M ∅ = 0 := by
  simp [acaSampledErrorEst_def]

/-- On the empty sample set, `acaRemSampledErrorEst` evaluates to `0`. -/
@[simp, grind =] theorem acaRemSampledErrorEst_empty {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (pivots : ℕ → m × n) (k : ℕ) :
    acaRemSampledErrorEst A pivots k ∅ = 0 := by
  simp [acaRemSampledErrorEst_def]

/-- When `A.rank ≤ k` and the first `k` ACA pivot values are nonzero, the sampled error estimator
`acaRemSampledErrorEst A pivots k sampleSet` vanishes identically for any `sampleSet`. -/
theorem acaRemSampledErrorEst_eq_zero_of_rank_le {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (pivots : ℕ → m × n) (k : ℕ) (sampleSet : Finset (m × n))
    (hpiv : ∀ t < k, acaPivotVal A pivots t ≠ 0) (hrank : A.rank ≤ k) :
    acaRemSampledErrorEst A pivots k sampleSet = 0 := by
  rw [acaRemSampledErrorEst_def, acaRem_eq_zero_of_rank_le A pivots k hpiv hrank]
  simp

/-- When `A.rank = k` and the first `k` ACA pivot values are nonzero, `S_k = 0`. -/
theorem acaRemSampledErrorEst_eq_zero_of_rank_eq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (pivots : ℕ → m × n) (k : ℕ) (sampleSet : Finset (m × n))
    (hpiv : ∀ t < k, acaPivotVal A pivots t ≠ 0) (hrank : A.rank = k) :
    acaRemSampledErrorEst A pivots k sampleSet = 0 :=
  acaRemSampledErrorEst_eq_zero_of_rank_le A pivots k sampleSet hpiv hrank.le

/-- **Full-sample exact Frobenius recovery**: on nonempty index types `m` and `n`, evaluating
`acaSampledErrorEst A M` on `Finset.univ` recovers the exact Frobenius norm of `A - M`. -/
theorem acaSampledErrorEst_univ_eq_frobeniusNorm {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] (A M : Matrix m n ℝ) :
    acaSampledErrorEst A M Finset.univ =
      @Norm.norm (Matrix m n ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm (A - M) := by
  have hcard_pos : 0 < Fintype.card m * Fintype.card n :=
    Nat.mul_pos Fintype.card_pos Fintype.card_pos
  have hcard_ne : ((Fintype.card m * Fintype.card n : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hcard_pos.ne'
  have huniv_card : ((Finset.univ : Finset (m × n)).card : ℝ) =
      ((Fintype.card m * Fintype.card n : ℕ) : ℝ) := by
    rw [Finset.card_univ, Fintype.card_prod]
  rw [acaSampledErrorEst_def, huniv_card, mul_div_cancel_right₀ _ hcard_ne]
  have hfrob := @frobenius_norm_def m n ℝ _ _ _ (A - M)
  rw [hfrob, ← Real.sqrt_eq_rpow]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.sub_apply, Real.rpow_two, Real.norm_eq_abs]

/-- **Full-sample remainder Frobenius recovery**: on nonempty index types `m` and `n`,
`acaRemSampledErrorEst A pivots k Finset.univ` equals the Frobenius norm of `acaRem A pivots k`. -/
theorem acaRemSampledErrorEst_univ_eq_frobeniusNorm {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] (A : Matrix m n ℝ) (pivots : ℕ → m × n) (k : ℕ) :
    acaRemSampledErrorEst A pivots k Finset.univ =
      @Norm.norm (Matrix m n ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm (acaRem A pivots k) := by
  rw [← acaSampledErrorEst_acaApprox_eq, acaSampledErrorEst_univ_eq_frobeniusNorm,
    frobeniusNorm_sub_acaApprox_eq_acaRem]

end SampledErrorEstimator

/-! ### 4. Minimal ACA stopping step `k*` -/

section StoppingCriterion

/-- Predicate expressing that the ACA stopping criterion holds at step `k`: there exists a
regularization parameter `μ > 0` such that `S_k ‖x_μ(M_k)‖ = η₁ δ` and
`‖M_k x_μ(M_k) - g‖ ≤ η₂ δ`. -/
def IsAcaStoppingAt {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (pivots : ℕ → m × n) (sampleSet : Finset (m × n))
    (xSol : ℕ → ℝ → EuclideanSpace ℝ n) (g : EuclideanSpace ℝ m)
    (η₁ η₂ δ : ℝ) (k : ℕ) : Prop :=
  ∃ μ > 0,
    acaRemSampledErrorEst A pivots k sampleSet * ‖xSol k μ‖ = η₁ * δ ∧
    ‖(acaApprox A pivots k).toEuclideanLin (xSol k μ) - g‖ ≤ η₂ * δ

/-- Definitional expansion of `IsAcaStoppingAt`. -/
theorem isAcaStoppingAt_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (pivots : ℕ → m × n) (sampleSet : Finset (m × n))
    (xSol : ℕ → ℝ → EuclideanSpace ℝ n) (g : EuclideanSpace ℝ m)
    (η₁ η₂ δ : ℝ) (k : ℕ) :
    IsAcaStoppingAt A pivots sampleSet xSol g η₁ η₂ δ k ↔
      ∃ μ > 0,
        acaRemSampledErrorEst A pivots k sampleSet * ‖xSol k μ‖ = η₁ * δ ∧
        ‖(acaApprox A pivots k).toEuclideanLin (xSol k μ) - g‖ ≤ η₂ * δ := by
  rfl

/-- Characterization of `IsAcaStoppingAt`. -/
@[simp, grind =] theorem isAcaStoppingAt_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {pivots : ℕ → m × n} {sampleSet : Finset (m × n)}
    {xSol : ℕ → ℝ → EuclideanSpace ℝ n} {g : EuclideanSpace ℝ m}
    {η₁ η₂ δ : ℝ} {k : ℕ} :
    IsAcaStoppingAt A pivots sampleSet xSol g η₁ η₂ δ k ↔
      ∃ μ > 0,
        acaRemSampledErrorEst A pivots k sampleSet * ‖xSol k μ‖ = η₁ * δ ∧
        ‖(acaApprox A pivots k).toEuclideanLin (xSol k μ) - g‖ ≤ η₂ * δ := by
  rfl

/-- The minimal ACA stopping step `k*`, defined as the smallest `k : ℕ` satisfying
`IsAcaStoppingAt` given that at least one such step exists. -/
noncomputable def acaMinStoppingStep {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (pivots : ℕ → m × n) (sampleSet : Finset (m × n))
    (xSol : ℕ → ℝ → EuclideanSpace ℝ n) (g : EuclideanSpace ℝ m)
    (η₁ η₂ δ : ℝ)
    (h : ∃ k, IsAcaStoppingAt A pivots sampleSet xSol g η₁ η₂ δ k) : ℕ := by
  classical
  exact Nat.find h

/-- The minimal step `acaMinStoppingStep` satisfies `IsAcaStoppingAt`. -/
theorem isAcaStoppingAt_acaMinStoppingStep {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (pivots : ℕ → m × n) (sampleSet : Finset (m × n))
    (xSol : ℕ → ℝ → EuclideanSpace ℝ n) (g : EuclideanSpace ℝ m)
    (η₁ η₂ δ : ℝ)
    (h : ∃ k, IsAcaStoppingAt A pivots sampleSet xSol g η₁ η₂ δ k) :
    IsAcaStoppingAt A pivots sampleSet xSol g η₁ η₂ δ
      (acaMinStoppingStep A pivots sampleSet xSol g η₁ η₂ δ h) := by
  classical
  unfold acaMinStoppingStep
  convert Nat.find_spec h

/-- **Minimality of `k*`**: `acaMinStoppingStep` is less than or equal to every step `k`
at which `IsAcaStoppingAt` holds. -/
theorem acaMinStoppingStep_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (pivots : ℕ → m × n) (sampleSet : Finset (m × n))
    (xSol : ℕ → ℝ → EuclideanSpace ℝ n) (g : EuclideanSpace ℝ m)
    (η₁ η₂ δ : ℝ)
    (h : ∃ k, IsAcaStoppingAt A pivots sampleSet xSol g η₁ η₂ δ k)
    {k : ℕ} (hk : IsAcaStoppingAt A pivots sampleSet xSol g η₁ η₂ δ k) :
    acaMinStoppingStep A pivots sampleSet xSol g η₁ η₂ δ h ≤ k := by
  classical
  unfold acaMinStoppingStep
  convert Nat.find_min' h hk

/-- No step strictly smaller than `acaMinStoppingStep` satisfies `IsAcaStoppingAt`. -/
theorem not_isAcaStoppingAt_of_lt_acaMinStoppingStep {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (pivots : ℕ → m × n) (sampleSet : Finset (m × n))
    (xSol : ℕ → ℝ → EuclideanSpace ℝ n) (g : EuclideanSpace ℝ m)
    (η₁ η₂ δ : ℝ)
    (h : ∃ k, IsAcaStoppingAt A pivots sampleSet xSol g η₁ η₂ δ k)
    {j : ℕ} (hj : j < acaMinStoppingStep A pivots sampleSet xSol g η₁ η₂ δ h) :
    ¬ IsAcaStoppingAt A pivots sampleSet xSol g η₁ η₂ δ j := by
  intro hj_stop
  exact hj.not_ge (acaMinStoppingStep_le A pivots sampleSet xSol g η₁ η₂ δ h hj_stop)

end StoppingCriterion

/-! ### 5. Stopping residual upper bounds -/

section StoppingResidualBounds

open scoped Matrix.Norms.L2Operator

/-- Under `Matrix.Norms.L2Operator` on nonempty index types `m` and `n`, the spectral error
`‖A - acaApprox A pivots k‖` is bounded above by the full-sample estimator
`acaRemSampledErrorEst A pivots k Finset.univ`. -/
theorem opNorm_sub_acaApprox_le_acaRemSampledErrorEst_univ {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Nonempty m] [Nonempty n] (A : Matrix m n ℝ) (pivots : ℕ → m × n) (k : ℕ) :
    ‖A - acaApprox A pivots k‖ ≤ acaRemSampledErrorEst A pivots k Finset.univ := by
  rw [acaRemSampledErrorEst_univ_eq_frobeniusNorm]
  exact opNorm_sub_acaApprox_le_frobenius_acaRem A pivots k

/-- **ACA stopping residual upper bound**: whenever `S_k ‖x‖ = η₁ δ`,
`‖M_k x - g‖ ≤ η₂ δ`, and `‖A - M_k‖ ≤ S_k`, the true discrepancy satisfies
`‖A x - g‖ ≤ (η₁ + η₂) δ`. -/
theorem norm_acaStopping_residual_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {pivots : ℕ → m × n} {k : ℕ} {sampleSet : Finset (m × n)}
    {x : EuclideanSpace ℝ n} {g : EuclideanSpace ℝ m} {η₁ η₂ δ : ℝ}
    (hS : acaRemSampledErrorEst A pivots k sampleSet * ‖x‖ = η₁ * δ)
    (hM : ‖(acaApprox A pivots k).toEuclideanLin x - g‖ ≤ η₂ * δ)
    (hop : ‖A - acaApprox A pivots k‖ ≤ acaRemSampledErrorEst A pivots k sampleSet) :
    ‖A.toEuclideanLin x - g‖ ≤ (η₁ + η₂) * δ := by
  calc ‖A.toEuclideanLin x - g‖
      ≤ ‖A - acaApprox A pivots k‖ * ‖x‖ + ‖(acaApprox A pivots k).toEuclideanLin x - g‖ :=
        norm_toEuclideanLin_sub_le_opNorm_add A (acaApprox A pivots k) x g
    _ ≤ acaRemSampledErrorEst A pivots k sampleSet * ‖x‖ + η₂ * δ :=
        add_le_add (mul_le_mul_of_nonneg_right hop (norm_nonneg x)) hM
    _ = η₁ * δ + η₂ * δ := by rw [hS]
    _ = (η₁ + η₂) * δ := (add_mul η₁ η₂ δ).symm

/-- **Unconditional full-sample ACA stopping residual bound**: on nonempty index types `m` and `n`,
if `S_k(univ) ‖x‖ = η₁ δ` and `‖M_k x - g‖ ≤ η₂ δ`, then `‖A x - g‖ ≤ (η₁ + η₂) δ` with no
auxiliary norm-approximation assumption. -/
theorem norm_acaStopping_residual_univ_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Nonempty m] [Nonempty n] {A : Matrix m n ℝ} {pivots : ℕ → m × n} {k : ℕ}
    {x : EuclideanSpace ℝ n} {g : EuclideanSpace ℝ m} {η₁ η₂ δ : ℝ}
    (hS : acaRemSampledErrorEst A pivots k Finset.univ * ‖x‖ = η₁ * δ)
    (hM : ‖(acaApprox A pivots k).toEuclideanLin x - g‖ ≤ η₂ * δ) :
    ‖A.toEuclideanLin x - g‖ ≤ (η₁ + η₂) * δ :=
  norm_acaStopping_residual_le hS hM (opNorm_sub_acaApprox_le_acaRemSampledErrorEst_univ A pivots k)

/-- If `IsAcaStoppingAt` holds at step `k` with `sampleSet = Finset.univ` on nonempty index
types, there exists `μ > 0` with `‖A (xSol k μ) - g‖ ≤ (η₁ + η₂) δ`. -/
theorem exists_residual_le_of_isAcaStoppingAt_univ {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Nonempty m] [Nonempty n] {A : Matrix m n ℝ} {pivots : ℕ → m × n}
    {xSol : ℕ → ℝ → EuclideanSpace ℝ n} {g : EuclideanSpace ℝ m} {η₁ η₂ δ : ℝ} {k : ℕ}
    (hk : IsAcaStoppingAt A pivots Finset.univ xSol g η₁ η₂ δ k) :
    ∃ μ > 0, ‖A.toEuclideanLin (xSol k μ) - g‖ ≤ (η₁ + η₂) * δ := by
  obtain ⟨μ, hμ, hS, hM⟩ := hk
  exact ⟨μ, hμ, norm_acaStopping_residual_univ_le hS hM⟩

end StoppingResidualBounds

end Papers.arxiv_2204_05740
