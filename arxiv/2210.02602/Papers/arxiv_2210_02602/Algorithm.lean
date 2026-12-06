module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuan-gang Kang, "Convergence rates of the
   Kaczmarz-Tanabe method for linear systems", arXiv:2210.02602 (v1),
   https://arxiv.org/abs/2210.02602. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2210_02602.ConvergenceRates

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Kaczmarz–Tanabe Incremental Algorithms, Numerical Model Problems, and Sharpness Witnesses

This module formalizes the algorithmic formulation and numerical test problems for the
Kaczmarz–Tanabe method, proving exact characterizations of the forward incremental Process I and II,
a repaired backward incremental Process I matching `kaczmarzIterMatrix` and
`(kaczmarzRowMatrix A)ᵀ`, concrete rank, pseudoinverse, convergence, and perturbation analysis
for Model Problem 1, the analytic partial differential operator identity and boundary regularity
for Model Problem 2, the spectral equivalence `K̄(A) = ‖Q̃‖²`, and sharpness and non-degeneracy
witnesses for residual monotonicity and rank-deficient perturbation rates.

## Main declarations

- `kaczmarzAlgForwardPair`, `kaczmarzAlgForwardQ`,
  `kaczmarzAlgForwardColMatrix`, `kaczmarzAlgForwardIter`: forward incremental
  Process I and II computing `(Q, A_S)` and `{y_k}`.
- `reverseRows`, `reverseVec`: row and coordinate reversal operators.
- `kaczmarzAlgForwardQ_eq_transpose`, `kaczmarzAlgForwardQ_eq_reverseRows`,
  `kaczmarzAlgForwardColMatrix_eq_reverseRows`,
  `kaczmarzAlgForwardColMatrix_mul_scaling_mul`,
  `kaczmarzAlgForwardColMatrix_mul_scaling_toEuclideanLin`,
  `kaczmarzAlgForwardIter_eq_reverseRows`,
  `exists_kaczmarzAlgForward_ne_iterMatrix`: exact transpose and reversed-row
  characterizations of the forward algorithm together with a `2 × 2` separation counterexample.
- `kaczmarzAlgBackwardPair`, `kaczmarzAlgBackwardQ`,
  `kaczmarzAlgBackwardColMatrix`, `kaczmarzAlgBackwardIter`,
  `kaczmarzAlgBackwardQ_eq_iterMatrix`,
  `kaczmarzAlgBackwardColMatrix_eq_rowMatrix_transpose`,
  `kaczmarzAlgBackwardIter_eq_kaczmarzTanabeIter`: repaired backward incremental Process I
  and II matching `kaczmarzIterMatrix`, `(kaczmarzRowMatrix A)ᵀ`, and
  `kaczmarzTanabeIter`.
- `tanabeModel1A`, `tanabeModel1b`, `tanabeModel1Sol`,
  `tanabeModel1MinNormSol`, `tanabeModel1Perturbed`,
  `tanabeModel1A_hasNonzeroRows`, `tanabeModel1_consistent`,
  `tanabeModel1b_mem_range`, `tanabeModel1A_ker_eq_span`,
  `tanabeModel1A_rank_eq_three`, `tanabeModel1A_l2_opNorm_iterMatrix_eq_one`,
  `tanabeModel1_pinv_toEuclideanLin`, `tanabeModel1_tendsto`,
  `tanabeModel1b_norm_sq`, `tanabeModel1Perturbed_diff_norm_sq`,
  `tanabeModel1Perturbed_diff_norm_sq_gt_five_sum`,
  `tanabeModel1Perturbed_diff_norm_pointOne`: complete rank, Moore–Penrose pseudoinverse,
  convergence, and perturbation norm identities for the `6 × 4` overdetermined test system.
- `tanabeModel2Operator`, `tanabeModel2RHS`, `tanabeModel2Operator_eq_rhs`,
  `tanabeModel2ExactSol`, `tanabeModel2ExactSol_zero_left`,
  `tanabeModel2ExactSol_zero_right`, `tanabeModel2ExactSol_zero_bottom`,
  `tanabeModel2ExactSol_zero_top`, `contDiff_tanabeModel2ExactSol_fst`,
  `contDiff_tanabeModel2ExactSol_snd`, `tanabeModel2Operator_exactSol_eq_rhs`:
  analytic PDE operator identity, Dirichlet boundary vanishing on `[0, 1] × [0, 1]`, and `C^2`
  regularity for the convection–diffusion test problem.
- `exists_kaczmarzResidMatrix_norm_gt_one`: `2 × 1` counterexample showing `‖L‖ ≤ 1` is not
  automatic even under `HasNonzeroRows`.
- `kaczmarzStrictRateFactor_eq_l2_opNorm_tilde_sq`: exact equivalence
  `kaczmarzStrictRateFactor A = ‖kaczmarzTildeMatrix A‖ ^ 2`.
- `exists_rank_lt_perturbed_error_violates_full_rate`: `1 × 2` rank-deficient counterexample
  showing the perturbed error bound fails if `kaczmarzStrictRateFactor A` is replaced by
  `kaczmarzRateFactor A`.
- `exists_nondegenerate_full_rank_resid_contraction_witness`: `2 × 2` non-degenerate
  joint-hypothesis witness with `0 < ‖L‖ ≤ 1` and `0 < K̄(A) < 1`.

## Source correspondence

- `arXiv:2210.02602v1`
  (`Convergence_rates_of_the_Kaczmarz-Tanabe_method_for_linear_systems.tex`):
  - Algorithm 4.1 (`L558–578`): `kaczmarzAlgForwardPair`,
    `kaczmarzAlgForwardQ`, `kaczmarzAlgForwardColMatrix`,
    `kaczmarzAlgForwardIter`, `kaczmarzAlgForwardQ_eq_transpose`,
    `kaczmarzAlgForwardQ_eq_reverseRows`,
    `kaczmarzAlgForwardColMatrix_eq_reverseRows`,
    `kaczmarzAlgForwardIter_eq_reverseRows`,
    `exists_kaczmarzAlgForward_ne_iterMatrix`, `kaczmarzAlgBackwardPair`,
    `kaczmarzAlgBackwardQ_eq_iterMatrix`,
    `kaczmarzAlgBackwardColMatrix_eq_rowMatrix_transpose`,
    `kaczmarzAlgBackwardIter_eq_kaczmarzTanabeIter`.
  - Section 5.1, Model Problem 1, Eqs. (28)–(29), and Table 1 (`L609–653`):
    `tanabeModel1A`, `tanabeModel1b`,
    `tanabeModel1Sol`, `tanabeModel1MinNormSol`, `tanabeModel1A_rank_eq_three`,
    `tanabeModel1A_l2_opNorm_iterMatrix_eq_one`, `tanabeModel1_pinv_toEuclideanLin`,
    `tanabeModel1_tendsto`, `tanabeModel1Perturbed`, `tanabeModel1b_norm_sq`,
    `tanabeModel1Perturbed_diff_norm_sq`,
    `tanabeModel1Perturbed_diff_norm_sq_gt_five_sum`,
    `tanabeModel1Perturbed_diff_norm_pointOne`.
  - Section 5.2, Model Problem 2, Eqs. (30)–(31), and analytic RHS (`L698–709`):
    `tanabeModel2Operator`, `tanabeModel2RHS`, `tanabeModel2Operator_eq_rhs`,
    `tanabeModel2ExactSol`, `tanabeModel2ExactSol_zero_left`,
    `tanabeModel2ExactSol_zero_right`, `tanabeModel2ExactSol_zero_bottom`,
    `tanabeModel2ExactSol_zero_top`, `contDiff_tanabeModel2ExactSol_fst`,
    `contDiff_tanabeModel2ExactSol_snd`, `tanabeModel2Operator_exactSol_eq_rhs`.
  - Theorem 2.9 (`L323–331`): `exists_kaczmarzResidMatrix_norm_gt_one`,
    `exists_nondegenerate_full_rank_resid_contraction_witness`.
  - Corollary 2.11 (`L454–459`): `kaczmarzStrictRateFactor_eq_l2_opNorm_tilde_sq`.
  - Theorem 3.3 (`L511–521`):
    `exists_rank_lt_perturbed_error_violates_full_rate`,
    `exists_nondegenerate_full_rank_resid_contraction_witness`.
-/

public section

namespace Papers.arxiv_2210_02602

open scoped Matrix.Norms.L2Operator InnerProductSpace
open Matrix

variable {m n : ℕ}

/-! ### Row and vector reversal operators -/

/-- Reverses the row order of `A : Matrix (Fin m) (Fin n) ℝ`, mapping row `i` to row `i.rev`. -/
def reverseRows (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ A i.rev j

/-- Definitional unfolding of `reverseRows`. -/
theorem reverseRows_def (A : Matrix (Fin m) (Fin n) ℝ) :
    (reverseRows A) = Matrix.of fun i j ↦ A i.rev j := by rfl

@[simp, grind =]
theorem reverseRows_apply (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    (reverseRows A) i j = A i.rev j := by rfl

@[simp, grind =]
theorem reverseRows_reverseRows (A : Matrix (Fin m) (Fin n) ℝ) :
    (reverseRows (reverseRows A)) = A := by
  ext i j
  simp

@[simp, grind =]
theorem reverseRows_rowVec (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    (rowVec (reverseRows A)) i = (rowVec A) i.rev := by
  ext j
  simp [reverseRows_apply]

/-- Reverses the coordinate order of `b : EuclideanSpace ℝ (Fin m)`. -/
def reverseVec (b : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ b.ofLp i.rev

/-- Definitional unfolding of `reverseVec`. -/
theorem reverseVec_def (b : EuclideanSpace ℝ (Fin m)) :
    reverseVec b = WithLp.toLp 2 fun i ↦ b.ofLp i.rev := by rfl

@[simp, grind =]
theorem ofLp_reverseVec (b : EuclideanSpace ℝ (Fin m)) :
    (reverseVec b).ofLp = fun i ↦ b.ofLp i.rev := by rfl

@[simp, grind =]
theorem reverseVec_apply (b : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    reverseVec b i = b i.rev := by rfl

@[simp, grind =]
theorem reverseVec_reverseVec (b : EuclideanSpace ℝ (Fin m)) :
    reverseVec (reverseVec b) = b := by
  ext i
  simp

/-! ### Printed forward incremental algorithm and characterizations -/

/-- One forward incremental state after `k` steps (`0 ≤ k ≤ m`): starts at `(1, 0)` and at step
`j < m` with `i = ⟨j, hj⟩`, sets column `i` of the second matrix to `Q * a_i` and updates
`Q' = Q - (‖a_i‖₂²)⁻¹ • (Q * a_i a_iᵀ)`. -/
noncomputable def kaczmarzAlgForwardPair (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ :=
  Nat.rec ((1 : Matrix (Fin n) (Fin n) ℝ), (0 : Matrix (Fin n) (Fin m) ℝ))
    (fun j prev ↦
      if hj : j < m then
        (prev.1 - (‖(rowVec A) ⟨j, hj⟩‖ ^ 2)⁻¹ •
            (prev.1 * Matrix.vecMulVec (A ⟨j, hj⟩) (A ⟨j, hj⟩)),
          Matrix.of fun r c ↦
            if c = ⟨j, hj⟩ then (prev.1.toEuclideanLin ((rowVec A) ⟨j, hj⟩)).ofLp r
            else prev.2 r c)
      else prev) k

/-- Definitional unfolding of `kaczmarzAlgForwardPair`. -/
theorem kaczmarzAlgForwardPair_def (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    (kaczmarzAlgForwardPair A) k =
      Nat.rec ((1 : Matrix (Fin n) (Fin n) ℝ), (0 : Matrix (Fin n) (Fin m) ℝ))
        (fun j prev ↦
          if hj : j < m then
            (prev.1 - (‖(rowVec A) ⟨j, hj⟩‖ ^ 2)⁻¹ •
                (prev.1 * Matrix.vecMulVec (A ⟨j, hj⟩) (A ⟨j, hj⟩)),
              Matrix.of fun r c ↦
                if c = ⟨j, hj⟩ then (prev.1.toEuclideanLin ((rowVec A) ⟨j, hj⟩)).ofLp r
                else prev.2 r c)
          else prev) k := by rfl

@[simp, grind =]
theorem kaczmarzAlgForwardPair_zero (A : Matrix (Fin m) (Fin n) ℝ) :
    (kaczmarzAlgForwardPair A) 0 = (1, 0) := by rfl

/-- One-step transition identity for the forward incremental Process I pair. -/
theorem kaczmarzAlgForwardPair_succ (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    (kaczmarzAlgForwardPair A) (k + 1) =
      if hk : k < m then
        (((kaczmarzAlgForwardPair A) k).1 -
            (‖(rowVec A) ⟨k, hk⟩‖ ^ 2)⁻¹ •
              (((kaczmarzAlgForwardPair A) k).1 *
                Matrix.vecMulVec (A ⟨k, hk⟩) (A ⟨k, hk⟩)),
          Matrix.of fun r c ↦
            if c = ⟨k, hk⟩ then
              (((kaczmarzAlgForwardPair A) k).1.toEuclideanLin ((rowVec A) ⟨k, hk⟩)).ofLp r
            else ((kaczmarzAlgForwardPair A) k).2 r c)
      else (kaczmarzAlgForwardPair A) k := by rfl

/-- The cycle matrix `Q` output by the forward incremental Process I after `m` steps. -/
noncomputable def kaczmarzAlgForwardQ (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ((kaczmarzAlgForwardPair A) m).1

/-- Definitional unfolding of `kaczmarzAlgForwardQ`. -/
theorem kaczmarzAlgForwardQ_def (A : Matrix (Fin m) (Fin n) ℝ) :
    (kaczmarzAlgForwardQ A) = ((kaczmarzAlgForwardPair A) m).1 := by rfl

/-- The `n × m` column matrix output by the forward incremental Process I after `m` steps. -/
noncomputable def kaczmarzAlgForwardColMatrix (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  ((kaczmarzAlgForwardPair A) m).2

/-- Definitional unfolding of `kaczmarzAlgForwardColMatrix`. -/
theorem kaczmarzAlgForwardColMatrix_def (A : Matrix (Fin m) (Fin n) ℝ) :
    (kaczmarzAlgForwardColMatrix A) = ((kaczmarzAlgForwardPair A) m).2 := by rfl

/-- Iteration sequence produced by Process II using the outputs of the forward Process I:
`y₀ ↦ y₀`, `y_{k+1} = Q_fwd y_k + C_fwd M b`. -/
noncomputable def kaczmarzAlgForwardIter (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  Nat.rec y₀
    (fun _ y ↦ (kaczmarzAlgForwardQ A).toEuclideanLin y +
      ((kaczmarzAlgForwardColMatrix A) * (kaczmarzScalingMatrix A)).toEuclideanLin b) k

/-- Definitional unfolding of `kaczmarzAlgForwardIter`. -/
theorem kaczmarzAlgForwardIter_def (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (kaczmarzAlgForwardIter A) b y₀ k =
      Nat.rec y₀
        (fun _ y ↦ (kaczmarzAlgForwardQ A).toEuclideanLin y +
          ((kaczmarzAlgForwardColMatrix A) * (kaczmarzScalingMatrix A)).toEuclideanLin b) k := by
  rfl

@[simp, grind =]
theorem kaczmarzAlgForwardIter_zero (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) :
    (kaczmarzAlgForwardIter A) b y₀ 0 = y₀ := by rfl

@[simp, grind =]
theorem kaczmarzAlgForwardIter_succ (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (kaczmarzAlgForwardIter A) b y₀ (k + 1) =
      (kaczmarzAlgForwardQ A).toEuclideanLin ((kaczmarzAlgForwardIter A) b y₀ k) +
        ((kaczmarzAlgForwardColMatrix A) * (kaczmarzScalingMatrix A)).toEuclideanLin b := by rfl

private lemma mul_kaczmarzRowProj_eq_sub (A : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (i : Fin m) :
    Q - (‖(rowVec A) i‖ ^ 2)⁻¹ • (Q * Matrix.vecMulVec (A i) (A i)) =
      Q * (kaczmarzRowProj A) i := by
  rw [kaczmarzRowProj_def, mul_sub, Matrix.mul_one, mul_smul_comm]

private lemma reverseRows_kaczmarzRowProj (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    (kaczmarzRowProj (reverseRows A)) i = (kaczmarzRowProj A) i.rev := by
  rw [kaczmarzRowProj_def, kaczmarzRowProj_def, reverseRows_rowVec]
  rfl

private lemma kaczmarzAlgForwardPair_first_mul_suffix_transpose (A : Matrix (Fin m) (Fin n) ℝ) :
    ∀ k ≤ m,
      ((kaczmarzAlgForwardPair A) k).1 * ((kaczmarzSuffixProd A) k)ᵀ = (kaczmarzIterMatrix A)ᵀ
  | 0, _ => by
    rw [kaczmarzAlgForwardPair_zero, Matrix.one_mul, kaczmarzIterMatrix_def]
  | k + 1, hk => by
    have hk_lt : k < m := Nat.lt_of_succ_le hk
    let j : Fin m := ⟨k, hk_lt⟩
    have h1 : ((kaczmarzAlgForwardPair A) (k + 1)).1 =
        ((kaczmarzAlgForwardPair A) k).1 * (kaczmarzRowProj A) j := by
      rw [kaczmarzAlgForwardPair_succ]
      simp only [hk_lt, ↓reduceDIte]
      exact mul_kaczmarzRowProj_eq_sub A ((kaczmarzAlgForwardPair A) k).1 j
    calc ((kaczmarzAlgForwardPair A) (k + 1)).1 * ((kaczmarzSuffixProd A) (k + 1))ᵀ
        = ((kaczmarzAlgForwardPair A) k).1 *
            ((kaczmarzRowProj A) j * ((kaczmarzSuffixProd A) (j.1 + 1))ᵀ) := by
          rw [h1, Matrix.mul_assoc]
      _ = ((kaczmarzAlgForwardPair A) k).1 * ((kaczmarzSuffixProd A) j.1)ᵀ := by
          rw [← kaczmarzSuffixProd_transpose_mul A j]
      _ = (kaczmarzIterMatrix A)ᵀ :=
          kaczmarzAlgForwardPair_first_mul_suffix_transpose A k (Nat.le_of_lt hk_lt)

/-- The forward incremental cycle matrix equals the transpose `Qᵀ` of the Kaczmarz iteration
matrix. -/
theorem kaczmarzAlgForwardQ_eq_transpose (A : Matrix (Fin m) (Fin n) ℝ) :
    (kaczmarzAlgForwardQ A) = (kaczmarzIterMatrix A)ᵀ := by
  have h := kaczmarzAlgForwardPair_first_mul_suffix_transpose A m le_rfl
  rw [kaczmarzSuffixProd_self, transpose_one, Matrix.mul_one] at h
  rw [kaczmarzAlgForwardQ_def, h]

private lemma kaczmarzAlgForwardPair_fst_eq_reverseRows (A : Matrix (Fin m) (Fin n) ℝ) :
    ∀ k ≤ m, ((kaczmarzAlgForwardPair A) k).1 = (kaczmarzSuffixProd (reverseRows A)) (m - k)
  | 0, _ => by
    rw [kaczmarzAlgForwardPair_zero, Nat.sub_zero, kaczmarzSuffixProd_self]
  | k + 1, hk => by
    have hk_lt : k < m := Nat.lt_of_succ_le hk
    let i : Fin m := ⟨k, hk_lt⟩
    have hrev : i.rev.1 = m - (k + 1) := by
      rw [Fin.val_rev]
    have hrev_succ : i.rev.1 + 1 = m - k := by
      rw [hrev]
      omega
    have h1 : ((kaczmarzAlgForwardPair A) (k + 1)).1 =
        ((kaczmarzAlgForwardPair A) k).1 * (kaczmarzRowProj A) i := by
      rw [kaczmarzAlgForwardPair_succ]
      simp only [hk_lt, ↓reduceDIte]
      exact mul_kaczmarzRowProj_eq_sub A ((kaczmarzAlgForwardPair A) k).1 i
    rw [h1, kaczmarzAlgForwardPair_fst_eq_reverseRows A k (Nat.le_of_lt hk_lt), ← hrev,
      kaczmarzSuffixProd_eq_succ_mul (reverseRows A) i.rev, hrev_succ,
      reverseRows_kaczmarzRowProj, Fin.rev_rev]

/-- The forward incremental cycle matrix equals the Kaczmarz iteration matrix of `reverseRows A`. -/
theorem kaczmarzAlgForwardQ_eq_reverseRows (A : Matrix (Fin m) (Fin n) ℝ) :
    (kaczmarzAlgForwardQ A) = (kaczmarzIterMatrix (reverseRows A)) := by
  rw [kaczmarzAlgForwardQ_def, kaczmarzAlgForwardPair_fst_eq_reverseRows A m le_rfl, Nat.sub_self,
    kaczmarzIterMatrix_def]

private lemma kaczmarzAlgForwardPair_snd_eq_reverseRows (A : Matrix (Fin m) (Fin n) ℝ) :
    ∀ k ≤ m, ∀ (r : Fin n) (j : Fin m),
      ((kaczmarzAlgForwardPair A) k).2 r j =
        if j.1 < k then (kaczmarzRowMatrix (reverseRows A)) j.rev r else 0
  | 0, _, r, j => by
    simp
  | k + 1, hk, r, j => by
    have hk_lt : k < m := Nat.lt_of_succ_le hk
    let i : Fin m := ⟨k, hk_lt⟩
    rw [kaczmarzAlgForwardPair_succ]
    simp only [hk_lt, ↓reduceDIte, Matrix.of_apply]
    by_cases hji : j = i
    · subst hji
      have hij_lt' : k < k + 1 := Nat.lt_succ_self k
      have hrev_succ : i.rev.1 + 1 = m - k := by
        rw [Fin.val_rev]
        dsimp only [i]
        omega
      have hii : i = ⟨k, hk_lt⟩ := rfl
      simp only [hii, ↓reduceIte, hij_lt']
      rw [kaczmarzAlgForwardPair_fst_eq_reverseRows A k hk_lt.le, ← hrev_succ]
      have hrow : (rowVec A) ⟨k, hk_lt⟩ = (rowVec (reverseRows A)) i.rev := by
        rw [reverseRows_rowVec, Fin.rev_rev]
      rw [hrow, ← kaczmarzQStep_def, ← kaczmarzRowMatrix_apply, hii]
    · have hne_val : j.1 ≠ k := fun hv ↦ hji (Fin.ext hv)
      have hiff : j.1 < k + 1 ↔ j.1 < k := by omega
      have hji' : ¬ j = ⟨k, hk_lt⟩ := hji
      simp only [hji', ↓reduceIte,
        kaczmarzAlgForwardPair_snd_eq_reverseRows A k hk_lt.le r j, hiff]

/-- The `n × m` column matrix computed by the forward incremental Process I has columns given by
the reversed rows of `kaczmarzRowMatrix (reverseRows A)`. -/
theorem kaczmarzAlgForwardColMatrix_eq_reverseRows (A : Matrix (Fin m) (Fin n) ℝ) :
    (kaczmarzAlgForwardColMatrix A) =
      Matrix.of fun r j ↦ (kaczmarzRowMatrix (reverseRows A)) j.rev r := by
  ext r j
  rw [kaczmarzAlgForwardColMatrix_def, kaczmarzAlgForwardPair_snd_eq_reverseRows A m le_rfl r j,
    Matrix.of_apply]
  simp [j.2]

/-- Algebraic telescoping identity for the forward incremental Process I outputs:
`C_fwd M A = I - Q_fwd`. -/
theorem kaczmarzAlgForwardColMatrix_mul_scaling_mul (A : Matrix (Fin m) (Fin n) ℝ) :
    (kaczmarzAlgForwardColMatrix A) * (kaczmarzScalingMatrix A) * A =
      1 - (kaczmarzAlgForwardQ A) := by
  have hprod : (kaczmarzAlgForwardColMatrix A) * (kaczmarzScalingMatrix A) * A =
      (kaczmarzRowMatrix (reverseRows A))ᵀ *
        (kaczmarzScalingMatrix (reverseRows A)) * (reverseRows A) := by
    ext r c
    simp only [Matrix.mul_apply, kaczmarzAlgForwardColMatrix_eq_reverseRows, Matrix.of_apply,
      kaczmarzScalingMatrix_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, transpose_apply]
    refine (Equiv.sum_comp Fin.revPerm (fun j : Fin m ↦
      (kaczmarzRowMatrix (reverseRows A)) j.rev r * (‖(rowVec A) j‖ ^ 2)⁻¹ * A j c)).symm.trans ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Fin.revPerm]
  calc (kaczmarzAlgForwardColMatrix A) * (kaczmarzScalingMatrix A) * A
      = (kaczmarzRowMatrix (reverseRows A))ᵀ *
          (kaczmarzScalingMatrix (reverseRows A)) * (reverseRows A) :=
        hprod
    _ = 1 - (1 - (kaczmarzRowMatrix (reverseRows A))ᵀ *
          (kaczmarzScalingMatrix (reverseRows A)) * (reverseRows A)) :=
        (sub_sub_cancel _ _).symm
    _ = 1 - (kaczmarzAlgForwardQ A) := by
        rw [one_sub_kaczmarzRowMatrix_transpose_mul_scaling_mul, kaczmarzAlgForwardQ_eq_reverseRows]

/-- Action of `C_fwd * M` on `b` equals the Kaczmarz–Tanabe right-hand side for
`(reverseRows A, reverseVec b)`. -/
theorem kaczmarzAlgForwardColMatrix_mul_scaling_toEuclideanLin (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    ((kaczmarzAlgForwardColMatrix A) * (kaczmarzScalingMatrix A)).toEuclideanLin b =
      ((kaczmarzRowMatrix (reverseRows A))ᵀ *
        (kaczmarzScalingMatrix (reverseRows A))).toEuclideanLin (reverseVec b) := by
  ext r
  simp only [toLpLin_apply, mulVec, dotProduct, Matrix.mul_apply,
    kaczmarzAlgForwardColMatrix_eq_reverseRows, Matrix.of_apply, kaczmarzScalingMatrix_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, transpose_apply,
    ofLp_reverseVec]
  refine (Equiv.sum_comp Fin.revPerm (fun j : Fin m ↦
    (kaczmarzRowMatrix (reverseRows A)) j.rev r * (‖(rowVec A) j‖ ^ 2)⁻¹ * b.ofLp j)).symm.trans ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Fin.revPerm]

/-- The forward incremental algorithm generates the Kaczmarz–Tanabe sequence of the row-reversed
system `(reverseRows A, reverseVec b)`. -/
theorem kaczmarzAlgForwardIter_eq_reverseRows (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (kaczmarzAlgForwardIter A) b y₀ k =
      (kaczmarzTanabeIter (reverseRows A)) (reverseVec b) y₀ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [kaczmarzAlgForwardIter_succ, ih, kaczmarzAlgForwardQ_eq_reverseRows,
      kaczmarzAlgForwardColMatrix_mul_scaling_toEuclideanLin, ← kaczmarzTanabeStep_eq_iterMatrix,
      kaczmarzTanabeIter_succ]

/-- Counterexample on a `2 × 2` matrix with nonzero rows showing that the forward incremental
Process I does not in general equal `kaczmarzIterMatrix A` or `(kaczmarzRowMatrix A)ᵀ`. -/
theorem exists_kaczmarzAlgForward_ne_iterMatrix :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, (HasNonzeroRows A) ∧
      (kaczmarzAlgForwardQ A) ≠ (kaczmarzIterMatrix A) ∧
      (kaczmarzAlgForwardColMatrix A) ≠ (kaczmarzRowMatrix A)ᵀ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![1, 1]]
  have hnorm0 : ‖(rowVec A) 0‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp [A]
  have hnorm1 : ‖(rowVec A) 1‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp [A]
    norm_num
  have hP0 : (kaczmarzRowProj A) 0 = Matrix.of ![![0, 0], ![0, 1]] := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [kaczmarzRowProj_def, hnorm0, vecMulVec_apply, A]
  have hP1 : (kaczmarzRowProj A) 1 = Matrix.of ![![1 / 2, -1 / 2], ![-1 / 2, 1 / 2]] := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [kaczmarzRowProj_def, hnorm1, vecMulVec_apply, A] <;> norm_num
  refine ⟨A, ?_, ?_, ?_⟩
  · rw [hasNonzeroRows_iff]
    intro i hi
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hi
    fin_cases i <;> simp [A] at h0
  · have hQ : (kaczmarzIterMatrix A) = Matrix.of ![![0, -1 / 2], ![0, 1 / 2]] := by
      rw [kaczmarzIterMatrix_def]
      change (kaczmarzSuffixProd A) (0 : Fin 2).1 = _
      rw [kaczmarzSuffixProd_eq_succ_mul A 0]
      change (kaczmarzSuffixProd A) (1 : Fin 2).1 * (kaczmarzRowProj A) 0 = _
      rw [kaczmarzSuffixProd_eq_succ_mul A 1, kaczmarzSuffixProd_of_ge A (by norm_num),
        Matrix.one_mul, hP1, hP0]
      ext r c
      fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    intro heq
    rw [kaczmarzAlgForwardQ_eq_transpose, hQ] at heq
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) heq
    simp at h01
    norm_num at h01
  · have hQ0 : (kaczmarzQStep A) 0 = Matrix.of ![![1 / 2, -1 / 2], ![-1 / 2, 1 / 2]] := by
      rw [kaczmarzQStep_def]
      change (kaczmarzSuffixProd A) (1 : Fin 2).1 = _
      rw [kaczmarzSuffixProd_eq_succ_mul A 1, kaczmarzSuffixProd_of_ge A (by norm_num),
        Matrix.one_mul, hP1]
    intro heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
    have hfwd00 : (kaczmarzAlgForwardColMatrix A) 0 0 = 1 := by
      rw [kaczmarzAlgForwardColMatrix_def]
      simp only [kaczmarzAlgForwardPair_succ, Nat.reduceLT, ↓reduceDIte,
        kaczmarzAlgForwardPair_zero, Matrix.of_apply]
      simp [A]
    have htrans00 : (kaczmarzRowMatrix A)ᵀ 0 0 = 1 / 2 := by
      simp [transpose_apply, kaczmarzRowMatrix_apply, hQ0, toLpLin_apply, dotProduct, A]
    rw [hfwd00, htrans00] at h00
    norm_num at h00

/-! ### Repaired backward incremental algorithm -/

/-- One backward incremental state after `k` steps (`0 ≤ k ≤ m`): starts at `(1, 0)` and at step
`j < m` processes row `i = ⟨m - 1 - j, _⟩` in reverse order, setting column `i` of the second matrix
to `Q * a_i` and updating `Q' = Q - (‖a_i‖₂²)⁻¹ • (Q * a_i a_iᵀ)`. -/
noncomputable def kaczmarzAlgBackwardPair (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ :=
  Nat.rec ((1 : Matrix (Fin n) (Fin n) ℝ), (0 : Matrix (Fin n) (Fin m) ℝ))
    (fun j prev ↦
      if hj : j < m then
        (prev.1 - (‖(rowVec A) ⟨m - 1 - j, by omega⟩‖ ^ 2)⁻¹ •
            (prev.1 * Matrix.vecMulVec (A ⟨m - 1 - j, by omega⟩) (A ⟨m - 1 - j, by omega⟩)),
          Matrix.of fun r c ↦
            if c = ⟨m - 1 - j, by omega⟩ then
              (prev.1.toEuclideanLin ((rowVec A) ⟨m - 1 - j, by omega⟩)).ofLp r
            else prev.2 r c)
      else prev) k

/-- Definitional unfolding of `kaczmarzAlgBackwardPair`. -/
theorem kaczmarzAlgBackwardPair_def (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    (kaczmarzAlgBackwardPair A) k =
      Nat.rec ((1 : Matrix (Fin n) (Fin n) ℝ), (0 : Matrix (Fin n) (Fin m) ℝ))
        (fun j prev ↦
          if hj : j < m then
            (prev.1 - (‖(rowVec A) ⟨m - 1 - j, by omega⟩‖ ^ 2)⁻¹ •
                (prev.1 * Matrix.vecMulVec (A ⟨m - 1 - j, by omega⟩) (A ⟨m - 1 - j, by omega⟩)),
              Matrix.of fun r c ↦
                if c = ⟨m - 1 - j, by omega⟩ then
                  (prev.1.toEuclideanLin ((rowVec A) ⟨m - 1 - j, by omega⟩)).ofLp r
                else prev.2 r c)
          else prev) k := by rfl

@[simp, grind =]
theorem kaczmarzAlgBackwardPair_zero (A : Matrix (Fin m) (Fin n) ℝ) :
    (kaczmarzAlgBackwardPair A) 0 = (1, 0) := by rfl

/-- One-step transition identity for the repaired backward incremental Process I pair. -/
theorem kaczmarzAlgBackwardPair_succ (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    (kaczmarzAlgBackwardPair A) (k + 1) =
      if hk : k < m then
        (((kaczmarzAlgBackwardPair A) k).1 -
            (‖(rowVec A) ⟨m - 1 - k, by omega⟩‖ ^ 2)⁻¹ •
              (((kaczmarzAlgBackwardPair A) k).1 *
                Matrix.vecMulVec (A ⟨m - 1 - k, by omega⟩) (A ⟨m - 1 - k, by omega⟩)),
          Matrix.of fun r c ↦
            if c = ⟨m - 1 - k, by omega⟩ then
              (((kaczmarzAlgBackwardPair A) k).1.toEuclideanLin
                ((rowVec A) ⟨m - 1 - k, by omega⟩)).ofLp r
            else ((kaczmarzAlgBackwardPair A) k).2 r c)
      else (kaczmarzAlgBackwardPair A) k := by rfl

/-- The cycle matrix `Q` output by the repaired backward incremental Process I after `m` steps. -/
noncomputable def kaczmarzAlgBackwardQ (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ((kaczmarzAlgBackwardPair A) m).1

/-- Definitional unfolding of `kaczmarzAlgBackwardQ`. -/
theorem kaczmarzAlgBackwardQ_def (A : Matrix (Fin m) (Fin n) ℝ) :
    (kaczmarzAlgBackwardQ A) = ((kaczmarzAlgBackwardPair A) m).1 := by rfl

/-- The `n × m` column matrix output by the repaired backward incremental Process I after `m`
steps. -/
noncomputable def kaczmarzAlgBackwardColMatrix (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  ((kaczmarzAlgBackwardPair A) m).2

/-- Definitional unfolding of `kaczmarzAlgBackwardColMatrix`. -/
theorem kaczmarzAlgBackwardColMatrix_def (A : Matrix (Fin m) (Fin n) ℝ) :
    (kaczmarzAlgBackwardColMatrix A) = ((kaczmarzAlgBackwardPair A) m).2 := by rfl

/-- Iteration sequence produced by Process II using the outputs of the repaired backward Process I:
`y₀ ↦ y₀`, `y_{k+1} = Q_bwd y_k + C_bwd M b`. -/
noncomputable def kaczmarzAlgBackwardIter (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  Nat.rec y₀
    (fun _ y ↦ (kaczmarzAlgBackwardQ A).toEuclideanLin y +
      ((kaczmarzAlgBackwardColMatrix A) * (kaczmarzScalingMatrix A)).toEuclideanLin b) k

/-- Definitional unfolding of `kaczmarzAlgBackwardIter`. -/
theorem kaczmarzAlgBackwardIter_def (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (kaczmarzAlgBackwardIter A) b y₀ k =
      Nat.rec y₀
        (fun _ y ↦ (kaczmarzAlgBackwardQ A).toEuclideanLin y +
          ((kaczmarzAlgBackwardColMatrix A) * (kaczmarzScalingMatrix A)).toEuclideanLin b) k := by
  rfl

@[simp, grind =]
theorem kaczmarzAlgBackwardIter_zero (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) :
    (kaczmarzAlgBackwardIter A) b y₀ 0 = y₀ := by rfl

@[simp, grind =]
theorem kaczmarzAlgBackwardIter_succ (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (kaczmarzAlgBackwardIter A) b y₀ (k + 1) =
      (kaczmarzAlgBackwardQ A).toEuclideanLin ((kaczmarzAlgBackwardIter A) b y₀ k) +
        ((kaczmarzAlgBackwardColMatrix A) * (kaczmarzScalingMatrix A)).toEuclideanLin b := by rfl

private lemma kaczmarzAlgBackwardPair_fst_eq_suffixProd (A : Matrix (Fin m) (Fin n) ℝ) :
    ∀ k ≤ m, ((kaczmarzAlgBackwardPair A) k).1 = (kaczmarzSuffixProd A) (m - k)
  | 0, _ => by
    rw [kaczmarzAlgBackwardPair_zero, Nat.sub_zero, kaczmarzSuffixProd_self]
  | k + 1, hk => by
    have hk_lt : k < m := Nat.lt_of_succ_le hk
    let i : Fin m := ⟨m - 1 - k, by omega⟩
    have hi_val : i.1 = m - (k + 1) := by dsimp [i]; omega
    have hi_succ : i.1 + 1 = m - k := by dsimp [i]; omega
    have h1 : ((kaczmarzAlgBackwardPair A) (k + 1)).1 =
        ((kaczmarzAlgBackwardPair A) k).1 * (kaczmarzRowProj A) i := by
      rw [kaczmarzAlgBackwardPair_succ]
      simp only [hk_lt, ↓reduceDIte]
      exact mul_kaczmarzRowProj_eq_sub A ((kaczmarzAlgBackwardPair A) k).1 i
    rw [h1, kaczmarzAlgBackwardPair_fst_eq_suffixProd A k hk_lt.le, ← hi_val,
      kaczmarzSuffixProd_eq_succ_mul A i, hi_succ]

/-- The repaired backward incremental Process I computes `kaczmarzIterMatrix A` exactly. -/
theorem kaczmarzAlgBackwardQ_eq_iterMatrix (A : Matrix (Fin m) (Fin n) ℝ) :
    (kaczmarzAlgBackwardQ A) = (kaczmarzIterMatrix A) := by
  rw [kaczmarzAlgBackwardQ_def, kaczmarzAlgBackwardPair_fst_eq_suffixProd A m le_rfl, Nat.sub_self,
    kaczmarzIterMatrix_def]

private lemma kaczmarzAlgBackwardPair_snd_eq_rowMatrix (A : Matrix (Fin m) (Fin n) ℝ) :
    ∀ k ≤ m, ∀ (r : Fin n) (j : Fin m),
      ((kaczmarzAlgBackwardPair A) k).2 r j =
        if m - k ≤ j.1 then (kaczmarzRowMatrix A) j r else 0
  | 0, _, r, j => by
    have hnot : ¬ m ≤ j.1 := Nat.not_le_of_lt j.2
    simp [hnot]
  | k + 1, hk, r, j => by
    have hk_lt : k < m := Nat.lt_of_succ_le hk
    let i : Fin m := ⟨m - 1 - k, by omega⟩
    have hi_succ : i.1 + 1 = m - k := by dsimp [i]; omega
    rw [kaczmarzAlgBackwardPair_succ]
    simp only [hk_lt, ↓reduceDIte, Matrix.of_apply]
    by_cases hji : j = i
    · subst hji
      have hle' : m - (k + 1) ≤ m - 1 - k := by omega
      have hii : i = ⟨m - 1 - k, by omega⟩ := rfl
      simp only [hii, ↓reduceIte, hle']
      rw [kaczmarzAlgBackwardPair_fst_eq_suffixProd A k hk_lt.le, ← hi_succ, ← kaczmarzQStep_def,
        ← kaczmarzRowMatrix_apply, hii]
    · have hne_val : j.1 ≠ m - 1 - k := fun hv ↦ hji (Fin.ext hv)
      have hiff : m - (k + 1) ≤ j.1 ↔ m - k ≤ j.1 := by omega
      have hji' : ¬ j = ⟨m - 1 - k, by omega⟩ := hji
      simp only [hji', ↓reduceIte,
        kaczmarzAlgBackwardPair_snd_eq_rowMatrix A k hk_lt.le r j, hiff]

/-- The repaired backward incremental Process I computes `(kaczmarzRowMatrix A)ᵀ` exactly. -/
theorem kaczmarzAlgBackwardColMatrix_eq_rowMatrix_transpose (A : Matrix (Fin m) (Fin n) ℝ) :
    (kaczmarzAlgBackwardColMatrix A) = (kaczmarzRowMatrix A)ᵀ := by
  ext r j
  rw [kaczmarzAlgBackwardColMatrix_def,
    kaczmarzAlgBackwardPair_snd_eq_rowMatrix A m le_rfl r j, Nat.sub_self, transpose_apply]
  simp

/-- Process II fed with the outputs of the repaired backward Process I reproduces
`kaczmarzTanabeIter A` identically. -/
theorem kaczmarzAlgBackwardIter_eq_kaczmarzTanabeIter (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (kaczmarzAlgBackwardIter A) b y₀ k = (kaczmarzTanabeIter A) b y₀ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [kaczmarzAlgBackwardIter_succ, ih, kaczmarzAlgBackwardQ_eq_iterMatrix,
      kaczmarzAlgBackwardColMatrix_eq_rowMatrix_transpose, ← kaczmarzTanabeStep_eq_iterMatrix,
      kaczmarzTanabeIter_succ]

/-! ### Overdetermined 6×4 test system -/

/-- The `6 × 4` real coefficient matrix of the overdetermined linear test system. -/
def tanabeModel1A : Matrix (Fin 6) (Fin 4) ℝ :=
  Matrix.of ![![1, 3, 2, -1], ![1, 2, -1, -2], ![1, -1, 2, 3],
    ![2, 1, 1, 1], ![5, 5, 4, 1], ![4, -1, 5, 7]]

/-- Definitional unfolding of `tanabeModel1A`. -/
theorem tanabeModel1A_def :
    tanabeModel1A =
      Matrix.of ![![1, 3, 2, -1], ![1, 2, -1, -2], ![1, -1, 2, 3],
        ![2, 1, 1, 1], ![5, 5, 4, 1], ![4, -1, 5, 7]] := by rfl

@[simp, grind =]
theorem tanabeModel1A_apply (i : Fin 6) (j : Fin 4) :
    tanabeModel1A i j = (![![1, 3, 2, -1], ![1, 2, -1, -2], ![1, -1, 2, 3],
      ![2, 1, 1, 1], ![5, 5, 4, 1], ![4, -1, 5, 7]] : Fin 6 → Fin 4 → ℝ) i j := by rfl

/-- The right-hand-side vector `b = (5, 0, 5, 5, 15, 15)ᵀ` of the `6 × 4` test system. -/
noncomputable def tanabeModel1b : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![5, 0, 5, 5, 15, 15]

/-- Definitional unfolding of `tanabeModel1b`. -/
theorem tanabeModel1b_def :
    tanabeModel1b = WithLp.toLp 2 ![5, 0, 5, 5, 15, 15] := by rfl

@[simp, grind =]
theorem ofLp_tanabeModel1b :
    tanabeModel1b.ofLp = ![5, 0, 5, 5, 15, 15] := by rfl

/-- The known exact solution `(1, 1, 1, 1)ᵀ` of the `6 × 4` test system. -/
noncomputable def tanabeModel1Sol : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![1, 1, 1, 1]

/-- Definitional unfolding of `tanabeModel1Sol`. -/
theorem tanabeModel1Sol_def :
    tanabeModel1Sol = WithLp.toLp 2 ![1, 1, 1, 1] := by rfl

@[simp, grind =]
theorem ofLp_tanabeModel1Sol :
    tanabeModel1Sol.ofLp = ![1, 1, 1, 1] := by rfl

/-- The minimum-norm solution `(15/13, 10/13, 15/13, 10/13)ᵀ` of the `6 × 4` test system. -/
noncomputable def tanabeModel1MinNormSol : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![15 / 13, 10 / 13, 15 / 13, 10 / 13]

/-- Definitional unfolding of `tanabeModel1MinNormSol`. -/
theorem tanabeModel1MinNormSol_def :
    tanabeModel1MinNormSol = WithLp.toLp 2 ![15 / 13, 10 / 13, 15 / 13, 10 / 13] := by rfl

@[simp, grind =]
theorem ofLp_tanabeModel1MinNormSol :
    tanabeModel1MinNormSol.ofLp = ![15 / 13, 10 / 13, 15 / 13, 10 / 13] := by rfl

/-- Every row of `tanabeModel1A` is nonzero. -/
theorem tanabeModel1A_hasNonzeroRows : (HasNonzeroRows tanabeModel1A) := by
  rw [hasNonzeroRows_iff]
  intro i hi
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) hi
  fin_cases i <;> simp at h0

/-- The vector `tanabeModel1Sol` solves `tanabeModel1A * x = tanabeModel1b`, so the system is
consistent. -/
theorem tanabeModel1_consistent :
    tanabeModel1A.toEuclideanLin tanabeModel1Sol = tanabeModel1b := by
  ext i
  fin_cases i <;>
    simp [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_four] <;>
    norm_num

/-- The right-hand side `tanabeModel1b` lies in `LinearMap.range tanabeModel1A.toEuclideanLin`. -/
theorem tanabeModel1b_mem_range :
    tanabeModel1b ∈ LinearMap.range tanabeModel1A.toEuclideanLin :=
  ⟨tanabeModel1Sol, tanabeModel1_consistent⟩

/-- The null space of `tanabeModel1A.toEuclideanLin` is the 1-dimensional line spanned by
`(-2, 3, -2, 3)ᵀ`. -/
theorem tanabeModel1A_ker_eq_span :
    LinearMap.ker tanabeModel1A.toEuclideanLin =
      Submodule.span ℝ ({WithLp.toLp 2 ![-2, 3, -2, 3]} : Set (EuclideanSpace ℝ (Fin 4))) := by
  let v₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![-2, 3, -2, 3]
  have hv₀_ker : tanabeModel1A.toEuclideanLin v₀ = 0 := by
    ext i
    fin_cases i <;>
      simp [v₀, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_four] <;>
      norm_num
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hx
    have hx0 := congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v.ofLp 0) hx
    have hx1 := congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v.ofLp 1) hx
    have hx2 := congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v.ofLp 2) hx
    simp [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_four] at hx0 hx1 hx2
    refine ⟨x.ofLp 3 / 3, ?_⟩
    ext j
    fin_cases j <;> simp <;> linarith
  · rintro ⟨c, rfl⟩
    rw [map_smul, hv₀_ker, smul_zero]

/-- The matrix `tanabeModel1A` has rank `3`. -/
theorem tanabeModel1A_rank_eq_three : tanabeModel1A.rank = 3 := by
  let v₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![-2, 3, -2, 3]
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v.ofLp 0) h0
    simp [v₀] at h
  have hker_dim : Module.finrank ℝ (LinearMap.ker tanabeModel1A.toEuclideanLin) = 1 := by
    rw [tanabeModel1A_ker_eq_span, finrank_span_singleton hv₀_ne]
  have hdim := LinearMap.finrank_range_add_finrank_ker tanabeModel1A.toEuclideanLin
  rw [← rank_eq_finrank_range_toEuclideanLin, finrank_euclideanSpace_fin, hker_dim] at hdim
  omega

/-- Because `tanabeModel1A.rank = 3 < 4`, the cycle matrix `kaczmarzIterMatrix tanabeModel1A` has
Euclidean operator norm `1`. -/
theorem tanabeModel1A_l2_opNorm_iterMatrix_eq_one :
    ‖(kaczmarzIterMatrix tanabeModel1A)‖ = 1 :=
  l2_opNorm_kaczmarzIterMatrix_eq_one_of_rank_lt
    (by rw [tanabeModel1A_rank_eq_three]; norm_num)

/-- The Moore–Penrose pseudoinverse solution of the `6 × 4` test system equals
`tanabeModel1MinNormSol`. -/
theorem tanabeModel1_pinv_toEuclideanLin :
    tanabeModel1A.pinv.toEuclideanLin tanabeModel1b = tanabeModel1MinNormSol := by
  have hx_sol : tanabeModel1A.toEuclideanLin tanabeModel1MinNormSol = tanabeModel1b := by
    ext i
    fin_cases i <;>
      simp [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_four] <;>
      norm_num
  have hx_orth : tanabeModel1MinNormSol ∈ (LinearMap.ker tanabeModel1A.toEuclideanLin)ᗮ := by
    rw [tanabeModel1A_ker_eq_span, Submodule.mem_orthogonal]
    rintro z hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [inner_smul_left]
    have hinner : ⟪WithLp.toLp 2 ![-2, 3, -2, 3], tanabeModel1MinNormSol⟫_ℝ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_four]
      simp
      norm_num
    rw [hinner, mul_zero]
  calc tanabeModel1A.pinv.toEuclideanLin tanabeModel1b
      = tanabeModel1A.pinv.toEuclideanLin (tanabeModel1A.toEuclideanLin tanabeModel1MinNormSol) :=
        by rw [hx_sol]
    _ = (tanabeModel1A.pinv * tanabeModel1A).toEuclideanLin tanabeModel1MinNormSol := by
        rw [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]
    _ = (LinearMap.ker tanabeModel1A.toEuclideanLin)ᗮ.starProjection tanabeModel1MinNormSol :=
        pinv_mul_toEuclideanLin_eq_starProjection tanabeModel1A tanabeModel1MinNormSol
    _ = tanabeModel1MinNormSol := Submodule.starProjection_eq_self_iff.mpr hx_orth

/-- Global convergence of the Kaczmarz–Tanabe iteration on the `6 × 4` test system to
`P_{N(A)} y₀ + tanabeModel1MinNormSol`. -/
theorem tanabeModel1_tendsto (y₀ : EuclideanSpace ℝ (Fin 4)) :
    Filter.Tendsto ((kaczmarzTanabeIter tanabeModel1A) tanabeModel1b y₀) Filter.atTop
      (nhds ((LinearMap.ker tanabeModel1A.toEuclideanLin).starProjection y₀ +
        tanabeModel1MinNormSol)) := by
  simpa only [tanabeModel1_pinv_toEuclideanLin] using
    tendsto_kaczmarzTanabeIter tanabeModel1b_mem_range y₀

/-- Perturbed right-hand side `b^δ_i = b_i + 15 δ` (where `15 = max_i |b_i|`) across all 6 rows of
the `6 × 4` test system. -/
noncomputable def tanabeModel1Perturbed (δ : ℝ) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 fun i ↦ tanabeModel1b.ofLp i + δ * 15

/-- Definitional unfolding of `tanabeModel1Perturbed`. -/
theorem tanabeModel1Perturbed_def (δ : ℝ) :
    tanabeModel1Perturbed δ = WithLp.toLp 2 fun i ↦ tanabeModel1b.ofLp i + δ * 15 := by rfl

@[simp, grind =]
theorem ofLp_tanabeModel1Perturbed (δ : ℝ) :
    (tanabeModel1Perturbed δ).ofLp = fun i ↦ tanabeModel1b.ofLp i + δ * 15 := by rfl

/-- Squared Euclidean norm `‖tanabeModel1b‖² = 525`. -/
theorem tanabeModel1b_norm_sq : ‖tanabeModel1b‖ ^ 2 = 525 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_six]
  simp
  norm_num

/-- Squared Euclidean perturbation norm `‖b^δ - b‖² = 6 (15 δ)²` when all 6 coordinates are
perturbed. -/
theorem tanabeModel1Perturbed_diff_norm_sq (δ : ℝ) :
    ‖tanabeModel1Perturbed δ - tanabeModel1b‖ ^ 2 = 6 * (15 * δ) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_six]
  simp only [RCLike.inner_apply, conj_trivial, WithLp.ofLp_sub, Pi.sub_apply,
    ofLp_tanabeModel1Perturbed, add_sub_cancel_left]
  ring

/-- For nonzero `δ`, the 6-row perturbation squared norm `6 (15 δ)²` strictly exceeds the 5-row sum
`5 (15 δ)²`. -/
theorem tanabeModel1Perturbed_diff_norm_sq_gt_five_sum {δ : ℝ} (hδ : δ ≠ 0) :
    5 * (15 * δ) ^ 2 < ‖tanabeModel1Perturbed δ - tanabeModel1b‖ ^ 2 := by
  rw [tanabeModel1Perturbed_diff_norm_sq]
  have hpos : 0 < (15 * δ) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero (by norm_num) hδ)
  linarith

/-- At `δ = 1 / 10`, the 6-row perturbation Euclidean norm is `√(27 / 2) = √13.5` (rather than the
5-row value `√(45 / 4) = √11.25`). -/
theorem tanabeModel1Perturbed_diff_norm_pointOne :
    ‖tanabeModel1Perturbed (1 / 10) - tanabeModel1b‖ = Real.sqrt (27 / 2) ∧
      5 * (15 * (1 / 10 : ℝ)) ^ 2 = 45 / 4 := by
  refine ⟨?_, by norm_num⟩
  have hsq : ‖tanabeModel1Perturbed (1 / 10) - tanabeModel1b‖ ^ 2 = 27 / 2 := by
    rw [tanabeModel1Perturbed_diff_norm_sq]
    norm_num
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-! ### Convection–diffusion PDE operator identity and exact solution regularity -/

/-- Second-order convection–diffusion partial differential operator
`-(e^{-xy} u_x)_x - (e^{xy} u_y)_y + β (x + y) u_y + [β (x + y) u]_y + (1 + x + y)⁻¹ u`. -/
noncomputable def tanabeModel2Operator (β : ℝ) (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  -(deriv (fun s ↦ Real.exp (-s * y) * deriv (fun t ↦ u t y) s) x) -
    deriv (fun t ↦ Real.exp (x * t) * deriv (fun s ↦ u x s) t) y +
    β * (x + y) * deriv (fun s ↦ u x s) y +
    deriv (fun t ↦ β * (x + t) * u x t) y +
    (1 + x + y)⁻¹ * u x y

/-- Definitional unfolding of `tanabeModel2Operator`. -/
theorem tanabeModel2Operator_def (β : ℝ) (u : ℝ → ℝ → ℝ) (x y : ℝ) :
    tanabeModel2Operator β u x y =
      -(deriv (fun s ↦ Real.exp (-s * y) * deriv (fun t ↦ u t y) s) x) -
        deriv (fun t ↦ Real.exp (x * t) * deriv (fun s ↦ u x s) t) y +
        β * (x + y) * deriv (fun s ↦ u x s) y +
        deriv (fun t ↦ β * (x + t) * u x t) y +
        (1 + x + y)⁻¹ * u x y := by rfl

/-- Expanded analytic right-hand side
`e^{-xy} (y u_x - u_{xx}) - e^{xy} (u_{yy} + x u_y) + 2 β (x + y) u_y + (β + (1 + x + y)⁻¹) u`. -/
noncomputable def tanabeModel2RHS (β : ℝ) (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  Real.exp (-x * y) *
      (y * deriv (fun t ↦ u t y) x - deriv (fun s ↦ deriv (fun t ↦ u t y) s) x) -
    Real.exp (x * y) *
      (deriv (fun t ↦ deriv (fun s ↦ u x s) t) y + x * deriv (fun s ↦ u x s) y) +
    2 * β * (x + y) * deriv (fun s ↦ u x s) y +
    (β + (1 + x + y)⁻¹) * u x y

/-- Definitional unfolding of `tanabeModel2RHS`. -/
theorem tanabeModel2RHS_def (β : ℝ) (u : ℝ → ℝ → ℝ) (x y : ℝ) :
    tanabeModel2RHS β u x y =
      Real.exp (-x * y) *
          (y * deriv (fun t ↦ u t y) x - deriv (fun s ↦ deriv (fun t ↦ u t y) s) x) -
        Real.exp (x * y) *
          (deriv (fun t ↦ deriv (fun s ↦ u x s) t) y + x * deriv (fun s ↦ u x s) y) +
        2 * β * (x + y) * deriv (fun s ↦ u x s) y +
        (β + (1 + x + y)⁻¹) * u x y := by rfl

/-- For any function `u` possessing first and second partial derivatives at `(x, y)` in each
coordinate, `tanabeModel2Operator β u x y = tanabeModel2RHS β u x y`. -/
theorem tanabeModel2Operator_eq_rhs (β : ℝ) {u : ℝ → ℝ → ℝ} {x y : ℝ} {ux uxx uy uyy : ℝ}
    (hux : HasDerivAt (fun t ↦ u t y) ux x)
    (huxx : HasDerivAt (fun t ↦ deriv (fun s ↦ u s y) t) uxx x)
    (huy : HasDerivAt (fun t ↦ u x t) uy y)
    (huyy : HasDerivAt (fun t ↦ deriv (fun s ↦ u x s) t) uyy y) :
    tanabeModel2Operator β u x y = tanabeModel2RHS β u x y := by
  have hexp_x : HasDerivAt (fun s ↦ Real.exp (-s * y)) (Real.exp (-x * y) * (-y)) x := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -s * y) (-y) x := by
      simpa using ((hasDerivAt_id x).neg).mul_const y
    exact hlin.exp
  have hexp_y : HasDerivAt (fun t ↦ Real.exp (x * t)) (Real.exp (x * y) * x) y := by
    have hlin : HasDerivAt (fun t : ℝ ↦ x * t) x y := by
      simpa using (hasDerivAt_id y).const_mul x
    exact hlin.exp
  have hlin_y : HasDerivAt (fun t : ℝ ↦ β * (x + t)) β y := by
    have hadd : HasDerivAt (fun t : ℝ ↦ x + t) 1 y := by
      simpa using (hasDerivAt_id y).const_add x
    simpa using hadd.const_mul β
  have d1 : deriv (fun s ↦ Real.exp (-s * y) * deriv (fun t ↦ u t y) s) x =
      (Real.exp (-x * y) * (-y)) * ux + Real.exp (-x * y) * uxx := by
    simpa [hux.deriv] using (hexp_x.fun_mul huxx).deriv
  have d2 : deriv (fun t ↦ Real.exp (x * t) * deriv (fun s ↦ u x s) t) y =
      (Real.exp (x * y) * x) * uy + Real.exp (x * y) * uyy := by
    simpa [huy.deriv] using (hexp_y.fun_mul huyy).deriv
  have d3 : deriv (fun t ↦ β * (x + t) * u x t) y = β * u x y + β * (x + y) * uy :=
    (hlin_y.fun_mul huy).deriv
  rw [tanabeModel2Operator_def, tanabeModel2RHS_def, d1, d2, d3, hux.deriv, huxx.deriv, huy.deriv,
    huyy.deriv]
  ring

/-- Manufactured exact solution `u(x, y) = x e^{xy} sin(π x) sin(π y)` for the
convection–diffusion boundary-value problem on `[0, 1] × [0, 1]`. -/
noncomputable def tanabeModel2ExactSol (x y : ℝ) : ℝ :=
  x * Real.exp (x * y) * Real.sin (Real.pi * x) * Real.sin (Real.pi * y)

/-- Definitional unfolding of `tanabeModel2ExactSol`. -/
theorem tanabeModel2ExactSol_def (x y : ℝ) :
    tanabeModel2ExactSol x y =
      x * Real.exp (x * y) * Real.sin (Real.pi * x) * Real.sin (Real.pi * y) := by rfl

/-- Boundary vanishing on the left edge `x = 0`. -/
@[simp, grind =]
theorem tanabeModel2ExactSol_zero_left (y : ℝ) : tanabeModel2ExactSol 0 y = 0 := by
  simp [tanabeModel2ExactSol_def]

/-- Boundary vanishing on the right edge `x = 1`. -/
@[simp, grind =]
theorem tanabeModel2ExactSol_zero_right (y : ℝ) : tanabeModel2ExactSol 1 y = 0 := by
  simp [tanabeModel2ExactSol_def]

/-- Boundary vanishing on the bottom edge `y = 0`. -/
@[simp, grind =]
theorem tanabeModel2ExactSol_zero_bottom (x : ℝ) : tanabeModel2ExactSol x 0 = 0 := by
  simp [tanabeModel2ExactSol_def]

/-- Boundary vanishing on the top edge `y = 1`. -/
@[simp, grind =]
theorem tanabeModel2ExactSol_zero_top (x : ℝ) : tanabeModel2ExactSol x 1 = 0 := by
  simp [tanabeModel2ExactSol_def]

/-- The exact solution `tanabeModel2ExactSol` is `C^2` (in fact smooth) in its first variable
`x`. -/
theorem contDiff_tanabeModel2ExactSol_fst (y : ℝ) :
    ContDiff ℝ 2 (fun x ↦ tanabeModel2ExactSol x y) := by
  simp only [tanabeModel2ExactSol_def]
  exact (((contDiff_id.mul ((contDiff_id.mul contDiff_const).exp)).mul
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).mul contDiff_const)

/-- The exact solution `tanabeModel2ExactSol` is `C^2` (in fact smooth) in its second variable
`y`. -/
theorem contDiff_tanabeModel2ExactSol_snd (x : ℝ) :
    ContDiff ℝ 2 (fun y ↦ tanabeModel2ExactSol x y) := by
  simp only [tanabeModel2ExactSol_def]
  exact (((contDiff_const.mul ((contDiff_const.mul contDiff_id).exp)).mul contDiff_const).mul
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))

/-- The operator identity `tanabeModel2Operator β tanabeModel2ExactSol x y =
tanabeModel2RHS β tanabeModel2ExactSol x y` holds identically for all `β, x, y : ℝ` (and in
particular for `β = 10000` on `[0, 1] × [0, 1]`). -/
theorem tanabeModel2Operator_exactSol_eq_rhs (β x y : ℝ) :
    tanabeModel2Operator β tanabeModel2ExactSol x y =
      tanabeModel2RHS β tanabeModel2ExactSol x y := by
  have hx : ContDiff ℝ 2 (fun t ↦ tanabeModel2ExactSol t y) :=
    contDiff_tanabeModel2ExactSol_fst y
  have hy : ContDiff ℝ 2 (fun t ↦ tanabeModel2ExactSol x t) :=
    contDiff_tanabeModel2ExactSol_snd x
  exact tanabeModel2Operator_eq_rhs β
    ((hx.differentiable (by norm_num) x).hasDerivAt)
    ((hx.differentiable_deriv_two x).hasDerivAt)
    ((hy.differentiable (by norm_num) y).hasDerivAt)
    ((hy.differentiable_deriv_two y).hasDerivAt)

/-! ### Sharpness witness for residual monotonicity -/

/-- Counterexample showing that `‖kaczmarzResidMatrix A‖ ≤ 1` does not follow automatically from
`HasNonzeroRows A`: for `A = [1; 1]`, `b = [1, -1]ᵀ`, and `y₀ = 0`, one has `‖L‖ > 1` and
`‖r₁‖₂² > ‖r₀‖₂²`. -/
theorem exists_kaczmarzResidMatrix_norm_gt_one :
    ∃ (A : Matrix (Fin 2) (Fin 1) ℝ) (b : EuclideanSpace ℝ (Fin 2))
      (y₀ : EuclideanSpace ℝ (Fin 1)),
      (HasNonzeroRows A) ∧ 1 < ‖(kaczmarzResidMatrix A)‖ ∧
        ‖(kaczmarzTanabeResidual A) b y₀ 1‖ ^ 2 >
          ‖(kaczmarzTanabeResidual A) b y₀ 0‖ ^ 2 := by
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![1]]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let y₀ : EuclideanSpace ℝ (Fin 1) := 0
  refine ⟨A, b, y₀, ?_, ?_⟩
  · rw [hasNonzeroRows_iff]
    intro i hi
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hi
    fin_cases i <;> simp [A] at h0
  · have hnorm : ∀ i : Fin 2, ‖(rowVec A) i‖ ^ 2 = 1 := by
      intro i
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      fin_cases i <;> simp [A]
    have hP1 : (kaczmarzRowProj A) 1 = 0 := by
      ext r c; fin_cases r; fin_cases c
      simp [kaczmarzRowProj_def, hnorm 1, vecMulVec_apply, A]
    have hQ0 : (kaczmarzQStep A) 0 = 0 := by
      rw [kaczmarzQStep_def]
      change (kaczmarzSuffixProd A) (1 : Fin 2).1 = 0
      rw [kaczmarzSuffixProd_eq_succ_mul A 1, hP1, Matrix.mul_zero]
    have hQ1 : (kaczmarzQStep A) 1 = 1 := kaczmarzQStep_last A rfl
    have hM : (kaczmarzScalingMatrix A) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hnorm]
    have hAS : (kaczmarzRowMatrix A) = Matrix.of ![![0], ![1]] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hQ0, hQ1, A]
    have hL : (kaczmarzResidMatrix A) = Matrix.of ![![1, -1], ![0, 0]] := by
      rw [kaczmarzResidMatrix_def, hM, Matrix.mul_one, hAS]
      ext r c
      fin_cases r <;> fin_cases c <;> simp [A, Matrix.vecHead, Function.swap]
    have hr0 : (kaczmarzTanabeResidual A) b y₀ 0 = b := by
      rw [kaczmarzTanabeResidual_def, kaczmarzTanabeIter_zero]
      simp [y₀]
    have hr1 : (kaczmarzTanabeResidual A) b y₀ 1 = WithLp.toLp 2 ![2, 0] := by
      rw [kaczmarzTanabeResidual_succ, hr0, hL]
      ext i
      fin_cases i <;> simp [toLpLin_apply, b]; norm_num
    have hr0_sq : ‖(kaczmarzTanabeResidual A) b y₀ 0‖ ^ 2 = 2 := by
      rw [hr0, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp [b]
      norm_num
    have hr1_sq : ‖(kaczmarzTanabeResidual A) b y₀ 1‖ ^ 2 = 4 := by
      rw [hr1, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp
      norm_num
    have hgt : ‖(kaczmarzTanabeResidual A) b y₀ 1‖ ^ 2 >
        ‖(kaczmarzTanabeResidual A) b y₀ 0‖ ^ 2 := by
      rw [hr0_sq, hr1_sq]
      norm_num
    refine ⟨?_, hgt⟩
    by_contra hle
    have hL_le : ‖(kaczmarzResidMatrix A)‖ ≤ 1 := not_lt.mp hle
    have hres_le := norm_kaczmarzTanabeResidual_succ_sq_le hL_le b y₀ 0
    linarith

/-! ### Spectral equivalence and sharpness / non-degeneracy witnesses -/

/-- The strict sub-unit contraction factor equals the squared Euclidean operator norm of the
row-space projected cycle matrix `kaczmarzTildeMatrix A = Q A⁺ A`. -/
theorem kaczmarzStrictRateFactor_eq_l2_opNorm_tilde_sq (A : Matrix (Fin m) (Fin n) ℝ) :
    kaczmarzStrictRateFactor A = ‖kaczmarzTildeMatrix A‖ ^ 2 := by
  refine le_antisymm ?_ ?_
  · rw [kaczmarzStrictRateFactor_def]
    have hmin_mem := Finset.min'_mem
      (insert (1 : ℝ) (((Finset.univ : Finset (Fin n)).filter
        fun i : Fin n ↦ (kaczmarzIterMatrix A).toEuclideanLin.singularValues i < 1).image
        fun i : Fin n ↦ 1 - (kaczmarzIterMatrix A).toEuclideanLin.singularValues i ^ 2))
      (Finset.insert_nonempty _ _)
    rcases Finset.mem_insert.mp hmin_mem with h1 | hmem
    · rw [h1, sub_self]
      positivity
    · obtain ⟨i, hi_mem, h1⟩ := Finset.mem_image.mp hmem
      have hi_lt : (kaczmarzIterMatrix A).toEuclideanLin.singularValues i < 1 :=
        (Finset.mem_filter.mp hi_mem).2
      rw [← h1, sub_sub_cancel]
      let T := (kaczmarzIterMatrix A).toEuclideanLin
      let i' : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
        Fin.cast finrank_euclideanSpace_fin.symm i
      let w := T.rightSingularBasis i'
      have hsi_eq : T.singularValues i' = T.singularValues i := rfl
      have hw_orth : w ∈ (LinearMap.ker A.toEuclideanLin)ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro z hz
        have hinner1 : ⟪T w, T z⟫_ℝ = T.singularValues i ^ 2 * ⟪w, z⟫_ℝ := by
          simpa [w, hsi_eq] using T.inner_apply_rightSingularBasis i' z
        have hTz : T z = z := (kaczmarzIterMatrix_toEuclideanLin_eq_self_iff A z).mpr hz
        have hTtz : (kaczmarzIterMatrix A)ᵀ.toEuclideanLin z = z :=
          kaczmarzIterMatrix_transpose_toEuclideanLin_eq_self_of_mem_ker hz
        have hinner2 : ⟪T w, T z⟫_ℝ = ⟪w, z⟫_ℝ := by
          calc ⟪T w, T z⟫_ℝ
              = ⟪(kaczmarzIterMatrix A).toEuclideanLin w, z⟫_ℝ := by rw [hTz]
            _ = ⟪w, LinearMap.adjoint (kaczmarzIterMatrix A).toEuclideanLin z⟫_ℝ :=
                (LinearMap.adjoint_inner_right _ _ _).symm
            _ = ⟪w, (kaczmarzIterMatrix A)ᴴ.toEuclideanLin z⟫_ℝ := by
                rw [toEuclideanLin_conjTranspose_eq_adjoint]
            _ = ⟪w, (kaczmarzIterMatrix A)ᵀ.toEuclideanLin z⟫_ℝ := by
                rw [conjTranspose_eq_transpose_of_trivial]
            _ = ⟪w, z⟫_ℝ := by rw [hTtz]
        have hsq_lt : T.singularValues i ^ 2 < 1 := by
          have hnn : 0 ≤ T.singularValues i := T.singularValues_nonneg i
          nlinarith
        have hmul0 : (1 - T.singularValues i ^ 2) * ⟪w, z⟫_ℝ = 0 := by linarith
        have hwz : ⟪w, z⟫_ℝ = 0 :=
          (mul_eq_zero.mp hmul0).resolve_left (by linarith)
        rw [real_inner_comm, hwz]
      have hw_range : w ∈ LinearMap.range Aᵀ.toEuclideanLin := by
        rwa [range_transpose_eq_orthogonal_ker]
      have hw_norm : ‖w‖ = 1 := T.rightSingularBasis.norm_eq_one i'
      have hTw_norm : ‖T w‖ = T.singularValues i := by
        simp [w, hsi_eq]
      have hle : T.singularValues i ≤ ‖kaczmarzTildeMatrix A‖ := by
        have h := norm_kaczmarzIterMatrix_le_l2_opNorm_kaczmarzTildeMatrix_mul A hw_range
        simpa [T, hTw_norm, hw_norm] using h
      exact pow_le_pow_left₀ (T.singularValues_nonneg i) hle 2
  · have hnorm_le : ‖kaczmarzTildeMatrix A‖ ≤ Real.sqrt (kaczmarzStrictRateFactor A) := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM]
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
      let p := (LinearMap.ker A.toEuclideanLin)ᗮ.starProjection v
      have hQv : (Matrix.toEuclideanCLM (𝕜 := ℝ) (kaczmarzTildeMatrix A)) v =
          (kaczmarzIterMatrix A).toEuclideanLin p := by
        change (kaczmarzTildeMatrix A).toEuclideanLin v = _
        rw [kaczmarzTildeMatrix_def]
        have hmul : ((kaczmarzIterMatrix A) * (A.pinv * A)).toEuclideanLin v =
            (kaczmarzIterMatrix A).toEuclideanLin ((A.pinv * A).toEuclideanLin v) := by
          ext i
          simp [mulVec_mulVec]
        rw [hmul, pinv_mul_toEuclideanLin_eq_starProjection]
      have hp_mem : p ∈ (LinearMap.ker A.toEuclideanLin)ᗮ :=
        Submodule.starProjection_apply_mem _ v
      have hp_le : ‖p‖ ≤ ‖v‖ := Submodule.norm_starProjection_apply_le _ v
      have hsq : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (kaczmarzTildeMatrix A)) v‖ ^ 2 ≤
          (Real.sqrt (kaczmarzStrictRateFactor A) * ‖v‖) ^ 2 := by
        rw [hQv, mul_pow, Real.sq_sqrt (kaczmarzStrictRateFactor_nonneg A)]
        calc ‖(kaczmarzIterMatrix A).toEuclideanLin p‖ ^ 2
            ≤ kaczmarzStrictRateFactor A * ‖p‖ ^ 2 :=
              norm_kaczmarzIterMatrix_sq_le_strictRateFactor_mul A hp_mem
          _ ≤ kaczmarzStrictRateFactor A * ‖v‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg p) hp_le 2)
                (kaczmarzStrictRateFactor_nonneg A)
      nlinarith [norm_nonneg ((Matrix.toEuclideanCLM (𝕜 := ℝ) (kaczmarzTildeMatrix A)) v),
        mul_nonneg (Real.sqrt_nonneg (kaczmarzStrictRateFactor A)) (norm_nonneg v)]
    calc ‖kaczmarzTildeMatrix A‖ ^ 2
        ≤ Real.sqrt (kaczmarzStrictRateFactor A) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ = kaczmarzStrictRateFactor A :=
          Real.sq_sqrt (kaczmarzStrictRateFactor_nonneg A)

/-- Counterexample on a rank-deficient `1 × 2` system (`rank(A) = 1 < 2`) showing that replacing
the strict contraction factor `kaczmarzStrictRateFactor A` by the full rate factor
`kaczmarzRateFactor A = 1` causes the perturbed error bound to fail even when `b ∈ R(A)` and
`b^δ - b ∈ R(A)`. -/
theorem exists_rank_lt_perturbed_error_violates_full_rate :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (b bδ : EuclideanSpace ℝ (Fin 1))
      (y₀ : EuclideanSpace ℝ (Fin 2)),
      HasNonzeroRows A ∧ A.rank = 1 ∧
        b ∈ LinearMap.range A.toEuclideanLin ∧
        bδ - b ∈ LinearMap.range A.toEuclideanLin ∧
        ‖kaczmarzTanabePerturbedError A b bδ y₀ 1‖ >
          Real.sqrt (kaczmarzRateFactor A) ^ 1 *
            ‖kaczmarzTanabePerturbedError A b bδ y₀ 0‖ +
          4 * (1 - Real.sqrt (kaczmarzRateFactor A) ^ 1) *
            kaczmarzFluctuationFactor A * ‖A.pinv‖ * ‖bδ - b‖ := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0]]
  let b : EuclideanSpace ℝ (Fin 1) := 0
  let bδ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let y₀ : EuclideanSpace ℝ (Fin 2) := 0
  have hRange : LinearMap.range A.toEuclideanLin = ⊤ := by
    rw [eq_top_iff]
    intro w _
    refine ⟨WithLp.toLp 2 ![w 0, 0], ?_⟩
    ext i
    fin_cases i
    simp [A, toLpLin_apply]
  have hRank : A.rank = 1 := by
    rw [rank_eq_finrank_range_toEuclideanLin, hRange, finrank_top, finrank_euclideanSpace_fin]
  have hK : kaczmarzRateFactor A = 1 := by
    rw [kaczmarzRateFactor_eq_l2_opNorm_sq,
      l2_opNorm_kaczmarzIterMatrix_eq_one_of_rank_lt (by rw [hRank]; norm_num), one_pow]
  have he0 : kaczmarzTanabePerturbedError A b bδ y₀ 0 = 0 := by
    rw [kaczmarzTanabePerturbedError_def, kaczmarzTanabeIter_zero]
    simp [b, y₀]
  have hnorm0 : ‖rowVec A 0‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp [A]
  have hQ0 : kaczmarzQStep A 0 = 1 := kaczmarzQStep_last A rfl
  have hM : kaczmarzScalingMatrix A = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [hnorm0]
  have hAS : kaczmarzRowMatrix A = A := by
    ext i j
    fin_cases i; fin_cases j <;> simp [hQ0, A]
  have he1 : kaczmarzTanabePerturbedError A b bδ y₀ 1 = WithLp.toLp 2 ![1, 0] := by
    rw [kaczmarzTanabePerturbedError_def, kaczmarzTanabeIter_succ, kaczmarzTanabeIter_zero,
      kaczmarzTanabeStep_eq_iterMatrix, hM, Matrix.mul_one, hAS]
    simp only [b, y₀, map_zero, zero_add, sub_zero]
    ext j
    fin_cases j <;> simp [A, bδ, toLpLin_apply]
  have he1_norm : ‖kaczmarzTanabePerturbedError A b bδ y₀ 1‖ = 1 := by
    have hsq : ‖kaczmarzTanabePerturbedError A b bδ y₀ 1‖ ^ 2 = 1 := by
      rw [he1, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp
    nlinarith [norm_nonneg (kaczmarzTanabePerturbedError A b bδ y₀ 1)]
  refine ⟨A, b, bδ, y₀, ?_, hRank, hRange ▸ Submodule.mem_top, hRange ▸ Submodule.mem_top, ?_⟩
  · rw [hasNonzeroRows_iff]
    intro i hi
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hi
    fin_cases i
    simp [A] at h0
  · rw [he1_norm, he0, hK]
    norm_num

/-- Non-degenerate joint-hypothesis witness on a full-rank `2 × 2` system satisfying
`HasNonzeroRows`, `A.rank = 2`, consistency `b ∈ R(A)`, in-range nonzero perturbation
`b^δ - b ∈ R(A)` with `b^δ ≠ b`, nontrivial residual contraction `0 < ‖L‖ ≤ 1`, and nontrivial
strict convergence rate `0 < K̄(A) < 1`. -/
theorem exists_nondegenerate_full_rank_resid_contraction_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b bδ : EuclideanSpace ℝ (Fin 2)),
      HasNonzeroRows A ∧ A.rank = 2 ∧
        b ∈ LinearMap.range A.toEuclideanLin ∧
        bδ - b ∈ LinearMap.range A.toEuclideanLin ∧ bδ ≠ b ∧
        0 < ‖kaczmarzResidMatrix A‖ ∧ ‖kaczmarzResidMatrix A‖ ≤ 1 ∧
        0 < kaczmarzStrictRateFactor A ∧ kaczmarzStrictRateFactor A < 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![1, 1]]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let bδ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
  have hRange : LinearMap.range A.toEuclideanLin = ⊤ := by
    rw [eq_top_iff]
    intro w _
    refine ⟨WithLp.toLp 2 ![w 0, w 1 - w 0], ?_⟩
    ext i
    fin_cases i <;> simp [A, toLpLin_apply]
  have hRank : A.rank = 2 := by
    rw [rank_eq_finrank_range_toEuclideanLin, hRange, finrank_top, finrank_euclideanSpace_fin]
  have hnorm0 : ‖rowVec A 0‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp [A]
  have hnorm1 : ‖rowVec A 1‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp [A]
    norm_num
  have hP0 : kaczmarzRowProj A 0 = Matrix.of ![![0, 0], ![0, 1]] := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [kaczmarzRowProj_def, hnorm0, vecMulVec_apply, A]
  have hP1 : kaczmarzRowProj A 1 = Matrix.of ![![1 / 2, -1 / 2], ![-1 / 2, 1 / 2]] := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [kaczmarzRowProj_def, hnorm1, vecMulVec_apply, A] <;> norm_num
  have hQ0 : kaczmarzQStep A 0 = Matrix.of ![![1 / 2, -1 / 2], ![-1 / 2, 1 / 2]] := by
    rw [kaczmarzQStep_def]
    change kaczmarzSuffixProd A (1 : Fin 2).1 = _
    rw [kaczmarzSuffixProd_eq_succ_mul A 1, kaczmarzSuffixProd_of_ge A (by norm_num),
      Matrix.one_mul, hP1]
  have hQ1 : kaczmarzQStep A 1 = 1 := kaczmarzQStep_last A rfl
  have hQ : kaczmarzIterMatrix A = Matrix.of ![![0, -1 / 2], ![0, 1 / 2]] := by
    rw [kaczmarzIterMatrix_def]
    change kaczmarzSuffixProd A (0 : Fin 2).1 = _
    rw [kaczmarzSuffixProd_eq_succ_mul A 0]
    change kaczmarzSuffixProd A (1 : Fin 2).1 * kaczmarzRowProj A 0 = _
    rw [kaczmarzSuffixProd_eq_succ_mul A 1, kaczmarzSuffixProd_of_ge A (by norm_num),
      Matrix.one_mul, hP1, hP0]
    ext r c
    fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hM : kaczmarzScalingMatrix A = Matrix.of ![![1, 0], ![0, 1 / 2]] := by
    ext r c
    fin_cases r <;> fin_cases c <;> simp [hnorm0, hnorm1]
  have hAS : kaczmarzRowMatrix A = Matrix.of ![![1 / 2, -1 / 2], ![1, 1]] := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [kaczmarzRowMatrix_apply, hQ0, hQ1, toLpLin_apply, dotProduct, Fin.sum_univ_two, A]
  have hL : kaczmarzResidMatrix A = Matrix.of ![![1 / 2, -1 / 2], ![0, 0]] := by
    rw [kaczmarzResidMatrix_def, hAS, hM]
    ext r c
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Fin.sum_univ_two, A]
    fin_cases r <;> fin_cases c <;> simp <;> norm_num
  have hL_pos : 0 < ‖kaczmarzResidMatrix A‖ := by
    rw [norm_pos_iff]
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    rw [hL] at h00
    simp at h00
  have hL_le : ‖kaczmarzResidMatrix A‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    have hLv_sq : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (kaczmarzResidMatrix A)) v‖ ^ 2 =
        ((v 0 - v 1) / 2) ^ 2 := by
      change ‖(kaczmarzResidMatrix A).toEuclideanLin v‖ ^ 2 = _
      rw [hL, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp [toLpLin_apply, dotProduct, Fin.sum_univ_two]
      ring
    have hv_sq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp [sq]
    have hsq_le : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (kaczmarzResidMatrix A)) v‖ ^ 2 ≤
        (1 * ‖v‖) ^ 2 := by
      rw [hLv_sq, one_mul, hv_sq]
      nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0), sq_nonneg (v 1)]
    nlinarith [norm_nonneg ((Matrix.toEuclideanCLM (𝕜 := ℝ) (kaczmarzResidMatrix A)) v),
      norm_nonneg v]
  have hK_pos : 0 < kaczmarzStrictRateFactor A := by
    rw [kaczmarzStrictRateFactor_eq_of_rank_eq hRank, kaczmarzRateFactor_eq_l2_opNorm_sq]
    have hQ_ne : kaczmarzIterMatrix A ≠ 0 := by
      intro h0
      have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h0
      rw [hQ] at h01
      simp at h01
    exact sq_pos_of_pos (norm_pos_iff.mpr hQ_ne)
  refine ⟨A, b, bδ, ?_, hRank, hRange ▸ Submodule.mem_top, hRange ▸ Submodule.mem_top, ?_,
    hL_pos, hL_le, hK_pos, kaczmarzStrictRateFactor_lt_one A⟩
  · rw [hasNonzeroRows_iff]
    intro i hi
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hi
    fin_cases i <;> simp [A] at h0
  · intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [b, bδ] at h0

end Papers.arxiv_2210_02602
