module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyang Xiong, Fangshuo Liao, Anastasios
   Kyrillidis, "Strong Lottery Ticket Hypothesis with $\varepsilon$--perturbation",
   arXiv:2210.16589 (v1), https://arxiv.org/abs/2210.16589. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import TauCeti.Geometry.Neuromanifold.Activation
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ReLU MLP Setup, Norms, Assumptions, and PGD Feasibility

Formalizes the notation, ReLU activation, vector/matrix norms (with exact bridges to Mathlib's
`Pi` sup-norm and `EuclideanSpace` $\ell_2$-norm and TauCeti's `reluActivation`), target/candidate
ReLU MLP definitions (bridged directly to `TauCeti.Neuromanifold.MLPSpec`), Assumption 1, and
the $\ell_\infty$-projected gradient descent feasibility invariant
for Algorithm 1 (`PGD+StrongLTH`) from Sections 3 and 6 of Xiong, Liao, and Kyrillidis
(`arXiv:2210.16589v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_16589.relu`, `Papers.arxiv_2210_16589.reluVec`: scalar and coordinatewise
  ReLU activation $\sigma(a) = \max\{0, a\}$, bridged to `TauCeti.Neuromanifold.reluActivation`.
- `Papers.arxiv_2210_16589.vecInfNorm`, `Papers.arxiv_2210_16589.vecTwoNorm`,
  `Papers.arxiv_2210_16589.matMaxNorm`, `Papers.arxiv_2210_16589.matOpInfNorm`,
  `Papers.arxiv_2210_16589.matFrobNorm`: vector and matrix norms, bridged to Mathlib's `‖v‖` and
  `EuclideanSpace ℝ (Fin d)` norms.
- `Papers.arxiv_2210_16589.reluMLPSpec`, `Papers.arxiv_2210_16589.targetMLPLayer`,
  `Papers.arxiv_2210_16589.targetMLP`, `Papers.arxiv_2210_16589.targetMLP_eq_realizeWeights`,
  `Papers.arxiv_2210_16589.candMLPLayer`, `Papers.arxiv_2210_16589.candMLP`,
  `Papers.arxiv_2210_16589.candMLP_eq_realizeWeights`,
  `Papers.arxiv_2210_16589.prunedPerturbedMLPLayer`,
  `Papers.arxiv_2210_16589.prunedPerturbedMLP`,
  `Papers.arxiv_2210_16589.prunedPerturbedMLP_eq_realizeWeights`,
  `Papers.arxiv_2210_16589.prunedTwoLayerLayer`: $L$-layer target and $2L$-layer pruned/perturbed
  candidate ReLU MLPs bridged to `TauCeti.Neuromanifold.MLPSpec`.
- `Papers.arxiv_2210_16589.TargetAssump`, `Papers.arxiv_2210_16589.TargetTwoNormAssump`,
  `Papers.arxiv_2210_16589.CandInitAssump`, `Papers.arxiv_2210_16589.PerturbFeasible`:
  Assumption 1.
- `Papers.arxiv_2210_16589.pgdClip`, `Papers.arxiv_2210_16589.pgdIter`,
  `Papers.arxiv_2210_16589.pgdIter_maxNorm_sub_le`,
  `Papers.arxiv_2210_16589.candPgdIter_perturbFeasible`: Algorithm 1 (`PGD+StrongLTH`)
  perturbation feasibility invariants.

## Source correspondence

- `sample_paper.tex`, Section 3, Appendix B (L1081–1127, Assumption 3 restating Assumption 1), and
  Section 6 (Algorithm 1, `PGD+StrongLTH`, L449–472): `pgdClip`, `pgdDeltaIter`, `pgdIter`,
  `pgdIter_maxNorm_sub_le`, and `candPgdIter_perturbFeasible` formalize the $\ell_\infty$-clipping
  feasibility invariant of Assumption 1(c).

## Formalization Notes

None.
-/

open Finset Matrix

public section

namespace Papers.arxiv_2210_16589

/-! ### Scalar and coordinatewise ReLU activation -/

section ReLU

/-- Scalar ReLU activation function $\sigma(a) = \max\{0, a\}$. -/
def relu (a : ℝ) : ℝ := max 0 a

/-- Coordinatewise ReLU activation on $\mathbb{R}^d$. -/
def reluVec {d : ℕ} (v : Fin d → ℝ) : Fin d → ℝ := fun i ↦ relu (v i)

theorem relu_def (a : ℝ) : relu a = max 0 a := by rfl

theorem reluVec_def {d : ℕ} (v : Fin d → ℝ) : reluVec v = fun i ↦ relu (v i) := by rfl

@[simp]
theorem reluVec_apply {d : ℕ} (v : Fin d → ℝ) (i : Fin d) : reluVec v i = relu (v i) := by rfl

/-- Bridge identifying `reluVec` with `TauCeti.Neuromanifold.reluActivation`. -/
theorem reluVec_eq_reluActivation {d : ℕ} (v : Fin d → ℝ) :
    reluVec v = TauCeti.Neuromanifold.reluActivation () v := by
  ext i
  rw [reluVec_apply, relu_def, TauCeti.Neuromanifold.reluActivation_apply]

@[simp]
theorem relu_zero : relu 0 = 0 := max_self 0

theorem relu_nonneg (a : ℝ) : 0 ≤ relu a := le_max_left 0 a

theorem relu_of_nonneg {a : ℝ} (ha : 0 ≤ a) : relu a = a := max_eq_right ha

theorem relu_of_nonpos {a : ℝ} (ha : a ≤ 0) : relu a = 0 := max_eq_left ha

theorem abs_relu_le_abs (a : ℝ) : |relu a| ≤ |a| := by
  rw [abs_of_nonneg (relu_nonneg a)]
  exact max_le (abs_nonneg a) (le_abs_self a)

theorem abs_relu_sub_relu_le (a b : ℝ) : |relu a - relu b| ≤ |a - b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [relu_of_nonneg ha, relu_of_nonneg hb]
  · rw [relu_of_nonneg ha, relu_of_nonpos hb, sub_zero, abs_of_nonneg ha]
    exact le_trans (by linarith) (le_abs_self (a - b))
  · rw [relu_of_nonpos ha, relu_of_nonneg hb, zero_sub, abs_neg, abs_of_nonneg hb]
    exact le_trans (by linarith) (neg_le_abs (a - b))
  · rw [relu_of_nonpos ha, relu_of_nonpos hb, sub_self, abs_zero]
    exact abs_nonneg (a - b)

theorem relu_mul_nonneg {w : ℝ} (hw : 0 ≤ w) (x : ℝ) : relu (w * x) = w * relu x := by
  rcases le_total 0 x with hx | hx
  · rw [relu_of_nonneg (mul_nonneg hw hx), relu_of_nonneg hx]
  · rw [relu_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hw hx), relu_of_nonpos hx, mul_zero]

theorem relu_neg_mul_nonneg {w : ℝ} (hw : 0 ≤ w) (x : ℝ) : relu (-w * x) = w * relu (-x) := by
  have h : -w * x = w * (-x) := by ring
  rw [h]
  exact relu_mul_nonneg hw (-x)

theorem eq_relu_sub_relu_neg (w x : ℝ) : w * x = relu (w * x) - relu (-w * x) := by
  rcases le_total 0 (w * x) with h | h
  · rw [relu_of_nonneg h, relu_of_nonpos (by linarith), sub_zero]
  · rw [relu_of_nonpos h, relu_of_nonneg (by linarith)]; ring

theorem relu_add_relu_neg_eq_abs (x : ℝ) : relu x + relu (-x) = |x| := by
  rcases le_total 0 x with hx | hx
  · rw [relu_of_nonneg hx, relu_of_nonpos (neg_nonpos.mpr hx), add_zero, abs_of_nonneg hx]
  · rw [relu_of_nonpos hx, relu_of_nonneg (neg_nonneg.mpr hx), zero_add, abs_of_nonpos hx]

@[simp]
theorem reluVec_zero {d : ℕ} : reluVec (0 : Fin d → ℝ) = 0 := by ext i; simp

theorem reluVec_smul_nonneg {d : ℕ} {c : ℝ} (hc : 0 ≤ c) (v : Fin d → ℝ) :
    reluVec (c • v) = c • reluVec v := by ext i; simp [relu_mul_nonneg hc]

end ReLU

/-! ### Vector and matrix norms -/

section Norms

/-- Vector $\ell_\infty$ norm $\|\mathbf{v}\|_\infty = \max_i |v_i|$ (with value `0` for
`d = 0`). -/
def vecInfNorm {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  Finset.univ.fold max 0 (fun i ↦ |v i|)

/-- Squared Euclidean vector norm $\|\mathbf{v}\|_2^2 = \sum_i v_i^2$. -/
def vecTwoNormSq {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, v i ^ 2

/-- Euclidean ($\ell_2$) vector norm $\|\mathbf{v}\|_2 = \sqrt{\sum_i v_i^2}$. -/
noncomputable def vecTwoNorm {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  Real.sqrt (vecTwoNormSq v)

/-- Matrix max-entry norm $\|\mathbf{A}\|_{\max} = \max_{i,j} |A_{ij}|$. -/
def matMaxNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Finset.univ.fold max 0 (fun p : Fin m × Fin n ↦ |A p.1 p.2|)

/-- Matrix $\ell_\infty$-operator norm $\|\mathbf{A}\|_\infty = \max_i \sum_j |A_{ij}|$. -/
def matOpInfNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Finset.univ.fold max 0 (fun i : Fin m ↦ ∑ j : Fin n, |A i j|)

/-- Matrix Frobenius norm $\|\mathbf{A}\|_F = \sqrt{\sum_{i,j} A_{ij}^2}$. -/
noncomputable def matFrobNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin m, ∑ j : Fin n, A i j ^ 2)

theorem vecInfNorm_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ vecInfNorm v := by
  rw [vecInfNorm, Finset.le_fold_max]; exact Or.inl le_rfl

theorem abs_apply_le_vecInfNorm {d : ℕ} (v : Fin d → ℝ) (i : Fin d) :
    |v i| ≤ vecInfNorm v := by
  rw [vecInfNorm, Finset.le_fold_max]; exact Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩

theorem vecInfNorm_le_iff {d : ℕ} {v : Fin d → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    vecInfNorm v ≤ c ↔ ∀ i : Fin d, |v i| ≤ c := by
  rw [vecInfNorm, Finset.fold_max_le]
  exact ⟨fun h i ↦ h.2 i (Finset.mem_univ i), fun h ↦ ⟨hc, fun i _ ↦ h i⟩⟩

/-- Bridge identifying `vecInfNorm v` with Mathlib's `Pi` sup-norm `‖v‖`. -/
theorem vecInfNorm_eq_norm {d : ℕ} (v : Fin d → ℝ) : vecInfNorm v = ‖v‖ := by
  refine le_antisymm ?_ ?_
  · exact (vecInfNorm_le_iff (norm_nonneg v)).mpr fun i ↦ by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
  · exact (pi_norm_le_iff_of_nonneg (vecInfNorm_nonneg v)).mpr fun i ↦ by
      simpa [Real.norm_eq_abs] using abs_apply_le_vecInfNorm v i

/-- Bridge identifying `vecTwoNorm v` with the `EuclideanSpace ℝ (Fin d)` norm. -/
theorem vecTwoNorm_eq_euclideanSpace_norm {d : ℕ} (v : Fin d → ℝ) :
    vecTwoNorm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ := by
  rw [vecTwoNorm, vecTwoNormSq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Bridge identifying `matMaxNorm A` with Mathlib's nested `Pi` sup-norm `‖fun i j ↦ A i j‖`. -/
theorem matMaxNorm_eq_pi_norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matMaxNorm A = ‖fun i j ↦ A i j‖ := by
  have hle1 : matMaxNorm A ≤ ‖fun i j ↦ A i j‖ := by
    rw [matMaxNorm, Finset.fold_max_le]
    refine ⟨norm_nonneg _, fun p _ ↦ ?_⟩
    have h1 : ‖A p.1 p.2‖ ≤ ‖fun j ↦ A p.1 j‖ := norm_le_pi_norm (fun j ↦ A p.1 j) p.2
    have h2 : ‖fun j ↦ A p.1 j‖ ≤ ‖fun i j ↦ A i j‖ := norm_le_pi_norm (fun i j ↦ A i j) p.1
    simpa [Real.norm_eq_abs] using h1.trans h2
  have hle2 : ‖fun i j ↦ A i j‖ ≤ matMaxNorm A := by
    have hnn : 0 ≤ matMaxNorm A := by
      rw [matMaxNorm, Finset.le_fold_max]; exact Or.inl le_rfl
    refine (pi_norm_le_iff_of_nonneg hnn).mpr fun i ↦ (pi_norm_le_iff_of_nonneg hnn).mpr fun j ↦ ?_
    rw [matMaxNorm, Finset.le_fold_max]
    exact Or.inr ⟨(i, j), Finset.mem_univ (i, j), by simp [Real.norm_eq_abs]⟩
  exact le_antisymm hle1 hle2

@[simp]
theorem vecInfNorm_zero {d : ℕ} : vecInfNorm (0 : Fin d → ℝ) = 0 :=
  le_antisymm ((vecInfNorm_le_iff le_rfl).mpr fun _ ↦ by simp) (vecInfNorm_nonneg 0)

theorem vecInfNorm_add_le {d : ℕ} (v w : Fin d → ℝ) :
    vecInfNorm (v + w) ≤ vecInfNorm v + vecInfNorm w :=
  (vecInfNorm_le_iff (add_nonneg (vecInfNorm_nonneg v) (vecInfNorm_nonneg w))).mpr fun i ↦
    (abs_add_le (v i) (w i)).trans
      (add_le_add (abs_apply_le_vecInfNorm v i) (abs_apply_le_vecInfNorm w i))

theorem vecInfNorm_sub_le {d : ℕ} (v w : Fin d → ℝ) :
    vecInfNorm (v - w) ≤ vecInfNorm v + vecInfNorm w :=
  (vecInfNorm_le_iff (add_nonneg (vecInfNorm_nonneg v) (vecInfNorm_nonneg w))).mpr fun i ↦
    (abs_sub (v i) (w i)).trans
      (add_le_add (abs_apply_le_vecInfNorm v i) (abs_apply_le_vecInfNorm w i))

theorem vecInfNorm_smul {d : ℕ} (c : ℝ) (v : Fin d → ℝ) :
    vecInfNorm (c • v) = |c| * vecInfNorm v := by
  rw [vecInfNorm_eq_norm, vecInfNorm_eq_norm, norm_smul, Real.norm_eq_abs]

theorem vecInfNorm_reluVec_le {d : ℕ} (v : Fin d → ℝ) :
    vecInfNorm (reluVec v) ≤ vecInfNorm v :=
  (vecInfNorm_le_iff (vecInfNorm_nonneg v)).mpr fun i ↦
    (abs_relu_le_abs (v i)).trans (abs_apply_le_vecInfNorm v i)

theorem vecInfNorm_reluVec_sub_le {d : ℕ} (v w : Fin d → ℝ) :
    vecInfNorm (reluVec v - reluVec w) ≤ vecInfNorm (v - w) :=
  (vecInfNorm_le_iff (vecInfNorm_nonneg (v - w))).mpr fun i ↦
    (abs_relu_sub_relu_le (v i) (w i)).trans (abs_apply_le_vecInfNorm (v - w) i)

theorem vecInfNorm_le_sum_abs {d : ℕ} (v : Fin d → ℝ) :
    vecInfNorm v ≤ ∑ i : Fin d, |v i| :=
  (vecInfNorm_le_iff (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mpr fun i ↦
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ i)

theorem vecTwoNormSq_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ vecTwoNormSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem vecTwoNorm_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ vecTwoNorm v :=
  Real.sqrt_nonneg _

@[simp]
theorem vecTwoNorm_zero {d : ℕ} : vecTwoNorm (0 : Fin d → ℝ) = 0 := by
  simp [vecTwoNorm, vecTwoNormSq]

theorem vecTwoNorm_add_le {d : ℕ} (v w : Fin d → ℝ) :
    vecTwoNorm (v + w) ≤ vecTwoNorm v + vecTwoNorm w := by
  rw [vecTwoNorm_eq_euclideanSpace_norm, vecTwoNorm_eq_euclideanSpace_norm,
    vecTwoNorm_eq_euclideanSpace_norm]
  exact norm_add_le (WithLp.toLp 2 v) (WithLp.toLp 2 w)

theorem vecTwoNorm_sub_le {d : ℕ} (v w : Fin d → ℝ) :
    vecTwoNorm (v - w) ≤ vecTwoNorm v + vecTwoNorm w := by
  rw [vecTwoNorm_eq_euclideanSpace_norm, vecTwoNorm_eq_euclideanSpace_norm,
    vecTwoNorm_eq_euclideanSpace_norm]
  exact norm_sub_le (WithLp.toLp 2 v) (WithLp.toLp 2 w)

theorem vecTwoNorm_smul {d : ℕ} (c : ℝ) (v : Fin d → ℝ) :
    vecTwoNorm (c • v) = |c| * vecTwoNorm v := by
  rw [vecTwoNorm_eq_euclideanSpace_norm, vecTwoNorm_eq_euclideanSpace_norm]
  simpa [Real.norm_eq_abs] using norm_smul c (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))

theorem vecTwoNorm_eq_zero_iff {d : ℕ} (v : Fin d → ℝ) : vecTwoNorm v = 0 ↔ v = 0 := by
  rw [vecTwoNorm_eq_euclideanSpace_norm, norm_eq_zero]
  constructor
  · intro h
    ext i
    have hi := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u i) h
    simpa using hi
  · intro h
    subst h
    rfl

theorem vecTwoNorm_reluVec_le {d : ℕ} (v : Fin d → ℝ) :
    vecTwoNorm (reluVec v) ≤ vecTwoNorm v := by
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [← sq_abs (reluVec v i), ← sq_abs (v i)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_relu_le_abs (v i)) 2

theorem vecTwoNorm_reluVec_sub_le {d : ℕ} (v w : Fin d → ℝ) :
    vecTwoNorm (reluVec v - reluVec w) ≤ vecTwoNorm (v - w) := by
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Pi.sub_apply, Pi.sub_apply, ← sq_abs, ← sq_abs (v i - w i)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_relu_sub_relu_le (v i) (w i)) 2

theorem vecInfNorm_le_vecTwoNorm {d : ℕ} (v : Fin d → ℝ) :
    vecInfNorm v ≤ vecTwoNorm v := by
  refine (vecInfNorm_le_iff (vecTwoNorm_nonneg v)).mpr fun i ↦ ?_
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i))

theorem vecTwoNorm_le_sum_abs {d : ℕ} (v : Fin d → ℝ) :
    vecTwoNorm v ≤ ∑ i : Fin d, |v i| := by
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ i)) (abs_nonneg (v i))

theorem matMaxNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ matMaxNorm A := by
  rw [matMaxNorm, Finset.le_fold_max]; exact Or.inl le_rfl

theorem abs_entry_le_matMaxNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : |A i j| ≤ matMaxNorm A := by
  rw [matMaxNorm, Finset.le_fold_max]; exact Or.inr ⟨(i, j), Finset.mem_univ (i, j), le_rfl⟩

theorem matMaxNorm_le_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {c : ℝ} (hc : 0 ≤ c) :
    matMaxNorm A ≤ c ↔ ∀ (i : Fin m) (j : Fin n), |A i j| ≤ c := by
  rw [matMaxNorm, Finset.fold_max_le]
  exact ⟨fun h i j ↦ h.2 (i, j) (Finset.mem_univ (i, j)), fun h ↦ ⟨hc, fun p _ ↦ h p.1 p.2⟩⟩

@[simp]
theorem matMaxNorm_zero {m n : ℕ} : matMaxNorm (0 : Matrix (Fin m) (Fin n) ℝ) = 0 :=
  le_antisymm ((matMaxNorm_le_iff le_rfl).mpr fun _ _ ↦ by simp) (matMaxNorm_nonneg 0)

theorem matOpInfNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ matOpInfNorm A := by
  rw [matOpInfNorm, Finset.le_fold_max]; exact Or.inl le_rfl

theorem row_sum_abs_le_matOpInfNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    ∑ j : Fin n, |A i j| ≤ matOpInfNorm A := by
  rw [matOpInfNorm, Finset.le_fold_max]; exact Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩

theorem matOpInfNorm_le_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {c : ℝ} (hc : 0 ≤ c) :
    matOpInfNorm A ≤ c ↔ ∀ i : Fin m, ∑ j : Fin n, |A i j| ≤ c := by
  rw [matOpInfNorm, Finset.fold_max_le]
  exact ⟨fun h i ↦ h.2 i (Finset.mem_univ i), fun h ↦ ⟨hc, fun i _ ↦ h i⟩⟩

theorem vecInfNorm_mulVec_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    vecInfNorm (A *ᵥ v) ≤ matOpInfNorm A * vecInfNorm v := by
  refine (vecInfNorm_le_iff
    (mul_nonneg (matOpInfNorm_nonneg A) (vecInfNorm_nonneg v))).mpr fun i ↦ ?_
  rw [mulVec_apply, dotProduct]
  calc |∑ j : Fin n, A i j * v j|
      ≤ ∑ j : Fin n, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |A i j| * |v j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j : Fin n, |A i j| * vecInfNorm v := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (abs_apply_le_vecInfNorm v j) (abs_nonneg _)
    _ = (∑ j : Fin n, |A i j|) * vecInfNorm v := (Finset.sum_mul _ _ _).symm
    _ ≤ matOpInfNorm A * vecInfNorm v :=
        mul_le_mul_of_nonneg_right (row_sum_abs_le_matOpInfNorm A i) (vecInfNorm_nonneg v)

theorem vecTwoNorm_mulVec_le_of_opInf_opOne {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hInf : matOpInfNorm A ≤ 1) (hOne : matOpInfNorm Aᵀ ≤ 1) (v : Fin n → ℝ) :
    vecTwoNorm (A *ᵥ v) ≤ vecTwoNorm v := by
  refine Real.sqrt_le_sqrt ?_
  have hrow : ∀ i : Fin m, (A *ᵥ v) i ^ 2 ≤ ∑ j : Fin n, |A i j| * v j ^ 2 := by
    intro i
    rw [mulVec_apply, dotProduct]
    have habs : |∑ j : Fin n, A i j * v j| ≤ ∑ j : Fin n, |A i j| * |v j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ (abs_mul _ _).le)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j : Fin n ↦ Real.sqrt |A i j|) (fun j : Fin n ↦ Real.sqrt |A i j| * |v j|)
    have hprod : (∑ j : Fin n, Real.sqrt |A i j| * (Real.sqrt |A i j| * |v j|)) =
        ∑ j : Fin n, |A i j| * |v j| :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
    have hsq1 : (∑ j : Fin n, Real.sqrt |A i j| ^ 2) = ∑ j : Fin n, |A i j| :=
      Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (abs_nonneg _)
    have hsq2 : (∑ j : Fin n, (Real.sqrt |A i j| * |v j|) ^ 2) =
        ∑ j : Fin n, |A i j| * v j ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
    rw [hprod, hsq1, hsq2] at hcs
    have hnonneg : 0 ≤ ∑ j : Fin n, |A i j| * v j ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)
    calc (∑ j : Fin n, A i j * v j) ^ 2
        = |∑ j : Fin n, A i j * v j| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ j : Fin n, |A i j| * |v j|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ ≤ (∑ j : Fin n, |A i j|) * (∑ j : Fin n, |A i j| * v j ^ 2) := hcs
      _ ≤ 1 * (∑ j : Fin n, |A i j| * v j ^ 2) :=
          mul_le_mul_of_nonneg_right ((row_sum_abs_le_matOpInfNorm A i).trans hInf) hnonneg
      _ = ∑ j : Fin n, |A i j| * v j ^ 2 := one_mul _
  calc vecTwoNormSq (A *ᵥ v)
      ≤ ∑ i : Fin m, ∑ j : Fin n, |A i j| * v j ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = ∑ j : Fin n, (∑ i : Fin m, |A i j|) * v j ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ j : Fin n, 1 * v j ^ 2 := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right
          (by simpa [transpose_apply] using (row_sum_abs_le_matOpInfNorm Aᵀ j).trans hOne)
          (sq_nonneg _)
    _ = vecTwoNormSq v := by simp [vecTwoNormSq]

theorem vecTwoNorm_mulVec_le_frob {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    vecTwoNorm (A *ᵥ v) ≤ matFrobNorm A * vecTwoNorm v := by
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (vecTwoNorm_nonneg v), ?_⟩
  have hA : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [matFrobNorm, vecTwoNorm, mul_pow, Real.sq_sqrt hA,
    Real.sq_sqrt (vecTwoNormSq_nonneg v), Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mulVec_apply, dotProduct]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : Fin n ↦ A i j) v).trans_eq
    (by simp [vecTwoNormSq])

/-- Reindex a vector along a dimension equality `m = n`. -/
def vecCast {m n : ℕ} (h : m = n) (v : Fin m → ℝ) : Fin n → ℝ :=
  fun i ↦ v (i.cast h.symm)

@[simp]
theorem vecCast_apply {m n : ℕ} (h : m = n) (v : Fin m → ℝ) (i : Fin n) :
    vecCast h v i = v (i.cast h.symm) := by rfl

@[simp]
theorem vecCast_rfl {n : ℕ} (v : Fin n → ℝ) : vecCast rfl v = v := by rfl

end Norms

/-! ### Target, candidate, and pruned-perturbed ReLU MLPs and Assumption 1 -/

section MLPSetup

/-- Entrywise binary mask multiplier `1` for `true` and `0` for `false`. -/
def maskVal (b : Bool) : ℝ := if b then 1 else 0

theorem maskVal_def (b : Bool) : maskVal b = if b then 1 else 0 := by rfl

@[simp]
theorem maskVal_true : maskVal true = 1 := by rfl

@[simp]
theorem maskVal_false : maskVal false = 0 := by rfl

/-- Pruned and perturbed weight matrix $\mathbf{S} \odot (\mathbf{U} + \mathbf{Y})$. -/
def applyMaskPerturb {m n : ℕ} (S : Matrix (Fin m) (Fin n) Bool)
    (U Y : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ maskVal (S i j) * (U i j + Y i j)

@[simp]
theorem applyMaskPerturb_apply {m n : ℕ} (S : Matrix (Fin m) (Fin n) Bool)
    (U Y : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    applyMaskPerturb S U Y i j = maskVal (S i j) * (U i j + Y i j) := by rfl

/-- Intermediate activations $f^\ell(\mathbf{x})$ of an $L$-layer ReLU target MLP for
$0 \le \ell \le L$. -/
def targetMLPLayer {L : ℕ} {d : Fin (L + 1) → ℕ}
    (W : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc)) ℝ) :
    (ℓ : ℕ) → (hℓ : ℓ ≤ L) →
      (Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ) →
      (Fin (d ⟨ℓ, Nat.lt_succ_of_le hℓ⟩) → ℝ)
  | 0, _, x => x
  | k + 1, hk, x =>
      let pre := (W ⟨k, hk⟩) *ᵥ targetMLPLayer W k (Nat.le_of_lt hk) x
      if k + 1 = L then pre else reluVec pre

@[simp]
theorem targetMLPLayer_zero {L : ℕ} {d : Fin (L + 1) → ℕ}
    (W : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc)) ℝ)
    (h0 : 0 ≤ L) (x : Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ) :
    targetMLPLayer W 0 h0 x = x := by rfl

theorem targetMLPLayer_succ {L : ℕ} {d : Fin (L + 1) → ℕ}
    (W : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc)) ℝ)
    {k : ℕ} (hk : k + 1 ≤ L) (x : Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ) :
    targetMLPLayer W (k + 1) hk x =
      let pre := (W ⟨k, hk⟩) *ᵥ targetMLPLayer W k (Nat.le_of_lt hk) x
      if k + 1 = L then pre else reluVec pre := by rfl

/-- Output $f(\mathbf{x}) = f^L(\mathbf{x})$ of an $L$-layer ReLU target MLP. -/
def targetMLP {L : ℕ} {d : Fin (L + 1) → ℕ}
    (W : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc)) ℝ)
    (x : Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ) :
    Fin (d ⟨L, Nat.lt_succ_self L⟩) → ℝ :=
  targetMLPLayer W L le_rfl x

theorem targetMLP_def {L : ℕ} {d : Fin (L + 1) → ℕ}
    (W : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc)) ℝ)
    (x : Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ) :
    targetMLP W x = targetMLPLayer W L le_rfl x := by rfl

/-- Intermediate activations $g^\ell(\mathbf{x})$ of a $2L$-layer ReLU candidate MLP for
$0 \le \ell \le 2L$. -/
def candMLPLayer {L : ℕ} {dHat : Fin (2 * L + 1) → ℕ}
    (U : ∀ ℓ : Fin (2 * L), Matrix (Fin (dHat ℓ.succ)) (Fin (dHat ℓ.castSucc)) ℝ) :
    (ℓ : ℕ) → (hℓ : ℓ ≤ 2 * L) →
      (Fin (dHat ⟨0, Nat.zero_lt_succ (2 * L)⟩) → ℝ) →
      (Fin (dHat ⟨ℓ, Nat.lt_succ_of_le hℓ⟩) → ℝ)
  | 0, _, x => x
  | k + 1, hk, x =>
      let pre := (U ⟨k, hk⟩) *ᵥ candMLPLayer U k (Nat.le_of_lt hk) x
      if k + 1 = 2 * L then pre else reluVec pre

@[simp]
theorem candMLPLayer_zero {L : ℕ} {dHat : Fin (2 * L + 1) → ℕ}
    (U : ∀ ℓ : Fin (2 * L), Matrix (Fin (dHat ℓ.succ)) (Fin (dHat ℓ.castSucc)) ℝ)
    (h0 : 0 ≤ 2 * L) (x : Fin (dHat ⟨0, Nat.zero_lt_succ (2 * L)⟩) → ℝ) :
    candMLPLayer U 0 h0 x = x := by rfl

theorem candMLPLayer_succ {L : ℕ} {dHat : Fin (2 * L + 1) → ℕ}
    (U : ∀ ℓ : Fin (2 * L), Matrix (Fin (dHat ℓ.succ)) (Fin (dHat ℓ.castSucc)) ℝ)
    {k : ℕ} (hk : k + 1 ≤ 2 * L) (x : Fin (dHat ⟨0, Nat.zero_lt_succ (2 * L)⟩) → ℝ) :
    candMLPLayer U (k + 1) hk x =
      let pre := (U ⟨k, hk⟩) *ᵥ candMLPLayer U k (Nat.le_of_lt hk) x
      if k + 1 = 2 * L then pre else reluVec pre := by rfl

/-- Output $g(\mathbf{x}) = g^{2L}(\mathbf{x})$ of a $2L$-layer ReLU candidate MLP. -/
def candMLP {L : ℕ} {dHat : Fin (2 * L + 1) → ℕ}
    (U : ∀ ℓ : Fin (2 * L), Matrix (Fin (dHat ℓ.succ)) (Fin (dHat ℓ.castSucc)) ℝ)
    (x : Fin (dHat ⟨0, Nat.zero_lt_succ (2 * L)⟩) → ℝ) :
    Fin (dHat ⟨2 * L, Nat.lt_succ_self (2 * L)⟩) → ℝ :=
  candMLPLayer U (2 * L) le_rfl x

theorem candMLP_def {L : ℕ} {dHat : Fin (2 * L + 1) → ℕ}
    (U : ∀ ℓ : Fin (2 * L), Matrix (Fin (dHat ℓ.succ)) (Fin (dHat ℓ.castSucc)) ℝ)
    (x : Fin (dHat ⟨0, Nat.zero_lt_succ (2 * L)⟩) → ℝ) :
    candMLP U x = candMLPLayer U (2 * L) le_rfl x := by rfl

/-- Intermediate activations $g_{\mathcal{S},\mathcal{Y}}^\ell(\mathbf{x})$ of a pruned and
$\varepsilon$-perturbed $2L$-layer candidate MLP for $0 \le \ell \le 2L$. -/
def prunedPerturbedMLPLayer {L : ℕ} {dHat : Fin (2 * L + 1) → ℕ}
    (U : ∀ ℓ : Fin (2 * L), Matrix (Fin (dHat ℓ.succ)) (Fin (dHat ℓ.castSucc)) ℝ)
    (S : ∀ ℓ : Fin (2 * L), Matrix (Fin (dHat ℓ.succ)) (Fin (dHat ℓ.castSucc)) Bool)
    (Y : ∀ ℓ : Fin (2 * L), Matrix (Fin (dHat ℓ.succ)) (Fin (dHat ℓ.castSucc)) ℝ) :
    (ℓ : ℕ) → (hℓ : ℓ ≤ 2 * L) →
      (Fin (dHat ⟨0, Nat.zero_lt_succ (2 * L)⟩) → ℝ) →
      (Fin (dHat ⟨ℓ, Nat.lt_succ_of_le hℓ⟩) → ℝ) :=
  candMLPLayer (fun ℓ ↦ applyMaskPerturb (S ℓ) (U ℓ) (Y ℓ))

theorem prunedPerturbedMLPLayer_def {L : ℕ} {dHat : Fin (2 * L + 1) → ℕ}
    (U : ∀ ℓ : Fin (2 * L), Matrix (Fin (dHat ℓ.succ)) (Fin (dHat ℓ.castSucc)) ℝ)
    (S : ∀ ℓ : Fin (2 * L), Matrix (Fin (dHat ℓ.succ)) (Fin (dHat ℓ.castSucc)) Bool)
    (Y : ∀ ℓ : Fin (2 * L), Matrix (Fin (dHat ℓ.succ)) (Fin (dHat ℓ.castSucc)) ℝ)
    (ℓ : ℕ) (hℓ : ℓ ≤ 2 * L) (x : Fin (dHat ⟨0, Nat.zero_lt_succ (2 * L)⟩) → ℝ) :
    prunedPerturbedMLPLayer U S Y ℓ hℓ x =
      candMLPLayer (fun m ↦ applyMaskPerturb (S m) (U m) (Y m)) ℓ hℓ x := by rfl

/-- Output $g_{\mathcal{S},\mathcal{Y}}(\mathbf{x}) = g_{\mathcal{S},\mathcal{Y}}^{2L}(\mathbf{x})$
of a pruned and $\varepsilon$-perturbed $2L$-layer candidate MLP. -/
def prunedPerturbedMLP {L : ℕ} {dHat : Fin (2 * L + 1) → ℕ}
    (U : ∀ ℓ : Fin (2 * L), Matrix (Fin (dHat ℓ.succ)) (Fin (dHat ℓ.castSucc)) ℝ)
    (S : ∀ ℓ : Fin (2 * L), Matrix (Fin (dHat ℓ.succ)) (Fin (dHat ℓ.castSucc)) Bool)
    (Y : ∀ ℓ : Fin (2 * L), Matrix (Fin (dHat ℓ.succ)) (Fin (dHat ℓ.castSucc)) ℝ)
    (x : Fin (dHat ⟨0, Nat.zero_lt_succ (2 * L)⟩) → ℝ) :
    Fin (dHat ⟨2 * L, Nat.lt_succ_self (2 * L)⟩) → ℝ :=
  prunedPerturbedMLPLayer U S Y (2 * L) le_rfl x

theorem prunedPerturbedMLP_def {L : ℕ} {dHat : Fin (2 * L + 1) → ℕ}
    (U : ∀ ℓ : Fin (2 * L), Matrix (Fin (dHat ℓ.succ)) (Fin (dHat ℓ.castSucc)) ℝ)
    (S : ∀ ℓ : Fin (2 * L), Matrix (Fin (dHat ℓ.succ)) (Fin (dHat ℓ.castSucc)) Bool)
    (Y : ∀ ℓ : Fin (2 * L), Matrix (Fin (dHat ℓ.succ)) (Fin (dHat ℓ.castSucc)) ℝ)
    (x : Fin (dHat ⟨0, Nat.zero_lt_succ (2 * L)⟩) → ℝ) :
    prunedPerturbedMLP U S Y x = prunedPerturbedMLPLayer U S Y (2 * L) le_rfl x := by rfl

/-- Canonical `TauCeti.Neuromanifold.MLPSpec` of depth `L` with widths `d` and ReLU activation on
every hidden layer (and identity on the linear output layer). -/
abbrev reluMLPSpec {L : ℕ} (d : Fin (L + 1) → ℕ) : TauCeti.Neuromanifold.MLPSpec ℝ L where
  width := d
  activation := fun _ ↦ relu

@[simp]
theorem reluMLPSpec_width {L : ℕ} (d : Fin (L + 1) → ℕ) :
    (reluMLPSpec d).width = d := by rfl

@[simp]
theorem reluMLPSpec_activation {L : ℕ} (d : Fin (L + 1) → ℕ) (j : Fin (L - 1)) :
    (reluMLPSpec d).activation j = relu := by rfl

/-- Intermediate activations `targetMLPLayer` coincide with `MLPSpec.evalPrefix` along `zeroBias`
for `reluMLPSpec d`. -/
theorem targetMLPLayer_eq_evalPrefix {L : ℕ} {d : Fin (L + 1) → ℕ}
    (W : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc)) ℝ) :
    ∀ (k : ℕ) (hk : k ≤ L) (x : Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ),
      targetMLPLayer W k hk x =
        (reluMLPSpec d).evalPrefix ((reluMLPSpec d).zeroBias W) x ⟨k, Nat.lt_succ_of_le hk⟩
  | 0, hk, x => by
    rw [targetMLPLayer_zero]
    exact ((reluMLPSpec d).evalPrefix_zero ((reluMLPSpec d).zeroBias W) x).symm
  | k + 1, hk, x => by
    rw [targetMLPLayer_succ]
    have hsucc : (reluMLPSpec d).evalPrefix ((reluMLPSpec d).zeroBias W) x (⟨k, hk⟩ : Fin L).succ =
        fun j ↦ (reluMLPSpec d).layerActivation ⟨k, hk⟩
          ((W ⟨k, hk⟩ *ᵥ (reluMLPSpec d).evalPrefix ((reluMLPSpec d).zeroBias W) x
            (⟨k, hk⟩ : Fin L).castSucc) j) := by
      simpa only [TauCeti.Neuromanifold.MLPSpec.zeroBias_apply, Pi.zero_apply, add_zero] using
        (reluMLPSpec d).evalPrefix_succ ((reluMLPSpec d).zeroBias W) x ⟨k, hk⟩
    have ih := targetMLPLayer_eq_evalPrefix W k (Nat.le_of_lt hk) x
    change (let pre := W ⟨k, hk⟩ *ᵥ targetMLPLayer W k (Nat.le_of_lt hk) x
      if k + 1 = L then pre else reluVec pre) =
        (reluMLPSpec d).evalPrefix ((reluMLPSpec d).zeroBias W) x (⟨k, hk⟩ : Fin L).succ
    rw [hsucc, ih]
    by_cases hlast : k + 1 = L
    · simp only [hlast, ↓reduceIte,
        (reluMLPSpec d).layerActivation_of_val_add_one_eq ⟨k, hk⟩ hlast]
      rfl
    · have hlt : k + 1 < L := Nat.lt_of_le_of_ne hk hlast
      simp only [hlast, ↓reduceIte, (reluMLPSpec d).layerActivation_of_lt ⟨k, hk⟩ hlt]
      rfl

/-- `targetMLP` coincides with the bias-free realization `MLPSpec.realizeWeights` of
`reluMLPSpec d`. -/
theorem targetMLP_eq_realizeWeights {L : ℕ} {d : Fin (L + 1) → ℕ}
    (W : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc)) ℝ)
    (x : Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ) :
    targetMLP W x = (reluMLPSpec d).realizeWeights W x := by
  have hrw : (reluMLPSpec d).realizeWeights W x =
      (reluMLPSpec d).evalPrefix ((reluMLPSpec d).zeroBias W) x (Fin.last L) := by
    have h1 := congrFun (congrFun (TauCeti.Neuromanifold.MLPSpec.realizeWeights_def
      (reluMLPSpec d)) W) x
    exact h1.trans ((reluMLPSpec d).realize_def ((reluMLPSpec d).zeroBias W) x)
  rw [targetMLP_def, hrw]
  exact targetMLPLayer_eq_evalPrefix W L le_rfl x

private theorem candMLPLayer_eq_targetMLPLayer {L : ℕ} {dHat : Fin (2 * L + 1) → ℕ}
    (U : ∀ ℓ : Fin (2 * L), Matrix (Fin (dHat ℓ.succ)) (Fin (dHat ℓ.castSucc)) ℝ) :
    ∀ (k : ℕ) (hk : k ≤ 2 * L) (x : Fin (dHat ⟨0, Nat.zero_lt_succ (2 * L)⟩) → ℝ),
      candMLPLayer U k hk x = targetMLPLayer U k hk x
  | 0, hk, x => by rw [candMLPLayer_zero, targetMLPLayer_zero]
  | k + 1, hk, x => by
    rw [candMLPLayer_succ, targetMLPLayer_succ,
      candMLPLayer_eq_targetMLPLayer U k (Nat.le_of_lt hk) x]

/-- Intermediate activations `candMLPLayer` coincide with `MLPSpec.evalPrefix` along `zeroBias`
for `reluMLPSpec dHat`. -/
theorem candMLPLayer_eq_evalPrefix {L : ℕ} {dHat : Fin (2 * L + 1) → ℕ}
    (U : ∀ ℓ : Fin (2 * L), Matrix (Fin (dHat ℓ.succ)) (Fin (dHat ℓ.castSucc)) ℝ)
    (k : ℕ) (hk : k ≤ 2 * L) (x : Fin (dHat ⟨0, Nat.zero_lt_succ (2 * L)⟩) → ℝ) :
    candMLPLayer U k hk x =
      (reluMLPSpec dHat).evalPrefix ((reluMLPSpec dHat).zeroBias U) x
        ⟨k, Nat.lt_succ_of_le hk⟩ := by
  rw [candMLPLayer_eq_targetMLPLayer]
  exact targetMLPLayer_eq_evalPrefix U k hk x

/-- `candMLP` coincides with `MLPSpec.realizeWeights` for `reluMLPSpec dHat`. -/
theorem candMLP_eq_realizeWeights {L : ℕ} {dHat : Fin (2 * L + 1) → ℕ}
    (U : ∀ ℓ : Fin (2 * L), Matrix (Fin (dHat ℓ.succ)) (Fin (dHat ℓ.castSucc)) ℝ)
    (x : Fin (dHat ⟨0, Nat.zero_lt_succ (2 * L)⟩) → ℝ) :
    candMLP U x = (reluMLPSpec dHat).realizeWeights U x := by
  have hrw : (reluMLPSpec dHat).realizeWeights U x =
      (reluMLPSpec dHat).evalPrefix ((reluMLPSpec dHat).zeroBias U) x (Fin.last (2 * L)) := by
    have h1 := congrFun (congrFun (TauCeti.Neuromanifold.MLPSpec.realizeWeights_def
      (reluMLPSpec dHat)) U) x
    exact h1.trans ((reluMLPSpec dHat).realize_def ((reluMLPSpec dHat).zeroBias U) x)
  rw [candMLP_def, hrw]
  exact candMLPLayer_eq_evalPrefix U (2 * L) le_rfl x

/-- `prunedPerturbedMLP` coincides with `MLPSpec.realizeWeights` on the masked and perturbed
weight family `fun ℓ ↦ applyMaskPerturb (S ℓ) (U ℓ) (Y ℓ)`. -/
theorem prunedPerturbedMLP_eq_realizeWeights {L : ℕ} {dHat : Fin (2 * L + 1) → ℕ}
    (U : ∀ ℓ : Fin (2 * L), Matrix (Fin (dHat ℓ.succ)) (Fin (dHat ℓ.castSucc)) ℝ)
    (S : ∀ ℓ : Fin (2 * L), Matrix (Fin (dHat ℓ.succ)) (Fin (dHat ℓ.castSucc)) Bool)
    (Y : ∀ ℓ : Fin (2 * L), Matrix (Fin (dHat ℓ.succ)) (Fin (dHat ℓ.castSucc)) ℝ)
    (x : Fin (dHat ⟨0, Nat.zero_lt_succ (2 * L)⟩) → ℝ) :
    prunedPerturbedMLP U S Y x =
      (reluMLPSpec dHat).realizeWeights (fun ℓ ↦ applyMaskPerturb (S ℓ) (U ℓ) (Y ℓ)) x :=
  candMLP_eq_realizeWeights (fun ℓ ↦ applyMaskPerturb (S ℓ) (U ℓ) (Y ℓ)) x

/-- Two-layer pruned and $\varepsilon$-perturbed subnetwork
$\hat{g}(\mathbf{x}) = (\mathbf{S} \odot (\mathbf{V} + \mathbf{Y}))
\sigma((\mathbf{B} \odot \mathbf{U})\mathbf{x})$. -/
def prunedTwoLayerLayer {d₁ k d₂ : ℕ}
    (U : Matrix (Fin k) (Fin d₁) ℝ) (V : Matrix (Fin d₂) (Fin k) ℝ)
    (S : Matrix (Fin d₂) (Fin k) Bool) (B : Matrix (Fin k) (Fin d₁) Bool)
    (Y : Matrix (Fin d₂) (Fin k) ℝ) (x : Fin d₁ → ℝ) : Fin d₂ → ℝ :=
  (applyMaskPerturb S V Y) *ᵥ reluVec ((applyMaskPerturb B U 0) *ᵥ x)

theorem prunedTwoLayerLayer_def {d₁ k d₂ : ℕ}
    (U : Matrix (Fin k) (Fin d₁) ℝ) (V : Matrix (Fin d₂) (Fin k) ℝ)
    (S : Matrix (Fin d₂) (Fin k) Bool) (B : Matrix (Fin k) (Fin d₁) Bool)
    (Y : Matrix (Fin d₂) (Fin k) ℝ) (x : Fin d₁ → ℝ) :
    prunedTwoLayerLayer U V S B Y x =
      (applyMaskPerturb S V Y) *ᵥ reluVec ((applyMaskPerturb B U 0) *ᵥ x) := by rfl

theorem prunedTwoLayerLayer_zero {d₁ k d₂ : ℕ}
    (U : Matrix (Fin k) (Fin d₁) ℝ) (V : Matrix (Fin d₂) (Fin k) ℝ)
    (S : Matrix (Fin d₂) (Fin k) Bool) (B : Matrix (Fin k) (Fin d₁) Bool)
    (Y : Matrix (Fin d₂) (Fin k) ℝ) :
    prunedTwoLayerLayer U V S B Y 0 = 0 := by
  simp [prunedTwoLayerLayer]

theorem prunedTwoLayerLayer_smul_nonneg {d₁ k d₂ : ℕ}
    (U : Matrix (Fin k) (Fin d₁) ℝ) (V : Matrix (Fin d₂) (Fin k) ℝ)
    (S : Matrix (Fin d₂) (Fin k) Bool) (B : Matrix (Fin k) (Fin d₁) Bool)
    (Y : Matrix (Fin d₂) (Fin k) ℝ) {c : ℝ} (hc : 0 ≤ c) (x : Fin d₁ → ℝ) :
    prunedTwoLayerLayer U V S B Y (c • x) = c • prunedTwoLayerLayer U V S B Y x := by
  simp only [prunedTwoLayerLayer, mulVec_smul, reluVec_smul_nonneg hc]

/-- Target network weight bounds: each weight matrix $\mathbf{W}^\ell$ satisfies
$\|\mathbf{W}^\ell\|_\infty \le 1$ and $\|\mathbf{W}^\ell\|_{\max} \le 1/2$. -/
def TargetAssump {L : ℕ} {d : Fin (L + 1) → ℕ}
    (W : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc)) ℝ) : Prop :=
  ∀ ℓ : Fin L, matOpInfNorm (W ℓ) ≤ 1 ∧ matMaxNorm (W ℓ) ≤ 1 / 2

theorem targetAssump_iff {L : ℕ} {d : Fin (L + 1) → ℕ}
    (W : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc)) ℝ) :
    TargetAssump W ↔ ∀ ℓ : Fin L, matOpInfNorm (W ℓ) ≤ 1 ∧ matMaxNorm (W ℓ) ≤ 1 / 2 := by rfl

/-- Euclidean-norm variant of target network weight bounds: each weight matrix $\mathbf{W}^\ell$
is a contraction for $\|\cdot\|_2$ and satisfies $\|\mathbf{W}^\ell\|_{\max} \le 1/2$. -/
def TargetTwoNormAssump {L : ℕ} {d : Fin (L + 1) → ℕ}
    (W : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc)) ℝ) : Prop :=
  ∀ ℓ : Fin L, (∀ v : Fin (d ℓ.castSucc) → ℝ, vecTwoNorm (W ℓ *ᵥ v) ≤ vecTwoNorm v) ∧
    matMaxNorm (W ℓ) ≤ 1 / 2

theorem targetTwoNormAssump_iff {L : ℕ} {d : Fin (L + 1) → ℕ}
    (W : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc)) ℝ) :
    TargetTwoNormAssump W ↔
      ∀ ℓ : Fin L, (∀ v : Fin (d ℓ.castSucc) → ℝ, vecTwoNorm (W ℓ *ᵥ v) ≤ vecTwoNorm v) ∧
        matMaxNorm (W ℓ) ≤ 1 / 2 := by rfl

theorem targetTwoNormAssump_of_opInf_opOne {L : ℕ} {d : Fin (L + 1) → ℕ}
    {W : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc)) ℝ}
    (hInf : TargetAssump W) (hOne : ∀ ℓ : Fin L, matOpInfNorm (W ℓ)ᵀ ≤ 1) :
    TargetTwoNormAssump W :=
  fun ℓ ↦ ⟨vecTwoNorm_mulVec_le_of_opInf_opOne (W ℓ) (hInf ℓ).1 (hOne ℓ), (hInf ℓ).2⟩

theorem targetTwoNormAssump_of_frob {L : ℕ} {d : Fin (L + 1) → ℕ}
    {W : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc)) ℝ}
    (hFrob : ∀ ℓ : Fin L, matFrobNorm (W ℓ) ≤ 1 ∧ matMaxNorm (W ℓ) ≤ 1 / 2) :
    TargetTwoNormAssump W := by
  intro ℓ
  refine ⟨fun v ↦ ?_, (hFrob ℓ).2⟩
  calc vecTwoNorm (W ℓ *ᵥ v) ≤ matFrobNorm (W ℓ) * vecTwoNorm v := vecTwoNorm_mulVec_le_frob _ _
    _ ≤ 1 * vecTwoNorm v := mul_le_mul_of_nonneg_right (hFrob ℓ).1 (vecTwoNorm_nonneg v)
    _ = vecTwoNorm v := one_mul _

/-- Candidate initialization structure: for each layer pair $\ell$, the first weight matrix has
entries $+1$ in the top half of rows and $-1$ in the bottom half, and the second weight matrix
has all entries in $[-1, 1]$. -/
def CandInitAssump {L : ℕ} {dHat : Fin (2 * L + 1) → ℕ}
    (U : ∀ ℓ : Fin (2 * L), Matrix (Fin (dHat ℓ.succ)) (Fin (dHat ℓ.castSucc)) ℝ) : Prop :=
  ∀ ℓ : Fin L,
    (∀ (i : Fin (dHat ⟨2 * ℓ.1 + 1, by omega⟩)) (j : Fin (dHat ⟨2 * ℓ.1, by omega⟩)),
      U ⟨2 * ℓ.1, by omega⟩ i j =
        if 2 * i.1 < dHat ⟨2 * ℓ.1 + 1, by omega⟩ then 1 else -1) ∧
    matMaxNorm (U ⟨2 * ℓ.1 + 1, by omega⟩) ≤ 1

theorem candInitAssump_iff {L : ℕ} {dHat : Fin (2 * L + 1) → ℕ}
    (U : ∀ ℓ : Fin (2 * L), Matrix (Fin (dHat ℓ.succ)) (Fin (dHat ℓ.castSucc)) ℝ) :
    CandInitAssump U ↔
      ∀ ℓ : Fin L,
        (∀ (i : Fin (dHat ⟨2 * ℓ.1 + 1, by omega⟩)) (j : Fin (dHat ⟨2 * ℓ.1, by omega⟩)),
          U ⟨2 * ℓ.1, by omega⟩ i j =
            if 2 * i.1 < dHat ⟨2 * ℓ.1 + 1, by omega⟩ then 1 else -1) ∧
        matMaxNorm (U ⟨2 * ℓ.1 + 1, by omega⟩) ≤ 1 := by rfl

/-- Feasible set $\mathcal{F}_{\mathcal{Y}}$ of $\varepsilon$-perturbations: zero perturbation on
first layers of each pair (`2 * ℓ.1` in $0$-based indexing) and max-norm at most $\varepsilon$ on
second layers of each pair (`2 * ℓ.1 + 1` in $0$-based indexing). -/
def PerturbFeasible {L : ℕ} {dHat : Fin (2 * L + 1) → ℕ} (ε : ℝ)
    (Y : ∀ ℓ : Fin (2 * L), Matrix (Fin (dHat ℓ.succ)) (Fin (dHat ℓ.castSucc)) ℝ) : Prop :=
  ∀ ℓ : Fin L,
    matMaxNorm (Y ⟨2 * ℓ.1, by omega⟩) = 0 ∧
    matMaxNorm (Y ⟨2 * ℓ.1 + 1, by omega⟩) ≤ ε

theorem perturbFeasible_iff {L : ℕ} {dHat : Fin (2 * L + 1) → ℕ} (ε : ℝ)
    (Y : ∀ ℓ : Fin (2 * L), Matrix (Fin (dHat ℓ.succ)) (Fin (dHat ℓ.castSucc)) ℝ) :
    PerturbFeasible ε Y ↔
      ∀ ℓ : Fin L,
        matMaxNorm (Y ⟨2 * ℓ.1, by omega⟩) = 0 ∧
        matMaxNorm (Y ⟨2 * ℓ.1 + 1, by omega⟩) ≤ ε := by rfl

end MLPSetup

/-! ### $\ell_\infty$-projected gradient descent perturbation feasibility invariant -/

section PGDInvariant

/-- Scalar $\ell_\infty$-projection $\mathrm{sign}(w) \cdot \min\{|w|, \varepsilon\}$ onto
$[-\varepsilon, \varepsilon]$. -/
noncomputable def pgdClip (ε w : ℝ) : ℝ :=
  if 0 ≤ w then min w ε else -min (-w) ε

theorem pgdClip_def (ε w : ℝ) :
    pgdClip ε w = if 0 ≤ w then min w ε else -min (-w) ε := by rfl

theorem pgdClip_abs_le {ε : ℝ} (hε : 0 ≤ ε) (w : ℝ) : |pgdClip ε w| ≤ ε := by
  unfold pgdClip
  split_ifs with hw
  · rw [abs_of_nonneg (le_min hw hε)]; exact min_le_right w ε
  · rw [abs_neg, abs_of_nonneg (le_min (by linarith) hε)]; exact min_le_right (-w) ε

theorem pgdClip_eq_self (ε w : ℝ) (hw : |w| ≤ ε) : pgdClip ε w = w := by
  obtain ⟨hw1, hw2⟩ := abs_le.mp hw
  unfold pgdClip
  split_ifs
  · exact min_eq_left hw2
  · rw [min_eq_left (by linarith), neg_neg]

@[simp]
theorem pgdClip_zero {ε : ℝ} (hε : 0 ≤ ε) : pgdClip ε 0 = 0 := by simp [pgdClip, hε]

/-- Entrywise $\ell_\infty$-projection of a matrix onto $[-\varepsilon, \varepsilon]^{m \times n}$.
-/
noncomputable def matPgdClip {m n : ℕ} (ε : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ pgdClip ε (A i j)

@[simp]
theorem matPgdClip_apply {m n : ℕ} (ε : ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : matPgdClip ε A i j = pgdClip ε (A i j) := by rfl

theorem matMaxNorm_matPgdClip_le {m n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (A : Matrix (Fin m) (Fin n) ℝ) : matMaxNorm (matPgdClip ε A) ≤ ε :=
  (matMaxNorm_le_iff hε).mpr fun i j ↦ pgdClip_abs_le hε (A i j)

/-- One PGD perturbation update $\Delta \mathbf{W}_{t+1} =
\mathrm{clip}_\varepsilon(\Delta \mathbf{W}_t - \alpha \nabla \mathcal{L}(\mathbf{W}_0 +
\Delta \mathbf{W}_t))$. -/
noncomputable def pgdDeltaStep {m n : ℕ} (ε : ℝ) (W₀ : Matrix (Fin m) (Fin n) ℝ)
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (α : ℝ) (dW : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  matPgdClip ε (dW - α • grad (W₀ + dW))

/-- One PGD weight update $\mathbf{W}_{t+1} = \mathbf{W}_0 +
\mathrm{clip}_\varepsilon((\mathbf{W}_t - \mathbf{W}_0) - \alpha \nabla \mathcal{L}(\mathbf{W}_t))$.
-/
noncomputable def pgdStep {m n : ℕ} (ε : ℝ) (W₀ : Matrix (Fin m) (Fin n) ℝ)
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (α : ℝ) (W : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  W₀ + pgdDeltaStep ε W₀ grad α (W - W₀)

/-- Sequence of $\ell_\infty$-projected gradient descent perturbations $\Delta \mathbf{W}_t$
starting from $\Delta \mathbf{W}_0 = 0$. -/
noncomputable def pgdDeltaIter {m n : ℕ} (ε : ℝ) (W₀ : Matrix (Fin m) (Fin n) ℝ)
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (α : ℕ → ℝ) : ℕ → Matrix (Fin m) (Fin n) ℝ
  | 0 => 0
  | t + 1 => pgdDeltaStep ε W₀ grad (α t) (pgdDeltaIter ε W₀ grad α t)

/-- Sequence of weight matrices $\mathbf{W}_t = \mathbf{W}_0 + \Delta \mathbf{W}_t$ produced by
$\ell_\infty$-projected gradient descent around $\mathbf{W}_0$. -/
noncomputable def pgdIter {m n : ℕ} (ε : ℝ) (W₀ : Matrix (Fin m) (Fin n) ℝ)
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (α : ℕ → ℝ) (t : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  W₀ + pgdDeltaIter ε W₀ grad α t

theorem pgdIter_succ {m n : ℕ} (ε : ℝ) (W₀ : Matrix (Fin m) (Fin n) ℝ)
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (α : ℕ → ℝ) (t : ℕ) :
    pgdIter ε W₀ grad α (t + 1) = pgdStep ε W₀ grad (α t) (pgdIter ε W₀ grad α t) := by
  simp [pgdIter, pgdStep, pgdDeltaIter, add_sub_cancel_left]

/-- Feasibility invariant for $\ell_\infty$-projected gradient descent: for every iteration
$t \in \mathbb{N}$, $\|\mathbf{W}_t - \mathbf{W}_0\|_{\max} \le \varepsilon$. -/
theorem pgdIter_maxNorm_sub_le {m n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (W₀ : Matrix (Fin m) (Fin n) ℝ)
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (α : ℕ → ℝ) (t : ℕ) :
    matMaxNorm (pgdIter ε W₀ grad α t - W₀) ≤ ε := by
  rw [pgdIter, add_sub_cancel_left]
  cases t with
  | zero => rw [pgdDeltaIter, matMaxNorm_zero]; exact hε
  | succ t => rw [pgdDeltaIter, pgdDeltaStep]; exact matMaxNorm_matPgdClip_le hε _

/-- Layerwise PGD update on a $2L$-layer candidate network: first layers of each pair remain fixed
at initialization while second layers of each pair are updated by PGD with $\ell_\infty$ clipping
scale $\varepsilon$. -/
noncomputable def candPgdIter {L : ℕ} {dHat : Fin (2 * L + 1) → ℕ} (ε : ℝ)
    (U₀ : ∀ m : Fin (2 * L), Matrix (Fin (dHat m.succ)) (Fin (dHat m.castSucc)) ℝ)
    (grad : ∀ m : Fin (2 * L),
      Matrix (Fin (dHat m.succ)) (Fin (dHat m.castSucc)) ℝ →
      Matrix (Fin (dHat m.succ)) (Fin (dHat m.castSucc)) ℝ)
    (α : ℕ → ℝ) (t : ℕ) (m : Fin (2 * L)) :
    Matrix (Fin (dHat m.succ)) (Fin (dHat m.castSucc)) ℝ :=
  if m.1 % 2 = 0 then U₀ m else pgdIter ε (U₀ m) (grad m) α t

/-- For every iteration $t \in \mathbb{N}$, the layerwise PGD trajectory stays inside the feasible
perturbation set `PerturbFeasible ε`. -/
theorem candPgdIter_perturbFeasible {L : ℕ} {dHat : Fin (2 * L + 1) → ℕ}
    {ε : ℝ} (hε : 0 ≤ ε)
    (U₀ : ∀ m : Fin (2 * L), Matrix (Fin (dHat m.succ)) (Fin (dHat m.castSucc)) ℝ)
    (grad : ∀ m : Fin (2 * L),
      Matrix (Fin (dHat m.succ)) (Fin (dHat m.castSucc)) ℝ →
      Matrix (Fin (dHat m.succ)) (Fin (dHat m.castSucc)) ℝ)
    (α : ℕ → ℝ) (t : ℕ) :
    PerturbFeasible ε (fun m ↦ candPgdIter ε U₀ grad α t m - U₀ m) := by
  intro ℓ
  refine ⟨?_, ?_⟩
  · have hpar : (⟨2 * ℓ.1, by omega⟩ : Fin (2 * L)).1 % 2 = 0 := Nat.mul_mod_right 2 ℓ.1
    simp [candPgdIter, hpar]
  · have hpar : (⟨2 * ℓ.1 + 1, by omega⟩ : Fin (2 * L)).1 % 2 ≠ 0 := by dsimp; omega
    dsimp only [candPgdIter]
    split_ifs with h
    · exact absurd h hpar
    · exact pgdIter_maxNorm_sub_le hε _ _ α t

end PGDInvariant

end Papers.arxiv_2210_16589

end
