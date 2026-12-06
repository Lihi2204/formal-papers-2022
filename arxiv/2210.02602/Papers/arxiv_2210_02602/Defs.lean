module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuan-gang Kang, "Convergence rates of the
   Kaczmarz-Tanabe method for linear systems", arXiv:2210.02602 (v1),
   https://arxiv.org/abs/2210.02602. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Kaczmarz and Kaczmarz–Tanabe Iteration Definitions and Algebraic Identities

This module defines the fundamental matrix operators, vector sequences, error and residual
processes, and invariant affine subspace for the classical cyclic Kaczmarz method and the
Kaczmarz–Tanabe method for real linear systems `A x = b`, together with orthogonal-projection
characterizations via the Moore–Penrose pseudoinverse `Matrix.pinv`, the telescoping identity
`I - A_Sᵀ M A = Q`, and the epoch subsequence bridge `x_{k m} = y_k`.

## Main declarations

- `rowVec`, `HasNonzeroRows`: row vectors in `EuclideanSpace ℝ (Fin n)` and the
  nonzero-row predicate.
- `kaczmarzRowProj`, `kaczmarzSuffixProd`, `kaczmarzQStep`,
  `kaczmarzIterMatrix`: single-row orthogonal hyperplane projectors `P_i`, suffix products,
  partial cycle products `Q_j`, and the full-cycle iteration matrix `Q`.
- `kaczmarzScalingMatrix`, `kaczmarzRowMatrix`, `kaczmarzTildeMatrix`,
  `kaczmarzResidMatrix`: the diagonal row-norm scaling matrix `M`, the Kaczmarz–Tanabe row
  matrix `A_S`, the reduced cycle matrix `Q̃ = Q A⁺ A`, and the residual matrix `L = I - A A_Sᵀ M`.
- `range_transpose_eq_orthogonal_ker`, `pinv_mul_toEuclideanLin_eq_starProjection`,
  `one_sub_pinv_mul_toEuclideanLin_eq_starProjection`,
  `pinv_toEuclideanLin_mem_orthogonal_ker`,
  `mul_pinv_toEuclideanLin_eq_of_mem_range`: orthogonal-projection bridges for `A⁺`.
- `kaczmarzStep`, `kaczmarzIter`, `kaczmarzTanabeStep`,
  `kaczmarzTanabeIter`, `kaczmarzTanabeError`,
  `kaczmarzTanabePerturbedError`, `kaczmarzTanabeResidual`,
  `kaczmarzAffineSubspace`: cyclic Kaczmarz and Kaczmarz–Tanabe iterations, exact and
  perturbed errors, residuals, and the affine invariant set `D_r`.
- `one_sub_kaczmarzRowMatrix_transpose_mul_scaling_mul`,
  `kaczmarzTanabeStep_eq_iterMatrix`, `kaczmarzIter_epoch_eq_kaczmarzTanabeStep`,
  `kaczmarzIter_mul_eq_kaczmarzTanabeIter`: the algebraic identity `I - A_Sᵀ M A = Q` and
  the epoch subsequence correspondence between cyclic Kaczmarz and Kaczmarz–Tanabe iterates.

## Source correspondence

- `arXiv:2210.02602v1`
  (`Convergence_rates_of_the_Kaczmarz-Tanabe_method_for_linear_systems.tex`):
  - Eqs. (2)–(3) (`L129–135`): `kaczmarzStep`, `kaczmarzStep_eq_matrix_form`, `kaczmarzIter`.
  - Eqs. (4)–(6) (`L153–163`): `kaczmarzRowProj`, `kaczmarzQStep`, `kaczmarzIterMatrix`,
    `kaczmarzScalingMatrix`, `kaczmarzRowMatrix`.
  - Proposition 1.4 (`L172–173`): `one_sub_kaczmarzRowMatrix_transpose_mul_scaling_mul`.
  - Eqs. (7)–(8) (`L202–215`): `kaczmarzTanabeStep`, `kaczmarzTanabeIter`,
    `kaczmarzTanabeStep_eq_iterMatrix`, `kaczmarzIter_epoch_eq_kaczmarzTanabeStep`,
    `kaczmarzIter_mul_eq_kaczmarzTanabeIter`.
-/

public section

namespace Papers.arxiv_2210_02602

open scoped Matrix.Norms.L2Operator InnerProductSpace
open Matrix

variable {m n : ℕ}

/-! ### Row vectors and nonzero-row predicate -/

/-- The `i`-th row of `A : Matrix (Fin m) (Fin n) ℝ` viewed as a vector in
`EuclideanSpace ℝ (Fin n)`. -/
def rowVec (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (A i)

/-- Definitional unfolding of `rowVec`. -/
theorem rowVec_def (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    (rowVec A) i = WithLp.toLp 2 (A i) := by rfl

@[simp, grind =]
theorem ofLp_rowVec (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    ((rowVec A) i).ofLp = A i := by rfl

@[simp, grind =]
theorem rowVec_apply (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    (rowVec A) i j = A i j := by rfl

/-- The inner product of the `i`-th row vector of `A` with `x` equals the `i`-th coordinate of
`A.toEuclideanLin x`. -/
theorem inner_rowVec_eq_toEuclideanLin (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪(rowVec A) i, x⟫_ℝ = (A.toEuclideanLin x).ofLp i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toLpLin_apply, mulVec, dotProduct,
    ofLp_rowVec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact mul_comm (x.ofLp j) (A i j)

/-- A vector `x` lies in `LinearMap.ker A.toEuclideanLin` if and only if it is orthogonal to every
row vector of `A`. -/
theorem mem_ker_toEuclideanLin_iff_forall_inner_rowVec (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ LinearMap.ker A.toEuclideanLin ↔ ∀ i : Fin m, ⟪(rowVec A) i, x⟫_ℝ = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hx i
    rw [inner_rowVec_eq_toEuclideanLin, hx]
    rfl
  · intro hx
    ext i
    rw [← inner_rowVec_eq_toEuclideanLin]
    exact hx i

/-- Predicate asserting that every row of `A : Matrix (Fin m) (Fin n) ℝ` is nonzero. -/
def HasNonzeroRows (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ i : Fin m, (rowVec A) i ≠ 0

/-- Definitional unfolding of `HasNonzeroRows`. -/
theorem hasNonzeroRows_def (A : Matrix (Fin m) (Fin n) ℝ) :
    (HasNonzeroRows A) ↔ ∀ i : Fin m, (rowVec A) i ≠ 0 := Iff.rfl

/-- Characterization of `HasNonzeroRows`. -/
@[grind =]
theorem hasNonzeroRows_iff {A : Matrix (Fin m) (Fin n) ℝ} :
    (HasNonzeroRows A) ↔ ∀ i : Fin m, (rowVec A) i ≠ 0 := Iff.rfl

/-- Under `HasNonzeroRows A`, each row vector `rowVec A i` is nonzero. -/
theorem HasNonzeroRows.rowVec_ne_zero {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : (HasNonzeroRows A)) (i : Fin m) : (rowVec A) i ≠ 0 := hA i

/-- Under `HasNonzeroRows A`, each row vector `rowVec A i` has strictly positive Euclidean norm. -/
theorem HasNonzeroRows.norm_rowVec_pos {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : (HasNonzeroRows A)) (i : Fin m) : 0 < ‖(rowVec A) i‖ :=
  norm_pos_iff.mpr (hA.rowVec_ne_zero i)

/-- Under `HasNonzeroRows A`, each row vector `rowVec A i` has strictly positive squared norm. -/
theorem HasNonzeroRows.norm_rowVec_sq_pos {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : (HasNonzeroRows A)) (i : Fin m) : 0 < ‖(rowVec A) i‖ ^ 2 :=
  sq_pos_of_pos (hA.norm_rowVec_pos i)

/-! ### Row projectors, partial products, and Kaczmarz–Tanabe matrices -/

/-- The single-row orthogonal hyperplane projector
`P_i = I - (‖a_i‖₂²)⁻¹ a_i a_iᵀ` associated with row `i` of `A`. When `a_i = 0`, the totalized
inverse sets `P_i = I`. -/
noncomputable def kaczmarzRowProj (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    Matrix (Fin n) (Fin n) ℝ :=
  1 - (‖(rowVec A) i‖ ^ 2)⁻¹ • Matrix.vecMulVec (A i) (A i)

/-- Definitional unfolding of `kaczmarzRowProj`. -/
theorem kaczmarzRowProj_def (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    (kaczmarzRowProj A) i = 1 - (‖(rowVec A) i‖ ^ 2)⁻¹ • Matrix.vecMulVec (A i) (A i) := by rfl

private lemma dotProduct_row_self (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    A i ⬝ᵥ A i = ‖(rowVec A) i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, ofLp_rowVec, dotProduct]

/-- Each row projector `kaczmarzRowProj A i` is symmetric. -/
theorem kaczmarzRowProj_isSymm (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    ((kaczmarzRowProj A) i).IsSymm := by
  rw [IsSymm, kaczmarzRowProj_def, transpose_sub, transpose_one, transpose_smul,
    transpose_vecMulVec]

/-- Each row projector `kaczmarzRowProj A i` is Hermitian. -/
theorem kaczmarzRowProj_isHermitian (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    ((kaczmarzRowProj A) i).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact kaczmarzRowProj_isSymm A i

/-- Each row projector `kaczmarzRowProj A i` is idempotent, unconditionally (including when row `i`
is zero). -/
@[simp, grind =]
theorem kaczmarzRowProj_mul_self (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    (kaczmarzRowProj A) i * (kaczmarzRowProj A) i = (kaczmarzRowProj A) i := by
  by_cases hi : (rowVec A) i = 0
  · simp [kaczmarzRowProj_def, hi]
  · have hnorm : ‖(rowVec A) i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hi)
    have hV : Matrix.vecMulVec (A i) (A i) * Matrix.vecMulVec (A i) (A i) =
        (‖(rowVec A) i‖ ^ 2) • Matrix.vecMulVec (A i) (A i) := by
      ext r c
      simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
        ← dotProduct_row_self, dotProduct]
      calc ∑ k : Fin n, A i r * A i k * (A i k * A i c)
          = ∑ k : Fin n, A i k * A i k * (A i r * A i c) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              ring
        _ = (∑ k : Fin n, A i k * A i k) * (A i r * A i c) := (Finset.sum_mul ..).symm
    let c : ℝ := (‖(rowVec A) i‖ ^ 2)⁻¹
    let V : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec (A i) (A i)
    have hV' : V * V = (‖(rowVec A) i‖ ^ 2) • V := hV
    have hcV : c • ((‖(rowVec A) i‖ ^ 2) • V) = V := by
      rw [smul_smul, inv_mul_cancel₀ hnorm, one_smul]
    rw [kaczmarzRowProj_def]
    change (1 - c • V) * (1 - c • V) = 1 - c • V
    calc (1 - c • V) * (1 - c • V)
        = (1 - c • V) - (c • V) * (1 - c • V) := by rw [sub_mul, Matrix.one_mul]
      _ = (1 - c • V) - (c • V - c • (c • (V * V))) := by
            rw [mul_sub, Matrix.mul_one, smul_mul_assoc, mul_smul_comm]
      _ = (1 - c • V) - (c • V - c • V) := by rw [hV', hcV]
      _ = 1 - c • V := by rw [sub_self, sub_zero]

/-- Action of the row projector `kaczmarzRowProj A i` on `x : EuclideanSpace ℝ (Fin n)`. -/
theorem kaczmarzRowProj_toEuclideanLin_apply (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) :
    ((kaczmarzRowProj A) i).toEuclideanLin x =
      x - (⟪(rowVec A) i, x⟫_ℝ / ‖(rowVec A) i‖ ^ 2) • (rowVec A) i := by
  ext j
  simp only [kaczmarzRowProj_def, toLpLin_apply, sub_mulVec, one_mulVec, smul_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sub, WithLp.ofLp_smul, ofLp_rowVec,
    div_eq_inv_mul, mulVec, dotProduct, vecMulVec_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  congr 1
  rw [mul_assoc]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Pythagorean squared-norm identity for `kaczmarzRowProj A i`. -/
theorem norm_kaczmarzRowProj_toEuclideanLin_sq (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖((kaczmarzRowProj A) i).toEuclideanLin x‖ ^ 2 =
      ‖x‖ ^ 2 - ⟪(rowVec A) i, x⟫_ℝ ^ 2 / ‖(rowVec A) i‖ ^ 2 := by
  rw [kaczmarzRowProj_toEuclideanLin_apply]
  by_cases hi : (rowVec A) i = 0
  · simp [hi]
  · have hnorm : ‖(rowVec A) i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hi)
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm x ((rowVec A) i), norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hnorm]
    ring

/-- Each row projector `kaczmarzRowProj A i` is contractive on Euclidean space. -/
theorem norm_kaczmarzRowProj_toEuclideanLin_le (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖((kaczmarzRowProj A) i).toEuclideanLin x‖ ≤ ‖x‖ := by
  have hsq : ‖((kaczmarzRowProj A) i).toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_kaczmarzRowProj_toEuclideanLin_sq]
    have hnn : 0 ≤ ⟪(rowVec A) i, x⟫_ℝ ^ 2 / ‖(rowVec A) i‖ ^ 2 := by positivity
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Each row projector `kaczmarzRowProj A i` has Euclidean operator norm at most `1`. -/
theorem l2_opNorm_kaczmarzRowProj_le_one (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    ‖(kaczmarzRowProj A) i‖ ≤ 1 := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  exact norm_kaczmarzRowProj_toEuclideanLin_le A i x

/-- Any vector orthogonal to row `i` of `A` is fixed by `kaczmarzRowProj A i`. -/
theorem kaczmarzRowProj_toEuclideanLin_eq_self_of_inner_eq_zero (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (hx : ⟪(rowVec A) i, x⟫_ℝ = 0) :
    ((kaczmarzRowProj A) i).toEuclideanLin x = x := by
  rw [kaczmarzRowProj_toEuclideanLin_apply, hx, zero_div, zero_smul, sub_zero]

/-- When row `i` of `A` is nonzero, `kaczmarzRowProj A i` fixes `x` if and only if `x` is
orthogonal to row `i`. -/
theorem kaczmarzRowProj_toEuclideanLin_eq_self_iff {A : Matrix (Fin m) (Fin n) ℝ} {i : Fin m}
    (hi : (rowVec A) i ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    ((kaczmarzRowProj A) i).toEuclideanLin x = x ↔ ⟪(rowVec A) i, x⟫_ℝ = 0 := by
  rw [kaczmarzRowProj_toEuclideanLin_apply, sub_eq_self, smul_eq_zero]
  have hnorm : ‖(rowVec A) i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hi)
  simp [hi, hnorm]

/-- When row `i` of `A` is nonzero, `kaczmarzRowProj A i` preserves `‖x‖` if and only if `x` is
orthogonal to row `i`. -/
theorem norm_kaczmarzRowProj_toEuclideanLin_eq_iff {A : Matrix (Fin m) (Fin n) ℝ} {i : Fin m}
    (hi : (rowVec A) i ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    ‖((kaczmarzRowProj A) i).toEuclideanLin x‖ = ‖x‖ ↔ ⟪(rowVec A) i, x⟫_ℝ = 0 := by
  have hnorm : ‖(rowVec A) i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hi)
  constructor
  · intro h
    have hsq : ‖((kaczmarzRowProj A) i).toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by rw [h]
    rw [norm_kaczmarzRowProj_toEuclideanLin_sq, sub_eq_self, div_eq_zero_iff] at hsq
    rcases hsq with h0 | h0
    · exact sq_eq_zero_iff.mp h0
    · exact absurd h0 hnorm
  · intro hx
    rw [kaczmarzRowProj_toEuclideanLin_eq_self_of_inner_eq_zero A i x hx]

/-- Suffix product `P_{m-1} P_{m-2} ⋯ P_k` of the row projectors of `A`, equal to `1` when
`m ≤ k`. -/
noncomputable def kaczmarzSuffixProd (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (((List.finRange m).drop k).reverse.map (kaczmarzRowProj A)).foldl (· * ·) 1

/-- Definitional unfolding of `kaczmarzSuffixProd`. -/
theorem kaczmarzSuffixProd_def (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    (kaczmarzSuffixProd A) k =
      (((List.finRange m).drop k).reverse.map (kaczmarzRowProj A)).foldl (· * ·) 1 := by rfl

/-- For `m ≤ k`, the suffix product `kaczmarzSuffixProd A k` is the identity matrix `1`. -/
theorem kaczmarzSuffixProd_of_ge (A : Matrix (Fin m) (Fin n) ℝ) {k : ℕ} (hk : m ≤ k) :
    (kaczmarzSuffixProd A) k = 1 := by
  rw [kaczmarzSuffixProd_def, List.drop_eq_nil_of_le (by simpa using hk)]
  rfl

@[simp, grind =]
theorem kaczmarzSuffixProd_self (A : Matrix (Fin m) (Fin n) ℝ) :
    (kaczmarzSuffixProd A) m = 1 :=
  (kaczmarzSuffixProd_of_ge A) le_rfl

/-- One-step factorization of `kaczmarzSuffixProd A` at index `j : Fin m`. -/
theorem kaczmarzSuffixProd_eq_succ_mul (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin m) :
    (kaczmarzSuffixProd A) j.1 = (kaczmarzSuffixProd A) (j.1 + 1) * (kaczmarzRowProj A) j := by
  have hj : j.1 < (List.finRange m).length := by simp
  have hdrop : (List.finRange m).drop j.1 = j :: (List.finRange m).drop (j.1 + 1) := by
    rw [List.drop_eq_getElem_cons hj]
    simp
  rw [kaczmarzSuffixProd_def, kaczmarzSuffixProd_def, hdrop, List.reverse_cons, List.map_append,
    List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Transposed one-step factorization of `kaczmarzSuffixProd A` at index `j : Fin m`. -/
theorem kaczmarzSuffixProd_transpose_mul (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin m) :
    ((kaczmarzSuffixProd A) j.1)ᵀ =
      (kaczmarzRowProj A) j * ((kaczmarzSuffixProd A) (j.1 + 1))ᵀ := by
  rw [kaczmarzSuffixProd_eq_succ_mul, transpose_mul, (kaczmarzRowProj_isSymm A j).eq]

/-- Every suffix product `kaczmarzSuffixProd A k` is contractive on Euclidean space. -/
theorem norm_kaczmarzSuffixProd_toEuclideanLin_le (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖((kaczmarzSuffixProd A) k).toEuclideanLin x‖ ≤ ‖x‖ := by
  have haux : ∀ d k, m - k = d → ∀ y : EuclideanSpace ℝ (Fin n),
      ‖((kaczmarzSuffixProd A) k).toEuclideanLin y‖ ≤ ‖y‖ := by
    intro d
    induction d with
    | zero =>
      intro k hk y
      rw [kaczmarzSuffixProd_of_ge A (Nat.sub_eq_zero_iff_le.mp hk)]
      simp
    | succ d ih =>
      intro k hk y
      have hkm : k < m := by omega
      let j : Fin m := ⟨k, hkm⟩
      have hk1 : m - (k + 1) = d := by omega
      change ‖((kaczmarzSuffixProd A) j.1).toEuclideanLin y‖ ≤ ‖y‖
      rw [kaczmarzSuffixProd_eq_succ_mul, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
      exact (ih (k + 1) hk1 _).trans (norm_kaczmarzRowProj_toEuclideanLin_le A j y)
  exact haux (m - k) k rfl x

/-- Every suffix product `kaczmarzSuffixProd A k` has Euclidean operator norm at most `1`. -/
theorem l2_opNorm_kaczmarzSuffixProd_le_one (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    ‖(kaczmarzSuffixProd A) k‖ ≤ 1 := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  exact norm_kaczmarzSuffixProd_toEuclideanLin_le A k x

/-- Partial cycle product `Q_j = P_{m-1} P_{m-2} ⋯ P_{j+1}` (with `Q_{m-1} = I`) associated with
row `j : Fin m` of `A`. -/
noncomputable def kaczmarzQStep (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin m) :
    Matrix (Fin n) (Fin n) ℝ :=
  (kaczmarzSuffixProd A) (j.1 + 1)

/-- Definitional unfolding of `kaczmarzQStep`. -/
theorem kaczmarzQStep_def (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin m) :
    (kaczmarzQStep A) j = (kaczmarzSuffixProd A) (j.1 + 1) := by rfl

/-- At the last row index (`j.1 + 1 = m`), the partial cycle product `kaczmarzQStep A j` is `1`. -/
theorem kaczmarzQStep_last (A : Matrix (Fin m) (Fin n) ℝ) {j : Fin m} (hj : j.1 + 1 = m) :
    (kaczmarzQStep A) j = 1 := by
  rw [kaczmarzQStep_def, hj, kaczmarzSuffixProd_self]

/-- Factorization of `kaczmarzSuffixProd A j.1` in terms of `kaczmarzQStep A j` and
`kaczmarzRowProj A j`. -/
theorem kaczmarzSuffixProd_eq_qStep_mul (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin m) :
    (kaczmarzSuffixProd A) j.1 = (kaczmarzQStep A) j * (kaczmarzRowProj A) j :=
  (kaczmarzSuffixProd_eq_succ_mul A) j

/-- The full-cycle Kaczmarz iteration matrix `Q = P_{m-1} P_{m-2} ⋯ P_0`. -/
noncomputable def kaczmarzIterMatrix (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (kaczmarzSuffixProd A) 0

/-- Definitional unfolding of `kaczmarzIterMatrix`. -/
theorem kaczmarzIterMatrix_def (A : Matrix (Fin m) (Fin n) ℝ) :
    (kaczmarzIterMatrix A) = (kaczmarzSuffixProd A) 0 := by rfl

/-- The full-cycle Kaczmarz iteration matrix `Q` is contractive on Euclidean space. -/
theorem norm_kaczmarzIterMatrix_toEuclideanLin_le (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖(kaczmarzIterMatrix A).toEuclideanLin x‖ ≤ ‖x‖ :=
  (norm_kaczmarzSuffixProd_toEuclideanLin_le A) 0 x

/-- The full-cycle Kaczmarz iteration matrix `Q` has Euclidean operator norm at most `1`. -/
theorem l2_opNorm_kaczmarzIterMatrix_le_one (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖(kaczmarzIterMatrix A)‖ ≤ 1 :=
  (l2_opNorm_kaczmarzSuffixProd_le_one A) 0

/-- The diagonal row-norm scaling matrix `M = diag(‖a_0‖₂⁻², …, ‖a_{m-1}‖₂⁻²)`. -/
noncomputable def kaczmarzScalingMatrix (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun i ↦ (‖(rowVec A) i‖ ^ 2)⁻¹

/-- Definitional unfolding of `kaczmarzScalingMatrix`. -/
theorem kaczmarzScalingMatrix_def (A : Matrix (Fin m) (Fin n) ℝ) :
    (kaczmarzScalingMatrix A) = Matrix.diagonal fun i ↦ (‖(rowVec A) i‖ ^ 2)⁻¹ := by rfl

/-- The diagonal row-norm scaling matrix `kaczmarzScalingMatrix A` is symmetric. -/
theorem kaczmarzScalingMatrix_isSymm (A : Matrix (Fin m) (Fin n) ℝ) :
    (kaczmarzScalingMatrix A).IsSymm := by
  rw [kaczmarzScalingMatrix_def]
  exact isSymm_diagonal _

@[simp, grind =]
theorem kaczmarzScalingMatrix_apply (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin m) :
    (kaczmarzScalingMatrix A) i j = if i = j then (‖(rowVec A) i‖ ^ 2)⁻¹ else 0 := by
  rw [kaczmarzScalingMatrix_def, diagonal_apply]

/-- The Kaczmarz–Tanabe matrix `A_S` whose `i`-th row is `Q_i a_i`. -/
noncomputable def kaczmarzRowMatrix (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (((kaczmarzQStep A) i).toEuclideanLin ((rowVec A) i)).ofLp j

/-- Definitional unfolding of `kaczmarzRowMatrix`. -/
theorem kaczmarzRowMatrix_def (A : Matrix (Fin m) (Fin n) ℝ) :
    (kaczmarzRowMatrix A) =
      Matrix.of fun i j ↦ (((kaczmarzQStep A) i).toEuclideanLin ((rowVec A) i)).ofLp j := by rfl

@[simp, grind =]
theorem kaczmarzRowMatrix_apply (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    (kaczmarzRowMatrix A) i j = (((kaczmarzQStep A) i).toEuclideanLin ((rowVec A) i)).ofLp j := by
  rfl

@[simp, grind =]
theorem kaczmarzRowMatrix_rowVec (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    (rowVec (kaczmarzRowMatrix A)) i = ((kaczmarzQStep A) i).toEuclideanLin ((rowVec A) i) := by
  ext j
  rfl

/-- Expansion of `(A_Sᵀ M) b` as the weighted sum of `Q_i a_i` over rows `i : Fin m`. -/
theorem kaczmarzRowMatrix_transpose_mul_scaling_toEuclideanLin (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    ((kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A)).toEuclideanLin b =
      ∑ i : Fin m,
        (b.ofLp i / ‖(rowVec A) i‖ ^ 2) • ((kaczmarzQStep A) i).toEuclideanLin ((rowVec A) i) := by
  ext j
  simp only [toLpLin_apply, mulVec, dotProduct, Matrix.mul_apply, transpose_apply,
    kaczmarzScalingMatrix_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    kaczmarzRowMatrix_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, div_eq_mul_inv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The reduced Kaczmarz cycle matrix `Q̃ = Q (A⁺ A)`, obtained by restricting `Q` to the row
space `N(A)ᗮ = R(Aᵀ)` via the orthogonal projector `A⁺ A`. -/
noncomputable def kaczmarzTildeMatrix (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (kaczmarzIterMatrix A) * (A.pinv * A)

/-- Definitional unfolding of `kaczmarzTildeMatrix`. -/
theorem kaczmarzTildeMatrix_def (A : Matrix (Fin m) (Fin n) ℝ) :
    (kaczmarzTildeMatrix A) = (kaczmarzIterMatrix A) * (A.pinv * A) := by rfl

/-- The Kaczmarz–Tanabe residual iteration matrix `L = I - A A_Sᵀ M`. -/
noncomputable def kaczmarzResidMatrix (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  1 - A * (kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A)

/-- Definitional unfolding of `kaczmarzResidMatrix`. -/
theorem kaczmarzResidMatrix_def (A : Matrix (Fin m) (Fin n) ℝ) :
    (kaczmarzResidMatrix A) = 1 - A * (kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A) := by rfl

/-! ### Orthogonal projection bridges via the Moore–Penrose pseudoinverse -/

/-- The range of `Aᵀ.toEuclideanLin` equals the orthogonal complement of the null space of
`A.toEuclideanLin`. -/
theorem range_transpose_eq_orthogonal_ker (A : Matrix (Fin m) (Fin n) ℝ) :
    LinearMap.range Aᵀ.toEuclideanLin = (LinearMap.ker A.toEuclideanLin)ᗮ := by
  rw [LinearMap.orthogonal_ker, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    conjTranspose_eq_transpose_of_trivial]

/-- The matrix `A.pinv * A` acts on `EuclideanSpace ℝ (Fin n)` as the orthogonal projection onto
`(LinearMap.ker A.toEuclideanLin)ᗮ`. -/
theorem pinv_mul_toEuclideanLin_eq_starProjection (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (A.pinv * A).toEuclideanLin x = (LinearMap.ker A.toEuclideanLin)ᗮ.starProjection x := by
  symm
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · rw [← range_transpose_eq_orthogonal_ker]
    have hsymm : (A.pinv * A) = Aᵀ * A.pinvᵀ := by
      have hH := (isHermitian_pinv_mul A).eq
      simpa [conjTranspose_eq_transpose_of_trivial, transpose_mul] using hH.symm
    rw [hsymm, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    exact LinearMap.mem_range_self _ _
  · refine Submodule.le_orthogonal_orthogonal _ ?_
    rw [LinearMap.mem_ker, map_sub, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      ← Matrix.mul_assoc, mul_pinv_mul_self, sub_self]

/-- The matrix `1 - A.pinv * A` acts on `EuclideanSpace ℝ (Fin n)` as the orthogonal projection
onto `LinearMap.ker A.toEuclideanLin`. -/
theorem one_sub_pinv_mul_toEuclideanLin_eq_starProjection (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (1 - A.pinv * A).toEuclideanLin x = (LinearMap.ker A.toEuclideanLin).starProjection x := by
  rw [map_sub, LinearMap.sub_apply, toEuclideanLin, toLpLin_one, LinearMap.id_apply]
  change x - (A.pinv * A).toEuclideanLin x = (LinearMap.ker A.toEuclideanLin).starProjection x
  rw [pinv_mul_toEuclideanLin_eq_starProjection, Submodule.starProjection_orthogonal_val,
    sub_sub_cancel]

/-- The Moore–Penrose solution `A.pinv.toEuclideanLin b` always lies in
`(LinearMap.ker A.toEuclideanLin)ᗮ`. -/
theorem pinv_toEuclideanLin_mem_orthogonal_ker (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    A.pinv.toEuclideanLin b ∈ (LinearMap.ker A.toEuclideanLin)ᗮ := by
  have h : A.pinv.toEuclideanLin b =
      (A.pinv * A).toEuclideanLin (A.pinv.toEuclideanLin b) := by
    rw [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, pinv_mul_self_mul_pinv]
  rw [h, pinv_mul_toEuclideanLin_eq_starProjection]
  exact Submodule.starProjection_apply_mem _ _

/-- For any `b` in the range of `A.toEuclideanLin`, `A.pinv.toEuclideanLin b` solves `A x = b`. -/
theorem mul_pinv_toEuclideanLin_eq_of_mem_range {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hb : b ∈ LinearMap.range A.toEuclideanLin) :
    A.toEuclideanLin (A.pinv.toEuclideanLin b) = b := by
  rcases hb with ⟨x, rfl⟩
  rw [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, ← LinearMap.comp_apply,
    ← toLpLin_mul_same, mul_pinv_mul_self]

/-! ### Classical Kaczmarz and Kaczmarz–Tanabe iterations -/

/-- One single-row Kaczmarz update projecting `x` onto the `i`-th hyperplane `⟪a_i, ·⟫ = b_i`. -/
noncomputable def kaczmarzStep (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x + ((b.ofLp i - ⟪(rowVec A) i, x⟫_ℝ) / ‖(rowVec A) i‖ ^ 2) • (rowVec A) i

/-- Definitional unfolding of `kaczmarzStep`. -/
theorem kaczmarzStep_def (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    (kaczmarzStep A) b i x =
      x + ((b.ofLp i - ⟪(rowVec A) i, x⟫_ℝ) / ‖(rowVec A) i‖ ^ 2) • (rowVec A) i := by rfl

/-- Matrix-vector form of a single Kaczmarz step:
`x + ((b_i - ⟪a_i, x⟫) / ‖a_i‖²) a_i = P_i x + (b_i / ‖a_i‖²) a_i`. -/
theorem kaczmarzStep_eq_matrix_form (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    (kaczmarzStep A) b i x =
      ((kaczmarzRowProj A) i).toEuclideanLin x +
        (b.ofLp i / ‖(rowVec A) i‖ ^ 2) • (rowVec A) i := by
  rw [kaczmarzStep_def, kaczmarzRowProj_toEuclideanLin_apply, sub_div, sub_smul]
  abel

/-- Classical cyclic Kaczmarz iteration sequence starting from `x₀`, sweeping cyclically through
the `m` rows of `A` (requiring `[NeZero m]`). -/
noncomputable def kaczmarzIter [NeZero m] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 => (kaczmarzStep A) b ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩ ((kaczmarzIter A) b x₀ k)

@[simp, grind =]
theorem kaczmarzIter_zero [NeZero m] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    (kaczmarzIter A) b x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem kaczmarzIter_succ [NeZero m] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (kaczmarzIter A) b x₀ (k + 1) =
      (kaczmarzStep A) b ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩ ((kaczmarzIter A) b x₀ k) := by rfl

/-- One full-epoch Kaczmarz–Tanabe step
`y ↦ (I - A_Sᵀ M A) y + A_Sᵀ M b`. -/
noncomputable def kaczmarzTanabeStep (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (1 - (kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A) * A).toEuclideanLin y +
    ((kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A)).toEuclideanLin b

/-- Definitional unfolding of `kaczmarzTanabeStep`. -/
theorem kaczmarzTanabeStep_def (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    (kaczmarzTanabeStep A) b y =
      (1 - (kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A) * A).toEuclideanLin y +
        ((kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A)).toEuclideanLin b := by rfl

/-- The Kaczmarz–Tanabe iterative sequence starting from `y₀`. -/
noncomputable def kaczmarzTanabeIter (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => y₀
  | k + 1 => (kaczmarzTanabeStep A) b ((kaczmarzTanabeIter A) b y₀ k)

@[simp, grind =]
theorem kaczmarzTanabeIter_zero (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) :
    (kaczmarzTanabeIter A) b y₀ 0 = y₀ := by rfl

@[simp, grind =]
theorem kaczmarzTanabeIter_succ (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (kaczmarzTanabeIter A) b y₀ (k + 1) =
      (kaczmarzTanabeStep A) b ((kaczmarzTanabeIter A) b y₀ k) := by rfl

/-- The exact Kaczmarz–Tanabe iteration error `e_k = y_k - P_{N(A)} y₀ - A⁺ b`. -/
noncomputable def kaczmarzTanabeError (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  (kaczmarzTanabeIter A) b y₀ k - (LinearMap.ker A.toEuclideanLin).starProjection y₀ -
    A.pinv.toEuclideanLin b

/-- Definitional unfolding of `kaczmarzTanabeError`. -/
theorem kaczmarzTanabeError_def (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (kaczmarzTanabeError A) b y₀ k =
      (kaczmarzTanabeIter A) b y₀ k - (LinearMap.ker A.toEuclideanLin).starProjection y₀ -
        A.pinv.toEuclideanLin b := by rfl

/-- The perturbed Kaczmarz–Tanabe iteration error `e_k^δ = y_k^δ - P_{N(A)} y₀ - A⁺ b` when the
iteration is driven by a perturbed right-hand side `bδ`. -/
noncomputable def kaczmarzTanabePerturbedError (A : Matrix (Fin m) (Fin n) ℝ)
    (b bδ : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  (kaczmarzTanabeIter A) bδ y₀ k - (LinearMap.ker A.toEuclideanLin).starProjection y₀ -
    A.pinv.toEuclideanLin b

/-- Definitional unfolding of `kaczmarzTanabePerturbedError`. -/
theorem kaczmarzTanabePerturbedError_def (A : Matrix (Fin m) (Fin n) ℝ)
    (b bδ : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (kaczmarzTanabePerturbedError A) b bδ y₀ k =
      (kaczmarzTanabeIter A) bδ y₀ k - (LinearMap.ker A.toEuclideanLin).starProjection y₀ -
        A.pinv.toEuclideanLin b := by rfl

@[simp, grind =]
theorem kaczmarzTanabePerturbedError_self (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (kaczmarzTanabePerturbedError A) b b y₀ k = (kaczmarzTanabeError A) b y₀ k := by rfl

/-- The Kaczmarz–Tanabe residual `r_k = b - A y_k`. -/
noncomputable def kaczmarzTanabeResidual (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin m) :=
  b - A.toEuclideanLin ((kaczmarzTanabeIter A) b y₀ k)

/-- Definitional unfolding of `kaczmarzTanabeResidual`. -/
theorem kaczmarzTanabeResidual_def (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (kaczmarzTanabeResidual A) b y₀ k = b - A.toEuclideanLin ((kaczmarzTanabeIter A) b y₀ k) := by
  rfl

/-- The invariant affine subspace `D_r = P_{N(A)} x₀ + N(A)ᗮ` of vectors sharing the same
null-space projection as `x₀`. -/
noncomputable def kaczmarzAffineSubspace (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x - (LinearMap.ker A.toEuclideanLin).starProjection x₀ ∈
    (LinearMap.ker A.toEuclideanLin)ᗮ}

/-- Definitional unfolding of `kaczmarzAffineSubspace`. -/
theorem kaczmarzAffineSubspace_def (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    (kaczmarzAffineSubspace A) x₀ =
      {x | x - (LinearMap.ker A.toEuclideanLin).starProjection x₀ ∈
        (LinearMap.ker A.toEuclideanLin)ᗮ} := by rfl

@[simp, grind =]
theorem mem_kaczmarzAffineSubspace_iff (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin n)) :
    x ∈ (kaczmarzAffineSubspace A) x₀ ↔
      x - (LinearMap.ker A.toEuclideanLin).starProjection x₀ ∈
        (LinearMap.ker A.toEuclideanLin)ᗮ := Iff.rfl

/-- The initial vector `x₀` belongs to its own invariant affine subspace `D_r`. -/
theorem self_mem_kaczmarzAffineSubspace (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    x₀ ∈ (kaczmarzAffineSubspace A) x₀ :=
  Submodule.sub_starProjection_mem_orthogonal x₀

/-! ### Telescoping identity `I - A_Sᵀ M A = Q` and epoch subsequence bridge -/

private lemma kaczmarzSuffixProd_sub_succ_apply (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin m)
    (r c : Fin n) :
    ((kaczmarzSuffixProd A) (j.1 + 1) - (kaczmarzSuffixProd A) j.1) r c =
      (kaczmarzRowMatrix A) j r * (‖(rowVec A) j‖ ^ 2)⁻¹ * A j c := by
  rw [kaczmarzSuffixProd_eq_qStep_mul, kaczmarzQStep_def, kaczmarzRowProj_def, mul_sub,
    Matrix.mul_one, sub_sub_cancel, mul_smul_comm, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, kaczmarzRowMatrix_apply, kaczmarzQStep_def]
  simp only [vecMulVec_apply, toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct, ofLp_rowVec]
  calc (‖(rowVec A) j‖ ^ 2)⁻¹ * ∑ k : Fin n, (kaczmarzSuffixProd A) (j.1 + 1) r k * (A j k * A j c)
      = (‖(rowVec A) j‖ ^ 2)⁻¹ *
          ((∑ k : Fin n, (kaczmarzSuffixProd A) (j.1 + 1) r k * A j k) * A j c) := by
          rw [Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
    _ = (∑ k : Fin n, (kaczmarzSuffixProd A) (j.1 + 1) r k * A j k) *
          (‖(rowVec A) j‖ ^ 2)⁻¹ * A j c := by ring

/-- Algebraic telescoping identity `I - A_Sᵀ M A = Q` expressing the full-cycle Kaczmarz
iteration matrix `Q` in terms of `A_S`, `M`, and `A`. -/
theorem one_sub_kaczmarzRowMatrix_transpose_mul_scaling_mul (A : Matrix (Fin m) (Fin n) ℝ) :
    1 - (kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A) * A = (kaczmarzIterMatrix A) := by
  have hdiff : 1 - (kaczmarzIterMatrix A) =
      (kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A) * A := by
    ext r c
    have htelescope :
        (1 - (kaczmarzIterMatrix A)) r c =
          ∑ k ∈ Finset.range m,
            ((kaczmarzSuffixProd A) (k + 1) r c - (kaczmarzSuffixProd A) k r c) := by
      rw [Finset.sum_range_sub (fun k ↦ (kaczmarzSuffixProd A) k r c), kaczmarzSuffixProd_self,
        ← kaczmarzIterMatrix_def, Matrix.sub_apply]
    rw [htelescope, ← Fin.sum_univ_eq_sum_range
      (fun k ↦ (kaczmarzSuffixProd A) (k + 1) r c - (kaczmarzSuffixProd A) k r c)]
    simp only [Matrix.mul_apply, transpose_apply, kaczmarzScalingMatrix_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact kaczmarzSuffixProd_sub_succ_apply A j r c
  rw [← hdiff, sub_sub_cancel]

/-- Equivalent form of the Kaczmarz–Tanabe step using the full-cycle matrix `Q`:
`y ↦ Q y + A_Sᵀ M b`. -/
theorem kaczmarzTanabeStep_eq_iterMatrix (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    (kaczmarzTanabeStep A) b y =
      (kaczmarzIterMatrix A).toEuclideanLin y +
        ((kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A)).toEuclideanLin b := by
  rw [kaczmarzTanabeStep_def, one_sub_kaczmarzRowMatrix_transpose_mul_scaling_mul]

/-- One full epoch (`m` single-row steps) of the classical cyclic Kaczmarz iteration equals a single
Kaczmarz–Tanabe step. -/
theorem kaczmarzIter_epoch_eq_kaczmarzTanabeStep [NeZero m] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    (kaczmarzIter A) b x₀ m = (kaczmarzTanabeStep A) b x₀ := by
  let Φ : ℕ → EuclideanSpace ℝ (Fin n) :=
    fun k ↦ ((kaczmarzSuffixProd A) k).toEuclideanLin ((kaczmarzIter A) b x₀ k)
  have hstep : ∀ j : Fin m,
      Φ (j.1 + 1) - Φ j.1 =
        (b.ofLp j / ‖(rowVec A) j‖ ^ 2) • ((kaczmarzQStep A) j).toEuclideanLin ((rowVec A) j) := by
    intro j
    have hmod : (⟨j.1 % m, Nat.mod_lt j.1 (NeZero.pos m)⟩ : Fin m) = j :=
      Fin.ext (Nat.mod_eq_of_lt j.2)
    have hsucc : Φ (j.1 + 1) = Φ j.1 +
        (b.ofLp j / ‖(rowVec A) j‖ ^ 2) • ((kaczmarzQStep A) j).toEuclideanLin ((rowVec A) j) := by
      simp only [Φ, kaczmarzIter_succ, hmod, kaczmarzStep_eq_matrix_form, map_add, map_smul]
      congr 1
      rw [← kaczmarzQStep_def, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
        ← kaczmarzSuffixProd_eq_qStep_mul]
    rw [hsucc, add_sub_cancel_left]
  have hsum : Φ m - Φ 0 =
      ((kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A)).toEuclideanLin b := by
    rw [kaczmarzRowMatrix_transpose_mul_scaling_toEuclideanLin,
      ← Finset.sum_range_sub Φ m, ← Fin.sum_univ_eq_sum_range (fun k ↦ Φ (k + 1) - Φ k)]
    exact Finset.sum_congr rfl fun j _ ↦ hstep j
  have hm : Φ m = (kaczmarzIter A) b x₀ m := by
    simp [Φ, kaczmarzSuffixProd_self]
  have h0 : Φ 0 = (kaczmarzIterMatrix A).toEuclideanLin x₀ := by
    simp [Φ, kaczmarzIterMatrix_def]
  rw [kaczmarzTanabeStep_eq_iterMatrix, ← hm, ← h0, ← hsum, add_sub_cancel]

private lemma kaczmarzIter_add_mul [NeZero m] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) (k r : ℕ) :
    (kaczmarzIter A) b x₀ (k * m + r) = (kaczmarzIter A) b ((kaczmarzIter A) b x₀ (k * m)) r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, kaczmarzIter_succ, kaczmarzIter_succ, ih]
    have hmod : (⟨(k * m + r) % m, Nat.mod_lt _ (NeZero.pos m)⟩ : Fin m) =
        ⟨r % m, Nat.mod_lt _ (NeZero.pos m)⟩ :=
      Fin.ext (Nat.mul_add_mod' k m r)
    rw [hmod]

/-- The epoch subsequence `{x_{k m}}` of the classical cyclic Kaczmarz iteration coincides with the
Kaczmarz–Tanabe sequence `{y_k}`. -/
theorem kaczmarzIter_mul_eq_kaczmarzTanabeIter [NeZero m] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (kaczmarzIter A) b x₀ (k * m) = (kaczmarzTanabeIter A) b x₀ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, kaczmarzIter_add_mul, kaczmarzIter_epoch_eq_kaczmarzTanabeStep, ih,
      kaczmarzTanabeIter_succ]

end Papers.arxiv_2210_02602
