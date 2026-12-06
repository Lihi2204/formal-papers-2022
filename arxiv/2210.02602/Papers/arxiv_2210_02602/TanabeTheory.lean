module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuan-gang Kang, "Convergence rates of the
   Kaczmarz-Tanabe method for linear systems", arXiv:2210.02602 (v1),
   https://arxiv.org/abs/2210.02602. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2210_02602.Defs

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Spectral Contraction, Pseudoinverse Identities, and Kernel Theory for Kaczmarz–Tanabe

This module develops the functional-analytic and spectral foundation for the cyclic Kaczmarz and
Kaczmarz–Tanabe methods for real linear systems `A x = b`, covering fixed-point and strict
contraction properties of the cycle matrix `Q`, the strict operator-norm bound `‖Q̃‖ < 1` on the
row space `R(Aᵀ) = N(A)ᗮ`, exact and rank-qualified Moore–Penrose pseudoinverse identities for
`(I - Q̃)⁻¹ A_Sᵀ M`, affine subspace invariance, single-step cyclic error identities, and the
Kaczmarz–Tanabe error, perturbed error, residual, and positive-semidefinite Gram-kernel theorems,
together with formal counterexamples for the unrestricted source claims.

## Main declarations

- `norm_kaczmarzIterMatrix_toEuclideanLin_eq_iff`,
  `norm_kaczmarzIterMatrix_toEuclideanLin_lt_of_not_mem_ker`,
  `kaczmarzIterMatrix_toEuclideanLin_eq_self_iff`: unconditional fixed-point and strict
  norm-contraction characterizations of `Q` relative to `LinearMap.ker A.toEuclideanLin`.
- `l2_opNorm_kaczmarzIterMatrix_eq_one_of_rank_lt`: `‖Q‖ = 1` when `A.rank < n`.
- `l2_opNorm_kaczmarzTildeMatrix_lt_one`,
  `norm_kaczmarzIterMatrix_le_l2_opNorm_kaczmarzTildeMatrix_mul`,
  `l2_opNorm_kaczmarzTildeMatrix_eq_sSup`: `‖Q̃‖ < 1` and its variational norm
  characterization on `LinearMap.range Aᵀ.toEuclideanLin`.
- `isUnit_one_sub_kaczmarzTildeMatrix`, `one_sub_kaczmarzTildeMatrix_mul_pinv`,
  `inv_one_sub_kaczmarzTildeMatrix_mul_rowMatrix_mul_scaling_mul_rangeProj`,
  `inv_one_sub_kaczmarzTildeMatrix_mul_toEuclideanLin_of_mem_range`,
  `inv_one_sub_kaczmarzTildeMatrix_mul_eq_pinv_of_rank_eq`,
  `exists_inv_one_sub_kaczmarzTildeMatrix_mul_ne_pinv`,
  `inv_one_sub_kaczmarzTildeMatrix_mul_rowMatrix_mul_scaling_mul_self`,
  `isMinNormInverse_inv_one_sub_kaczmarzTildeMatrix_mul`,
  `isReflexiveInverse_inv_one_sub_kaczmarzTildeMatrix_mul`: invertibility of `I - Q̃`, exact
  identity `(I - Q̃)⁻¹ A_Sᵀ M (A A⁺) = A⁺`, full-row-rank equality `(I - Q̃)⁻¹ A_Sᵀ M = A⁺`,
  a `2 × 1` counterexample to unrestricted equality, and the unconditional `{1,2,4}`-inverse
  (reflexive minimum-norm inverse) characterization.
- `kaczmarzStep_mem_kaczmarzAffineSubspace`,
  `kaczmarzIter_mem_kaczmarzAffineSubspace`: invariance of `D_r` under Kaczmarz steps.
- `kaczmarzIter_error_succ`, `norm_kaczmarzStep_error_sq_eq_pinv_factor`,
  `row_mul_kaczmarzRowProj_eq_zero`,
  `exists_kaczmarzRowProj_pinv_norm_lt_pinv_norm`,
  `exists_kaczmarzIter_error_norm_sq_eq_self`,
  `kaczmarzIter_error_sq_eq_pinv_factor`,
  `inv_norm_rowVec_le_norm_errorProj_pinv`,
  `exists_errorProj_pinv_norm_lt_pinv_norm`: single-step error recursion, exact rank-1
  error-projector factor identity, lower bound `‖a_i‖⁻¹ ≤ ‖(a_iᵀ P_e)†‖`, and counterexamples
  to the unprojected and error-projected `‖A†‖` side bounds.
- `kaczmarzIterMatrix_toEuclideanLin_starProjection_ker`,
  `kaczmarzIterMatrix_toEuclideanLin_pinv_of_mem_range`, `kaczmarzTanabeError_succ`,
  `kaczmarzTanabeError_succ_eq_iterMatrix`, `kaczmarzTanabePerturbedError_succ`,
  `kaczmarzTanabeResidual_succ`: Kaczmarz–Tanabe error and residual recurrences.
- `kaczmarzQStep_toEuclideanLin_eq_self_of_mem_ker`,
  `kaczmarzQStep_transpose_toEuclideanLin_eq_self_of_mem_ker`,
  `kaczmarzRowMatrix_toEuclideanLin_eq_zero_of_mem_ker`,
  `kaczmarzIterMatrix_transpose_toEuclideanLin_eq_self_of_mem_ker`,
  `kaczmarzTanabeIter_mem_kaczmarzAffineSubspace`,
  `kaczmarzTanabeError_mem_orthogonal_ker`,
  `kaczmarzTanabePerturbedError_mem_orthogonal_ker`: null-space invariance and orthogonality
  of Kaczmarz–Tanabe errors.
- `inner_half_add_conjTranspose_eq_re`, `inner_half_sub_conjTranspose_eq_I_mul_im`,
  `exists_half_sub_conjTranspose_inner_ne_im`, `inner_skewSymm_self_eq_zero`,
  `kaczmarz_gram_skew_identity`: Hermitian/skew-Hermitian quadratic form identities (with
  the missing imaginary unit counterexample) and the Gram skew decomposition.
- `posSemidef_one_sub_kaczmarzIterMatrix_transpose_mul_self`,
  `ker_one_sub_kaczmarzIterMatrix_transpose_mul_self`,
  `ker_sqrt_one_sub_kaczmarzIterMatrix_transpose_mul_self`: positive semidefiniteness of
  `I - Qᵀ Q` and equality of the null spaces of `A`, `I - Qᵀ Q`, and `(I - Qᵀ Q)^{1/2}`.

## Source correspondence

- `arXiv:2210.02602v1`
  (`Convergence_rates_of_the_Kaczmarz-Tanabe_method_for_linear_systems.tex`):
  - Lemma 1.1 (`L166`): `norm_kaczmarzIterMatrix_toEuclideanLin_eq_iff`,
    `norm_kaczmarzIterMatrix_toEuclideanLin_lt_of_not_mem_ker`,
    `kaczmarzIterMatrix_toEuclideanLin_eq_self_iff`.
  - Lemma 1.2 (`L168`): `l2_opNorm_kaczmarzIterMatrix_eq_one_of_rank_lt`.
  - Theorem 1.3 (`L170`): `l2_opNorm_kaczmarzTildeMatrix_lt_one`,
    `norm_kaczmarzIterMatrix_le_l2_opNorm_kaczmarzTildeMatrix_mul`,
    `l2_opNorm_kaczmarzTildeMatrix_eq_sSup`.
  - Theorem 1.5 (`L183–184`): `isUnit_one_sub_kaczmarzTildeMatrix`,
    `one_sub_kaczmarzTildeMatrix_mul_pinv`,
    `inv_one_sub_kaczmarzTildeMatrix_mul_rowMatrix_mul_scaling_mul_rangeProj`,
    `inv_one_sub_kaczmarzTildeMatrix_mul_toEuclideanLin_of_mem_range`,
    `inv_one_sub_kaczmarzTildeMatrix_mul_eq_pinv_of_rank_eq`,
    `exists_inv_one_sub_kaczmarzTildeMatrix_mul_ne_pinv`,
    `inv_one_sub_kaczmarzTildeMatrix_mul_rowMatrix_mul_scaling_mul_self`,
    `isMinNormInverse_inv_one_sub_kaczmarzTildeMatrix_mul`,
    `isReflexiveInverse_inv_one_sub_kaczmarzTildeMatrix_mul`.
  - Lemma 1.6 (`L188–189`): `kaczmarzStep_mem_kaczmarzAffineSubspace`,
    `kaczmarzIter_mem_kaczmarzAffineSubspace`.
  - Theorem 1.7 (`L191–197`): `kaczmarzIter_error_succ`,
    `norm_kaczmarzStep_error_sq_eq_pinv_factor`,
    `row_mul_kaczmarzRowProj_eq_zero`,
    `exists_kaczmarzRowProj_pinv_norm_lt_pinv_norm`,
    `exists_kaczmarzIter_error_norm_sq_eq_self`,
    `kaczmarzIter_error_sq_eq_pinv_factor`,
    `inv_norm_rowVec_le_norm_errorProj_pinv`,
    `exists_errorProj_pinv_norm_lt_pinv_norm`.
  - Eqs. (9)–(11) (`L217–227`) and Eq. (21) (`L477–479`):
    `kaczmarzIterMatrix_toEuclideanLin_starProjection_ker`,
    `kaczmarzIterMatrix_toEuclideanLin_pinv_of_mem_range`,
    `kaczmarzTanabeError_succ`, `kaczmarzTanabeError_succ_eq_iterMatrix`,
    `kaczmarzTanabePerturbedError_succ`, `kaczmarzTanabeResidual_succ`.
  - Lemma 2.1 (`L229–231`), Corollary 2.2 (`L241–243`), Lemma 2.3 (`L245–246`),
    Corollary 2.4 (`L258–260`): `kaczmarzQStep_toEuclideanLin_eq_self_of_mem_ker`,
    `kaczmarzQStep_transpose_toEuclideanLin_eq_self_of_mem_ker`,
    `kaczmarzRowMatrix_toEuclideanLin_eq_zero_of_mem_ker`,
    `kaczmarzIterMatrix_transpose_toEuclideanLin_eq_self_of_mem_ker`,
    `kaczmarzTanabeIter_mem_kaczmarzAffineSubspace`,
    `kaczmarzTanabeError_mem_orthogonal_ker`,
    `kaczmarzTanabePerturbedError_mem_orthogonal_ker`.
  - Lemma 2.5 (`L262–267`), Corollary 2.6 (`L269–273`), Lemma 2.7 (`L274–279`),
    Theorem 2.8 (`L288–289`): `inner_half_add_conjTranspose_eq_re`,
    `inner_half_sub_conjTranspose_eq_I_mul_im`,
    `exists_half_sub_conjTranspose_inner_ne_im`, `inner_skewSymm_self_eq_zero`,
    `kaczmarz_gram_skew_identity`,
    `posSemidef_one_sub_kaczmarzIterMatrix_transpose_mul_self`,
    `ker_one_sub_kaczmarzIterMatrix_transpose_mul_self`,
    `ker_sqrt_one_sub_kaczmarzIterMatrix_transpose_mul_self`.
-/

public section

namespace Papers.arxiv_2210_02602

open scoped Matrix.Norms.L2Operator InnerProductSpace MatrixOrder

open Matrix

variable {m n : ℕ}

/-! ### Private linear-algebra helpers -/

private lemma toEuclideanLin_mul_apply {p q r : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (N : Matrix (Fin q) (Fin r) ℝ) (x : EuclideanSpace ℝ (Fin r)) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) := by
  ext i
  simp [mulVec_mulVec]

private lemma toEuclideanLin_one_apply {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) :
    (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin x = x := by
  ext i
  simp

private lemma toEuclideanLin_sub_matrix_apply {p q : ℕ} (M N : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) :
    (M - N).toEuclideanLin x = M.toEuclideanLin x - N.toEuclideanLin x := by
  ext i
  simp

private lemma toEuclideanLin_map_sub {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x y : EuclideanSpace ℝ (Fin q)) :
    M.toEuclideanLin (x - y) = M.toEuclideanLin x - M.toEuclideanLin y :=
  map_sub _ x y

private lemma norm_toEuclideanLin_le {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) :
    ‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ :=
  M.l2_opNorm_mulVec x

private lemma inner_transpose_right {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) (y : EuclideanSpace ℝ (Fin p)) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, Mᵀ.toEuclideanLin y⟫_ℝ := by
  rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right]

/-! ### Fixed-point, strict contraction, and reduced cycle norm bounds -/

private lemma kaczmarzRowProj_inner_eq_zero_of_norm_eq (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    {x : EuclideanSpace ℝ (Fin n)} (h : ‖((kaczmarzRowProj A) i).toEuclideanLin x‖ = ‖x‖) :
    ⟪(rowVec A) i, x⟫_ℝ = 0 := by
  by_cases hi : (rowVec A) i = 0
  · rw [hi, inner_zero_left]
  · exact (norm_kaczmarzRowProj_toEuclideanLin_eq_iff hi x).mp h

private lemma kaczmarzSuffixProd_toEuclideanLin_eq_self_of_forall_inner
    (A : Matrix (Fin m) (Fin n) ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i : Fin m, ⟪(rowVec A) i, x⟫_ℝ = 0) (k : ℕ) :
    ((kaczmarzSuffixProd A) k).toEuclideanLin x = x := by
  have haux : ∀ d k, m - k = d → ((kaczmarzSuffixProd A) k).toEuclideanLin x = x := by
    intro d
    induction d with
    | zero =>
      intro k hk
      rw [kaczmarzSuffixProd_of_ge A (Nat.sub_eq_zero_iff_le.mp hk), toEuclideanLin_one_apply]
    | succ d ih =>
      intro k hk
      have hkm : k < m := by omega
      let j : Fin m := ⟨k, hkm⟩
      have hk1 : m - (k + 1) = d := by omega
      change ((kaczmarzSuffixProd A) j.1).toEuclideanLin x = x
      rw [kaczmarzSuffixProd_eq_succ_mul, toEuclideanLin_mul_apply,
        kaczmarzRowProj_toEuclideanLin_eq_self_of_inner_eq_zero A j x (hx j)]
      exact ih (k + 1) hk1
  exact haux (m - k) k rfl

private lemma kaczmarzSuffixProd_transpose_toEuclideanLin_eq_self_of_forall_inner
    (A : Matrix (Fin m) (Fin n) ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i : Fin m, ⟪(rowVec A) i, x⟫_ℝ = 0) (k : ℕ) :
    ((kaczmarzSuffixProd A) k)ᵀ.toEuclideanLin x = x := by
  have haux : ∀ d k, m - k = d → ((kaczmarzSuffixProd A) k)ᵀ.toEuclideanLin x = x := by
    intro d
    induction d with
    | zero =>
      intro k hk
      rw [kaczmarzSuffixProd_of_ge A (Nat.sub_eq_zero_iff_le.mp hk), transpose_one,
        toEuclideanLin_one_apply]
    | succ d ih =>
      intro k hk
      have hkm : k < m := by omega
      let j : Fin m := ⟨k, hkm⟩
      have hk1 : m - (k + 1) = d := by omega
      change ((kaczmarzSuffixProd A) j.1)ᵀ.toEuclideanLin x = x
      rw [kaczmarzSuffixProd_transpose_mul, toEuclideanLin_mul_apply, ih (k + 1) hk1,
        kaczmarzRowProj_toEuclideanLin_eq_self_of_inner_eq_zero A j x (hx j)]
  exact haux (m - k) k rfl

private lemma forall_inner_rowVec_of_norm_kaczmarzSuffixProd_eq (A : Matrix (Fin m) (Fin n) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} :
    ∀ d k, m - k = d → ‖((kaczmarzSuffixProd A) k).toEuclideanLin x‖ = ‖x‖ →
      ∀ i : Fin m, k ≤ i.1 → ⟪(rowVec A) i, x⟫_ℝ = 0 := by
  intro d
  induction d with
  | zero =>
    intro k hk _ i hi
    have hmk : m ≤ k := Nat.sub_eq_zero_iff_le.mp hk
    omega
  | succ d ih =>
    intro k hk hnorm i hi
    have hkm : k < m := by omega
    let j : Fin m := ⟨k, hkm⟩
    have hk1 : m - (k + 1) = d := by omega
    have hnormj : ‖((kaczmarzSuffixProd A) j.1).toEuclideanLin x‖ = ‖x‖ := hnorm
    rw [kaczmarzSuffixProd_eq_succ_mul, toEuclideanLin_mul_apply] at hnormj
    have hle1 : ‖((kaczmarzSuffixProd A) (j.1 + 1)).toEuclideanLin
        (((kaczmarzRowProj A) j).toEuclideanLin x)‖ ≤ ‖((kaczmarzRowProj A) j).toEuclideanLin x‖ :=
      norm_kaczmarzSuffixProd_toEuclideanLin_le A (j.1 + 1) _
    have hle2 : ‖((kaczmarzRowProj A) j).toEuclideanLin x‖ ≤ ‖x‖ :=
      norm_kaczmarzRowProj_toEuclideanLin_le A j x
    have hproj_norm : ‖((kaczmarzRowProj A) j).toEuclideanLin x‖ = ‖x‖ := by linarith
    have hj_inner : ⟪(rowVec A) j, x⟫_ℝ = 0 :=
      kaczmarzRowProj_inner_eq_zero_of_norm_eq A j hproj_norm
    have hj_fix : ((kaczmarzRowProj A) j).toEuclideanLin x = x :=
      kaczmarzRowProj_toEuclideanLin_eq_self_of_inner_eq_zero A j x hj_inner
    have hsuf_norm : ‖((kaczmarzSuffixProd A) (k + 1)).toEuclideanLin x‖ = ‖x‖ := by
      simpa [j, hj_fix] using hnormj
    rcases eq_or_lt_of_le hi with hki | hki
    · have hij : i = j := Fin.ext hki.symm
      rwa [hij]
    · exact ih (k + 1) hk1 hsuf_norm i hki

/-- Unconditionally (without assuming nonzero rows), the full-cycle Kaczmarz matrix `Q`
preserves the Euclidean norm of `x` if and only if `x` lies in `LinearMap.ker A.toEuclideanLin`. -/
theorem norm_kaczmarzIterMatrix_toEuclideanLin_eq_iff (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖(kaczmarzIterMatrix A).toEuclideanLin x‖ = ‖x‖ ↔ x ∈ LinearMap.ker A.toEuclideanLin := by
  rw [mem_ker_toEuclideanLin_iff_forall_inner_rowVec]
  constructor
  · intro h i
    rw [kaczmarzIterMatrix_def] at h
    exact forall_inner_rowVec_of_norm_kaczmarzSuffixProd_eq A m 0 (Nat.sub_zero m) h i
      (Nat.zero_le i.1)
  · intro hx
    rw [kaczmarzIterMatrix_def, kaczmarzSuffixProd_toEuclideanLin_eq_self_of_forall_inner A hx 0]

/-- Unconditionally, the full-cycle Kaczmarz matrix `Q` strictly contracts the Euclidean norm of
every vector outside `LinearMap.ker A.toEuclideanLin`. -/
theorem norm_kaczmarzIterMatrix_toEuclideanLin_lt_of_not_mem_ker (A : Matrix (Fin m) (Fin n) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ LinearMap.ker A.toEuclideanLin) :
    ‖(kaczmarzIterMatrix A).toEuclideanLin x‖ < ‖x‖ :=
  lt_of_le_of_ne ((norm_kaczmarzIterMatrix_toEuclideanLin_le A) x)
    (mt (norm_kaczmarzIterMatrix_toEuclideanLin_eq_iff A x).mp hx)

/-- Unconditionally, `x` is a fixed point of `Q.toEuclideanLin` if and only if `x` lies in
`LinearMap.ker A.toEuclideanLin`. -/
theorem kaczmarzIterMatrix_toEuclideanLin_eq_self_iff (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (kaczmarzIterMatrix A).toEuclideanLin x = x ↔ x ∈ LinearMap.ker A.toEuclideanLin := by
  constructor
  · intro h
    exact (norm_kaczmarzIterMatrix_toEuclideanLin_eq_iff A x).mp (congrArg norm h)
  · intro hx
    rw [mem_ker_toEuclideanLin_iff_forall_inner_rowVec] at hx
    rw [kaczmarzIterMatrix_def, kaczmarzSuffixProd_toEuclideanLin_eq_self_of_forall_inner A hx 0]

/-- If `A.rank < n`, then the full-cycle Kaczmarz matrix `Q` has Euclidean operator norm `1`. -/
theorem l2_opNorm_kaczmarzIterMatrix_eq_one_of_rank_lt {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.rank < n) : ‖(kaczmarzIterMatrix A)‖ = 1 := by
  refine le_antisymm (l2_opNorm_kaczmarzIterMatrix_le_one A) ?_
  have hdim : A.rank + Module.finrank ℝ (LinearMap.ker A.toEuclideanLin) = n := by
    have h := LinearMap.finrank_range_add_finrank_ker A.toEuclideanLin
    rwa [← rank_eq_finrank_range_toEuclideanLin, finrank_euclideanSpace_fin] at h
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker A.toEuclideanLin) := by omega
  have hker_ne : LinearMap.ker A.toEuclideanLin ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨x, hxker, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hfix : (kaczmarzIterMatrix A).toEuclideanLin x = x :=
    (kaczmarzIterMatrix_toEuclideanLin_eq_self_iff A x).mpr hxker
  have hle : ‖(kaczmarzIterMatrix A).toEuclideanLin x‖ ≤ ‖(kaczmarzIterMatrix A)‖ * ‖x‖ :=
    norm_toEuclideanLin_le (kaczmarzIterMatrix A) x
  rw [hfix] at hle
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  exact (le_mul_iff_one_le_left hxnorm).mp hle

private lemma kaczmarzTildeMatrix_toEuclideanLin_apply (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (kaczmarzTildeMatrix A).toEuclideanLin x =
      (kaczmarzIterMatrix A).toEuclideanLin
        ((LinearMap.ker A.toEuclideanLin)ᗮ.starProjection x) := by
  rw [kaczmarzTildeMatrix_def, toEuclideanLin_mul_apply, pinv_mul_toEuclideanLin_eq_starProjection]

/-- The reduced Kaczmarz cycle matrix `Q̃ = Q (A⁺ A)` has Euclidean operator norm strictly less than
`1`. -/
theorem l2_opNorm_kaczmarzTildeMatrix_lt_one (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖(kaczmarzTildeMatrix A)‖ < 1 := by
  by_cases hn : Nonempty (Fin n)
  · obtain ⟨v, hv, _, hnorm⟩ :=
      exists_unit_eigenvector_conjTranspose_mul_self (kaczmarzTildeMatrix A)
    let p : EuclideanSpace ℝ (Fin n) := (LinearMap.ker A.toEuclideanLin)ᗮ.starProjection v
    have hp_mem : p ∈ (LinearMap.ker A.toEuclideanLin)ᗮ := Submodule.starProjection_apply_mem _ _
    have hp_le : ‖p‖ ≤ 1 := by
      simpa [p, hv] using Submodule.norm_starProjection_apply_le (LinearMap.ker A.toEuclideanLin)ᗮ v
    have hQp : ‖(kaczmarzTildeMatrix A)‖ = ‖(kaczmarzIterMatrix A).toEuclideanLin p‖ := by
      rw [← hnorm, kaczmarzTildeMatrix_toEuclideanLin_apply]
    rw [hQp]
    by_cases hp0 : p = 0
    · simp [hp0]
    · have hp_not_ker : p ∉ LinearMap.ker A.toEuclideanLin := by
        intro hker
        have hbot : p ∈ LinearMap.ker A.toEuclideanLin ⊓ (LinearMap.ker A.toEuclideanLin)ᗮ :=
          ⟨hker, hp_mem⟩
        rw [Submodule.inf_orthogonal_eq_bot] at hbot
        exact hp0 (by rwa [Submodule.mem_bot] at hbot)
      exact (norm_kaczmarzIterMatrix_toEuclideanLin_lt_of_not_mem_ker A hp_not_ker).trans_le hp_le
  · have : IsEmpty (Fin n) := not_nonempty_iff.mp hn
    have hzero : (kaczmarzTildeMatrix A) = 0 := Subsingleton.elim _ _
    simp [hzero]

/-- On the row space `LinearMap.range Aᵀ.toEuclideanLin`, `Q` is bounded by `‖Q̃‖ * ‖x‖`. -/
theorem norm_kaczmarzIterMatrix_le_l2_opNorm_kaczmarzTildeMatrix_mul (A : Matrix (Fin m) (Fin n) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ LinearMap.range Aᵀ.toEuclideanLin) :
    ‖(kaczmarzIterMatrix A).toEuclideanLin x‖ ≤ ‖(kaczmarzTildeMatrix A)‖ * ‖x‖ := by
  rw [range_transpose_eq_orthogonal_ker] at hx
  have hfix : (LinearMap.ker A.toEuclideanLin)ᗮ.starProjection x = x :=
    Submodule.starProjection_eq_self_iff.mpr hx
  have heq : (kaczmarzIterMatrix A).toEuclideanLin x =
      (kaczmarzTildeMatrix A).toEuclideanLin x := by
    rw [kaczmarzTildeMatrix_toEuclideanLin_apply, hfix]
  rw [heq]
  exact norm_toEuclideanLin_le (kaczmarzTildeMatrix A) x

/-- When `A ≠ 0`, `‖Q̃‖` equals the supremum of `‖Q x‖` over unit vectors `x` in the row space
`LinearMap.range Aᵀ.toEuclideanLin`. -/
theorem l2_opNorm_kaczmarzTildeMatrix_eq_sSup {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) :
    ‖(kaczmarzTildeMatrix A)‖ =
      sSup {r : ℝ | ∃ x ∈ LinearMap.range Aᵀ.toEuclideanLin,
        ‖x‖ = 1 ∧ r = ‖(kaczmarzIterMatrix A).toEuclideanLin x‖} := by
  let S : Set ℝ := {r : ℝ | ∃ x ∈ LinearMap.range Aᵀ.toEuclideanLin,
    ‖x‖ = 1 ∧ r = ‖(kaczmarzIterMatrix A).toEuclideanLin x‖}
  have hn : Nonempty (Fin n) := by
    by_contra hn'
    have : IsEmpty (Fin n) := not_nonempty_iff.mp hn'
    exact hA (ext fun _ j ↦ False.elim (IsEmpty.false j))
  have hrange_ne : LinearMap.range Aᵀ.toEuclideanLin ≠ ⊥ := by
    intro hbot
    apply hA
    have h0 : Aᵀ.toEuclideanLin = 0 := LinearMap.range_eq_bot.mp hbot
    have hA' : Aᵀ = 0 := toEuclideanLin.injective (by simpa using h0)
    rw [← transpose_transpose A, hA', transpose_zero]
  obtain ⟨y, hy_range, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hrange_ne
  let x₀ : EuclideanSpace ℝ (Fin n) := (‖y‖⁻¹) • y
  have hx₀_range : x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin := Submodule.smul_mem _ _ hy_range
  have hx₀_norm : ‖x₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]
  have hS_ne : S.Nonempty := ⟨_, x₀, hx₀_range, hx₀_norm, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨‖(kaczmarzTildeMatrix A)‖, ?_⟩
    rintro r ⟨x, hx_range, hx_norm, rfl⟩
    simpa [hx_norm] using norm_kaczmarzIterMatrix_le_l2_opNorm_kaczmarzTildeMatrix_mul A hx_range
  refine le_antisymm ?_ (csSup_le hS_ne fun r ⟨x, hx_range, hx_norm, hr⟩ ↦ by
    rw [hr]
    simpa [hx_norm] using norm_kaczmarzIterMatrix_le_l2_opNorm_kaczmarzTildeMatrix_mul A hx_range)
  obtain ⟨v, hv, _, hnorm⟩ := exists_unit_eigenvector_conjTranspose_mul_self (kaczmarzTildeMatrix A)
  let p : EuclideanSpace ℝ (Fin n) := (LinearMap.ker A.toEuclideanLin)ᗮ.starProjection v
  have hp_mem : p ∈ LinearMap.range Aᵀ.toEuclideanLin := by
    rw [range_transpose_eq_orthogonal_ker]
    exact Submodule.starProjection_apply_mem _ _
  have hp_le : ‖p‖ ≤ 1 := by
    simpa [p, hv] using Submodule.norm_starProjection_apply_le (LinearMap.ker A.toEuclideanLin)ᗮ v
  have hQp : ‖(kaczmarzTildeMatrix A)‖ = ‖(kaczmarzIterMatrix A).toEuclideanLin p‖ := by
    rw [← hnorm, kaczmarzTildeMatrix_toEuclideanLin_apply]
  rw [hQp]
  by_cases hp0 : p = 0
  · rw [hp0, map_zero, norm_zero]
    exact (norm_nonneg _).trans (le_csSup hS_bdd ⟨x₀, hx₀_range, hx₀_norm, rfl⟩)
  · let u : EuclideanSpace ℝ (Fin n) := (‖p‖⁻¹) • p
    have hu_range : u ∈ LinearMap.range Aᵀ.toEuclideanLin := Submodule.smul_mem _ _ hp_mem
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg p)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp0)]
    have hu_mem : ‖(kaczmarzIterMatrix A).toEuclideanLin u‖ ∈ S := ⟨u, hu_range, hu_norm, rfl⟩
    have hpu : p = ‖p‖ • u := by
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp0), one_smul]
    calc ‖(kaczmarzIterMatrix A).toEuclideanLin p‖
        = ‖p‖ * ‖(kaczmarzIterMatrix A).toEuclideanLin u‖ := by
          nth_rw 1 [hpu]
          rw [map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg p)]
      _ ≤ 1 * ‖(kaczmarzIterMatrix A).toEuclideanLin u‖ :=
          mul_le_mul_of_nonneg_right hp_le (norm_nonneg _)
      _ = ‖(kaczmarzIterMatrix A).toEuclideanLin u‖ := one_mul _
      _ ≤ sSup S := le_csSup hS_bdd hu_mem

/-! ### Exact pseudoinverse identities, full-row-rank specialization, and counterexample -/

/-- Since `‖Q̃‖ < 1`, the matrix `1 - Q̃` is invertible. -/
theorem isUnit_one_sub_kaczmarzTildeMatrix (A : Matrix (Fin m) (Fin n) ℝ) :
    IsUnit (1 - (kaczmarzTildeMatrix A)) := by
  rw [← mulVec_injective_iff_isUnit]
  intro x y hxy
  have hdiff : (1 - (kaczmarzTildeMatrix A)) *ᵥ (x - y) = 0 := by
    rw [mulVec_sub, hxy, sub_self]
  let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (x - y)
  have hz0 : (1 - (kaczmarzTildeMatrix A)).toEuclideanLin z = 0 := by
    apply WithLp.ofLp_injective 2
    rw [toLpLin_apply]
    exact hdiff
  have hfix : (kaczmarzTildeMatrix A).toEuclideanLin z = z := by
    rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply] at hz0
    exact (sub_eq_zero.mp hz0).symm
  have hle : ‖z‖ ≤ ‖(kaczmarzTildeMatrix A)‖ * ‖z‖ := by
    nth_rw 1 [← hfix]
    exact norm_toEuclideanLin_le (kaczmarzTildeMatrix A) z
  have hlt : ‖(kaczmarzTildeMatrix A)‖ < 1 := l2_opNorm_kaczmarzTildeMatrix_lt_one A
  have hznorm : ‖z‖ = 0 := by nlinarith [norm_nonneg z]
  have hz_eq : z = 0 := norm_eq_zero.mp hznorm
  have hxy0 : x - y = 0 := congrArg WithLp.ofLp hz_eq
  exact sub_eq_zero.mp hxy0

/-- Exact matrix identity `(1 - Q̃) A⁺ = A_Sᵀ M (A A⁺)`. -/
theorem one_sub_kaczmarzTildeMatrix_mul_pinv (A : Matrix (Fin m) (Fin n) ℝ) :
    (1 - (kaczmarzTildeMatrix A)) * A.pinv =
      (kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A) * (A * A.pinv) := by
  calc (1 - (kaczmarzTildeMatrix A)) * A.pinv
      = A.pinv - (kaczmarzIterMatrix A) * (A.pinv * A * A.pinv) := by
          rw [kaczmarzTildeMatrix_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    _ = (1 - (kaczmarzIterMatrix A)) * A.pinv := by
          rw [pinv_mul_self_mul_pinv, Matrix.sub_mul, Matrix.one_mul]
    _ = ((kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A) * A) * A.pinv := by
          rw [← one_sub_kaczmarzRowMatrix_transpose_mul_scaling_mul A, sub_sub_cancel]
    _ = (kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A) * (A * A.pinv) := by
          simp only [Matrix.mul_assoc]

/-- Exact pseudoinverse factorization `(1 - Q̃)⁻¹ A_Sᵀ M (A A⁺) = A⁺`. -/
theorem inv_one_sub_kaczmarzTildeMatrix_mul_rowMatrix_mul_scaling_mul_rangeProj
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (1 - (kaczmarzTildeMatrix A))⁻¹ * (kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A) *
        (A * A.pinv) =
      A.pinv := by
  have hdet : IsUnit (1 - (kaczmarzTildeMatrix A)).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_one_sub_kaczmarzTildeMatrix A)
  calc (1 - (kaczmarzTildeMatrix A))⁻¹ * (kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A) *
          (A * A.pinv)
      = (1 - (kaczmarzTildeMatrix A))⁻¹ *
          ((kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A) * (A * A.pinv)) := by
          simp only [Matrix.mul_assoc]
    _ = (1 - (kaczmarzTildeMatrix A))⁻¹ * ((1 - (kaczmarzTildeMatrix A)) * A.pinv) := by
          rw [← one_sub_kaczmarzTildeMatrix_mul_pinv]
    _ = ((1 - (kaczmarzTildeMatrix A))⁻¹ * (1 - (kaczmarzTildeMatrix A))) * A.pinv := by
          rw [Matrix.mul_assoc]
    _ = A.pinv := by
          rw [nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- On `LinearMap.range A.toEuclideanLin`, `(1 - Q̃)⁻¹ A_Sᵀ M` agrees with `A⁺`. -/
theorem inv_one_sub_kaczmarzTildeMatrix_mul_toEuclideanLin_of_mem_range
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hb : b ∈ LinearMap.range A.toEuclideanLin) :
    ((1 - (kaczmarzTildeMatrix A))⁻¹ * (kaczmarzRowMatrix A)ᵀ *
        (kaczmarzScalingMatrix A)).toEuclideanLin b =
      A.pinv.toEuclideanLin b := by
  have hproj : (A * A.pinv).toEuclideanLin b = b := by
    rw [toEuclideanLin_mul_apply]
    exact mul_pinv_toEuclideanLin_eq_of_mem_range hb
  calc ((1 - (kaczmarzTildeMatrix A))⁻¹ * (kaczmarzRowMatrix A)ᵀ *
          (kaczmarzScalingMatrix A)).toEuclideanLin b
      = ((1 - (kaczmarzTildeMatrix A))⁻¹ * (kaczmarzRowMatrix A)ᵀ *
          (kaczmarzScalingMatrix A)).toEuclideanLin ((A * A.pinv).toEuclideanLin b) := by
          rw [hproj]
    _ = ((1 - (kaczmarzTildeMatrix A))⁻¹ * (kaczmarzRowMatrix A)ᵀ *
          (kaczmarzScalingMatrix A) * (A * A.pinv)).toEuclideanLin b := by
          rw [← toEuclideanLin_mul_apply]
    _ = A.pinv.toEuclideanLin b := by
          rw [inv_one_sub_kaczmarzTildeMatrix_mul_rowMatrix_mul_scaling_mul_rangeProj]

/-- When `A` has full row rank (`A.rank = m`), `(1 - Q̃)⁻¹ A_Sᵀ M = A⁺` unconditionally. -/
theorem inv_one_sub_kaczmarzTildeMatrix_mul_eq_pinv_of_rank_eq
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.rank = m) :
    (1 - (kaczmarzTildeMatrix A))⁻¹ * (kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A) =
      A.pinv := by
  have hcard : A.rank = Fintype.card (Fin m) := by simpa using hA
  have hunit : IsUnit (A * Aᴴ) := (isUnit_self_mul_conjTranspose_iff_rank_eq_card A).mpr hcard
  have hinj : Function.Injective A.vecMul :=
    (isUnit_self_mul_conjTranspose_iff_vecMul_injective A).mp hunit
  have hpinv : A.pinv = Aᴴ * (A * Aᴴ)⁻¹ := pinv_eq_of_vecMul_injective hinj
  have hmul : A * A.pinv = 1 := by
    rw [hpinv, ← Matrix.mul_assoc,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hunit)]
  simpa [hmul, Matrix.mul_one] using
    inv_one_sub_kaczmarzTildeMatrix_mul_rowMatrix_mul_scaling_mul_rangeProj A

/-- Counterexample showing `(1 - Q̃)⁻¹ A_Sᵀ M ≠ A⁺` can occur even when `HasNonzeroRows A`, on a
rank-deficient `2 × 1` matrix. -/
theorem exists_inv_one_sub_kaczmarzTildeMatrix_mul_ne_pinv :
    ∃ A : Matrix (Fin 2) (Fin 1) ℝ, (HasNonzeroRows A) ∧
      (1 - (kaczmarzTildeMatrix A))⁻¹ * (kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A) ≠
        A.pinv := by
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![1]]
  refine ⟨A, ?_, ?_⟩
  · rw [hasNonzeroRows_iff]
    intro i hi
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hi
    fin_cases i <;> simp [A] at h0
  · have hnorm : ∀ i : Fin 2, ‖(rowVec A) i‖ ^ 2 = 1 := by
      intro i
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      fin_cases i <;> simp [A]
    have hP0 : (kaczmarzRowProj A) 0 = 0 := by
      ext r c
      fin_cases r; fin_cases c
      simp [kaczmarzRowProj_def, hnorm 0, vecMulVec_apply, A]
    have hP1 : (kaczmarzRowProj A) 1 = 0 := by
      ext r c
      fin_cases r; fin_cases c
      simp [kaczmarzRowProj_def, hnorm 1, vecMulVec_apply, A]
    have hQ0 : (kaczmarzQStep A) 0 = 0 := by
      rw [kaczmarzQStep_def]
      change (kaczmarzSuffixProd A) (0 + 1) = 0
      have h1 : (kaczmarzSuffixProd A) (1 : Fin 2).1 =
          (kaczmarzSuffixProd A) ((1 : Fin 2).1 + 1) * (kaczmarzRowProj A) 1 :=
        kaczmarzSuffixProd_eq_succ_mul A 1
      simpa [hP1] using h1
    have hQ1 : (kaczmarzQStep A) 1 = 1 := kaczmarzQStep_last A rfl
    have hQ : (kaczmarzIterMatrix A) = 0 := by
      rw [kaczmarzIterMatrix_def]
      have h0 : (kaczmarzSuffixProd A) (0 : Fin 2).1 =
          (kaczmarzQStep A) 0 * (kaczmarzRowProj A) 0 :=
        kaczmarzSuffixProd_eq_qStep_mul A 0
      simpa [hQ0, hP0] using h0
    have hQtilde : (kaczmarzTildeMatrix A) = 0 := by
      rw [kaczmarzTildeMatrix_def, hQ, Matrix.zero_mul]
    have hG : IsMoorePenroseInverse A (Matrix.of ![![(1 / 2 : ℝ), 1 / 2]]) := by
      rw [isMoorePenroseInverse_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, A] <;> norm_num
      · ext i j
        fin_cases i; fin_cases j <;> simp [Matrix.mul_apply, A] <;> norm_num
      · refine IsHermitian.ext fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, A]
      · refine IsHermitian.ext fun i j ↦ ?_
        fin_cases i; fin_cases j
        simp [Matrix.mul_apply, Fin.sum_univ_two, A]
    have hpinv : A.pinv = Matrix.of ![![(1 / 2 : ℝ), 1 / 2]] :=
      (eq_pinv_iff_isMoorePenroseInverse.mpr hG).symm
    intro heq
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 2) ℝ ↦ M 0 0) heq
    have hM00 : (kaczmarzScalingMatrix A) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hnorm]
    have hAS00 : (kaczmarzRowMatrix A) 0 0 = 0 := by
      simp [hQ0]
    have hAS10 : (kaczmarzRowMatrix A) 1 0 = 1 := by
      simp [hQ1, A]
    rw [hQtilde, sub_zero, inv_one, Matrix.one_mul, hM00, Matrix.mul_one, hpinv] at h00
    simp only [transpose_apply, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_fin_one] at h00
    rw [hAS00] at h00
    norm_num at h00

/-- Exact right-multiplication identity `(1 - Q̃)⁻¹ A_Sᵀ M A = A⁺ A`. -/
theorem inv_one_sub_kaczmarzTildeMatrix_mul_rowMatrix_mul_scaling_mul_self
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (1 - kaczmarzTildeMatrix A)⁻¹ * (kaczmarzRowMatrix A)ᵀ * kaczmarzScalingMatrix A * A =
      A.pinv * A := by
  calc (1 - kaczmarzTildeMatrix A)⁻¹ * (kaczmarzRowMatrix A)ᵀ * kaczmarzScalingMatrix A * A
      = (1 - kaczmarzTildeMatrix A)⁻¹ * (kaczmarzRowMatrix A)ᵀ * kaczmarzScalingMatrix A *
          (A * A.pinv * A) := by
          rw [mul_pinv_mul_self]
    _ = ((1 - kaczmarzTildeMatrix A)⁻¹ * (kaczmarzRowMatrix A)ᵀ * kaczmarzScalingMatrix A *
          (A * A.pinv)) * A := by
          simp only [Matrix.mul_assoc]
    _ = A.pinv * A := by
          rw [inv_one_sub_kaczmarzTildeMatrix_mul_rowMatrix_mul_scaling_mul_rangeProj]

/-- Unconditionally, `(1 - Q̃)⁻¹ A_Sᵀ M` is a minimum-norm (`{1,4}`) generalized inverse of `A`. -/
theorem isMinNormInverse_inv_one_sub_kaczmarzTildeMatrix_mul (A : Matrix (Fin m) (Fin n) ℝ) :
    IsMinNormInverse A
      ((1 - kaczmarzTildeMatrix A)⁻¹ * (kaczmarzRowMatrix A)ᵀ * kaczmarzScalingMatrix A) := by
  rw [isMinNormInverse_iff]
  have hGA :
      (1 - kaczmarzTildeMatrix A)⁻¹ * (kaczmarzRowMatrix A)ᵀ * kaczmarzScalingMatrix A * A =
        A.pinv * A :=
    inv_one_sub_kaczmarzTildeMatrix_mul_rowMatrix_mul_scaling_mul_self A
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_assoc, hGA, ← Matrix.mul_assoc, mul_pinv_mul_self]
  · rw [hGA]
    exact isHermitian_pinv_mul A

private lemma pinv_mul_self_mul_eq_of_range_subset {k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin k) ℝ)
    (hB : ∀ y : EuclideanSpace ℝ (Fin k),
      B.toEuclideanLin y ∈ (LinearMap.ker A.toEuclideanLin)ᗮ) :
    A.pinv * A * B = B := by
  apply toEuclideanLin.injective
  apply LinearMap.ext
  intro y
  rw [toEuclideanLin_mul_apply, pinv_mul_toEuclideanLin_eq_starProjection,
    Submodule.starProjection_eq_self_iff.mpr (hB y)]

/-- Unconditionally, `(1 - Q̃)⁻¹ A_Sᵀ M` is a reflexive (`{1,2}`) generalized inverse of `A`. -/
theorem isReflexiveInverse_inv_one_sub_kaczmarzTildeMatrix_mul (A : Matrix (Fin m) (Fin n) ℝ) :
    IsReflexiveInverse A
      ((1 - kaczmarzTildeMatrix A)⁻¹ * (kaczmarzRowMatrix A)ᵀ * kaczmarzScalingMatrix A) := by
  let G : Matrix (Fin n) (Fin m) ℝ :=
    (1 - kaczmarzTildeMatrix A)⁻¹ * (kaczmarzRowMatrix A)ᵀ * kaczmarzScalingMatrix A
  have hGA : G * A = A.pinv * A :=
    inv_one_sub_kaczmarzTildeMatrix_mul_rowMatrix_mul_scaling_mul_self A
  have hdet : IsUnit (1 - kaczmarzTildeMatrix A).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_one_sub_kaczmarzTildeMatrix A)
  have hPA_Qtilde : A.pinv * A * kaczmarzTildeMatrix A = kaczmarzTildeMatrix A := by
    refine pinv_mul_self_mul_eq_of_range_subset A (kaczmarzTildeMatrix A) fun y ↦ ?_
    rw [Submodule.mem_orthogonal]
    intro z hz
    rw [real_inner_comm, kaczmarzTildeMatrix_toEuclideanLin_apply, inner_transpose_right]
    have hz_inner := (mem_ker_toEuclideanLin_iff_forall_inner_rowVec A z).mp hz
    rw [kaczmarzIterMatrix_def,
      kaczmarzSuffixProd_transpose_toEuclideanLin_eq_self_of_forall_inner A hz_inner 0,
      real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp (Submodule.starProjection_apply_mem _ _) z hz
  have hQtilde_PA : kaczmarzTildeMatrix A * (A.pinv * A) = kaczmarzTildeMatrix A := by
    rw [kaczmarzTildeMatrix_def]
    calc kaczmarzIterMatrix A * (A.pinv * A) * (A.pinv * A)
        = kaczmarzIterMatrix A * ((A.pinv * A * A.pinv) * A) := by
            simp only [Matrix.mul_assoc]
      _ = kaczmarzIterMatrix A * (A.pinv * A) := by
            rw [pinv_mul_self_mul_pinv]
  have hcomm :
      (1 - kaczmarzTildeMatrix A) * (A.pinv * A) = (A.pinv * A) * (1 - kaczmarzTildeMatrix A) := by
    rw [Matrix.sub_mul, Matrix.one_mul, hQtilde_PA, Matrix.mul_sub, Matrix.mul_one, hPA_Qtilde]
  have hPA_AS : A.pinv * A * (kaczmarzRowMatrix A)ᵀ = (kaczmarzRowMatrix A)ᵀ := by
    refine pinv_mul_self_mul_eq_of_range_subset A (kaczmarzRowMatrix A)ᵀ fun y ↦ ?_
    rw [Submodule.mem_orthogonal]
    intro z hz
    rw [real_inner_comm, inner_transpose_right, transpose_transpose]
    have hz_inner := (mem_ker_toEuclideanLin_iff_forall_inner_rowVec A z).mp hz
    have hASz : (kaczmarzRowMatrix A).toEuclideanLin z = 0 := by
      ext i
      rw [← inner_rowVec_eq_toEuclideanLin, kaczmarzRowMatrix_rowVec, inner_transpose_right,
        kaczmarzQStep_def,
        kaczmarzSuffixProd_transpose_toEuclideanLin_eq_self_of_forall_inner A hz_inner (i.1 + 1),
        hz_inner i]
      rfl
    rw [hASz, inner_zero_right]
  have h1G :
      (1 - kaczmarzTildeMatrix A) * G = (kaczmarzRowMatrix A)ᵀ * kaczmarzScalingMatrix A := by
    dsimp only [G]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul]
  rw [isReflexiveInverse_iff]
  refine ⟨?_, ?_⟩
  · change A * G * A = A
    rw [Matrix.mul_assoc, hGA, ← Matrix.mul_assoc, mul_pinv_mul_self]
  · change G * A * G = G
    rw [hGA]
    calc A.pinv * A * G
        = ((1 - kaczmarzTildeMatrix A)⁻¹ * (1 - kaczmarzTildeMatrix A)) * (A.pinv * A * G) := by
            rw [nonsing_inv_mul _ hdet, Matrix.one_mul]
      _ = (1 - kaczmarzTildeMatrix A)⁻¹ * ((1 - kaczmarzTildeMatrix A) * (A.pinv * A) * G) := by
            simp only [Matrix.mul_assoc]
      _ = (1 - kaczmarzTildeMatrix A)⁻¹ * ((A.pinv * A) * (1 - kaczmarzTildeMatrix A) * G) := by
            rw [hcomm]
      _ = (1 - kaczmarzTildeMatrix A)⁻¹ *
            ((A.pinv * A) * ((kaczmarzRowMatrix A)ᵀ * kaczmarzScalingMatrix A)) := by
            rw [Matrix.mul_assoc (A.pinv * A), h1G]
      _ = (1 - kaczmarzTildeMatrix A)⁻¹ * ((kaczmarzRowMatrix A)ᵀ * kaczmarzScalingMatrix A) := by
            rw [← Matrix.mul_assoc (A.pinv * A), hPA_AS]
      _ = G := by
            simp only [G, Matrix.mul_assoc]

/-! ### Invariant affine subspace and single-step cyclic error identities -/

private lemma rowVec_mem_orthogonal_ker (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    (rowVec A) i ∈ (LinearMap.ker A.toEuclideanLin)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro z hz
  rw [mem_ker_toEuclideanLin_iff_forall_inner_rowVec] at hz
  rw [real_inner_comm]
  exact hz i

/-- A single Kaczmarz update preserves the affine subspace `D_r = P_{N(A)} x₀ + N(A)ᗮ`. -/
theorem kaczmarzStep_mem_kaczmarzAffineSubspace {A : Matrix (Fin m) (Fin n) ℝ}
    {x₀ x : EuclideanSpace ℝ (Fin n)} (b : EuclideanSpace ℝ (Fin m)) (i : Fin m)
    (hx : x ∈ (kaczmarzAffineSubspace A) x₀) :
    (kaczmarzStep A) b i x ∈ (kaczmarzAffineSubspace A) x₀ := by
  rw [mem_kaczmarzAffineSubspace_iff] at hx ⊢
  rw [kaczmarzStep_def, add_sub_right_comm]
  exact Submodule.add_mem _ hx (Submodule.smul_mem _ _ (rowVec_mem_orthogonal_ker A i))

/-- Every iterate of the classical cyclic Kaczmarz method lies in `D_r = P_{N(A)} x₀ + N(A)ᗮ`. -/
theorem kaczmarzIter_mem_kaczmarzAffineSubspace [NeZero m] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (kaczmarzIter A) b x₀ k ∈ (kaczmarzAffineSubspace A) x₀ := by
  induction k with
  | zero =>
    rw [kaczmarzIter_zero]
    exact (self_mem_kaczmarzAffineSubspace A) x₀
  | succ k ih =>
    rw [kaczmarzIter_succ]
    exact kaczmarzStep_mem_kaczmarzAffineSubspace b _ ih

/-- For consistent systems `b ∈ LinearMap.range A.toEuclideanLin`, the single-step cyclic
Kaczmarz error `e_k = x_k - P_{N(A)} x₀ - A⁺ b` satisfies `e_{k+1} = P_i e_k` and the exact
Pythagorean descent identity `‖e_{k+1}‖² = ‖e_k‖² - ⟪a_i, e_k⟫² / ‖a_i‖² ≤ ‖e_k‖²`. -/
theorem kaczmarzIter_error_succ [NeZero m] (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} (hb : b ∈ LinearMap.range A.toEuclideanLin)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let e := fun j ↦
      (kaczmarzIter A) b x₀ j - (LinearMap.ker A.toEuclideanLin).starProjection x₀ -
        A.pinv.toEuclideanLin b
    let i : Fin m := ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩
    e (k + 1) = ((kaczmarzRowProj A) i).toEuclideanLin (e k) ∧
      ‖e (k + 1)‖ ^ 2 = ‖e k‖ ^ 2 - ⟪(rowVec A) i, e k⟫_ℝ ^ 2 / ‖(rowVec A) i‖ ^ 2 ∧
      ‖e (k + 1)‖ ^ 2 ≤ ‖e k‖ ^ 2 := by
  intro e i
  have hker : ⟪(rowVec A) i, (LinearMap.ker A.toEuclideanLin).starProjection x₀⟫_ℝ = 0 :=
    (mem_ker_toEuclideanLin_iff_forall_inner_rowVec A _).mp
      (Submodule.starProjection_apply_mem _ _) i
  have hpinv : ⟪(rowVec A) i, A.pinv.toEuclideanLin b⟫_ℝ = b.ofLp i := by
    rw [inner_rowVec_eq_toEuclideanLin, mul_pinv_toEuclideanLin_eq_of_mem_range hb]
  have hstep : e (k + 1) = ((kaczmarzRowProj A) i).toEuclideanLin (e k) := by
    have hcoeff :
        b.ofLp i - ⟪(rowVec A) i, (kaczmarzIter A) b x₀ k⟫_ℝ = -⟪(rowVec A) i, e k⟫_ℝ := by
      simp only [e, inner_sub_right, hker, hpinv]
      ring
    dsimp only [e]
    rw [kaczmarzIter_succ]
    change (kaczmarzStep A) b i ((kaczmarzIter A) b x₀ k) -
        (LinearMap.ker A.toEuclideanLin).starProjection x₀ - A.pinv.toEuclideanLin b =
      ((kaczmarzRowProj A) i).toEuclideanLin (e k)
    rw [kaczmarzStep_def, kaczmarzRowProj_toEuclideanLin_apply, hcoeff, neg_div, neg_smul]
    dsimp only [e]
    abel
  refine ⟨hstep, ?_, ?_⟩
  · rw [hstep, norm_kaczmarzRowProj_toEuclideanLin_sq]
  · rw [hstep, norm_kaczmarzRowProj_toEuclideanLin_sq]
    have hnn : 0 ≤ ⟪(rowVec A) i, e k⟫_ℝ ^ 2 / ‖(rowVec A) i‖ ^ 2 := by positivity
    linarith

/-- Exact single-step pseudoinverse factor identity with the rank-1 error projector
`P_e = (‖e_k‖²)⁻¹ e_k e_kᵀ` when `e_k ≠ 0` and `⟪a_i, e_k⟫ ≠ 0`. -/
theorem norm_kaczmarzStep_error_sq_eq_pinv_factor (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    {ek : EuclideanSpace ℝ (Fin n)} (hek : ek ≠ 0) (hinner : ⟪(rowVec A) i, ek⟫_ℝ ≠ 0) :
    let P_e : Matrix (Fin n) (Fin n) ℝ :=
      (‖ek‖ ^ 2)⁻¹ • Matrix.vecMulVec ek.ofLp ek.ofLp
    let R_row : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ j ↦ A i j
    ‖(R_row * P_e).pinv‖ = ‖ek‖ / |⟪(rowVec A) i, ek⟫_ℝ| ∧
      ‖((kaczmarzRowProj A) i).toEuclideanLin ek‖ ^ 2 =
        (1 - (‖(rowVec A) i‖ ^ 2 * ‖(R_row * P_e).pinv‖ ^ 2)⁻¹) * ‖ek‖ ^ 2 := by
  intro P_e R_row
  set α : ℝ := ⟪(rowVec A) i, ek⟫_ℝ
  set s2 : ℝ := ‖ek‖ ^ 2
  have hs2_ne : s2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hek)
  have hrow_ne : (rowVec A) i ≠ 0 := by
    intro h0
    apply hinner
    dsimp only [α]
    rw [h0, inner_zero_left]
  have hrow_sq_ne : ‖(rowVec A) i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hrow_ne)
  have hdot_ek : ∑ j : Fin n, ek.ofLp j * ek.ofLp j = s2 := by
    dsimp only [s2]
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
  have hdot_ai : ∑ j : Fin n, A i j * ek.ofLp j = α := by
    dsimp only [α]
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, rowVec_apply, mul_comm]
  have hRP_apply : ∀ (r : Fin 1) (c : Fin n),
      (R_row * P_e) r c = (s2⁻¹ * α) * ek.ofLp c := by
    intro r c
    simp only [Matrix.mul_apply, R_row, P_e, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      vecMulVec_apply]
    calc ∑ j : Fin n, A i j * (s2⁻¹ * (ek.ofLp j * ek.ofLp c))
        = ∑ j : Fin n, (A i j * ek.ofLp j) * (s2⁻¹ * ek.ofLp c) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ j : Fin n, A i j * ek.ofLp j) * (s2⁻¹ * ek.ofLp c) := (Finset.sum_mul ..).symm
      _ = (s2⁻¹ * α) * ek.ofLp c := by
          rw [hdot_ai]
          ring
  let G : Matrix (Fin n) (Fin 1) ℝ := α⁻¹ • Matrix.of fun r _ ↦ ek.ofLp r
  have hRG : (R_row * P_e) * G = 1 := by
    ext r c
    obtain rfl : r = 0 := Subsingleton.elim r 0
    obtain rfl : c = 0 := Subsingleton.elim c 0
    rw [Matrix.mul_apply, one_apply_eq]
    have hterm : ∀ j : Fin n, (R_row * P_e) 0 j * G j 0 =
        (s2⁻¹ * (α * α⁻¹)) * (ek.ofLp j * ek.ofLp j) := by
      intro j
      rw [hRP_apply]
      simp only [G, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
      ring
    simp_rw [hterm, ← Finset.mul_sum, mul_inv_cancel₀ hinner, mul_one, hdot_ek,
      inv_mul_cancel₀ hs2_ne]
  have hGR : G * (R_row * P_e) = P_e := by
    ext r c
    rw [Matrix.mul_apply, Fin.sum_univ_one, hRP_apply 0 c]
    simp only [G, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, P_e, vecMulVec_apply]
    calc α⁻¹ * ek.ofLp r * (s2⁻¹ * α * ek.ofLp c)
        = (α⁻¹ * α) * (s2⁻¹ * (ek.ofLp r * ek.ofLp c)) := by ring
      _ = s2⁻¹ * (ek.ofLp r * ek.ofLp c) := by rw [inv_mul_cancel₀ hinner, one_mul]
  have hPe_herm : P_e.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp [P_e, transpose_smul, transpose_vecMulVec]
  have hMP : IsMoorePenroseInverse (R_row * P_e) G := by
    rw [isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hRG, Matrix.one_mul]
    · rw [Matrix.mul_assoc, hRG, Matrix.mul_one]
    · rw [hRG]
      exact isHermitian_one
    · rw [hGR]
      exact hPe_herm
  have hpinv_eq : (R_row * P_e).pinv = G := (eq_pinv_iff_isMoorePenroseInverse.mpr hMP).symm
  have hG_apply : ∀ y : EuclideanSpace ℝ (Fin 1),
      G.toEuclideanLin y = (α⁻¹ * y.ofLp 0) • ek := by
    intro y
    ext r
    simp only [G, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_one, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply, WithLp.ofLp_smul, Pi.smul_apply]
    ring
  have hy_norm : ∀ y : EuclideanSpace ℝ (Fin 1), ‖y‖ = |y.ofLp 0| := by
    intro y
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]
  let T : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin 1)).trans LinearMap.toContinuousLinearMap G
  have hT_norm_apply : ∀ y : EuclideanSpace ℝ (Fin 1), ‖T y‖ = (‖ek‖ / |α|) * ‖y‖ := by
    intro y
    have hTy : T y = G.toEuclideanLin y := rfl
    rw [hTy, hG_apply, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, hy_norm]
    ring
  have hG_norm : ‖G‖ = ‖ek‖ / |α| := by
    rw [l2_opNorm_def G]
    change ‖T‖ = ‖ek‖ / |α|
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
      exact (hT_norm_apply y).le
    · let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
      have he0 : ‖e0‖ = 1 := by simp [e0]
      have hle := ContinuousLinearMap.le_opNorm T e0
      simpa [hT_norm_apply, he0] using hle
  have hnorm_pinv : ‖(R_row * P_e).pinv‖ = ‖ek‖ / |α| := by
    rw [hpinv_eq, hG_norm]
  refine ⟨hnorm_pinv, ?_⟩
  rw [hnorm_pinv, norm_kaczmarzRowProj_toEuclideanLin_sq]
  have habs : |α| ≠ 0 := abs_ne_zero.mpr hinner
  field_simp [hrow_sq_ne, hs2_ne, habs]
  rw [sq_abs]
  ring

/-- The `i`-th row of `A` is annihilated on the right by the `i`-th row projector `P_i`,
unconditionally. -/
theorem row_mul_kaczmarzRowProj_eq_zero (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    (Matrix.of fun (_ : Fin 1) j ↦ A i j) * (kaczmarzRowProj A) i = 0 := by
  ext r c
  fin_cases r
  by_cases hi : (rowVec A) i = 0
  · have hai : ∀ j, A i j = 0 := fun j ↦ by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hi
    simp [Matrix.mul_apply, hai]
  · have hnorm : ‖(rowVec A) i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hi)
    have hdot : (∑ j : Fin n, A i j * A i j) = ‖(rowVec A) i‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp [sq]
    simp only [Matrix.mul_apply, Matrix.of_apply, kaczmarzRowProj_def, Matrix.sub_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, mul_sub, mul_ite, mul_one,
      mul_zero, Finset.sum_sub_distrib, Matrix.zero_apply]
    have hsum1 : ∑ j : Fin n, (if j = c then A i j else 0) = A i c := by
      simp
    have hsum2 : ∑ j : Fin n, A i j * ((‖(rowVec A) i‖ ^ 2)⁻¹ * (A i j * A i c)) = A i c := by
      calc ∑ j : Fin n, A i j * ((‖(rowVec A) i‖ ^ 2)⁻¹ * (A i j * A i c))
          = ∑ j : Fin n, (A i j * A i j) * ((‖(rowVec A) i‖ ^ 2)⁻¹ * A i c) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ j : Fin n, A i j * A i j) * ((‖(rowVec A) i‖ ^ 2)⁻¹ * A i c) :=
            (Finset.sum_mul ..).symm
        _ = (‖(rowVec A) i‖ ^ 2 * (‖(rowVec A) i‖ ^ 2)⁻¹) * A i c := by rw [hdot]; ring
        _ = A i c := by rw [mul_inv_cancel₀ hnorm, one_mul]
    rw [hsum1, hsum2, sub_self]

/-- Counterexample showing `‖(a_0ᵀ P_0)†‖ < ‖A†‖` for `A = I_2` with nonzero rows. -/
theorem exists_kaczmarzRowProj_pinv_norm_lt_pinv_norm :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, (HasNonzeroRows A) ∧
      ‖((Matrix.of fun (_ : Fin 1) j ↦ A 0 j) * (kaczmarzRowProj A) 0).pinv‖ < ‖A.pinv‖ := by
  refine ⟨1, ?_, ?_⟩
  · rw [hasNonzeroRows_iff]
    intro i hi
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hi
    simp at h
  · rw [row_mul_kaczmarzRowProj_eq_zero, pinv_zero, norm_zero, pinv_one]
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he0 : ‖e0‖ = 1 := by simp [e0]
    have hle : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin e0‖ ≤
        ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ * ‖e0‖ :=
      norm_toEuclideanLin_le 1 e0
    rw [toEuclideanLin_one_apply, he0, mul_one] at hle
    linarith

/-- Counterexample showing the cyclic Kaczmarz error norm need not decrease in a single step when
`e_0` is already orthogonal to the first row, for `A = I_2`, `b = 0`, and `x_0 = e_1`. -/
theorem exists_kaczmarzIter_error_norm_sq_eq_self :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2))
      (x₀ : EuclideanSpace ℝ (Fin 2)),
      (HasNonzeroRows A) ∧ b ∈ LinearMap.range A.toEuclideanLin ∧
        ‖(kaczmarzIter A) b x₀ 1 - (LinearMap.ker A.toEuclideanLin).starProjection x₀ -
            A.pinv.toEuclideanLin b‖ ^ 2 =
          ‖x₀ - (LinearMap.ker A.toEuclideanLin).starProjection x₀ -
            A.pinv.toEuclideanLin b‖ ^ 2 ∧
        0 < ‖x₀ - (LinearMap.ker A.toEuclideanLin).starProjection x₀ -
          A.pinv.toEuclideanLin b‖ ^ 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : EuclideanSpace ℝ (Fin 2) := 0
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  refine ⟨A, b, x₀, ?_, Submodule.zero_mem _, ?_, ?_⟩
  · rw [hasNonzeroRows_iff]
    intro i hi
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hi
    simp [A] at h
  · have hstep : (kaczmarzIter A) b x₀ 1 = x₀ := by
      rw [kaczmarzIter_succ, kaczmarzIter_zero, kaczmarzStep_def]
      have hinner : ⟪(rowVec A) 0, x₀⟫_ℝ = 0 := by
        simp [A, x₀, PiLp.inner_apply]
      have hmod : (⟨0 % 2, Nat.mod_lt 0 (by decide)⟩ : Fin 2) = 0 := rfl
      rw [hmod, hinner]
      simp [b]
    rw [hstep]
  · have hker : (LinearMap.ker A.toEuclideanLin).starProjection x₀ = 0 := by
      have hbot : LinearMap.ker A.toEuclideanLin = ⊥ := by
        ext x
        rw [LinearMap.mem_ker, Submodule.mem_bot]
        simp [A]
      simp [hbot]
    rw [hker, sub_zero, map_zero, sub_zero]
    have hx₀ : ‖x₀‖ = 1 := by simp [x₀]
    rw [hx₀]
    norm_num

/-- For consistent systems `b ∈ LinearMap.range A.toEuclideanLin`, if `e_k ≠ 0` and
`⟪rowVec A i, e_k⟫_ℝ ≠ 0` for the active cyclic row `i = k mod m`, then the rank-1 error projector
`P_e = (‖e_k‖²)⁻¹ e_k e_kᵀ` gives the exact single-step cyclic Kaczmarz contraction factor. -/
theorem kaczmarzIter_error_sq_eq_pinv_factor [NeZero m] (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} (hb : b ∈ LinearMap.range A.toEuclideanLin)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (hek :
      kaczmarzIter A b x₀ k - (LinearMap.ker A.toEuclideanLin).starProjection x₀ -
        A.pinv.toEuclideanLin b ≠ 0)
    (hinner :
      ⟪rowVec A ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩,
        kaczmarzIter A b x₀ k - (LinearMap.ker A.toEuclideanLin).starProjection x₀ -
          A.pinv.toEuclideanLin b⟫_ℝ ≠ 0) :
    let e := fun j ↦
      kaczmarzIter A b x₀ j - (LinearMap.ker A.toEuclideanLin).starProjection x₀ -
        A.pinv.toEuclideanLin b
    let i : Fin m := ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩
    let P_e : Matrix (Fin n) (Fin n) ℝ :=
      (‖e k‖ ^ 2)⁻¹ • Matrix.vecMulVec (e k).ofLp (e k).ofLp
    let R_row : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ j ↦ A i j
    ‖(R_row * P_e).pinv‖ = ‖e k‖ / |⟪rowVec A i, e k⟫_ℝ| ∧
      ‖e (k + 1)‖ ^ 2 =
        (1 - (‖rowVec A i‖ ^ 2 * ‖(R_row * P_e).pinv‖ ^ 2)⁻¹) * ‖e k‖ ^ 2 := by
  intro e i P_e R_row
  have hstep : e (k + 1) = (kaczmarzRowProj A i).toEuclideanLin (e k) :=
    (kaczmarzIter_error_succ A hb x₀ k).1
  have hfac := norm_kaczmarzStep_error_sq_eq_pinv_factor A i hek hinner
  refine ⟨hfac.1, ?_⟩
  rw [hstep]
  exact hfac.2

/-- For `ek ≠ 0` with `⟪rowVec A i, ek⟫_ℝ ≠ 0`, Cauchy–Schwarz yields the sharp lower bound
`‖rowVec A i‖⁻¹ ≤ ‖(R_row * P_e).pinv‖` for the rank-1 error-projected row pseudoinverse. -/
theorem inv_norm_rowVec_le_norm_errorProj_pinv (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    {ek : EuclideanSpace ℝ (Fin n)} (hek : ek ≠ 0) (hinner : ⟪rowVec A i, ek⟫_ℝ ≠ 0) :
    let P_e : Matrix (Fin n) (Fin n) ℝ :=
      (‖ek‖ ^ 2)⁻¹ • Matrix.vecMulVec ek.ofLp ek.ofLp
    let R_row : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ j ↦ A i j
    ‖rowVec A i‖⁻¹ ≤ ‖(R_row * P_e).pinv‖ := by
  intro P_e R_row
  rw [(norm_kaczmarzStep_error_sq_eq_pinv_factor A i hek hinner).1]
  have hrow_ne : rowVec A i ≠ 0 := by
    intro h0
    apply hinner
    rw [h0, inner_zero_left]
  have hrow_pos : 0 < ‖rowVec A i‖ := norm_pos_iff.mpr hrow_ne
  have habs_pos : 0 < |⟪rowVec A i, ek⟫_ℝ| := abs_pos.mpr hinner
  have hcs : |⟪rowVec A i, ek⟫_ℝ| ≤ ‖rowVec A i‖ * ‖ek‖ :=
    abs_real_inner_le_norm (rowVec A i) ek
  rw [le_div_iff₀ habs_pos, inv_mul_le_iff₀ hrow_pos]
  exact hcs

/-- Concrete `2 × 2` counterexample showing that even with the repaired rank-1 error projector
`P_e`, the side bound `‖(a_0ᵀ P_e)†‖ ≥ ‖A†‖` fails on `A = diag(2, 1)`, `b = 0`, `x₀ = e_0`. -/
theorem exists_errorProj_pinv_norm_lt_pinv_norm :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2))
      (x₀ : EuclideanSpace ℝ (Fin 2)),
      HasNonzeroRows A ∧ b ∈ LinearMap.range A.toEuclideanLin ∧
        let e₀ := x₀ - (LinearMap.ker A.toEuclideanLin).starProjection x₀ -
          A.pinv.toEuclideanLin b
        let P_e : Matrix (Fin 2) (Fin 2) ℝ :=
          (‖e₀‖ ^ 2)⁻¹ • Matrix.vecMulVec e₀.ofLp e₀.ofLp
        let R_row : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ A 0 j
        e₀ ≠ 0 ∧ ⟪rowVec A 0, e₀⟫_ℝ ≠ 0 ∧ ‖(R_row * P_e).pinv‖ < ‖A.pinv‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 1]
  let b : EuclideanSpace ℝ (Fin 2) := 0
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hAG : A * G = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, G, Matrix.mul_apply, Fin.sum_univ_two]
  have hGA : G * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, G, Matrix.mul_apply, Fin.sum_univ_two]
  have hMP : IsMoorePenroseInverse A G := by
    rw [isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hAG, Matrix.one_mul]
    · rw [hGA, Matrix.one_mul]
    · rw [hAG]
      exact isHermitian_one
    · rw [hGA]
      exact isHermitian_one
  have hpinv : A.pinv = G := (eq_pinv_iff_isMoorePenroseInverse.mpr hMP).symm
  have hker_bot : LinearMap.ker A.toEuclideanLin = ⊥ := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_bot]
    constructor
    · intro hx
      rw [← toEuclideanLin_one_apply x, ← hGA, toEuclideanLin_mul_apply, hx, map_zero]
    · intro hx
      rw [hx, map_zero]
  refine ⟨A, b, x₀, ?_, Submodule.zero_mem _, ?_⟩
  · rw [hasNonzeroRows_iff]
    intro i hi
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hi
    fin_cases i <;> simp [A] at h
  · dsimp only
    set e₀ : EuclideanSpace ℝ (Fin 2) :=
      x₀ - (LinearMap.ker A.toEuclideanLin).starProjection x₀ - A.pinv.toEuclideanLin b
    have he₀ : e₀ = x₀ := by
      dsimp only [e₀]
      simp [hker_bot, b]
    have hx₀_norm : ‖x₀‖ = 1 := by simp [x₀]
    have he₀_norm : ‖e₀‖ = 1 := by rw [he₀, hx₀_norm]
    have he₀_ne : e₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at he₀_norm
      norm_num at he₀_norm
    have hinner_val : ⟪rowVec A 0, e₀⟫_ℝ = 2 := by
      rw [he₀]
      simp [A, x₀, PiLp.inner_apply]
    have hinner_ne : ⟪rowVec A 0, e₀⟫_ℝ ≠ 0 := by
      rw [hinner_val]
      norm_num
    refine ⟨he₀_ne, hinner_ne, ?_⟩
    have hfac := (norm_kaczmarzStep_error_sq_eq_pinv_factor A 0 he₀_ne hinner_ne).1
    have hRP_norm :
        ‖((Matrix.of fun (_ : Fin 1) j ↦ A 0 j) *
            ((‖e₀‖ ^ 2)⁻¹ • Matrix.vecMulVec e₀.ofLp e₀.ofLp)).pinv‖ = 1 / 2 := by
      rw [hfac, he₀_norm, hinner_val]
      norm_num
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have he1_norm : ‖e1‖ = 1 := by simp [e1]
    have hGe1 : G.toEuclideanLin e1 = e1 := by
      ext i
      fin_cases i <;> simp [G, e1, toLpLin_apply]
    have hpinv_ge : 1 ≤ ‖A.pinv‖ := by
      rw [hpinv]
      have hle := norm_toEuclideanLin_le G e1
      rw [hGe1, he1_norm, mul_one] at hle
      exact hle
    linarith

/-! ### Kaczmarz–Tanabe error, perturbed error, residual, and Gram-kernel theory -/

/-- `(1 - A_Sᵀ M A)` fixes `P_{N(A)} y₀`. -/
theorem kaczmarzIterMatrix_toEuclideanLin_starProjection_ker (A : Matrix (Fin m) (Fin n) ℝ)
    (y₀ : EuclideanSpace ℝ (Fin n)) :
    (1 - (kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A) * A).toEuclideanLin
        ((LinearMap.ker A.toEuclideanLin).starProjection y₀) =
      (LinearMap.ker A.toEuclideanLin).starProjection y₀ := by
  rw [one_sub_kaczmarzRowMatrix_transpose_mul_scaling_mul]
  exact (kaczmarzIterMatrix_toEuclideanLin_eq_self_iff A _).mpr
    (Submodule.starProjection_apply_mem _ _)

/-- For `b ∈ LinearMap.range A.toEuclideanLin`, `(1 - A_Sᵀ M A) (A⁺ b) = A⁺ b - A_Sᵀ M b`. -/
theorem kaczmarzIterMatrix_toEuclideanLin_pinv_of_mem_range {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hb : b ∈ LinearMap.range A.toEuclideanLin) :
    (1 - (kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A) * A).toEuclideanLin
        (A.pinv.toEuclideanLin b) =
      A.pinv.toEuclideanLin b -
        ((kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A)).toEuclideanLin b := by
  rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply,
    toEuclideanLin_mul_apply _ A, mul_pinv_toEuclideanLin_eq_of_mem_range hb]

/-- For `b ∈ LinearMap.range A.toEuclideanLin`, the exact Kaczmarz–Tanabe error satisfies
`e_{k+1} = (1 - A_Sᵀ M A) e_k`. -/
theorem kaczmarzTanabeError_succ {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hb : b ∈ LinearMap.range A.toEuclideanLin)
    (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (kaczmarzTanabeError A) b y₀ (k + 1) =
      (1 - (kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A) * A).toEuclideanLin
        ((kaczmarzTanabeError A) b y₀ k) := by
  rw [kaczmarzTanabeError_def, kaczmarzTanabeError_def, kaczmarzTanabeIter_succ,
    kaczmarzTanabeStep_def, toEuclideanLin_map_sub, toEuclideanLin_map_sub,
    kaczmarzIterMatrix_toEuclideanLin_starProjection_ker,
    kaczmarzIterMatrix_toEuclideanLin_pinv_of_mem_range hb]
  abel

/-- For `b ∈ LinearMap.range A.toEuclideanLin`, the exact Kaczmarz–Tanabe error satisfies
`e_{k+1} = Q e_k`. -/
theorem kaczmarzTanabeError_succ_eq_iterMatrix {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hb : b ∈ LinearMap.range A.toEuclideanLin)
    (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (kaczmarzTanabeError A) b y₀ (k + 1) =
      (kaczmarzIterMatrix A).toEuclideanLin ((kaczmarzTanabeError A) b y₀ k) := by
  rw [kaczmarzTanabeError_succ hb y₀ k, one_sub_kaczmarzRowMatrix_transpose_mul_scaling_mul]

/-- For `b ∈ LinearMap.range A.toEuclideanLin`, the perturbed Kaczmarz–Tanabe error satisfies
`e_{k+1}^δ = Q e_k^δ + A_Sᵀ M (b^δ - b)`. -/
theorem kaczmarzTanabePerturbedError_succ {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hb : b ∈ LinearMap.range A.toEuclideanLin)
    (bδ : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (kaczmarzTanabePerturbedError A) b bδ y₀ (k + 1) =
      (kaczmarzIterMatrix A).toEuclideanLin ((kaczmarzTanabePerturbedError A) b bδ y₀ k) +
        ((kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A)).toEuclideanLin (bδ - b) := by
  rw [kaczmarzTanabePerturbedError_def, kaczmarzTanabePerturbedError_def,
    ← one_sub_kaczmarzRowMatrix_transpose_mul_scaling_mul,
    kaczmarzTanabeIter_succ, kaczmarzTanabeStep_def,
    toEuclideanLin_map_sub, toEuclideanLin_map_sub,
    kaczmarzIterMatrix_toEuclideanLin_starProjection_ker,
    kaczmarzIterMatrix_toEuclideanLin_pinv_of_mem_range hb, toEuclideanLin_map_sub]
  abel

/-- Unconditionally, the Kaczmarz–Tanabe residual satisfies `r_{k+1} = (1 - A A_Sᵀ M) r_k`. -/
theorem kaczmarzTanabeResidual_succ (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (kaczmarzTanabeResidual A) b y₀ (k + 1) =
      (kaczmarzResidMatrix A).toEuclideanLin ((kaczmarzTanabeResidual A) b y₀ k) := by
  rw [kaczmarzTanabeResidual_def, kaczmarzTanabeResidual_def, kaczmarzTanabeIter_succ,
    kaczmarzTanabeStep_def, kaczmarzResidMatrix_def]
  have h1 : A.toEuclideanLin
      ((1 - (kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A) * A).toEuclideanLin
        ((kaczmarzTanabeIter A) b y₀ k)) =
      A.toEuclideanLin ((kaczmarzTanabeIter A) b y₀ k) -
        (A * (kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A)).toEuclideanLin
          (A.toEuclideanLin ((kaczmarzTanabeIter A) b y₀ k)) := by
    rw [toEuclideanLin_sub_matrix_apply, toEuclideanLin_one_apply, map_sub,
      ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply]
    simp only [Matrix.mul_assoc]
  have h2 : A.toEuclideanLin
      (((kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A)).toEuclideanLin b) =
      (A * (kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A)).toEuclideanLin b := by
    rw [← toEuclideanLin_mul_apply, Matrix.mul_assoc]
  rw [map_add, h1, h2, toEuclideanLin_sub_matrix_apply, toEuclideanLin_one_apply,
    map_sub ((A * (kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A)).toEuclideanLin)]
  abel

/-- Every partial cycle product `Q_j` fixes vectors in `LinearMap.ker A.toEuclideanLin`. -/
theorem kaczmarzQStep_toEuclideanLin_eq_self_of_mem_ker {A : Matrix (Fin m) (Fin n) ℝ}
    (j : Fin m) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ LinearMap.ker A.toEuclideanLin) :
    ((kaczmarzQStep A) j).toEuclideanLin x = x := by
  rw [mem_ker_toEuclideanLin_iff_forall_inner_rowVec] at hx
  rw [kaczmarzQStep_def]
  exact kaczmarzSuffixProd_toEuclideanLin_eq_self_of_forall_inner A hx (j.1 + 1)

/-- The transpose `Q_jᵀ` of every partial cycle product fixes vectors in
`LinearMap.ker A.toEuclideanLin`. -/
theorem kaczmarzQStep_transpose_toEuclideanLin_eq_self_of_mem_ker {A : Matrix (Fin m) (Fin n) ℝ}
    (j : Fin m) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ LinearMap.ker A.toEuclideanLin) :
    ((kaczmarzQStep A) j)ᵀ.toEuclideanLin x = x := by
  rw [mem_ker_toEuclideanLin_iff_forall_inner_rowVec] at hx
  rw [kaczmarzQStep_def]
  exact kaczmarzSuffixProd_transpose_toEuclideanLin_eq_self_of_forall_inner A hx (j.1 + 1)

/-- The Kaczmarz–Tanabe matrix `A_S` annihilates every vector in
`LinearMap.ker A.toEuclideanLin`. -/
theorem kaczmarzRowMatrix_toEuclideanLin_eq_zero_of_mem_ker {A : Matrix (Fin m) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ LinearMap.ker A.toEuclideanLin) :
    (kaczmarzRowMatrix A).toEuclideanLin x = 0 := by
  ext i
  rw [← inner_rowVec_eq_toEuclideanLin, kaczmarzRowMatrix_rowVec, inner_transpose_right,
    kaczmarzQStep_transpose_toEuclideanLin_eq_self_of_mem_ker i hx,
    (mem_ker_toEuclideanLin_iff_forall_inner_rowVec A x).mp hx i]
  rfl

/-- The transpose `Qᵀ` of the full-cycle Kaczmarz matrix fixes every vector in
`LinearMap.ker A.toEuclideanLin`. -/
theorem kaczmarzIterMatrix_transpose_toEuclideanLin_eq_self_of_mem_ker
    {A : Matrix (Fin m) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ LinearMap.ker A.toEuclideanLin) :
    (kaczmarzIterMatrix A)ᵀ.toEuclideanLin x = x := by
  rw [mem_ker_toEuclideanLin_iff_forall_inner_rowVec] at hx
  rw [kaczmarzIterMatrix_def]
  exact kaczmarzSuffixProd_transpose_toEuclideanLin_eq_self_of_forall_inner A hx 0

/-- Every iterate of the Kaczmarz–Tanabe method lies in `D_r = P_{N(A)} y₀ + N(A)ᗮ`. -/
theorem kaczmarzTanabeIter_mem_kaczmarzAffineSubspace (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (kaczmarzTanabeIter A) b y₀ k ∈ (kaczmarzAffineSubspace A) y₀ := by
  induction k with
  | zero =>
    rw [kaczmarzTanabeIter_zero]
    exact (self_mem_kaczmarzAffineSubspace A) y₀
  | succ k ih =>
    rw [mem_kaczmarzAffineSubspace_iff] at ih ⊢
    rw [Submodule.mem_orthogonal] at ih ⊢
    intro z hz
    rw [kaczmarzTanabeIter_succ, kaczmarzTanabeStep_eq_iterMatrix, real_inner_comm]
    have hQ : ⟪(kaczmarzIterMatrix A).toEuclideanLin ((kaczmarzTanabeIter A) b y₀ k), z⟫_ℝ =
        ⟪(kaczmarzTanabeIter A) b y₀ k, z⟫_ℝ := by
      rw [inner_transpose_right, kaczmarzIterMatrix_transpose_toEuclideanLin_eq_self_of_mem_ker hz]
    have hAS :
        ⟪((kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A)).toEuclideanLin b, z⟫_ℝ = 0 := by
      rw [toEuclideanLin_mul_apply, inner_transpose_right, transpose_transpose,
        kaczmarzRowMatrix_toEuclideanLin_eq_zero_of_mem_ker hz, inner_zero_right]
    rw [inner_sub_left, inner_add_left, hQ, hAS, add_zero, ← inner_sub_left, real_inner_comm]
    exact ih z hz

/-- Every exact Kaczmarz–Tanabe error vector `e_k` lies in `(LinearMap.ker A.toEuclideanLin)ᗮ`. -/
theorem kaczmarzTanabeError_mem_orthogonal_ker (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (kaczmarzTanabeError A) b y₀ k ∈ (LinearMap.ker A.toEuclideanLin)ᗮ := by
  rw [kaczmarzTanabeError_def]
  have hy := (mem_kaczmarzAffineSubspace_iff A y₀ _).mp
    (kaczmarzTanabeIter_mem_kaczmarzAffineSubspace A b y₀ k)
  exact Submodule.sub_mem _ hy (pinv_toEuclideanLin_mem_orthogonal_ker A b)

/-- Every perturbed Kaczmarz–Tanabe error vector `e_k^δ` lies in
`(LinearMap.ker A.toEuclideanLin)ᗮ`. -/
theorem kaczmarzTanabePerturbedError_mem_orthogonal_ker (A : Matrix (Fin m) (Fin n) ℝ)
    (b bδ : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (kaczmarzTanabePerturbedError A) b bδ y₀ k ∈ (LinearMap.ker A.toEuclideanLin)ᗮ := by
  rw [kaczmarzTanabePerturbedError_def]
  have hy := (mem_kaczmarzAffineSubspace_iff A y₀ _).mp
    (kaczmarzTanabeIter_mem_kaczmarzAffineSubspace A bδ y₀ k)
  exact Submodule.sub_mem _ hy (pinv_toEuclideanLin_mem_orthogonal_ker A b)

private lemma inner_conjTranspose_left_eq_star (W : Matrix (Fin n) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    ⟪Wᴴ.toEuclideanLin x, x⟫_ℂ = star ⟪W.toEuclideanLin x, x⟫_ℂ := by
  rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
    RCLike.star_def, inner_conj_symm]

/-- For `W : Matrix (Fin n) (Fin n) ℂ` and `x : EuclideanSpace ℂ (Fin n)`, the quadratic form of
the Hermitian part `(1 / 2 : ℂ) • (W + Wᴴ)` equals `re ⟪W x, x⟫`. -/
theorem inner_half_add_conjTranspose_eq_re (W : Matrix (Fin n) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    ⟪((1 / 2 : ℂ) • (W + Wᴴ)).toEuclideanLin x, x⟫_ℂ =
      ((⟪W.toEuclideanLin x, x⟫_ℂ).re : ℂ) := by
  have hadj : ⟪Wᴴ.toEuclideanLin x, x⟫_ℂ = star ⟪W.toEuclideanLin x, x⟫_ℂ :=
    inner_conjTranspose_left_eq_star W x
  set z : ℂ := ⟪W.toEuclideanLin x, x⟫_ℂ
  rw [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, inner_smul_left,
    inner_add_left, hadj]
  apply Complex.ext <;> simp <;> ring

/-- For `W : Matrix (Fin n) (Fin n) ℂ` and `x : EuclideanSpace ℂ (Fin n)`, the quadratic form of
the skew-Hermitian part `(1 / 2 : ℂ) • (W - Wᴴ)` equals `Complex.I * im ⟪W x, x⟫`. -/
theorem inner_half_sub_conjTranspose_eq_I_mul_im (W : Matrix (Fin n) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    ⟪((1 / 2 : ℂ) • (W - Wᴴ)).toEuclideanLin x, x⟫_ℂ =
      Complex.I * ((⟪W.toEuclideanLin x, x⟫_ℂ).im : ℂ) := by
  have hadj : ⟪Wᴴ.toEuclideanLin x, x⟫_ℂ = star ⟪W.toEuclideanLin x, x⟫_ℂ :=
    inner_conjTranspose_left_eq_star W x
  set z : ℂ := ⟪W.toEuclideanLin x, x⟫_ℂ
  rw [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, inner_smul_left,
    inner_sub_left, hadj]
  apply Complex.ext <;> simp <;> ring

/-- Counterexample showing `⟪((1 / 2 : ℂ) • (W - Wᴴ)) x, x⟫ ≠ im ⟪W x, x⟫` due to the missing
imaginary unit `i` on the right-hand side. -/
theorem exists_half_sub_conjTranspose_inner_ne_im :
    ∃ (W : Matrix (Fin 1) (Fin 1) ℂ) (x : EuclideanSpace ℂ (Fin 1)),
      ⟪((1 / 2 : ℂ) • (W - Wᴴ)).toEuclideanLin x, x⟫_ℂ ≠
        ((⟪W.toEuclideanLin x, x⟫_ℂ).im : ℂ) := by
  let W : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ Complex.I
  let x : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1
  refine ⟨W, x, ?_⟩
  rw [inner_half_sub_conjTranspose_eq_I_mul_im]
  have him : (⟪W.toEuclideanLin x, x⟫_ℂ).im = -1 := by
    simp [W, x, PiLp.inner_apply, mulVec, dotProduct]
  rw [him]
  intro h
  have him2 := congrArg Complex.im h
  simp at him2

/-- Every real skew-symmetric matrix `Wᵀ = -W` has identically vanishing quadratic form
`⟪W x, x⟫_ℝ = 0`. -/
theorem inner_skewSymm_self_eq_zero {W : Matrix (Fin n) (Fin n) ℝ} (hW : Wᵀ = -W)
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪W.toEuclideanLin x, x⟫_ℝ = 0 := by
  have h : ⟪W.toEuclideanLin x, x⟫_ℝ = -⟪W.toEuclideanLin x, x⟫_ℝ := by
    calc ⟪W.toEuclideanLin x, x⟫_ℝ
        = ⟪x, Wᵀ.toEuclideanLin x⟫_ℝ := inner_transpose_right W x x
      _ = ⟪x, (-W).toEuclideanLin x⟫_ℝ := by rw [hW]
      _ = -⟪W.toEuclideanLin x, x⟫_ℝ := by
          rw [map_neg, LinearMap.neg_apply, inner_neg_right, real_inner_comm]
  linarith

/-- Gram skew-decomposition identity for the Kaczmarz–Tanabe step matrix:
`(A_Sᵀ M A)ᵀ (2 I - A_Sᵀ M A) = (I - Qᵀ Q) + 2 · ((Q - Qᵀ) / 2)`. -/
theorem kaczmarz_gram_skew_identity (A : Matrix (Fin m) (Fin n) ℝ) :
    ((kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A) * A)ᵀ *
        (2 • (1 : Matrix (Fin n) (Fin n) ℝ) -
          (kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A) * A) =
      (1 - (kaczmarzIterMatrix A)ᵀ * (kaczmarzIterMatrix A)) +
        (2 : ℝ) • ((1 / 2 : ℝ) • ((kaczmarzIterMatrix A) - (kaczmarzIterMatrix A)ᵀ)) := by
  have hB :
      (kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A) * A = 1 - (kaczmarzIterMatrix A) := by
    rw [← one_sub_kaczmarzRowMatrix_transpose_mul_scaling_mul A, sub_sub_cancel]
  have htwo1 : 2 • (1 : Matrix (Fin n) (Fin n) ℝ) - (1 - (kaczmarzIterMatrix A)) =
      1 + (kaczmarzIterMatrix A) := by
    rw [two_smul]
    abel
  have htwo2 : (2 : ℝ) • ((1 / 2 : ℝ) • ((kaczmarzIterMatrix A) - (kaczmarzIterMatrix A)ᵀ)) =
      (kaczmarzIterMatrix A) - (kaczmarzIterMatrix A)ᵀ := by
    rw [smul_smul]
    norm_num
  rw [hB, transpose_sub, transpose_one, htwo1, htwo2, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_add, Matrix.mul_one]
  abel

/-- The matrix `1 - Qᵀ Q` is positive semidefinite. -/
theorem posSemidef_one_sub_kaczmarzIterMatrix_transpose_mul_self (A : Matrix (Fin m) (Fin n) ℝ) :
    (1 - (kaczmarzIterMatrix A)ᵀ * (kaczmarzIterMatrix A)).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_one,
      transpose_mul, transpose_transpose]
  · let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
    have hv : ‖v‖ ^ 2 = x ⬝ᵥ x := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp [v, dotProduct, sq]
    have hQv : ‖(kaczmarzIterMatrix A).toEuclideanLin v‖ ^ 2 =
        x ⬝ᵥ (((kaczmarzIterMatrix A)ᵀ * (kaczmarzIterMatrix A)) *ᵥ x) := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, ← Matrix.mulVec_mulVec,
        dotProduct_mulVec, vecMul_transpose]
      simp [v, dotProduct, sq]
    have hle := (norm_kaczmarzIterMatrix_toEuclideanLin_le A) v
    have hsq : ‖(kaczmarzIterMatrix A).toEuclideanLin v‖ ^ 2 ≤ ‖v‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
    rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, ← hv, ← hQv]
    linarith

/-- The null space of `1 - Qᵀ Q` coincides with the null space of `A`. -/
theorem ker_one_sub_kaczmarzIterMatrix_transpose_mul_self (A : Matrix (Fin m) (Fin n) ℝ) :
    LinearMap.ker (1 - (kaczmarzIterMatrix A)ᵀ * (kaczmarzIterMatrix A)).toEuclideanLin =
      LinearMap.ker A.toEuclideanLin := by
  ext x
  rw [LinearMap.mem_ker]
  constructor
  · intro hx
    rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply, toEuclideanLin_mul_apply,
      sub_eq_zero] at hx
    have hinner : ⟪(kaczmarzIterMatrix A).toEuclideanLin x,
        (kaczmarzIterMatrix A).toEuclideanLin x⟫_ℝ = ⟪x, x⟫_ℝ := by
      rw [inner_transpose_right, ← hx]
    have hnorm : ‖(kaczmarzIterMatrix A).toEuclideanLin x‖ = ‖x‖ := by
      have hsq : ‖(kaczmarzIterMatrix A).toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
        simpa only [real_inner_self_eq_norm_sq] using hinner
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    exact (norm_kaczmarzIterMatrix_toEuclideanLin_eq_iff A x).mp hnorm
  · intro hx
    rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply, toEuclideanLin_mul_apply,
      (kaczmarzIterMatrix_toEuclideanLin_eq_self_iff A x).mpr hx,
      kaczmarzIterMatrix_transpose_toEuclideanLin_eq_self_of_mem_ker hx, sub_self]

/-- The null space of `(1 - Qᵀ Q)^{1/2}` coincides with the null space of `A`. -/
theorem ker_sqrt_one_sub_kaczmarzIterMatrix_transpose_mul_self (A : Matrix (Fin m) (Fin n) ℝ) :
    LinearMap.ker (CFC.sqrt (1 - (kaczmarzIterMatrix A)ᵀ * (kaczmarzIterMatrix A))).toEuclideanLin =
      LinearMap.ker A.toEuclideanLin := by
  let S : Matrix (Fin n) (Fin n) ℝ := 1 - (kaczmarzIterMatrix A)ᵀ * (kaczmarzIterMatrix A)
  have hS : S.PosSemidef := posSemidef_one_sub_kaczmarzIterMatrix_transpose_mul_self A
  have hsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  have hsymm : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian.eq
  rw [← ker_one_sub_kaczmarzIterMatrix_transpose_mul_self A]
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  change (CFC.sqrt S).toEuclideanLin x = 0 ↔ S.toEuclideanLin x = 0
  constructor
  · intro hx
    rw [← hsq, toEuclideanLin_mul_apply, hx, map_zero]
  · intro hx
    have hnorm_sq : ‖(CFC.sqrt S).toEuclideanLin x‖ ^ 2 = 0 := by
      calc ‖(CFC.sqrt S).toEuclideanLin x‖ ^ 2
          = ⟪(CFC.sqrt S).toEuclideanLin x, (CFC.sqrt S).toEuclideanLin x⟫_ℝ :=
            (real_inner_self_eq_norm_sq _).symm
        _ = ⟪x, (CFC.sqrt S)ᵀ.toEuclideanLin ((CFC.sqrt S).toEuclideanLin x)⟫_ℝ :=
            inner_transpose_right _ _ _
        _ = ⟪x, S.toEuclideanLin x⟫_ℝ := by
            rw [hsymm, ← toEuclideanLin_mul_apply, hsq]
        _ = 0 := by rw [hx, inner_zero_right]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)

end Papers.arxiv_2210_02602
