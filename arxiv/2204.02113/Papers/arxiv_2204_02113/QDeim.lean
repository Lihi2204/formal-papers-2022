module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perfect Y. Gidisu, Michiel E. Hochstenbach,
   "A Restricted SVD Type CUR Decomposition for Matrix Triplets", arXiv:2204.02113 (v5),
   https://arxiv.org/abs/2204.02113, DOI: https://doi.org/10.1137/22m1500666. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_02113.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.ColumnPermutedQR

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Q-DEIM Column-Pivoted QR Selection

Formalization of the Q-DEIM (Drmač–Gugercin 2016, `RSVD_CUR.tex` L291, L471) index selection scheme
via Householder column-pivoted QR factorization of `Uᵀ`:

* `QDeimSpec`: specification of a column permutation `σ` and factorization `Uᵀ * P_σ = Q * R`
  with orthogonal `Q`, upper-trapezoidal `R` having invertible leading `k × k` block `R₁₁`, and
  the greedy column-pivoting trailing-norm maximization condition (`hPivot`).
* `QDeimSpec.pivot_abs_le`: entrywise pivot bound `|R i j| ≤ |R i (Fin.castLE hk i)|` (`i ≤ j`).
* `qdeimIndices`, `qdeim_injective_and_isUnit`: selected index map `σ ∘ Fin.castLE hk` and
  invertibility of `E_σᵀ * U`.
* `exists_qdeim`: constructive existence via inductive Householder column-pivoted QR factorization
  for any `U : Matrix (Fin n) (Fin k) ℝ` (`k ≤ n`) of full column rank `k`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2204_02113

/-- Q-DEIM (Drmač–Gugercin 2016, `RSVD_CUR.tex` L291, L471) specification: a column permutation `σ`
of `Uᵀ` whose QR factorization `Uᵀ * P_σ = Q * R` has invertible leading `k × k` block `R₁₁` and
satisfies the greedy column-pivoting trailing-norm bound at every step `i`. -/
structure QDeimSpec {n k : ℕ} (hk : k ≤ n) (U : Matrix (Fin n) (Fin k) ℝ)
    (σ : Equiv.Perm (Fin n)) where
  /-- Orthogonal `k × k` factor `Q`. -/
  Q : Matrix (Fin k) (Fin k) ℝ
  /-- Upper-trapezoidal `k × n` factor `R`. -/
  R : Matrix (Fin k) (Fin n) ℝ
  /-- Orthogonality of `Q`. -/
  hQ : Q ∈ Matrix.orthogonalGroup (Fin k) ℝ
  /-- Upper triangularity of the leading `k × k` block `R₁₁`. -/
  hR_tri : (leftCols hk R).IsUpperTriangular
  /-- Invertibility (nonvanishing diagonal) of `R₁₁`. -/
  hR_unit : IsUnit (leftCols hk R)
  /-- QR identity `Uᵀ * P_σ = Q * R`. -/
  hEq : Uᵀ * Matrix.permMatrixHom σ = Q * R
  /-- Greedy column-pivoting norm maximization (Drmač–Gugercin 2016): every remaining column
  `j ≥ i` has trailing 2-norm squared bounded by that of the selected pivot column `i`. -/
  hPivot : ∀ (i : Fin k) (j : Fin n), (i : ℕ) ≤ (j : ℕ) →
    ∑ r ∈ Finset.Ici i, R r j ^ 2 ≤ ∑ r ∈ Finset.Ici i, R r (Fin.castLE hk i) ^ 2

attribute [nolint defsWithUnderscore] QDeimSpec.Q QDeimSpec.R

/-- Entrywise Q-DEIM column-pivoting bound: `|R i j| ≤ |R i (Fin.castLE hk i)|` for `i ≤ j`. -/
theorem QDeimSpec.pivot_abs_le {n k : ℕ} {hk : k ≤ n} {U : Matrix (Fin n) (Fin k) ℝ}
    {σ : Equiv.Perm (Fin n)} (spec : QDeimSpec hk U σ) {i : Fin k} {j : Fin n}
    (hij : (i : ℕ) ≤ (j : ℕ)) :
    |spec.R i j| ≤ |spec.R i (Fin.castLE hk i)| := by
  have hle : spec.R i j ^ 2 ≤ ∑ r ∈ Finset.Ici i, spec.R r j ^ 2 :=
    Finset.single_le_sum (f := fun r ↦ spec.R r j ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_Ici.mpr le_rfl)
  have hsum : ∑ r ∈ Finset.Ici i, spec.R r (Fin.castLE hk i) ^ 2 =
      spec.R i (Fin.castLE hk i) ^ 2 := by
    rw [Finset.sum_eq_single i]
    · intro r hr hri
      have hlt : i < r := lt_of_le_of_ne (Finset.mem_Ici.mp hr) hri.symm
      have h0 : (leftCols hk spec.R) r i = 0 := spec.hR_tri hlt
      rw [leftCols_apply] at h0; simp [h0]
    · intro h; exact absurd (Finset.mem_Ici.mpr le_rfl) h
  exact sq_le_sq.mp (hle.trans ((spec.hPivot i j hij).trans_eq hsum))

/-- Q-DEIM selected indices `qdeimIndices hk σ = σ ∘ Fin.castLE hk` (Drmač–Gugercin 2016). -/
@[nolint defsWithUnderscore]
def qdeimIndices {n k : ℕ} (hk : k ≤ n) (σ : Equiv.Perm (Fin n)) : Fin k → Fin n :=
  fun j ↦ σ (Fin.castLE hk j)

/-- Q-DEIM yields injective indices and invertible `Eᵀ * U`. -/
theorem qdeim_injective_and_isUnit {n k : ℕ} {hk : k ≤ n} {U : Matrix (Fin n) (Fin k) ℝ}
    {σ : Equiv.Perm (Fin n)} (spec : QDeimSpec hk U σ) :
    Function.Injective (qdeimIndices hk σ) ∧
      IsUnit ((Matrix.deimSelectionMatrix (qdeimIndices hk σ))ᵀ * U) := by
  have hinj : Function.Injective (qdeimIndices hk σ) :=
    σ.injective.comp (Fin.castLE_injective hk)
  have hprod : ((Matrix.deimSelectionMatrix (qdeimIndices hk σ))ᵀ * U)ᵀ =
      spec.Q * leftCols hk spec.R := by
    ext i j
    rw [Matrix.transpose_apply, Matrix.transpose_deimSelectionMatrix_mul, Matrix.submatrix_apply,
      id_eq]
    have hmul := congrFun (congrFun spec.hEq i) (Fin.castLE hk j)
    rw [Matrix.mul_permMatrixHom_apply] at hmul
    simpa [qdeimIndices, leftCols_apply, Matrix.mul_apply] using hmul
  have hunitT : IsUnit ((Matrix.deimSelectionMatrix (qdeimIndices hk σ))ᵀ * U)ᵀ := by
    rw [hprod]
    exact (isUnit_of_mem_orthogonalGroup spec.hQ).mul spec.hR_unit
  exact ⟨hinj, (Matrix.isUnit_iff_isUnit_det _).mpr (by
    rw [← Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hunitT)⟩

private def liftOrth1 {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.cases (Fin.cases 1 (fun _ ↦ 0) j)
    (fun i' ↦ Fin.cases 0 (fun j' ↦ Q i' j') j) i

private lemma liftOrth1_transpose {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ) :
    (liftOrth1 Q)ᵀ = liftOrth1 Qᵀ := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp [liftOrth1]

private lemma liftOrth1_mul {k : ℕ} (Q₁ Q₂ : Matrix (Fin k) (Fin k) ℝ) :
    liftOrth1 Q₁ * liftOrth1 Q₂ = liftOrth1 (Q₁ * Q₂) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [liftOrth1, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma liftOrth1_mem_orth {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin k) ℝ) :
    liftOrth1 Q ∈ Matrix.orthogonalGroup (Fin (k + 1)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, liftOrth1_transpose, liftOrth1_mul,
    (Matrix.mem_orthogonalGroup_iff (Fin k) ℝ).mp hQ]
  ext i j
  cases i using Fin.cases with
  | zero => cases j using Fin.cases with
    | zero => simp [liftOrth1]
    | succ j' => simp [liftOrth1, Matrix.one_apply, (Fin.succ_ne_zero j').symm]
  | succ i' => cases j using Fin.cases with
    | zero => simp [liftOrth1, Matrix.one_apply, Fin.succ_ne_zero]
    | succ j' => simp [liftOrth1, Matrix.one_apply]

private def liftPerm1 {m : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 fun c ↦ (σ c).succ
  invFun := Fin.cases 0 fun c ↦ (σ.symm c).succ
  left_inv x := by cases x using Fin.cases <;> simp
  right_inv x := by cases x using Fin.cases <;> simp

private lemma orth_sum_sq_mulVec {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin k) ℝ) (v : Fin k → ℝ) :
    (∑ r : Fin k, (Q *ᵥ v) r ^ 2) = ∑ r : Fin k, v r ^ 2 := by
  have h : dotProduct (Q *ᵥ v) (Q *ᵥ v) = dotProduct v v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp hQ, Matrix.one_mulVec]
  simpa only [dotProduct, sq] using h

private lemma exists_qrcp_aux : ∀ (k n : ℕ) (hk : k ≤ n) (M : Matrix (Fin k) (Fin n) ℝ),
    M.rank = k →
    ∃ (σ : Equiv.Perm (Fin n)) (Q : Matrix (Fin k) (Fin k) ℝ) (R : Matrix (Fin k) (Fin n) ℝ),
      Q ∈ Matrix.orthogonalGroup (Fin k) ℝ ∧ (leftCols hk R).IsUpperTriangular ∧
      IsUnit (leftCols hk R) ∧ M * Matrix.permMatrixHom σ = Q * R ∧
      ∀ (i : Fin k) (j : Fin n), (i : ℕ) ≤ (j : ℕ) →
        ∑ r ∈ Finset.Ici i, R r j ^ 2 ≤ ∑ r ∈ Finset.Ici i, R r (Fin.castLE hk i) ^ 2
  | 0, _, _, _, _ => ⟨Equiv.refl _, 1, 0, by simp, fun i _ _ ↦ i.elim0,
      by rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_isEmpty]; exact isUnit_one,
      by ext i; exact i.elim0, fun i ↦ i.elim0⟩
  | k + 1, 0, hk, _, _ => absurd hk (Nat.not_succ_le_zero k)
  | k + 1, m + 1, hk, M, hM => by
      have hk' : k ≤ m := Nat.succ_le_succ_iff.mp hk
      let colSq : Fin (m + 1) → ℝ := fun j ↦ ∑ r : Fin (k + 1), M r j ^ 2
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ colSq Finset.univ_nonempty
      let τ₀ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 j₀
      let M₀ : Matrix (Fin (k + 1)) (Fin (m + 1)) ℝ := M * Matrix.permMatrixHom τ₀
      let x : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 fun r ↦ M₀ r 0
      let Q₀ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
        Matrix.householder (Matrix.householderElimVec 0 x)
      have hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin (k + 1)) ℝ :=
        (Matrix.mem_orthogonalGroup_iff (Fin (k + 1)) ℝ).mpr <| by
          have hu := Matrix.mem_unitaryGroup_iff.mp
            (Matrix.householder_mem_unitaryGroup (Matrix.householderElimVec 0 x))
          simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
            using hu
      have hQ₀_t : Q₀ᵀ ∈ Matrix.orthogonalGroup (Fin (k + 1)) ℝ :=
        (Matrix.mem_orthogonalGroup_iff (Fin (k + 1)) ℝ).mpr <| by
          simpa only [Matrix.transpose_transpose] using
            (Matrix.mem_orthogonalGroup_iff' (Fin (k + 1)) ℝ).mp hQ₀
      let N : Matrix (Fin (k + 1)) (Fin (m + 1)) ℝ := Q₀ * M₀
      have hM₀_entry : ∀ r j, M₀ r j = M r (τ₀ j) :=
        fun r j ↦ Matrix.mul_permMatrixHom_apply M τ₀ r j
      have hNx : ∀ r : Fin (k + 1), N r 0 = (Q₀.toEuclideanLin x).ofLp r := fun r ↦ by
        simp [N, x, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Matrix.mul_apply]
      have hN_succ_0 : ∀ r : Fin k, N r.succ 0 = 0 := fun r ↦ by
        rw [hNx]; exact Matrix.householder_householderElimVec_apply_of_ne (Fin.succ_ne_zero r) x
      have hM_ne : M ≠ 0 := by intro h0; subst h0; simp at hM
      have hcolSq_pos : 0 < colSq j₀ := by
        have hex : ∃ r j, M r j ≠ 0 := by
          by_contra h; push Not at h; exact hM_ne (Matrix.ext fun r j ↦ h r j)
        rcases hex with ⟨r, j, hrj⟩
        have hlt : 0 < M r j ^ 2 := sq_pos_of_ne_zero hrj
        have hle : M r j ^ 2 ≤ colSq j :=
          Finset.single_le_sum (f := fun a ↦ M a j ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)
        exact lt_of_lt_of_le hlt (hle.trans (hj₀ j (Finset.mem_univ j)))
      have hx_norm_sq : ‖x‖ ^ 2 = colSq j₀ := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [x, hM₀_entry r 0, τ₀, Real.norm_eq_abs, sq_abs]
      have hN00_ne : N 0 0 ≠ 0 := by
        have hnorm : |N 0 0| = ‖x‖ := by
          rw [hNx, ← Real.norm_eq_abs]
          exact Matrix.norm_householder_householderElimVec_apply_self 0 x
        intro h0
        have hxn : ‖x‖ = 0 := by rw [← hnorm, h0, abs_zero]
        rw [hxn, zero_pow two_ne_zero] at hx_norm_sq
        linarith
      have hN_max : ∀ j : Fin (m + 1), ∑ r : Fin (k + 1), N r j ^ 2 ≤ N 0 0 ^ 2 := fun j ↦ by
        have h1 : (∑ r : Fin (k + 1), N r j ^ 2) = ∑ r : Fin (k + 1), M₀ r j ^ 2 :=
          orth_sum_sq_mulVec hQ₀ (fun r ↦ M₀ r j)
        have h2 : (∑ r : Fin (k + 1), M₀ r j ^ 2) = colSq (τ₀ j) := by
          simp only [colSq, hM₀_entry]
        have h3 : colSq j₀ = ∑ r : Fin (k + 1), N r 0 ^ 2 := by
          calc colSq j₀ = ‖x‖ ^ 2 := hx_norm_sq.symm
            _ = ∑ r : Fin (k + 1), M₀ r 0 ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq]
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                simp [x, Real.norm_eq_abs, sq_abs]
            _ = ∑ r : Fin (k + 1), N r 0 ^ 2 :=
                (orth_sum_sq_mulVec hQ₀ (fun r ↦ M₀ r 0)).symm
        have h4 : (∑ r : Fin (k + 1), N r 0 ^ 2) = N 0 0 ^ 2 := by
          rw [Fin.sum_univ_succ]
          simp [hN_succ_0]
        exact (h1.trans h2).le.trans ((hj₀ (τ₀ j) (Finset.mem_univ _)).trans_eq (h3.trans h4))
      let B : Matrix (Fin k) (Fin m) ℝ := Matrix.of fun r c ↦ N r.succ c.succ
      have hN_inj : Function.Injective N.vecMul := by
        have hM_inj : Function.Injective M.vecMul :=
          (Matrix.rank_eq_card_iff_vecMul_injective M).mp (hM.trans (Fintype.card_fin _).symm)
        intro v₁ v₂ hv
        have hv1 : ((v₁ ᵥ* Q₀) ᵥ* M) ᵥ* Matrix.permMatrixHom τ₀ =
            ((v₂ ᵥ* Q₀) ᵥ* M) ᵥ* Matrix.permMatrixHom τ₀ := by
          simpa only [N, M₀, ← Matrix.vecMul_vecMul, Matrix.mul_assoc] using hv
        have hv2 : (v₁ ᵥ* Q₀) ᵥ* M = (v₂ ᵥ* Q₀) ᵥ* M := by
          have h1 := congrArg (· ᵥ* Matrix.permMatrixHom τ₀⁻¹) hv1
          have heq : (Matrix.permMatrixHom τ₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *
              Matrix.permMatrixHom τ₀⁻¹ = 1 := by
            rw [← map_mul, mul_inv_cancel, map_one]
          rw [Matrix.vecMul_vecMul (v₁ ᵥ* Q₀ ᵥ* M) _ _,
            Matrix.vecMul_vecMul (v₂ ᵥ* Q₀ ᵥ* M) _ _, heq,
            Matrix.vecMul_one, Matrix.vecMul_one] at h1
          exact h1
        have hv3 : v₁ ᵥ* Q₀ = v₂ ᵥ* Q₀ := hM_inj hv2
        have h1 := congrArg (· ᵥ* Q₀ᵀ) hv3
        have heq : Q₀ * Q₀ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin (k + 1)) ℝ).mp hQ₀
        rw [Matrix.vecMul_vecMul v₁ Q₀ Q₀ᵀ, Matrix.vecMul_vecMul v₂ Q₀ Q₀ᵀ, heq,
          Matrix.vecMul_one, Matrix.vecMul_one] at h1
        exact h1
      have hB_rank : B.rank = k := by
        refine ((Matrix.rank_eq_card_iff_vecMul_injective B).mpr ?_).trans (Fintype.card_fin k)
        intro w₁ w₂ hw
        let v₁ : Fin (k + 1) → ℝ := Fin.cases 0 w₁
        let v₂ : Fin (k + 1) → ℝ := Fin.cases 0 w₂
        have hv : v₁ ᵥ* N = v₂ ᵥ* N := by
          ext j; cases j using Fin.cases with
          | zero =>
              simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, v₁, v₂, hN_succ_0]
          | succ c =>
              have hwc := congrFun hw c
              simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, v₁, v₂, B] using hwc
        have h0 := hN_inj hv
        ext r; exact congrFun h0 r.succ
      obtain ⟨σ', Q₁, R₁, hQ₁, hR₁_tri, hR₁_unit, hB_eq, hR₁_piv⟩ :=
        exists_qrcp_aux k m hk' B hB_rank
      let σ : Equiv.Perm (Fin (m + 1)) := τ₀ * liftPerm1 σ'
      let Q : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Q₀ᵀ * liftOrth1 Q₁
      let P₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.permMatrixHom (liftPerm1 σ')
      let NP : Matrix (Fin (k + 1)) (Fin (m + 1)) ℝ := N * P₁
      let R : Matrix (Fin (k + 1)) (Fin (m + 1)) ℝ := (liftOrth1 Q₁)ᵀ * NP
      have hQ : Q ∈ Matrix.orthogonalGroup (Fin (k + 1)) ℝ :=
        Submonoid.mul_mem _ hQ₀_t (liftOrth1_mem_orth hQ₁)
      have hN_mul_eq : NP = liftOrth1 Q₁ * R := by
        have hQ₁_orth := (Matrix.mem_orthogonalGroup_iff (Fin (k + 1)) ℝ).mp
          (liftOrth1_mem_orth hQ₁)
        simp only [R, ← Matrix.mul_assoc, hQ₁_orth, Matrix.one_mul]
      have hEq : M * Matrix.permMatrixHom σ = Q * R := by
        have hQ₀_orth' : Q₀ᵀ * Q₀ = 1 :=
          (Matrix.mem_orthogonalGroup_iff' (Fin (k + 1)) ℝ).mp hQ₀
        have h1 : M * Matrix.permMatrixHom (τ₀ * liftPerm1 σ') = M₀ * P₁ := by
          rw [map_mul]
          exact (Matrix.mul_assoc M (Matrix.permMatrixHom τ₀) P₁).symm
        have h2 : M₀ * P₁ = Q₀ᵀ * NP := by
          calc M₀ * P₁ = (Q₀ᵀ * Q₀) * (M₀ * P₁) := by rw [hQ₀_orth', Matrix.one_mul]
            _ = Q₀ᵀ * (Q₀ * (M₀ * P₁)) := Matrix.mul_assoc Q₀ᵀ Q₀ (M₀ * P₁)
            _ = Q₀ᵀ * NP := congrArg (Q₀ᵀ * ·) (Matrix.mul_assoc Q₀ M₀ P₁).symm
        calc M * Matrix.permMatrixHom σ = Q₀ᵀ * NP := h1.trans h2
          _ = Q * R := by
              rw [hN_mul_eq]
              exact (Matrix.mul_assoc Q₀ᵀ (liftOrth1 Q₁) R).symm
      have hNP_entry : ∀ (r : Fin (k + 1)) (c : Fin (m + 1)),
          NP r c = N r (liftPerm1 σ' c) :=
        fun r c ↦ Matrix.mul_permMatrixHom_apply N (liftPerm1 σ') r c
      have hR00 : R 0 0 = N 0 0 := by
        dsimp only [R]
        rw [Matrix.mul_apply, Fin.sum_univ_succ, liftOrth1_transpose, hNP_entry]
        simp [liftOrth1, liftPerm1]
      have hR_succ_0 : ∀ r : Fin k, R r.succ 0 = 0 := fun r ↦ by
        dsimp only [R]
        rw [Matrix.mul_apply, Fin.sum_univ_succ, liftOrth1_transpose]
        simp [liftOrth1, hNP_entry, liftPerm1, hN_succ_0]
      have hR_succ_succ : ∀ (r : Fin k) (c : Fin m), R r.succ c.succ = R₁ r c := fun r c ↦ by
        let BP : Matrix (Fin k) (Fin m) ℝ := B * Matrix.permMatrixHom σ'
        have hQ₁R₁ : Q₁ᵀ * BP = R₁ := by
          dsimp only [BP]
          rw [hB_eq, ← Matrix.mul_assoc,
            (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp hQ₁, Matrix.one_mul]
        rw [← hQ₁R₁, Matrix.mul_apply]
        dsimp only [R]
        rw [Matrix.mul_apply, Fin.sum_univ_succ, liftOrth1_transpose]
        have hz : liftOrth1 Q₁ᵀ r.succ 0 * NP 0 c.succ = 0 := by simp [liftOrth1]
        rw [hz, zero_add]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hq : liftOrth1 Q₁ᵀ r.succ i.succ = Q₁ᵀ r i := by simp [liftOrth1]
        have hnp : NP i.succ c.succ = BP i c := by
          rw [hNP_entry]
          exact (Matrix.mul_permMatrixHom_apply B σ' i c).symm
        rw [hq, hnp]
      have hR_tri : (leftCols hk R).IsUpperTriangular := fun i j hji ↦ by
        cases i using Fin.cases with
        | zero => simp at hji
        | succ r =>
            cases j using Fin.cases with
            | zero => simpa [leftCols_apply] using hR_succ_0 r
            | succ c =>
                rw [leftCols_apply]
                change R r.succ (Fin.castLE hk' c).succ = 0
                rw [hR_succ_succ, ← leftCols_apply hk' R₁ r c]
                exact hR₁_tri (Fin.succ_lt_succ_iff.mp hji)
      have hR_unit : IsUnit (leftCols hk R) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hR_tri,
          Fin.prod_univ_succ]
        have h00_u : IsUnit ((leftCols hk R) 0 0) := by
          rw [leftCols_apply]; exact Ne.isUnit (by simpa [hR00] using hN00_ne)
        have hprod_u : IsUnit (∏ i : Fin k, (leftCols hk R) i.succ i.succ) := by
          have heq : (∏ i : Fin k, (leftCols hk R) i.succ i.succ) = (leftCols hk' R₁).det := by
            rw [Matrix.det_of_isUpperTriangular hR₁_tri]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [leftCols_apply, leftCols_apply]
            exact hR_succ_succ i (Fin.castLE hk' i)
          rw [heq]; exact (Matrix.isUnit_iff_isUnit_det _).mp hR₁_unit
        exact h00_u.mul hprod_u
      have hPivot : ∀ (i : Fin (k + 1)) (j : Fin (m + 1)), (i : ℕ) ≤ (j : ℕ) →
          ∑ r ∈ Finset.Ici i, R r j ^ 2 ≤ ∑ r ∈ Finset.Ici i, R r (Fin.castLE hk i) ^ 2 := by
        intro i j hij
        cases i using Fin.cases with
        | zero =>
            have hIci0 : Finset.Ici (0 : Fin (k + 1)) = Finset.univ := by
              ext r; simp
            rw [hIci0]
            have hnorm_eq : ∀ c : Fin (m + 1),
                (∑ r : Fin (k + 1), R r c ^ 2) =
                  ∑ r : Fin (k + 1), N r (liftPerm1 σ' c) ^ 2 := fun c ↦ by
              have hcol : ∀ r : Fin (k + 1),
                  R r c = ((liftOrth1 Q₁)ᵀ *ᵥ fun a ↦ N a (liftPerm1 σ' c)) r := fun r ↦ by
                dsimp only [R]
                rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
                exact Finset.sum_congr rfl fun a _ ↦ by rw [hNP_entry]
              simp_rw [hcol]
              exact orth_sum_sq_mulVec
                ((Matrix.mem_orthogonalGroup_iff' (Fin (k + 1)) ℝ).mpr <| by
                  simpa [Matrix.transpose_transpose] using
                    (Matrix.mem_orthogonalGroup_iff (Fin (k + 1)) ℝ).mp (liftOrth1_mem_orth hQ₁))
                _
            rw [hnorm_eq j, hnorm_eq (Fin.castLE hk 0)]
            have h0 : ∑ r : Fin (k + 1), N r (liftPerm1 σ' (Fin.castLE hk 0)) ^ 2 = N 0 0 ^ 2 := by
              have hlift0 : liftPerm1 σ' (Fin.castLE hk 0) = 0 := rfl
              rw [hlift0, Fin.sum_univ_succ]; simp [hN_succ_0]
            rw [h0]
            exact hN_max (liftPerm1 σ' j)
        | succ i' =>
            cases j using Fin.cases with
            | zero => simp at hij
            | succ j' =>
                have hij' : (i' : ℕ) ≤ (j' : ℕ) := Nat.succ_le_succ_iff.mp hij
                have hmap : ∀ c : Fin (m + 1),
                    (∑ r ∈ Finset.Ici i'.succ, R r c ^ 2) =
                      ∑ r' ∈ Finset.Ici i', R r'.succ c ^ 2 := fun c ↦ by
                  refine Finset.sum_bij (fun r hr ↦ r.pred (Fin.ne_zero_of_lt
                    (lt_of_lt_of_le (Fin.succ_pos i') (Finset.mem_Ici.mp hr))))
                    ?_ ?_ ?_ (fun r _ ↦ by simp)
                  · intro r hr
                    exact Finset.mem_Ici.mpr (Fin.succ_le_succ_iff.mp
                      (by simpa [Fin.succ_pred] using Finset.mem_Ici.mp hr))
                  · intro a _ b _ hab; exact Fin.pred_inj.mp hab
                  · intro r' hr'
                    exact ⟨r'.succ, Finset.mem_Ici.mpr (Fin.succ_le_succ_iff.mpr
                      (Finset.mem_Ici.mp hr')), by simp⟩
                rw [hmap j'.succ, hmap (Fin.castLE hk i'.succ)]
                have h1 : ∑ r' ∈ Finset.Ici i', R r'.succ j'.succ ^ 2 =
                    ∑ r' ∈ Finset.Ici i', R₁ r' j' ^ 2 :=
                  Finset.sum_congr rfl fun r' _ ↦ by rw [hR_succ_succ]
                have h2 : ∑ r' ∈ Finset.Ici i', R r'.succ (Fin.castLE hk i'.succ) ^ 2 =
                    ∑ r' ∈ Finset.Ici i', R₁ r' (Fin.castLE hk' i') ^ 2 :=
                  Finset.sum_congr rfl fun r' _ ↦ by
                    change R r'.succ (Fin.castLE hk' i').succ ^ 2 = _; rw [hR_succ_succ]
                rw [h1, h2]
                exact hR₁_piv i' j' hij'
      exact ⟨σ, Q, R, hQ, hR_tri, hR_unit, hEq, hPivot⟩

/-- Existence of a Q-DEIM factorization (Drmač–Gugercin 2016, `RSVD_CUR.tex` L291, L471) whenever
`U : Fin n × Fin k` (`k ≤ n`) has full column rank `k`, constructed via inductive Householder
column-pivoted QR factorization of `Uᵀ`. -/
theorem exists_qdeim {n k : ℕ} (hk : k ≤ n) {U : Matrix (Fin n) (Fin k) ℝ}
    (hU : U.rank = k) :
    ∃ (σ : Equiv.Perm (Fin n)), Nonempty (QDeimSpec hk U σ) := by
  have hUt : Uᵀ.rank = k := by rw [Matrix.rank_transpose, hU]
  obtain ⟨σ, Q, R, hQ, hR_tri, hR_unit, hEq, hPivot⟩ := exists_qrcp_aux k n hk Uᵀ hUt
  exact ⟨σ, ⟨⟨Q, R, hQ, hR_tri, hR_unit, hEq, hPivot⟩⟩⟩

end Papers.arxiv_2204_02113
